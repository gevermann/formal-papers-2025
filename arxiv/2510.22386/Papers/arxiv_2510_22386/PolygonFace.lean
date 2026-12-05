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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 9: Face-Contact Triple Contacts for Polygons

This module proves **Lemma 9** (`\label{lem_face_contact}`, `main.tex:290–296`): for any
fully-parallel convex polygon `P` (including the unit square) translating amidst polyhedral
obstacles in general position, the number of triple contacts involving at least one face contact
is `O_P(n · (|E| + |F|))` (hence `O_P(n²)` under linear feature complexity):

* Subcase 9a (`card_face_edge_triple_le`): 1D sliding bound for `(face, edge, *)` triples.
* Subcase 9b (`card_face_two_vertices_strip_le`): overlapping horizontal strips of height
  `P.minOppEdgeLen 0` plus **Lemma 5** (`card_openEnvelopeIntersections_two_nonintersecting`) for
  `(face, vertex, vertex)` triples.
* Main result: `card_fullyParallel_face_contacts`.
-/

namespace Papers.arxiv_2510_22386

open Set

private lemma ncard_biUnion_sum_le {ι α : Type*} (s : Finset ι) (F : ι → Set α)
    (hfin : ∀ i ∈ s, (F i).Finite) :
    (⋃ i ∈ (s : Set ι), F i).Finite ∧ (⋃ i ∈ (s : Set ι), F i).ncard ≤ ∑ i ∈ s, (F i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : (F a).Finite := hfin a (Finset.mem_insert_self a s)
      have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
      have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), F i) =
          F a ∪ ⋃ i ∈ (s : Set ι), F i := by
        ext x; simp
      rw [hEq, Finset.sum_insert ha]
      exact ⟨hfa.union hih.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hih.2 _)⟩

private lemma ncard_biUnion_const_le {ι α : Type*} (s : Finset ι) (F : ι → Set α) (C : ℕ)
    (hfin : ∀ i ∈ s, (F i).Finite) (hcard : ∀ i ∈ s, (F i).ncard ≤ C) :
    (⋃ i ∈ (s : Set ι), F i).Finite ∧ (⋃ i ∈ (s : Set ι), F i).ncard ≤ s.card * C := by
  have h := ncard_biUnion_sum_le s F hfin
  refine ⟨h.1, h.2.trans ?_⟩
  calc ∑ i ∈ s, (F i).ncard ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hcard
    _ = s.card * C := by rw [Finset.sum_const, smul_eq_mul]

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

/-- Subcase 9a: for fixed obstacle vertex `q`, robot edge `i`, and obstacle edge `eC₂`, the set
of free triple-contact placements realizing `(robotFace, q)` and `(robotEdge i, eC₂)` plus some
3rd strict contact is finite with size `≤ 2 * (⌊edgeLen i / minOppEdgeLen i⌋ + 1)`. -/
private lemma card_face_edge_triple_le (P : FullyParallelPolygon) {scene : ObstacleScene}
    (hgp : InGeneralPosition P.toRobot scene)
    (q : Point3) (hq : q ∈ scene.allVertices)
    (i : Fin (2 * P.halfSides)) (eC₂ : ObstacleEdge) (heC₂ : eC₂ ∈ scene.allEdges) :
    let hF : P.robotFace ∈ P.toRobot.faces := by
      rw [P.toRobot_faces]; exact Finset.mem_singleton_self _
    let he : P.robotEdge i ∈ P.toRobot.edges := (P.mem_toRobot_edges _).mpr ⟨i, rfl⟩
    let O₁ : GenericContactSpec P.toRobot scene := .face P.robotFace hF q hq
    let O₂ : GenericContactSpec P.toRobot scene := .edge (P.robotEdge i) he eC₂ heC₂
    let S : Set Point3 :=
      {v | IsFreePlacement P.toRobot.body scene v ∧
        ∃ O₃ : GenericContactSpec P.toRobot scene,
          O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
          RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧ RealizesStrictContact O₃ v}
    S.Finite ∧ S.ncard ≤ 2 * (Nat.floor (P.edgeLen i / P.minOppEdgeLen i) + 1) := by
  intro hF he O₁ O₂ S
  have heC1_ne : eC₂.dir 1 ≠ 0 := by
    have htr := hgp.edge_not_parallel_robotFace eC₂ heC₂ P.robotFace hF
    rw [P.robotFace_normal, inner_point3] at htr
    simpa  using htr
  let s_val : ℝ := (q 1 - eC₂.a 1) / eC₂.dir 1
  let x₀ : Point3 := eC₂.a + s_val • eC₂.dir
  let u₂ : Point2 := (P.edgeLen i)⁻¹ • P.edgeVec i
  let u₃ : Point3 := embedXZ u₂
  have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
  have he1_u3 : (P.robotEdge i).dir = P.edgeLen i • u₃ := by
    dsimp only [u₃, u₂]
    rw [P.robotEdge_dir i, embedXZ_smul, smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
  let v₀ : Point3 := x₀ - (P.robotEdge i).a
  let γ : ℝ → Point3 := fun α => v₀ - α • u₃
  have hu3_ne : u₃ ≠ 0 := by
    intro h; have h2 := embedXZ_injective (h.trans embedXZ_zero.symm)
    exact P.edgeVec_ne_zero i ((smul_eq_zero.mp h2).resolve_left (inv_ne_zero hlen_pos.ne'))
  have hγ_inj : Function.Injective γ := fun α₁ α₂ h => by
    have h1 : (α₂ - α₁) • u₃ = 0 := by
      have hsub : (v₀ - α₁ • u₃) - (v₀ - α₂ • u₃) = 0 := sub_eq_zero.mpr h
      have h2 : (v₀ - α₁ • u₃) - (v₀ - α₂ • u₃) = (α₂ - α₁) • u₃ := by module
      rwa [h2] at hsub
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hu3_ne)).symm
  have hS_on_γ : ∀ v ∈ S, ∃ α ∈ Ioo 0 (P.edgeLen i), γ α = v := by
    intro v hv
    rcases hv.2 with ⟨_, _, _, _, hO₁, hO₂, _⟩
    rcases hO₁ with ⟨f, hf, hfv⟩
    have hf1 : f 1 = 0 := by
      rw [P.robotFace_relint] at hf; rcases hf with ⟨p2, _, rfl⟩; simp
    have hv1 : v 1 = q 1 := by
      have := congrArg (· 1) hfv
      simp only [PiLp.add_apply, hf1, zero_add] at this; exact this
    rcases hO₂ with ⟨c, ⟨b, hb, hbv⟩, hc⟩
    rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hb
    rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc
    rcases hb with ⟨θ, hθ, rfl⟩; rcases hc with ⟨s, _, rfl⟩
    have hb1 : ((P.robotEdge i).a + θ • (P.robotEdge i).dir) 1 = 0 := by
      simp [RobotEdge.dir_eq_sub]
    have hs_eq : s = s_val := by
      have h1 := congrArg (· 1) hbv
      change ((P.robotEdge i).a + θ • (P.robotEdge i).dir) 1 + v 1 = eC₂.a 1 + s * eC₂.dir 1 at h1
      rw [hb1, zero_add, hv1] at h1
      dsimp only [s_val]; field_simp [heC1_ne]; linarith
    refine ⟨θ * P.edgeLen i, ⟨mul_pos hθ.1 hlen_pos, by nlinarith [hθ.2, hlen_pos]⟩, ?_⟩
    have hbv' : ((P.robotEdge i).a + (θ * P.edgeLen i) • u₃) + v = x₀ := by
      rw [← smul_smul, ← he1_u3]; dsimp only [x₀]; rw [← hs_eq]; exact hbv
    dsimp only [γ, v₀]; rw [← hbv']; abel
  let T : Set ℝ := γ ⁻¹' S
  have hTsub : T ⊆ Icc 0 (P.edgeLen i) := fun α hα => by
    rcases hS_on_γ (γ α) hα with ⟨α', hα', heq⟩
    exact Ioo_subset_Icc_self (hγ_inj heq ▸ hα')
  have hS_eq : S = γ '' T := by
    ext v; constructor
    · intro hv; rcases hS_on_γ v hv with ⟨α, _, rfl⟩; exact ⟨α, hv, rfl⟩
    · rintro ⟨α, hα, rfl⟩; exact hα
  have hblock : ∀ α ∈ T,
      Disjoint T (Ioo α (α + P.minOppEdgeLen i)) ∨
      Disjoint T (Ioo (α - P.minOppEdgeLen i) α) := by
    intro α hα
    rcases hα.2 with ⟨O₃, h12, h13, h23, hO₁, hO₂, hO₃⟩
    have h1p := preserves_strict_along_u3 P i hO₁ (Or.inl ⟨P.robotFace, hF, q, hq, rfl⟩)
    have h2p := preserves_strict_along_u3 P i hO₂ (Or.inr ⟨i, eC₂, heC₂, Or.inl rfl, rfl⟩)
    rcases third_contact_blocks_slide P hgp i h12 h13 h23 h1p h2p hO₃ with hpos | hneg
    · left
      rw [Set.disjoint_left]
      intro β hβ hβI
      exact hpos (β - α) ⟨sub_pos.mpr hβI.1, by linarith [hβI.2]⟩
        (by simpa [γ, add_sub_cancel] using hβ.1)
    · right
      rw [Set.disjoint_left]
      intro β hβ hβI
      exact hneg (α - β) ⟨sub_pos.mpr hβI.2, by linarith [hβI.1]⟩
        (by simpa [γ, sub_sub_cancel] using hβ.1)
  have hgen := card_sliding_legal_le (a := 0) (b := P.edgeLen i) (D := P.edgeLen i)
    (d := P.minOppEdgeLen i) (P.minOppEdgeLen_pos i) (by linarith) hTsub hblock
  rw [hS_eq, Set.ncard_image_of_injective T hγ_inj]
  exact ⟨hgen.1.image γ, hgen.2⟩

/-- Subcase 9b: for fixed obstacle vertex `q`, distinct polygon vertices `a ≠ b`, and horizontal
strip `tLo`, the set of free `(face, vertex a, vertex b)` placements in strip `(tLo, tLo + d)`
maps injectively into `OpenEnvelopeIntersections S_a S_b`, giving `≤ 40 * scene.faceCount`
placements via Lemma 5. -/
private lemma card_face_two_vertices_strip_le (P : FullyParallelPolygon) {scene : ObstacleScene}
    (hgp : InGeneralPosition P.toRobot scene)
    (q : Point3) (a b : Fin (2 * P.halfSides)) (hab : a ≠ b) (tLo : ℝ) :
    let i₀ : Fin (2 * P.halfSides) := ⟨0, by have := P.hk; omega⟩
    let u₂ : Point2 := (P.edgeLen i₀)⁻¹ • P.edgeVec i₀
    let w₂ : Point2 := mkPoint2 (-u₂ 1) (u₂ 0)
    let u₃ : Point3 := embedXZ u₂
    let w₃ : Point3 := embedXZ w₂
    let d : ℝ := P.minOppEdgeLen i₀
    let Φ : Point2 → Point3 := fun pt => q + pt 0 • w₃ + pt 1 • u₃
    let S : Set Point3 :=
      {v | IsFreePlacement P.toRobot.body scene v ∧
        (∃ pt : Point2, pt 1 ∈ Ioo tLo (tLo + d) ∧ Φ pt = v) ∧
        q ∈ (· + v) '' P.robotFace.relint ∧
        (∃ T₂ ∈ scene.allFaces, embedXZ (P.verts a) + v ∈ T₂.relint) ∧
        (∃ T₃ ∈ scene.allFaces, embedXZ (P.verts b) + v ∈ T₃.relint)}
    S.Finite ∧ S.ncard ≤ 40 * scene.faceCount := by
  classical
  intro i₀ u₂ w₂ u₃ w₃ d Φ S
  have hlen_pos : 0 < P.edgeLen i₀ := P.edgeLen_pos i₀
  have hd_pos : 0 < d := P.minOppEdgeLen_pos i₀
  have hu2_norm : ‖u₂‖ = 1 := by
    dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen_pos)]
    exact inv_mul_cancel₀ hlen_pos.ne'
  have hu2_sq : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hu2_norm
    rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1; linarith
  have hw2_norm : ‖w₂‖ = 1 := by
    have hsq : ‖w₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, w₂, mkPoint2_zero, mkPoint2_one]
      nlinarith [hu2_sq]
    nlinarith [norm_nonneg w₂]
  have hu3_norm : ‖u₃‖ = 1 := by rw [norm_embedXZ, hu2_norm]
  have hw3_norm : ‖w₃‖ = 1 := by rw [norm_embedXZ, hw2_norm]
  have hu3_ne : u₃ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu3_norm]; norm_num)
  have huw_orth : inner ℝ w₃ u₃ = 0 := by
    rw [inner_point3]; simp only [w₃, u₃, w₂, embedXZ_apply_zero, embedXZ_apply_one,
      embedXZ_apply_two,       mkPoint2_zero, mkPoint2_one]; ring
  have hFmem : P.robotFace ∈ P.toRobot.faces := by
    rw [P.toRobot_faces]; exact Finset.mem_singleton_self _
  have hT_u3_ne : ∀ T ∈ scene.allFaces, inner ℝ T.normal u₃ ≠ 0 := fun T hT => by
    have htr := hgp.face_not_parallel_robotEdge T hT (P.robotEdge i₀)
      ((P.mem_toRobot_edges _).mpr ⟨i₀, rfl⟩)
    rw [show u₃ = (P.edgeLen i₀)⁻¹ • (P.robotEdge i₀).dir by
      dsimp only [u₃, u₂]; rw [P.robotEdge_dir i₀, ← embedXZ_smul], inner_smul_right]
    exact mul_ne_zero (inv_ne_zero hlen_pos.ne') htr
  let Jof (m : Fin (2 * P.halfSides)) (T : ObstacleTriangle) : Set Point2 :=
    {pt | pt 1 ∈ Ioo tLo (tLo + d) ∧ q ∈ (· + Φ pt) '' P.robotFace.relint ∧
      embedXZ (P.verts m) + Φ pt ∈ T.relint}
  let slopeOf (T : ObstacleTriangle) : ℝ := -(inner ℝ T.normal w₃ / inner ℝ T.normal u₃)
  let intOf (m : Fin (2 * P.halfSides)) (T : ObstacleTriangle) : ℝ :=
    -(inner ℝ T.normal (embedXZ (P.verts m) + q - T.a) / inner ℝ T.normal u₃)
  have hJ_seg : ∀ (m : Fin (2 * P.halfSides)) (T : ObstacleTriangle), T ∈ scene.allFaces →
      (Jof m T).Nonempty →
      ∃ s : NonverticalSegment, s.slope = slopeOf T ∧ s.intercept = intOf m T ∧
        s.openSet = Jof m T := by
    intro m T hT hne
    have hden := hT_u3_ne T hT
    have hline : ∀ pt ∈ Jof m T, pt 1 = slopeOf T * pt 0 + intOf m T := fun pt hpt => by
      have hpl : inner ℝ T.normal (embedXZ (P.verts m) + Φ pt - T.a) = 0 :=
        T.toSet_subset_plane (T.relint_subset_toSet hpt.2.2)
      have hsub : embedXZ (P.verts m) + Φ pt - T.a =
          (embedXZ (P.verts m) + q - T.a) + pt 0 • w₃ + pt 1 • u₃ := by dsimp only [Φ]; abel
      rw [hsub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right] at hpl
      dsimp only [slopeOf, intOf]; field_simp [hden]; linarith
    have hcvx : Convex ℝ (Jof m T) := by
      intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
      have hΦaff : Φ (α • p₁ + β • p₂) = α • Φ p₁ + β • Φ p₂ := by
        have h1 := congrArg (· • q) hαβ; rw [one_smul, add_smul] at h1
        dsimp only [Φ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc q + (α * p₁ 0 + β * p₂ 0) • w₃ + (α * p₁ 1 + β * p₂ 1) • u₃
            = (α • q + β • q) + (α * p₁ 0 + β * p₂ 0) • w₃ + (α * p₁ 1 + β * p₂ 1) • u₃ := by
              rw [h1]
          _ = α • (q + p₁ 0 • w₃ + p₁ 1 • u₃) + β • (q + p₂ 0 • w₃ + p₂ 1 • u₃) := by module
      refine ⟨(convex_Ioo tLo (tLo + d)) hp₁.1 hp₂.1 hα hβ hαβ, ?_, ?_⟩
      · rcases hp₁.2.1 with ⟨f₁, hf₁, hfv₁⟩
        rcases hp₂.2.1 with ⟨f₂, hf₂, hfv₂⟩
        refine ⟨α • f₁ + β • f₂, P.robotFace.convex_relint hf₁ hf₂ hα hβ hαβ, ?_⟩
        change (α • f₁ + β • f₂) + Φ (α • p₁ + β • p₂) = q
        rw [hΦaff]
        have hf1' : f₁ + Φ p₁ = q := hfv₁
        have hf2' : f₂ + Φ p₂ = q := hfv₂
        calc (α • f₁ + β • f₂) + (α • Φ p₁ + β • Φ p₂)
            = α • (f₁ + Φ p₁) + β • (f₂ + Φ p₂) := by module
          _ = α • q + β • q := by rw [hf1', hf2']
          _ = (α + β) • q := (add_smul _ _ _).symm
          _ = q := by rw [hαβ, one_smul]
      · rw [hΦaff]
        have hcomb : embedXZ (P.verts m) + (α • Φ p₁ + β • Φ p₂) =
            α • (embedXZ (P.verts m) + Φ p₁) + β • (embedXZ (P.verts m) + Φ p₂) := by
          have h1 := congrArg (· • embedXZ (P.verts m)) hαβ; rw [one_smul, add_smul] at h1
          calc embedXZ (P.verts m) + (α • Φ p₁ + β • Φ p₂)
              = (α • embedXZ (P.verts m) + β • embedXZ (P.verts m)) +
                  (α • Φ p₁ + β • Φ p₂) := by rw [h1]
            _ = α • (embedXZ (P.verts m) + Φ p₁) + β • (embedXZ (P.verts m) + Φ p₂) := by module
        rw [hcomb]
        exact convex_triangle_relint T hp₁.2.2 hp₂.2.2 hα hβ hαβ
    have hbdd : ∃ R : ℝ, ∀ pt ∈ Jof m T, |pt 0| ≤ R := by
      refine ⟨P.maxVertNorm, fun pt hpt => ?_⟩
      rcases hpt.2.1 with ⟨f, hf, hfv⟩
      have hfbody : f ∈ P.body3D := P.robotFace_toSet ▸ P.robotFace.relint_subset hf
      rcases hfbody with ⟨p2, hp2, rfl⟩
      have hf_eq : embedXZ p2 = -(pt 0 • w₃ + pt 1 • u₃) := by
        have h1 : embedXZ p2 + (q + pt 0 • w₃ + pt 1 • u₃) = q := hfv
        rw [← sub_eq_zero]
        calc embedXZ p2 - -(pt 0 • w₃ + pt 1 • u₃)
            = embedXZ p2 + (q + pt 0 • w₃ + pt 1 • u₃) - q := by abel
          _ = 0 := by rw [h1, sub_self]
      have h_in : inner ℝ w₃ (embedXZ p2) = -pt 0 := by
        rw [hf_eq, inner_neg_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hw3_norm, one_pow, mul_one, huw_orth, mul_zero, add_zero]
      calc |pt 0| = |-pt 0| := (abs_neg _).symm
        _ = |inner ℝ w₃ (embedXZ p2)| := by rw [h_in]
        _ ≤ ‖w₃‖ * ‖embedXZ p2‖ := abs_real_inner_le_norm _ _
        _ = ‖p2‖ := by rw [hw3_norm, one_mul, norm_embedXZ]
        _ ≤ P.maxVertNorm := P.norm_le_maxVertNorm hp2
    have hopen : ∀ pt ∈ Jof m T, ∃ δ > 0, ∀ x : ℝ, |x - pt 0| < δ →
        mkPoint2 x (slopeOf T * x + intOf m T) ∈ Jof m T := by
      intro pt hpt
      rcases hpt.2.1 with ⟨f, hf, hfv⟩
      rcases P.robotFace.relint_open f hf with ⟨ρ₁, hρ₁, hopenF⟩
      rcases T.relint_open_in_plane hpt.2.2 with ⟨ρ₂, hρ₂, hopenT⟩
      let K : ℝ := 1 + |slopeOf T|
      have hKpos : 0 < K := by dsimp only [K]; positivity
      have hpt1 : pt 1 = slopeOf T * pt 0 + intOf m T := hline pt hpt
      let δ₁ : ℝ := min (pt 1 - tLo) (tLo + d - pt 1) / K
      let δ₂ : ℝ := min ρ₁ ρ₂ / K
      refine ⟨min δ₁ δ₂, lt_min (div_pos (lt_min (sub_pos.mpr hpt.1.1) (sub_pos.mpr hpt.1.2))
        hKpos) (div_pos (lt_min hρ₁ hρ₂) hKpos), fun x hx => ?_⟩
      let pt' : Point2 := mkPoint2 x (slopeOf T * x + intOf m T)
      have hdy : pt' 1 - pt 1 = slopeOf T * (x - pt 0) := by
        simp only [pt', mkPoint2_one, hpt1]; ring
      have hstep_norm : ‖Φ pt' - Φ pt‖ < min ρ₁ ρ₂ := by
        have hdiff : Φ pt' - Φ pt = (x - pt 0) • w₃ + (pt' 1 - pt 1) • u₃ := by
          dsimp only [Φ, pt']; simp only [mkPoint2_zero]; module
        rw [hdiff]
        have h1 : ‖(x - pt 0) • w₃ + (pt' 1 - pt 1) • u₃‖ ≤ |x - pt 0| * K := by
          calc ‖(x - pt 0) • w₃ + (pt' 1 - pt 1) • u₃‖
              ≤ ‖(x - pt 0) • w₃‖ + ‖(pt' 1 - pt 1) • u₃‖ := norm_add_le _ _
            _ = |x - pt 0| + |pt' 1 - pt 1| := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hw3_norm, hu3_norm,
                  mul_one, mul_one]
            _ = |x - pt 0| * K := by
                rw [hdy, abs_mul]; dsimp only [K]; ring
        have hx2 : |x - pt 0| < δ₂ := lt_of_lt_of_le hx (min_le_right _ _)
        have hmul := mul_lt_mul_of_pos_right hx2 hKpos
        rw [show δ₂ * K = min ρ₁ ρ₂ by dsimp only [δ₂]; field_simp [hKpos.ne']] at hmul
        linarith
      refine ⟨?_, ?_, ?_⟩
      · have hx1 : |x - pt 0| < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
        have hdy_lt : |pt' 1 - pt 1| < min (pt 1 - tLo) (tLo + d - pt 1) := by
          rw [hdy, abs_mul]
          have h1 : |slopeOf T| * |x - pt 0| ≤ |x - pt 0| * K := by
            dsimp only [K]; nlinarith [abs_nonneg (x - pt 0)]
          have hmul := mul_lt_mul_of_pos_right hx1 hKpos
          rw [show δ₁ * K = min (pt 1 - tLo) (tLo + d - pt 1) by
            dsimp only [δ₁]; field_simp [hKpos.ne']] at hmul
          linarith
        have h := abs_lt.mp (lt_of_lt_of_le hdy_lt (min_le_left _ _))
        have h' := abs_lt.mp (lt_of_lt_of_le hdy_lt (min_le_right _ _))
        exact ⟨by linarith, by linarith⟩
      · refine ⟨f - (Φ pt' - Φ pt), ?_, by
          have hfv' : f + Φ pt = q := hfv
          change (f - (Φ pt' - Φ pt)) + Φ pt' = q
          rw [← hfv']; abel⟩
        apply hopenF
        · rw [show f - (Φ pt' - Φ pt) - P.robotFace.origin =
              (f - P.robotFace.origin) - ((x - pt 0) • w₃ + (pt' 1 - pt 1) • u₃) by
              dsimp only [Φ, pt']; simp only [mkPoint2_zero]; module,
            inner_sub_right, P.robotFace.subset_plane f (P.robotFace.relint_subset hf),
            inner_add_right, inner_smul_right, inner_smul_right, P.robotFace_normal,
            inner_point3, inner_point3]
          simp [w₃, u₃]
        · rw [show f - (Φ pt' - Φ pt) - f = -(Φ pt' - Φ pt) by abel, norm_neg]
          exact lt_of_lt_of_le hstep_norm (min_le_left _ _)
      · apply hopenT
        · change inner ℝ T.normal (embedXZ (P.verts m) + Φ pt' - T.a) = 0
          have hsub : embedXZ (P.verts m) + Φ pt' - T.a =
              (embedXZ (P.verts m) + q - T.a) + x • w₃ + (slopeOf T * x + intOf m T) • u₃ := by
            dsimp only [Φ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; abel
          rw [hsub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
          dsimp only [slopeOf, intOf]; field_simp [hden]; ring
        · rw [show embedXZ (P.verts m) + Φ pt' - (embedXZ (P.verts m) + Φ pt) =
              Φ pt' - Φ pt by abel]
          exact lt_of_lt_of_le hstep_norm (min_le_right _ _)
    exact exists_nonverticalSegment_of_open_convex_line hne hline hcvx hbdd hopen
  -- Build finite segment families `S_of a` and `S_of b` via `filter` + `image`:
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
      exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₁ hT₂ hTne) hp1.2.2 hp2.2.2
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
    rcases hS_mem a s₁ hs₁ with ⟨T₁, hT₁, hsl1, hin1, _⟩
    rcases hS_mem b s₂ hs₂ with ⟨T₂, hT₂, hsl2, hin2, _⟩
    by_cases hTeq : T₁ = T₂
    · subst hTeq
      have hint_ne : s₁.intercept ≠ s₂.intercept := by
        rw [hin1, hin2]
        intro h
        have hden := hT_u3_ne T₁ hT₁
        have hnum : inner ℝ T₁.normal (embedXZ (P.verts a) - embedXZ (P.verts b)) = 0 := by
          dsimp only [intOf] at h
          have h1 : inner ℝ T₁.normal (embedXZ (P.verts a) + q - T₁.a) =
              inner ℝ T₁.normal (embedXZ (P.verts b) + q - T₁.a) := by
            have := congrArg (fun z => (-z) * inner ℝ T₁.normal u₃) h
            simp only [neg_neg, div_mul_cancel₀ _ hden] at this; exact this
          have hsub : embedXZ (P.verts a) - embedXZ (P.verts b) =
              (embedXZ (P.verts a) + q - T₁.a) - (embedXZ (P.verts b) + q - T₁.a) := by abel
          rw [hsub, inner_sub_right, h1, sub_self]
        have hva : embedXZ (P.verts a) ∈ P.toRobot.vertices :=
          (P.mem_toRobot_vertices _).mpr ⟨a, rfl⟩
        have hvb : embedXZ (P.verts b) ∈ P.toRobot.vertices :=
          (P.mem_toRobot_vertices _).mpr ⟨b, rfl⟩
        have hne_v : embedXZ (P.verts b) ≠ embedXZ (P.verts a) := fun he => by
          have hvab : P.verts b = P.verts a := embedXZ_injective he
          have hba : b ≠ a := hab.symm
          by_cases hnext : b.val = (a.val + 1) % (2 * P.halfSides)
          · have hb_eq : b = P.nextIdx a := Fin.ext hnext
            rw [hb_eq] at hvab
            exact P.edgeVec_ne_zero a (by simp [FullyParallelPolygon.edgeVec_eq_sub, hvab])
          · have hpos := P.strictLeftOfEdge a b hba hnext
            rw [hvab, sub_self] at hpos; simp [det2_eq_coords] at hpos
        exact hgp.chord_not_parallel_face _ hvb _ hva hne_v T₁ hT₁ hnum
      intro p hp _ _
      exfalso
      have h1 := hp.1.2; have h2 := hp.2.2
      simp only [NonverticalSegment.eval_eq_linear, hsl1, hsl2] at h1 h2
      exact hint_ne (by linarith)
    · have hsl_ne : s₁.slope ≠ s₂.slope := by
        rw [hsl1, hsl2]
        intro h
        have h1 := hT_u3_ne T₁ hT₁; have h2 := hT_u3_ne T₂ hT₂
        have hdet_ne : det3 T₁.normal T₂.normal e1 ≠ 0 := by
          have := hgp.distinct_face_slices_nonparallel P.robotFace hFmem T₁ hT₁ T₂ hT₂ hTeq
          rwa [P.robotFace_normal] at this
        have hcross : inner ℝ T₁.normal w₃ * inner ℝ T₂.normal u₃ -
            inner ℝ T₁.normal u₃ * inner ℝ T₂.normal w₃ = 0 := by
          dsimp only [slopeOf] at h
          have h' : inner ℝ T₁.normal w₃ / inner ℝ T₁.normal u₃ =
              inner ℝ T₂.normal w₃ / inner ℝ T₂.normal u₃ := by linarith
          rw [div_eq_div_iff h1 h2] at h'; linarith
        have hlag : inner ℝ T₁.normal w₃ * inner ℝ T₂.normal u₃ -
            inner ℝ T₁.normal u₃ * inner ℝ T₂.normal w₃ =
            (u₂ 0 ^ 2 + u₂ 1 ^ 2) * det3 T₁.normal T₂.normal e1 := by
          simp only [det3_eq_coords, inner_point3, w₃, u₃, w₂,
            embedXZ_apply_zero, embedXZ_apply_one, embedXZ_apply_two, e1_zero, e1_one, e1_two,
            mkPoint2_zero, mkPoint2_one]
          ring
        rw [hlag, hu2_sq, one_mul] at hcross
        exact hdet_ne hcross
      exact fun p hp q' hq' => NonverticalSegment.eq_of_mem_toSet_of_slope_ne hsl_ne
        hp.1 hp.2 hq'.1 hq'.2
  -- Show `S ⊆ Φ '' OpenEnvelopeIntersections (S_of a) (S_of b)`!
  have hS_sub : S ⊆ Φ '' OpenEnvelopeIntersections (S_of a) (S_of b) := by
    intro v ⟨hfree, ⟨pt, hptI, hveq⟩, hO₁, ⟨T₂, hT₂, h2⟩, ⟨T₃, hT₃, h3⟩⟩
    subst hveq
    refine ⟨pt, ?_, rfl⟩
    have hpt_a : pt ∈ Jof a T₂ := ⟨hptI, hO₁, h2⟩
    have hpt_b : pt ∈ Jof b T₃ := ⟨hptI, hO₁, h3⟩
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
      rcases P.vertex_slice_segment i₀ m with ⟨s_dir, hs_dir, hseg2⟩
      have hseg3 : ∀ τ ∈ Icc 0 d, embedXZ (P.verts m) + (τ * s_dir) • u₃ ∈ P.toRobot.body :=
        fun τ hτ => by
          rw [P.toRobot_body]
          exact ⟨P.verts m + (τ * s_dir) • u₂, hseg2 τ hτ, by rw [embedXZ_add, embedXZ_smul]⟩
      rcases hs_dir with rfl | rfl
      · right; refine ⟨hmem, fun s hs hx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS_mem m s hs with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_open : pt' ∈ s.openSet := ⟨by simpa [pt'] using hx, by simp [pt']⟩
        have hpt'_J : pt' ∈ Jof m T' := hopen ▸ hpt'_open
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt' 1 - pt 1 ∈ Ioo 0 d :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hpt'_J.1.2, hptI.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2 hu3_ne (hT_u3_ne T' hT')
          (Or.inl rfl) hseg3 hτ
        have heq : Φ pt' - ((pt' 1 - pt 1) * 1) • u₃ = Φ pt := by
          dsimp only [Φ, pt']; simp only [mkPoint2_zero, mkPoint2_one, mul_one]; module
        exact hnf (heq.symm ▸ hfree)
      · left; refine ⟨hmem, fun s hs hx => ?_⟩
        by_contra hlt; push Not at hlt
        rcases hS_mem m s hs with ⟨T', hT', _, _, hopen⟩
        let pt' : Point2 := mkPoint2 (pt 0) (s.eval (pt 0))
        have hpt'_open : pt' ∈ s.openSet := ⟨by simpa [pt'] using hx, by simp [pt']⟩
        have hpt'_J : pt' ∈ Jof m T' := hopen ▸ hpt'_open
        have hpt'1 : pt' 1 = s.eval (pt 0) := mkPoint2_one _ _
        have hτ : pt 1 - pt' 1 ∈ Ioo 0 d :=
          ⟨by rw [hpt'1]; exact sub_pos.mpr hlt, by linarith [hptI.2, hpt'_J.1.1]⟩
        have hnf := not_free_of_vertex_slide_segment hT' hpt'_J.2.2 hu3_ne (hT_u3_ne T' hT')
          (Or.inr rfl) hseg3 hτ
        have heq : Φ pt' - ((pt 1 - pt' 1) * (-1)) • u₃ = Φ pt := by
          dsimp only [Φ, pt']; simp only [mkPoint2_zero, mkPoint2_one]; module
        exact hnf (heq.symm ▸ hfree)
    rcases hseg_a with ⟨s₁, hs₁, hp₁⟩
    rcases hseg_b with ⟨s₂, hs₂, hp₂⟩
    exact ⟨⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂⟩,
      hon_env a ⟨s₁, hs₁, hp₁⟩, hon_env b ⟨s₂, hs₂, hp₂⟩⟩
  have hEfin := finite_openEnvelopeIntersections_of_subsingleton hno
  have hEcard := card_openEnvelopeIntersections_two_nonintersecting (hS_disj a) (hS_disj b) hno
  rw [← Finset.coe_union, Set.ncard_coe_finset] at hEcard
  refine ⟨(hEfin.image Φ).subset hS_sub, ?_⟩
  have h1 := (Set.ncard_le_ncard hS_sub (hEfin.image Φ)).trans (Set.ncard_image_le hEfin)
  have h2 : (S_of a ∪ S_of b).card ≤ 2 * scene.faceCount := by
    have := Finset.card_union_le (S_of a) (S_of b)
    have ha := hS_card a; have hb := hS_card b; omega
  omega

public section

/-- **Lemma 9** (`\label{lem_face_contact}`, `main.tex:290–296`):
For any fully-parallel convex polygon `P` (including the unit square) and obstacle scene `scene`
in general position, the set of triple contacts involving at least one face contact is finite and
bounded by
`P.slideRatioSum * scene.vertexCount * scene.edgeCount +
 160 * P.halfSides ^ 2 * P.stripCount ⟨0, _⟩ * scene.vertexCount * scene.faceCount`
(`O_P(n · (|E| + |F|))`, hence `O_P(n²)` under linear feature complexity). -/
theorem card_fullyParallel_face_contacts (P : FullyParallelPolygon) (scene : ObstacleScene)
    (hgp : InGeneralPosition P.toRobot scene) :
    let i₀ : Fin (2 * P.halfSides) := ⟨0, by have := P.hk; omega⟩
    (FaceContactTripleContacts P.toRobot scene).Finite ∧
    (FaceContactTripleContacts P.toRobot scene).ncard ≤
      P.slideRatioSum * scene.vertexCount * scene.edgeCount +
      160 * P.halfSides ^ 2 * P.stripCount i₀ * scene.vertexCount * scene.faceCount := by
  classical
  intro i₀
  have hVfin := scene.finite_allVertices
  have hEfin := scene.finite_allEdges
  let Vfin : Finset Point3 := hVfin.toFinset
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  have hVcard : Vfin.card = scene.vertexCount := by
    rw [ObstacleScene.vertexCount_eq_ncard, Set.ncard_eq_toFinset_card _ hVfin]
  have hEcard : Efin.card = scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
  have hFmem : P.robotFace ∈ P.toRobot.faces := by
    rw [P.toRobot_faces]; exact Finset.mem_singleton_self _
  -- Part A: `(face, edge, *)` placements.
  let IdxA : Finset (Point3 × Fin (2 * P.halfSides) × ObstacleEdge) :=
    Vfin ×ˢ (Finset.univ ×ˢ Efin)
  let FA : (Point3 × Fin (2 * P.halfSides) × ObstacleEdge) → Set Point3 := fun idx =>
    if hq : idx.1 ∈ scene.allVertices then
      if he : idx.2.2 ∈ scene.allEdges then
        let O₁ : GenericContactSpec P.toRobot scene := .face P.robotFace hFmem idx.1 hq
        let O₂ : GenericContactSpec P.toRobot scene :=
          .edge (P.robotEdge idx.2.1) ((P.mem_toRobot_edges _).mpr ⟨idx.2.1, rfl⟩) idx.2.2 he
        {v | IsFreePlacement P.toRobot.body scene v ∧
          ∃ O₃ : GenericContactSpec P.toRobot scene,
            O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
            RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧ RealizesStrictContact O₃ v}
      else ∅
    else ∅
  have hperA : ∀ idx ∈ IdxA, (FA idx).Finite ∧
      (FA idx).ncard ≤ 2 * (Nat.floor (P.edgeLen idx.2.1 / P.minOppEdgeLen idx.2.1) + 1) := by
    intro idx hidx
    have hq : idx.1 ∈ scene.allVertices :=
      hVfin.mem_toFinset.mp (Finset.mem_product.mp hidx).1
    have he : idx.2.2 ∈ scene.allEdges :=
      hEfin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).2
    simp only [FA, hq, he, ↓reduceDIte]
    exact card_face_edge_triple_le P hgp idx.1 hq idx.2.1 idx.2.2 he
  let AllA : Set Point3 := ⋃ idx ∈ (IdxA : Set _), FA idx
  have hUA := ncard_biUnion_sum_le IdxA FA (fun idx hidx => (hperA idx hidx).1)
  have hA_le : AllA.ncard ≤ P.slideRatioSum * scene.vertexCount * scene.edgeCount := by
    refine hUA.2.trans ?_
    calc ∑ idx ∈ IdxA, (FA idx).ncard
        ≤ ∑ idx ∈ IdxA, 2 * (Nat.floor (P.edgeLen idx.2.1 / P.minOppEdgeLen idx.2.1) + 1) :=
          Finset.sum_le_sum fun idx hidx => (hperA idx hidx).2
      _ = ∑ _q ∈ Vfin, ∑ i : Fin (2 * P.halfSides), ∑ _e ∈ Efin,
            2 * (Nat.floor (P.edgeLen i / P.minOppEdgeLen i) + 1) := by
          dsimp only [IdxA]
          rw [Finset.sum_product, Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_product]]
      _ = P.slideRatioSum * scene.vertexCount * scene.edgeCount := by
          simp only [Finset.sum_const, smul_eq_mul, hVcard, hEcard]
          rw [← Finset.mul_sum (f := fun i : Fin (2 * P.halfSides) =>
            2 * (Nat.floor (P.edgeLen i / P.minOppEdgeLen i) + 1))]
          rw [FullyParallelPolygon.slideRatioSum_eq_sum]; ring
  -- Part B: `(face, vertex a, vertex b)` placements covered by overlapping horizontal strips.
  let u₂ : Point2 := (P.edgeLen i₀)⁻¹ • P.edgeVec i₀
  let w₂ : Point2 := mkPoint2 (-u₂ 1) (u₂ 0)
  let u₃ : Point3 := embedXZ u₂
  let w₃ : Point3 := embedXZ w₂
  let d : ℝ := P.minOppEdgeLen i₀
  let N : ℕ := P.stripCount i₀
  let tLo : Fin N → ℝ := fun r => -P.maxVertNorm + (r.val : ℝ) * (d / 2) - d / 4
  let IdxB : Finset (Point3 × Fin (2 * P.halfSides) × Fin (2 * P.halfSides) × Fin N) :=
    Vfin ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))
  let FB : (Point3 × Fin (2 * P.halfSides) × Fin (2 * P.halfSides) × Fin N) → Set Point3 :=
    fun idx =>
      if idx.1 ∈ scene.allVertices then
        if idx.2.1 ≠ idx.2.2.1 then
          {v | IsFreePlacement P.toRobot.body scene v ∧
            (∃ pt : Point2, pt 1 ∈ Ioo (tLo idx.2.2.2) (tLo idx.2.2.2 + d) ∧
              idx.1 + pt 0 • w₃ + pt 1 • u₃ = v) ∧
            idx.1 ∈ (· + v) '' P.robotFace.relint ∧
            (∃ T₂ ∈ scene.allFaces, embedXZ (P.verts idx.2.1) + v ∈ T₂.relint) ∧
            (∃ T₃ ∈ scene.allFaces, embedXZ (P.verts idx.2.2.1) + v ∈ T₃.relint)}
        else ∅
      else ∅
  have hperB : ∀ idx ∈ IdxB, (FB idx).Finite ∧ (FB idx).ncard ≤ 40 * scene.faceCount := by
    intro idx hidx
    have hq : idx.1 ∈ scene.allVertices :=
      hVfin.mem_toFinset.mp (Finset.mem_product.mp hidx).1
    simp only [FB, hq, ↓reduceIte]
    split_ifs with hab
    · exact card_face_two_vertices_strip_le P hgp idx.1 idx.2.1 idx.2.2.1 hab (tLo idx.2.2.2)
    · simp
  let AllB : Set Point3 := ⋃ idx ∈ (IdxB : Set _), FB idx
  have hUB := ncard_biUnion_const_le IdxB FB (40 * scene.faceCount)
    (fun idx hidx => (hperB idx hidx).1) (fun idx hidx => (hperB idx hidx).2)
  have hB_le : AllB.ncard ≤
      160 * P.halfSides ^ 2 * P.stripCount i₀ * scene.vertexCount * scene.faceCount := by
    refine hUB.2.trans ?_
    have hcard : IdxB.card = scene.vertexCount * (2 * P.halfSides) * (2 * P.halfSides) * N := by
      simp only [IdxB, Finset.card_product, Finset.card_univ, Fintype.card_fin, hVcard]; ring
    rw [hcard]; dsimp only [N]; ring_nf; exact le_rfl
  -- Cover `FaceContactTripleContacts P.toRobot scene ⊆ AllA ∪ AllB`.
  have hcov : FaceContactTripleContacts P.toRobot scene ⊆ AllA ∪ AllB := by
    rintro v ⟨hfree, O₁, O₂, O₃, h12, h13, h23, r1, r2, r3, F, hF, q, hq, rfl⟩
    have hFeq : F = P.robotFace := by rw [P.toRobot_faces, Finset.mem_singleton] at hF; exact hF
    subst hFeq
    have hnot_face : ∀ O : GenericContactSpec P.toRobot scene,
        O ≠ .face P.robotFace hF q hq → RealizesStrictContact O v →
        ¬ ∃ F' hF' q' hq', O = .face F' hF' q' hq' := by
      rintro O hne hO ⟨F', hF', q', hq', rfl⟩
      have hF'eq : F' = P.robotFace := by
        rw [P.toRobot_faces, Finset.mem_singleton] at hF'; exact hF'
      subst hF'eq
      have hqne : q ≠ q' := fun h => by subst h; exact hne rfl
      have hparF : AreParallel3 P.robotFace.normal P.robotFace.normal := by
        apply point3_ext <;>
          simp only [cross3_zero, cross3_one, cross3_two,             PiLp.zero_apply,
            mul_comm, sub_self]
      have hdist := hgp.distinct_verts_distinct_face_plane P.robotFace hF P.robotFace hF
        hparF q hq q' hq' hqne
      obtain ⟨f₁, hf₁, hfv₁⟩ := r1
      obtain ⟨f₂, hf₂, hfv₂⟩ := hO
      have hf1_pl := P.robotFace.subset_plane f₁ (P.robotFace.relint_subset hf₁)
      have hf2_pl := P.robotFace.subset_plane f₂ (P.robotFace.relint_subset hf₂)
      have hfv1' : f₁ + v = q := hfv₁
      have hfv2' : f₂ + v = q' := hfv₂
      apply hdist
      have h1 : q - P.robotFace.origin = (f₁ - P.robotFace.origin) + v := by rw [← hfv1']; abel
      have h2 : q' - P.robotFace.origin = (f₂ - P.robotFace.origin) + v := by rw [← hfv2']; abel
      rw [h1, h2, inner_add_right, inner_add_right, hf1_pl, hf2_pl]
    cases O₂ with
    | face F₂ hF₂ q₂ hq₂ => exact absurd ⟨F₂, hF₂, q₂, hq₂, rfl⟩ (hnot_face _ h12.symm r2)
    | edge e₂ he₂ eC₂ heC₂ =>
        left
        rcases (P.mem_toRobot_edges e₂).mp he₂ with ⟨i, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨(q, i, eC₂),
          Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hVfin.mem_toFinset.mpr hq,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, hEfin.mem_toFinset.mpr heC₂⟩⟩), ?_⟩
        simp only [FA, hq, heC₂, ↓reduceDIte, mem_ofPred_eq]
        exact ⟨hfree, O₃, h12, h13, h23, r1, r2, r3⟩
    | vertex p₂ hp₂ T₂ hT₂ =>
        cases O₃ with
        | face F₃ hF₃ q₃ hq₃ => exact absurd ⟨F₃, hF₃, q₃, hq₃, rfl⟩ (hnot_face _ h13.symm r3)
        | edge e₃ he₃ eC₃ heC₃ =>
            left
            rcases (P.mem_toRobot_edges e₃).mp he₃ with ⟨i, rfl⟩
            refine Set.mem_iUnion₂.mpr ⟨(q, i, eC₃),
              Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hVfin.mem_toFinset.mpr hq,
                Finset.mem_product.mpr ⟨Finset.mem_univ _, hEfin.mem_toFinset.mpr heC₃⟩⟩), ?_⟩
            simp only [FA, hq, heC₃, ↓reduceDIte, mem_ofPred_eq]
            exact ⟨hfree, .vertex p₂ hp₂ T₂ hT₂, h13, h12, h23.symm, r1, r3, r2⟩
        | vertex p₃ hp₃ T₃ hT₃ =>
            right
            rcases (P.mem_toRobot_vertices p₂).mp hp₂ with ⟨a, rfl⟩
            rcases (P.mem_toRobot_vertices p₃).mp hp₃ with ⟨b, rfl⟩
            have hab : a ≠ b := by
              intro hab'; subst hab'
              have hTne : T₂ ≠ T₃ := fun h => by subst h; exact h23 rfl
              exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₂ hT₃ hTne) r2 r3
            obtain ⟨f, hf, hfv⟩ := r1
            have hfbody : f ∈ P.body3D := P.robotFace_toSet ▸ P.robotFace.relint_subset hf
            rcases hfbody with ⟨p2, hp2, rfl⟩
            have hfv' : embedXZ p2 + v = q := hfv
            have hlen_pos : 0 < P.edgeLen i₀ := P.edgeLen_pos i₀
            have hu2_norm : ‖u₂‖ = 1 := by
              dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen_pos)]
              exact inv_mul_cancel₀ hlen_pos.ne'
            have hu2_sq : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by
              have h1 := congrArg (· ^ 2) hu2_norm
              rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at h1
              simp only [RCLike.inner_apply, conj_trivial] at h1; linarith
            let x : ℝ := -inner ℝ w₂ p2
            let t : ℝ := -inner ℝ u₂ p2
            have hv_eq : q + x • w₃ + t • u₃ = v := by
              have hdecomp : p2 = inner ℝ w₂ p2 • w₂ + inner ℝ u₂ p2 • u₂ := by
                apply point2_ext <;>
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
                    Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, w₂, mkPoint2_zero,
                    mkPoint2_one] <;>
                  linear_combination -(p2 _) * hu2_sq
              have h3 : embedXZ p2 = (-x) • w₃ + (-t) • u₃ := by
                conv_lhs => rw [hdecomp]
                rw [embedXZ_add, embedXZ_smul, embedXZ_smul]; dsimp only [x, t, w₃, u₃]; module
              have hv_sub : v = q - embedXZ p2 := by rw [← hfv']; abel
              rw [hv_sub, h3]; module
            have ht_bdd : t ∈ Icc (-P.maxVertNorm) P.maxVertNorm := by
              have habs : |t| ≤ P.maxVertNorm := by
                calc |t| = |inner ℝ u₂ p2| := by dsimp only [t]; rw [abs_neg]
                  _ ≤ ‖u₂‖ * ‖p2‖ := abs_real_inner_le_norm _ _
                  _ = ‖p2‖ := by rw [hu2_norm, one_mul]
                  _ ≤ P.maxVertNorm := P.norm_le_maxVertNorm hp2
              exact abs_le.mp habs
            have hstrip := exists_strip_cover_Icc (a := -P.maxVertNorm) (b := P.maxVertNorm)
              (P.minOppEdgeLen_pos i₀) t ht_bdd
            have hN_eq : Nat.ceil (2 * (P.maxVertNorm - -P.maxVertNorm) / d) + 2 = N := by
              dsimp only [N, d]; rw [FullyParallelPolygon.stripCount_eq_ceil]; congr 2; ring
            rcases hstrip with ⟨r0, hr0⟩
            let r : Fin N := ⟨r0.val, hN_eq ▸ r0.isLt⟩
            have htr : t ∈ Ioo (tLo r) (tLo r + d) := hr0
            refine Set.mem_iUnion₂.mpr ⟨(q, a, b, r),
              Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hVfin.mem_toFinset.mpr hq,
                Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩), ?_⟩
            simp only [FB, hq, eq_true hab, ↓reduceIte, mem_ofPred_eq]
            refine ⟨hfree, ⟨mkPoint2 x t, ?_, ?_⟩, ⟨embedXZ p2, hf, hfv⟩,
              ⟨T₂, hT₂, r2⟩, ⟨T₃, hT₃, r3⟩⟩
            · simpa only [mkPoint2_one] using htr
            · simpa only [mkPoint2_zero, mkPoint2_one] using hv_eq
  have hTotFin : (AllA ∪ AllB).Finite := hUA.1.union hUB.1
  refine ⟨hTotFin.subset hcov, ?_⟩
  have hle := (Set.ncard_le_ncard hcov hTotFin).trans (Set.ncard_union_le AllA AllB)
  omega

end

end Papers.arxiv_2510_22386
