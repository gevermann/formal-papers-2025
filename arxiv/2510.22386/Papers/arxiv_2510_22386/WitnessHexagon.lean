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

public import Papers.arxiv_2510_22386.WitnessHexagonBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General-Position Witness for a Non-Square Fully-Parallel Convex Hexagon

This module completes the unconditional proof (under standard Lean axioms) of
`witnessHexagon_inGeneralPosition : InGeneralPosition witnessHexagon.toRobot witnessTetScene`,
providing a non-square, non-centrally-symmetric witness for **Theorem 3**, **Lemma 9**, and
**Lemma 10**.
-/

namespace Papers.arxiv_2510_22386

open Set

public section

private lemma hex_boundary_edge_not_mem_relint {T : ObstacleTriangle} {p q x : Point3} {s : ℝ}
    (hp : p = T.a ∨ p = T.b ∨ p = T.c) (hq : q = T.a ∨ q = T.b ∨ q = T.c)
    (hx : x = p + s • (q - p)) (hrel : x ∈ T.relint) : False := by
  rcases hrel with ⟨u1, u2, u3, hu1, hu2, hu3, hsum, hEq⟩
  have huniq : ∀ (a1 a2 a3 : ℝ), a1 + a2 + a3 = 1 →
      a1 • T.a + a2 • T.b + a3 • T.c = u1 • T.a + u2 • T.b + u3 • T.c →
      a1 = u1 ∧ a2 = u2 ∧ a3 = u3 := by
    intro a1 a2 a3 has heq
    have hdiff : (a2 - u2) • (T.b - T.a) + (a3 - u3) • (T.c - T.a) = 0 := by
      have := sub_eq_zero.mpr heq
      rw [show a1 = 1 - a2 - a3 by linarith, show u1 = 1 - u2 - u3 by linarith] at this
      convert this using 1; module
    have h3 : a3 = u3 := by
      have hc := congrArg (cross3 (T.b - T.a)) hdiff
      rw [w_cross3_zero_right, w_cross3_add_right, w_cross3_smul_right, w_cross3_smul_right,
        w_cross3_self, smul_zero, zero_add] at hc
      linarith [(smul_eq_zero.mp hc).resolve_right T.hnoncol]
    have h2 : a2 = u2 := by
      have hc := congrArg (fun z => cross3 (T.c - T.a) z) hdiff
      rw [w_cross3_zero_right, w_cross3_add_right, w_cross3_smul_right, w_cross3_smul_right,
        w_cross3_self, smul_zero, add_zero, show cross3 (T.c - T.a) (T.b - T.a) =
          -cross3 (T.b - T.a) (T.c - T.a) by apply point3_ext <;> simp; all_goals ring,
        smul_neg, neg_eq_zero] at hc
      linarith [(smul_eq_zero.mp hc).resolve_right T.hnoncol]
    exact ⟨by linarith, h2, h3⟩
  have hxEq := hx.symm.trans hEq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · linarith [(huniq 1 0 0 (by ring) (by rw [← hxEq]; module)).2.1]
  · linarith [(huniq (1 - s) s 0 (by ring) (by rw [← hxEq]; module)).2.2]
  · linarith [(huniq (1 - s) 0 s (by ring) (by rw [← hxEq]; module)).2.1]
  · linarith [(huniq s (1 - s) 0 (by ring) (by rw [← hxEq]; module)).2.2]
  · linarith [(huniq 0 1 0 (by ring) (by rw [← hxEq]; module)).1]
  · linarith [(huniq 0 (1 - s) s (by ring) (by rw [← hxEq]; module)).1]
  · linarith [(huniq s 0 (1 - s) (by ring) (by rw [← hxEq]; module)).2.1]
  · linarith [(huniq 0 s (1 - s) (by ring) (by rw [← hxEq]; module)).1]
  · linarith [(huniq 0 0 1 (by ring) (by rw [← hxEq]; module)).1]

private lemma hex_singly_deg_generic_unique
    (D : SinglyDegenerateSpec witnessHexagon.toRobot witnessTetScene)
    (O : GenericContactSpec witnessHexagon.toRobot witnessTetScene) :
    {v : Point3 | IsFreePlacement witnessHexagon.toRobot.body witnessTetScene v ∧
      RealizesClosedSinglyDeg D v ∧ RealizesStrictContact O v}.Subsingleton := by
  intro v₁ hv₁ v₂ hv₂
  obtain ⟨nO, hO_orth, hmO⟩ := hex_strict_orth_diff hv₁.2.2 hv₂.2.2
  cases D with
  | vertexEdge p hp eC heC =>
      rcases (mem_witnessHexagon_vertices p).mp hp with ⟨vi, rfl⟩
      rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
      have h1 := hv₁.2.1; have h2 := hv₂.2.1
      rw [realizesClosedSinglyDeg_vertexEdge, ObstacleEdge.toSet_eq_segment,
        segment_eq_image'] at h1 h2
      rcases h1 with ⟨s₁, _, hs₁⟩; rcases h2 with ⟨s₂, _, hs₂⟩
      dsimp only at hs₁ hs₂
      have hvdiff : v₂ - v₁ = (s₂ - s₁) • eC.dir := by
        rw [show v₂ - v₁ = (embedXZ (witnessHexagon.verts vi) + v₂) -
            (embedXZ (witnessHexagon.verts vi) + v₁) by abel, ← hs₂, ← hs₁, ObstacleEdge.dir_eq_sub]
        module
      have hsolve : inner ℝ (intPt nO) eC.dir ≠ 0 → v₁ = v₂ := fun hne => by
        rw [hvdiff, inner_smul_right] at hO_orth
        have hs0 : s₂ - s₁ = 0 := (mul_eq_zero.mp hO_orth).resolve_right hne
        rw [hs0, zero_smul] at hvdiff; exact (sub_eq_zero.mp hvdiff).symm
      cases O with
      | face _ _ _ _ =>
          subst hmO
          refine hsolve ?_
          rw [ObstacleEdge.dir_eq_sub, hea, heb]
          simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
          exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (cube_cert_ax_ed ei 1))
      | vertex p' hp' T hT =>
          rcases hmO with ⟨fi, hTa, hTb, hTc, rfl⟩
          by_cases hdot : dotZ (wFaceNormZ fi) (wEdgeDirZ ei) = 0
          · exfalso
            have hab := hex_cert_face_edge_transverse fi ei hdot
            rcases (mem_witnessHexagon_vertices p').mp hp' with ⟨vi', rfl⟩
            have hdist : ‖embedXZ (witnessHexagon.verts vi) -
                embedXZ (witnessHexagon.verts vi')‖ < 1 / 10 := by
              have := witnessTet_dist_lt (witnessTetScene_mem_body_of_edge heC hv₁.2.1)
                (witnessTetScene_mem_body_of_face hT (T.relint_subset_toSet hv₁.2.2))
              rwa [show (embedXZ (witnessHexagon.verts vi) + v₁) -
                  (embedXZ (witnessHexagon.verts vi') + v₁) =
                  embedXZ (witnessHexagon.verts vi) - embedXZ (witnessHexagon.verts vi') by abel]
                at this
            have hvi : vi = vi' := by by_contra h; exact hexVert_dist_ge h hdist
            subst hvi
            have hpa : eC.a = T.a ∨ eC.a = T.b ∨ eC.a = T.c := by
              rcases hab.1 with h | h | h
              · exact Or.inl (hea.trans (h ▸ hTa.symm))
              · exact Or.inr (Or.inl (hea.trans (h ▸ hTb.symm)))
              · exact Or.inr (Or.inr (hea.trans (h ▸ hTc.symm)))
            have hpb : eC.b = T.a ∨ eC.b = T.b ∨ eC.b = T.c := by
              rcases hab.2 with h | h | h
              · exact Or.inl (heb.trans (h ▸ hTa.symm))
              · exact Or.inr (Or.inl (heb.trans (h ▸ hTb.symm)))
              · exact Or.inr (Or.inr (heb.trans (h ▸ hTc.symm)))
            exact hex_boundary_edge_not_mem_relint hpa hpb hs₁.symm hv₁.2.2
          · refine hsolve ?_
            rw [ObstacleEdge.dir_eq_sub, hea, heb]
            simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
            exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hdot)
      | edge eB heB eC' heC' =>
          rcases hmO with ⟨m, ei', rfl, ha', hb', rfl⟩
          by_cases hei_eq : ei = ei'
          · exfalso
            subst hei_eq
            have heCeq : eC' = eC := ObstacleEdge.ext (ha'.trans hea.symm) (hb'.trans heb.symm)
            subst eC'
            rcases hv₁.2.2 with ⟨y, ⟨x, hx, hxv⟩, hy⟩
            dsimp only at hxv
            have hdist : ‖embedXZ (witnessHexagon.verts vi) - x‖ < 1 / 10 := by
              have := witnessTet_dist_lt (witnessTetScene_mem_body_of_edge heC hv₁.2.1)
                (witnessTetScene_mem_body_of_edge heC (ObstacleEdge.openSet_subset_toSet _ hy))
              rwa [show (embedXZ (witnessHexagon.verts vi) + v₁) - y =
                  embedXZ (witnessHexagon.verts vi) - x by rw [← hxv]; abel] at this
            have hinc := hex_vert_near_edge_incident (RobotEdge.openSet_subset_toSet _ hx) hdist
            rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hx; rcases hx with ⟨t,
              ⟨ht0, ht1⟩, rfl⟩
            rw [ObstacleEdge.openSet_eq_openSegment,
              openSegment_eq_image'] at hy; rcases hy with ⟨s', _, hs'⟩
            dsimp only at hxv hs'
            have hpar : (s' - s₁) • eC.dir =
                ((if vi = m then t else t - 1) * hexEdgeScale m) •
                  intPt (hexDirZ (hexEdgeDirIdx m)) := by
              have : y - (embedXZ (witnessHexagon.verts vi) + v₁) =
                  ((witnessHexagon.robotEdge m).a +
                    t • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) -
                    embedXZ (witnessHexagon.verts vi) := by rw [← hxv]; abel
              rw [hex_edge_sub_vert hinc t, ← hs', ← hs₁] at this
              rwa [show (eC.a + s' • (eC.b - eC.a)) - (eC.a + s₁ • (eC.b - eC.a)) =
                (s' - s₁) • eC.dir by simp only [ObstacleEdge.dir_eq_sub]; module] at this
            have hsc_ne : (if vi = m then t else t - 1) * hexEdgeScale m ≠ 0 := by
              refine mul_ne_zero ?_ (hexEdgeScale_ne_zero m); split_ifs <;> linarith
            have hs_ne : s' - s₁ ≠ 0 := by
              intro h0; rw [h0, zero_smul] at hpar
              exact hsc_ne ((smul_eq_zero.mp hpar.symm).resolve_right (by
                intro hd0
                have hnz : ∀ k : Fin 6, hexDirZ (hexEdgeDirIdx k) ≠ (0, 0, 0) := by decide
                exact intPt_ne_zero_of_ne (hnz m) hd0))
            have hcr0 : cross3 eC.dir (intPt (hexDirZ (hexEdgeDirIdx m))) = 0 := by
              have := congrArg (fun z => cross3 z (intPt (hexDirZ (hexEdgeDirIdx m)))) hpar
              rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
              exact (smul_eq_zero.mp this).resolve_left hs_ne
            rw [ObstacleEdge.dir_eq_sub, hea, heb] at hcr0
            simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
            exact intPt_ne_zero_of_ne (hex_cert_ed_dir ei (hexEdgeDirIdx m))
              ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
          · refine hsolve ?_
            rw [ObstacleEdge.dir_eq_sub, hea, heb]
            simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
            change (1000 : ℝ)⁻¹ * (det3Z (wEdgeDirZ ei') (hexDirZ (hexEdgeDirIdx m))
              (wEdgeDirZ ei) : ℝ) ≠ 0
            refine mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr fun h0 =>
              hex_cert_edge_proj (hexEdgeDirIdx m) ei' ei (Ne.symm hei_eq) ?_)
            simp only [det3Z_eq, dotZ_eq, crossZ_eq] at h0 ⊢; linarith
  | edgeVertex eB heB q hq =>
      rcases (mem_witnessHexagon_edges eB).mp heB with ⟨m, rfl⟩
      rcases (witnessTetScene_mem_allVertices q).mp hq with ⟨qi, rfl⟩
      rcases hv₁.2.1 with ⟨x₁, hx₁, hxv₁⟩; rcases hv₂.2.1 with ⟨x₂, hx₂, hxv₂⟩
      dsimp only at hxv₁ hxv₂
      have hx₁' := hx₁
      rw [RobotEdge.toSet_eq_segment, segment_eq_image'] at hx₁ hx₂
      rcases hx₁ with ⟨t₁, _, rfl⟩; rcases hx₂ with ⟨t₂, _, rfl⟩
      dsimp only at hx₁' hxv₁ hxv₂
      have hvdiff : v₂ - v₁ =
          ((t₁ - t₂) * hexEdgeScale m) • intPt (hexDirZ (hexEdgeDirIdx m)) := by
        have h1 : v₂ - v₁ =
            ((witnessHexagon.robotEdge m).a +
              t₁ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) -
            ((witnessHexagon.robotEdge m).a +
              t₂ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) := by
          rw [show v₂ = wVert qi - ((witnessHexagon.robotEdge m).a +
              t₂ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) by
              rw [← hxv₂]; abel,
            show v₁ = wVert qi - ((witnessHexagon.robotEdge m).a +
              t₁ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) by
              rw [← hxv₁]; abel]; abel
        rw [h1, show ((witnessHexagon.robotEdge m).a +
            t₁ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) -
            ((witnessHexagon.robotEdge m).a +
              t₂ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) =
            (t₁ - t₂) • (witnessHexagon.robotEdge m).dir by
              simp only [RobotEdge.dir_eq_sub]; module,
          hexEdge_dir_eq, smul_smul]
      have hsolve : inner ℝ (intPt nO) (intPt (hexDirZ (hexEdgeDirIdx m))) ≠ 0 → v₁ = v₂ :=
        fun hne => by
          rw [hvdiff, inner_smul_right] at hO_orth
          have h0 : (t₁ - t₂) * hexEdgeScale m = 0 := (mul_eq_zero.mp hO_orth).resolve_right hne
          rw [h0, zero_smul] at hvdiff; exact (sub_eq_zero.mp hvdiff).symm
      cases O with
      | vertex _ _ _ _ =>
          rcases hmO with ⟨fi, _, _, _, rfl⟩
          refine hsolve ?_
          rw [inner_intPt]; exact Int.cast_ne_zero.mpr (hex_cert_fn_dir fi (hexEdgeDirIdx m))
      | face F hF q' hq' =>
          exfalso
          rw [witnessHexagon.toRobot_faces] at hF
          have hFeq : F = witnessHexagon.robotFace := Finset.mem_singleton.mp hF
          subst hFeq
          rcases (witnessTetScene_mem_allVertices q').mp hq' with ⟨qi', rfl⟩
          rcases hv₁.2.2 with ⟨x', hx', hxv'⟩
          dsimp only at hxv'
          have hqy : wVert qi 1 = wVert qi' 1 := by
            have h1' := congrArg (fun p : Point3 => p 1) hxv₁
            have h2' := congrArg (fun p : Point3 => p 1) hxv'
            simp only [PiLp.add_apply, hexEdge_y_zero m hx₁', hex_face_y_eq_zero hx', zero_add]
              at h1' h2'
            exact h1'.symm.trans h2'
          have hqeq : qi = qi' := hex_wVert_y_inj hqy
          subst hqeq
          have hxx : x' = (witnessHexagon.robotEdge m).a +
              t₁ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a) :=
            add_right_cancel (hxv'.trans hxv₁.symm)
          rw [hxx] at hx'
          exact hex_edge_disjoint_face_relint hx₁' hx'
      | edge eB' heB' eC heC =>
          rcases hmO with ⟨m', ei, rfl, hea, heb, rfl⟩
          by_cases hd : hexEdgeDirIdx m' = hexEdgeDirIdx m
          · exfalso
            rcases hv₁.2.2 with ⟨y, ⟨x', hx', hxv'⟩, hy⟩
            dsimp only at hxv'
            have hdist : ‖((witnessHexagon.robotEdge m).a +
                t₁ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) - x'‖ <
                1 / 10 := by
              have := witnessTet_dist_lt (witnessTetScene_mem_body_of_vert hq)
                (witnessTetScene_mem_body_of_edge heC (ObstacleEdge.openSet_subset_toSet _ hy))
              rwa [show wVert qi - y = ((witnessHexagon.robotEdge m).a +
                  t₁ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) - x'
                  by rw [← hxv₁, ← hxv']; abel] at this
            have hm_eq : m = m' := by
              have hadj := hex_edges_near_adjacent hx₁' (RobotEdge.openSet_subset_toSet _ hx') hdist
              by_contra hne
              exact hex_adjacent_nonparallel hne (hadj.resolve_left hne) hd.symm
            subst hm_eq
            rw [RobotEdge.openSet_eq_openSegment,
              openSegment_eq_image'] at hx'; rcases hx' with ⟨t', _, rfl⟩
            rw [ObstacleEdge.openSet_eq_openSegment,
              openSegment_eq_image'] at hy; rcases hy with ⟨s, hs, hsy⟩
            dsimp only at hxv' hsy
            have hdiff_yx : y - wVert qi =
                ((t' - t₁) * hexEdgeScale m) • intPt (hexDirZ (hexEdgeDirIdx m)) := by
              rw [← hxv', ← hxv₁]
              have : ((witnessHexagon.robotEdge m).a +
                  t' • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a) + v₁) -
                  ((witnessHexagon.robotEdge m).a +
                  t₁ • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a) + v₁) =
                  (t' - t₁) • (witnessHexagon.robotEdge m).dir := by
                simp only [RobotEdge.dir_eq_sub]; module
              rw [this, hexEdge_dir_eq, smul_smul]
            by_cases hqa : qi = wEdgeA ei
            · subst hqa
              have hpar : s • eC.dir =
                  ((t' - t₁) * hexEdgeScale m) • intPt (hexDirZ (hexEdgeDirIdx m)) := by
                rw [← hdiff_yx, ← hsy]; simp only [ObstacleEdge.dir_eq_sub, hea]; module
              have hcr0 : cross3 eC.dir (intPt (hexDirZ (hexEdgeDirIdx m))) = 0 := by
                have := congrArg (fun z => cross3 z (intPt (hexDirZ (hexEdgeDirIdx m)))) hpar
                rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
                exact (smul_eq_zero.mp this).resolve_left hs.1.ne'
              rw [ObstacleEdge.dir_eq_sub, hea, heb] at hcr0
              simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
              exact intPt_ne_zero_of_ne (hex_cert_ed_dir ei (hexEdgeDirIdx m))
                ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
            · by_cases hqb : qi = wEdgeB ei
              · subst hqb
                have hpar : (s - 1) • eC.dir =
                    ((t' - t₁) * hexEdgeScale m) • intPt (hexDirZ (hexEdgeDirIdx m)) := by
                  rw [← hdiff_yx, ← hsy]; simp only [ObstacleEdge.dir_eq_sub, heb]; module
                have hcr0 : cross3 eC.dir (intPt (hexDirZ (hexEdgeDirIdx m))) = 0 := by
                  have := congrArg (fun z => cross3 z (intPt (hexDirZ (hexEdgeDirIdx m)))) hpar
                  rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
                  exact (smul_eq_zero.mp this).resolve_left (by linarith [hs.2])
                rw [ObstacleEdge.dir_eq_sub, hea, heb] at hcr0
                simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
                exact intPt_ne_zero_of_ne (hex_cert_ed_dir ei (hexEdgeDirIdx m))
                  ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
              · have hdet0 : det3 (wVert qi - eC.a) eC.dir
                    (intPt (hexDirZ (hexEdgeDirIdx m))) = 0 := by
                  have hsub : wVert qi - eC.a = s • eC.dir -
                      ((t' - t₁) * hexEdgeScale m) • intPt (hexDirZ (hexEdgeDirIdx m)) := by
                    rw [← hdiff_yx, ← hsy]; simp only [ObstacleEdge.dir_eq_sub]; abel
                  rw [hsub]
                  simp only [det3_eq_coords, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
                rw [hea, ObstacleEdge.dir_eq_sub, hea, heb] at hdet0
                simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_mid,
                  det3_intPt]
                  at hdet0
                exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
                  (Int.cast_ne_zero.mpr (hex_cert_vert_edge_dir ei qi hqa hqb (hexEdgeDirIdx m))))
                  hdet0
          · refine hsolve ?_
            rw [inner_intPt]
            refine Int.cast_ne_zero.mpr fun h0 => ?_
            have hcr := hex_cert_dir_cross_xz (hexEdgeDirIdx m') (hexEdgeDirIdx m)
            have hcy := hex_cert_dir_cross_y (hexEdgeDirIdx m') (hexEdgeDirIdx m) hd
            have hcalc : dotZ (crossZ (wEdgeDirZ ei) (hexDirZ (hexEdgeDirIdx m')))
                (hexDirZ (hexEdgeDirIdx m)) =
                (wEdgeDirZ ei).2.1 * (crossZ (hexDirZ (hexEdgeDirIdx m'))
                  (hexDirZ (hexEdgeDirIdx m))).2.1 := by
              have h1 := hcr.1; have h2 := hcr.2
              simp only [dotZ_eq, crossZ_eq] at h1 h2 ⊢
              linear_combination (wEdgeDirZ ei).1 * h1 + (wEdgeDirZ ei).2.2 * h2
            rw [hcalc] at h0
            have hy0 : (wEdgeDirZ ei).2.1 = 0 := (mul_eq_zero.mp h0).resolve_right hcy
            exact cube_cert_ax_ed ei 1 (by simp [dotZ_eq, hy0])

private lemma hex_no_two_distinct_singly_deg
    (D₁ D₂ : SinglyDegenerateSpec witnessHexagon.toRobot witnessTetScene) (hne : D₁ ≠ D₂)
    (v : Point3) (_ : IsFreePlacement witnessHexagon.toRobot.body witnessTetScene v)
    (h1 : RealizesStrictSinglyDeg D₁ v) (h2 : RealizesStrictSinglyDeg D₂ v) : False := by
  have hmixed : ∀ (p : Point3) (hp : p ∈ witnessHexagon.toRobot.vertices)
      (eC : ObstacleEdge) (heC : eC ∈ witnessTetScene.allEdges)
      (eB : RobotEdge) (heB : eB ∈ witnessHexagon.toRobot.edges)
      (q : Point3) (hq : q ∈ witnessTetScene.allVertices),
      p + v ∈ eC.openSet → q ∈ (· + v) '' eB.openSet → False := by
    intro p hp eC heC eB heB q hq hve hev
    rcases (mem_witnessHexagon_vertices p).mp hp with ⟨vi, rfl⟩
    rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
    rcases (mem_witnessHexagon_edges eB).mp heB with ⟨m, rfl⟩
    rcases (witnessTetScene_mem_allVertices q).mp hq with ⟨qi, rfl⟩
    rcases hev with ⟨x, hx, hxv⟩
    dsimp only at hxv
    have hdist : ‖embedXZ (witnessHexagon.verts vi) - x‖ < 1 / 10 := by
      have := witnessTet_dist_lt
        (witnessTetScene_mem_body_of_edge heC (ObstacleEdge.openSet_subset_toSet _ hve))
        (witnessTetScene_mem_body_of_vert hq)
      rwa [show (embedXZ (witnessHexagon.verts vi) + v) - wVert qi =
          embedXZ (witnessHexagon.verts vi) - x by rw [← hxv]; abel] at this
    have hinc := hex_vert_near_edge_incident (RobotEdge.openSet_subset_toSet _ hx) hdist
    rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hx; rcases hx with ⟨t, _, rfl⟩
    rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hve; rcases hve with ⟨s, hs,
      hse⟩
    dsimp only at hxv hse
    have hdiff_qe : wVert qi - eC.a = s • eC.dir +
        ((if vi = m then t else t - 1) * hexEdgeScale m) •
          intPt (hexDirZ (hexEdgeDirIdx m)) := by
      have ha_sub : embedXZ (witnessHexagon.verts vi) + v - eC.a = s • eC.dir := by
        rw [← hse, ObstacleEdge.dir_eq_sub]; abel
      have hb_sub : wVert qi - (embedXZ (witnessHexagon.verts vi) + v) =
          ((if vi = m then t else t - 1) * hexEdgeScale m) •
            intPt (hexDirZ (hexEdgeDirIdx m)) := by
        rw [← hxv, show ((witnessHexagon.robotEdge m).a +
            t • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a) + v) -
            (embedXZ (witnessHexagon.verts vi) + v) =
            ((witnessHexagon.robotEdge m).a +
            t • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) -
            embedXZ (witnessHexagon.verts vi) by abel]
        exact hex_edge_sub_vert hinc t
      rw [show wVert qi - eC.a = (embedXZ (witnessHexagon.verts vi) + v - eC.a) +
          (wVert qi - (embedXZ (witnessHexagon.verts vi) + v)) by abel, ha_sub, hb_sub]
    by_cases hqa : qi = wEdgeA ei
    · subst hqa
      rw [← hea, sub_self] at hdiff_qe
      have hpar : s • eC.dir =
          -(((if vi = m then t else t - 1) * hexEdgeScale m) •
            intPt (hexDirZ (hexEdgeDirIdx m))) := eq_neg_of_add_eq_zero_left hdiff_qe.symm
      have hcr0 : cross3 eC.dir (intPt (hexDirZ (hexEdgeDirIdx m))) = 0 := by
        have := congrArg (fun z => cross3 z (intPt (hexDirZ (hexEdgeDirIdx m)))) hpar
        rw [w_cross3_smul_left, ← neg_smul, w_cross3_smul_left, w_cross3_self, smul_zero] at this
        exact (smul_eq_zero.mp this).resolve_left hs.1.ne'
      rw [ObstacleEdge.dir_eq_sub, hea, heb] at hcr0
      simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
      exact intPt_ne_zero_of_ne (hex_cert_ed_dir ei (hexEdgeDirIdx m))
        ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
    · by_cases hqb : qi = wEdgeB ei
      · subst hqb
        have hpar : (1 - s) • eC.dir =
            ((if vi = m then t else t - 1) * hexEdgeScale m) •
              intPt (hexDirZ (hexEdgeDirIdx m)) := by
          have : eC.b - eC.a = eC.dir := rfl
          rw [← heb, this] at hdiff_qe
          have h1' : (1 - s) • eC.dir = eC.dir - s • eC.dir := by module
          rw [h1']; exact (congrArg (· - s • eC.dir) hdiff_qe).trans (by abel)
        have hcr0 : cross3 eC.dir (intPt (hexDirZ (hexEdgeDirIdx m))) = 0 := by
          have := congrArg (fun z => cross3 z (intPt (hexDirZ (hexEdgeDirIdx m)))) hpar
          rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
          exact (smul_eq_zero.mp this).resolve_left (by linarith [hs.2])
        rw [ObstacleEdge.dir_eq_sub, hea, heb] at hcr0
        simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
        exact intPt_ne_zero_of_ne (hex_cert_ed_dir ei (hexEdgeDirIdx m))
          ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
      · have hdet0 : det3 (wVert qi - eC.a) eC.dir (intPt (hexDirZ (hexEdgeDirIdx m))) = 0 := by
          rw [hdiff_qe]
          simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hea, ObstacleEdge.dir_eq_sub, hea, heb] at hdet0
        simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_mid,
          det3_intPt] at hdet0
        exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
          (Int.cast_ne_zero.mpr (hex_cert_vert_edge_dir ei qi hqa hqb (hexEdgeDirIdx m)))) hdet0
  cases D₁ with
  | vertexEdge p₁ hp₁ eC₁ heC₁ =>
      cases D₂ with
      | vertexEdge p₂ hp₂ eC₂ heC₂ =>
          rcases (mem_witnessHexagon_vertices p₁).mp hp₁ with ⟨i₁, rfl⟩
          rcases (mem_witnessHexagon_vertices p₂).mp hp₂ with ⟨i₂, rfl⟩
          have hdist : ‖embedXZ (witnessHexagon.verts i₁) -
              embedXZ (witnessHexagon.verts i₂)‖ < 1 / 10 := by
            have := witnessTet_dist_lt
              (witnessTetScene_mem_body_of_edge heC₁ (ObstacleEdge.openSet_subset_toSet _ h1))
              (witnessTetScene_mem_body_of_edge heC₂ (ObstacleEdge.openSet_subset_toSet _ h2))
            rwa [show (embedXZ (witnessHexagon.verts i₁) + v) -
                (embedXZ (witnessHexagon.verts i₂) + v) =
                embedXZ (witnessHexagon.verts i₁) - embedXZ (witnessHexagon.verts i₂) by abel]
              at this
          have hi : i₁ = i₂ := by by_contra h; exact hexVert_dist_ge h hdist
          subst hi
          have hene : eC₁ ≠ eC₂ := fun h => by subst h; exact hne rfl
          exact Set.disjoint_left.mp (witnessTetScene.allEdges_openSet_disjoint heC₁ heC₂ hene)
            h1 h2
      | edgeVertex eB heB q hq => exact hmixed p₁ hp₁ eC₁ heC₁ eB heB q hq h1 h2
  | edgeVertex eB₁ heB₁ q₁ hq₁ =>
      cases D₂ with
      | vertexEdge p₂ hp₂ eC₂ heC₂ => exact hmixed p₂ hp₂ eC₂ heC₂ eB₁ heB₁ q₁ hq₁ h2 h1
      | edgeVertex eB₂ heB₂ q₂ hq₂ =>
          rcases (mem_witnessHexagon_edges eB₁).mp heB₁ with ⟨m₁, rfl⟩
          rcases (mem_witnessHexagon_edges eB₂).mp heB₂ with ⟨m₂, rfl⟩
          rcases (witnessTetScene_mem_allVertices q₁).mp hq₁ with ⟨q1i, rfl⟩
          rcases (witnessTetScene_mem_allVertices q₂).mp hq₂ with ⟨q2i, rfl⟩
          rcases h1 with ⟨x₁, hx₁, hxv₁⟩; rcases h2 with ⟨x₂, hx₂, hxv₂⟩
          dsimp only at hxv₁ hxv₂
          have hqy : wVert q1i 1 = wVert q2i 1 := by
            have h1' := congrArg (fun p : Point3 => p 1) hxv₁
            have h2' := congrArg (fun p : Point3 => p 1) hxv₂
            simp only [PiLp.add_apply, hexEdge_y_zero m₁ (RobotEdge.openSet_subset_toSet _ hx₁),
              hexEdge_y_zero m₂ (RobotEdge.openSet_subset_toSet _ hx₂), zero_add] at h1' h2'
            exact h1'.symm.trans h2'
          have hqeq : q1i = q2i := hex_wVert_y_inj hqy
          subst hqeq
          have hxx : x₁ = x₂ := add_right_cancel (hxv₁.trans hxv₂.symm)
          have hmne : m₁ ≠ m₂ := fun h => by subst h; exact hne rfl
          exact hex_openEdges_disjoint hmne (hxx ▸ hx₁) hx₂

/-- **Joint General Position Witness for a Non-Square Fully-Parallel Hexagon** (`Theorem 3`,
`Lemma 9`, `Lemma 10`): `witnessHexagon.toRobot` and `witnessTetScene` satisfy all 17 standing
conditions of `InGeneralPosition`. -/
theorem witnessHexagon_inGeneralPosition :
    InGeneralPosition witnessHexagon.toRobot witnessTetScene where
  face_not_parallel_robotEdge := by
    intro T hT e he
    rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
    rcases (mem_witnessHexagon_edges e).mp he with ⟨m, rfl⟩
    rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc, hexEdge_dir_eq]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt,
      real_inner_smul_left, inner_smul_right, inner_intPt]
    intro h0
    simp only [mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hexEdgeScale_ne_zero,
      Int.cast_eq_zero] at h0
    exact hex_cert_fn_dir fi (hexEdgeDirIdx m) h0
  edge_not_parallel_robotEdge := by
    intro eC heC eB heB
    rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
    rcases (mem_witnessHexagon_edges eB).mp heB with ⟨m, rfl⟩
    rw [ObstacleEdge.dir_eq_sub, hea, heb, hexEdge_dir_eq]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt]
    intro h0
    simp only [smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
      hexEdgeScale_ne_zero] at h0
    exact intPt_ne_zero_of_ne (hex_cert_ed_dir ei (hexEdgeDirIdx m)) h0
  edge_not_parallel_robotFace := by
    intro e he F hF
    rcases (witnessTetScene_mem_allEdges e).mp he with ⟨ei, hea, heb⟩
    rw [witnessHexagon.toRobot_faces] at hF; rw [Finset.mem_singleton.mp hF]
    rw [FullyParallelPolygon.robotFace_normal, ObstacleEdge.dir_eq_sub, hea, heb,
      show e1 = intPt (axisZ 1) from by apply point3_ext <;> simp]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
    exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (cube_cert_ax_ed ei 1))
  face_not_parallel_robotFace := by
    intro T hT F hF
    rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
    rw [witnessHexagon.toRobot_faces] at hF; rw [Finset.mem_singleton.mp hF]
    rw [FullyParallelPolygon.robotFace_normal, ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc,
      show e1 = intPt (axisZ 1) from by apply point3_ext <;> simp]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt]
    exact smul_ne_zero (by norm_num) (smul_ne_zero (by norm_num)
      (intPt_ne_zero_of_ne (cube_cert_fn_cross_ax fi 1)))
  chord_not_parallel_face := by
    intro p₁ hp₁ p₂ hp₂ hne T hT
    rcases (mem_witnessHexagon_vertices p₁).mp hp₁ with ⟨i₁, rfl⟩
    rcases (mem_witnessHexagon_vertices p₂).mp hp₂ with ⟨i₂, rfl⟩
    rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
    have hine : i₁ ≠ i₂ := fun h => hne (by rw [h])
    rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc, hexVert_eq_intPt, hexVert_eq_intPt,
      intPt_sub]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt,
      real_inner_smul_left, inner_intPt]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (Int.cast_ne_zero.mpr (hex_cert_chord_fn fi i₁ i₂ hine)))
  distinct_face_slices_nonparallel := by
    intro F hF T₁ hT₁ T₂ hT₂ hne
    rw [witnessHexagon.toRobot_faces] at hF; rw [Finset.mem_singleton.mp hF]
    rcases (witnessTetScene_mem_allFaces T₁).mp hT₁ with ⟨f₁, ha1, hb1, hc1⟩
    rcases (witnessTetScene_mem_allFaces T₂).mp hT₂ with ⟨f₂, ha2, hb2, hc2⟩
    have hfne : f₁ ≠ f₂ := fun h => hne (by
      subst h; exact ObstacleTriangle.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
        (hc1.trans hc2.symm))
    rw [FullyParallelPolygon.robotFace_normal, ObstacleTriangle.normal_eq_cross3,
      ObstacleTriangle.normal_eq_cross3,
      ha1, hb1, hc1, ha2, hb2, hc2,
      show e1 = intPt (axisZ 1) from by apply point3_ext <;> simp]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt,
      w_det3_smul_left, w_det3_smul_mid, det3_intPt]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (cube_cert_face_slices 1 f₁ f₂ hfne)))))
  face_verts_distinct_height := by
    intro F hF T hT
    rw [witnessHexagon.toRobot_faces] at hF; rw [Finset.mem_singleton.mp hF]
    rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
    have hstep : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ →
        inner ℝ e1 (wVert q₁) ≠ inner ℝ e1 (wVert q₂) := fun q₁ q₂ hne heq => by
      rw [show e1 = intPt (axisZ 1) from by apply point3_ext <;> simp] at heq
      simp only [wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, inner_smul_right, inner_intPt] at heq
      have h1 : (dotZ (axisZ 1) (wVertZ q₁) : ℝ) = (dotZ (axisZ 1) (wVertZ q₂) : ℝ) := by linarith
      exact cube_cert_vert_height 1 q₁ q₂ hne (by exact_mod_cast h1)
    rw [FullyParallelPolygon.robotFace_normal, hTa, hTb, hTc]
    exact ⟨hstep _ _ (hex_wFaceVerts_distinct fi).1, hstep _ _ (hex_wFaceVerts_distinct fi).2.1,
      hstep _ _ (hex_wFaceVerts_distinct fi).2.2⟩
  three_vertex_plane_gp := by
    intro p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
    rcases (mem_witnessHexagon_vertices p₀).mp hp₀ with ⟨i₀, rfl⟩
    rcases (mem_witnessHexagon_vertices p₁).mp hp₁ with ⟨i₁, rfl⟩
    rcases (mem_witnessHexagon_vertices p₂).mp hp₂ with ⟨i₂, rfl⟩
    have h01' : i₀ ≠ i₁ := fun h => h01 (by rw [h])
    have h02' : i₀ ≠ i₂ := fun h => h02 (by rw [h])
    have h12' : i₁ ≠ i₂ := fun h => h12 (by rw [h])
    set c : ℤ := (crossZ (subZ (hexVertZ i₁) (hexVertZ i₀))
      (subZ (hexVertZ i₂) (hexVertZ i₀))).2.1
    have hc_ne : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hex_cert_three_vert_y i₀ i₁ i₂ h01' h02' h12')
    have hnB : cross3 (embedXZ (witnessHexagon.verts i₁) - embedXZ (witnessHexagon.verts i₀))
        (embedXZ (witnessHexagon.verts i₂) - embedXZ (witnessHexagon.verts i₀)) =
        (c : ℝ) • intPt (axisZ 1) := by
      rw [hexVert_eq_intPt, hexVert_eq_intPt, hexVert_eq_intPt, intPt_sub, intPt_sub, cross3_intPt]
      have hxz := hex_cert_three_vert_xz i₀ i₁ i₂
      apply point3_ext <;> simp [hxz.1, hxz.2, c]
    dsimp only
    rw [hnB]
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
      rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc]
      simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
        cross3_intPt]
      intro h0
      simp only [smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hc_ne] at h0
      exact intPt_ne_zero_of_ne (cube_cert_fn_cross_ax fi 1) h0
    · intro T₁ hT₁ T₂ hT₂ hne
      rcases (witnessTetScene_mem_allFaces T₁).mp hT₁ with ⟨f₁, ha1, hb1, hc1⟩
      rcases (witnessTetScene_mem_allFaces T₂).mp hT₂ with ⟨f₂, ha2, hb2, hc2⟩
      have hfne : f₁ ≠ f₂ := fun h => hne (by
        subst h; exact ObstacleTriangle.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
          (hc1.trans hc2.symm))
      rw [ObstacleTriangle.normal_eq_cross3, ObstacleTriangle.normal_eq_cross3, ha1, hb1, hc1, ha2,
        hb2, hc2]
      simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
        cross3_intPt,
        w_det3_smul_left, w_det3_smul_mid, w_det3_smul_right, det3_intPt]
      intro h0
      simp only [mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hc_ne,
        Int.cast_eq_zero] at h0
      exact cube_cert_face_slices 1 f₁ f₂ hfne h0
    · intro T hT
      rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
      have hstep : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ →
          inner ℝ ((c : ℝ) • intPt (axisZ 1)) (wVert q₁) ≠
          inner ℝ ((c : ℝ) • intPt (axisZ 1)) (wVert q₂) := fun q₁ q₂ hne heq => by
        simp only [wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, real_inner_smul_left, inner_smul_right,
          inner_intPt] at heq
        have h1 : (dotZ (axisZ 1) (wVertZ q₁) : ℝ) = (dotZ (axisZ 1) (wVertZ q₂) : ℝ) := by
          have h2 : (c : ℝ) * (dotZ (axisZ 1) (wVertZ q₁) : ℝ) =
              (c : ℝ) * (dotZ (axisZ 1) (wVertZ q₂) : ℝ) := by linarith
          exact mul_left_cancel₀ hc_ne h2
        exact cube_cert_vert_height 1 q₁ q₂ hne (by exact_mod_cast h1)
      rw [hTa, hTb, hTc]
      exact ⟨hstep _ _ (hex_wFaceVerts_distinct fi).1, hstep _ _ (hex_wFaceVerts_distinct fi).2.1,
        hstep _ _ (hex_wFaceVerts_distinct fi).2.2⟩
  edge_proj_nonparallel := by
    intro eB heB e₁ he₁ e₂ he₂ hne
    rcases (mem_witnessHexagon_edges eB).mp heB with ⟨m, rfl⟩
    rcases (witnessTetScene_mem_allEdges e₁).mp he₁ with ⟨ei₁, ha1, hb1⟩
    rcases (witnessTetScene_mem_allEdges e₂).mp he₂ with ⟨ei₂, ha2, hb2⟩
    have hene : ei₁ ≠ ei₂ := fun h => hne (by
      subst h; exact ObstacleEdge.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm))
    rw [ObstacleEdge.dir_eq_sub, ObstacleEdge.dir_eq_sub, ha1, hb1, ha2, hb2, hexEdge_dir_eq]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_mid, w_det3_smul_right,
      det3_intPt]
    intro h0
    simp only [mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hexEdgeScale_ne_zero,
      Int.cast_eq_zero] at h0
    exact hex_cert_edge_proj (hexEdgeDirIdx m) ei₁ ei₂ hene h0
  distinct_verts_distinct_face_plane := by
    intro F₁ hF₁ F₂ hF₂ _ q₁ hq₁ q₂ hq₂ hne
    rw [witnessHexagon.toRobot_faces] at hF₁ hF₂
    rw [Finset.mem_singleton.mp hF₁, Finset.mem_singleton.mp hF₂]
    rcases (witnessTetScene_mem_allVertices q₁).mp hq₁ with ⟨q1i, rfl⟩
    rcases (witnessTetScene_mem_allVertices q₂).mp hq₂ with ⟨q2i, rfl⟩
    have hqne : q1i ≠ q2i := fun h => hne (by rw [h])
    intro heq
    rw [FullyParallelPolygon.robotFace_normal, FullyParallelPolygon.robotFace_origin, sub_zero,
      sub_zero, show e1 = intPt (axisZ 1) from by apply point3_ext <;> simp]
      at heq
    simp only [wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, inner_smul_right, inner_intPt] at heq
    have h1 : (dotZ (axisZ 1) (wVertZ q1i) : ℝ) = (dotZ (axisZ 1) (wVertZ q2i) : ℝ) := by linarith
    exact cube_cert_vert_height 1 q1i q2i hqne (by exact_mod_cast h1)
  three_vertex_unique := by
    intro p₀ hp₀ p₁ hp₁ _ _ h01 _ _ T₀ hT₀ T₁ hT₁ _ _ _ _ _ v₁ hv₁
    exfalso
    rcases (mem_witnessHexagon_vertices p₀).mp hp₀ with ⟨i₀, rfl⟩
    rcases (mem_witnessHexagon_vertices p₁).mp hp₁ with ⟨i₁, rfl⟩
    have hine : i₀ ≠ i₁ := fun h => h01 (by rw [h])
    have hdist := witnessTet_dist_lt (witnessTetScene_mem_body_of_face hT₀ hv₁.1)
      (witnessTetScene_mem_body_of_face hT₁ hv₁.2.1)
    rw [show (embedXZ (witnessHexagon.verts i₀) + v₁) - (embedXZ (witnessHexagon.verts i₁) + v₁) =
        embedXZ (witnessHexagon.verts i₀) - embedXZ (witnessHexagon.verts i₁) by abel] at hdist
    exact hexVert_dist_ge hine hdist
  three_strict_generic_unique := hex_three_strict_unique
  singly_deg_generic_unique := hex_singly_deg_generic_unique
  no_four_strict_generic := hex_no_four_strict
  parallel_edges_not_same_obstacle_edge := by
    intro e₁ he₁ e₂ he₂ hne hpar eC heC
    rcases (mem_witnessHexagon_edges e₁).mp he₁ with ⟨m₁, rfl⟩
    rcases (mem_witnessHexagon_edges e₂).mp he₂ with ⟨m₂, rfl⟩
    rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
    have hmne : m₁ ≠ m₂ := fun h => hne (by rw [h])
    have hdir_eq : hexEdgeDirIdx m₁ = hexEdgeDirIdx m₂ := by
      by_contra hdne
      rw [areParallel3_iff, hexEdge_dir_eq, hexEdge_dir_eq, w_cross3_smul_left, w_cross3_smul_right,
        cross3_intPt] at hpar
      have h0 : intPt (crossZ (hexDirZ (hexEdgeDirIdx m₁)) (hexDirZ (hexEdgeDirIdx m₂))) = 0 :=
        (smul_eq_zero.mp ((smul_eq_zero.mp hpar).resolve_left
          (hexEdgeScale_ne_zero m₁))).resolve_left (hexEdgeScale_ne_zero m₂)
      have hy0 := congrArg (fun p : Point3 => p 1) h0
      simp only [intPt_one, PiLp.zero_apply] at hy0
      exact hex_cert_dir_cross_y _ _ hdne (Int.cast_eq_zero.mp hy0)
    rw [hexEdge_a_eq, hexEdge_a_eq, intPt_sub, hexEdge_dir_eq, ObstacleEdge.dir_eq_sub, hea, heb]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_mid, w_det3_smul_right, det3_intPt]
    intro h0
    simp only [mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hexEdgeScale_ne_zero,
      Int.cast_eq_zero] at h0
    exact hex_cert_par_edges m₁ m₂ hmne hdir_eq ei h0
  nonparallel_edges_contact_planes_nonparallel := by
    intro eB₁ heB₁ eB₂ heB₂ hnp eC₁ heC₁ eC₂ heC₂
    rcases (mem_witnessHexagon_edges eB₁).mp heB₁ with ⟨m₁, rfl⟩
    rcases (mem_witnessHexagon_edges eB₂).mp heB₂ with ⟨m₂, rfl⟩
    rcases (witnessTetScene_mem_allEdges eC₁).mp heC₁ with ⟨ei₁, ha1, hb1⟩
    rcases (witnessTetScene_mem_allEdges eC₂).mp heC₂ with ⟨ei₂, ha2, hb2⟩
    have hdne : hexEdgeDirIdx m₁ ≠ hexEdgeDirIdx m₂ := fun heq => hnp (by
      rw [areParallel3_iff, hexEdge_dir_eq, hexEdge_dir_eq, heq, w_cross3_smul_left,
        w_cross3_smul_right, w_cross3_self, smul_zero, smul_zero])
    rw [ObstacleEdge.dir_eq_sub, ObstacleEdge.dir_eq_sub, ha1, hb1, ha2, hb2, hexEdge_dir_eq,
      hexEdge_dir_eq]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt]
    intro h0
    simp only [smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
      hexEdgeScale_ne_zero] at h0
    exact intPt_ne_zero_of_ne (hex_cert_nonpar_edge_planes _ _ hdne ei₁ ei₂) h0
  no_two_distinct_singly_deg := hex_no_two_distinct_singly_deg

end

end Papers.arxiv_2510_22386
