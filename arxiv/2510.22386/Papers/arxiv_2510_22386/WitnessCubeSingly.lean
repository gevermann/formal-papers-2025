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

public import Papers.arxiv_2510_22386.WitnessTet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singly-Degenerate General Position Witnesses for the Unit Cube

This module proves the stronger (freeness-independent) singly-degenerate general-position
properties for `unitCubeRobot` against `witnessTetScene`:

* `witnessCube_singly_deg_generic_unique_strong`
* `witnessCube_no_two_distinct_singly_deg_strong`

Because neither proof uses `IsFreePlacement`, both transfer directly to `unitSquareRobot` via its
subcomplex embedding into `unitCubeRobot`.
-/

namespace Papers.arxiv_2510_22386

open Set

public section

private lemma cubeEdge_coord_bit {ax k : Fin 3} {u w : Fin 2} {x : Point3}
    (hxn : x (axisNext ax) = bitVal u) (hxp : x (axisPrev ax) = bitVal w) (hk : k ≠ ax) :
    x k = 0 ∨ x k = 1 := by
  have hcases : ∀ a b : Fin 3, b ≠ a → b = axisNext a ∨ b = axisPrev a := by decide
  rcases hcases ax k hk with rfl | rfl
  · rw [hxn]; exact bitVal_eq_zero_or_one u
  · rw [hxp]; exact bitVal_eq_zero_or_one w

/-- Stronger singly-degenerate uniqueness for `unitCubeRobot` on `witnessTetScene` (holds without
assuming `IsFreePlacement`, so it transfers directly to `unitSquareRobot`). -/
theorem witnessCube_singly_deg_generic_unique_strong
    (D : SinglyDegenerateSpec unitCubeRobot witnessTetScene)
    (O : GenericContactSpec unitCubeRobot witnessTetScene) :
    {v : Point3 | RealizesClosedSinglyDeg D v ∧ RealizesStrictContact O v}.Subsingleton := by
  intro v₁ hv₁ v₂ hv₂
  have hO_orth : ∀ (N : Point3),
      (match O with
       | .vertex _ _ T _ => N = T.normal
       | .edge eB _ eC _ => N = cross3 eC.dir eB.dir
       | .face F _ _ _ => N = F.normal) →
      inner ℝ N (v₂ - v₁) = 0 := by
    intro N hN
    cases O with
    | vertex p hp T hT =>
        subst hN
        have hplane : ∀ v, p + v ∈ T.relint → inner ℝ T.normal ((p + v) - T.a) = 0 := by
          rintro v ⟨u1, u2, u3, _, _, _, hs, hEq⟩
          have : (p + v) - T.a = u2 • (T.b - T.a) + u3 • (T.c - T.a) := by
            rw [hEq, show u1 = 1 - u2 - u3 by linarith]; module
          rw [this, inner_add_right, inner_smul_right, inner_smul_right,
            ObstacleTriangle.normal_eq_cross3,
            inner_cross3_left, inner_cross3_right]; ring
        have h1 := hplane v₁ hv₁.2; have h2 := hplane v₂ hv₂.2
        rw [show v₂ - v₁ = ((p + v₂) - T.a) - ((p + v₁) - T.a) by abel, inner_sub_right, h2, h1,
          sub_self]
    | edge eB heB eC heC =>
        subst hN
        have hplane : ∀ v, (((· + v) '' eB.openSet) ∩ eC.openSet).Nonempty →
            inner ℝ (cross3 eC.dir eB.dir) (v - (eC.a - eB.a)) = 0 := by
          rintro v ⟨y, ⟨x, hx, hxv⟩, hy⟩
          rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hx
          rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy
          rcases hx with ⟨t, _, rfl⟩; rcases hy with ⟨s, _, hsy⟩
          have hsub : v - (eC.a - eB.a) = s • eC.dir - t • eB.dir := by
            have hEq : eB.a + t • eB.dir + v = eC.a + s • eC.dir := hxv.trans hsy.symm
            have h1 := congrArg (· - (eC.a + t • eB.dir)) hEq
            have hl : (eB.a + t • eB.dir + v) - (eC.a + t • eB.dir) = v - (eC.a - eB.a) := by abel
            have hr : (eC.a + s • eC.dir) - (eC.a + t • eB.dir) = s • eC.dir - t • eB.dir := by abel
            rw [← hl, ← hr]; exact h1
          rw [hsub, inner_sub_right, inner_smul_right, inner_smul_right, inner_cross3_left,
            inner_cross3_right]; ring
        have h1 := hplane v₁ hv₁.2; have h2 := hplane v₂ hv₂.2
        rw [show v₂ - v₁ = (v₂ - (eC.a - eB.a)) - (v₁ - (eC.a - eB.a)) by abel, inner_sub_right,
          h2, h1, sub_self]
    | face F hF q hq =>
        subst hN
        rcases hv₁.2 with ⟨x₁, hx₁, hxv₁⟩; rcases hv₂.2 with ⟨x₂, hx₂, hxv₂⟩
        dsimp only at hxv₁ hxv₂
        have h1 := F.subset_plane x₁ (F.relint_subset hx₁)
        have h2 := F.subset_plane x₂ (F.relint_subset hx₂)
        have hsub : v₂ - v₁ = (x₁ - F.origin) - (x₂ - F.origin) := by
          have : x₁ + v₁ = x₂ + v₂ := hxv₁.trans hxv₂.symm
          have h3 := congrArg (· - (x₂ + v₁)) this
          have hl : (x₁ + v₁) - (x₂ + v₁) = (x₁ - F.origin) - (x₂ - F.origin) := by abel
          have hr : (x₂ + v₂) - (x₂ + v₁) = v₂ - v₁ := by abel
          rw [← hl, ← hr]; exact h3.symm
        rw [hsub, inner_sub_right, h1, h2, sub_self]
  cases D with
  | vertexEdge p hp eC heC =>
      rcases (mem_unitCubeRobot_vertices p).mp hp with ⟨bi, bj, bk, rfl⟩
      rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
      have hv1e : cubeVert bi bj bk + v₁ ∈ eC.toSet := hv₁.1
      have hv2e : cubeVert bi bj bk + v₂ ∈ eC.toSet := hv₂.1
      rw [ObstacleEdge.toSet_eq_segment, segment_eq_image'] at hv1e hv2e
      rcases hv1e with ⟨s₁, hs₁, hs₁_eq⟩; rcases hv2e with ⟨s₂, hs₂, hs₂_eq⟩
      dsimp only at hs₁_eq hs₂_eq
      have hvdiff : v₂ - v₁ = (s₂ - s₁) • eC.dir := by
        have h1 : (cubeVert bi bj bk + v₂) - (cubeVert bi bj bk + v₁) =
            (eC.a + s₂ • eC.dir) - (eC.a + s₁ • eC.dir) := by
          rw [← hs₂_eq, ← hs₁_eq]; rfl
        have hl : (cubeVert bi bj bk + v₂) - (cubeVert bi bj bk + v₁) = v₂ - v₁ := by abel
        have hr : (eC.a + s₂ • eC.dir) - (eC.a + s₁ • eC.dir) = (s₂ - s₁) • eC.dir := by module
        rw [← hl, ← hr]; exact h1
      have hsolve : ∀ N, inner ℝ N (v₂ - v₁) = 0 → inner ℝ N eC.dir ≠ 0 → v₁ = v₂ := by
        intro N h0 hne
        rw [hvdiff, inner_smul_right] at h0
        have hs : s₂ - s₁ = 0 := (mul_eq_zero.mp h0).resolve_right hne
        rw [hs, zero_smul] at hvdiff
        exact (sub_eq_zero.mp hvdiff).symm
      cases O with
      | vertex p' hp' T hT =>
          rcases (mem_unitCubeRobot_vertices p').mp hp' with ⟨bi', bj', bk', rfl⟩
          rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
          have hp_eq : cubeVert bi bj bk = cubeVert bi' bj' bk' := by
            have h1 := witnessTetScene_mem_body_of_edge heC hv₁.1
            have h2 := witnessTetScene_mem_body_of_face hT (T.relint_subset_toSet hv₁.2)
            have hdist := witnessTet_dist_lt h1 h2
            have hd : (cubeVert bi bj bk + v₁) - (cubeVert bi' bj' bk' + v₁) =
                cubeVert bi bj bk - cubeVert bi' bj' bk' := by abel
            rw [hd] at hdist
            have hc : ∀ k : Fin 3, cubeVert bi bj bk k = cubeVert bi' bj' bk' k := fun k => by
              have hle : |cubeVert bi bj bk k - cubeVert bi' bj' bk' k| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (cubeVert bi bj bk - cubeVert bi' bj' bk') k).trans_lt
                  hdist
                simpa [Real.norm_eq_abs] using this
              have ha : cubeVert bi bj bk k = 0 ∨ cubeVert bi bj bk k = 1 := by
                fin_cases k <;> simp [bitVal_eq_zero_or_one]
              have hb : cubeVert bi' bj' bk' k = 0 ∨ cubeVert bi' bj' bk' k = 1 := by
                fin_cases k <;> simp [bitVal_eq_zero_or_one]
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hle ⊢ <;>
                norm_num at hle
            exact point3_ext (hc 0) (hc 1) (hc 2)
          have hTnorm_e : inner ℝ T.normal eC.dir = 0 → False := by
            intro hpar
            have hmem1 : cubeVert bi bj bk + v₁ ∈ T.relint := hp_eq ▸ hv₁.2
            rcases hmem1 with ⟨u1, u2, u3, hu1, hu2, hu3, hsum, hEq⟩
            have hd0 : dotZ (wFaceNormZ fi) (wEdgeDirZ ei) = 0 := by
              rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc, ObstacleEdge.dir_eq_sub, hea,
                heb] at hpar
              simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
                cross3_intPt, real_inner_smul_left, inner_smul_right, inner_intPt] at hpar
              have h1 : (dotZ (wFaceNormZ fi) (wEdgeDirZ ei) : ℝ) = 0 := by
                change _ = 0 at hpar
                have h2 : ((1000 : ℝ)⁻¹ * (1000 : ℝ)⁻¹ * (1000 : ℝ)⁻¹) *
                    (dotZ (wFaceNormZ fi) (wEdgeDirZ ei) : ℝ) = 0 := by
                  simp only [wFaceNormZ_eq, wEdgeDirZ_eq]
                  linarith
                exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
              exact_mod_cast h1
            have hsub_verts : (wEdgeA ei = (wFaceVerts fi).1 ∨ wEdgeA ei = (wFaceVerts fi).2.1 ∨
                wEdgeA ei = (wFaceVerts fi).2.2) ∧
                (wEdgeB ei = (wFaceVerts fi).1 ∨ wEdgeB ei = (wFaceVerts fi).2.1 ∨
                wEdgeB ei = (wFaceVerts fi).2.2) :=
              wFace_edge_sub_verts fi ei hd0
            have hpt : (1 - s₁) • eC.a + s₁ • eC.b = u1 • T.a + u2 • T.b + u3 • T.c := by
              rw [← hEq, ← hs₁_eq]; module
            have hcontra : ∀ (p q r : Point3) (a1 a2 b1 b2 b3 : ℝ),
                cross3 (q - p) (r - p) ≠ 0 → a1 + a2 = 1 → b1 + b2 + b3 = 1 → 0 < b3 →
                a1 • p + a2 • q = b1 • p + b2 • q + b3 • r → False := by
              intro p q r a1 a2 b1 b2 b3 hnc ha12 hb123 hb3 hcomb
              have h0 : (b2 - a2) • (q - p) + b3 • (r - p) = 0 := by
                have h1 : (b1 • p + b2 • q + b3 • r) - (a1 • p + a2 • q) = 0 :=
                  sub_eq_zero.mpr hcomb.symm
                have h2 : (b1 • p + b2 • q + b3 • r) - (a1 • p + a2 • q) =
                    (b2 - a2) • (q - p) + b3 • (r - p) := by
                  rw [show a1 = 1 - a2 by linarith, show b1 = 1 - b2 - b3 by linarith]; module
                rwa [h2] at h1
              have hcr := congrArg (cross3 (q - p)) h0
              rw [w_cross3_zero_right, w_cross3_add_right, w_cross3_smul_right,
                w_cross3_smul_right, w_cross3_self, smul_zero, zero_add] at hcr
              exact hnc ((smul_eq_zero.mp hcr).resolve_left hb3.ne')
            have hnc : cross3 (T.b - T.a) (T.c - T.a) ≠ 0 := T.hnoncol
            have hnc_ac : cross3 (T.c - T.a) (T.b - T.a) ≠ 0 := fun h => hnc (by
              rw [cross3_anticomm, neg_eq_zero] at h; exact h)
            have hnc_bc : cross3 (T.c - T.b) (T.a - T.b) ≠ 0 := fun h => hnc (by
              have : cross3 (T.c - T.b) (T.a - T.b) = cross3 (T.b - T.a) (T.c - T.a) := by
                apply point3_ext <;> simp ; all_goals ring
              exact this ▸ h)
            have hEa : eC.a = T.a ∨ eC.a = T.b ∨ eC.a = T.c := by
              rw [hea, hTa, hTb, hTc]
              rcases hsub_verts.1 with h | h | h <;> simp [h]
            have hEb : eC.b = T.a ∨ eC.b = T.b ∨ eC.b = T.c := by
              rw [heb, hTa, hTb, hTc]
              rcases hsub_verts.2 with h | h | h <;> simp [h]
            rcases hEa with h1 | h1 | h1 <;> rcases hEb with h2 | h2 | h2
            · exact eC.hne (h1.trans h2.symm)
            · exact hcontra T.a T.b T.c (1 - s₁) s₁ u1 u2 u3 hnc (by ring) hsum hu3
                (by simpa [h1, h2] using hpt)
            · exact hcontra T.a T.c T.b (1 - s₁) s₁ u1 u3 u2 hnc_ac (by ring) (by linarith) hu2
                (by rw [h1, h2] at hpt; convert hpt using 1; abel)
            · exact hcontra T.a T.b T.c s₁ (1 - s₁) u1 u2 u3 hnc (by ring) hsum hu3
                (by rw [h1, h2] at hpt; convert hpt using 1; abel)
            · exact eC.hne (h1.trans h2.symm)
            · exact hcontra T.b T.c T.a (1 - s₁) s₁ u2 u3 u1 hnc_bc (by ring) (by linarith) hu1
                (by rw [h1, h2] at hpt; convert hpt using 1; abel)
            · exact hcontra T.a T.c T.b s₁ (1 - s₁) u1 u3 u2 hnc_ac (by ring) (by linarith) hu2
                (by rw [h1, h2] at hpt; convert hpt using 1 <;> abel)
            · exact hcontra T.b T.c T.a s₁ (1 - s₁) u2 u3 u1 hnc_bc (by ring) (by linarith) hu1
                (by rw [h1, h2] at hpt; convert hpt using 1 <;> abel)
            · exact eC.hne (h1.trans h2.symm)
          by_cases hpar : inner ℝ T.normal eC.dir = 0
          · exact absurd hpar hTnorm_e
          · exact hsolve T.normal (hO_orth T.normal rfl) hpar
      | edge eB heB eC' heC' =>
          rcases (mem_unitCubeRobot_edges eB).mp heB with ⟨ax, u, w, rfl⟩
          rcases (witnessTetScene_mem_allEdges eC').mp heC' with ⟨ei', hea', heb'⟩
          by_cases hei_eq : ei = ei'
          · subst hei_eq
            have heCeq : eC' = eC := ObstacleEdge.ext (hea'.trans hea.symm) (heb'.trans heb.symm)
            subst eC'
            rcases hv₁.2 with ⟨y, ⟨x, hx, hxv⟩, hy⟩
            dsimp only at hxv
            have h1 := witnessTetScene_mem_body_of_edge heC hv₁.1
            have h2 := witnessTetScene_mem_body_of_edge heC (ObstacleEdge.openSet_subset_toSet _ hy)
            have hdist := witnessTet_dist_lt h1 h2
            have hd : (cubeVert bi bj bk + v₁) - y = cubeVert bi bj bk - x := by rw [← hxv]; abel
            rw [hd] at hdist
            rcases (mem_cubeEdge_openSet_iff ax u w x).mp hx with ⟨hxax, hxn, hxp⟩
            have hc : ∀ k : Fin 3, k ≠ ax → cubeVert bi bj bk k = x k := fun k hk => by
              have hle : |cubeVert bi bj bk k - x k| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (cubeVert bi bj bk - x) k).trans_lt hdist
                simpa [Real.norm_eq_abs] using this
              have ha : cubeVert bi bj bk k = 0 ∨ cubeVert bi bj bk k = 1 := by
                fin_cases k <;> simp [bitVal_eq_zero_or_one]
              have hb : x k = 0 ∨ x k = 1 := cubeEdge_coord_bit hxn hxp hk
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hle ⊢ <;>
                norm_num at hle
            have hdiff_x :
                x - cubeVert bi bj bk = (x ax - cubeVert bi bj bk ax) • cubeAxisVec ax := by
              apply point3_ext_axis ax
              · simp [cubeAxisVec_apply_self]
              · simp [cubeAxisVec_apply_ne (axisNext_ne ax), hc _ (axisNext_ne ax)]
              · simp [cubeAxisVec_apply_ne (axisPrev_ne ax), hc _ (axisPrev_ne ax)]
            have hxt_ne : x ax - cubeVert bi bj bk ax ≠ 0 := by
              have ha : cubeVert bi bj bk ax = 0 ∨ cubeVert bi bj bk ax = 1 := by
                fin_cases ax <;> simp [bitVal_eq_zero_or_one]
              rcases ha with h0 | h0 <;> rw [h0] <;> linarith [hxax.1, hxax.2]
            rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy
            rcases hy with ⟨s', _, hs'⟩
            dsimp only at hs'
            have hpar : (s' - s₁) • eC.dir = (x ax - cubeVert bi bj bk ax) • cubeAxisVec ax := by
              have : y - (cubeVert bi bj bk + v₁) = x - cubeVert bi bj bk := by rw [← hxv]; abel
              rw [hdiff_x, ← hs', ← hs₁_eq] at this
              have hl : (eC.a + s' • (eC.b - eC.a)) - (eC.a + s₁ • (eC.b - eC.a)) =
                  (s' - s₁) • eC.dir := by simp only [ObstacleEdge.dir_eq_sub]; module
              rwa [hl] at this
            have hcr0 : cross3 eC.dir (cubeAxisVec ax) = 0 := by
              have hsne : s' - s₁ ≠ 0 := by
                intro h0; rw [h0, zero_smul] at hpar
                exact hxt_ne ((smul_eq_zero.mp hpar.symm).resolve_right (cubeAxisVec_ne_zero ax))
              have := congrArg (fun z => cross3 z (cubeAxisVec ax)) hpar
              rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
              exact (smul_eq_zero.mp this).resolve_left hsne
            rw [ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt] at hcr0
            simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
            exact absurd ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
              (intPt_ne_zero_of_ne (cube_cert_ed_ax ei ax))
          · refine hsolve (cross3 eC'.dir (cubeEdge ax u w).dir) (hO_orth _ rfl) ?_
            rw [cubeEdge_dir, cubeAxisVec_eq_intPt, ObstacleEdge.dir_eq_sub,
              ObstacleEdge.dir_eq_sub,
              hea, heb, hea', heb']
            change det3 _ _ _ ≠ 0
            simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_right,
              det3_intPt]
            have hcyc : det3Z (wEdgeDirZ ei') (axisZ ax) (wEdgeDirZ ei) =
                -det3Z (wEdgeDirZ ei') (wEdgeDirZ ei) (axisZ ax) := by
              simp only [det3Z_eq, dotZ_eq, crossZ_eq]; ring
            have hne := cube_cert_edge_proj ax ei' ei (Ne.symm hei_eq)
            exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
              (Int.cast_ne_zero.mpr (by
                change det3Z (wEdgeDirZ ei') (axisZ ax) (wEdgeDirZ ei) ≠ 0
                rw [hcyc]; exact neg_ne_zero.mpr hne)))
      | face F hF q hq =>
          rcases (mem_unitCubeRobot_faces F).mp hF with ⟨ax, side, rfl⟩
          refine hsolve (cubeFace ax side).normal (hO_orth _ rfl) ?_
          change inner ℝ (cubeAxisVec ax) eC.dir ≠ 0
          rw [cubeAxisVec_eq_intPt, ObstacleEdge.dir_eq_sub, hea, heb]
          simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
          exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (cube_cert_ax_ed ei ax))
  | edgeVertex eB heB q hq =>
      rcases (mem_unitCubeRobot_edges eB).mp heB with ⟨ax, u, w, rfl⟩
      rcases (witnessTetScene_mem_allVertices q).mp hq with ⟨qi, rfl⟩
      rcases hv₁.1 with ⟨x₁, hx₁, hxv₁⟩; rcases hv₂.1 with ⟨x₂, hx₂, hxv₂⟩
      dsimp only at hxv₁ hxv₂
      rcases (mem_cubeEdge_toSet_iff ax u w x₁).mp hx₁ with ⟨_, h1n, h1p⟩
      rcases (mem_cubeEdge_toSet_iff ax u w x₂).mp hx₂ with ⟨_, h2n, h2p⟩
      have hvdiff : v₂ - v₁ = (x₁ ax - x₂ ax) • cubeAxisVec ax := by
        have h1 : x₁ - x₂ = v₂ - v₁ := by
          have : x₁ + v₁ = x₂ + v₂ := hxv₁.trans hxv₂.symm
          have h3 := congrArg (· - (x₂ + v₁)) this
          have hl : (x₁ + v₁) - (x₂ + v₁) = x₁ - x₂ := by abel
          have hr : (x₂ + v₂) - (x₂ + v₁) = v₂ - v₁ := by abel
          rw [← hl, ← hr]; exact h3
        rw [← h1]
        apply point3_ext_axis ax
        · simp [cubeAxisVec_apply_self]
        · simp [cubeAxisVec_apply_ne (axisNext_ne ax), h1n, h2n]
        · simp [cubeAxisVec_apply_ne (axisPrev_ne ax), h1p, h2p]
      have hsolve : ∀ N, inner ℝ N (v₂ - v₁) = 0 → inner ℝ N (cubeAxisVec ax) ≠ 0 → v₁ = v₂ := by
        intro N h0 hne
        rw [hvdiff, inner_smul_right] at h0
        have hs : x₁ ax - x₂ ax = 0 := (mul_eq_zero.mp h0).resolve_right hne
        rw [hs, zero_smul] at hvdiff
        exact (sub_eq_zero.mp hvdiff).symm
      cases O with
      | vertex p hp T hT =>
          rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
          refine hsolve T.normal (hO_orth T.normal rfl) ?_
          rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc, cubeAxisVec_eq_intPt]
          simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
            cross3_intPt, real_inner_smul_left, inner_intPt]
          exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
            (Int.cast_ne_zero.mpr (cube_cert_fn_ax fi ax)))
      | edge eB' heB' eC heC =>
          rcases (mem_unitCubeRobot_edges eB').mp heB' with ⟨ax', u', w', rfl⟩
          rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
          by_cases hax : ax' = ax
          · subst ax'
            rcases hv₁.2 with ⟨y, ⟨x', hx', hxv'⟩, hy⟩
            dsimp only at hxv'
            have hq_b := witnessTetScene_mem_body_of_vert hq
            have hy_b := witnessTetScene_mem_body_of_edge heC
              (ObstacleEdge.openSet_subset_toSet eC hy)
            have hdist := witnessTet_dist_lt hq_b hy_b
            have hd : wVert qi - y = x₁ - x' := by rw [← hxv₁, ← hxv']; abel
            rw [hd] at hdist
            rcases (mem_cubeEdge_openSet_iff ax u' w' x').mp hx' with ⟨_, hxn', hxp'⟩
            have hu_eq : u' = u := by
              have hle : |bitVal u - bitVal u'| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (x₁ - x') (axisNext ax)).trans_lt hdist
                simpa [Real.norm_eq_abs, h1n, hxn'] using this
              fin_cases u <;> fin_cases u' <;> simp  at hle ⊢ <;> norm_num at hle
            have hw_eq : w' = w := by
              have hle : |bitVal w - bitVal w'| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (x₁ - x') (axisPrev ax)).trans_lt hdist
                simpa [Real.norm_eq_abs, h1p, hxp'] using this
              fin_cases w <;> fin_cases w' <;> simp  at hle ⊢ <;> norm_num at hle
            subst u'; subst w'
            have hdiff_yx : y - wVert qi = (x' ax - x₁ ax) • cubeAxisVec ax := by
              rw [← hxv', ← hxv₁, show (x' + v₁) - (x₁ + v₁) = x' - x₁ by abel]
              apply point3_ext_axis ax
              · simp [cubeAxisVec_apply_self]
              · simp [cubeAxisVec_apply_ne (axisNext_ne ax), hxn', h1n]
              · simp [cubeAxisVec_apply_ne (axisPrev_ne ax), hxp', h1p]
            rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy
            rcases hy with ⟨s, hs, hsy⟩
            dsimp only at hsy
            by_cases hqa : qi = wEdgeA ei
            · subst hqa
              have hpar : s • eC.dir = (x' ax - x₁ ax) • cubeAxisVec ax := by
                rw [← hdiff_yx, ← hsy]; simp only [ObstacleEdge.dir_eq_sub, hea]; module
              have hcr0 : cross3 eC.dir (cubeAxisVec ax) = 0 := by
                have := congrArg (fun z => cross3 z (cubeAxisVec ax)) hpar
                rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
                exact (smul_eq_zero.mp this).resolve_left hs.1.ne'
              rw [ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt] at hcr0
              simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
              exact absurd ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
                (intPt_ne_zero_of_ne (cube_cert_ed_ax ei ax))
            · by_cases hqb : qi = wEdgeB ei
              · subst hqb
                have hpar : (s - 1) • eC.dir = (x' ax - x₁ ax) • cubeAxisVec ax := by
                  rw [← hdiff_yx, ← hsy]; simp only [ObstacleEdge.dir_eq_sub, heb]; module
                have hcr0 : cross3 eC.dir (cubeAxisVec ax) = 0 := by
                  have := congrArg (fun z => cross3 z (cubeAxisVec ax)) hpar
                  rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
                  exact (smul_eq_zero.mp this).resolve_left (by linarith [hs.2])
                rw [ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt] at hcr0
                simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
                exact absurd ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
                  (intPt_ne_zero_of_ne (cube_cert_ed_ax ei ax))
              · exfalso
                have hdet0 : det3 (wVert qi - eC.a) eC.dir (cubeAxisVec ax) = 0 := by
                  have hsub : wVert qi - eC.a =
                      s • eC.dir - (x' ax - x₁ ax) • cubeAxisVec ax := by
                    have h1 : y - eC.a = s • eC.dir := by
                      rw [← hsy]; simp only [ObstacleEdge.dir_eq_sub]; abel
                    rw [show wVert qi - eC.a = (y - eC.a) - (y - wVert qi) by abel, h1, hdiff_yx]
                  rw [hsub]; simp only [det3_eq_coords, PiLp.sub_apply, PiLp.smul_apply,
                    smul_eq_mul]; ring
                rw [hea, ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt] at hdet0
                simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_mid,
                  det3_intPt] at hdet0
                exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
                  (Int.cast_ne_zero.mpr (cube_cert_vert_edge_axis ei qi hqa hqb ax))) hdet0
          · refine hsolve (cross3 eC.dir (cubeEdge ax' u' w').dir) (hO_orth _ rfl) ?_
            rw [cubeEdge_dir, cubeAxisVec_eq_intPt, cubeAxisVec_eq_intPt, ObstacleEdge.dir_eq_sub,
              hea, heb]
            change det3 _ _ _ ≠ 0
            simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_left, det3_intPt]
            have hne : det3Z (wEdgeDirZ ei) (axisZ ax') (axisZ ax) ≠ 0 := by
              fin_cases ax <;> fin_cases ax' <;> fin_cases ei
              all_goals first | exact absurd rfl hax | decide
            exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hne)
      | face F hF q' hq' =>
          rcases (mem_unitCubeRobot_faces F).mp hF with ⟨ax', side, rfl⟩
          rcases (witnessTetScene_mem_allVertices q').mp hq' with ⟨qi', rfl⟩
          by_cases hax : ax' = ax
          · subst ax'
            refine hsolve (cubeFace ax side).normal (hO_orth _ rfl) ?_
            change inner ℝ (cubeAxisVec ax) (cubeAxisVec ax) ≠ 0
            rw [inner_cubeAxisVec, cubeAxisVec_apply_self]; norm_num
          · exfalso
            rcases hv₁.2 with ⟨x', hx', hxv'⟩
            dsimp only at hxv'
            have hq_b := witnessTetScene_mem_body_of_vert hq
            have hq'_b := witnessTetScene_mem_body_of_vert hq'
            have hdist := witnessTet_dist_lt hq_b hq'_b
            have hd : wVert qi - wVert qi' = x₁ - x' := by rw [← hxv₁, ← hxv']; abel
            rw [hd] at hdist
            have hbit1 : x₁ ax' = 0 ∨ x₁ ax' = 1 := cubeEdge_coord_bit h1n h1p hax
            have hbit2 : x' ax' = 0 ∨ x' ax' = 1 := hx'.1 ▸ bitVal_eq_zero_or_one side
            have hax'_eq : x₁ ax' = x' ax' := by
              have hle : |x₁ ax' - x' ax'| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (x₁ - x') ax').trans_lt hdist
                simpa [Real.norm_eq_abs] using this
              rcases hbit1 with h1 | h1 <;> rcases hbit2 with h2 | h2 <;>
                rw [h1, h2] at hle ⊢ <;> norm_num at hle
            have hq_eq : qi = qi' := by
              by_contra hne
              have h1 := congrArg (fun p : Point3 => p ax') hxv₁
              have h2 := congrArg (fun p : Point3 => p ax') hxv'
              simp only [PiLp.add_apply] at h1 h2
              have hweq : wVert qi ax' = wVert qi' ax' := by linarith
              have hw : ∀ r : Fin 4, wVert r ax' = (dotZ (axisZ ax') (wVertZ r) : ℝ) / 1000 :=
                fun r => by
                  rw [← inner_cubeAxisVec, cubeAxisVec_eq_intPt, wVert_eq_ptOfZ,
                    ptOfZ_eq_smul_intPt,
                    inner_smul_right, inner_intPt]; ring
              rw [hw, hw] at hweq
              have hzeq : dotZ (axisZ ax') (wVertZ qi) = dotZ (axisZ ax') (wVertZ qi') := by
                have : (dotZ (axisZ ax') (wVertZ qi) : ℝ) =
                    (dotZ (axisZ ax') (wVertZ qi') : ℝ) := by
                  linarith
                exact_mod_cast this
              exact cube_cert_vert_height ax' qi qi' hne hzeq
            subst hq_eq
            have hxx : x₁ = x' := add_right_cancel (hxv₁.trans hxv'.symm)
            rw [← hxx] at hx'
            have hbad : ∃ m : Fin 3, m ≠ ax' ∧ (x₁ m = 0 ∨ x₁ m = 1) := by
              by_cases hne1 : axisNext ax ≠ ax'
              · exact ⟨axisNext ax, hne1, h1n ▸ bitVal_eq_zero_or_one u⟩
              · push Not at hne1
                exact ⟨axisPrev ax, by rw [← hne1]; exact (axisNext_ne_axisPrev ax).symm,
                  h1p ▸ bitVal_eq_zero_or_one w⟩
            rcases hbad with ⟨m, hmne, hmbit⟩
            have hmioo : x₁ m ∈ Ioo (0 : ℝ) 1 := by
              fin_cases ax' <;> fin_cases m
              all_goals first | exact absurd rfl hmne | exact hx'.2.1 | exact hx'.2.2
            rcases hmbit with h0 | h1 <;> linarith [hmioo.1, hmioo.2]

/-- Stronger `no_two_distinct_singly_deg` for `unitCubeRobot` on `witnessTetScene` (holds without
assuming `IsFreePlacement`, so it transfers directly to `unitSquareRobot`). -/
theorem witnessCube_no_two_distinct_singly_deg_strong
    (D₁ D₂ : SinglyDegenerateSpec unitCubeRobot witnessTetScene) (hne : D₁ ≠ D₂)
    (v : Point3) (h1 : RealizesStrictSinglyDeg D₁ v) (h2 : RealizesStrictSinglyDeg D₂ v) :
    False := by
  have hve_ev : ∀ (p : Point3) (hp : p ∈ unitCubeRobot.vertices)
      (eC : ObstacleEdge) (heC : eC ∈ witnessTetScene.allEdges)
      (eB : RobotEdge) (heB : eB ∈ unitCubeRobot.edges)
      (q : Point3) (hq : q ∈ witnessTetScene.allVertices),
      p + v ∈ eC.openSet → q ∈ (· + v) '' eB.openSet → False := by
    intro p hp eC heC eB heB q hq hve hev
    rcases (mem_unitCubeRobot_vertices p).mp hp with ⟨bi, bj, bk, rfl⟩
    rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
    rcases (mem_unitCubeRobot_edges eB).mp heB with ⟨ax, u, w, rfl⟩
    rcases (witnessTetScene_mem_allVertices q).mp hq with ⟨qi, rfl⟩
    rcases hev with ⟨x, hx, hxv⟩
    dsimp only at hxv
    have h1b := witnessTetScene_mem_body_of_edge heC (ObstacleEdge.openSet_subset_toSet eC hve)
    have h2b := witnessTetScene_mem_body_of_vert hq
    have hdist := witnessTet_dist_lt h1b h2b
    have hd : (cubeVert bi bj bk + v) - wVert qi = cubeVert bi bj bk - x := by rw [← hxv]; abel
    rw [hd] at hdist
    rcases (mem_cubeEdge_openSet_iff ax u w x).mp hx with ⟨hxax, hxn, hxp⟩
    have hc : ∀ k : Fin 3, k ≠ ax → cubeVert bi bj bk k = x k := fun k hk => by
      have hle : |cubeVert bi bj bk k - x k| < (1 : ℝ) / 10 := by
        have := (PiLp.norm_apply_le (cubeVert bi bj bk - x) k).trans_lt hdist
        simpa [Real.norm_eq_abs] using this
      have ha : cubeVert bi bj bk k = 0 ∨ cubeVert bi bj bk k = 1 := by
        fin_cases k <;> simp [bitVal_eq_zero_or_one]
      have hb : x k = 0 ∨ x k = 1 := cubeEdge_coord_bit hxn hxp hk
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hle ⊢ <;>
        norm_num at hle
    have hdiff_x : x - cubeVert bi bj bk = (x ax - cubeVert bi bj bk ax) • cubeAxisVec ax := by
      apply point3_ext_axis ax
      · simp [cubeAxisVec_apply_self]
      · simp [cubeAxisVec_apply_ne (axisNext_ne ax), hc _ (axisNext_ne ax)]
      · simp [cubeAxisVec_apply_ne (axisPrev_ne ax), hc _ (axisPrev_ne ax)]
    rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hve
    rcases hve with ⟨s, hs, hse⟩
    dsimp only at hse
    have hdiff_qe :
        wVert qi - eC.a = s • eC.dir + (x ax - cubeVert bi bj bk ax) • cubeAxisVec ax := by
      have h1' : wVert qi - (cubeVert bi bj bk + v) = x - cubeVert bi bj bk := by rw [← hxv]; abel
      rw [hdiff_x] at h1'
      have h2' : cubeVert bi bj bk + v - eC.a = s • eC.dir := by
        rw [← hse]; simp only [ObstacleEdge.dir_eq_sub]; abel
      rw [show wVert qi - eC.a =
          (cubeVert bi bj bk + v - eC.a) + (wVert qi - (cubeVert bi bj bk + v))
        by abel, h2', h1']
    by_cases hqa : qi = wEdgeA ei
    · subst hqa
      have hpar : s • eC.dir = (-(x ax - cubeVert bi bj bk ax)) • cubeAxisVec ax := by
        rw [hea, sub_self] at hdiff_qe
        have : s • eC.dir + (x ax - cubeVert bi bj bk ax) • cubeAxisVec ax = 0 := hdiff_qe.symm
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
      have hcr0 : cross3 eC.dir (cubeAxisVec ax) = 0 := by
        have := congrArg (fun z => cross3 z (cubeAxisVec ax)) hpar
        rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
        exact (smul_eq_zero.mp this).resolve_left hs.1.ne'
      rw [ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt] at hcr0
      simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
      exact intPt_ne_zero_of_ne (cube_cert_ed_ax ei ax)
        ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
    · by_cases hqb : qi = wEdgeB ei
      · subst hqb
        have hpar : (1 - s) • eC.dir = (x ax - cubeVert bi bj bk ax) • cubeAxisVec ax := by
          have : eC.b - eC.a = eC.dir := rfl
          rw [← heb, this] at hdiff_qe
          have h1' : (1 - s) • eC.dir = eC.dir - s • eC.dir := by module
          rw [h1']; exact (congrArg (· - s • eC.dir) hdiff_qe).trans (by abel)
        have hcr0 : cross3 eC.dir (cubeAxisVec ax) = 0 := by
          have := congrArg (fun z => cross3 z (cubeAxisVec ax)) hpar
          rw [w_cross3_smul_left, w_cross3_smul_left, w_cross3_self, smul_zero] at this
          exact (smul_eq_zero.mp this).resolve_left (by linarith [hs.2])
        rw [ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt] at hcr0
        simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
        exact intPt_ne_zero_of_ne (cube_cert_ed_ax ei ax)
          ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
      · have hdet0 : det3 (wVert qi - eC.a) eC.dir (cubeAxisVec ax) = 0 := by
          rw [hdiff_qe]; simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]; ring
        rw [hea, ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt] at hdet0
        simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_mid,
          det3_intPt] at hdet0
        exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
          (Int.cast_ne_zero.mpr (cube_cert_vert_edge_axis ei qi hqa hqb ax))) hdet0
  cases D₁ with
  | vertexEdge p₁ hp₁ eC₁ heC₁ =>
      cases D₂ with
      | vertexEdge p₂ hp₂ eC₂ heC₂ =>
          rcases (mem_unitCubeRobot_vertices p₁).mp hp₁ with ⟨i1, j1, k1, rfl⟩
          rcases (mem_unitCubeRobot_vertices p₂).mp hp₂ with ⟨i2, j2, k2, rfl⟩
          have hp_eq : cubeVert i1 j1 k1 = cubeVert i2 j2 k2 := by
            have h1b := witnessTetScene_mem_body_of_edge heC₁
              (ObstacleEdge.openSet_subset_toSet eC₁ h1)
            have h2b := witnessTetScene_mem_body_of_edge heC₂
              (ObstacleEdge.openSet_subset_toSet eC₂ h2)
            have hdist := witnessTet_dist_lt h1b h2b
            have hd : (cubeVert i1 j1 k1 + v) - (cubeVert i2 j2 k2 + v) =
                cubeVert i1 j1 k1 - cubeVert i2 j2 k2 := by abel
            rw [hd] at hdist
            have hc : ∀ k : Fin 3, cubeVert i1 j1 k1 k = cubeVert i2 j2 k2 k := fun k => by
              have hle : |cubeVert i1 j1 k1 k - cubeVert i2 j2 k2 k| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (cubeVert i1 j1 k1 - cubeVert i2 j2 k2) k).trans_lt
                  hdist
                simpa [Real.norm_eq_abs] using this
              have ha : cubeVert i1 j1 k1 k = 0 ∨ cubeVert i1 j1 k1 k = 1 := by
                fin_cases k <;> simp [bitVal_eq_zero_or_one]
              have hb : cubeVert i2 j2 k2 k = 0 ∨ cubeVert i2 j2 k2 k = 1 := by
                fin_cases k <;> simp [bitVal_eq_zero_or_one]
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hle ⊢ <;>
                norm_num at hle
            exact point3_ext (hc 0) (hc 1) (hc 2)
          have hene : eC₁ ≠ eC₂ := by
            intro h; subst h; apply hne
            have hbi : i1 = i2 := bitVal_injective (by
              simpa  using congrArg (fun p : Point3 => p 0) hp_eq)
            have hbj : j1 = j2 := bitVal_injective (by
              simpa  using congrArg (fun p : Point3 => p 1) hp_eq)
            have hbk : k1 = k2 := bitVal_injective (by
              simpa  using congrArg (fun p : Point3 => p 2) hp_eq)
            subst hbi; subst hbj; subst hbk; rfl
          exact Set.disjoint_left.mp (witnessTetScene.allEdges_openSet_disjoint heC₁ heC₂ hene)
            h1 (hp_eq ▸ h2)
      | edgeVertex eB₂ heB₂ q₂ hq₂ =>
          exact hve_ev p₁ hp₁ eC₁ heC₁ eB₂ heB₂ q₂ hq₂ h1 h2
  | edgeVertex eB₁ heB₁ q₁ hq₁ =>
      cases D₂ with
      | vertexEdge p₂ hp₂ eC₂ heC₂ =>
          exact hve_ev p₂ hp₂ eC₂ heC₂ eB₁ heB₁ q₁ hq₁ h2 h1
      | edgeVertex eB₂ heB₂ q₂ hq₂ =>
          rcases (mem_unitCubeRobot_edges eB₁).mp heB₁ with ⟨ax₁, u₁, w₁, rfl⟩
          rcases (mem_unitCubeRobot_edges eB₂).mp heB₂ with ⟨ax₂, u₂, w₂, rfl⟩
          rcases (witnessTetScene_mem_allVertices q₁).mp hq₁ with ⟨q1i, rfl⟩
          rcases (witnessTetScene_mem_allVertices q₂).mp hq₂ with ⟨q2i, rfl⟩
          rcases h1 with ⟨x₁, hx₁, hxv₁⟩; rcases h2 with ⟨x₂, hx₂, hxv₂⟩
          dsimp only at hxv₁ hxv₂
          have h1b := witnessTetScene_mem_body_of_vert hq₁
          have h2b := witnessTetScene_mem_body_of_vert hq₂
          have hdist := witnessTet_dist_lt h1b h2b
          have hd : wVert q1i - wVert q2i = x₁ - x₂ := by rw [← hxv₁, ← hxv₂]; abel
          rw [hd] at hdist
          rcases (mem_cubeEdge_openSet_iff ax₁ u₁ w₁ x₁).mp hx₁ with ⟨h1ax, h1n, h1p⟩
          rcases (mem_cubeEdge_openSet_iff ax₂ u₂ w₂ x₂).mp hx₂ with ⟨h2ax, h2n, h2p⟩
          by_cases hax : ax₁ = ax₂
          · subst hax
            have hu : u₁ = u₂ := by
              have hle : |bitVal u₁ - bitVal u₂| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (x₁ - x₂) (axisNext ax₁)).trans_lt hdist
                simpa [Real.norm_eq_abs, h1n, h2n] using this
              fin_cases u₁ <;> fin_cases u₂ <;> simp  at hle ⊢ <;> norm_num at hle
            have hw : w₁ = w₂ := by
              have hle : |bitVal w₁ - bitVal w₂| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (x₁ - x₂) (axisPrev ax₁)).trans_lt hdist
                simpa [Real.norm_eq_abs, h1p, h2p] using this
              fin_cases w₁ <;> fin_cases w₂ <;> simp  at hle ⊢ <;> norm_num at hle
            subst hu; subst hw
            have hqne : q1i ≠ q2i := fun h => by subst h; exact hne rfl
            have hdiff_q : wVert q1i - wVert q2i = (x₁ ax₁ - x₂ ax₁) • cubeAxisVec ax₁ := by
              rw [hd]
              apply point3_ext_axis ax₁
              · simp [cubeAxisVec_apply_self]
              · simp [cubeAxisVec_apply_ne (axisNext_ne ax₁), h1n, h2n]
              · simp [cubeAxisVec_apply_ne (axisPrev_ne ax₁), h1p, h2p]
            have hcr0 : cross3 (wVert q1i - wVert q2i) (cubeAxisVec ax₁) = 0 := by
              rw [hdiff_q, w_cross3_smul_left, w_cross3_self, smul_zero]
            rw [cubeAxisVec_eq_intPt] at hcr0
            simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt] at hcr0
            have hneZ : crossZ (subZ (wVertZ q1i) (wVertZ q2i)) (axisZ ax₁) ≠ (0, 0, 0) := by
              fin_cases q1i <;> fin_cases q2i <;> fin_cases ax₁
              all_goals first | exact absurd rfl hqne | decide
            exact intPt_ne_zero_of_ne hneZ ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
          · have hex3 : ∃ ax₃ : Fin 3, ax₃ ≠ ax₁ ∧ ax₃ ≠ ax₂ := by
              by_cases h1' : axisNext ax₁ = ax₂
              · exact ⟨axisPrev ax₁, axisPrev_ne ax₁, h1' ▸ (axisNext_ne_axisPrev ax₁).symm⟩
              · exact ⟨axisNext ax₁, axisNext_ne ax₁, h1'⟩
            rcases hex3 with ⟨ax₃, h31, h32⟩
            have hbit1 : x₁ ax₃ = 0 ∨ x₁ ax₃ = 1 := cubeEdge_coord_bit h1n h1p h31
            have hbit2 : x₂ ax₃ = 0 ∨ x₂ ax₃ = 1 := cubeEdge_coord_bit h2n h2p h32
            have hx3_eq : x₁ ax₃ = x₂ ax₃ := by
              have hle : |x₁ ax₃ - x₂ ax₃| < (1 : ℝ) / 10 := by
                have := (PiLp.norm_apply_le (x₁ - x₂) ax₃).trans_lt hdist
                simpa [Real.norm_eq_abs] using this
              rcases hbit1 with h1 | h1 <;> rcases hbit2 with h2 | h2 <;>
                rw [h1, h2] at hle ⊢ <;> norm_num at hle
            have hqeq : q1i = q2i := by
              by_contra hqne
              have hweq : wVert q1i ax₃ = wVert q2i ax₃ := by
                have h1' := congrArg (fun p : Point3 => p ax₃) hxv₁
                have h2' := congrArg (fun p : Point3 => p ax₃) hxv₂
                simp only [PiLp.add_apply] at h1' h2'; linarith
              have hw : ∀ r : Fin 4, wVert r ax₃ = (dotZ (axisZ ax₃) (wVertZ r) : ℝ) / 1000 :=
                fun r => by
                  rw [← inner_cubeAxisVec, cubeAxisVec_eq_intPt, wVert_eq_ptOfZ,
                    ptOfZ_eq_smul_intPt,
                    inner_smul_right, inner_intPt]; ring
              rw [hw, hw] at hweq
              have hzeq : dotZ (axisZ ax₃) (wVertZ q1i) = dotZ (axisZ ax₃) (wVertZ q2i) := by
                have : (dotZ (axisZ ax₃) (wVertZ q1i) : ℝ) =
                    (dotZ (axisZ ax₃) (wVertZ q2i) : ℝ) := by
                  linarith
                exact_mod_cast this
              exact cube_cert_vert_height ax₃ q1i q2i hqne hzeq
            subst hqeq
            have hxx : x₁ = x₂ := add_right_cancel (hxv₁.trans hxv₂.symm)
            rw [hxx] at h1ax
            have hbit : x₂ ax₁ = 0 ∨ x₂ ax₁ = 1 := cubeEdge_coord_bit h2n h2p hax
            rcases hbit with h0 | h1 <;> linarith [h1ax.1, h1ax.2]

end

end Papers.arxiv_2510_22386
