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

public import Papers.arxiv_2510_22386.WitnessCubeSingly

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General-Position Witness for the Unit Cube

This module proves unconditionally under standard Lean axioms that `witnessTetScene` satisfies
all 17 standing conditions of `InGeneralPosition unitCubeRobot witnessTetScene` (for **Theorem 4**
and transfer to `unitSquareRobot` in `Witnesses.lean`).
-/

namespace Papers.arxiv_2510_22386

open Set Finset

public section

/-- Local contact near a single corner of `unitCubeRobot` (`34` total: `4` V + `18` E + `12` F). -/
private inductive CubeLocContact where
  | vtx (fi : Fin 4)
  | edg (ax : Fin 3) (ei : Fin 6)
  | fac (ax : Fin 3) (qi : Fin 4)
  deriving DecidableEq

private def allCubeLocContacts : List CubeLocContact :=
  [0, 1, 2, 3].map CubeLocContact.vtx ++
  ([0, 1, 2] : List (Fin 3)).flatMap (fun ax =>
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).map (CubeLocContact.edg ax)) ++
  ([0, 1, 2] : List (Fin 3)).flatMap (fun ax =>
    ([0, 1, 2, 3] : List (Fin 4)).map (CubeLocContact.fac ax))

private def cubeLocIdx : CubeLocContact → Nat
  | .vtx fi => fi.val
  | .edg ax ei => 4 + 6 * ax.val + ei.val
  | .fac ax qi => 22 + 4 * ax.val + qi.val

private def cubeLocNormZ : CubeLocContact → Vec3Z
  | .vtx fi => wFaceNormZ fi
  | .edg ax ei => crossZ (wEdgeDirZ ei) (axisZ ax)
  | .fac ax _ => axisZ ax

private def cubeLocRhsZ : CubeLocContact → ℤ
  | .vtx fi => dotZ (wFaceNormZ fi) (wVertZ (wFaceVerts fi).1)
  | .edg ax ei => dotZ (crossZ (wEdgeDirZ ei) (axisZ ax)) (wVertZ (wEdgeA ei))
  | .fac ax qi => dotZ (axisZ ax) (wVertZ qi)

private def cubeLocIncomp : CubeLocContact → CubeLocContact → Bool
  | .vtx _, .vtx _ => true
  | .fac ax1 q1, .fac ax2 q2 => ax1 == ax2 || q1 == q2
  | .edg ax1 e1, .edg ax2 e2 => ax1 == ax2 || e1 == e2
  | _, _ => false

private def cubeLocForbidsVert : CubeLocContact → Fin 4 → Bool
  | .vtx _, _ => true
  | .fac _ qi, m => qi == m
  | .edg _ ei, m => wEdgeA ei == m || wEdgeB ei == m

private def quadCubeOkZ (c₁ c₂ c₃ c₄ : CubeLocContact) : Bool :=
  let n₁ := cubeLocNormZ c₁; let r₁ := cubeLocRhsZ c₁
  let n₂ := cubeLocNormZ c₂; let r₂ := cubeLocRhsZ c₂
  let n₃ := cubeLocNormZ c₃; let r₃ := cubeLocRhsZ c₃
  let n₄ := cubeLocNormZ c₄; let r₄ := cubeLocRhsZ c₄
  let D := det3Z n₁ n₂ n₃
  if D == 0 then
    tripleSysOkZ n₁ n₂ n₃ r₁ r₂ r₃
  else
    let wx := det3Z (r₁, n₁.2.1, n₁.2.2) (r₂, n₂.2.1, n₂.2.2) (r₃, n₃.2.1, n₃.2.2)
    let wy := det3Z (n₁.1, r₁, n₁.2.2) (n₂.1, r₂, n₂.2.2) (n₃.1, r₃, n₃.2.2)
    let wz := det3Z (n₁.1, n₁.2.1, r₁) (n₂.1, n₂.2.1, r₂) (n₃.1, n₃.2.1, r₃)
    dotZ n₄ (wx, wy, wz) != D * r₄ ||
    ([0, 1, 2, 3] : List (Fin 4)).any fun m =>
      let vm := wVertZ m
      wx == D * vm.1 && wy == D * vm.2.1 && wz == D * vm.2.2 &&
      (cubeLocForbidsVert c₁ m || cubeLocForbidsVert c₂ m ||
       cubeLocForbidsVert c₃ m || cubeLocForbidsVert c₄ m)

private def checkCubeTriplesFrom (c₁ : CubeLocContact) : Bool :=
  allCubeLocContacts.all fun c₂ =>
    if cubeLocIdx c₁ < cubeLocIdx c₂ && !cubeLocIncomp c₁ c₂ then
      allCubeLocContacts.all fun c₃ =>
        if cubeLocIdx c₂ < cubeLocIdx c₃ && !cubeLocIncomp c₁ c₃ && !cubeLocIncomp c₂ c₃ then
          tripleSysOkZ (cubeLocNormZ c₁) (cubeLocNormZ c₂) (cubeLocNormZ c₃)
            (cubeLocRhsZ c₁) (cubeLocRhsZ c₂) (cubeLocRhsZ c₃)
        else true
    else true

private def checkCubeQuadsFrom (c₁ : CubeLocContact) : Bool :=
  allCubeLocContacts.all fun c₂ =>
    if cubeLocIdx c₁ < cubeLocIdx c₂ && !cubeLocIncomp c₁ c₂ then
      allCubeLocContacts.all fun c₃ =>
        if cubeLocIdx c₂ < cubeLocIdx c₃ && !cubeLocIncomp c₁ c₃ && !cubeLocIncomp c₂ c₃ then
          allCubeLocContacts.all fun c₄ =>
            if cubeLocIdx c₃ < cubeLocIdx c₄ &&
                !cubeLocIncomp c₁ c₄ && !cubeLocIncomp c₂ c₄ && !cubeLocIncomp c₃ c₄ then
              quadCubeOkZ c₁ c₂ c₃ c₄
            else true
        else true
    else true

private lemma mem_allCubeLocContacts (c : CubeLocContact) : c ∈ allCubeLocContacts := by
  cases c with
  | vtx fi => fin_cases fi <;> decide
  | edg ax ei => fin_cases ax <;> fin_cases ei <;> decide
  | fac ax qi => fin_cases ax <;> fin_cases qi <;> decide

private lemma cubeLocIdx_inj : Function.Injective cubeLocIdx := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> simp only [cubeLocIdx] at h
  · rename_i a b; congr 1; exact Fin.ext h
  · omega
  · omega
  · omega
  · rename_i a1 e1 a2 e2
    have h1 := a1.isLt; have h2 := a2.isLt; have he1 := e1.isLt; have he2 := e2.isLt
    congr 1 <;> exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · rename_i a1 q1 a2 q2
    have h1 := a1.isLt; have h2 := a2.isLt; have hq1 := q1.isLt; have hq2 := q2.isLt
    congr 1 <;> exact Fin.ext (by omega)

private lemma cube_triples_ok_cert : allCubeLocContacts.all checkCubeTriplesFrom = true := by
  decide

private lemma cube_quads_vtx_ok_cert :
    ([0, 1, 2, 3] : List (Fin 4)).all (fun fi => checkCubeQuadsFrom (.vtx fi)) = true := by
  decide

private lemma cube_quads_edg0_ok_cert :
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all (fun ei => checkCubeQuadsFrom (.edg 0 ei)) = true := by
  decide

private lemma cube_quads_edg1_ok_cert :
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all (fun ei => checkCubeQuadsFrom (.edg 1 ei)) = true := by
  decide

private lemma cube_quads_edg2_ok_cert :
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all (fun ei => checkCubeQuadsFrom (.edg 2 ei)) = true := by
  decide

private lemma cube_quads_fac_ok_cert :
    (([0, 1, 2] : List (Fin 3)).flatMap fun ax =>
      ([0, 1, 2, 3] : List (Fin 4)).map (CubeLocContact.fac ax)).all
      checkCubeQuadsFrom = true := by
  decide

private lemma cube_quads_ok_all (c₁ c₂ c₃ c₄ : CubeLocContact)
    (h12 : cubeLocIdx c₁ < cubeLocIdx c₂) (h23 : cubeLocIdx c₂ < cubeLocIdx c₃)
    (h34 : cubeLocIdx c₃ < cubeLocIdx c₄)
    (hi12 : cubeLocIncomp c₁ c₂ = false) (hi13 : cubeLocIncomp c₁ c₃ = false)
    (hi14 : cubeLocIncomp c₁ c₄ = false) (hi23 : cubeLocIncomp c₂ c₃ = false)
    (hi24 : cubeLocIncomp c₂ c₄ = false) (hi34 : cubeLocIncomp c₃ c₄ = false) :
    quadCubeOkZ c₁ c₂ c₃ c₄ = true := by
  have hc1 : checkCubeQuadsFrom c₁ = true := by
    cases c₁ with
    | vtx fi =>
        have hmem : fi ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases fi <;> decide
        exact (List.all_eq_true.mp cube_quads_vtx_ok_cert) fi hmem
    | edg ax ei =>
        have hmem : ei ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by fin_cases ei <;> decide
        fin_cases ax
        · exact (List.all_eq_true.mp cube_quads_edg0_ok_cert) ei hmem
        · exact (List.all_eq_true.mp cube_quads_edg1_ok_cert) ei hmem
        · exact (List.all_eq_true.mp cube_quads_edg2_ok_cert) ei hmem
    | fac ax qi =>
        have hmem : CubeLocContact.fac ax qi ∈
            (([0, 1, 2] : List (Fin 3)).flatMap fun a =>
              ([0, 1, 2, 3] : List (Fin 4)).map (CubeLocContact.fac a)) := by
          fin_cases ax <;> fin_cases qi <;> decide
        exact (List.all_eq_true.mp cube_quads_fac_ok_cert) _ hmem
  have h2 := (List.all_eq_true.mp hc1) c₂ (mem_allCubeLocContacts c₂)
  simp only [h12, hi12, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte] at h2
  have h3 := (List.all_eq_true.mp h2) c₃ (mem_allCubeLocContacts c₃)
  simp only [h23, hi13, hi23, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte] at h3
  have h4 := (List.all_eq_true.mp h3) c₄ (mem_allCubeLocContacts c₄)
  simp only [h34, hi14, hi24, hi34, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte] at h4
  exact h4

private lemma cube_triples_ok_all (c₁ c₂ c₃ : CubeLocContact)
    (h12 : cubeLocIdx c₁ < cubeLocIdx c₂) (h23 : cubeLocIdx c₂ < cubeLocIdx c₃)
    (hi12 : cubeLocIncomp c₁ c₂ = false) (hi13 : cubeLocIncomp c₁ c₃ = false)
    (hi23 : cubeLocIncomp c₂ c₃ = false) :
    tripleSysOkZ (cubeLocNormZ c₁) (cubeLocNormZ c₂) (cubeLocNormZ c₃)
      (cubeLocRhsZ c₁) (cubeLocRhsZ c₂) (cubeLocRhsZ c₃) = true := by
  have hc1 := (List.all_eq_true.mp cube_triples_ok_cert) c₁ (mem_allCubeLocContacts c₁)
  have h2 := (List.all_eq_true.mp hc1) c₂ (mem_allCubeLocContacts c₂)
  simp only [h12, hi12, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte] at h2
  have h3 := (List.all_eq_true.mp h2) c₃ (mem_allCubeLocContacts c₃)
  simp only [h23, hi13, hi23, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte] at h3
  exact h3

private lemma cubeVert_eq_intPt (i j k : Fin 2) :
    cubeVert i j k = intPt ((i.val : ℤ), (j.val : ℤ), (k.val : ℤ)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    apply point3_ext <;> simp

private lemma cubeEdge_a_eq_intPt (ax : Fin 3) (u v : Fin 2) :
    (cubeEdge ax u v).a = intPt
      (if ax = 0 then (0, u.val, v.val)
       else if ax = 1 then (v.val, 0, u.val)
       else (u.val, v.val, 0)) := by
  fin_cases ax <;> fin_cases u <;> fin_cases v <;>
    apply point3_ext <;> simp [cubeEdge_a]

private def CubeMatchesCorner (b0 b1 b2 : Fin 2)
    (O : GenericContactSpec unitCubeRobot witnessTetScene) (c : CubeLocContact) : Prop :=
  match O, c with
  | .vertex p _ T _, .vtx fi =>
      p = cubeVert b0 b1 b2 ∧ T.a = wVert (wFaceVerts fi).1 ∧
      T.b = wVert (wFaceVerts fi).2.1 ∧ T.c = wVert (wFaceVerts fi).2.2
  | .edge eB _ eC _, .edg ax ei =>
      eB = cubeEdge ax (if ax = 0 then b1 else if ax = 1 then b2 else b0)
        (if ax = 0 then b2 else if ax = 1 then b0 else b1) ∧
      eC.a = wVert (wEdgeA ei) ∧ eC.b = wVert (wEdgeB ei)
  | .face F _ q _, .fac ax qi =>
      F = cubeFace ax (if ax = 0 then b0 else if ax = 1 then b1 else b2) ∧
      q = wVert qi
  | _, _ => False

private lemma cube_strict_contacts_corner {v : Point3} :
    ∃ (b0 b1 b2 : Fin 2),
      ∀ (O : GenericContactSpec unitCubeRobot witnessTetScene),
        RealizesStrictContact O v →
        let C := cubeVert b0 b1 b2
        ∃ (c : CubeLocContact),
          inner ℝ (intPt (cubeLocNormZ c)) ((1000 : ℝ) • (C + v)) = (cubeLocRhsZ c : ℝ) ∧
          (∀ m : Fin 4, C + v = wVert m → cubeLocForbidsVert c m = false) ∧
          CubeMatchesCorner b0 b1 b2 O c := by
  classical
  let pickBit : Fin 3 → Fin 2 := fun k => if (-v k) < (1 : ℝ) / 2 then 0 else 1
  have hbit_eq : ∀ (k : Fin 3) (b : Fin 2) (y : Point3),
      y ∈ witnessTet.body → bitVal b + v k = y k → b = pickBit k := by
    intro k b y hy heq
    have hnorm : |y k| < (1 : ℝ) / 20 := by
      have h1 : |y k| = ‖y k‖ := by simp [Real.norm_eq_abs]
      rw [h1]
      exact (PiLp.norm_apply_le y k).trans_lt (witnessTet_body_norm_lt hy)
    have habs := abs_lt.mp hnorm
    dsimp only [pickBit]
    fin_cases b
    · have h0 : (0 : ℝ) + v k = y k := by simpa  using heq
      split_ifs with h
      · rfl
      · linarith
    · have h1 : (1 : ℝ) + v k = y k := by simpa  using heq
      split_ifs with h
      · linarith
      · rfl
  refine ⟨pickBit 0, pickBit 1, pickBit 2, fun O hO => ?_⟩
  set C := cubeVert (pickBit 0) (pickBit 1) (pickBit 2)
  have hC_coord : ∀ k : Fin 3, C k = bitVal (pickBit k) := fun k => by
    fin_cases k <;> simp [C]
  cases O with
  | vertex p hp T hT =>
      rcases (mem_unitCubeRobot_vertices p).mp hp with ⟨i, j, k, rfl⟩
      rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, ha, hb, hc⟩
      have hmem : cubeVert i j k + v ∈ witnessTet.body :=
        witnessTetScene_mem_body_of_face hT (T.relint_subset_toSet hO)
      have hi : i = pickBit 0 := hbit_eq 0 i _ hmem (by simp )
      have hj : j = pickBit 1 := hbit_eq 1 j _ hmem (by simp )
      have hk : k = pickBit 2 := hbit_eq 2 k _ hmem (by simp )
      have hpC : cubeVert i j k = C := by rw [hi, hj, hk]
      refine ⟨.vtx fi, ?_, ?_, hpC, ha, hb, hc⟩
      · have hplane : inner ℝ T.normal ((C + v) - T.a) = 0 := by
          rw [← hpC]
          rcases hO with ⟨u1, u2, u3, _, _, _, hsum, hEq⟩
          have hsub : (cubeVert i j k + v) - T.a = u2 • (T.b - T.a) + u3 • (T.c - T.a) := by
            rw [hEq, show u1 = 1 - u2 - u3 by linarith]; module
          rw [hsub, inner_add_right, inner_smul_right, inner_smul_right,
            ObstacleTriangle.normal_eq_cross3,
            inner_cross3_left, inner_cross3_right]; ring
        have hTnorm : T.normal = ((1000 : ℝ)⁻¹ ^ 2) • intPt (wFaceNormZ fi) := by
          rw [ObstacleTriangle.normal_eq_cross3, ha, hb, hc]
          simp only [wFaceNormZ_eq, wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left,
            w_cross3_smul_right,
            cross3_intPt, sq, smul_smul]
        rw [hTnorm, real_inner_smul_left, inner_sub_right] at hplane
        have h1 : inner ℝ (intPt (wFaceNormZ fi)) (C + v) =
            inner ℝ (intPt (wFaceNormZ fi)) T.a := by
          have := (mul_eq_zero.mp hplane).resolve_left (by norm_num)
          linarith
        simp only [cubeLocNormZ, cubeLocRhsZ]
        rw [inner_smul_right, h1, ha, wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, inner_smul_right,
          inner_intPt]
        ring
      · intro m hm
        exact absurd (hm ▸ hpC ▸ hO) (wVert_notMem_face_relint fi m ha hb hc)
  | edge eB heB eC heC =>
      rcases (mem_unitCubeRobot_edges eB).mp heB with ⟨ax, u, w, rfl⟩
      rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
      rcases hO with ⟨y, ⟨x, hx, hxv⟩, hy⟩
      dsimp only at hxv
      have hy_body : y ∈ witnessTet.body :=
        witnessTetScene_mem_body_of_edge heC (ObstacleEdge.openSet_subset_toSet eC hy)
      rcases (mem_cubeEdge_openSet_iff ax u w x).mp hx with ⟨hxax, hxnext, hxprev⟩
      have hu : u = pickBit (axisNext ax) := hbit_eq (axisNext ax) u y hy_body (by
        have := congrArg (fun p : Point3 => p (axisNext ax)) hxv
        simpa [hxnext] using this)
      have hw : w = pickBit (axisPrev ax) := hbit_eq (axisPrev ax) w y hy_body (by
        have := congrArg (fun p : Point3 => p (axisPrev ax)) hxv
        simpa [hxprev] using this)
      have heBeq : cubeEdge ax u w =
          cubeEdge ax (if ax = 0 then pickBit 1 else if ax = 1 then pickBit 2 else pickBit 0)
            (if ax = 0 then pickBit 2 else if ax = 1 then pickBit 0 else pickBit 1) := by
        rw [hu, hw]; fin_cases ax <;> rfl
      have hxC : x - C = (x ax - C ax) • cubeAxisVec ax := by
        apply point3_ext_axis ax
        · simp [cubeAxisVec_apply_self]
        · simp [cubeAxisVec_apply_ne (axisNext_ne ax), hxnext, hu, hC_coord]
        · simp [cubeAxisVec_apply_ne (axisPrev_ne ax), hxprev, hw, hC_coord]
      rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy
      rcases hy with ⟨s, hs, hsy⟩
      refine ⟨.edg ax ei, ?_, ?_, heBeq, hea, heb⟩
      · have hdiff : (C + v) - eC.a = s • eC.dir - (x ax - C ax) • cubeAxisVec ax := by
          have h1 : x + v = eC.a + s • eC.dir := hxv.trans hsy.symm
          have h2 : C + v = (x + v) - (x - C) := by abel
          rw [h2, h1, hxC]; abel
        have hperp : inner ℝ (cross3 eC.dir (cubeAxisVec ax)) ((C + v) - eC.a) = 0 := by
          rw [hdiff, inner_sub_right, inner_smul_right, inner_smul_right,
            inner_cross3_left, inner_cross3_right]; ring
        have hcross : cross3 eC.dir (cubeAxisVec ax) =
            ((1000 : ℝ)⁻¹) • intPt (crossZ (wEdgeDirZ ei) (axisZ ax)) := by
          rw [ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt]
          simp only [wEdgeDirZ_eq, wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt]
        rw [hcross, real_inner_smul_left, inner_sub_right] at hperp
        have h1 : inner ℝ (intPt (crossZ (wEdgeDirZ ei) (axisZ ax))) (C + v) =
            inner ℝ (intPt (crossZ (wEdgeDirZ ei) (axisZ ax))) eC.a := by
          have := (mul_eq_zero.mp hperp).resolve_left (by norm_num)
          linarith
        simp only [cubeLocNormZ, cubeLocRhsZ]
        rw [inner_smul_right, h1, hea, wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, inner_smul_right,
          inner_intPt]
        ring
      · intro m hm
        simp only [cubeLocForbidsVert, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        have hpar_contra : ∀ (c : ℝ), c ≠ 0 → c • eC.dir = (x ax - C ax) • cubeAxisVec ax →
            False := by
          intro c hc heq
          have h0 : c • cross3 eC.dir (cubeAxisVec ax) = 0 := by
            rw [← w_cross3_smul_left, heq, w_cross3_smul_left, w_cross3_self, smul_zero]
          have hcr0 : cross3 eC.dir (cubeAxisVec ax) = 0 := (smul_eq_zero.mp h0).resolve_left hc
          have hcross : cross3 eC.dir (cubeAxisVec ax) =
              ((1000 : ℝ)⁻¹) • intPt (crossZ (wEdgeDirZ ei) (axisZ ax)) := by
            rw [ObstacleEdge.dir_eq_sub, hea, heb, cubeAxisVec_eq_intPt]
            simp only [wEdgeDirZ_eq, wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt]
          rw [hcross] at hcr0
          exact intPt_ne_zero_of_ne (cube_cert_ed_ax ei ax)
            ((smul_eq_zero.mp hcr0).resolve_left (by norm_num))
        constructor
        · intro hma; subst hma
          have hdiff : s • eC.dir = (x ax - C ax) • cubeAxisVec ax := by
            have h1 : x + v = eC.a + s • eC.dir := hxv.trans hsy.symm
            have h2 : (C + v) - eC.a = 0 := by rw [hm, hea, sub_self]
            have h3 : (x + v) - (C + v) = x - C := by abel
            rw [h1, hxC] at h3
            have h4 : eC.a + s • eC.dir - (C + v) = s • eC.dir - ((C + v) - eC.a) := by abel
            rw [h4, h2, sub_zero] at h3; exact h3
          exact hpar_contra s hs.1.ne' hdiff
        · intro hmb; subst hmb
          have hdiff : (s - 1) • eC.dir = (x ax - C ax) • cubeAxisVec ax := by
            have h1 : x + v = eC.a + s • eC.dir := hxv.trans hsy.symm
            have h2 : C + v = eC.b := hm.trans heb.symm
            have h3 : (x + v) - (C + v) = x - C := by abel
            rw [h1, h2, hxC] at h3
            have h4 : eC.a + s • eC.dir - eC.b = (s - 1) • eC.dir := by
              rw [ObstacleEdge.dir_eq_sub]; module
            rw [h4] at h3; exact h3
          exact hpar_contra (s - 1) (by linarith [hs.2]) hdiff
  | face F hF q hq =>
      rcases (mem_unitCubeRobot_faces F).mp hF with ⟨ax, side, rfl⟩
      rcases (witnessTetScene_mem_allVertices q).mp hq with ⟨qi, rfl⟩
      rcases hO with ⟨x, hx, hxv⟩
      have hq_body : wVert qi ∈ witnessTet.body := witnessTetScene_mem_body_of_vert hq
      have hside : side = pickBit ax := hbit_eq ax side (wVert qi) hq_body (by
        have := congrArg (fun p : Point3 => p ax) hxv
        simpa [hx.1] using this)
      have hFeq : cubeFace ax side =
          cubeFace ax (if ax = 0 then pickBit 0 else if ax = 1 then pickBit 1 else pickBit 2) := by
        rw [hside]; fin_cases ax <;> rfl
      refine ⟨.fac ax qi, ?_, ?_, hFeq, rfl⟩
      · have hax_eq : (C + v) ax = wVert qi ax := by
          have := congrArg (fun p : Point3 => p ax) hxv
          simp only [PiLp.add_apply, hx.1, hside] at this
          simpa [hC_coord] using this
        simp only [cubeLocNormZ, cubeLocRhsZ]
        rw [← cubeAxisVec_eq_intPt, inner_smul_right, inner_cubeAxisVec, hax_eq,
          wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, PiLp.smul_apply, smul_eq_mul, ← inner_cubeAxisVec,
          cubeAxisVec_eq_intPt, inner_intPt]
        ring
      · intro m hm
        simp only [cubeLocForbidsVert, beq_eq_false_iff_ne]
        intro hqm; subst hqm
        have hxC : x = C := add_right_cancel (hxv.trans hm.symm)
        have hbad := hx.2.1
        rw [hxC, hC_coord] at hbad
        rcases bitVal_eq_zero_or_one (pickBit (axisNext ax)) with h0 | h0 <;> rw [h0] at hbad <;>
          linarith [hbad.1, hbad.2]

private lemma cubeEdge_corner_openSet_coord_eq (b0 b1 b2 : Fin 2) (ax k : Fin 3) (hk : k ≠ ax)
    {x : Point3}
    (hx : x ∈ (cubeEdge ax (if ax = 0 then b1 else if ax = 1 then b2 else b0)
      (if ax = 0 then b2 else if ax = 1 then b0 else b1)).openSet) :
    x k = cubeVert b0 b1 b2 k := by
  rcases (mem_cubeEdge_openSet_iff ax _ _ x).mp hx with ⟨_, hn, hp⟩
  have hcases : ∀ a b : Fin 3, b ≠ a → b = axisNext a ∨ b = axisPrev a := by decide
  rcases hcases ax k hk with rfl | rfl
  · rw [hn]; fin_cases ax <;> simp
  · rw [hp]; fin_cases ax <;> simp

private lemma cube_incomp_of_strict {v : Point3} {b0 b1 b2 : Fin 2}
    {O₁ O₂ : GenericContactSpec unitCubeRobot witnessTetScene} (hne : O₁ ≠ O₂)
    (h1 : RealizesStrictContact O₁ v) (h2 : RealizesStrictContact O₂ v)
    {c₁ c₂ : CubeLocContact}
    (hm1 : CubeMatchesCorner b0 b1 b2 O₁ c₁) (hm2 : CubeMatchesCorner b0 b1 b2 O₂ c₂) :
    c₁ ≠ c₂ ∧ cubeLocIncomp c₁ c₂ = false := by
  have hcne : c₁ ≠ c₂ := by
    intro heq; subst heq
    apply hne
    cases O₁ <;> cases O₂ <;> cases c₁ <;> simp only [CubeMatchesCorner] at hm1 hm2
    · rcases hm1 with ⟨rfl, ha1, hb1, hc1⟩; rcases hm2 with ⟨rfl, ha2, hb2, hc2⟩
      congr 1; exact ObstacleTriangle.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
        (hc1.trans hc2.symm)
    · rcases hm1 with ⟨rfl, ha1, hb1⟩; rcases hm2 with ⟨rfl, ha2, hb2⟩
      congr 1; exact ObstacleEdge.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
    · rcases hm1 with ⟨rfl, rfl⟩; rcases hm2 with ⟨rfl, rfl⟩; rfl
  refine ⟨hcne, ?_⟩
  cases O₁ <;> cases O₂ <;> cases c₁ <;> cases c₂ <;>
    simp only [CubeMatchesCorner, cubeLocIncomp] at hm1 hm2 ⊢
  · rename_i p₁ hp₁ T₁ hT₁ p₂ hp₂ T₂ hT₂ f₁ f₂
    rcases hm1 with ⟨rfl, ha1, hb1, hc1⟩; rcases hm2 with ⟨rfl, ha2, hb2, hc2⟩
    have hTne : T₁ ≠ T₂ := fun h => by subst h; exact hne rfl
    exact absurd h2
      (Set.disjoint_left.mp (witnessTetScene.allFaces_relint_disjoint hT₁ hT₂ hTne) h1)
  · rename_i eB₁ heB₁ eC₁ heC₁ eB₂ heB₂ eC₂ heC₂ ax₁ ei₁ ax₂ ei₂
    rcases hm1 with ⟨rfl, ha1, hb1⟩; rcases hm2 with ⟨rfl, ha2, hb2⟩
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    constructor
    · intro hax; subst hax
      have heCne : eC₁ ≠ eC₂ := fun h => by subst h; exact hne rfl
      rcases h1 with ⟨y₁, ⟨x₁, hx₁, hxv₁⟩, hy₁⟩
      rcases h2 with ⟨y₂, ⟨x₂, hx₂, hxv₂⟩, hy₂⟩
      dsimp only at hxv₁ hxv₂
      rcases (mem_cubeEdge_openSet_iff ax₁ _ _ x₁).mp hx₁ with ⟨_, h1n, h1p⟩
      rcases (mem_cubeEdge_openSet_iff ax₁ _ _ x₂).mp hx₂ with ⟨_, h2n, h2p⟩
      have hdiff : y₁ - y₂ = (x₁ ax₁ - x₂ ax₁) • intPt (axisZ ax₁) := by
        rw [← hxv₁, ← hxv₂, ← cubeAxisVec_eq_intPt]
        apply point3_ext_axis ax₁
        · simp [cubeAxisVec_apply_self]
        · simp [cubeAxisVec_apply_ne (axisNext_ne ax₁), h1n, h2n]
        · simp [cubeAxisVec_apply_ne (axisPrev_ne ax₁), h1p, h2p]
      obtain ⟨k, a, b, c, hka, hkb, hkc, hab, hac, hbc, hsign⟩ := wVert_k4_axis ax₁
      exact witnessTet_no_line_two_openEdges (axisZ ax₁) k a b c hka hkb hkc hab hac hbc hsign
        (cube_cert_edge_proj ax₁) heC₁ heC₂ heCne hy₁ hy₂ hdiff
    · intro hei; subst hei
      have heCeq : eC₁ = eC₂ := ObstacleEdge.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
      subst heCeq
      have haxne : ax₁ ≠ ax₂ := fun h => by subst h; exact hne rfl
      have hex3 : ∃ ax₃ : Fin 3, ax₃ ≠ ax₁ ∧ ax₃ ≠ ax₂ := by
        by_cases h1' : axisNext ax₁ = ax₂
        · exact ⟨axisPrev ax₁, axisPrev_ne ax₁, h1' ▸ (axisNext_ne_axisPrev ax₁).symm⟩
        · exact ⟨axisNext ax₁, axisNext_ne ax₁, h1'⟩
      rcases hex3 with ⟨ax₃, h31, h32⟩
      rcases h1 with ⟨y₁, ⟨x₁, hx₁, hxv₁⟩, hy₁⟩
      rcases h2 with ⟨y₂, ⟨x₂, hx₂, hxv₂⟩, hy₂⟩
      dsimp only at hxv₁ hxv₂
      have hx3_eq : x₁ ax₃ = x₂ ax₃ :=
        (cubeEdge_corner_openSet_coord_eq b0 b1 b2 ax₁ ax₃ h31 hx₁).trans
          (cubeEdge_corner_openSet_coord_eq b0 b1 b2 ax₂ ax₃ h32 hx₂).symm
      have hy3_eq : y₁ ax₃ = y₂ ax₃ := by rw [← hxv₁, ← hxv₂]; simp [hx3_eq]
      rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy₁ hy₂
      rcases hy₁ with ⟨s₁, _, hs₁⟩; rcases hy₂ with ⟨s₂, _, hs₂⟩
      dsimp only at hs₁ hs₂
      have hdiff3 : (s₁ - s₂) * eC₁.dir ax₃ = 0 := by
        have h1' := congrArg (fun p : Point3 => p ax₃) hs₁
        have h2' := congrArg (fun p : Point3 => p ax₃) hs₂
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1' h2'
        simp only [ObstacleEdge.dir_eq_sub, PiLp.sub_apply]
        nlinarith
      have hdir_ne : eC₁.dir ax₃ ≠ 0 := by
        rw [← inner_cubeAxisVec, cubeAxisVec_eq_intPt, ObstacleEdge.dir_eq_sub, ha1, hb1]
        simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
        exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (cube_cert_ax_ed ei₁ ax₃))
      have hs_eq : s₁ = s₂ := by
        have := (mul_eq_zero.mp hdiff3).resolve_right hdir_ne; linarith
      have hy_eq : y₁ = y₂ := hs₁.symm.trans (hs_eq ▸ hs₂)
      have hx_eq : x₁ = x₂ := add_right_cancel (hxv₁.trans (hy_eq.trans hxv₂.symm))
      rw [hx_eq] at hx₁
      rcases (mem_cubeEdge_openSet_iff ax₁ _ _ x₂).mp hx₁ with ⟨h1ax, _, _⟩
      have hbit : x₂ ax₁ = 0 ∨ x₂ ax₁ = 1 := by
        rw [cubeEdge_corner_openSet_coord_eq b0 b1 b2 ax₂ ax₁ haxne hx₂]
        fin_cases ax₁ <;> simp [bitVal_eq_zero_or_one]
      rcases hbit with h0 | h1 <;> linarith [h1ax.1, h1ax.2]
  · rename_i F₁ hF₁ q₁ hq₁ F₂ hF₂ q₂ hq₂ ax₁ q₁i ax₂ q₂i
    rcases hm1 with ⟨rfl, rfl⟩; rcases hm2 with ⟨rfl, rfl⟩
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    constructor
    · intro hax; subst hax
      have hqne : q₁i ≠ q₂i := fun h => by subst h; exact hne rfl
      rcases h1 with ⟨x₁, hx₁, hxv₁⟩; rcases h2 with ⟨x₂, hx₂, hxv₂⟩
      have h1' := congrArg (fun p : Point3 => p ax₁) hxv₁
      have h2' := congrArg (fun p : Point3 => p ax₁) hxv₂
      simp only [PiLp.add_apply, hx₁.1, hx₂.1] at h1' h2'
      have hqeq : wVert q₁i ax₁ = wVert q₂i ax₁ := by linarith
      apply cube_cert_vert_height ax₁ q₁i q₂i hqne
      have hcast : ((dotZ (axisZ ax₁) (wVertZ q₁i) : ℝ)) = (dotZ (axisZ ax₁) (wVertZ q₂i) : ℝ) := by
        have hw : ∀ q : Fin 4, wVert q ax₁ = (dotZ (axisZ ax₁) (wVertZ q) : ℝ) / 1000 := fun q => by
          rw [← inner_cubeAxisVec, cubeAxisVec_eq_intPt, wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt,
            inner_smul_right, inner_intPt]; ring
        rw [hw, hw] at hqeq; linarith
      exact_mod_cast hcast
    · intro hqi; subst hqi
      have haxne : ax₁ ≠ ax₂ := fun h => by subst h; exact hne rfl
      rcases h1 with ⟨x₁, hx₁, hxv₁⟩; rcases h2 with ⟨x₂, hx₂, hxv₂⟩
      have hx_eq : x₁ = x₂ := add_right_cancel (hxv₁.trans hxv₂.symm)
      rw [hx_eq] at hx₁
      have hbit : x₂ ax₁ = 0 ∨ x₂ ax₁ = 1 := hx₁.1 ▸ bitVal_eq_zero_or_one _
      have hioo : x₂ ax₁ ∈ Ioo (0 : ℝ) 1 := by
        fin_cases ax₁ <;> fin_cases ax₂
        all_goals first | exact absurd rfl haxne | exact hx₂.2.1 | exact hx₂.2.2
      rcases hbit with h0 | h1 <;> linarith [hioo.1, hioo.2]

private lemma wFaceVerts_inj {f₁ f₂ : Fin 4}
    (h1 : (wFaceVerts f₁).1 = (wFaceVerts f₂).1)
    (h2 : (wFaceVerts f₁).2.1 = (wFaceVerts f₂).2.1)
    (h3 : (wFaceVerts f₁).2.2 = (wFaceVerts f₂).2.2) : f₁ = f₂ := by
  revert f₁ f₂ h1 h2 h3; decide

private lemma wEdgeAB_inj {e₁ e₂ : Fin 6}
    (ha : wEdgeA e₁ = wEdgeA e₂) (hb : wEdgeB e₁ = wEdgeB e₂) : e₁ = e₂ := by
  revert e₁ e₂ ha hb; decide

private lemma cubeAxisVec_inj {a b : Fin 3} (h : cubeAxisVec a = cubeAxisVec b) : a = b := by
  have h1 := congrArg (fun p : Point3 => p a) h
  rw [cubeAxisVec_apply_self] at h1
  by_contra hne
  rw [cubeAxisVec_apply_ne hne] at h1
  norm_num at h1

private lemma cubeEdge_corner_coord_eq (b0 b1 b2 : Fin 2) (ax k : Fin 3) (haxk : ax ≠ k) :
    (cubeEdge ax (if ax = 0 then b1 else if ax = 1 then b2 else b0)
      (if ax = 0 then b2 else if ax = 1 then b0 else b1)).a k = cubeVert b0 b1 b2 k := by
  fin_cases ax <;> fin_cases k <;>
    simp [cubeEdge_a] at haxk ⊢

private lemma cubeFace_corner_coord_eq (b0 b1 b2 : Fin 2) (ax : Fin 3) :
    (cubeFace ax (if ax = 0 then b0 else if ax = 1 then b1 else b2)).origin ax =
      cubeVert b0 b1 b2 ax := by
  fin_cases ax <;> simp

private lemma fin3_pigeonhole (k a b c : Fin 3) (ha : a ≠ k) (hb : b ≠ k) (hc : c ≠ k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  revert k a b c ha hb hc hab hac hbc; decide

private theorem witnessCube_three_strict_generic_unique
    (O₁ O₂ O₃ : GenericContactSpec unitCubeRobot witnessTetScene)
    (h12 : O₁ ≠ O₂) (h13 : O₁ ≠ O₃) (h23 : O₂ ≠ O₃) :
    {v : Point3 | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
      RealizesStrictContact O₃ v}.Subsingleton := by
  intro v₁ hv₁ v₂ hv₂
  obtain ⟨b0, b1, b2, hC1⟩ := cube_strict_contacts_corner (v := v₁)
  obtain ⟨b0', b1', b2', hC2⟩ := cube_strict_contacts_corner (v := v₂)
  obtain ⟨c₁, heq₁, _, hm₁⟩ := hC1 O₁ hv₁.1
  obtain ⟨c₂, heq₂, _, hm₂⟩ := hC1 O₂ hv₁.2.1
  obtain ⟨c₃, heq₃, _, hm₃⟩ := hC1 O₃ hv₁.2.2
  obtain ⟨c₁', heq₁', _, hm₁'⟩ := hC2 O₁ hv₂.1
  obtain ⟨c₂', heq₂', _, hm₂'⟩ := hC2 O₂ hv₂.2.1
  obtain ⟨c₃', heq₃', _, hm₃'⟩ := hC2 O₃ hv₂.2.2
  have hsame : ∀ (O : GenericContactSpec unitCubeRobot witnessTetScene)
      (c c' : CubeLocContact),
      CubeMatchesCorner b0 b1 b2 O c → CubeMatchesCorner b0' b1' b2' O c' → c = c' := by
    intro O c c' h h'
    cases O <;> cases c <;> cases c' <;> simp only [CubeMatchesCorner] at h h'
    · congr 1
      exact wFaceVerts_inj (wVert_injective (h.2.1.symm.trans h'.2.1))
        (wVert_injective (h.2.2.1.symm.trans h'.2.2.1))
        (wVert_injective (h.2.2.2.symm.trans h'.2.2.2))
    · have hd := congrArg RobotEdge.dir (h.1.symm.trans h'.1)
      rw [cubeEdge_dir, cubeEdge_dir] at hd
      rw [cubeAxisVec_inj hd, wEdgeAB_inj (wVert_injective (h.2.1.symm.trans h'.2.1))
        (wVert_injective (h.2.2.symm.trans h'.2.2))]
    · have hn : cubeAxisVec _ = cubeAxisVec _ := congrArg RobotFace.normal (h.1.symm.trans h'.1)
      rw [cubeAxisVec_inj hn, wVert_injective (h.2.symm.trans h'.2)]
  have hc1eq := hsame O₁ c₁ c₁' hm₁ hm₁'
  have hc2eq := hsame O₂ c₂ c₂' hm₂ hm₂'
  have hc3eq := hsame O₃ c₃ c₃' hm₃ hm₃'
  subst hc1eq; subst hc2eq; subst hc3eq
  have ⟨hc12, hi12⟩ := cube_incomp_of_strict h12 hv₁.1 hv₁.2.1 hm₁ hm₂
  have ⟨hc13, hi13⟩ := cube_incomp_of_strict h13 hv₁.1 hv₁.2.2 hm₁ hm₃
  have ⟨hc23, hi23⟩ := cube_incomp_of_strict h23 hv₁.2.1 hv₁.2.2 hm₂ hm₃
  have hincomp_symm : ∀ a b, cubeLocIncomp a b = cubeLocIncomp b a := fun a b => by
    cases a <;> cases b <;> first | rfl | (rename_i x1 y1 x2 y2; revert x1 y1 x2 y2; decide)
  have hord : ∀ (a b c : CubeLocContact),
      cubeLocIdx a < cubeLocIdx b → cubeLocIdx b < cubeLocIdx c →
      cubeLocIncomp a b = false → cubeLocIncomp a c = false → cubeLocIncomp b c = false →
      inner ℝ (intPt (cubeLocNormZ a)) ((1000 : ℝ) • (cubeVert b0 b1 b2 + v₁)) =
        (cubeLocRhsZ a : ℝ) →
      inner ℝ (intPt (cubeLocNormZ b)) ((1000 : ℝ) • (cubeVert b0 b1 b2 + v₁)) =
        (cubeLocRhsZ b : ℝ) →
      inner ℝ (intPt (cubeLocNormZ c)) ((1000 : ℝ) • (cubeVert b0 b1 b2 + v₁)) =
        (cubeLocRhsZ c : ℝ) →
      inner ℝ (intPt (cubeLocNormZ a)) ((1000 : ℝ) • (cubeVert b0' b1' b2' + v₂)) =
        (cubeLocRhsZ a : ℝ) →
      inner ℝ (intPt (cubeLocNormZ b)) ((1000 : ℝ) • (cubeVert b0' b1' b2' + v₂)) =
        (cubeLocRhsZ b : ℝ) →
      inner ℝ (intPt (cubeLocNormZ c)) ((1000 : ℝ) • (cubeVert b0' b1' b2' + v₂)) =
        (cubeLocRhsZ c : ℝ) →
      cubeVert b0 b1 b2 + v₁ = cubeVert b0' b1' b2' + v₂ := by
    intro a b c hab hbc iab iac ibc e1a e1b e1c e2a e2b e2c
    have hok := cube_triples_ok_all a b c hab hbc iab iac ibc
    obtain ⟨hd, h1⟩ := tripleSys_unique_of_okZ hok e1a e1b e1c
    obtain ⟨_, h2⟩ := tripleSys_unique_of_okZ hok e2a e2b e2c
    have hdr : (det3Z (cubeLocNormZ a) (cubeLocNormZ b) (cubeLocNormZ c) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr hd
    exact smul_right_injective Point3 (by norm_num : (1000 : ℝ) ≠ 0)
      (smul_right_injective Point3 hdr (h1.trans h2.symm))
  have hw_eq : cubeVert b0 b1 b2 + v₁ = cubeVert b0' b1' b2' + v₂ := by
    have l12 : cubeLocIdx c₁ ≠ cubeLocIdx c₂ := fun h => hc12 (cubeLocIdx_inj h)
    have l13 : cubeLocIdx c₁ ≠ cubeLocIdx c₃ := fun h => hc13 (cubeLocIdx_inj h)
    have l23 : cubeLocIdx c₂ ≠ cubeLocIdx c₃ := fun h => hc23 (cubeLocIdx_inj h)
    rcases lt_or_gt_of_ne l12 with h12' | h21'
    · rcases lt_or_gt_of_ne l23 with h23' | h32'
      · exact hord c₁ c₂ c₃ h12' h23' hi12 hi13 hi23 heq₁ heq₂ heq₃ heq₁' heq₂' heq₃'
      · rcases lt_or_gt_of_ne l13 with h13' | h31'
        · exact hord c₁ c₃ c₂ h13' h32' hi13 hi12 (by rw [hincomp_symm]; exact hi23)
            heq₁ heq₃ heq₂ heq₁' heq₃' heq₂'
        · exact hord c₃ c₁ c₂ h31' h12' (by rw [hincomp_symm]; exact hi13)
            (by rw [hincomp_symm]; exact hi23) hi12 heq₃ heq₁ heq₂ heq₃' heq₁' heq₂'
    · rcases lt_or_gt_of_ne l13 with h13' | h31'
      · exact hord c₂ c₁ c₃ h21' h13' (by rw [hincomp_symm]; exact hi12) hi23 hi13
          heq₂ heq₁ heq₃ heq₂' heq₁' heq₃'
      · rcases lt_or_gt_of_ne l23 with h23' | h32'
        · exact hord c₂ c₃ c₁ h23' h31' hi23 (by rw [hincomp_symm]; exact hi12)
            (by rw [hincomp_symm]; exact hi13) heq₂ heq₃ heq₁ heq₂' heq₃' heq₁'
        · exact hord c₃ c₂ c₁ h32' h21' (by rw [hincomp_symm]; exact hi23)
            (by rw [hincomp_symm]; exact hi13) (by rw [hincomp_symm]; exact hi12)
            heq₃ heq₂ heq₁ heq₃' heq₂' heq₁'
  have hbits_eq : cubeVert b0 b1 b2 = cubeVert b0' b1' b2' := by
    have hcoord_eq : ∀ k : Fin 3, cubeVert b0 b1 b2 k = cubeVert b0' b1' b2' k := by
      intro k
      by_contra hkne
      have hv_diff_k : |v₂ k - v₁ k| = 1 := by
        have hw_k := congrArg (fun p : Point3 => p k) hw_eq
        simp only [PiLp.add_apply] at hw_k
        have h1 : cubeVert b0 b1 b2 k = 0 ∨ cubeVert b0 b1 b2 k = 1 := by
          fin_cases k <;> simp [bitVal_eq_zero_or_one]
        have h2 : cubeVert b0' b1' b2' k = 0 ∨ cubeVert b0' b1' b2' k = 1 := by
          fin_cases k <;> simp [bitVal_eq_zero_or_one]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hkne hw_k
        · exact absurd rfl hkne
        · rw [show v₂ k - v₁ k = -1 by linarith]; norm_num
        · rw [show v₂ k - v₁ k = 1 by linarith]; norm_num
        · exact absurd rfl hkne
      have hmust_fac : ∀ (O : GenericContactSpec unitCubeRobot witnessTetScene)
          (c : CubeLocContact),
          RealizesStrictContact O v₁ → RealizesStrictContact O v₂ →
          CubeMatchesCorner b0 b1 b2 O c → CubeMatchesCorner b0' b1' b2' O c →
          ∃ ax qi, c = .fac ax qi ∧ ax ≠ k := by
        intro O c hr1 hr2 hma hmb
        cases O <;> cases c <;> simp only [CubeMatchesCorner] at hma hmb
        · exact absurd (congrArg (fun p : Point3 => p k) (hma.1.symm.trans hmb.1)) hkne
        · rename_i eB _ eC _ ax ei
          by_cases haxk : ax = k
          · subst haxk
            rcases hr1 with ⟨y₁, ⟨x₁, hx₁, hxv₁⟩, hy₁⟩
            rcases hr2 with ⟨y₂, ⟨x₂, hx₂, hxv₂⟩, hy₂⟩
            dsimp only at hxv₁ hxv₂
            rw [hma.1] at hx₁; rw [hmb.1] at hx₂
            rcases (mem_cubeEdge_openSet_iff ax _ _ x₁).mp hx₁ with ⟨hx1k, hx1n, _⟩
            rcases (mem_cubeEdge_openSet_iff ax _ _ x₂).mp hx₂ with ⟨hx2k, hx2n, _⟩
            have hy_next : y₁ (axisNext ax) = y₂ (axisNext ax) := by
              have h1' := congrArg (fun p : Point3 => p (axisNext ax)) hxv₁
              have h2' := congrArg (fun p : Point3 => p (axisNext ax)) hxv₂
              have hw' := congrArg (fun p : Point3 => p (axisNext ax)) hw_eq
              simp only [PiLp.add_apply] at h1' h2' hw'
              have hc1 : x₁ (axisNext ax) = cubeVert b0 b1 b2 (axisNext ax) := by
                rw [hx1n]; fin_cases ax <;> simp
              have hc2 : x₂ (axisNext ax) = cubeVert b0' b1' b2' (axisNext ax) := by
                rw [hx2n]; fin_cases ax <;> simp
              linarith
            rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy₁ hy₂
            rcases hy₁ with ⟨s₁, _, hs₁⟩; rcases hy₂ with ⟨s₂, _, hs₂⟩
            dsimp only at hs₁ hs₂
            have hdir_ne : eC.dir (axisNext ax) ≠ 0 := by
              rw [← inner_cubeAxisVec, cubeAxisVec_eq_intPt, ObstacleEdge.dir_eq_sub, hma.2.1,
                hma.2.2]
              simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
              exact mul_ne_zero (by norm_num)
                (Int.cast_ne_zero.mpr (cube_cert_ax_ed ei (axisNext ax)))
            have hs_eq : s₁ = s₂ := by
              have h1' := congrArg (fun p : Point3 => p (axisNext ax)) hs₁
              have h2' := congrArg (fun p : Point3 => p (axisNext ax)) hs₂
              simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1' h2'
              have h0 : (s₁ - s₂) * eC.dir (axisNext ax) = 0 := by
                simp only [ObstacleEdge.dir_eq_sub, PiLp.sub_apply]; nlinarith
              linarith [(mul_eq_zero.mp h0).resolve_right hdir_ne]
            have hy_eq : y₁ = y₂ := hs₁.symm.trans (hs_eq ▸ hs₂)
            have hxk : x₁ ax - x₂ ax = v₂ ax - v₁ ax := by
              have h1' := congrArg (fun p : Point3 => p ax) hxv₁
              have h2' := congrArg (fun p : Point3 => p ax) hxv₂
              have hy' := congrArg (fun p : Point3 => p ax) hy_eq
              simp only [PiLp.add_apply] at h1' h2'; linarith
            rw [← hxk] at hv_diff_k
            rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hv_diff_k with h | h <;>
              linarith [hx1k.1, hx1k.2, hx2k.1, hx2k.2]
          · exfalso; apply hkne
            have ha := congrArg (fun e : RobotEdge => e.a k) (hma.1.symm.trans hmb.1)
            rw [cubeEdge_corner_coord_eq b0 b1 b2 ax k haxk,
              cubeEdge_corner_coord_eq b0' b1' b2' ax k haxk] at ha
            exact ha
        · rename_i F _ q _ ax qi
          by_cases haxk : ax = k
          · subst haxk
            exfalso; apply hkne
            have ha := congrArg (fun f : RobotFace => f.origin ax) (hma.1.symm.trans hmb.1)
            rw [cubeFace_corner_coord_eq b0 b1 b2 ax,
              cubeFace_corner_coord_eq b0' b1' b2' ax] at ha
            exact ha
          · exact ⟨ax, qi, rfl, haxk⟩
      rcases hmust_fac O₁ c₁ hv₁.1 hv₂.1 hm₁ hm₁' with ⟨ax₁, q₁, rfl, h1ne⟩
      rcases hmust_fac O₂ c₂ hv₁.2.1 hv₂.2.1 hm₂ hm₂' with ⟨ax₂, q₂, rfl, h2ne⟩
      rcases hmust_fac O₃ c₃ hv₁.2.2 hv₂.2.2 hm₃ hm₃' with ⟨ax₃, q₃, rfl, h3ne⟩
      simp only [cubeLocIncomp, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hi12 hi13 hi23
      exact fin3_pigeonhole k ax₁ ax₂ ax₃ h1ne h2ne h3ne hi12.1 hi13.1 hi23.1
    exact point3_ext (hcoord_eq 0) (hcoord_eq 1) (hcoord_eq 2)
  rw [hbits_eq] at hw_eq
  exact add_left_cancel hw_eq

private theorem witnessCube_no_four_strict_generic (v : Point3)
    (O₁ O₂ O₃ O₄ : GenericContactSpec unitCubeRobot witnessTetScene)
    (h12 : O₁ ≠ O₂) (h13 : O₁ ≠ O₃) (h14 : O₁ ≠ O₄)
    (h23 : O₂ ≠ O₃) (h24 : O₂ ≠ O₄) (h34 : O₃ ≠ O₄) :
    ¬ (RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
       RealizesStrictContact O₃ v ∧ RealizesStrictContact O₄ v) := by
  rintro ⟨r1, r2, r3, r4⟩
  obtain ⟨b0, b1, b2, hC⟩ := cube_strict_contacts_corner (v := v)
  obtain ⟨c₁, heq₁, hfv₁, hm₁⟩ := hC O₁ r1
  obtain ⟨c₂, heq₂, hfv₂, hm₂⟩ := hC O₂ r2
  obtain ⟨c₃, heq₃, hfv₃, hm₃⟩ := hC O₃ r3
  obtain ⟨c₄, heq₄, hfv₄, hm₄⟩ := hC O₄ r4
  have ⟨hc12, hi12⟩ := cube_incomp_of_strict h12 r1 r2 hm₁ hm₂
  have ⟨hc13, hi13⟩ := cube_incomp_of_strict h13 r1 r3 hm₁ hm₃
  have ⟨hc14, hi14⟩ := cube_incomp_of_strict h14 r1 r4 hm₁ hm₄
  have ⟨hc23, hi23⟩ := cube_incomp_of_strict h23 r2 r3 hm₂ hm₃
  have ⟨hc24, hi24⟩ := cube_incomp_of_strict h24 r2 r4 hm₂ hm₄
  have ⟨hc34, hi34⟩ := cube_incomp_of_strict h34 r3 r4 hm₃ hm₄
  set w := cubeVert b0 b1 b2 + v
  have hsorted : ∀ (a b c d : CubeLocContact),
      cubeLocIdx a < cubeLocIdx b → cubeLocIdx b < cubeLocIdx c → cubeLocIdx c < cubeLocIdx d →
      cubeLocIncomp a b = false → cubeLocIncomp a c = false → cubeLocIncomp a d = false →
      cubeLocIncomp b c = false → cubeLocIncomp b d = false → cubeLocIncomp c d = false →
      inner ℝ (intPt (cubeLocNormZ a)) ((1000 : ℝ) • w) = (cubeLocRhsZ a : ℝ) →
      inner ℝ (intPt (cubeLocNormZ b)) ((1000 : ℝ) • w) = (cubeLocRhsZ b : ℝ) →
      inner ℝ (intPt (cubeLocNormZ c)) ((1000 : ℝ) • w) = (cubeLocRhsZ c : ℝ) →
      inner ℝ (intPt (cubeLocNormZ d)) ((1000 : ℝ) • w) = (cubeLocRhsZ d : ℝ) →
      (∀ m : Fin 4, w = wVert m → cubeLocForbidsVert a m = false) →
      (∀ m : Fin 4, w = wVert m → cubeLocForbidsVert b m = false) →
      (∀ m : Fin 4, w = wVert m → cubeLocForbidsVert c m = false) →
      (∀ m : Fin 4, w = wVert m → cubeLocForbidsVert d m = false) → False := by
    intro a b c d hab hbc hcd iab iac iad ibc ibd icd ea eb ec ed fa fb fc fd
    have hok := cube_quads_ok_all a b c d hab hbc hcd iab iac iad ibc ibd icd
    have htok := cube_triples_ok_all a b c hab hbc iab iac ibc
    obtain ⟨hD, hcr⟩ := tripleSys_unique_of_okZ htok ea eb ec
    simp only [quadCubeOkZ, beq_iff_eq, hD, ↓reduceIte, Bool.or_eq_true, bne_iff_ne,
      List.any_eq_true] at hok
    set D := det3Z (cubeLocNormZ a) (cubeLocNormZ b) (cubeLocNormZ c)
    set wx := det3Z (cubeLocRhsZ a, (cubeLocNormZ a).2.1, (cubeLocNormZ a).2.2)
      (cubeLocRhsZ b, (cubeLocNormZ b).2.1, (cubeLocNormZ b).2.2)
      (cubeLocRhsZ c, (cubeLocNormZ c).2.1, (cubeLocNormZ c).2.2)
    set wy := det3Z ((cubeLocNormZ a).1, cubeLocRhsZ a, (cubeLocNormZ a).2.2)
      ((cubeLocNormZ b).1, cubeLocRhsZ b, (cubeLocNormZ b).2.2)
      ((cubeLocNormZ c).1, cubeLocRhsZ c, (cubeLocNormZ c).2.2)
    set wz := det3Z ((cubeLocNormZ a).1, (cubeLocNormZ a).2.1, cubeLocRhsZ a)
      ((cubeLocNormZ b).1, (cubeLocNormZ b).2.1, cubeLocRhsZ b)
      ((cubeLocNormZ c).1, (cubeLocNormZ c).2.1, cubeLocRhsZ c)
    rcases hok with hdot_ne | ⟨m, _, hm_ok⟩
    · apply hdot_ne
      have hdot_r : (dotZ (cubeLocNormZ d) (wx, wy, wz) : ℝ) = ((D * cubeLocRhsZ d : ℤ) : ℝ) := by
        rw [← inner_intPt, ← hcr, inner_smul_right, ed]; push_cast; ring
      exact_mod_cast hdot_r
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hm_ok
      rcases hm_ok with ⟨⟨⟨hx, hy⟩, hz⟩, hforb⟩
      have hwm : w = wVert m := by
        have h1 : (D : ℝ) • ((1000 : ℝ) • w) = (D : ℝ) • intPt (wVertZ m) := by
          rw [hcr]
          apply point3_ext
          · simp [hx]
          · simp [hy]
          · simp [hz]
        have h2 : (1000 : ℝ) • w = intPt (wVertZ m) :=
          smul_right_injective Point3 (Int.cast_ne_zero.mpr hD) h1
        rw [wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, ← h2, smul_smul]; norm_num
      have hfa := fa m hwm; have hfb := fb m hwm; have hfc := fc m hwm; have hfd := fd m hwm
      rcases hforb with ((h | h) | h) | h
      · exact Bool.false_ne_true (hfa.symm.trans h)
      · exact Bool.false_ne_true (hfb.symm.trans h)
      · exact Bool.false_ne_true (hfc.symm.trans h)
      · exact Bool.false_ne_true (hfd.symm.trans h)
  have hincomp_symm : ∀ x y, cubeLocIncomp x y = cubeLocIncomp y x := fun x y => by
    cases x <;> cases y <;> first | rfl | (rename_i x1 y1 x2 y2; revert x1 y1 x2 y2; decide)
  let S : Finset CubeLocContact := {c₁, c₂, c₃, c₄}
  have hScard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hc12, hc13, hc14]),
      Finset.card_insert_of_notMem (by simp [hc23, hc24]),
      Finset.card_insert_of_notMem (by simp [hc34]), Finset.card_singleton]
  have hSprop : ∀ x ∈ S,
      inner ℝ (intPt (cubeLocNormZ x)) ((1000 : ℝ) • w) = (cubeLocRhsZ x : ℝ) ∧
      (∀ m : Fin 4, w = wVert m → cubeLocForbidsVert x m = false) := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨heq₁, hfv₁⟩
    · exact ⟨heq₂, hfv₂⟩
    · exact ⟨heq₃, hfv₃⟩
    · exact ⟨heq₄, hfv₄⟩
  have hSinc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → cubeLocIncomp x y = false := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy | exact hi12 | exact hi13 | exact hi14
      | exact hi23 | exact hi24 | exact hi34
      | (rw [hincomp_symm]; assumption)
  have : Std.Antisymm (fun x y => cubeLocIdx x ≤ cubeLocIdx y) :=
    ⟨fun _ _ h1 h2 => cubeLocIdx_inj (le_antisymm h1 h2)⟩
  let L : List CubeLocContact := S.sort (fun x y => cubeLocIdx x ≤ cubeLocIdx y)
  have hLlen : L.length = 4 := by rw [Finset.length_sort, hScard]
  have hLnd : L.Nodup := Finset.sort_nodup _ _
  have hLsort : L.Pairwise (fun x y => cubeLocIdx x ≤ cubeLocIdx y) := Finset.pairwise_sort _ _
  have hLmem : ∀ x ∈ L, x ∈ S := fun x hx => (Finset.mem_sort _).mp hx
  match hLeq : L with
  | [a, b, c, d] =>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hLnd
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hLsort
      have haS : a ∈ S := hLmem a (by simp)
      have hbS : b ∈ S := hLmem b (by simp)
      have hcS : c ∈ S := hLmem c (by simp)
      have hdS : d ∈ S := hLmem d (by simp)
      have hab_lt : cubeLocIdx a < cubeLocIdx b :=
        lt_of_le_of_ne hLsort.1.1 (fun h => hLnd.1.1 (cubeLocIdx_inj h))
      have hbc_lt : cubeLocIdx b < cubeLocIdx c :=
        lt_of_le_of_ne hLsort.2.1.1 (fun h => hLnd.2.1.1 (cubeLocIdx_inj h))
      have hcd_lt : cubeLocIdx c < cubeLocIdx d :=
        lt_of_le_of_ne hLsort.2.2.1 (fun h => hLnd.2.2.1 (cubeLocIdx_inj h))
      exact hsorted a b c d hab_lt hbc_lt hcd_lt
        (hSinc a haS b hbS hLnd.1.1) (hSinc a haS c hcS hLnd.1.2.1)
        (hSinc a haS d hdS hLnd.1.2.2) (hSinc b hbS c hcS hLnd.2.1.1)
        (hSinc b hbS d hdS hLnd.2.1.2) (hSinc c hcS d hdS hLnd.2.2.1)
        (hSprop a haS).1 (hSprop b hbS).1 (hSprop c hcS).1 (hSprop d hdS).1
        (hSprop a haS).2 (hSprop b hbS).2 (hSprop c hcS).2 (hSprop d hdS).2
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hLlen

/-- **Joint General Position Witness for the Unit Cube** (`Theorem 4`, `Corollary 8`):
`unitCubeRobot` and `witnessTetScene` satisfy all 17 standing conditions of `InGeneralPosition`. -/
theorem witnessCube_inGeneralPosition : InGeneralPosition unitCubeRobot witnessTetScene where
  face_not_parallel_robotEdge := by
    intro T hT e he
    rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
    rcases (mem_unitCubeRobot_edges e).mp he with ⟨ax, u, w, rfl⟩
    rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc, cubeEdge_dir, cubeAxisVec_eq_intPt]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
      cross3_intPt, real_inner_smul_left, inner_intPt]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (Int.cast_ne_zero.mpr (cube_cert_fn_ax fi ax)))
  edge_not_parallel_robotEdge := by
    intro eC heC eB heB
    rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
    rcases (mem_unitCubeRobot_edges eB).mp heB with ⟨ax, u, w, rfl⟩
    rw [ObstacleEdge.dir_eq_sub, hea, heb, cubeEdge_dir, cubeAxisVec_eq_intPt]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt]
    exact smul_ne_zero (by norm_num) (intPt_ne_zero_of_ne (cube_cert_ed_ax ei ax))
  edge_not_parallel_robotFace := by
    intro e he F hF
    rcases (witnessTetScene_mem_allEdges e).mp he with ⟨ei, hea, heb⟩
    rcases (mem_unitCubeRobot_faces F).mp hF with ⟨ax, side, rfl⟩
    change inner ℝ (cubeAxisVec ax) e.dir ≠ 0
    rw [cubeAxisVec_eq_intPt, ObstacleEdge.dir_eq_sub, hea, heb]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
    exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (cube_cert_ax_ed ei ax))
  face_not_parallel_robotFace := by
    intro T hT F hF
    rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
    rcases (mem_unitCubeRobot_faces F).mp hF with ⟨ax, side, rfl⟩
    change cross3 T.normal (cubeAxisVec ax) ≠ 0
    rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc, cubeAxisVec_eq_intPt]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt]
    exact smul_ne_zero (by norm_num) (smul_ne_zero (by norm_num)
      (intPt_ne_zero_of_ne (cube_cert_fn_cross_ax fi ax)))
  chord_not_parallel_face := by
    intro p₁ hp₁ p₂ hp₂ hne T hT
    rcases (mem_unitCubeRobot_vertices p₁).mp hp₁ with ⟨i1, j1, k1, rfl⟩
    rcases (mem_unitCubeRobot_vertices p₂).mp hp₂ with ⟨i2, j2, k2, rfl⟩
    rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
    have htne : (i1, j1, k1) ≠ (i2, j2, k2) := fun h => hne (by
      rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
    rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc, cubeVert_eq_intPt, cubeVert_eq_intPt,
      intPt_sub]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
      cross3_intPt, real_inner_smul_left, inner_intPt]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (Int.cast_ne_zero.mpr (cube_cert_chord_fn fi i1 j1 k1 i2 j2 k2 htne)))
  distinct_face_slices_nonparallel := by
    intro F hF T₁ hT₁ T₂ hT₂ hne
    rcases (mem_unitCubeRobot_faces F).mp hF with ⟨ax, side, rfl⟩
    rcases (witnessTetScene_mem_allFaces T₁).mp hT₁ with ⟨f₁, ha1, hb1, hc1⟩
    rcases (witnessTetScene_mem_allFaces T₂).mp hT₂ with ⟨f₂, ha2, hb2, hc2⟩
    have hfne : f₁ ≠ f₂ := fun h => hne (by
      subst h; exact ObstacleTriangle.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
        (hc1.trans hc2.symm))
    change det3 T₁.normal T₂.normal (cubeAxisVec ax) ≠ 0
    rw [ObstacleTriangle.normal_eq_cross3, ObstacleTriangle.normal_eq_cross3, ha1, hb1, hc1, ha2,
      hb2, hc2,
      cubeAxisVec_eq_intPt]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
      cross3_intPt, w_det3_smul_left, w_det3_smul_mid, det3_intPt]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
        (Int.cast_ne_zero.mpr (cube_cert_face_slices ax f₁ f₂ hfne)))))
  face_verts_distinct_height := by
    intro F hF T hT
    rcases (mem_unitCubeRobot_faces F).mp hF with ⟨ax, side, rfl⟩
    rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
    have hstep : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ →
        inner ℝ (cubeAxisVec ax) (wVert q₁) ≠ inner ℝ (cubeAxisVec ax) (wVert q₂) := by
      intro q₁ q₂ hne heq
      rw [cubeAxisVec_eq_intPt, wVert_eq_ptOfZ, wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt,
        ptOfZ_eq_smul_intPt,
        inner_smul_right, inner_smul_right, inner_intPt, inner_intPt] at heq
      have h1 : (dotZ (axisZ ax) (wVertZ q₁) : ℝ) = (dotZ (axisZ ax) (wVertZ q₂) : ℝ) :=
        mul_left_cancel₀ (by norm_num) heq
      exact cube_cert_vert_height ax q₁ q₂ hne (by exact_mod_cast h1)
    change inner ℝ (cubeAxisVec ax) T.a ≠ inner ℝ (cubeAxisVec ax) T.b ∧
      inner ℝ (cubeAxisVec ax) T.a ≠ inner ℝ (cubeAxisVec ax) T.c ∧
      inner ℝ (cubeAxisVec ax) T.b ≠ inner ℝ (cubeAxisVec ax) T.c
    rw [hTa, hTb, hTc]
    refine ⟨hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_⟩ <;> fin_cases fi <;> decide
  three_vertex_plane_gp := by
    intro p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
    rcases (mem_unitCubeRobot_vertices p₀).mp hp₀ with ⟨i0, j0, k0, rfl⟩
    rcases (mem_unitCubeRobot_vertices p₁).mp hp₁ with ⟨i1, j1, k1, rfl⟩
    rcases (mem_unitCubeRobot_vertices p₂).mp hp₂ with ⟨i2, j2, k2, rfl⟩
    have ht01 : (i0, j0, k0) ≠ (i1, j1, k1) := fun h => h01 (by
      rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
    have ht02 : (i0, j0, k0) ≠ (i2, j2, k2) := fun h => h02 (by
      rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
    have ht12 : (i1, j1, k1) ≠ (i2, j2, k2) := fun h => h12 (by
      rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl)
    have hcert := cube_three_vert_certs i0 j0 k0 i1 j1 k1 i2 j2 k2 ht01 ht02 ht12
    set nBZ := crossZ (subZ ((i1.val : ℤ), (j1.val : ℤ), (k1.val : ℤ))
      ((i0.val : ℤ), (j0.val : ℤ), (k0.val : ℤ)))
      (subZ ((i2.val : ℤ), (j2.val : ℤ), (k2.val : ℤ))
      ((i0.val : ℤ), (j0.val : ℤ), (k0.val : ℤ)))
    have hnB : cross3 (cubeVert i1 j1 k1 - cubeVert i0 j0 k0)
        (cubeVert i2 j2 k2 - cubeVert i0 j0 k0) = intPt nBZ := by
      rw [cubeVert_eq_intPt, cubeVert_eq_intPt, cubeVert_eq_intPt, intPt_sub, intPt_sub,
        cross3_intPt]
    dsimp only
    rw [hnB]
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, ha, hb, hc⟩
      rw [ObstacleTriangle.normal_eq_cross3, ha, hb, hc]
      simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
        cross3_intPt]
      exact smul_ne_zero (by norm_num) (smul_ne_zero (by norm_num)
        (intPt_ne_zero_of_ne (hcert.1 fi)))
    · intro T₁ hT₁ T₂ hT₂ hne
      rcases (witnessTetScene_mem_allFaces T₁).mp hT₁ with ⟨f₁, ha1, hb1, hc1⟩
      rcases (witnessTetScene_mem_allFaces T₂).mp hT₂ with ⟨f₂, ha2, hb2, hc2⟩
      have hfne : f₁ ≠ f₂ := fun h => hne (by
        subst h; exact ObstacleTriangle.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
          (hc1.trans hc2.symm))
      rw [ObstacleTriangle.normal_eq_cross3, ObstacleTriangle.normal_eq_cross3, ha1, hb1, hc1, ha2,
        hb2, hc2]
      simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
        cross3_intPt, w_det3_smul_left, w_det3_smul_mid, det3_intPt]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
        (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
          (Int.cast_ne_zero.mpr (hcert.2.1 f₁ f₂ hfne)))))
    · intro T hT
      rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, ha, hb, hc⟩
      have hstep : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ →
          inner ℝ (intPt nBZ) (wVert q₁) ≠ inner ℝ (intPt nBZ) (wVert q₂) := by
        intro q₁ q₂ hne heq
        rw [wVert_eq_ptOfZ, wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, ptOfZ_eq_smul_intPt,
          inner_smul_right,
          inner_smul_right, inner_intPt, inner_intPt] at heq
        have h1 : (dotZ nBZ (wVertZ q₁) : ℝ) = (dotZ nBZ (wVertZ q₂) : ℝ) :=
          mul_left_cancel₀ (by norm_num) heq
        exact hcert.2.2 q₁ q₂ hne (by exact_mod_cast h1)
      rw [ha, hb, hc]
      refine ⟨hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_⟩ <;> fin_cases fi <;> decide
  edge_proj_nonparallel := by
    intro eB heB e₁ he₁ e₂ he₂ hne
    rcases (mem_unitCubeRobot_edges eB).mp heB with ⟨ax, u, w, rfl⟩
    rcases (witnessTetScene_mem_allEdges e₁).mp he₁ with ⟨ei₁, ha1, hb1⟩
    rcases (witnessTetScene_mem_allEdges e₂).mp he₂ with ⟨ei₂, ha2, hb2⟩
    have heine : ei₁ ≠ ei₂ := fun h => hne (by
      subst h; exact ObstacleEdge.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm))
    rw [ObstacleEdge.dir_eq_sub, ObstacleEdge.dir_eq_sub, ha1, hb1, ha2, hb2, cubeEdge_dir,
      cubeAxisVec_eq_intPt]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_mid, det3_intPt]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (Int.cast_ne_zero.mpr (cube_cert_edge_proj ax ei₁ ei₂ heine)))
  distinct_verts_distinct_face_plane := by
    intro F₁ hF₁ F₂ hF₂ hpar q₁ hq₁ q₂ hq₂ hne
    rcases (mem_unitCubeRobot_faces F₁).mp hF₁ with ⟨ax₁, s₁, rfl⟩
    rcases (mem_unitCubeRobot_faces F₂).mp hF₂ with ⟨ax₂, s₂, rfl⟩
    rcases (witnessTetScene_mem_allVertices q₁).mp hq₁ with ⟨q1i, rfl⟩
    rcases (witnessTetScene_mem_allVertices q₂).mp hq₂ with ⟨q2i, rfl⟩
    have hax : ax₁ = ax₂ := (cubeFace_parallel_iff ax₁ ax₂ s₁ s₂).mp hpar
    subst hax
    have hqne : q1i ≠ q2i := fun h => hne (by rw [h])
    intro heq
    have hcalc : ∀ (s : Fin 2) (qi : Fin 4),
        inner ℝ (cubeFace ax₁ s).normal (wVert qi - (cubeFace ax₁ s).origin) =
          ((dotZ (axisZ ax₁) (wVertZ qi) - 1000 * (s.val : ℤ) : ℤ) : ℝ) / 1000 := fun s qi => by
      change inner ℝ (cubeAxisVec ax₁) (wVert qi - bitVal s • cubeAxisVec ax₁) = _
      rw [inner_sub_right, inner_smul_right, inner_cubeAxisVec, inner_cubeAxisVec,
        cubeAxisVec_apply_self, mul_one, ← inner_cubeAxisVec, cubeAxisVec_eq_intPt, wVert_eq_ptOfZ,
        ptOfZ_eq_smul_intPt, inner_smul_right, inner_intPt]
      have hs : bitVal s = (s.val : ℝ) := by fin_cases s <;> simp
      rw [hs]; push_cast; ring
    have heq' : inner ℝ (cubeFace ax₁ s₁).normal (wVert q1i - (cubeFace ax₁ s₁).origin) =
        inner ℝ (cubeFace ax₁ s₂).normal (wVert q2i - (cubeFace ax₁ s₂).origin) := heq
    rw [hcalc s₁ q1i, hcalc s₂ q2i] at heq'
    have hzeq : dotZ (axisZ ax₁) (wVertZ q1i) - 1000 * (s₁.val : ℤ) =
        dotZ (axisZ ax₁) (wVertZ q2i) - 1000 * (s₂.val : ℤ) := by
      have : ((dotZ (axisZ ax₁) (wVertZ q1i) - 1000 * (s₁.val : ℤ) : ℤ) : ℝ) =
          ((dotZ (axisZ ax₁) (wVertZ q2i) - 1000 * (s₂.val : ℤ) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    exact cube_cert_face_plane ax₁ s₁ s₂ q1i q2i hqne hzeq
  three_vertex_unique := by
    intro p₀ hp₀ p₁ hp₁ p₂ _ h01 _ _ T₀ hT₀ T₁ hT₁ T₂ _ _ _ _ v₁ hv₁
    exfalso
    rcases (mem_unitCubeRobot_vertices p₀).mp hp₀ with ⟨i0, j0, k0, rfl⟩
    rcases (mem_unitCubeRobot_vertices p₁).mp hp₁ with ⟨i1, j1, k1, rfl⟩
    have h1 := witnessTetScene_mem_body_of_face hT₀ hv₁.1
    have h2 := witnessTetScene_mem_body_of_face hT₁ hv₁.2.1
    have hdist := witnessTet_dist_lt h1 h2
    have hd : (cubeVert i0 j0 k0 + v₁) - (cubeVert i1 j1 k1 + v₁) =
        cubeVert i0 j0 k0 - cubeVert i1 j1 k1 := by abel
    rw [hd] at hdist
    apply h01
    have hc : ∀ k : Fin 3, cubeVert i0 j0 k0 k = cubeVert i1 j1 k1 k := fun k => by
      have hle : |cubeVert i0 j0 k0 k - cubeVert i1 j1 k1 k| < (1 : ℝ) / 10 := by
        have := (PiLp.norm_apply_le (cubeVert i0 j0 k0 - cubeVert i1 j1 k1) k).trans_lt hdist
        simpa [Real.norm_eq_abs] using this
      have ha : cubeVert i0 j0 k0 k = 0 ∨ cubeVert i0 j0 k0 k = 1 := by
        fin_cases k <;> simp [bitVal_eq_zero_or_one]
      have hb : cubeVert i1 j1 k1 k = 0 ∨ cubeVert i1 j1 k1 k = 1 := by
        fin_cases k <;> simp [bitVal_eq_zero_or_one]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hle ⊢ <;>
        norm_num at hle
    exact point3_ext (hc 0) (hc 1) (hc 2)
  three_strict_generic_unique := witnessCube_three_strict_generic_unique
  singly_deg_generic_unique := fun D O v₁ hv₁ v₂ hv₂ =>
    witnessCube_singly_deg_generic_unique_strong D O ⟨hv₁.2.1, hv₁.2.2⟩ ⟨hv₂.2.1, hv₂.2.2⟩
  no_four_strict_generic := witnessCube_no_four_strict_generic
  parallel_edges_not_same_obstacle_edge := by
    intro e₁ he₁ e₂ he₂ hne hpar eC heC
    rcases (mem_unitCubeRobot_edges e₁).mp he₁ with ⟨ax₁, u₁, v₁, rfl⟩
    rcases (mem_unitCubeRobot_edges e₂).mp he₂ with ⟨ax₂, u₂, v₂, rfl⟩
    rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
    have hax : ax₁ = ax₂ := (cubeEdge_parallel_iff ax₁ ax₂ u₁ v₁ u₂ v₂).mp hpar
    subst hax
    have huv : (u₁, v₁) ≠ (u₂, v₂) := fun h => hne (by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    rw [cubeEdge_a_eq_intPt, cubeEdge_a_eq_intPt, intPt_sub, cubeEdge_dir, cubeAxisVec_eq_intPt,
      ObstacleEdge.dir_eq_sub, hea, heb]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_det3_smul_right, det3_intPt]
    exact mul_ne_zero (by norm_num)
      (Int.cast_ne_zero.mpr (cube_cert_par_edges ax₁ u₁ v₁ u₂ v₂ huv ei))
  nonparallel_edges_contact_planes_nonparallel := by
    intro eB₁ heB₁ eB₂ heB₂ hnp eC₁ heC₁ eC₂ heC₂
    rcases (mem_unitCubeRobot_edges eB₁).mp heB₁ with ⟨ax₁, u₁, v₁, rfl⟩
    rcases (mem_unitCubeRobot_edges eB₂).mp heB₂ with ⟨ax₂, u₂, v₂, rfl⟩
    rcases (witnessTetScene_mem_allEdges eC₁).mp heC₁ with ⟨ei₁, ha1, hb1⟩
    rcases (witnessTetScene_mem_allEdges eC₂).mp heC₂ with ⟨ei₂, ha2, hb2⟩
    have hax : ax₁ ≠ ax₂ := fun h => hnp ((cubeEdge_parallel_iff ax₁ ax₂ u₁ v₁ u₂ v₂).mpr h)
    rw [ObstacleEdge.dir_eq_sub, ObstacleEdge.dir_eq_sub, ha1, hb1, ha2, hb2, cubeEdge_dir,
      cubeEdge_dir,
      cubeAxisVec_eq_intPt, cubeAxisVec_eq_intPt]
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt]
    exact smul_ne_zero (by norm_num) (smul_ne_zero (by norm_num)
      (intPt_ne_zero_of_ne (cube_cert_nonpar_edge_planes ax₁ ax₂ hax ei₁ ei₂)))
  no_two_distinct_singly_deg := fun D₁ D₂ hne v _ h1 h2 =>
    witnessCube_no_two_distinct_singly_deg_strong D₁ D₂ hne v h1 h2

end

end Papers.arxiv_2510_22386
