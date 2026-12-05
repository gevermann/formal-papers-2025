module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.SimPQPyramidBuild

import Mathlib.Tactic.Linarith

/-!
# Pyramid Level Specifications, Full Validity, and Quadratic Time Bound

This module completes the specification and worst-case quadratic time analysis of `buildPyramidM`
(`SimPQPyramidBuild.lean`):

* `Level1NodeRep` and `buildLevel1M_spec`: level-1 intersection specification and time bound.
* `buildLevelGe2M_spec` and `buildLevelsGe2M_spec`: diagonals `d ≥ 2` invariant preservation,
  conflict characterization, and quadratic time bound.
* `PyramidValid`, `buildPyramidM_valid`, and `buildPyramidM_time_le`: every alternating-path
  `SimPQInstance` runs `buildPyramidM S` in `O((S.size + 1)^2)` time and any returned pyramid
  satisfies `PyramidValid S pyr`.
-/

public section

namespace Papers.arxiv_2502_16621

/-- Helper: exact `Represents` characterization for a level-1 node at `(l, l + 1)`. -/
def Level1NodeRep (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes)
    (l : ℕ) (hl : l + 1 < k) (nodeL nodeR N : PyramidNode) : Prop :=
  ∀ l₀ : List (Fin (S.leafBound ⟨k + l, by omega⟩)),
    N.tree.Represents (l₀.map Fin.val) ↔
      (nodeL.tree.proj (fun y ↦ decide (y ∈ N.leftMap.toList))).Represents
        (l₀.map fun x ↦ N.leftMap.getD x.1 0) ∧
      (nodeR.tree.proj (fun y ↦ decide (y ∈ N.rightMap.toList))).Represents
        (l₀.map fun x ↦ N.rightMap.getD x.1 0) ∧
      (S.tree ⟨k + l, by omega⟩).Represents l₀

/-- Characterization of `Level1NodeRep`. -/
theorem level1NodeRep_iff (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes)
    (l : ℕ) (hl : l + 1 < k) (nodeL nodeR N : PyramidNode) :
    Level1NodeRep S k hk l hl nodeL nodeR N ↔
      ∀ l₀ : List (Fin (S.leafBound ⟨k + l, by omega⟩)),
        N.tree.Represents (l₀.map Fin.val) ↔
          (nodeL.tree.proj (fun y ↦ decide (y ∈ N.leftMap.toList))).Represents
            (l₀.map fun x ↦ N.leftMap.getD x.1 0) ∧
          (nodeR.tree.proj (fun y ↦ decide (y ∈ N.rightMap.toList))).Represents
            (l₀.map fun x ↦ N.rightMap.getD x.1 0) ∧
          (S.tree ⟨k + l, by omega⟩).Represents l₀ := Iff.rfl

/-- Helper: single step of `buildLevel1M` at index `l` (`l + 1 < k`). -/
private theorem buildLevel1M_step_spec {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {arcsArr : Array (SimPQArc S.numNodes S.leafBound)}
    (harcs_eq : arcsArr = S.arcs.toArray) (harcs : arcsArr.size = 2 * (k - 1))
    {l : ℕ} (hl : l + 1 < k)
    (hep : ∀ j, j + 1 < k →
      ∀ (h1 : 2 * j < S.arcs.length) (h2 : 2 * j + 1 < S.arcs.length),
        (S.arcs[2 * j]'h1).src.1 = k + j ∧ (S.arcs[2 * j]'h1).tgt.1 = j ∧
        (S.arcs[2 * j + 1]'h2).src.1 = k + j ∧ (S.arcs[2 * j + 1]'h2).tgt.1 = j + 1)
    (hnn : ∀ u : Fin S.numNodes, S.tree u ≠ .null)
    {nodeL nodeR : PyramidNode}
    (hL_v : NodeBasicValid nodeL) (hR_v : NodeBasicValid nodeR)
    (hL_nl : nodeL.numLeaves = S.leafBound ⟨l, by omega⟩)
    (hR_nl : nodeR.numLeaves = S.leafBound ⟨l + 1, by omega⟩) :
    let aL := arcsArr[2 * l]'(by omega)
    let aR := arcsArr[2 * l + 1]'(by omega)
    let srcU : Fin S.numNodes := ⟨k + l, by omega⟩
    let r := S.leafBound srcU
    have h1 : 2 * l < S.arcs.length := by rw [harcs_eq] at harcs; simp at harcs; omega
    have h2 : 2 * l + 1 < S.arcs.length := by rw [harcs_eq] at harcs; simp at harcs; omega
    have hMatch : aL.src = srcU ∧ aL.tgt = ⟨l, by omega⟩ ∧
        aR.src = srcU ∧ aR.tgt = ⟨l + 1, by omega⟩ := by
      have haL : aL = S.arcs[2 * l]'h1 := by simp [aL, harcs_eq]
      have haR : aR = S.arcs[2 * l + 1]'h2 := by simp [aR, harcs_eq]
      obtain ⟨e1, e2, e3, e4⟩ := hep l hl h1 h2
      exact ⟨Fin.ext (by rw [haL]; exact e1), Fin.ext (by rw [haL]; exact e2),
        Fin.ext (by rw [haR]; exact e3), Fin.ext (by rw [haR]; exact e4)⟩
    let leftMap : Array ℕ := Array.ofFn (fun x : Fin r ↦ (aL.leafMap (hMatch.1.symm ▸ x)).1)
    let rightMap : Array ℕ := Array.ofFn (fun x : Fin r ↦ (aR.leafMap (hMatch.2.2.1.symm ▸ x)).1)
    let projL := (projMapFinM nodeL.numLeaves r leftMap nodeL.tree).ret
    let projR := (projMapFinM nodeR.numLeaves r rightMap nodeR.tree).ret
    let Uc := (S.tree srcU).canonicalizeM.ret
    let inter₁ := (pqIntersectFinM projL projR).ret
    let inter₂ := (pqIntersectFinM inter₁ Uc).ret
    leftMap.size = r ∧ rightMap.size = r ∧
    (∀ x : Fin r, leftMap.getD x.1 0 = (aL.leafMap (hMatch.1.symm ▸ x)).1 ∧
      rightMap.getD x.1 0 = (aR.leafMap (hMatch.2.2.1.symm ▸ x)).1) ∧
    (∀ x, x < r → leftMap.getD x 0 < nodeL.numLeaves ∧ rightMap.getD x 0 < nodeR.numLeaves) ∧
    (inter₂.isNull = true →
      ∀ l₀ : List (Fin r),
        ¬ ((nodeL.tree.proj (fun y ↦ decide (y ∈ leftMap.toList))).Represents
              (l₀.map fun x ↦ leftMap.getD x.1 0) ∧
           (nodeR.tree.proj (fun y ↦ decide (y ∈ rightMap.toList))).Represents
              (l₀.map fun x ↦ rightMap.getD x.1 0) ∧
           (S.tree srcU).Represents l₀)) ∧
    (inter₂.isNull = false →
      let treeNat := (inter₂.mapM Fin.val).ret
      let node : PyramidNode := {
        numLeaves := r
        tree := treeNat
        leftParentIdx := 0
        rightParentIdx := 0
        leftMap := leftMap
        rightMap := rightMap
        originMidIdx := 0
        originPNode := .empty
        midChildIdx := #[]
      }
      NodeBasicValid node ∧
      NormalizedArc (fun i ↦ leftMap.getD i 0) treeNat nodeL.tree ∧
      NormalizedArc (fun i ↦ rightMap.getD i 0) treeNat nodeR.tree ∧
      Level1NodeRep S k hk l hl nodeL nodeR node) ∧
    (projMapFinM nodeL.numLeaves r leftMap nodeL.tree).time +
      (projMapFinM nodeR.numLeaves r rightMap nodeR.tree).time +
      (S.tree srcU).canonicalizeM.time +
      (pqIntersectFinM projL projR).time +
      (pqIntersectFinM inter₁ Uc).time +
      (inter₂.mapM Fin.val).time ≤
      9 * nodeL.numLeaves + 9 * nodeR.numLeaves + 14 * r + 4 * (S.tree srcU).nodeCount +
      112 * (r + 1) ^ 2 + 17 := by
  intro aL aR srcU r h1 h2 hMatch leftMap rightMap projL projR Uc inter₁ inter₂
  obtain ⟨hL_can, hL_ne, hL_perm⟩ := (nodeBasicValid_iff nodeL).mp hL_v
  obtain ⟨hR_can, hR_ne, hR_perm⟩ := (nodeBasicValid_iff nodeR).mp hR_v
  have hszL : leftMap.size = r := Array.size_ofFn
  have hszR : rightMap.size = r := Array.size_ofFn
  have hgetL : ∀ x : Fin r, leftMap.getD x.1 0 = (aL.leafMap (hMatch.1.symm ▸ x)).1 := fun x ↦ by
    simp [leftMap, Array.getD, x.2]
  have hgetR : ∀ x : Fin r, rightMap.getD x.1 0 = (aR.leafMap (hMatch.2.2.1.symm ▸ x)).1 :=
    fun x ↦ by simp [rightMap, Array.getD, x.2]
  have hcast_eq : ∀ {α : Type} {f : α → ℕ} {u v : α} (h : u = v) {a b : Fin (f v)},
      (h.symm ▸ a : Fin (f u)) = h.symm ▸ b → a = b := by
    intro _ _ u v h; cases h; intro _ _ heq; exact heq
  have hltL : ∀ idx (h : idx < r), leftMap[idx]'(hszL.symm ▸ h) < nodeL.numLeaves := fun idx h ↦ by
    simp only [leftMap, Array.getElem_ofFn, hL_nl]
    exact lt_of_lt_of_eq (aL.leafMap (hMatch.1.symm ▸ (⟨idx, h⟩ : Fin r))).2
      (congrArg S.leafBound hMatch.2.1)
  have hltR : ∀ idx (h : idx < r), rightMap[idx]'(hszR.symm ▸ h) < nodeR.numLeaves := fun idx h ↦ by
    simp only [rightMap, Array.getElem_ofFn, hR_nl]
    exact lt_of_lt_of_eq (aR.leafMap (hMatch.2.2.1.symm ▸ (⟨idx, h⟩ : Fin r))).2
      (congrArg S.leafBound hMatch.2.2.2)
  have hinjL : ∀ i j (hi : i < r) (hj : j < r),
      leftMap[i]'(hszL.symm ▸ hi) = leftMap[j]'(hszL.symm ▸ hj) → i = j := fun i j hi hj heq ↦ by
    simp only [leftMap, Array.getElem_ofFn] at heq
    have h1' : aL.leafMap (hMatch.1.symm ▸ (⟨i, hi⟩ : Fin r)) =
        aL.leafMap (hMatch.1.symm ▸ (⟨j, hj⟩ : Fin r)) := Fin.ext heq
    exact Fin.mk.inj (hcast_eq (f := S.leafBound) hMatch.1 (aL.leafMap_inj h1'))
  have hinjR : ∀ i j (hi : i < r) (hj : j < r),
      rightMap[i]'(hszR.symm ▸ hi) = rightMap[j]'(hszR.symm ▸ hj) → i = j := fun i j hi hj heq ↦ by
    simp only [rightMap, Array.getElem_ofFn] at heq
    have h1' : aR.leafMap (hMatch.2.2.1.symm ▸ (⟨i, hi⟩ : Fin r)) =
        aR.leafMap (hMatch.2.2.1.symm ▸ (⟨j, hj⟩ : Fin r)) := Fin.ext heq
    exact Fin.mk.inj (hcast_eq (f := S.leafBound) hMatch.2.2.1 (aR.leafMap_inj h1'))
  obtain ⟨hpL_can, hpL_ne, hpL_perm, hpL_rep, hpL_t⟩ :=
    projMapFinM_spec nodeL.numLeaves r leftMap hL_can hL_ne hL_perm hszL hltL hinjL
  obtain ⟨hpR_can, hpR_ne, hpR_perm, hpR_rep, hpR_t⟩ :=
    projMapFinM_spec nodeR.numLeaves r rightMap hR_can hR_ne hR_perm hszR hltR hinjR
  have hUc_ret : Uc = (S.tree srcU).canonicalize := PQTree.canonicalizeM_ret (S.tree srcU)
  have hUc_t : (S.tree srcU).canonicalizeM.time ≤ 4 * (S.tree srcU).nodeCount :=
    PQTree.canonicalizeM_time_le (S.tree srcU)
  have hUwf : (S.tree srcU).WellFormed := S.tree_wf srcU
  have hUc_can : Uc.IsCanonical := hUc_ret ▸ PQTree.canonicalize_isCanonical hUwf
  have hUc_ne : Uc ≠ .null := hUc_ret ▸ PQTree.canonicalize_ne_null hUwf (hnn srcU)
  have hUc_perm : Uc.leavesList.Perm (List.finRange r) := by
    rw [hUc_ret]
    have hnd1 := ((PQTree.isCanonical_iff _).mp (PQTree.canonicalize_isCanonical hUwf)).1
    refine (List.perm_ext_iff_of_nodup hnd1 (List.nodup_finRange r)).mpr fun x ↦ ?_
    rw [PQTree.canonicalize_eq_proj_true, PQTree.leavesList_proj]
    simp only [List.filter_true, List.mem_finRange, iff_true]
    have hlv := S.tree_leaves srcU (hnn srcU)
    exact (PQTree.mem_leaves _ _).mp (by rw [hlv]; exact Finset.mem_univ x)
  have hUc_rep : ∀ l₀ : List (Fin r), Uc.Represents l₀ ↔ (S.tree srcU).Represents l₀ := fun l₀ ↦ by
    rw [hUc_ret, PQTree.canonicalize_represents_iff hUwf]
  have hI1_ret : inter₁ = pqIntersect projL projR := pqIntersectFinM_ret hpL_can
  obtain ⟨hI1_can, hI1_perm, hI1_rep⟩ := pqIntersect_spec hpL_can hpR_can
    (fun _ _ ↦ hpL_perm.trans hpR_perm.symm)
  have hI1_can' : inter₁.IsCanonical := hI1_ret ▸ hI1_can
  have hI1_len : inter₁.leavesList.length ≤ r := by
    rw [hI1_ret]
    by_cases hn : pqIntersect projL projR = .null
    · rw [hn, PQTree.leavesList_null]; simp
    · rw [((hI1_perm hn).trans hpL_perm).length_eq, List.length_finRange]
  have hI2_ret : inter₂ = pqIntersect inter₁ Uc := pqIntersectFinM_ret hI1_can'
  have hperm12 : inter₁ ≠ .null → Uc ≠ .null → inter₁.leavesList.Perm Uc.leavesList :=
    fun hn _ ↦ (hI1_ret ▸ hI1_perm (hI1_ret ▸ hn)).trans (hpL_perm.trans hUc_perm.symm)
  obtain ⟨hI2_can, hI2_perm, hI2_rep⟩ := pqIntersect_spec hI1_can' hUc_can hperm12
  have hI2_rep_all : ∀ l₀ : List (Fin r),
      inter₂.Represents l₀ ↔
        (nodeL.tree.proj (fun y ↦ decide (y ∈ leftMap.toList))).Represents
          (l₀.map fun x ↦ leftMap.getD x.1 0) ∧
        (nodeR.tree.proj (fun y ↦ decide (y ∈ rightMap.toList))).Represents
          (l₀.map fun x ↦ rightMap.getD x.1 0) ∧
        (S.tree srcU).Represents l₀ := fun l₀ ↦ by
    rw [hI2_ret, hI2_rep l₀, hI1_ret, hI1_rep l₀, hpL_rep l₀, hpR_rep l₀, hUc_rep l₀, and_assoc]
    have hmL : (l₀.map fun x ↦ leftMap[x.1]'(hszL.symm ▸ x.2)) =
        l₀.map fun x ↦ leftMap.getD x.1 0 :=
      List.map_congr_left fun x _ ↦ by simp [Array.getD, hszL, x.2]
    have hmR : (l₀.map fun x ↦ rightMap[x.1]'(hszR.symm ▸ x.2)) =
        l₀.map fun x ↦ rightMap.getD x.1 0 :=
      List.map_congr_left fun x _ ↦ by simp [Array.getD, hszR, x.2]
    rw [hmL, hmR]
  have hmap_sp := PQTree.mapM_spec Fin.val inter₂
  refine ⟨hszL, hszR, fun x ↦ ⟨hgetL x, hgetR x⟩, fun x hx ↦ ?_, fun hnull l₀ h ↦ ?_,
    fun hne ↦ ?_, ?_⟩
  · have h1' : leftMap.getD x 0 = leftMap[x]'(hszL.symm ▸ hx) := by simp [Array.getD, hszL, hx]
    have h2' : rightMap.getD x 0 = rightMap[x]'(hszR.symm ▸ hx) := by simp [Array.getD, hszR, hx]
    exact ⟨h1' ▸ hltL x hx, h2' ▸ hltR x hx⟩
  · have hrep := (hI2_rep_all l₀).mpr h
    rw [(isNull_eq_true_iff _).mp hnull] at hrep
    exact PQTree.not_represents_null l₀ hrep
  · have hI2_ne : inter₂ ≠ .null := fun h ↦ by
      rw [h] at hne; exact Bool.noConfusion hne
    have hI1_ne : inter₁ ≠ .null := fun h ↦ by
      have : pqIntersect inter₁ Uc = .null := by rw [h, pqIntersect_eq]; rfl
      exact hI2_ne (hI2_ret.trans this)
    have hI2_can' : inter₂.IsCanonical := hI2_ret ▸ hI2_can
    have hI2_perm' : inter₂.leavesList.Perm (List.finRange r) :=
      (hI2_ret ▸ hI2_perm (hI2_ret ▸ hI2_ne)).trans
        ((hI1_ret ▸ hI1_perm (hI1_ret ▸ hI1_ne)).trans hpL_perm)
    have htn_can : (inter₂.map Fin.val).IsCanonical :=
      PQTree.map_isCanonical hI2_can' fun x _ y _ h ↦ Fin.ext h
    have htn_ne : inter₂.map Fin.val ≠ .null := PQTree.map_ne_null Fin.val hI2_ne
    have htn_perm : (inter₂.map Fin.val).leavesList.Perm (List.range r) := by
      rw [PQTree.leavesList_map]
      have h1' := hI2_perm'.map Fin.val
      have h2' : (List.finRange r).map Fin.val = List.range r :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rwa [h2'] at h1'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [nodeBasicValid_iff]; dsimp only; rw [hmap_sp.1]; exact ⟨htn_can, htn_ne, htn_perm⟩
    · rw [hmap_sp.1]
      exact normalizedArc_of_refines_projMapFin hL_can hL_ne hL_perm hszL hltL hinjL
        hI2_can' hI2_ne hI2_perm' fun l₀ hl₀ ↦ ((hI1_rep l₀).mp (hI1_ret ▸
          ((hI2_rep l₀).mp (hI2_ret ▸ hl₀)).1)).1
    · rw [hmap_sp.1]
      exact normalizedArc_of_refines_projMapFin hR_can hR_ne hR_perm hszR hltR hinjR
        hI2_can' hI2_ne hI2_perm' fun l₀ hl₀ ↦ ((hI1_rep l₀).mp (hI1_ret ▸
          ((hI2_rep l₀).mp (hI2_ret ▸ hl₀)).1)).2
    · rw [level1NodeRep_iff]; intro l₀; dsimp only; rw [hmap_sp.1]
      rw [PQTree.map_represents_iff_of_inj Fin.val_injective hI2_can'.wellFormed]
      constructor
      · rintro ⟨l₁, hl₁, heq⟩
        have hl10 : l₁ = l₀ := List.map_injective_iff.mpr Fin.val_injective heq.symm
        subst hl10; exact (hI2_rep_all l₁).mp hl₁
      · intro h; exact ⟨l₀, (hI2_rep_all l₀).mpr h, rfl⟩
  · have hL_nc : nodeL.tree.nodeCount ≤ 2 * nodeL.numLeaves + 1 := by
      have h := hL_can.nodeCount_le
      rw [hL_perm.length_eq, List.length_range] at h; exact h
    have hR_nc : nodeR.tree.nodeCount ≤ 2 * nodeR.numLeaves + 1 := by
      have h := hR_can.nodeCount_le
      rw [hR_perm.length_eq, List.length_range] at h; exact h
    have hpL_len : projL.leavesList.length ≤ r := by
      rw [hpL_perm.length_eq, List.length_finRange]
    have hpR_len : projR.leavesList.length ≤ r := by
      rw [hpR_perm.length_eq, List.length_finRange]
    have hUc_len : Uc.leavesList.length ≤ r := by
      rw [hUc_perm.length_eq, List.length_finRange]
    have htI1 : (pqIntersectFinM projL projR).time ≤ 56 * (r + 1) ^ 2 :=
      pqIntersectFinM_time_le hpL_can hpR_can hpL_len hpR_len
    have htI2 : (pqIntersectFinM inter₁ Uc).time ≤ 56 * (r + 1) ^ 2 :=
      pqIntersectFinM_time_le hI1_can' hUc_can hI1_len hUc_len
    have hI2_nc : inter₂.nodeCount ≤ 2 * r + 1 := by
      rw [hI2_ret]
      by_cases hn : pqIntersect inter₁ Uc = .null
      · rw [hn]; simp
      · have h := hI2_can.nodeCount_le
        have h1' := (hI2_perm hn).length_eq
        rw [h1'] at h; omega
    have hmt := hmap_sp.2
    omega

/-- Exact specification and quadratic-summable time bound of `buildLevel1M`. -/
theorem buildLevel1M_spec {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {arcsArr : Array (SimPQArc S.numNodes S.leafBound)}
    (harcs_eq : arcsArr = S.arcs.toArray) (harcs : arcsArr.size = 2 * (k - 1))
    {cells0 : Array (List PyramidNode)} (hv0 : PyramidPartialValid S k hk 0 cells0) :
    (∀ cells1, (buildLevel1M S k hk arcsArr harcs cells0).ret = some cells1 →
      PyramidPartialValid S k hk 1 cells1 ∧
      ∀ l (hl : l + 1 < k), ∀ nodeL ∈ cellAt k cells1 l l,
        ∀ nodeR ∈ cellAt k cells1 (l + 1) (l + 1),
          ∀ N ∈ cellAt k cells1 l (l + 1), Level1NodeRep S k hk l hl nodeL nodeR N) ∧
    ((buildLevel1M S k hk arcsArr harcs cells0).ret = Option.none →
      ∃ (l : ℕ) (hl : l + 1 < k),
        ∃ nodeL ∈ cellAt k cells0 l l, ∃ nodeR ∈ cellAt k cells0 (l + 1) (l + 1),
          ∃ (h1 : 2 * l < S.arcs.length) (h2 : 2 * l + 1 < S.arcs.length)
            (hs1 : (S.arcs[2 * l]'h1).src = ⟨k + l, by omega⟩)
            (hs2 : (S.arcs[2 * l + 1]'h2).src = ⟨k + l, by omega⟩),
            let r := S.leafBound ⟨k + l, by omega⟩
            let leftMap : Array ℕ :=
              Array.ofFn (fun x : Fin r ↦ ((S.arcs[2 * l]'h1).leafMap (hs1.symm ▸ x)).1)
            let rightMap : Array ℕ :=
              Array.ofFn (fun x : Fin r ↦ ((S.arcs[2 * l + 1]'h2).leafMap (hs2.symm ▸ x)).1)
            ∀ l₀ : List (Fin r),
              ¬ ((nodeL.tree.proj (fun y ↦ decide (y ∈ leftMap.toList))).Represents
                    (l₀.map fun x ↦ leftMap.getD x.1 0) ∧
                 (nodeR.tree.proj (fun y ↦ decide (y ∈ rightMap.toList))).Represents
                    (l₀.map fun x ↦ rightMap.getD x.1 0) ∧
                 (S.tree ⟨k + l, by omega⟩).Represents l₀)) ∧
    (buildLevel1M S k hk arcsArr harcs cells0).time ≤
      (k - 1) + ((List.range (k - 1)).map fun l ↦
        if hl : l + 1 < k then
          9 * S.leafBound ⟨l, by omega⟩ + 9 * S.leafBound ⟨l + 1, by omega⟩ +
          16 * S.leafBound ⟨k + l, by omega⟩ + 4 * (S.tree ⟨k + l, by omega⟩).nodeCount +
          112 * (S.leafBound ⟨k + l, by omega⟩ + 1) ^ 2 + 19
        else 0).sum := by
  let P : ℕ → Array (List PyramidNode) → Prop := fun m cur ↦
    cur.size = k * k ∧
    (∀ l, l < k → cellAt k cur l l = cellAt k cells0 l l) ∧
    (∀ l (hl : l < m) (hlk : l + 1 < k),
      ∃ N, cellAt k cur l (l + 1) = [N] ∧
        NodeBasicValid N ∧
        N.numLeaves = S.leafBound ⟨k + l, by omega⟩ ∧
        N.leftParentIdx = 0 ∧ N.rightParentIdx = 0 ∧
        N.leftMap.size = N.numLeaves ∧ N.rightMap.size = N.numLeaves ∧
        (∀ (x : Fin (S.leafBound ⟨k + l, by omega⟩))
            (h1 : 2 * l < S.arcs.length) (h2 : 2 * l + 1 < S.arcs.length)
            (hs1 : (S.arcs[2 * l]'h1).src = ⟨k + l, by omega⟩)
            (hs2 : (S.arcs[2 * l + 1]'h2).src = ⟨k + l, by omega⟩),
          N.leftMap.getD x.1 0 = ((S.arcs[2 * l]'h1).leafMap (hs1.symm ▸ x)).1 ∧
          N.rightMap.getD x.1 0 = ((S.arcs[2 * l + 1]'h2).leafMap (hs2.symm ▸ x)).1) ∧
        (∀ nodeL ∈ cellAt k cells0 l l,
          NormalizedArc (fun i ↦ N.leftMap.getD i 0) N.tree nodeL.tree ∧
          ∀ x, x < N.numLeaves → N.leftMap.getD x 0 < nodeL.numLeaves) ∧
        (∀ nodeR ∈ cellAt k cells0 (l + 1) (l + 1),
          NormalizedArc (fun i ↦ N.rightMap.getD i 0) N.tree nodeR.tree ∧
          ∀ x, x < N.numLeaves → N.rightMap.getD x 0 < nodeR.numLeaves) ∧
        (∀ nodeL ∈ cellAt k cells0 l l, ∀ nodeR ∈ cellAt k cells0 (l + 1) (l + 1),
          Level1NodeRep S k hk l hlk nodeL nodeR N))
  have hP0 : P 0 cells0 := ⟨hv0.cells_size, fun _ _ ↦ rfl, fun _ hl ↦ by omega⟩
  let bnd : ℕ → ℕ := fun l ↦
    if hl : l + 1 < k then
      9 * S.leafBound ⟨l, by omega⟩ + 9 * S.leafBound ⟨l + 1, by omega⟩ +
      16 * S.leafBound ⟨k + l, by omega⟩ + 4 * (S.tree ⟨k + l, by omega⟩).nodeCount +
      112 * (S.leafBound ⟨k + l, by omega⟩ + 1) ^ 2 + 19
    else 0
  let stepFn : ℕ → Array (List PyramidNode) →
      Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (List PyramidNode))) :=
    fun l cur ↦
      if hl : l + 1 < k then do
        let aL := arcsArr[2 * l]'(by omega)
        let aR := arcsArr[2 * l + 1]'(by omega)
        let srcU : Fin S.numNodes := ⟨k + l, by omega⟩
        let tgtL : Fin S.numNodes := ⟨l, by omega⟩
        let tgtR : Fin S.numNodes := ⟨l + 1, by omega⟩
        if hMatch : aL.src = srcU ∧ aL.tgt = tgtL ∧ aR.src = srcU ∧ aR.tgt = tgtR then do
          let U := S.tree srcU
          if U.isNull then pure Option.none
          else do
            let r := S.leafBound srcU
            let _ ← stepTicks (2 * r + 2)
            let leftMap : Array ℕ :=
              Array.ofFn (fun x : Fin r ↦ (aL.leafMap (hMatch.1.symm ▸ x)).1)
            let rightMap : Array ℕ :=
              Array.ofFn (fun x : Fin r ↦ (aR.leafMap (hMatch.2.2.1.symm ▸ x)).1)
            match ((cur[l * k + l]?).getD []), ((cur[(l + 1) * k + (l + 1)]?).getD []) with
            | [nodeL], [nodeR] => do
              let projL ← projMapFinM nodeL.numLeaves r leftMap nodeL.tree
              let projR ← projMapFinM nodeR.numLeaves r rightMap nodeR.tree
              let Uc ← U.canonicalizeM
              let inter₁ ← pqIntersectFinM projL projR
              let inter₂ ← pqIntersectFinM inter₁ Uc
              if inter₂.isNull then pure Option.none
              else do
                let treeNat ← inter₂.mapM Fin.val
                let node : PyramidNode := {
                  numLeaves := r, tree := treeNat, leftParentIdx := 0, rightParentIdx := 0,
                  leftMap := leftMap, rightMap := rightMap, originMidIdx := 0,
                  originPNode := .empty, midChildIdx := #[] }
                pure (some (cur.set! (l * k + (l + 1)) [node]))
            | _, _ => pure Option.none
        else pure Option.none
      else pure (some cur)
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (x : α), (pure x : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  have hkpos : 0 < k := hv0.k_pos
  have hstep : ∀ l cur, (hlk' : l < k - 1) → P l cur →
      (∀ cur', (stepFn l cur).ret = some cur' → P (l + 1) cur') ∧
      ((stepFn l cur).ret = Option.none →
        ∃ nodeL ∈ cellAt k cells0 l l, ∃ nodeR ∈ cellAt k cells0 (l + 1) (l + 1),
          ∃ (h1 : 2 * l < S.arcs.length) (h2 : 2 * l + 1 < S.arcs.length)
            (hs1 : (S.arcs[2 * l]'h1).src = ⟨k + l, by omega⟩)
            (hs2 : (S.arcs[2 * l + 1]'h2).src = ⟨k + l, by omega⟩),
            let r := S.leafBound ⟨k + l, by omega⟩
            let leftMap : Array ℕ :=
              Array.ofFn (fun x : Fin r ↦ ((S.arcs[2 * l]'h1).leafMap (hs1.symm ▸ x)).1)
            let rightMap : Array ℕ :=
              Array.ofFn (fun x : Fin r ↦ ((S.arcs[2 * l + 1]'h2).leafMap (hs2.symm ▸ x)).1)
            ∀ l₀ : List (Fin r),
              ¬ ((nodeL.tree.proj (fun y ↦ decide (y ∈ leftMap.toList))).Represents
                    (l₀.map fun x ↦ leftMap.getD x.1 0) ∧
                 (nodeR.tree.proj (fun y ↦ decide (y ∈ rightMap.toList))).Represents
                    (l₀.map fun x ↦ rightMap.getD x.1 0) ∧
                 (S.tree ⟨k + l, by omega⟩).Represents l₀)) ∧
      (stepFn l cur).time ≤ bnd l := by
    intro l cur hlk' hPl
    have hl : l + 1 < k := by omega
    obtain ⟨nodeL, hcellL0, hL_nl, _⟩ := hv0.level0 l (by omega)
    obtain ⟨nodeR, hcellR0, hR_nl, _⟩ := hv0.level0 (l + 1) hl
    have hL_v : NodeBasicValid nodeL := hv0.basic l l (le_refl l) (by omega) (by omega) nodeL
      (by simp [hcellL0])
    have hR_v : NodeBasicValid nodeR := hv0.basic (l + 1) (l + 1) (le_refl _) hl (by omega) nodeR
      (by simp [hcellR0])
    have hcurL : (cur[l * k + l]?).getD [] = [nodeL] := by
      rw [← cellAt_eq, hPl.2.1 l (by omega), hcellL0]
    have hcurR : (cur[(l + 1) * k + (l + 1)]?).getD [] = [nodeR] := by
      rw [← cellAt_eq, hPl.2.1 (l + 1) hl, hcellR0]
    have h1 : 2 * l < S.arcs.length := by have := hv0.arcs_len; omega
    have h2 : 2 * l + 1 < S.arcs.length := by have := hv0.arcs_len; omega
    have haL_eq : arcsArr[2 * l]'(by omega) = S.arcs[2 * l]'h1 := by simp [harcs_eq]
    have haR_eq : arcsArr[2 * l + 1]'(by omega) = S.arcs[2 * l + 1]'h2 := by simp [harcs_eq]
    obtain ⟨e1, e2, e3, e4⟩ := hv0.arcs_endpoints l hl h1 h2
    let srcU : Fin S.numNodes := ⟨k + l, by omega⟩
    let r := S.leafBound srcU
    have hMatch : (arcsArr[2 * l]'(by omega)).src = srcU ∧
        (arcsArr[2 * l]'(by omega)).tgt = ⟨l, by omega⟩ ∧
        (arcsArr[2 * l + 1]'(by omega)).src = srcU ∧
        (arcsArr[2 * l + 1]'(by omega)).tgt = ⟨l + 1, by omega⟩ :=
      ⟨Fin.ext (by rw [haL_eq]; exact e1), Fin.ext (by rw [haL_eq]; exact e2),
        Fin.ext (by rw [haR_eq]; exact e3), Fin.ext (by rw [haR_eq]; exact e4)⟩
    have hUnull : (S.tree srcU).isNull = false := by
      cases h : (S.tree srcU).isNull
      · rfl
      · exact absurd ((isNull_eq_true_iff _).mp h) (hv0.all_nonnull _)
    obtain ⟨hszL, hszR, hgetLR, hltLR, hnull_sp, hne_sp, ht_sp⟩ :=
      buildLevel1M_step_spec (hk := hk) harcs_eq harcs hl hv0.arcs_endpoints hv0.all_nonnull
        hL_v hR_v hL_nl hR_nl
    dsimp only at hszL hszR hgetLR hltLR hnull_sp hne_sp ht_sp
    let leftMap : Array ℕ :=
      Array.ofFn (fun x : Fin (S.leafBound srcU) ↦
        ((arcsArr[2 * l]'(by omega)).leafMap (hMatch.1.symm ▸ x)).1)
    let rightMap : Array ℕ :=
      Array.ofFn (fun x : Fin (S.leafBound srcU) ↦
        ((arcsArr[2 * l + 1]'(by omega)).leafMap (hMatch.2.2.1.symm ▸ x)).1)
    let projL := (projMapFinM nodeL.numLeaves r leftMap nodeL.tree).ret
    let projR := (projMapFinM nodeR.numLeaves r rightMap nodeR.tree).ret
    let Uc := (S.tree srcU).canonicalizeM.ret
    let inter₁ := (pqIntersectFinM projL projR).ret
    let inter₂ := (pqIntersectFinM inter₁ Uc).ret
    dsimp only [stepFn]
    rw [dite_eq_left hl, dite_eq_left hMatch, hUnull]
    simp only [Bool.false_eq_true, ↓reduceIte, hcurL, hcurR]
    have hst : (stepTicks (2 * r + 2)).time = 2 * r + 2 := rfl
    let tailM : Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (List PyramidNode))) :=
      if inter₂.isNull then pure Option.none
      else do
        let treeNat ← inter₂.mapM Fin.val
        let node : PyramidNode := {
          numLeaves := r, tree := treeNat, leftParentIdx := 0, rightParentIdx := 0,
          leftMap := leftMap, rightMap := rightMap, originMidIdx := 0,
          originPNode := .empty, midChildIdx := #[] }
        pure (some (cur.set! (l * k + (l + 1)) [node]))
    refine ⟨?_, ?_, ?_⟩
    · intro cur' hcur'
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind] at hcur'
      change tailM.ret = some cur' at hcur'
      dsimp only [tailM] at hcur'
      cases hni : inter₂.isNull with
      | true =>
        rw [hni] at hcur'
        simp only [↓reduceIte, Cslib.Algorithms.Lean.TimeM.ret_pure] at hcur'
        cases hcur'
      | false =>
        rw [hni] at hcur'
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure] at hcur'
        subst hcur'
        obtain ⟨hN_v, harcL, harcR, hN_rep⟩ := hne_sp hni
        let node : PyramidNode := {
          numLeaves := r, tree := (inter₂.mapM Fin.val).ret, leftParentIdx := 0,
          rightParentIdx := 0, leftMap := leftMap, rightMap := rightMap, originMidIdx := 0,
          originPNode := .empty, midChildIdx := #[] }
        refine ⟨by simp [hPl.1], fun l' hl' ↦ ?_, fun l' hl' hlk'' ↦ ?_⟩
        · rw [cellAt_eq, cells_set_getD cur hPl.1 (by omega) hl hl' hl']
          have hne : ¬ (l' = l ∧ l' = l + 1) := by omega
          simp only [hne, ↓reduceIte, ← cellAt_eq]
          exact hPl.2.1 l' hl'
        · rw [cellAt_eq, cells_set_getD cur hPl.1 (by omega) hl (by omega) hlk'']
          by_cases heql : l' = l
          · subst l'
            simp only [and_self, ↓reduceIte]
            refine ⟨node, rfl, hN_v, rfl, rfl, rfl, hszL, hszR,
              fun x h1' h2' hs1 hs2 ↦ ?_, fun nL hnL ↦ ?_, fun nR hnR ↦ ?_,
              fun nL hnL nR hnR ↦ ?_⟩
            · obtain ⟨hL', hR'⟩ := hgetLR x
              have haL' : arcsArr[2 * l]'(by omega) = S.arcs[2 * l]'h1' := by simp [harcs_eq]
              have haR' : arcsArr[2 * l + 1]'(by omega) = S.arcs[2 * l + 1]'h2' := by
                simp [harcs_eq]
              constructor
              · rw [hL']; generalize hMatch.1 = hM1; revert hM1; rw [haL']; intro; rfl
              · rw [hR']; generalize hMatch.2.2.1 = hM2; revert hM2; rw [haR']; intro; rfl
            · rw [hcellL0, List.mem_singleton] at hnL; subst hnL
              exact ⟨harcL, fun x hx ↦ (hltLR x hx).1⟩
            · rw [hcellR0, List.mem_singleton] at hnR; subst hnR
              exact ⟨harcR, fun x hx ↦ (hltLR x hx).2⟩
            · rw [hcellL0, List.mem_singleton] at hnL; subst hnL
              rw [hcellR0, List.mem_singleton] at hnR; subst hnR
              exact hN_rep
          · simp only [heql, false_and, ↓reduceIte, ← cellAt_eq]
            exact hPl.2.2 l' (by omega) hlk''
    · intro hnone
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind] at hnone
      change tailM.ret = Option.none at hnone
      dsimp only [tailM] at hnone
      cases hni : inter₂.isNull with
      | false =>
        rw [hni] at hnone
        simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Algorithms.Lean.TimeM.ret_bind,
          Cslib.Algorithms.Lean.TimeM.ret_pure] at hnone
        cases hnone
      | true =>
        have hs1' : (S.arcs[2 * l]'h1).src = srcU := Fin.ext e1
        have hs2' : (S.arcs[2 * l + 1]'h2).src = srcU := Fin.ext e3
        refine ⟨nodeL, by simp [hcellL0], nodeR, by simp [hcellR0], h1, h2, hs1', hs2', ?_⟩
        have hlm : (Array.ofFn fun x : Fin (S.leafBound srcU) ↦
            ((S.arcs[2 * l]'h1).leafMap (hs1'.symm ▸ x)).1) = leftMap := by
          dsimp only [leftMap]; congr 1; funext x
          generalize hMatch.1 = hM1; revert hM1; rw [haL_eq]; intro; rfl
        have hrm : (Array.ofFn fun x : Fin (S.leafBound srcU) ↦
            ((S.arcs[2 * l + 1]'h2).leafMap (hs2'.symm ▸ x)).1) = rightMap := by
          dsimp only [rightMap]; congr 1; funext x
          generalize hMatch.2.2.1 = hM2; revert hM2; rw [haR_eq]; intro; rfl
        rw [hlm, hrm]
        exact hnull_sp hni
    · repeat rw [hbind_t]
      rw [hst]
      change 2 * r + 2 + ((projMapFinM nodeL.numLeaves r leftMap nodeL.tree).time +
        ((projMapFinM nodeR.numLeaves r rightMap nodeR.tree).time +
          ((S.tree srcU).canonicalizeM.time + ((pqIntersectFinM projL projR).time +
            ((pqIntersectFinM inter₁ Uc).time + tailM.time))))) ≤ bnd l
      have hif_t : tailM.time ≤ (inter₂.mapM Fin.val).time := by
        dsimp only [tailM]
        split_ifs
        · rw [hpure_t]; exact Nat.zero_le _
        · rw [hbind_t, hpure_t, add_zero]
      have ht_sp' : (projMapFinM nodeL.numLeaves r leftMap nodeL.tree).time +
          (projMapFinM nodeR.numLeaves r rightMap nodeR.tree).time +
          (S.tree srcU).canonicalizeM.time + (pqIntersectFinM projL projR).time +
          (pqIntersectFinM inter₁ Uc).time + (inter₂.mapM Fin.val).time ≤
          9 * nodeL.numLeaves + 9 * nodeR.numLeaves + 14 * r +
          4 * (S.tree srcU).nodeCount + 112 * (r + 1) ^ 2 + 17 := ht_sp
      have hbnd_eq : bnd l =
          9 * nodeL.numLeaves + 9 * nodeR.numLeaves + 16 * r +
          4 * (S.tree srcU).nodeCount + 112 * (r + 1) ^ 2 + 19 := by
        dsimp only [bnd]
        rw [dite_eq_left hl, hL_nl, hR_nl]
      rw [hbnd_eq]
      omega
  have hscan := scanRangeOptM_spec stepFn P bnd 0 (k - 1) cells0 hP0 fun l cur _ hlk' hPl ↦ by
    simp only [Nat.zero_add] at hlk'
    obtain ⟨hs, _, ht⟩ := hstep l cur hlk' hPl
    exact ⟨hs, ht⟩
  refine ⟨fun cells1 hcells1 ↦ ?_, fun hnone ↦ ?_, ?_⟩
  · rw [buildLevel1M_eq] at hcells1
    have hP1 := hscan.1 cells1 hcells1
    simp only [Nat.zero_add] at hP1
    refine ⟨⟨hv0.k_pos, hv0.arcs_len, hv0.arcs_endpoints, hP1.1, hv0.all_nonnull,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, fun l hl nL hnL nR hnR N hN ↦ ?_⟩
    · intro l r hlr hrk hd N hN
      by_cases heq : l = r
      · subst heq; rw [hP1.2.1 l hrk] at hN
        exact hv0.basic l l (le_refl l) hrk (by omega) N hN
      · have hr1 : r = l + 1 := by omega
        subst hr1
        obtain ⟨N0, hcell, hnb, _⟩ := hP1.2.2 l (by omega) hrk
        rw [hcell, List.mem_singleton] at hN; subst hN; exact hnb
    · intro l hl; rw [hP1.2.1 l hl]; exact hv0.level0 l hl
    · intro l hl _
      obtain ⟨N, hcell, _, hnl, hlp, hrp, hszL, hszR, hget, hL, hR, hrep⟩ :=
        hP1.2.2 l (by omega) hl
      refine ⟨N, hcell, hnl, hlp, hrp, hszL, hszR, hget,
        fun nL hnL ↦ hL nL (hP1.2.1 l (by omega) ▸ hnL),
        fun nR hnR ↦ hR nR (hP1.2.1 (l + 1) hl ▸ hnR), fun l₀ hre ↦ ?_⟩
      obtain ⟨nL, hnL, _, _⟩ := hv0.level0 l (by omega)
      obtain ⟨nR, hnR, _, _⟩ := hv0.level0 (l + 1) hl
      exact ((level1NodeRep_iff _ _ _ _ _ _ _ _).mp
        (hrep nL (by simp [hnL]) nR (by simp [hnR])) l₀ |>.mp hre).2.2
    · intro l r hlr _ hd; omega
    · intro l r hlr _ hd; omega
    · intro l r hlr _ hd; omega
    · obtain ⟨N0, hcell, _, _, _, _, _, _, _, _, _, hrep⟩ := hP1.2.2 l (by omega) hl
      rw [hcell, List.mem_singleton] at hN; subst hN
      exact hrep nL (hP1.2.1 l (by omega) ▸ hnL) nR (hP1.2.1 (l + 1) hl ▸ hnR)
  · rw [buildLevel1M_eq] at hnone
    obtain ⟨l, cur, _, hl, hPl, hstep_none⟩ := scanRangeOptM_ret_none_exists stepFn P 0 (k - 1)
      cells0 hP0 (fun l cur _ hl hPl ↦ (hstep l cur (by omega) hPl).1) hnone
    exact ⟨l, by omega, (hstep l cur (by omega) hPl).2.1 hstep_none⟩
  · rw [buildLevel1M_eq]
    change (scanRangeOptM stepFn 0 (k - 1) cells0).time ≤ _
    simpa only [bnd, Nat.zero_add] using hscan.2

/-! ### Level-`d ≥ 2` Builders (`buildLevelGe2M`, `buildLevelsGe2M`) -/

/-- Exact specification and state-independent time bound of `buildLevelGe2M`. -/
theorem buildLevelGe2M_spec {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {d : ℕ} (hd2 : 2 ≤ d) (hdk : d < k)
    {cells : Array (List PyramidNode)} (hv : PyramidPartialValid S k hk (d - 1) cells) :
    (∀ cells', (buildLevelGe2M k d cells).ret = some cells' →
      PyramidPartialValid S k hk d cells' ∧
      (∀ l r, l ≤ r → r < k → r - l < d → cellAt k cells' l r = cellAt k cells l r) ∧
      (∀ l, l + d < k → ∀ W ∈ cellAt k cells' l (l + d),
        Level2NodeSpec (cellAt k cells (l + 1) (l + d - 1)) (cellAt k cells l (l + d - 1))
          (cellAt k cells (l + 1) (l + d)) W)) ∧
    ((buildLevelGe2M k d cells).ret = Option.none →
      ∃ l, l + d < k ∧
        CellConflictWitness (cellAt k cells (l + 1) (l + d - 1))
          (cellAt k cells l (l + d - 1)) (cellAt k cells (l + 1) (l + d))) ∧
    (buildLevelGe2M k d cells).time ≤
      (k - d) + ((List.range (k - d)).map fun l ↦ cellTimeCap S k hk l (l + d)).sum := by
  let P : ℕ → Array (List PyramidNode) → Prop := fun m cur ↦
    cur.size = k * k ∧
    (∀ l r, l ≤ r → r < k → r - l < d → cellAt k cur l r = cellAt k cells l r) ∧
    (∀ l, l < m → l + d < k →
      let nodes := cellAt k cur l (l + d)
      let mids := cellAt k cells (l + 1) (l + d - 1)
      let candsL := cellAt k cells l (l + d - 1)
      let candsR := cellAt k cells (l + 1) (l + d)
      (∀ W ∈ nodes, Level2NodeSpec mids candsL candsR W) ∧
      (∀ (i j : ℕ) (hi : i < nodes.length) (hj : j < nodes.length),
        (nodes[i]'hi).originMidIdx = (nodes[j]'hj).originMidIdx →
        (nodes[i]'hi).originPNode = (nodes[j]'hj).originPNode → i = j) ∧
      (∀ (midIdx : ℕ) (hm : midIdx < mids.length),
        let M := mids[midIdx]'hm
        ∀ μ ∈ M.tree.pNodes3,
          ∀ (lIdx : ℕ) (hlp : lIdx < candsL.length) (rIdx : ℕ) (hrp : rIdx < candsR.length),
            let UL := candsL[lIdx]'hlp
            let UR := candsR[rIdx]'hrp
            UL.rightParentIdx = midIdx → UR.leftParentIdx = midIdx →
            HitsTwoChildren μ UL UL.rightMap → HitsTwoChildren μ UR UR.leftMap →
            (∃ c₁ c₂, c₁ ≠ c₂ ∧ ChildHit μ UL UL.rightMap c₁ ∧ ChildHit μ UR UR.leftMap c₁ ∧
              ChildHit μ UL UL.rightMap c₂ ∧ ChildHit μ UR UR.leftMap c₂) →
            ∃ W ∈ nodes, W.originMidIdx = midIdx ∧ W.originPNode = μ ∧
              W.leftParentIdx = lIdx ∧ W.rightParentIdx = rIdx ∧
              ∀ c, ChildHit μ UL UL.rightMap c → ChildHit μ UR UR.leftMap c →
                ∃ idx, idx < W.numLeaves ∧ W.midChildIdx.getD idx 0 = c))
  have hP0 : P 0 cells := ⟨hv.cells_size, fun _ _ _ _ _ ↦ rfl, fun _ h ↦ by omega⟩
  let stepFn : ℕ → Array (List PyramidNode) →
      Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (List PyramidNode))) :=
    fun l cur ↦ do
      let r := l + d
      let mids := (cur[(l + 1) * k + (r - 1)]?).getD []
      let candsL := (cur[l * k + (r - 1)]?).getD []
      let candsR := (cur[(l + 1) * k + r]?).getD []
      let res ← buildCellM candsL candsR 0 mids []
      match res with
      | Option.none => pure Option.none
      | some nodes => pure (some (cur.set! (l * k + r) nodes))
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (x : α), (pure x : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  have hstep : ∀ l cur, l < k - d → P l cur →
      (∀ cur', (stepFn l cur).ret = some cur' → P (l + 1) cur') ∧
      ((stepFn l cur).ret = Option.none →
        CellConflictWitness (cellAt k cells (l + 1) (l + d - 1))
          (cellAt k cells l (l + d - 1)) (cellAt k cells (l + 1) (l + d))) ∧
      (stepFn l cur).time ≤ cellTimeCap S k hk l (l + d) := by
    intro l cur hld hPl
    have hlr : l + 2 ≤ l + d := by omega
    have hrk : l + d < k := by omega
    have hmid_eq : (cur[(l + 1) * k + (l + d - 1)]?).getD [] =
        cellAt k cells (l + 1) (l + d - 1) := by
      rw [← cellAt_eq]; exact hPl.2.1 (l + 1) (l + d - 1) (by omega) (by omega) (by omega)
    have hL_eq : (cur[l * k + (l + d - 1)]?).getD [] = cellAt k cells l (l + d - 1) := by
      rw [← cellAt_eq]; exact hPl.2.1 l (l + d - 1) (by omega) (by omega) (by omega)
    have hR_eq : (cur[(l + 1) * k + (l + d)]?).getD [] = cellAt k cells (l + 1) (l + d) := by
      rw [← cellAt_eq]; exact hPl.2.1 (l + 1) (l + d) (by omega) hrk (by omega)
    obtain ⟨hcell_some, hcell_none⟩ := hv.buildCellM_ret_spec (l := l) (r := l + d)
      hlr hrk (by omega)
    have hcell_t := hv.buildCellM_time_le_cap (l := l) (r := l + d) hlr hrk (by omega)
    dsimp only [stepFn]
    rw [hmid_eq, hL_eq, hR_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro cur' hcur'
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind] at hcur'
      cases hres : (buildCellM (cellAt k cells l (l + d - 1))
          (cellAt k cells (l + 1) (l + d)) 0 (cellAt k cells (l + 1) (l + d - 1)) []).ret with
      | none =>
        simp only [hres, Cslib.Algorithms.Lean.TimeM.ret_pure] at hcur'; cases hcur'
      | some nodes =>
        simp only [hres, Option.some.injEq, Cslib.Algorithms.Lean.TimeM.ret_pure] at hcur'
        subst hcur'
        refine ⟨by simp [hPl.1], fun a b hab hbk hlt ↦ ?_, fun a ha had ↦ ?_⟩
        · rw [cellAt_eq, cells_set_getD cur hPl.1 (by omega) hrk (by omega) hbk]
          have hne : ¬ (a = l ∧ b = l + d) := by omega
          simp only [hne, ↓reduceIte, ← cellAt_eq]
          exact hPl.2.1 a b hab hbk hlt
        · rw [cellAt_eq, cells_set_getD cur hPl.1 (by omega) hrk (by omega) had]
          by_cases heqa : a = l
          · subst heqa
            simp only [and_self, ↓reduceIte]
            exact hcell_some nodes hres
          · simp only [heqa, false_and, ↓reduceIte, ← cellAt_eq]
            exact hPl.2.2 a (by omega) had
    · intro hnone
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind] at hnone
      cases hres : (buildCellM (cellAt k cells l (l + d - 1))
          (cellAt k cells (l + 1) (l + d)) 0 (cellAt k cells (l + 1) (l + d - 1)) []).ret with
      | none => exact hcell_none hres
      | some nodes =>
        simp only [hres, Cslib.Algorithms.Lean.TimeM.ret_pure] at hnone; cases hnone
    · rw [hbind_t]
      cases (buildCellM (cellAt k cells l (l + d - 1)) (cellAt k cells (l + 1) (l + d)) 0
          (cellAt k cells (l + 1) (l + d - 1)) []).ret with
      | none => rw [hpure_t, add_zero]; exact hcell_t
      | some _ => rw [hpure_t, add_zero]; exact hcell_t
  have hscan := scanRangeOptM_spec stepFn P (fun l ↦ cellTimeCap S k hk l (l + d))
    0 (k - d) cells hP0 fun l cur _ hld hPl ↦ by
      simp only [Nat.zero_add] at hld
      obtain ⟨hs, _, ht⟩ := hstep l cur hld hPl
      exact ⟨hs, ht⟩
  refine ⟨fun cells' hcells' ↦ ?_, fun hnone ↦ ?_, ?_⟩
  · rw [buildLevelGe2M_eq] at hcells'
    have hPd := hscan.1 cells' hcells'
    simp only [Nat.zero_add] at hPd
    have hpres := hPd.2.1
    refine ⟨⟨hv.k_pos, hv.arcs_len, hv.arcs_endpoints, hPd.1, hv.all_nonnull,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, hpres, fun l hld W hW ↦ (hPd.2.2 l (by omega) hld).1 W hW⟩
    · intro l r hlr hrk hd W hW
      by_cases hlt : r - l < d
      · rw [hpres l r hlr hrk hlt] at hW
        exact hv.basic l r hlr hrk (by omega) W hW
      · have heq : r = l + d := by omega
        subst heq
        exact ((level2NodeSpec_iff _ _ _ _).mp ((hPd.2.2 l (by omega) hrk).1 W hW)).1
    · intro l hl; rw [hpres l l (le_refl l) hl (by omega)]; exact hv.level0 l hl
    · intro l hl _
      rw [hpres l (l + 1) (by omega) hl (by omega)]
      obtain ⟨N, hcell, hnl, hlp, hrp, hszL, hszR, hget, hL, hR, hrep⟩ :=
        hv.level1 l hl (by omega)
      exact ⟨N, hcell, hnl, hlp, hrp, hszL, hszR, hget,
        fun nL hnL ↦ hL nL (hpres l l (le_refl l) (by omega) (by omega) ▸ hnL),
        fun nR hnR ↦ hR nR (hpres (l + 1) (l + 1) (le_refl _) hl (by omega) ▸ hnR), hrep⟩
    · intro l r hlr hrk hd W hW
      by_cases hlt : r - l < d
      · rw [hpres l r (by omega) hrk hlt] at hW
        rw [hpres (l + 1) (r - 1) (by omega) (by omega) (by omega),
          hpres l (r - 1) (by omega) (by omega) (by omega),
          hpres (l + 1) r (by omega) hrk (by omega)]
        exact hv.level2_node l r hlr hrk (by omega) W hW
      · have heq : r = l + d := by omega
        subst heq
        rw [hpres (l + 1) (l + d - 1) (by omega) (by omega) (by omega),
          hpres l (l + d - 1) (by omega) (by omega) (by omega),
          hpres (l + 1) (l + d) (by omega) hrk (by omega)]
        obtain ⟨_, h2l, hm, hlp, hrp, hμ, hpL, hpR, hszL, hszR, hszM, harcL, harcR, hidx,
          hstr, _⟩ := (level2NodeSpec_iff _ _ _ _).mp ((hPd.2.2 l (by omega) hrk).1 W hW)
        exact ⟨h2l, hm, hlp, hrp, hμ, hpL, hpR, hszL, hszR, hszM, harcL, harcR, hidx, hstr⟩
    · intro l r hlr hrk hd i j hi hj hm_eq hp_eq
      by_cases hlt : r - l < d
      · have hc := hpres l r (by omega) hrk hlt
        exact hv.level2_uniq l r hlr hrk (by omega) i j (hc ▸ hi) (hc ▸ hj)
          (by simpa only [hc] using hm_eq) (by simpa only [hc] using hp_eq)
      · have heq : r = l + d := by omega
        subst heq
        exact (hPd.2.2 l (by omega) hrk).2.1 i j hi hj hm_eq hp_eq
    · dsimp only
      intro l r hlr hrk hd mIdx hm μ hμ lIdx hlp rIdx hrp hpL hpR hhL hhR hex
      by_cases hlt : r - l < d
      · have hc := hpres l r (by omega) hrk hlt
        have hcM := hpres (l + 1) (r - 1) (by omega) (by omega) (by omega)
        have hcL := hpres l (r - 1) (by omega) (by omega) (by omega)
        have hcR := hpres (l + 1) r (by omega) hrk (by omega)
        rw [hc]
        simpa only [hcL, hcR] using hv.level2_complete l r hlr hrk (by omega) mIdx (hcM ▸ hm) μ
          (by simpa only [hcM] using hμ) lIdx (hcL ▸ hlp) rIdx (hcR ▸ hrp)
          (by simpa only [hcL] using hpL) (by simpa only [hcR] using hpR)
          (by simpa only [hcL] using hhL) (by simpa only [hcR] using hhR)
          (by simpa only [hcL, hcR] using hex)
      · have heq : r = l + d := by omega
        subst heq
        have hcM := hpres (l + 1) (l + d - 1) (by omega) (by omega) (by omega)
        have hcL := hpres l (l + d - 1) (by omega) (by omega) (by omega)
        have hcR := hpres (l + 1) (l + d) (by omega) hrk (by omega)
        simpa only [hcL, hcR] using (hPd.2.2 l (by omega) hrk).2.2 mIdx (hcM ▸ hm) μ
          (by simpa only [hcM] using hμ) lIdx (hcL ▸ hlp) rIdx (hcR ▸ hrp)
          (by simpa only [hcL] using hpL) (by simpa only [hcR] using hpR)
          (by simpa only [hcL] using hhL) (by simpa only [hcR] using hhR)
          (by simpa only [hcL, hcR] using hex)
  · rw [buildLevelGe2M_eq] at hnone
    obtain ⟨l, cur, _, hl, hPl, hstep_none⟩ := scanRangeOptM_ret_none_exists stepFn P 0 (k - d)
      cells hP0 (fun l cur _ hl hPl ↦ (hstep l cur (by omega) hPl).1) hnone
    exact ⟨l, by omega, (hstep l cur (by omega) hPl).2.1 hstep_none⟩
  · rw [buildLevelGe2M_eq]
    change (scanRangeOptM stepFn 0 (k - d) cells).time ≤ _
    simpa only [Nat.zero_add] using hscan.2

/-- Exact specification and quadratic time bound of `buildLevelsGe2M`. -/
theorem buildLevelsGe2M_spec {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {cells1 : Array (List PyramidNode)} (hv1 : PyramidPartialValid S k hk 1 cells1) :
    (∀ cells2, (buildLevelsGe2M k cells1).ret = some cells2 →
      PyramidPartialValid S k hk (k - 1) cells2) ∧
    (buildLevelsGe2M k cells1).time ≤
      6 * k ^ 2 + 1440 * ((List.range k).map (sinkBound S k hk)).sum ^ 2 := by
  let P : ℕ → Array (List PyramidNode) → Prop := fun d cur ↦
    PyramidPartialValid S k hk (d - 1) cur
  let bnd : ℕ → ℕ := fun d ↦
    (k - d) + ((List.range (k - d)).map fun l ↦ cellTimeCap S k hk l (l + d)).sum
  have hP2 : P 2 cells1 := hv1
  have hscan := scanRangeOptM_spec (fun d cur ↦ buildLevelGe2M k d cur) P bnd 2 (k - 2) cells1 hP2
    fun d cur hd1 hd2 hPd ↦ by
      have hdk : d < k := by omega
      obtain ⟨hs, _, ht⟩ := buildLevelGe2M_spec hd1 hdk hPd
      exact ⟨fun cur' hcur' ↦ (hs cur' hcur').1, ht⟩
  refine ⟨fun cells2 hcells2 ↦ ?_, ?_⟩
  · rw [buildLevelsGe2M_eq] at hcells2
    have hP := hscan.1 cells2 hcells2
    by_cases hk2 : 2 ≤ k
    · have heq : 2 + (k - 2) - 1 = k - 1 := by omega
      change PyramidPartialValid S k hk (2 + (k - 2) - 1) cells2 at hP
      rwa [heq] at hP
    · have hk1 : k = 1 := by have := hv1.k_pos; omega
      have hcells_eq : cells2 = cells1 := by
        have hk20 : k - 2 = 0 := by omega
        rw [hk20, scanRangeOptM_zero] at hcells2
        simp only [Option.some.injEq, Cslib.Algorithms.Lean.TimeM.ret_pure] at hcells2
        exact hcells2.symm
      subst hcells_eq
      have h0 : k - 1 = 0 := by omega
      rw [h0]
      exact ⟨hv1.k_pos, hv1.arcs_len, hv1.arcs_endpoints, hv1.cells_size, hv1.all_nonnull,
        fun l r hlr hrk hd ↦ hv1.basic l r hlr hrk (by omega), hv1.level0,
        fun _ _ h ↦ by omega, fun _ _ _ _ h ↦ by omega, fun _ _ _ _ h ↦ by omega,
        fun _ _ _ _ h ↦ by omega⟩
  · have hsum_cap := sum_cellTimeCap_le S k hk
    have ht := hscan.2
    have hreidx : (k - 2) + ((List.range (k - 2)).map fun t ↦ bnd (2 + t)).sum =
        ((List.range (k - 2)).map fun d ↦
          1 + ((List.range (k - (d + 2))).map fun l ↦
            1 + cellTimeCap S k hk l (l + d + 2)).sum).sum := by
      have hgen : ∀ ds : List ℕ,
          ds.length + (ds.map fun d ↦ bnd (2 + d)).sum =
          (ds.map fun d ↦ 1 + ((List.range (k - (d + 2))).map fun l ↦
            1 + cellTimeCap S k hk l (l + d + 2)).sum).sum := by
        intro ds
        induction ds with
        | nil => simp
        | cons d rest ih =>
          have hinner : (k - (d + 2)) +
              ((List.range (k - (d + 2))).map fun l ↦ cellTimeCap S k hk l (l + (2 + d))).sum =
              ((List.range (k - (d + 2))).map fun l ↦
                1 + cellTimeCap S k hk l (l + d + 2)).sum := by
            have hgenL : ∀ ls : List ℕ,
                ls.length + (ls.map fun l ↦ cellTimeCap S k hk l (l + (2 + d))).sum =
                (ls.map fun l ↦ 1 + cellTimeCap S k hk l (l + d + 2)).sum := by
              intro ls
              induction ls with
              | nil => simp
              | cons l ls' ihl =>
                have hadd : l + (2 + d) = l + d + 2 := by omega
                simp only [List.length_cons, List.map_cons, List.sum_cons, hadd]; omega
            simpa only [List.length_range] using hgenL (List.range (k - (d + 2)))
          have h2d : 2 + d = d + 2 := by omega
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hb : bnd (2 + d) =
              ((List.range (k - (d + 2))).map fun l ↦
                1 + cellTimeCap S k hk l (l + d + 2)).sum := by
            dsimp only [bnd]
            have hsub_eq : k - (2 + d) = k - (d + 2) := by rw [h2d]
            rw [hsub_eq]
            exact hinner
          rw [hb]
          omega
      simpa only [List.length_range] using hgen (List.range (k - 2))
    rw [buildLevelsGe2M_eq]
    omega

/-! ### Full `PyramidValid`, `buildPyramidM_valid`, and `buildPyramidM_time_le` -/

/-- Full validity of a completed Bläsius–Rutter normalization pyramid for an alternating-path
`SimPQInstance`. -/
def PyramidValid (S : SimPQInstance) (pyr : Pyramid) : Prop :=
  (S.numNodes = 0 ∧ S.arcs = [] ∧ pyr.numSinks = 0 ∧ pyr.cells = #[]) ∨
  ∃ (hk : 2 * pyr.numSinks - 1 = S.numNodes),
    PyramidPartialValid S pyr.numSinks hk (pyr.numSinks - 1) pyr.cells

/-- Characterization of `PyramidValid`. -/
theorem pyramidValid_iff (S : SimPQInstance) (pyr : Pyramid) :
    PyramidValid S pyr ↔
      (S.numNodes = 0 ∧ S.arcs = [] ∧ pyr.numSinks = 0 ∧ pyr.cells = #[]) ∨
      ∃ (hk : 2 * pyr.numSinks - 1 = S.numNodes),
        PyramidPartialValid S pyr.numSinks hk (pyr.numSinks - 1) pyr.cells := Iff.rfl

/-- Every pyramid returned by `buildPyramidM S` satisfies `PyramidValid S pyr`. -/
theorem buildPyramidM_valid (S : SimPQInstance) (hAlt : S.IsAlternatingPath)
    (pyr : Pyramid) (hret : (buildPyramidM S).ret = some pyr) :
    PyramidValid S pyr := by
  rw [buildPyramidM_eq] at hret
  simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
    at hret
  rcases (S.isAlternatingPath_iff).mp hAlt with ⟨hn0, ha0⟩ | ⟨k, hk_pos, hnum, harcs_l, hep⟩
  · simp only [hn0, ↓reduceIte, ha0, List.isEmpty_nil, Option.some.injEq,
    Cslib.Algorithms.Lean.TimeM.ret_pure] at hret
    subst hret
    exact Or.inl ⟨hn0, ha0, rfl, rfl⟩
  · have hne0 : S.numNodes ≠ 0 := by omega
    have hk_eq : (S.numNodes + 1) / 2 = k := by omega
    have hk_chk : 2 * ((S.numNodes + 1) / 2) - 1 = S.numNodes := by omega
    have harcs_sz : S.arcs.toArray.size = 2 * ((S.numNodes + 1) / 2 - 1) := by
      simp [harcs_l, hk_eq]
    simp only [hne0, ↓reduceIte, hk_chk, ↓reduceDIte, harcs_sz,
      Cslib.Algorithms.Lean.TimeM.ret_bind] at hret
    cases hall : (checkAllNonNullM S).ret with
    | false =>
      simp only [hall, Bool.not_false, ↓reduceIte, Cslib.Algorithms.Lean.TimeM.ret_pure] at hret
      cases hret
    | true =>
      have hnn : ∀ u : Fin S.numNodes, S.tree u ≠ .null :=
        (checkAllNonNullM_spec S).1.mp hall
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Cslib.Algorithms.Lean.TimeM.ret_bind] at hret
      have h0 := (buildLevel0M_spec S ((S.numNodes + 1) / 2) hk_chk (by omega)
        (by rw [hk_eq]; exact harcs_l) (by rw [hk_eq]; exact hep) hnn).1
      obtain ⟨cells0, hret0, hv0⟩ := h0
      rw [hret0] at hret
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind] at hret
      set k' := (S.numNodes + 1) / 2
      cases hret1 : (buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz cells0).ret with
      | none =>
        rw [hret1] at hret
        simp at hret
      | some cells1 =>
        rw [hret1] at hret
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind] at hret
        have hv1 := ((buildLevel1M_spec (hk := hk_chk) rfl harcs_sz hv0).1 cells1 hret1).1
        cases hret2 : (buildLevelsGe2M k' cells1).ret with
        | none =>
          rw [hret2] at hret
          simp at hret
        | some cells2 =>
          rw [hret2] at hret
          simp only [Option.some.injEq, Cslib.Algorithms.Lean.TimeM.ret_pure] at hret
          subst hret
          exact Or.inr ⟨hk_chk, (buildLevelsGe2M_spec hv1).1 cells2 hret2⟩

/-- Helper: sum of `(S.tree ⟨l, _⟩).nodeCount` over `l < k` is at most `S.size`. -/
private theorem sum_sink_nodeCount_le_size (S : SimPQInstance) (k : ℕ)
    (hk : 2 * k - 1 = S.numNodes) :
    ((List.range k).map fun l ↦
      if hl : l < k then (S.tree ⟨l, by omega⟩).nodeCount else 0).sum ≤ S.size := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hsn_pos : 0 < S.numNodes := by omega
  have h1 : ((List.range k).map fun l ↦
      if hl : l < k then (S.tree ⟨l, by omega⟩).nodeCount else 0).sum =
      ∑ i ∈ Finset.range k,
        (S.tree (if hi : i < S.numNodes then ⟨i, hi⟩ else ⟨0, hsn_pos⟩)).nodeCount := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have his : i < S.numNodes := by omega
    simp only [hik, ↓reduceDIte]
    have hite : (if hi : i < S.numNodes then (⟨i, hi⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩) =
        ⟨i, his⟩ := by simp [his]
    rw [hite]
  rw [h1]
  have hinj : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k,
      (if ha : a < S.numNodes then (⟨a, ha⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩) =
      (if hb : b < S.numNodes then ⟨b, hb⟩ else ⟨0, hsn_pos⟩) → a = b := by
    intro a ha b hb heq
    have ha' : a < S.numNodes := by have := Finset.mem_range.mp ha; omega
    have hb' : b < S.numNodes := by have := Finset.mem_range.mp hb; omega
    simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at heq; exact heq
  have h2 : ∑ i ∈ Finset.range k,
      (S.tree (if hi : i < S.numNodes then ⟨i, hi⟩ else ⟨0, hsn_pos⟩)).nodeCount ≤
      ∑ u : Fin S.numNodes, (S.tree u).nodeCount := by
    calc ∑ i ∈ Finset.range k,
          (S.tree (if hi : i < S.numNodes then ⟨i, hi⟩ else ⟨0, hsn_pos⟩)).nodeCount
        = ∑ u ∈ (Finset.range k).image
            (fun a ↦ if ha : a < S.numNodes then (⟨a, ha⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩),
            (S.tree u).nodeCount :=
          (Finset.sum_image (f := fun u : Fin S.numNodes ↦ (S.tree u).nodeCount)
            (fun a ha b hb heq ↦ hinj a ha b hb heq)).symm
      _ ≤ ∑ u : Fin S.numNodes, (S.tree u).nodeCount :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsz : ∑ u : Fin S.numNodes, (S.tree u).nodeCount ≤ S.size := by
    rw [SimPQInstance.size_eq]; omega
  exact le_trans h2 hsz

/-- Helper: sum of `(S.tree ⟨k + l, _⟩).nodeCount` over `l < k - 1` is at most `S.size`. -/
private theorem sum_src_nodeCount_le_size (S : SimPQInstance) (k : ℕ)
    (hk : 2 * k - 1 = S.numNodes) :
    ((List.range (k - 1)).map fun l ↦
      if hl : l + 1 < k then (S.tree ⟨k + l, by omega⟩).nodeCount else 0).sum ≤ S.size := by
  by_cases hk1 : k ≤ 1
  · have : k - 1 = 0 := by omega
    rw [this]; simp
  have hsn_pos : 0 < S.numNodes := by omega
  have h1 : ((List.range (k - 1)).map fun l ↦
      if hl : l + 1 < k then (S.tree ⟨k + l, by omega⟩).nodeCount else 0).sum =
      ∑ i ∈ Finset.range (k - 1),
        (S.tree (if hi : k + i < S.numNodes then ⟨k + i, hi⟩ else ⟨0, hsn_pos⟩)).nodeCount := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i + 1 < k := by have := Finset.mem_range.mp hi; omega
    have his : k + i < S.numNodes := by omega
    simp only [hik, ↓reduceDIte]
    have hite : (if hi : k + i < S.numNodes then (⟨k + i, hi⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩) =
        ⟨k + i, his⟩ := by simp [his]
    rw [hite]
  rw [h1]
  have hinj : ∀ a ∈ Finset.range (k - 1), ∀ b ∈ Finset.range (k - 1),
      (if ha : k + a < S.numNodes then (⟨k + a, ha⟩ : Fin S.numNodes) else ⟨0, hsn_pos⟩) =
      (if hb : k + b < S.numNodes then ⟨k + b, hb⟩ else ⟨0, hsn_pos⟩) → a = b := by
    intro a ha b hb heq
    have ha' : k + a < S.numNodes := by have := Finset.mem_range.mp ha; omega
    have hb' : k + b < S.numNodes := by have := Finset.mem_range.mp hb; omega
    simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at heq; omega
  have h2 : ∑ i ∈ Finset.range (k - 1),
      (S.tree (if hi : k + i < S.numNodes then ⟨k + i, hi⟩ else ⟨0, hsn_pos⟩)).nodeCount ≤
      ∑ u : Fin S.numNodes, (S.tree u).nodeCount := by
    calc ∑ i ∈ Finset.range (k - 1),
          (S.tree (if hi : k + i < S.numNodes then ⟨k + i, hi⟩ else ⟨0, hsn_pos⟩)).nodeCount
        = ∑ u ∈ (Finset.range (k - 1)).image
            (fun a ↦ if ha : k + a < S.numNodes then (⟨k + a, ha⟩ : Fin S.numNodes)
              else ⟨0, hsn_pos⟩),
            (S.tree u).nodeCount :=
          (Finset.sum_image (f := fun u : Fin S.numNodes ↦ (S.tree u).nodeCount)
            (fun a ha b hb heq ↦ hinj a ha b hb heq)).symm
      _ ≤ ∑ u : Fin S.numNodes, (S.tree u).nodeCount :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsz : ∑ u : Fin S.numNodes, (S.tree u).nodeCount ≤ S.size := by
    rw [SimPQInstance.size_eq]; omega
  exact le_trans h2 hsz

/-- Helper: sum over `List.range a` is at most sum over `List.range b` when `a ≤ b`. -/
private theorem sum_range_le_of_le (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b' ih =>
    by_cases hab : a = b' + 1
    · subst hab; exact le_refl _
    · have h1 := ih (by omega)
      rw [List.range_succ, List.map_append, List.sum_append]
      omega

/-- Helper: shifted sum over `List.range (k - 1)` is at most sum over `List.range k`. -/
private theorem sum_range_shift_le (f : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((List.range (k - 1)).map fun l ↦ f (l + 1)).sum ≤ ((List.range k).map f).sum := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map]
    have hcomp : ((List.range k').map (f ∘ Nat.succ)) = (List.range k').map fun l ↦ f (l + 1) := rfl
    rw [hcomp]; omega

/-- **Worst-Case Quadratic Time Bound for `buildPyramidM`**: for every alternating-path
`SimPQInstance` (whether yes or no), `buildPyramidM S` terminates in `O((S.size + 1)^2)` time. -/
theorem buildPyramidM_time_le :
    ∃ C : ℕ, ∀ S : SimPQInstance, S.IsAlternatingPath →
      (buildPyramidM S).time ≤ C * (S.size + 1) ^ 2 := by
  refine ⟨2000, fun S hAlt ↦ ?_⟩
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (x : α), (pure x : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  have htick_t : stepTick.time = 1 := rfl
  have hS_pos : 1 ≤ (S.size + 1) ^ 2 := by
    calc 1 ≤ S.size + 1 := by omega
      _ ≤ (S.size + 1) * (S.size + 1) := Nat.le_mul_self _
      _ = (S.size + 1) ^ 2 := (sq _).symm
  rw [buildPyramidM_eq, hbind_t, htick_t]
  rcases (S.isAlternatingPath_iff).mp hAlt with ⟨hn0, ha0⟩ | ⟨k, hk_pos, hnum, harcs_l, hep⟩
  · simp only [hn0, ↓reduceIte, ha0, List.isEmpty_nil, hpure_t]; omega
  · have hne0 : S.numNodes ≠ 0 := by omega
    let k' := (S.numNodes + 1) / 2
    have hk_eq : k' = k := by omega
    have hk_chk : 2 * ((S.numNodes + 1) / 2) - 1 = S.numNodes := by omega
    have harcs_sz : S.arcs.toArray.size = 2 * ((S.numNodes + 1) / 2 - 1) := by
      simp only [List.size_toArray, harcs_l]; omega
    have hst1 : (stepTicks (S.arcs.length + 1)).time = S.arcs.length + 1 := rfl
    have hsz_num : S.numNodes ≤ S.size := by rw [SimPQInstance.size_eq]; omega
    have hsz_arcs : S.arcs.length ≤ S.size := by rw [SimPQInstance.size_eq]; omega
    have hk_le : k ≤ S.size + 1 := by omega
    have hchk_t := (checkAllNonNullM_spec S).2
    have hst2 : (stepTicks ((S.numNodes + 1) / 2 * ((S.numNodes + 1) / 2) + 1)).time =
        (S.numNodes + 1) / 2 * ((S.numNodes + 1) / 2) + 1 := rfl
    simp only [hne0, ↓reduceIte, hk_chk, ↓reduceDIte, harcs_sz, hbind_t]
    rw [hst1]
    cases hall : (checkAllNonNullM S).ret with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, hpure_t, add_zero]
      have hS_sq : S.size + 1 ≤ (S.size + 1) ^ 2 := by
        calc S.size + 1 ≤ (S.size + 1) * (S.size + 1) := Nat.le_mul_self _
          _ = (S.size + 1) ^ 2 := (sq _).symm
      omega
    | true =>
      have hnn : ∀ u : Fin S.numNodes, S.tree u ≠ .null :=
        (checkAllNonNullM_spec S).1.mp hall
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbind_t]
      rw [hst2]
      have hk'_eq : k' = k := hk_eq
      obtain ⟨⟨cells0, hret0, hv0⟩, ht0⟩ :=
        buildLevel0M_spec S k' hk_chk (by omega) (by rw [hk'_eq]; exact harcs_l)
          (by rw [hk'_eq]; exact hep) hnn
      change 1 + (S.arcs.length + 1 + ((checkAllNonNullM S).time + (k' * k' + 1 +
        ((buildLevel0M S k' (by omega) (Array.replicate (k' * k') [])).time +
          (match (buildLevel0M S k' (by omega) (Array.replicate (k' * k') [])).ret with
          | Option.none => pure Option.none
          | some cells0 => do
              let c1 ← buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz cells0
              match c1 with
              | Option.none => pure Option.none
              | some cells1 => do
                  let c2 ← buildLevelsGe2M k' cells1
                  match c2 with
                  | Option.none => pure Option.none
                  | some cells2 =>
                      pure (some ({ numSinks := k', cells := cells2 } : Pyramid))).time)))) ≤ _
      rw [hret0]
      dsimp only
      rw [hbind_t]
      obtain ⟨h1_some, _, ht1⟩ := buildLevel1M_spec (hk := hk_chk) rfl harcs_sz hv0
      have hM_le : ((List.range k').map (sinkBound S k' hk_chk)).sum ≤ S.size :=
        sum_sinkBound_le_size S k' hk_chk hnn
      have ht0_le : (buildLevel0M S k' (by omega) (Array.replicate (k' * k') [])).time ≤
          4 * k' + 8 * S.size := by
        have hnc := sum_sink_nodeCount_le_size S k' hk_chk
        have hsum_split : ∀ ls : List ℕ,
            (ls.map fun l ↦
              if hl : l < k' then
                4 * (S.tree ⟨l, by omega⟩).nodeCount + 4 * S.leafBound ⟨l, by omega⟩ + 3
              else 0).sum ≤
            4 * (ls.map fun l ↦
              if hl : l < k' then (S.tree ⟨l, by omega⟩).nodeCount else 0).sum +
            4 * (ls.map (sinkBound S k' hk_chk)).sum + 3 * ls.length := by
          intro ls
          induction ls with
          | nil => simp
          | cons l rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, sinkBound_eq]
            split_ifs <;> omega
        have hsp := hsum_split (List.range k')
        rw [List.length_range] at hsp
        omega
      have ht1_le : (buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz cells0).time ≤
          20 * k' + 38 * S.size + 112 * (S.size + k') ^ 2 := by
        have hsrc_nc := sum_src_nodeCount_le_size S k' hk_chk
        have hsub1 : ∀ (ls : List ℕ), (∀ l ∈ ls, l + 1 < k') →
            (ls.map fun l ↦
              if hl : l + 1 < k' then
                9 * S.leafBound ⟨l, by omega⟩ + 9 * S.leafBound ⟨l + 1, by omega⟩ +
                16 * S.leafBound ⟨k' + l, by omega⟩ +
                4 * (S.tree ⟨k' + l, by omega⟩).nodeCount +
                112 * (S.leafBound ⟨k' + l, by omega⟩ + 1) ^ 2 + 19
              else 0).sum ≤
            25 * (ls.map (sinkBound S k' hk_chk)).sum +
            9 * (ls.map fun l ↦ sinkBound S k' hk_chk (l + 1)).sum +
            4 * (ls.map fun l ↦
              if hl : l + 1 < k' then (S.tree ⟨k' + l, by omega⟩).nodeCount else 0).sum +
            112 * (ls.map fun l ↦ (sinkBound S k' hk_chk l + 1) ^ 2).sum + 19 * ls.length := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons l rest ih =>
            have hl : l + 1 < k' := hls l List.mem_cons_self
            have hrec := ih fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)
            have hsrc := srcBound_le_min (hk := hk_chk) hv0.arcs_len hv0.arcs_endpoints hl
            have hsrcL : S.leafBound ⟨k' + l, by omega⟩ ≤ sinkBound S k' hk_chk l :=
              le_trans hsrc (min_le_left _ _)
            have hsq : (S.leafBound ⟨k' + l, by omega⟩ + 1) ^ 2 ≤
                (sinkBound S k' hk_chk l + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            simp only [List.map_cons, List.sum_cons, List.length_cons, hl, ↓reduceDIte]
            have hmL : S.leafBound ⟨l, by omega⟩ = sinkBound S k' hk_chk l := by
              simp only [sinkBound_eq, show l < k' by omega, ↓reduceDIte]
            have hmR : S.leafBound ⟨l + 1, by omega⟩ = sinkBound S k' hk_chk (l + 1) := by
              simp only [sinkBound_eq, hl, ↓reduceDIte]
            rw [hmL, hmR]
            omega
        have hsp := hsub1 (List.range (k' - 1)) fun l hl ↦ by
          have := List.mem_range.mp hl; omega
        rw [List.length_range] at hsp
        have hsum_pre : ((List.range (k' - 1)).map (sinkBound S k' hk_chk)).sum ≤
            ((List.range k').map (sinkBound S k' hk_chk)).sum :=
          sum_range_le_of_le (sinkBound S k' hk_chk) (Nat.sub_le k' 1)
        have hsum_shift : ((List.range (k' - 1)).map fun l ↦
            sinkBound S k' hk_chk (l + 1)).sum ≤
            ((List.range k').map (sinkBound S k' hk_chk)).sum :=
          sum_range_shift_le (sinkBound S k' hk_chk) (by omega)
        have hsum_sq : ((List.range (k' - 1)).map fun l ↦
            (sinkBound S k' hk_chk l + 1) ^ 2).sum ≤ (S.size + k') ^ 2 := by
          have h1 : ((List.range (k' - 1)).map fun l ↦ (sinkBound S k' hk_chk l + 1) ^ 2).sum ≤
              ((List.range (k' - 1)).map fun l ↦ sinkBound S k' hk_chk l + 1).sum ^ 2 := by
            have hgen : ∀ ls : List ℕ, (ls.map fun x ↦ x ^ 2).sum ≤ ls.sum ^ 2 := by
              intro ls
              induction ls with
              | nil => simp
              | cons a r ih =>
                simp only [List.map_cons, List.sum_cons]
                have : (a + r.sum) ^ 2 = a ^ 2 + 2 * a * r.sum + r.sum ^ 2 := by ring
                omega
            simpa [List.map_map, Function.comp_def] using
              hgen ((List.range (k' - 1)).map fun l ↦ sinkBound S k' hk_chk l + 1)
          have h2 : ((List.range (k' - 1)).map fun l ↦ sinkBound S k' hk_chk l + 1).sum ≤
              S.size + k' := by
            have hgen : ∀ ls : List ℕ, (ls.map fun l ↦ sinkBound S k' hk_chk l + 1).sum =
                (ls.map (sinkBound S k' hk_chk)).sum + ls.length := by
              intro ls; induction ls with
              | nil => simp
              | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
            rw [hgen, List.length_range]; omega
          exact le_trans h1 (Nat.pow_le_pow_left h2 2)
        have ht1' : (buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz cells0).time ≤
            (k' - 1) + ((List.range (k' - 1)).map fun l ↦
              if hl : l + 1 < k' then
                9 * S.leafBound ⟨l, by omega⟩ + 9 * S.leafBound ⟨l + 1, by omega⟩ +
                16 * S.leafBound ⟨k' + l, by omega⟩ +
                4 * (S.tree ⟨k' + l, by omega⟩).nodeCount +
                112 * (S.leafBound ⟨k' + l, by omega⟩ + 1) ^ 2 + 19
              else 0).sum := ht1
        omega
      have ht2_le : (match (buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz cells0).ret with
          | Option.none => pure Option.none
          | some cells1 => do
              let c2 ← buildLevelsGe2M k' cells1
              match c2 with
              | Option.none => pure Option.none
              | some cells2 =>
                  pure (some ({ numSinks := k', cells := cells2 } : Pyramid))).time ≤
          6 * k' ^ 2 + 1440 * ((List.range k').map (sinkBound S k' hk_chk)).sum ^ 2 := by
        cases hret1 : (buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz cells0).ret with
        | none => rw [hpure_t]; exact Nat.zero_le _
        | some cells1 =>
          rw [hbind_t]
          have hv1 := (h1_some cells1 hret1).1
          have ht2 := (buildLevelsGe2M_spec hv1).2
          cases (buildLevelsGe2M k' cells1).ret with
          | none => rw [hpure_t, add_zero]; exact ht2
          | some _ => rw [hpure_t, add_zero]; exact ht2
      have hM_sq : ((List.range k').map (sinkBound S k' hk_chk)).sum ^ 2 ≤ (S.size + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hk'_sq : k' ^ 2 ≤ (S.size + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hSk_sq : (S.size + k') ^ 2 ≤ 4 * (S.size + 1) ^ 2 := by
        have h1 : (S.size + k') ^ 2 ≤ (2 * (S.size + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : (2 * (S.size + 1)) ^ 2 = 4 * (S.size + 1) ^ 2 := by ring
        omega
      have hk'k' : k' * k' ≤ (S.size + 1) ^ 2 := by rw [← sq]; exact hk'_sq
      have hS_sq : S.size + 1 ≤ (S.size + 1) ^ 2 := by
        calc S.size + 1 ≤ (S.size + 1) * (S.size + 1) := Nat.le_mul_self _
          _ = (S.size + 1) ^ 2 := (sq _).symm
      omega

end Papers.arxiv_2502_16621
