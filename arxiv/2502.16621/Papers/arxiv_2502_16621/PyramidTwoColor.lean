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

public import Papers.arxiv_2502_16621.PyramidTwoColorExtract

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness, Completeness, and Quadratic Complexity of Pyramid 2-Coloring Extraction

This module proves that `extractTwoColorM pyr` reduces orientation synchronization of all binary
nodes in a valid Bläsius–Rutter normalization pyramid `pyr` to a 2-coloring instance on
`O((S.size + 1)^2)` vertices and `O((S.size + 1)^2)` signed edges, computed in `O((S.size + 1)^2)`
time.

## Main definitions

* `cellEdgeCap`, `cellExtractTimeCap`: per-cell raw-edge and extraction-time upper bounds.

## Main results

* `extractRawEdgesM_spec`: soundness, completeness, edge-count, and time bounds for
  `extractRawEdgesM`.
* `extractTwoColorM_sound`: every pyramid with consistent orders induces a satisfiable signed
  2-coloring graph.
* `extractTwoColorM_complete`: every valid 2-coloring of the extracted signed graph yields binary
  orientation bits agreeing on at least one split pair for every parent-child binary-node split.
* `extractTwoColorM_bounds`: `totalVars + edges.length + (extractTwoColorM pyr).time ≤ C * (S.size
  + 1)^2`.
-/

public section

namespace Papers.arxiv_2502_16621

/-- Helper: per-cell parent-child validity extracted from `PyramidPartialValid`. -/
private theorem cell_parent_child_valid {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk (k - 1) cells)
    {a b : ℕ} (hab : a ≤ b) (hbk : b < k)
    (ti : ℕ) (hti : ti < (cellAt k cells a b).length) :
    let T := (cellAt k cells a b)[ti]'hti
    NodeBasicValid T ∧
    (∀ U ∈ (if b + 1 < k then cellAt k cells a (b + 1) else []), NodeBasicValid U ∧
      (U.leftParentIdx = ti → U.leftMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree T.tree ∧
        ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < T.numLeaves)) ∧
    (∀ U ∈ (if 0 < a then cellAt k cells (a - 1) b else []), NodeBasicValid U ∧
      (U.rightParentIdx = ti → U.rightMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree T.tree ∧
        ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < T.numLeaves)) := by
  refine ⟨hv.basic a b hab hbk (by omega) _ (List.getElem_mem hti), ?_, ?_⟩
  · by_cases hb1 : b + 1 < k
    · simp only [hb1, ↓reduceIte]
      intro U hU
      refine ⟨hv.basic a (b + 1) (by omega) hb1 (by omega) U hU, fun hp ↦ ?_⟩
      by_cases heq : a = b
      · subst heq
        obtain ⟨N, hcN, _, hlp, _, hszL, _, _, hL, _, _⟩ := hv.level1 a hb1 (by omega)
        rw [hcN, List.mem_singleton] at hU; subst hU
        have hL' := hL _ (List.getElem_mem hti)
        exact ⟨hszL, hL'.1, hL'.2⟩
      · obtain ⟨_, _, hlp, _, _, _, _, hszL, _, _, harcL, _, hidx, _⟩ :=
          hv.level2_node a (b + 1) (by omega) hb1 (by omega) U hU
        have hsub : b + 1 - 1 = b := by omega
        have hTeq : (cellAt k cells a (b + 1 - 1))[U.leftParentIdx]'hlp =
            (cellAt k cells a b)[ti]'hti := by simp [hsub, hp]
        exact ⟨hszL, hTeq ▸ harcL, fun y hy ↦ hTeq ▸ (hidx y hy).1⟩
    · simp [hb1]
  · by_cases ha0 : 0 < a
    · simp only [ha0, ↓reduceIte]
      intro U hU
      refine ⟨hv.basic (a - 1) b (by omega) hbk (by omega) U hU, fun hp ↦ ?_⟩
      by_cases heq : a = b
      · subst heq
        obtain ⟨N, hcN, _, _, hrp, _, hszR, _, _, hR, _⟩ := hv.level1 (a - 1) (by omega) (by omega)
        have ha1 : a - 1 + 1 = a := by omega
        rw [ha1] at hcN hR
        rw [hcN, List.mem_singleton] at hU; subst hU
        have hR' := hR _ (List.getElem_mem hti)
        exact ⟨hszR, hR'.1, hR'.2⟩
      · obtain ⟨_, _, _, hrp, _, _, _, _, hszR, _, _, harcR, hidx, _⟩ :=
          hv.level2_node (a - 1) b (by omega) hbk (by omega) U hU
        have ha1 : a - 1 + 1 = a := by omega
        have hTeq : (cellAt k cells (a - 1 + 1) b)[U.rightParentIdx]'hrp =
            (cellAt k cells a b)[ti]'hti := by simp [ha1, hp]
        exact ⟨hszR, hTeq ▸ harcR, fun y hy ↦ hTeq ▸ (hidx y hy).2.1⟩
    · simp [ha0]

/-- Per-cell edge-count upper bound term for `extractRawEdgesM`. -/
def cellEdgeCap (k : ℕ) (cells : Array (List PyramidNode)) (a b : ℕ) : ℕ :=
  (if b + 1 < k then cellLeaves k cells a (b + 1) else 0) +
  (if 0 < a then cellLeaves k cells (a - 1) b else 0)

/-- Per-cell time upper bound term for `extractRawEdgesM`. -/
def cellExtractTimeCap (k : ℕ) (cells : Array (List PyramidNode)) (a b : ℕ) : ℕ :=
  let P := cellAt k cells a b
  let L := if b + 1 < k then cellAt k cells a (b + 1) else []
  let R := if 0 < a then cellAt k cells (a - 1) b else []
  P.length + 2 * cellNodeCountSum P +
  cellBinCount P * (1 + (P.map PyramidNode.numLeaves).sum + 2 * cellNodeCountSum P +
    2 * L.length + (L.map PyramidNode.numLeaves).sum +
    2 * R.length + (R.map PyramidNode.numLeaves).sum) +
  (L.map fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)).sum +
  (R.map fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)).sum

/-- Complete specification (soundness, completeness, edge-count bound, and time bound) of
`extractRawEdgesM` on a valid pyramid. -/
theorem extractRawEdgesM_spec {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {cells : Array (List PyramidNode)} (hv : PyramidPartialValid S k hk (k - 1) cells)
    (offs : Array (Array ℕ)) :
    let raw := (extractRawEdgesM k cells offs).ret
    (∀ e ∈ raw, ValidPyramidEdge k cells offs e) ∧
    (∀ a b, a ≤ b → b < k → ∀ (tIdx : ℕ) (ht : tIdx < (cellAt k cells a b).length),
      let T := (cellAt k cells a b)[tIdx]'ht
      ∀ (qIdx : ℕ) (hq : qIdx < T.tree.binaryNodes.length),
        let q := T.tree.binaryNodes[qIdx]'hq
        let qVar := ((offs[a * k + b]?).getD #[]).getD tIdx 0 + qIdx
        ∀ (ca cb : ℕ) (isLeft : Bool),
          ((isLeft = true ∧ b + 1 < k ∧ ca = a ∧ cb = b + 1) ∨
           (isLeft = false ∧ 0 < a ∧ ca = a - 1 ∧ cb = b)) →
          ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k cells ca cb).length),
            let U := (cellAt k cells ca cb)[uIdx]'hu
            let uMap := if isLeft then U.leftMap else U.rightMap
            (if isLeft then U.leftParentIdx else U.rightParentIdx) = tIdx →
            (∃ y₁ y₂ i₁ i₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
              ∃ (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList) →
            ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
              let v := U.tree.binaryNodes[vIdx]'hv
              let vVar := ((offs[ca * k + cb]?).getD #[]).getD uIdx 0 + vIdx
              ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
                ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                  i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                  uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                  ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                    j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                    y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                    (qVar, vVar, xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) ∈ raw) ∧
    raw.length ≤ ((List.range k).map fun a ↦
      ((List.range (k - a)).map fun d ↦ cellEdgeCap k cells a (a + d)).sum).sum ∧
    (extractRawEdgesM k cells offs).time ≤
      k + ((List.range k).map fun a ↦
        (k - a) + ((List.range (k - a)).map fun d ↦
          cellExtractTimeCap k cells a (a + d)).sum).sum := by
  let CellComp : (ℕ → ℕ → Prop) → List (ℕ × ℕ × Bool) → Prop := fun Done raw ↦
    ∀ a b, a ≤ b → b < k → Done a b → ∀ (tIdx : ℕ) (ht : tIdx < (cellAt k cells a b).length),
      let T := (cellAt k cells a b)[tIdx]'ht
      ∀ (qIdx : ℕ) (hq : qIdx < T.tree.binaryNodes.length),
        let q := T.tree.binaryNodes[qIdx]'hq
        let qVar := ((offs[a * k + b]?).getD #[]).getD tIdx 0 + qIdx
        ∀ (ca cb : ℕ) (isLeft : Bool),
          ((isLeft = true ∧ b + 1 < k ∧ ca = a ∧ cb = b + 1) ∨
           (isLeft = false ∧ 0 < a ∧ ca = a - 1 ∧ cb = b)) →
          ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k cells ca cb).length),
            let U := (cellAt k cells ca cb)[uIdx]'hu
            let uMap := if isLeft then U.leftMap else U.rightMap
            (if isLeft then U.leftParentIdx else U.rightParentIdx) = tIdx →
            (∃ y₁ y₂ i₁ i₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
              ∃ (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList) →
            ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
              let v := U.tree.binaryNodes[vIdx]'hv
              let vVar := ((offs[ca * k + cb]?).getD #[]).getD uIdx 0 + vIdx
              ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
                ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                  i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                  uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                  ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                    j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                    y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                    (qVar, vVar, xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) ∈ raw
  let P_out : ℕ → List (ℕ × ℕ × Bool) → Prop := fun m raw ↦
    (∀ e ∈ raw, ValidPyramidEdge k cells offs e) ∧
    CellComp (fun a _ ↦ a < m) raw ∧
    raw.length ≤ ((List.range m).map fun a ↦
      ((List.range (k - a)).map fun d ↦ cellEdgeCap k cells a (a + d)).sum).sum
  let bnd_out : ℕ → ℕ := fun a ↦
    (k - a) + ((List.range (k - a)).map fun d ↦ cellExtractTimeCap k cells a (a + d)).sum
  have hP0 : P_out 0 [] :=
    ⟨fun _ h ↦ (by cases h), fun _ _ _ _ h ↦ (by omega), by simp⟩
  have houter := scanRangeM_time_le
    (fun a acc ↦
      scanRangeM
        (fun d acc' ↦ do
          let b := a + d
          let parents := (cells[a * k + b]?).getD []
          let tOffs := (offs[a * k + b]?).getD #[]
          let leftChildren := if b + 1 < k then (cells[a * k + (b + 1)]?).getD [] else []
          let leftOffs := if b + 1 < k then (offs[a * k + (b + 1)]?).getD #[] else #[]
          let rightChildren := if 0 < a then (cells[(a - 1) * k + b]?).getD [] else []
          let rightOffs := if 0 < a then (offs[(a - 1) * k + b]?).getD #[] else #[]
          extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
            0 parents acc')
        0 (k - a) acc)
    P_out bnd_out 0 k [] hP0 fun a acc _ hak hPa ↦ by
      simp only [Nat.zero_add] at hak
      let P_in : ℕ → List (ℕ × ℕ × Bool) → Prop := fun m raw ↦
        (∀ e ∈ raw, ValidPyramidEdge k cells offs e) ∧
        CellComp (fun a' b' ↦ a' < a ∨ (a' = a ∧ b' < a + m)) raw ∧
        raw.length ≤ acc.length +
          ((List.range m).map fun d ↦ cellEdgeCap k cells a (a + d)).sum
      let bnd_in : ℕ → ℕ := fun d ↦ cellExtractTimeCap k cells a (a + d)
      have hPin0 : P_in 0 acc := by
        refine ⟨hPa.1, fun a' b' hab hbk hd ↦ ?_, by simp⟩
        have ha' : a' < a := by
          rcases hd with h | ⟨rfl, h⟩
          · exact h
          · omega
        exact hPa.2.1 a' b' hab hbk ha'
      have hinner := scanRangeM_time_le
        (fun d acc' ↦ do
          let b := a + d
          let parents := (cells[a * k + b]?).getD []
          let tOffs := (offs[a * k + b]?).getD #[]
          let leftChildren := if b + 1 < k then (cells[a * k + (b + 1)]?).getD [] else []
          let leftOffs := if b + 1 < k then (offs[a * k + (b + 1)]?).getD #[] else #[]
          let rightChildren := if 0 < a then (cells[(a - 1) * k + b]?).getD [] else []
          let rightOffs := if 0 < a then (offs[(a - 1) * k + b]?).getD #[] else #[]
          extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
            0 parents acc')
        P_in bnd_in 0 (k - a) acc hPin0 fun d acc' _ hd hPd ↦ by
          simp only [Nat.zero_add] at hd
          have hbk : a + d < k := by omega
          set b := a + d
          set parents := cellAt k cells a b
          set tOffs := (offs[a * k + b]?).getD #[]
          set leftChildren := if b + 1 < k then cellAt k cells a (b + 1) else []
          set leftOffs := if b + 1 < k then (offs[a * k + (b + 1)]?).getD #[] else #[]
          set rightChildren := if 0 < a then cellAt k cells (a - 1) b else []
          set rightOffs := if 0 < a then (offs[(a - 1) * k + b]?).getD #[] else #[]
          obtain ⟨h_acc, h_s, h_c, h_len, h_t⟩ :=
            extractEdgesForParentListM_spec tOffs leftChildren rightChildren leftOffs rightOffs
              0 parents (fun ti hti ↦ by
                have h := cell_parent_child_valid hv (by omega) hbk ti hti
                simpa only [Nat.zero_add] using h) acc'
          have heq_step : (extractEdgesForParentListM ((offs[a * k + b]?).getD #[])
              (if b + 1 < k then (cells[a * k + (b + 1)]?).getD [] else [])
              (if 0 < a then (cells[(a - 1) * k + b]?).getD [] else [])
              (if b + 1 < k then (offs[a * k + (b + 1)]?).getD #[] else #[])
              (if 0 < a then (offs[(a - 1) * k + b]?).getD #[] else #[])
              0 ((cells[a * k + b]?).getD []) acc') =
            extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
              0 parents acc' := by simp [parents, tOffs, leftChildren, leftOffs, rightChildren,
                rightOffs, cellAt_eq]
          dsimp only
          rw [heq_step]
          refine ⟨⟨fun e he ↦ ?_,
              fun a' b' hab' hbk' hd' tIdx ht qIdx hq ca cb isLeft hlr uIdx hu hp hex ↦ ?_,
              ?_⟩, ?_⟩
          · rcases h_s e he with h0 | ⟨ti, hti, qIdx, hq, hL | hR⟩
            · exact hPd.1 e h0
            · obtain ⟨j, hj, hp, vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
                j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, he_eq⟩ := hL
              have hb1 : b + 1 < k := by
                by_contra hnot; simp [leftChildren, hnot] at hj
              simp only [leftChildren, hb1, ↓reduceIte] at hj hp hvIdx hy₁ hy₂ hm₁ hm₂ hmy₁ hmy₂
              simp only [leftChildren, hb1, ↓reduceIte] at hj₁ hj₂
              simp only [leftOffs, hb1, ↓reduceIte] at he_eq
              exact (validPyramidEdge_iff _ _ _ _).mpr ⟨a, b, (by omega), hbk, ti, hti, qIdx, hq,
                a, b + 1, (by omega), hb1, true, Or.inl ⟨rfl, rfl, rfl⟩, j, hj,
                (by simpa using hp), vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne,
                hm₁, hm₂, j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, (by simpa using he_eq)⟩
            · obtain ⟨j, hj, hp, vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
                j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, he_eq⟩ := hR
              have ha0 : 0 < a := by
                by_contra hnot; simp [rightChildren, hnot] at hj
              simp only [rightChildren, ha0, ↓reduceIte] at hj hp hvIdx hy₁ hy₂ hm₁ hm₂ hmy₁ hmy₂
              simp only [rightChildren, ha0, ↓reduceIte] at hj₁ hj₂
              simp only [rightOffs, ha0, ↓reduceIte] at he_eq
              exact (validPyramidEdge_iff _ _ _ _).mpr ⟨a, b, (by omega), hbk, ti, hti, qIdx, hq,
                a - 1, b, (by omega), hbk, false, Or.inr ⟨rfl, ha0, rfl, rfl⟩, j, hj,
                (by simpa using hp), vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne,
                hm₁, hm₂, j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, (by simpa using he_eq)⟩
          · by_cases heq : a' = a ∧ b' = b
            · obtain ⟨rfl, rfl⟩ := heq
              obtain ⟨hL, hR⟩ := h_c tIdx ht qIdx hq
              rcases hlr with ⟨rfl, hb1, rfl, rfl⟩ | ⟨rfl, ha0, rfl, rfl⟩
              · have hu' : uIdx < leftChildren.length := by simpa [leftChildren, hb1] using hu
                obtain ⟨vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
                  j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩ :=
                  hL uIdx hu' (by simpa [leftChildren, hb1] using hp)
                    (by simpa [leftChildren, hb1] using hex)
                simp only [leftChildren, hb1, ↓reduceIte] at hvIdx hy₁ hy₂ hm₁ hm₂ hmy₁ hmy₂
                simp only [leftChildren, hb1, ↓reduceIte] at hj₁ hj₂
                have he_eq : (tOffs.getD (0 + tIdx) 0 + qIdx, leftOffs.getD uIdx 0 + vIdx,
                    xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) =
                  (((offs[ca * k + b]?).getD #[]).getD tIdx 0 + qIdx,
                    ((offs[ca * k + (b + 1)]?).getD #[]).getD uIdx 0 + vIdx,
                    xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) := by
                  simp [tOffs, leftOffs, hb1]
                rw [he_eq] at hmem
                exact ⟨vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
                  j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩
              · have hu' : uIdx < rightChildren.length := by simpa [rightChildren, ha0] using hu
                obtain ⟨vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
                  j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩ :=
                  hR uIdx hu' (by simpa [rightChildren, ha0] using hp)
                    (by simpa [rightChildren, ha0] using hex)
                simp only [rightChildren, ha0, ↓reduceIte] at hvIdx hy₁ hy₂ hm₁ hm₂ hmy₁ hmy₂
                simp only [rightChildren, ha0, ↓reduceIte] at hj₁ hj₂
                have he_eq : (tOffs.getD (0 + tIdx) 0 + qIdx, rightOffs.getD uIdx 0 + vIdx,
                    xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) =
                  (((offs[a' * k + b]?).getD #[]).getD tIdx 0 + qIdx,
                    ((offs[(a' - 1) * k + b]?).getD #[]).getD uIdx 0 + vIdx,
                    xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) := by
                  simp [tOffs, rightOffs, ha0]
                rw [he_eq] at hmem
                exact ⟨vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
                  j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩
            · have hd_old : a' < a ∨ (a' = a ∧ b' < a + d) := by
                rcases hd' with h | ⟨rfl, h⟩
                · exact Or.inl h
                · exact Or.inr ⟨rfl, by by_contra hge; exact heq ⟨rfl, by omega⟩⟩
              obtain ⟨vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
                j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩ :=
                hPd.2.1 a' b' hab' hbk' hd_old tIdx ht qIdx hq ca cb isLeft hlr uIdx hu hp hex
              exact ⟨vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
                j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, h_acc _ hmem⟩
          · have hL_sum := sum_parent_indicator_le leftChildren PyramidNode.leftParentIdx
              PyramidNode.numLeaves 0 parents.length
            have hR_sum := sum_parent_indicator_le rightChildren PyramidNode.rightParentIdx
              PyramidNode.numLeaves 0 parents.length
            have hL_cap : (leftChildren.map PyramidNode.numLeaves).sum =
                if b + 1 < k then cellLeaves k cells a (b + 1) else 0 := by
              by_cases hb1 : b + 1 < k <;> simp [leftChildren, hb1, cellLeaves_eq]
            have hR_cap : (rightChildren.map PyramidNode.numLeaves).sum =
                if 0 < a then cellLeaves k cells (a - 1) b else 0 := by
              by_cases ha0 : 0 < a <;> simp [rightChildren, ha0, cellLeaves_eq]
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            have hPd2 := hPd.2.2
            dsimp only [cellEdgeCap, b, parents, leftChildren, rightChildren] at *
            omega
          · have hL_sum := sum_parent_indicator_le leftChildren PyramidNode.leftParentIdx
              (fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)) 0 parents.length
            have hR_sum := sum_parent_indicator_le rightChildren PyramidNode.rightParentIdx
              (fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)) 0 parents.length
            dsimp only [bnd_in, cellExtractTimeCap, b, parents, leftChildren, rightChildren] at *
            omega
      obtain ⟨hPi, hti⟩ := hinner
      simp only [Nat.zero_add] at hPi hti
      have hdone_iff : ∀ a' b', a' ≤ b' → b' < k →
          ((a' < a ∨ (a' = a ∧ b' < a + (k - a))) ↔ a' < a + 1) :=
        fun a' b' _ hbk' ↦ by constructor <;> intro h <;> omega
      refine ⟨⟨hPi.1, fun a' b' hab' hbk' ha' ↦
          hPi.2.1 a' b' hab' hbk' ((hdone_iff a' b' hab' hbk').mpr ha'), ?_⟩, hti⟩
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have h1 := hPa.2.2
      have h2 := hPi.2.2
      dsimp only at h1 h2 ⊢
      omega
  rw [extractRawEdgesM_eq]
  obtain ⟨hP, ht⟩ := houter
  simp only [Nat.zero_add] at hP ht
  exact ⟨hP.1, fun a b hab hbk ↦ hP.2.1 a b hab hbk (by omega), hP.2.2, ht⟩

/-! ### Soundness (`extractTwoColorM_sound`) and Completeness (`extractTwoColorM_complete`) -/

/-- **Soundness of 2-Coloring Extraction**: if `pyr` is valid and admits consistent represented
orderings, then the extracted signed graph `(extractTwoColorM pyr).ret` is satisfiable. -/
theorem extractTwoColorM_sound {S : SimPQInstance} {pyr : Pyramid}
    (hv : PyramidValid S pyr) (hord : HasConsistentOrders pyr) :
    SignedGraphSatisfiable (extractTwoColorM pyr).ret.1 (extractTwoColorM pyr).ret.2 := by
  classical
  rw [extractTwoColorM_eq]
  simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure]
  set k := pyr.numSinks
  set cells := pyr.cells
  set offs := (buildVarOffsetsM k cells).ret.1
  set n := (buildVarOffsetsM k cells).ret.2
  set raw := (extractRawEdgesM k cells offs).ret
  rcases (pyramidValid_iff S pyr).mp hv with ⟨_, _, hk0, _⟩ | ⟨hk, hvp⟩
  · rw [signedGraphSatisfiable_iff]
    refine ⟨fun _ ↦ false, fun e he ↦ ?_⟩
    have hraw := (rawToSignedEdgesM_spec n raw).1 e he
    have hnil : raw = [] := by
      have h0 : ∀ offs', (extractRawEdgesM 0 cells offs').ret = [] := fun offs' ↦ by
        rw [extractRawEdgesM_eq]
        exact (scanRangeM_time_le _ (fun _ x ↦ x = []) (fun _ ↦ 0) 0 0 [] rfl
          fun _ _ _ h ↦ by omega).1
      have hk0' : k = 0 := hk0
      dsimp only [raw]
      have hcast : (extractRawEdgesM k cells offs).ret =
          (extractRawEdgesM 0 cells offs).ret := by rw [hk0']
      rw [hcast, h0]
    rw [hnil] at hraw; cases hraw
  · obtain ⟨hsz_o, hbound_o, hdisj_o, _, _⟩ := buildVarOffsetsM_spec k cells
    obtain ⟨hraw_v, _, _, _⟩ := extractRawEdgesM_spec hvp offs
    obtain ⟨ord, hrep, hagree⟩ := (partialConsistentOrders_iff _ _ _).mp
      ((hasConsistentOrders_iff pyr).mp hord)
    have hreal : ∀ (a b : ℕ) (hab : a ≤ b) (hbk : b < k) (idx : ℕ)
        (hi : idx < (cellAt k cells a b).length),
        ∃ flip pIdx, ValidPIdx ((cellAt k cells a b)[idx]'hi).tree pIdx ∧
          ord a b idx = ((cellAt k cells a b)[idx]'hi).tree.realize flip pIdx := by
      intro a b hab hbk idx hi
      have hnb := hvp.basic a b hab hbk (by omega) _ (List.getElem_mem hi)
      exact PQTree.exists_realize_of_represents ((nodeBasicValid_iff _).mp hnb).1
        (hrep a b hab hbk (by omega) idx hi)
    let flipFn : ℕ → ℕ → ℕ → ℕ → Bool := fun a b idx qIdx ↦
      if h : a ≤ b ∧ b < k then
        if hi : idx < (cellAt k cells a b).length then
          if hq : qIdx < ((cellAt k cells a b)[idx]'hi).tree.binaryNodes.length then
            (hreal a b h.1 h.2 idx hi).choose
              (((cellAt k cells a b)[idx]'hi).tree.binaryNodes[qIdx]'hq)
          else false
        else false
      else false
    let col : Fin n → Bool := fun x ↦
      if h : ∃ p : (ℕ × ℕ) × (ℕ × ℕ),
          p.1.1 ≤ p.1.2 ∧ p.1.2 < k ∧
          ∃ hi : p.2.1 < (cellAt k cells p.1.1 p.1.2).length,
            p.2.2 < ((cellAt k cells p.1.1 p.1.2)[p.2.1]'hi).tree.binaryNodes.length ∧
            ((offs[p.1.1 * k + p.1.2]?).getD #[]).getD p.2.1 0 + p.2.2 = x.1 then
        let p := h.choose
        flipFn p.1.1 p.1.2 p.2.1 p.2.2
      else false
    have hcol_at : ∀ (a b : ℕ) (hab : a ≤ b) (hbk : b < k) (idx : ℕ)
        (hi : idx < (cellAt k cells a b).length) (qIdx : ℕ)
        (hq : qIdx < ((cellAt k cells a b)[idx]'hi).tree.binaryNodes.length)
        (hx : ((offs[a * k + b]?).getD #[]).getD idx 0 + qIdx < n),
        col ⟨((offs[a * k + b]?).getD #[]).getD idx 0 + qIdx, hx⟩ =
          (hreal a b hab hbk idx hi).choose
            (((cellAt k cells a b)[idx]'hi).tree.binaryNodes[qIdx]'hq) := by
      intro a b hab hbk idx hi qIdx hq hx
      have hex : ∃ p : (ℕ × ℕ) × (ℕ × ℕ),
          p.1.1 ≤ p.1.2 ∧ p.1.2 < k ∧
          ∃ hi' : p.2.1 < (cellAt k cells p.1.1 p.1.2).length,
            p.2.2 < ((cellAt k cells p.1.1 p.1.2)[p.2.1]'hi').tree.binaryNodes.length ∧
            ((offs[p.1.1 * k + p.1.2]?).getD #[]).getD p.2.1 0 + p.2.2 =
              ((offs[a * k + b]?).getD #[]).getD idx 0 + qIdx :=
        ⟨((a, b), (idx, qIdx)), hab, hbk, hi, hq, rfl⟩
      dsimp only [col]
      rw [dite_eq_left hex]
      have hspec := hex.choose_spec
      rcases hch : hex.choose with ⟨⟨a', b'⟩, ⟨idx', qIdx'⟩⟩
      rw [hch] at hspec
      dsimp only at hspec
      obtain ⟨hab', hbk', hi', hq', heq_v⟩ := hspec
      have hsame : a' = a ∧ b' = b ∧ idx' = idx := by
        by_contra hne
        have hne' : a' ≠ a ∨ b' ≠ b ∨ idx' ≠ idx := by
          by_cases h1 : a' = a
          · by_cases h2 : b' = b
            · exact Or.inr (Or.inr fun h3 ↦ hne ⟨h1, h2, h3⟩)
            · exact Or.inr (Or.inl h2)
          · exact Or.inl h1
        rcases hdisj_o a' b' a b hab' hbk' hab hbk idx' hi' idx hi hne' with hlt | hgt
        · change ((offs[a' * k + b']?).getD #[]).getD idx' 0 + _ ≤
            ((offs[a * k + b]?).getD #[]).getD idx 0 at hlt
          omega
        · change ((offs[a * k + b]?).getD #[]).getD idx 0 + _ ≤
            ((offs[a' * k + b']?).getD #[]).getD idx' 0 at hgt
          omega
      obtain ⟨rfl, rfl, rfl⟩ := hsame
      have hq_eq : qIdx' = qIdx := by omega
      subst hq_eq
      dsimp only [flipFn]
      rw [dite_eq_left ⟨hab, hbk⟩, dite_eq_left hi, dite_eq_left hq]
    rw [signedGraphSatisfiable_iff]
    refine ⟨col, fun e he ↦ ?_⟩
    have hmem := (rawToSignedEdgesM_spec n raw).1 e he
    obtain ⟨a, b, hab, hbk, tIdx, ht, qIdx, hq, ca, cb, hcab, hcbk, isLeft, hdir,
      uIdx, hu, hp, vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hi_ne, hm₁, hm₂,
      j₁, j₂, hj₁, hj₂, hj_ne, hmy₁, hmy₂, he_eq⟩ :=
      (validPyramidEdge_iff _ _ _ _).mp (hraw_v _ hmem)
    simp only [Prod.mk.injEq] at he_eq
    obtain ⟨hu_eq, hv_eq, hd_eq⟩ := he_eq
    have heu : e.u = ⟨((offs[a * k + b]?).getD #[]).getD tIdx 0 + qIdx,
        hu_eq ▸ e.u.2⟩ := Fin.ext hu_eq
    have hev : e.v = ⟨((offs[ca * k + cb]?).getD #[]).getD uIdx 0 + vIdx,
        hv_eq ▸ e.v.2⟩ := Fin.ext hv_eq
    rw [heu, hev, hd_eq, hcol_at a b hab hbk tIdx ht qIdx hq,
      hcol_at ca cb hcab hcbk uIdx hu vIdx hvIdx]
    set T := (cellAt k cells a b)[tIdx]'ht
    set U := (cellAt k cells ca cb)[uIdx]'hu
    set q := T.tree.binaryNodes[qIdx]'hq
    set v := U.tree.binaryNodes[vIdx]'hvIdx
    obtain ⟨hT_can, hT_ne, _⟩ := (nodeBasicValid_iff T).mp (hvp.basic a b hab hbk (by omega) T
      (List.getElem_mem ht))
    obtain ⟨hU_can, hU_ne, _⟩ := (nodeBasicValid_iff U).mp (hvp.basic ca cb hcab hcbk (by omega) U
      (List.getElem_mem hu))
    have hT_nd := ((PQTree.isCanonical_iff _).mp hT_can).1
    have hU_nd := ((PQTree.isCanonical_iff _).mp hU_can).1
    have hT_cs : T.tree.IsCanonicalSubtree := by
      rcases ((PQTree.isCanonical_iff _).mp hT_can).2 with h | h | hs
      · exact absurd h hT_ne
      · have hsub := ((PQTree.mem_binaryNodes_iff T.tree q).mp (List.getElem_mem hq)).1
        rw [h, PQTree.isSubtreeOf_empty] at hsub; rw [hsub] at hi₁; simp at hi₁
      · exact hs
    have hU_cs : U.tree.IsCanonicalSubtree := by
      rcases ((PQTree.isCanonical_iff _).mp hU_can).2 with h | h | hs
      · exact absurd h hU_ne
      · have hsub := ((PQTree.mem_binaryNodes_iff U.tree v).mp (List.getElem_mem hvIdx)).1
        rw [h, PQTree.isSubtreeOf_empty] at hsub; rw [hsub] at hj₁; simp at hj₁
      · exact hs
    have hq_mem := (PQTree.mem_binaryNodes_iff T.tree q).mp (List.getElem_mem hq)
    have hv_mem := (PQTree.mem_binaryNodes_iff U.tree v).mp (List.getElem_mem hvIdx)
    have hspecT := (hreal a b hab hbk tIdx ht).choose_spec
    have hspecU := (hreal ca cb hcab hcbk uIdx hu).choose_spec
    have hprT := precedes_realize_iff_binary hT_nd hT_cs hq_mem.1 hq_mem.2
      (flip := (hreal a b hab hbk tIdx ht).choose) hspecT.choose_spec.1 hi₁ hi₂ hi_ne hm₁ hm₂
    have hprU := precedes_realize_iff_binary hU_nd hU_cs hv_mem.1 hv_mem.2
      (flip := (hreal ca cb hcab hcbk uIdx hu).choose) hspecU.choose_spec.1 hj₁ hj₂ hj_ne hmy₁ hmy₂
    rw [← hspecT.choose_spec.2] at hprT
    rw [← hspecU.choose_spec.2] at hprU
    have hpr_eq : Precedes (ord ca cb uIdx) y₁ y₂ ↔
        Precedes (ord a b tIdx) ((if isLeft then U.leftMap else U.rightMap).getD y₁ 0)
          ((if isLeft then U.leftMap else U.rightMap).getD y₂ 0) := by
      rcases hdir with ⟨rfl, rfl, rfl⟩ | ⟨rfl, ha0, rfl, rfl⟩
      · have h1 := (hagree ca (b + 1) (by omega) hcbk (by omega) uIdx hu y₁ y₂ hy₁ hy₂).1
        simp only [show b + 1 - 1 = b by omega] at h1
        simp only [↓reduceIte] at hp ⊢
        change Precedes (ord ca (b + 1) uIdx) y₁ y₂ ↔
          Precedes (ord ca b U.leftParentIdx) (U.leftMap.getD y₁ 0) (U.leftMap.getD y₂ 0) at h1
        rwa [hp] at h1
      · have h1 := (hagree (a - 1) cb (by omega) hcbk (by omega) uIdx hu y₁ y₂ hy₁ hy₂).2
        simp only [show a - 1 + 1 = a by omega] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
        change Precedes (ord (a - 1) cb uIdx) y₁ y₂ ↔
          Precedes (ord a cb U.rightParentIdx) (U.rightMap.getD y₁ 0) (U.rightMap.getD y₂ 0) at h1
        rwa [hp] at h1
    have hiff : xor (decide (i₁ < i₂)) ((hreal a b hab hbk tIdx ht).choose q) = true ↔
        xor (decide (j₁ < j₂)) ((hreal ca cb hcab hcbk uIdx hu).choose v) = true :=
      hprT.symm.trans (hpr_eq.symm.trans hprU)
    cases hdi : decide (i₁ < i₂) <;> cases hdj : decide (j₁ < j₂) <;>
      cases hfT : (hreal a b hab hbk tIdx ht).choose q <;>
      cases hfU : (hreal ca cb hcab hcbk uIdx hu).choose v <;>
      simp [hdi, hdj, hfT, hfU] at hiff ⊢

/-- **Completeness of 2-Coloring Extraction**: any valid 2-coloring of `(extractTwoColorM pyr).ret`
yields explicit binary-node flip assignments `flipAt a b idx` across the pyramid such that for
every parent-child arc and every parent binary node `q` splitting some pair of child leaves, there
exists a split pair `(y₁, y₂)` on which `flipAt` synchronizes `T` and `U`. -/
theorem extractTwoColorM_complete {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {pyr : Pyramid} (hk_eq : pyr.numSinks = k)
    (hvp : PyramidPartialValid S k hk (k - 1) pyr.cells)
    (hsat : SignedGraphSatisfiable (extractTwoColorM pyr).ret.1 (extractTwoColorM pyr).ret.2) :
    ∃ flipAt : ℕ → ℕ → ℕ → PQTree ℕ → Bool,
      ∀ a b, a ≤ b → b < k → ∀ (tIdx : ℕ) (ht : tIdx < (cellAt k pyr.cells a b).length),
        let T := (cellAt k pyr.cells a b)[tIdx]'ht
        ∀ q, q.IsSubtreeOf T.tree → q.IsBinaryNode →
          ∀ (ca cb : ℕ) (isLeft : Bool),
            ((isLeft = true ∧ b + 1 < k ∧ ca = a ∧ cb = b + 1) ∨
             (isLeft = false ∧ 0 < a ∧ ca = a - 1 ∧ cb = b)) →
            ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k pyr.cells ca cb).length),
              let U := (cellAt k pyr.cells ca cb)[uIdx]'hu
              let uMap := if isLeft then U.leftMap else U.rightMap
              (if isLeft then U.leftParentIdx else U.rightParentIdx) = tIdx →
              (∃ y₁ y₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
                IsSplitNode q (uMap.getD y₁ 0) (uMap.getD y₂ 0)) →
              ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
                ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                  i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                  uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                  ∃ (v : PQTree ℕ), v.IsSubtreeOf U.tree ∧ v.IsBinaryNode ∧
                    ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                      j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                      y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                      xor (decide (i₁ < i₂)) (flipAt a b tIdx q) =
                        xor (decide (j₁ < j₂)) (flipAt ca cb uIdx v) := by
  classical
  rw [extractTwoColorM_eq] at hsat
  simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure] at hsat
  rw [hk_eq] at hsat
  set cells := pyr.cells
  set offs := (buildVarOffsetsM k cells).ret.1
  set n := (buildVarOffsetsM k cells).ret.2
  set raw := (extractRawEdgesM k cells offs).ret
  obtain ⟨col, hcol⟩ := (signedGraphSatisfiable_iff _ _).mp hsat
  obtain ⟨_, hbound_o, _, _, _⟩ := buildVarOffsetsM_spec k cells
  obtain ⟨_, hraw_c, _, _⟩ := extractRawEdgesM_spec hvp offs
  let flipAt : ℕ → ℕ → ℕ → PQTree ℕ → Bool := fun a b idx q ↦
    if h : idx < (cellAt k cells a b).length then
      let bns := ((cellAt k cells a b)[idx]'h).tree.binaryNodes
      let qIdx := bns.idxOf q
      let v := ((offs[a * k + b]?).getD #[]).getD idx 0 + qIdx
      if hv : v < n then col ⟨v, hv⟩ else false
    else false
  have hflip_at : ∀ (a b : ℕ) (hab : a ≤ b) (hbk : b < k) (idx : ℕ)
      (hi : idx < (cellAt k cells a b).length) (qIdx : ℕ)
      (hq : qIdx < ((cellAt k cells a b)[idx]'hi).tree.binaryNodes.length),
      ∃ hv : ((offs[a * k + b]?).getD #[]).getD idx 0 + qIdx < n,
        flipAt a b idx (((cellAt k cells a b)[idx]'hi).tree.binaryNodes[qIdx]'hq) =
          col ⟨((offs[a * k + b]?).getD #[]).getD idx 0 + qIdx, hv⟩ := by
    intro a b hab hbk idx hi qIdx hq
    have hnb := hvp.basic a b hab hbk (by omega) _ (List.getElem_mem hi)
    obtain ⟨hcan, hne, _⟩ := (nodeBasicValid_iff _).mp hnb
    have hnd := ((PQTree.isCanonical_iff _).mp hcan).1
    have hcs : ((cellAt k cells a b)[idx]'hi).tree.IsCanonicalSubtree := by
      rcases ((PQTree.isCanonical_iff _).mp hcan).2 with h | h | hs
      · exact absurd h hne
      · rw [h, PQTree.binaryNodes_empty] at hq; simp at hq
      · exact hs
    have hbn_nd := PQTree.binaryNodes_nodup hnd hcs
    have hidxOf : ((cellAt k cells a b)[idx]'hi).tree.binaryNodes.idxOf
        (((cellAt k cells a b)[idx]'hi).tree.binaryNodes[qIdx]'hq) = qIdx := by
      have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem hq)
      exact (List.Nodup.getElem_inj_iff hbn_nd).mp (List.getElem_idxOf hlt)
    have hlt_n : ((offs[a * k + b]?).getD #[]).getD idx 0 + qIdx < n := by
      have hle := (hbound_o a b hab hbk).2 idx hi
      change ((offs[a * k + b]?).getD #[]).getD idx 0 + _ ≤ n at hle
      omega
    refine ⟨hlt_n, ?_⟩
    dsimp only [flipAt]
    rw [dite_eq_left hi]
    simp only [hidxOf, hlt_n, ↓reduceDIte]
  refine ⟨flipAt, fun a b hab hbk tIdx ht q hq_sub hq_bin ca cb isLeft hdir uIdx hu hp hex ↦ ?_⟩
  obtain ⟨y₁₀, y₂₀, hy₁₀, hy₂₀, hsp₀⟩ := hex
  obtain ⟨i₁₀, i₂₀, hi₁₀, hi₂₀, hne₀, hm₁₀, hm₂₀⟩ := (isSplitNode_iff _ _ _).mp hsp₀
  have hq_mem : q ∈ ((cellAt k cells a b)[tIdx]'ht).tree.binaryNodes :=
    (PQTree.mem_binaryNodes_iff _ _).mpr ⟨hq_sub, hq_bin⟩
  obtain ⟨qIdx, hqIdx, hq_eq⟩ := List.mem_iff_getElem.mp hq_mem
  have hex' : ∃ y₁ y₂ i₁ i₂, y₁ < ((cellAt k cells ca cb)[uIdx]'hu).numLeaves ∧
      y₂ < ((cellAt k cells ca cb)[uIdx]'hu).numLeaves ∧
      ∃ (hi₁ : i₁ < (((cellAt k cells a b)[tIdx]'ht).tree.binaryNodes[qIdx]'hqIdx).children.length)
        (hi₂ : i₂ < (((cellAt k cells a b)[tIdx]'ht).tree.binaryNodes[qIdx]'hqIdx).children.length),
        i₁ ≠ i₂ ∧
        (if isLeft then ((cellAt k cells ca cb)[uIdx]'hu).leftMap
         else ((cellAt k cells ca cb)[uIdx]'hu).rightMap).getD y₁ 0 ∈
          ((((cellAt k cells a b)[tIdx]'ht).tree.binaryNodes[qIdx]'hqIdx).children[i₁]'hi₁
            ).leavesList ∧
        (if isLeft then ((cellAt k cells ca cb)[uIdx]'hu).leftMap
         else ((cellAt k cells ca cb)[uIdx]'hu).rightMap).getD y₂ 0 ∈
          ((((cellAt k cells a b)[tIdx]'ht).tree.binaryNodes[qIdx]'hqIdx).children[i₂]'hi₂
            ).leavesList :=
    ⟨y₁₀, y₂₀, i₁₀, i₂₀, hy₁₀, hy₂₀, hq_eq.symm ▸ hi₁₀, hq_eq.symm ▸ hi₂₀, hne₀,
      by simpa only [hq_eq] using hm₁₀, by simpa only [hq_eq] using hm₂₀⟩
  obtain ⟨vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hi_ne, hm₁, hm₂,
    j₁, j₂, hj₁, hj₂, hj_ne, hmy₁, hmy₂, hmem_raw⟩ :=
    hraw_c a b hab hbk tIdx ht qIdx hqIdx ca cb isLeft hdir uIdx hu hp hex'
  have hcab : ca ≤ cb ∧ cb < k := by
    rcases hdir with ⟨_, hb1, rfl, rfl⟩ | ⟨_, ha0, rfl, rfl⟩ <;> omega
  obtain ⟨hq_lt, hfl_T⟩ := hflip_at a b hab hbk tIdx ht qIdx hqIdx
  obtain ⟨hv_lt, hfl_U⟩ := hflip_at ca cb hcab.1 hcab.2 uIdx hu vIdx hvIdx
  have hedge_mem := (rawToSignedEdgesM_spec n raw).2.1 _ _ _ hmem_raw hq_lt hv_lt
  have hce := hcol _ hedge_mem
  dsimp only at hce
  rw [← hfl_T, ← hfl_U, hq_eq] at hce
  set v := ((cellAt k cells ca cb)[uIdx]'hu).tree.binaryNodes[vIdx]'hvIdx
  have hv_mem := (PQTree.mem_binaryNodes_iff _ v).mp (List.getElem_mem hvIdx)
  refine ⟨y₁, y₂, hy₁, hy₂, i₁, i₂, hq_eq ▸ hi₁, hq_eq ▸ hi₂, hi_ne,
    by simpa only [hq_eq] using hm₁, by simpa only [hq_eq] using hm₂,
    v, hv_mem.1, hv_mem.2, j₁, j₂, hj₁, hj₂, hj_ne, hmy₁, hmy₂, ?_⟩
  rw [hce]
  cases decide (i₁ < i₂) <;> cases decide (j₁ < j₂) <;> cases flipAt ca cb uIdx v <;> rfl

/-! ### Quadratic Size and Time Bounds (`extractTwoColorM_bounds`) -/

/-- Generic filtered triangular double-sum bound: an injective map from filtered `(a, d)` pairs
with `a < k`, `d < k - a` into `[0, k) × [0, k)` yields sum at most `(∑_{i < k} f i) ^ 2`. -/
private theorem sum_tri_pair_le (k : ℕ) (f : ℕ → ℕ)
    (P : ℕ → ℕ → Bool) (α β : ℕ → ℕ → ℕ)
    (hα : ∀ a d, a < k → d < k - a → P a d = true → α a d < k)
    (hβ : ∀ a d, a < k → d < k - a → P a d = true → β a d < k)
    (hinj : ∀ a₁ d₁ a₂ d₂, a₁ < k → d₁ < k - a₁ → P a₁ d₁ = true →
      a₂ < k → d₂ < k - a₂ → P a₂ d₂ = true →
      α a₁ d₁ = α a₂ d₂ → β a₁ d₁ = β a₂ d₂ → a₁ = a₂ ∧ d₁ = d₂) :
    ((List.range k).map fun a ↦
      ((List.range (k - a)).map fun d ↦
        if P a d then f (α a d) * f (β a d) else 0).sum).sum ≤
      ((List.range k).map f).sum ^ 2 := by
  have hsum_flatMap : ∀ (ls : List ℕ) (g : ℕ → List ℕ),
      (ls.flatMap g).sum = (ls.map fun x ↦ (g x).sum).sum := by
    intro ls g
    induction ls with
    | nil => simp
    | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]
  set pairs : List (ℕ × ℕ) :=
    (List.range k).flatMap fun a ↦
      ((List.range (k - a)).filter (P a)).map fun d ↦ (α a d, β a d)
  set allPairs : List (ℕ × ℕ) :=
    (List.range k).flatMap fun x ↦ (List.range k).map fun y ↦ (x, y)
  have hlhs : ((List.range k).map fun a ↦
      ((List.range (k - a)).map fun d ↦
        if P a d then f (α a d) * f (β a d) else 0).sum).sum =
      (pairs.map fun p ↦ f p.1 * f p.2).sum := by
    dsimp only [pairs]
    rw [List.map_flatMap, hsum_flatMap]
    congr 1
    refine List.map_congr_left fun a _ ↦ ?_
    simp only [List.map_map, Function.comp_def]
    have hgen : ∀ ds : List ℕ,
        (ds.map fun d ↦ if P a d then f (α a d) * f (β a d) else 0).sum =
        ((ds.filter (P a)).map fun d ↦ f (α a d) * f (β a d)).sum := by
      intro ds
      induction ds with
      | nil => simp
      | cons d rest ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
        cases P a d <;> simp
    exact hgen (List.range (k - a))
  have hrhs : (allPairs.map fun p ↦ f p.1 * f p.2).sum = ((List.range k).map f).sum ^ 2 := by
    dsimp only [allPairs]
    rw [List.map_flatMap, hsum_flatMap, sq]
    simp only [List.map_map, Function.comp_def]
    have hmul_s : ∀ (c : ℕ) (ls : List ℕ), (ls.map fun b ↦ c * f b).sum = c * (ls.map f).sum := by
      intro c ls; induction ls with
      | nil => simp
      | cons b r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum_m : ∀ (ls : List ℕ) (S : ℕ), (ls.map fun a ↦ f a * S).sum = (ls.map f).sum * S := by
      intro ls S; induction ls with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have h1 : ((List.range k).map fun x ↦ ((List.range k).map fun y ↦ f x * f y).sum).sum =
        ((List.range k).map fun x ↦ f x * ((List.range k).map f).sum).sum := by
      congr 1; exact List.map_congr_left fun x _ ↦ hmul_s (f x) (List.range k)
    rw [h1, hsum_m]
  have hnd_pairs : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · have hak := List.mem_range.mp ha
      refine List.Nodup.map_on (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_) (List.nodup_range.filter _)
      obtain ⟨hd₁r, hp₁⟩ := List.mem_filter.mp hd₁
      obtain ⟨hd₂r, hp₂⟩ := List.mem_filter.mp hd₂
      exact (hinj a d₁ a d₂ hak (List.mem_range.mp hd₁r) hp₁ hak (List.mem_range.mp hd₂r) hp₂
        (congrArg Prod.fst heq) (congrArg Prod.snd heq)).2
    · refine List.Pairwise.imp_of_mem (fun {a₁ a₂} ha₁ ha₂ hne ↦ ?_) List.nodup_range
      intro p hp₁ hp₂
      obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨d₂, hd₂, heq⟩ := List.mem_map.mp hp₂
      obtain ⟨hd₁r, hp₁'⟩ := List.mem_filter.mp hd₁
      obtain ⟨hd₂r, hp₂'⟩ := List.mem_filter.mp hd₂
      exact hne (hinj a₁ d₁ a₂ d₂ (List.mem_range.mp ha₁) (List.mem_range.mp hd₁r) hp₁'
        (List.mem_range.mp ha₂) (List.mem_range.mp hd₂r) hp₂'
        (congrArg Prod.fst heq).symm (congrArg Prod.snd heq).symm).1
  have hsub : ∀ p ∈ pairs, p ∈ allPairs := by
    intro p hp
    obtain ⟨a, ha, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨hdr, hP⟩ := List.mem_filter.mp hd
    exact List.mem_flatMap.mpr ⟨α a d, List.mem_range.mpr (hα a d (List.mem_range.mp ha)
      (List.mem_range.mp hdr) hP),
      List.mem_map.mpr ⟨β a d, List.mem_range.mpr (hβ a d (List.mem_range.mp ha)
        (List.mem_range.mp hdr) hP), rfl⟩⟩
  have hnd_all : allPairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun x _ ↦ List.nodup_range.map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
    refine List.Pairwise.imp_of_mem (fun {x₁ x₂} _ _ hne p hp₁ hp₂ ↦ ?_) List.nodup_range
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm
  rw [hlhs, ← hrhs]
  classical
  have h1 : (pairs.map fun p ↦ f p.1 * f p.2).sum = ∑ p ∈ pairs.toFinset, f p.1 * f p.2 :=
    (List.sum_toFinset _ hnd_pairs).symm
  have h2 : (allPairs.map fun p ↦ f p.1 * f p.2).sum = ∑ p ∈ allPairs.toFinset, f p.1 * f p.2 :=
    (List.sum_toFinset _ hnd_all).symm
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset fun p hp ↦
    List.mem_toFinset.mpr (hsub p (List.mem_toFinset.mp hp))

/-- **Quadratic Size and Time Bounds for `extractTwoColorM`**: for every valid normalization
pyramid `pyr` of an alternating-path `SimPQInstance` `S`, the vertex count, edge count, and
running time of `extractTwoColorM pyr` are all bounded by `C * (S.size + 1) ^ 2`. -/
theorem extractTwoColorM_bounds :
    ∃ C : ℕ, ∀ (S : SimPQInstance) (pyr : Pyramid),
      S.IsAlternatingPath → PyramidValid S pyr →
      (extractTwoColorM pyr).ret.1 + (extractTwoColorM pyr).ret.2.length +
        (extractTwoColorM pyr).time ≤ C * (S.size + 1) ^ 2 := by
  refine ⟨50000, fun S pyr hAlt hv ↦ ?_⟩
  rcases pyr with ⟨k, cells⟩
  have hS_pos : 1 ≤ (S.size + 1) ^ 2 := by
    calc 1 ≤ S.size + 1 := by omega
      _ ≤ (S.size + 1) * (S.size + 1) := Nat.le_mul_self _
      _ = (S.size + 1) ^ 2 := (sq _).symm
  have hbind_r : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).ret = (f m.ret).ret := fun _ _ ↦ rfl
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (v : α), (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  rw [extractTwoColorM_eq]
  rcases (pyramidValid_iff S ⟨k, cells⟩).mp hv with ⟨_, _, hk0, _⟩ | ⟨hk, hvp⟩
  · dsimp only at hk0 ⊢
    subst hk0
    set offs := (buildVarOffsetsM 0 cells).ret.1
    set n := (buildVarOffsetsM 0 cells).ret.2
    set raw := (extractRawEdgesM 0 cells offs).ret
    obtain ⟨_, _, _, hn0, hvo_t0⟩ := buildVarOffsetsM_spec 0 cells
    simp only [List.range_zero, List.map_nil, List.sum_nil] at hn0 hvo_t0
    have hraw_sc := scanRangeM_time_le
      (fun a acc ↦
        scanRangeM
          (fun d acc' ↦ do
            let b := a + d
            let parents := (cells[a * 0 + b]?).getD []
            let tOffs := (offs[a * 0 + b]?).getD #[]
            let leftChildren := if b + 1 < 0 then (cells[a * 0 + (b + 1)]?).getD [] else []
            let leftOffs := if b + 1 < 0 then (offs[a * 0 + (b + 1)]?).getD #[] else #[]
            let rightChildren := if 0 < a then (cells[(a - 1) * 0 + b]?).getD [] else []
            let rightOffs := if 0 < a then (offs[(a - 1) * 0 + b]?).getD #[] else #[]
            extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
              0 parents acc')
          0 (0 - a) acc)
      (fun _ x ↦ x = []) (fun _ ↦ 0) 0 0 [] rfl fun _ _ _ h ↦ by omega
    have hraw0 : raw = [] := by
      dsimp only [raw]; rw [extractRawEdgesM_eq]; exact hraw_sc.1
    have hraw_t0 : (extractRawEdgesM 0 cells offs).time = 0 := by
      rw [extractRawEdgesM_eq]
      exact Nat.eq_zero_of_le_zero (by simpa using hraw_sc.2)
    obtain ⟨_, _, hed_len0, hed_t0⟩ := rawToSignedEdgesM_spec n raw
    have hn0' : n = 0 := hn0
    have hret_eq0 : (do
        let (offs, totalVars) ← buildVarOffsetsM 0 cells
        let rawEdges ← extractRawEdgesM 0 cells offs
        let edges ← rawToSignedEdgesM totalVars rawEdges
        pure (⟨totalVars, edges⟩ : Σ n : ℕ, List (SignedEdge n))).ret =
        ⟨n, (rawToSignedEdgesM n raw).ret⟩ := rfl
    have htot_t0 : (do
        let (offs, totalVars) ← buildVarOffsetsM 0 cells
        let rawEdges ← extractRawEdgesM 0 cells offs
        let edges ← rawToSignedEdgesM totalVars rawEdges
        pure (⟨totalVars, edges⟩ : Σ n : ℕ, List (SignedEdge n))).time =
        (buildVarOffsetsM 0 cells).time + (extractRawEdgesM 0 cells offs).time +
          (rawToSignedEdgesM n raw).time := by
      rw [hbind_t]; dsimp only; rw [hbind_t, hbind_t, hpure_t, add_zero, ← add_assoc]
    rw [hret_eq0, htot_t0]
    dsimp only
    rw [hraw0, List.length_nil] at hed_len0 hed_t0
    rw [hraw0]
    omega
  · dsimp only at hk hvp ⊢
    set offs := (buildVarOffsetsM k cells).ret.1
    set n := (buildVarOffsetsM k cells).ret.2
    set raw := (extractRawEdgesM k cells offs).ret
    have hk_le : k ≤ S.size + 1 := by
      have : S.numNodes ≤ S.size := by rw [SimPQInstance.size_eq]; omega
      have := hvp.k_pos; omega
    let m : ℕ → ℕ := sinkBound S k hk
    let M : ℕ := ((List.range k).map m).sum
    have hM_le : M ≤ S.size := sum_sinkBound_le_size S k hk hvp.all_nonnull
    have hM_sq : M ^ 2 ≤ (S.size + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hk_sq : k ^ 2 ≤ (S.size + 1) ^ 2 := Nat.pow_le_pow_left hk_le 2
    have hkk : k * k ≤ (S.size + 1) ^ 2 := by rw [← sq]; exact hk_sq
    obtain ⟨_, _, _, hn_eq, hvo_t⟩ := buildVarOffsetsM_spec k cells
    obtain ⟨_, _, hraw_len, hraw_t⟩ := extractRawEdgesM_spec hvp offs
    obtain ⟨_, _, hed_len, hed_t⟩ := rawToSignedEdgesM_spec n raw
    -- Basic per-cell bounds on `cellNodeCountSum`, `cellBinCount`, and `u.numLeaves * nodeCount`.
    have hnc_le : ∀ a b, a ≤ b → b < k →
        cellNodeCountSum (cellAt k cells a b) ≤
          2 * cellLeaves k cells a b + (cellAt k cells a b).length := by
      intro a b hab hbk
      rw [cellNodeCountSum_eq, cellLeaves_eq]
      have hgen : ∀ ls : List PyramidNode, (∀ N ∈ ls, NodeBasicValid N) →
          (ls.map fun N ↦ N.tree.nodeCount).sum ≤
            2 * (ls.map PyramidNode.numLeaves).sum + ls.length := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons N r ih =>
          obtain ⟨hcan, _, hperm⟩ := (nodeBasicValid_iff N).mp (hls N List.mem_cons_self)
          have h1 := hcan.nodeCount_le
          rw [hperm.length_eq, List.length_range] at h1
          have h2 := ih fun X hX ↦ hls X (List.mem_cons_of_mem _ hX)
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact hgen _ fun N hN ↦ hvp.basic a b hab hbk (by omega) N hN
    have hbn_le_nc : ∀ ls : List PyramidNode, cellBinCount ls ≤ cellNodeCountSum ls := by
      intro ls; rw [cellBinCount_eq, cellNodeCountSum_eq]
      induction ls with
      | nil => simp
      | cons N r ih =>
        have h1 := PQTree.binaryNodes_length_le N.tree
        simp only [List.map_cons, List.sum_cons]; omega
    have hlen_ge2 : ∀ a b, a + 2 ≤ b → b < k →
        (cellAt k cells a b).length ≤ cellLeaves k cells a b := by
      intro a b hab hbk
      rw [cellLeaves_eq]
      have hgen : ∀ ls : List PyramidNode, (∀ N ∈ ls, 2 ≤ N.numLeaves) →
          ls.length ≤ (ls.map PyramidNode.numLeaves).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons N r ih =>
          have h1 := hls N List.mem_cons_self
          have h2 := ih fun X hX ↦ hls X (List.mem_cons_of_mem _ hX)
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact hgen _ fun N hN ↦ (hvp.level2_node a b hab hbk (by omega) N hN).1
    have hun_le : ∀ a b, a ≤ b → b < k →
        ((cellAt k cells a b).map fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)).sum ≤
          4 * (cellLeaves k cells a b * cellLeaves k cells a b) + 2 * cellLeaves k cells a b := by
      intro a b hab hbk
      rw [cellLeaves_eq]
      have hgen : ∀ ls : List PyramidNode, (∀ N ∈ ls, NodeBasicValid N) →
          (ls.map fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)).sum ≤
          4 * ((ls.map PyramidNode.numLeaves).sum * (ls.map PyramidNode.numLeaves).sum) +
            2 * (ls.map PyramidNode.numLeaves).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons U r ih =>
          obtain ⟨hcan, _, hperm⟩ := (nodeBasicValid_iff U).mp (hls U List.mem_cons_self)
          have h1 := hcan.nodeCount_le
          rw [hperm.length_eq, List.length_range] at h1
          have h2 := ih fun X hX ↦ hls X (List.mem_cons_of_mem _ hX)
          simp only [List.map_cons, List.sum_cons]
          have h3 : U.numLeaves * (2 * U.tree.nodeCount) ≤
              4 * (U.numLeaves * U.numLeaves) + 2 * U.numLeaves := by
            have hmul : U.numLeaves * (2 * U.tree.nodeCount) ≤
                U.numLeaves * (4 * U.numLeaves + 2) := Nat.mul_le_mul_left _ (by omega)
            have hexp : U.numLeaves * (4 * U.numLeaves + 2) =
                4 * (U.numLeaves * U.numLeaves) + 2 * U.numLeaves := by ring
            omega
          have h4 : 4 * (U.numLeaves * U.numLeaves) + 2 * U.numLeaves +
              (4 * ((r.map PyramidNode.numLeaves).sum * (r.map PyramidNode.numLeaves).sum) +
                2 * (r.map PyramidNode.numLeaves).sum) ≤
              4 * ((U.numLeaves + (r.map PyramidNode.numLeaves).sum) *
                (U.numLeaves + (r.map PyramidNode.numLeaves).sum)) +
                2 * (U.numLeaves + (r.map PyramidNode.numLeaves).sum) := by
            have hexp : 4 * ((U.numLeaves + (r.map PyramidNode.numLeaves).sum) *
                (U.numLeaves + (r.map PyramidNode.numLeaves).sum)) +
                2 * (U.numLeaves + (r.map PyramidNode.numLeaves).sum) =
              4 * (U.numLeaves * U.numLeaves) + 2 * U.numLeaves +
                4 * ((r.map PyramidNode.numLeaves).sum * (r.map PyramidNode.numLeaves).sum) +
                2 * (r.map PyramidNode.numLeaves).sum +
                8 * U.numLeaves * (r.map PyramidNode.numLeaves).sum := by ring
            omega
          omega
      exact hgen _ fun N hN ↦ hvp.basic a b hab hbk (by omega) N hN
    -- Per-cell combined bound on all quantities at `(a, a + d)`.
    let triTerm : ℕ → ℕ → ℕ := fun a d ↦
      if d = 0 then
        1000 * (m a * m a + m a + 1)
      else if d = 1 then
        if a + 1 < k then
          3000 * (m a * m a + m (a + 1) * m (a + 1) + m a * m (a + 1) + m a + m (a + 1) + 1)
        else 0
      else
        if a + d < k then
          5000 * (m (a + 1) * m (a + d - 1) +
            (if a + d + 1 < k then m (a + 1) * m (a + d) else 0) +
            (if 0 < a then m a * m (a + d - 1) else 0) + 1)
        else 0
    have hcell_bound : ∀ a d, a < k → d < k - a →
        cellBinCount (cellAt k cells a (a + d)) +
        2 * ((cellAt k cells a (a + d)).length + cellNodeCountSum (cellAt k cells a (a + d))) +
        2 * cellEdgeCap k cells a (a + d) +
        cellExtractTimeCap k cells a (a + d) ≤ triTerm a d := by
      intro a d hak hda
      have hbk : a + d < k := by omega
      set b := a + d
      set sP := cellLeaves k cells a b
      set lP := (cellAt k cells a b).length
      have hncP := hnc_le a b (by omega) hbk
      have hbnP := hbn_le_nc (cellAt k cells a b)
      have hsP_cap := hvp.cellLeaves_le_leafCap (l := a) (r := b) (by omega) hbk (by omega)
      set L := if b + 1 < k then cellAt k cells a (b + 1) else []
      set R := if 0 < a then cellAt k cells (a - 1) b else []
      set sL := (L.map PyramidNode.numLeaves).sum
      set sR := (R.map PyramidNode.numLeaves).sum
      have hL_un : (L.map fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)).sum ≤
          4 * (sL * sL) + 2 * sL := by
        by_cases hb1 : b + 1 < k
        · simp only [L, sL, hb1, ↓reduceIte, ← cellLeaves_eq]
          exact hun_le a (b + 1) (by omega) hb1
        · simp [L, sL, hb1]
      have hR_un : (R.map fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)).sum ≤
          4 * (sR * sR) + 2 * sR := by
        by_cases ha0 : 0 < a
        · simp only [R, sR, ha0, ↓reduceIte, ← cellLeaves_eq]
          exact hun_le (a - 1) b (by omega) hbk
        · simp [R, sR, ha0]
      have hed_eq : cellEdgeCap k cells a b = sL + sR := by
        dsimp only [cellEdgeCap, sL, sR, L, R]
        congr 1
        · by_cases hb1 : b + 1 < k <;> simp [hb1, cellLeaves_eq]
        · by_cases ha0 : 0 < a <;> simp [ha0, cellLeaves_eq]
      have hbase_sum : cellBinCount (cellAt k cells a b) +
          2 * (lP + cellNodeCountSum (cellAt k cells a b)) +
          2 * cellEdgeCap k cells a b + cellExtractTimeCap k cells a b ≤
          9 * lP + 10 * sP + 4 * sL + 4 * sR +
          (2 * sP + lP) * (1 + 5 * sP + 2 * lP + 2 * L.length + sL + 2 * R.length + sR) +
          4 * (sL * sL) + 4 * (sR * sR) := by
        have hcap_eq : cellExtractTimeCap k cells a b =
            lP + 2 * cellNodeCountSum (cellAt k cells a b) +
            cellBinCount (cellAt k cells a b) *
              (1 + sP + 2 * cellNodeCountSum (cellAt k cells a b) +
                2 * L.length + sL + 2 * R.length + sR) +
            (L.map fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)).sum +
            (R.map fun U ↦ U.numLeaves * (2 * U.tree.nodeCount)).sum := by
          dsimp only [cellExtractTimeCap, lP, L, R, sL, sR, sP]
          rw [cellLeaves_eq]
        rw [hcap_eq, hed_eq]
        have hncP' : cellNodeCountSum (cellAt k cells a b) ≤ 2 * sP + lP := hncP
        have hbn_bd : cellBinCount (cellAt k cells a b) ≤ 2 * sP + lP := by omega
        have hmul_bd : cellBinCount (cellAt k cells a b) *
            (1 + sP + 2 * cellNodeCountSum (cellAt k cells a b) +
              2 * L.length + sL + 2 * R.length + sR) ≤
            (2 * sP + lP) * (1 + 5 * sP + 2 * lP + 2 * L.length + sL + 2 * R.length + sR) :=
          Nat.mul_le_mul hbn_bd (by omega)
        omega
      by_cases hd0 : d = 0
      · subst hd0
        have hb_eq : b = a := by omega
        have hlP_eq : lP = 1 := by
          obtain ⟨N, hc, _⟩ := hvp.level0 a hak; simp [lP, hb_eq, hc]
        have hsP_le : sP ≤ m a := by
          dsimp only [sP]; rw [hb_eq]
          rw [hb_eq, leafCap_eq] at hsP_cap; simpa [m] using hsP_cap
        have hlL_le : L.length ≤ 1 := by
          by_cases hb1 : b + 1 < k
          · simp only [L, hb1, ↓reduceIte]
            obtain ⟨N, hc, _⟩ := hvp.level1 a (by omega) (by omega)
            simp [hb_eq, hc]
          · simp [L, hb1]
        have hsL_le : sL ≤ m a := by
          by_cases hb1 : b + 1 < k
          · simp only [sL, L, hb1, ↓reduceIte, ← cellLeaves_eq]
            have h := hvp.cellLeaves_le_leafCap (l := a) (r := b + 1) (by omega) hb1 (by omega)
            rw [leafCap_eq] at h
            have h1 : b + 1 = a + 1 := by omega
            simp only [h1, show a ≠ a + 1 by omega, ↓reduceIte] at h
            exact le_trans h (min_le_left _ _)
          · simp [sL, L, hb1]
        have hlR_le : R.length ≤ 1 := by
          by_cases ha0 : 0 < a
          · simp only [R, ha0, ↓reduceIte]
            obtain ⟨N, hc, _⟩ := hvp.level1 (a - 1) (by omega) (by omega)
            have h1 : a - 1 + 1 = b := by omega
            rw [h1] at hc; simp [hc]
          · simp [R, ha0]
        have hsR_le : sR ≤ m a := by
          by_cases ha0 : 0 < a
          · simp only [sR, R, ha0, ↓reduceIte, ← cellLeaves_eq]
            have h := hvp.cellLeaves_le_leafCap (l := a - 1) (r := b) (by omega) hbk (by omega)
            rw [leafCap_eq] at h
            have h1 : a - 1 + 1 = b := by omega
            simp only [show a - 1 ≠ b by omega, h1, ↓reduceIte] at h
            rw [hb_eq] at h
            exact le_trans h (min_le_right _ _)
          · simp [sR, R, ha0]
        have hprod : (2 * sP + lP) *
            (1 + 5 * sP + 2 * lP + 2 * L.length + sL + 2 * R.length + sR) ≤
            (2 * m a + 1) * (7 * m a + 7) := Nat.mul_le_mul (by omega) (by omega)
        have hsqL : sL * sL ≤ m a * m a := Nat.mul_le_mul hsL_le hsL_le
        have hsqR : sR * sR ≤ m a * m a := Nat.mul_le_mul hsR_le hsR_le
        have hexp : (2 * m a + 1) * (7 * m a + 7) = 14 * (m a * m a) + 21 * m a + 7 := by ring
        dsimp only [triTerm]
        simp only [↓reduceIte]
        have hbase' : cellBinCount (cellAt k cells a (a + 0)) +
            2 * ((cellAt k cells a (a + 0)).length + cellNodeCountSum (cellAt k cells a (a + 0))) +
            2 * cellEdgeCap k cells a (a + 0) + cellExtractTimeCap k cells a (a + 0) ≤
            9 * lP + 10 * sP + 4 * sL + 4 * sR +
            (2 * sP + lP) * (1 + 5 * sP + 2 * lP + 2 * L.length + sL + 2 * R.length + sR) +
            4 * (sL * sL) + 4 * (sR * sR) := hbase_sum
        omega
      · by_cases hd1 : d = 1
        · subst hd1
          have hb_eq : b = a + 1 := rfl
          have hlP_eq : lP = 1 := by
            obtain ⟨N, hc, _⟩ := hvp.level1 a hbk (by omega); simp [lP, hb_eq, hc]
          have hsP_leL : sP ≤ m a := by
            dsimp only [sP]
            rw [hb_eq, leafCap_eq] at hsP_cap
            simp only [show a ≠ a + 1 by omega, ↓reduceIte] at hsP_cap
            exact le_trans hsP_cap (min_le_left _ _)
          have hsP_leR : sP ≤ m (a + 1) := by
            dsimp only [sP]
            rw [hb_eq, leafCap_eq] at hsP_cap
            simp only [show a ≠ a + 1 by omega, ↓reduceIte] at hsP_cap
            exact le_trans hsP_cap (min_le_right _ _)
          have hlL_le : L.length ≤ sL := by
            by_cases hb1 : b + 1 < k
            · simp only [L, sL, hb1, ↓reduceIte, ← cellLeaves_eq]
              exact hlen_ge2 a (b + 1) (by omega) hb1
            · simp [L, sL, hb1]
          have hsL_le : sL ≤ 3 * m (a + 1) := by
            by_cases hb1 : b + 1 < k
            · simp only [sL, L, hb1, ↓reduceIte, ← cellLeaves_eq]
              have h := hvp.cellLeaves_le_leafCap (l := a) (r := b + 1) (by omega) hb1 (by omega)
              rw [leafCap_eq] at h
              simp only [show a ≠ b + 1 by omega, show b + 1 ≠ a + 1 by omega, ↓reduceIte,
                show b + 1 - 1 = a + 1 by omega, min_self] at h
              exact h
            · simp [sL, L, hb1]
          have hlR_le : R.length ≤ sR := by
            by_cases ha0 : 0 < a
            · simp only [R, sR, ha0, ↓reduceIte, ← cellLeaves_eq]
              exact hlen_ge2 (a - 1) b (by omega) hbk
            · simp [R, sR, ha0]
          have hsR_le : sR ≤ 3 * m a := by
            by_cases ha0 : 0 < a
            · simp only [sR, R, ha0, ↓reduceIte, ← cellLeaves_eq]
              have h := hvp.cellLeaves_le_leafCap (l := a - 1) (r := b) (by omega) hbk (by omega)
              rw [leafCap_eq] at h
              have h1 : a - 1 + 1 = a := by omega
              simp only [h1, show a - 1 ≠ b by omega, show b ≠ a by omega, ↓reduceIte,
                show b - 1 = a by omega, min_self] at h
              exact h
            · simp [sR, R, ha0]
          have hprod : (2 * sP + lP) *
              (1 + 5 * sP + 2 * lP + 2 * L.length + sL + 2 * R.length + sR) ≤
              (2 * m a + 1) * (14 * m a + 9 * m (a + 1) + 3) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hsqL : sL * sL ≤ (3 * m (a + 1)) * (3 * m (a + 1)) := Nat.mul_le_mul hsL_le hsL_le
          have hsqR : sR * sR ≤ (3 * m a) * (3 * m a) := Nat.mul_le_mul hsR_le hsR_le
          have hexp1 : (2 * m a + 1) * (14 * m a + 9 * m (a + 1) + 3) =
              28 * (m a * m a) + 18 * (m a * m (a + 1)) + 20 * m a + 9 * m (a + 1) + 3 := by ring
          have hexp2 : (3 * m (a + 1)) * (3 * m (a + 1)) = 9 * (m (a + 1) * m (a + 1)) := by ring
          have hexp3 : (3 * m a) * (3 * m a) = 9 * (m a * m a) := by ring
          dsimp only [triTerm]
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
          have hbk1 : a + 1 < k := hbk
          simp only [hbk1, ↓reduceIte]
          have hbase' : cellBinCount (cellAt k cells a (a + 1)) +
              2 * ((cellAt k cells a (a + 1)).length +
                cellNodeCountSum (cellAt k cells a (a + 1))) +
              2 * cellEdgeCap k cells a (a + 1) + cellExtractTimeCap k cells a (a + 1) ≤
              9 * lP + 10 * sP + 4 * sL + 4 * sR +
              (2 * sP + lP) * (1 + 5 * sP + 2 * lP + 2 * L.length + sL + 2 * R.length + sR) +
              4 * (sL * sL) + 4 * (sR * sR) := hbase_sum
          omega
        · have hd2 : 2 ≤ d := by omega
          have hlP_le : lP ≤ sP := hlen_ge2 a b (by omega) hbk
          have hsP_le1 : sP ≤ 3 * m (a + 1) := by
            rw [leafCap_eq] at hsP_cap
            simp only [show a ≠ b by omega, show b ≠ a + 1 by omega, ↓reduceIte] at hsP_cap
            exact le_trans hsP_cap (Nat.mul_le_mul_left 3 (min_le_left _ _))
          have hsP_le2 : sP ≤ 3 * m (b - 1) := by
            rw [leafCap_eq] at hsP_cap
            simp only [show a ≠ b by omega, show b ≠ a + 1 by omega, ↓reduceIte] at hsP_cap
            exact le_trans hsP_cap (Nat.mul_le_mul_left 3 (min_le_right _ _))
          have hlL_le : L.length ≤ sL := by
            by_cases hb1 : b + 1 < k
            · simp only [L, sL, hb1, ↓reduceIte, ← cellLeaves_eq]
              exact hlen_ge2 a (b + 1) (by omega) hb1
            · simp [L, sL, hb1]
          have hsL_le1 : sL ≤ 3 * m (a + 1) := by
            by_cases hb1 : b + 1 < k
            · simp only [sL, L, hb1, ↓reduceIte, ← cellLeaves_eq]
              have h := hvp.cellLeaves_le_leafCap (l := a) (r := b + 1) (by omega) hb1 (by omega)
              rw [leafCap_eq] at h
              simp only [show a ≠ b + 1 by omega, show b + 1 ≠ a + 1 by omega, ↓reduceIte] at h
              exact le_trans h (Nat.mul_le_mul_left 3 (min_le_left _ _))
            · simp [sL, L, hb1]
          have hsL_sq : sL * sL ≤ 9 * (if b + 1 < k then m (a + 1) * m b else 0) := by
            by_cases hb1 : b + 1 < k
            · simp only [sL, L, hb1, ↓reduceIte, ← cellLeaves_eq]
              have h := hvp.cellLeaves_le_leafCap (l := a) (r := b + 1) (by omega) hb1 (by omega)
              rw [leafCap_eq] at h
              simp only [show a ≠ b + 1 by omega, show b + 1 ≠ a + 1 by omega, ↓reduceIte,
                show b + 1 - 1 = b by omega] at h
              have h1 : cellLeaves k cells a (b + 1) ≤ 3 * m (a + 1) :=
                le_trans h (Nat.mul_le_mul_left 3 (min_le_left _ _))
              have h2 : cellLeaves k cells a (b + 1) ≤ 3 * m b :=
                le_trans h (Nat.mul_le_mul_left 3 (min_le_right _ _))
              have hmul := Nat.mul_le_mul h1 h2
              have : (3 * m (a + 1)) * (3 * m b) = 9 * (m (a + 1) * m b) := by ring
              omega
            · simp [sL, L, hb1]
          have hlR_le : R.length ≤ sR := by
            by_cases ha0 : 0 < a
            · simp only [R, sR, ha0, ↓reduceIte, ← cellLeaves_eq]
              exact hlen_ge2 (a - 1) b (by omega) hbk
            · simp [R, sR, ha0]
          have hsR_le2 : sR ≤ 3 * m (b - 1) := by
            by_cases ha0 : 0 < a
            · simp only [sR, R, ha0, ↓reduceIte, ← cellLeaves_eq]
              have h := hvp.cellLeaves_le_leafCap (l := a - 1) (r := b) (by omega) hbk (by omega)
              rw [leafCap_eq] at h
              have h1 : a - 1 + 1 = a := by omega
              simp only [h1, show a - 1 ≠ b by omega, show b ≠ a by omega, ↓reduceIte] at h
              exact le_trans h (Nat.mul_le_mul_left 3 (min_le_right _ _))
            · simp [sR, R, ha0]
          have hsR_sq : sR * sR ≤ 9 * (if 0 < a then m a * m (b - 1) else 0) := by
            by_cases ha0 : 0 < a
            · simp only [sR, R, ha0, ↓reduceIte, ← cellLeaves_eq]
              have h := hvp.cellLeaves_le_leafCap (l := a - 1) (r := b) (by omega) hbk (by omega)
              rw [leafCap_eq] at h
              have ha1 : a - 1 + 1 = a := by omega
              simp only [ha1, show a - 1 ≠ b by omega, show b ≠ a by omega, ↓reduceIte] at h
              have h1 : cellLeaves k cells (a - 1) b ≤ 3 * m a :=
                le_trans h (Nat.mul_le_mul_left 3 (min_le_left _ _))
              have h2 : cellLeaves k cells (a - 1) b ≤ 3 * m (b - 1) :=
                le_trans h (Nat.mul_le_mul_left 3 (min_le_right _ _))
              have hmul := Nat.mul_le_mul h1 h2
              have : (3 * m a) * (3 * m (b - 1)) = 9 * (m a * m (b - 1)) := by ring
              omega
            · simp [sR, R, ha0]
          have hsP_sq : sP * sP ≤ 9 * (m (a + 1) * m (b - 1)) := by
            have hmul := Nat.mul_le_mul hsP_le1 hsP_le2
            have : (3 * m (a + 1)) * (3 * m (b - 1)) = 9 * (m (a + 1) * m (b - 1)) := by ring
            omega
          have hsPL : sP * sL ≤ 9 * (m (a + 1) * m (b - 1)) := by
            have hmul := Nat.mul_le_mul hsP_le2 hsL_le1
            have : (3 * m (b - 1)) * (3 * m (a + 1)) = 9 * (m (a + 1) * m (b - 1)) := by ring
            omega
          have hsPR : sP * sR ≤ 9 * (m (a + 1) * m (b - 1)) := by
            have hmul := Nat.mul_le_mul hsP_le1 hsR_le2
            have : (3 * m (a + 1)) * (3 * m (b - 1)) = 9 * (m (a + 1) * m (b - 1)) := by ring
            omega
          have hsP_lin : sP ≤ sP * sP := Nat.le_mul_self sP
          have hsL_lin : sL ≤ sL * sL := Nat.le_mul_self sL
          have hsR_lin : sR ≤ sR * sR := Nat.le_mul_self sR
          have hprod : (2 * sP + lP) *
              (1 + 5 * sP + 2 * lP + 2 * L.length + sL + 2 * R.length + sR) ≤
              (3 * sP) * (1 + 7 * sP + 3 * sL + 3 * sR) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hexp : (3 * sP) * (1 + 7 * sP + 3 * sL + 3 * sR) =
              3 * sP + 21 * (sP * sP) + 9 * (sP * sL) + 9 * (sP * sR) := by ring
          dsimp only [triTerm]
          simp only [hd0, hd1, ↓reduceIte]
          have hbkd : a + d < k := hbk
          simp only [hbkd, ↓reduceIte]
          have hbase' : cellBinCount (cellAt k cells a (a + d)) +
              2 * ((cellAt k cells a (a + d)).length +
                cellNodeCountSum (cellAt k cells a (a + d))) +
              2 * cellEdgeCap k cells a (a + d) + cellExtractTimeCap k cells a (a + d) ≤
              9 * lP + 10 * sP + 4 * sL + 4 * sR +
              (2 * sP + lP) * (1 + 5 * sP + 2 * lP + 2 * L.length + sL + 2 * R.length + sR) +
              4 * (sL * sL) + 4 * (sR * sR) := hbase_sum
          dsimp only [b] at hsP_sq hsPL hsPR hsL_sq hsR_sq
          omega
    -- Sum `triTerm` over all `(a, d)` (`a < k`, `d < k - a`).
    have hsum_add : ∀ (ls : List ℕ) (f g : ℕ → ℕ),
        (ls.map fun x ↦ f x + g x).sum = (ls.map f).sum + (ls.map g).sum := by
      intro ls f g; induction ls with
      | nil => simp
      | cons x r ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have hsum_mul : ∀ (ls : List ℕ) (c : ℕ) (f : ℕ → ℕ),
        (ls.map fun x ↦ c * f x).sum = c * (ls.map f).sum := by
      intro ls c f; induction ls with
      | nil => simp
      | cons x r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum_mono : ∀ (ls : List ℕ) (f g : ℕ → ℕ),
        (∀ x ∈ ls, f x ≤ g x) → (ls.map f).sum ≤ (ls.map g).sum := by
      intro ls f g hfg; induction ls with
      | nil => simp
      | cons x r ih =>
        have h1 := hfg x List.mem_cons_self
        have h2 := ih fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons]; omega
    have hsum_tri : ((List.range k).map fun a ↦
        ((List.range (k - a)).map fun d ↦ triTerm a d).sum).sum ≤
        26000 * M ^ 2 + 7000 * M + 5000 * k * k := by
      have h0 := sum_tri_pair_le k m (fun _ d ↦ decide (d = 0)) (fun a _ ↦ a) (fun a _ ↦ a)
        (fun a _ ha _ _ ↦ ha) (fun a _ ha _ _ ↦ ha)
        (fun a₁ d₁ a₂ d₂ _ _ h1 _ _ h2 ha _ ↦ by
          simp only [decide_eq_true_eq] at h1 h2; exact ⟨ha, by omega⟩)
      have h1a := sum_tri_pair_le k m (fun a d ↦ decide (d = 1 ∧ a + 1 < k))
        (fun a _ ↦ a) (fun a _ ↦ a)
        (fun a _ ha _ _ ↦ ha) (fun a _ ha _ _ ↦ ha)
        (fun a₁ d₁ a₂ d₂ _ _ h1 _ _ h2 ha _ ↦ by
          simp only [decide_eq_true_eq] at h1 h2; exact ⟨ha, by omega⟩)
      have h1b := sum_tri_pair_le k m (fun a d ↦ decide (d = 1 ∧ a + 1 < k))
        (fun a _ ↦ a + 1) (fun a _ ↦ a + 1)
        (fun _ _ _ _ h ↦ (of_decide_eq_true h).2) (fun _ _ _ _ h ↦ (of_decide_eq_true h).2)
        (fun a₁ d₁ a₂ d₂ _ _ h1 _ _ h2 ha _ ↦ by
          simp only [decide_eq_true_eq] at h1 h2; exact ⟨by omega, by omega⟩)
      have h1c := sum_tri_pair_le k m (fun a d ↦ decide (d = 1 ∧ a + 1 < k))
        (fun a _ ↦ a) (fun a _ ↦ a + 1)
        (fun a _ ha _ _ ↦ ha) (fun _ _ _ _ h ↦ (of_decide_eq_true h).2)
        (fun a₁ d₁ a₂ d₂ _ _ h1 _ _ h2 ha _ ↦ by
          simp only [decide_eq_true_eq] at h1 h2; exact ⟨ha, by omega⟩)
      have h2a := sum_tri_pair_le k m (fun a d ↦ decide (2 ≤ d ∧ a + d < k))
        (fun a _ ↦ a + 1) (fun a d ↦ a + d - 1)
        (fun _ _ _ _ h ↦ by have := of_decide_eq_true h; omega)
        (fun _ _ _ _ h ↦ by have := of_decide_eq_true h; omega)
        (fun a₁ d₁ a₂ d₂ _ _ h1 _ _ h2 ha hb ↦ by
          have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)
      have h2b := sum_tri_pair_le k m (fun a d ↦ decide (2 ≤ d ∧ a + d + 1 < k))
        (fun a _ ↦ a + 1) (fun a d ↦ a + d)
        (fun _ _ _ _ h ↦ by have := of_decide_eq_true h; omega)
        (fun _ _ _ _ h ↦ by have := of_decide_eq_true h; omega)
        (fun a₁ d₁ a₂ d₂ _ _ h1 _ _ h2 ha hb ↦ by
          have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)
      have h2c := sum_tri_pair_le k m (fun a d ↦ decide (2 ≤ d ∧ 0 < a ∧ a + d < k))
        (fun a _ ↦ a) (fun a d ↦ a + d - 1)
        (fun a _ ha _ _ ↦ ha)
        (fun _ _ _ _ h ↦ by have := of_decide_eq_true h; omega)
        (fun a₁ d₁ a₂ d₂ _ _ h1 _ _ h2 ha hb ↦ by
          have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)
      have hlin_a : ((List.range k).map fun a ↦
          ((List.range (k - a)).map fun d ↦
            if d = 0 then m a else 0).sum).sum ≤ M := by
        have h1 : ∀ a, a < k →
            ((List.range (k - a)).map fun d ↦ if d = 0 then m a else 0).sum = m a := by
          intro a ha
          have hpos : k - a = (k - a - 1) + 1 := by omega
          rw [hpos, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          have hz : ((List.range (k - a - 1)).map
              ((fun d ↦ if d = 0 then m a else 0) ∘ Nat.succ)).sum = 0 := by
            apply List.sum_eq_zero; intro x hx
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp
          rw [hz]; simp
        have h2 : ((List.range k).map fun a ↦
            ((List.range (k - a)).map fun d ↦ if d = 0 then m a else 0).sum) =
            (List.range k).map m :=
          List.map_congr_left fun a ha ↦ h1 a (List.mem_range.mp ha)
        rw [h2]
      have hsum_d1 : ∀ (g : ℕ → ℕ) (a : ℕ), a < k → ((List.range (k - a)).map fun d ↦
          if d = 1 ∧ a + 1 < k then g a else 0).sum ≤ if a + 1 < k then g a else 0 := by
        intro g a ha
        by_cases ha1 : a + 1 < k
        · have h2 : k - a = (k - a - 2) + 2 := by omega
          rw [h2, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          simp only [show (0 : ℕ) ≠ 1 by omega, false_and, ↓reduceIte, zero_add]
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          have hz : ((List.range (k - a - 2)).map
              (((fun d ↦ if d = 1 ∧ a + 1 < k then g a else 0) ∘ Nat.succ) ∘
                Nat.succ)).sum = 0 := by
            apply List.sum_eq_zero; intro x hx
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp
          rw [hz]; simp [ha1]
        · have hz : ((List.range (k - a)).map fun d ↦
              if d = 1 ∧ a + 1 < k then g a else 0).sum = 0 := by
            apply List.sum_eq_zero; intro x hx
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp [ha1]
          rw [hz]; simp [ha1]
      have hlin_d1a : ((List.range k).map fun a ↦
          ((List.range (k - a)).map fun d ↦
            if d = 1 ∧ a + 1 < k then m a else 0).sum).sum ≤ M := by
        refine hsum_mono (List.range k) _ m fun a ha ↦ ?_
        have h1 := hsum_d1 m a (List.mem_range.mp ha)
        split_ifs at h1 <;> omega
      have hlin_d1b : ((List.range k).map fun a ↦
          ((List.range (k - a)).map fun d ↦
            if d = 1 ∧ a + 1 < k then m (a + 1) else 0).sum).sum ≤ M := by
        have h2 : ∀ n, ((List.range n).map fun a ↦ if a + 1 < n then m (a + 1) else 0).sum ≤
            ((List.range n).map m).sum := fun n ↦ by
          cases n with
          | zero => simp
          | succ k' =>
            conv_lhs => rw [List.range_succ, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
            simp only [lt_irrefl, ↓reduceIte, add_zero]
            have hcongr : ((List.range k').map fun a ↦ if a + 1 < k' + 1 then m (a + 1) else 0) =
                (List.range k').map fun a ↦ m (a + 1) :=
              List.map_congr_left fun a ha ↦ by
                have := List.mem_range.mp ha; simp [show a + 1 < k' + 1 by omega]
            rw [hcongr, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
            have hcomp : ((List.range k').map (m ∘ Nat.succ)) =
                (List.range k').map fun a ↦ m (a + 1) := rfl
            rw [hcomp]; omega
        exact le_trans (hsum_mono (List.range k) _ _ fun a ha ↦
          hsum_d1 (fun x ↦ m (x + 1)) a (List.mem_range.mp ha)) (h2 k)
      have hcnt : ((List.range k).map fun a ↦ ((List.range (k - a)).map fun _ ↦ (1 : ℕ)).sum).sum ≤
          k * k := by
        have hgen : ∀ ls : List ℕ,
            (ls.map fun a ↦ ((List.range (k - a)).map fun _ ↦ (1 : ℕ)).sum).sum ≤
              k * ls.length := by
          intro ls; induction ls with
          | nil => simp
          | cons a r ih =>
            rw [List.map_cons, List.sum_cons, List.length_cons, List.map_const',
              List.sum_replicate, smul_eq_mul, mul_one, List.length_range]
            have hle_k : k - a ≤ k := Nat.sub_le k a
            have hmul : k * (r.length + 1) = k * r.length + k := by ring
            omega
        have h := hgen (List.range k)
        rwa [List.length_range] at h
      -- Pointwise split of `triTerm a d` into the 11 summed terms above.
      have hpt : ∀ a d, triTerm a d ≤
          1000 * (if decide (d = 0) then m a * m a else 0) +
          3000 * (if decide (d = 1 ∧ a + 1 < k) then m a * m a else 0) +
          3000 * (if decide (d = 1 ∧ a + 1 < k) then m (a + 1) * m (a + 1) else 0) +
          3000 * (if decide (d = 1 ∧ a + 1 < k) then m a * m (a + 1) else 0) +
          5000 * (if decide (2 ≤ d ∧ a + d < k) then m (a + 1) * m (a + d - 1) else 0) +
          5000 * (if decide (2 ≤ d ∧ a + d + 1 < k) then m (a + 1) * m (a + d) else 0) +
          5000 * (if decide (2 ≤ d ∧ 0 < a ∧ a + d < k) then m a * m (a + d - 1) else 0) +
          1000 * (if d = 0 then m a else 0) +
          3000 * (if d = 1 ∧ a + 1 < k then m a else 0) +
          3000 * (if d = 1 ∧ a + 1 < k then m (a + 1) else 0) +
          5000 * 1 := by
        intro a d
        dsimp only [triTerm]
        by_cases hd0 : d = 0
        · subst hd0; simp; omega
        · by_cases hd1 : d = 1
          · subst hd1
            by_cases ha1 : a + 1 < k
            · simp [ha1]; omega
            · simp [ha1]
          · have hd2 : 2 ≤ d := by omega
            by_cases had : a + d < k
            · by_cases had1 : a + d + 1 < k <;> by_cases ha0 : 0 < a <;>
                simp [hd0, hd1, hd2, had, had1, ha0] <;> omega
            · simp [hd0, hd1, had]
      have htot_pt := hsum_mono (List.range k)
        (fun a ↦ ((List.range (k - a)).map fun d ↦ triTerm a d).sum)
        (fun a ↦ ((List.range (k - a)).map fun d ↦
          1000 * (if decide (d = 0) then m a * m a else 0) +
          3000 * (if decide (d = 1 ∧ a + 1 < k) then m a * m a else 0) +
          3000 * (if decide (d = 1 ∧ a + 1 < k) then m (a + 1) * m (a + 1) else 0) +
          3000 * (if decide (d = 1 ∧ a + 1 < k) then m a * m (a + 1) else 0) +
          5000 * (if decide (2 ≤ d ∧ a + d < k) then m (a + 1) * m (a + d - 1) else 0) +
          5000 * (if decide (2 ≤ d ∧ a + d + 1 < k) then m (a + 1) * m (a + d) else 0) +
          5000 * (if decide (2 ≤ d ∧ 0 < a ∧ a + d < k) then m a * m (a + d - 1) else 0) +
          1000 * (if d = 0 then m a else 0) +
          3000 * (if d = 1 ∧ a + 1 < k then m a else 0) +
          3000 * (if d = 1 ∧ a + 1 < k then m (a + 1) else 0) +
          5000 * 1).sum)
        (fun a _ ↦ hsum_mono (List.range (k - a)) _ _ fun d _ ↦ hpt a d)
      simp only [hsum_add, hsum_mul] at htot_pt
      dsimp only [M] at h0 h1a h1b h1c h2a h2b h2c hlin_a hlin_d1a hlin_d1b ⊢
      have h5k : 5000 * (k * k) = 5000 * k * k := by ring
      omega
    -- Combine `n`, `edges.length`, and all three timing terms!
    have hsum_all :
        n +
        2 * ((List.range k).map fun a ↦
          ((List.range (k - a)).map fun d ↦
            (cellAt k cells a (a + d)).length +
              cellNodeCountSum (cellAt k cells a (a + d))).sum).sum +
        2 * ((List.range k).map fun a ↦
          ((List.range (k - a)).map fun d ↦ cellEdgeCap k cells a (a + d)).sum).sum +
        ((List.range k).map fun a ↦
          ((List.range (k - a)).map fun d ↦ cellExtractTimeCap k cells a (a + d)).sum).sum ≤
        26000 * M ^ 2 + 7000 * M + 5000 * k * k := by
      dsimp only [n]
      rw [hn_eq]
      have hcomb : ((List.range k).map fun a ↦
            ((List.range (k - a)).map fun d ↦
              cellBinCount (cellAt k cells a (a + d)) +
              2 * ((cellAt k cells a (a + d)).length +
                cellNodeCountSum (cellAt k cells a (a + d))) +
              2 * cellEdgeCap k cells a (a + d) +
              cellExtractTimeCap k cells a (a + d)).sum).sum ≤
          ((List.range k).map fun a ↦
            ((List.range (k - a)).map fun d ↦ triTerm a d).sum).sum :=
        hsum_mono (List.range k) _ _ fun a ha ↦
          hsum_mono (List.range (k - a)) _ _ fun d hd ↦
            hcell_bound a d (List.mem_range.mp ha) (List.mem_range.mp hd)
      simp only [hsum_add, hsum_mul] at hcomb ⊢
      omega
    have hka_sum : ((List.range k).map fun a ↦ k - a).sum ≤ k * k := by
      have hgen : ∀ ls : List ℕ, (ls.map fun a ↦ k - a).sum ≤ k * ls.length := by
        intro ls; induction ls with
        | nil => simp
        | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have : k * (r.length + 1) = k * r.length + k := by ring
          omega
      have h := hgen (List.range k); rwa [List.length_range] at h
    have hraw_t' : (extractRawEdgesM k cells offs).time ≤
        k + k * k + ((List.range k).map fun a ↦
          ((List.range (k - a)).map fun d ↦ cellExtractTimeCap k cells a (a + d)).sum).sum := by
      rw [hsum_add] at hraw_t
      have hka_eq : (List.map (HSub.hSub k) (List.range k)).sum =
          ((List.range k).map fun a ↦ k - a).sum := rfl
      rw [hka_eq] at hraw_t
      omega
    have hret_eq : (do
        let (offs, totalVars) ← buildVarOffsetsM k cells
        let rawEdges ← extractRawEdgesM k cells offs
        let edges ← rawToSignedEdgesM totalVars rawEdges
        pure (⟨totalVars, edges⟩ : Σ n : ℕ, List (SignedEdge n))).ret =
        ⟨n, (rawToSignedEdgesM n raw).ret⟩ := rfl
    have htot_t : (do
        let (offs, totalVars) ← buildVarOffsetsM k cells
        let rawEdges ← extractRawEdgesM k cells offs
        let edges ← rawToSignedEdgesM totalVars rawEdges
        pure (⟨totalVars, edges⟩ : Σ n : ℕ, List (SignedEdge n))).time =
        (buildVarOffsetsM k cells).time + (extractRawEdgesM k cells offs).time +
          (rawToSignedEdgesM n raw).time := by
      rw [hbind_t]; dsimp only; rw [hbind_t, hbind_t, hpure_t, add_zero, ← add_assoc]
    rw [hret_eq, htot_t]
    dsimp only
    have hM_lin : M ≤ (S.size + 1) ^ 2 := by
      calc M ≤ S.size + 1 := by omega
        _ ≤ (S.size + 1) * (S.size + 1) := Nat.le_mul_self _
        _ = (S.size + 1) ^ 2 := (sq _).symm
    have hk_lin : k ≤ (S.size + 1) ^ 2 := by
      calc k ≤ S.size + 1 := hk_le
        _ ≤ (S.size + 1) * (S.size + 1) := Nat.le_mul_self _
        _ = (S.size + 1) ^ 2 := (sq _).symm
    have h3kk : 3 * k * k = 3 * (k * k) := by ring
    have h5kk : 5000 * k * k = 5000 * (k * k) := by ring
    have hraw_len' : raw.length ≤ _ := hraw_len
    omega

end Papers.arxiv_2502_16621
