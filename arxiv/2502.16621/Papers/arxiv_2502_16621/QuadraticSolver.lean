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

public import Papers.arxiv_2502_16621.PyramidTwoColor
public import Papers.arxiv_2502_16621.HVToTLP
public import Papers.arxiv_2502_16621.TLPToPQ

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Solver for Alternating-Path SimPQOrd and Main Theorems

This module assembles the complete quadratic-time decision algorithm `solveAlternatingSimPQ` for
alternating-path instances of Simultaneous PQ-Ordering (`SimPQInstance.IsAlternatingPath`) by
composing normalization-pyramid construction (`buildPyramidM`), binary-node 2-coloring extraction
(`extractTwoColorM`), and linear-time signed 2-coloring (`solveTwoColoringM`).

We prove soundness (`solveAlternatingSimPQ_sound`), top-down reconstruction completeness
(`solveAlternatingSimPQ_complete`), and the quadratic running-time bound
`solveAlternatingSimPQ_time_le`. Composing with the reductions `seqPQToSimPQ`, `tlpToSeqPQ`, and
`hvToTLP` yields the paper's two final headline results:

## Main definitions

* `solveAlternatingSimPQ`: quadratic-time decision algorithm for alternating-path `SimPQOrd`.
* `solveSeqPQ`: quadratic-time decision algorithm for Sequential PQ-Ordering (`SeqPQFin`).
* `solveTLP`: quadratic-time decision algorithm for `T`-Level Planarity (`TLevelFin`).
* `solveHVSeg`: quartic-time decision algorithm for HV-Segment Intersection (`HVSegFin`).

## Main results

* `solveAlternatingSimPQ_ret_iff`, `solveAlternatingSimPQ_time_le`: soundness, completeness, and
  `O((S.size + 1)^2)` time bound for alternating-path `SimPQOrd`.
* `thm_pqrob2simpq` (Theorem `thm:pqrob2simpq`, `main.tex:486-489`): linear-time reduction from
  `SeqPQOrd` to 2-fixed (max-degree-2 alternating-path) `SimPQOrd` together with a quadratic-time
  decision algorithm for the resulting instance.
* `cor_hvp_quartic` (Corollary `cor:hvp-quartic`, `main.tex:252-254`): `HVSeg` can be solved in
  `O((I.size + 1)^4)` time.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Alternating-Path Simultaneous PQ-Ordering Solver -/

/-- Complete quadratic-time decision algorithm for alternating-path instances of `SimPQOrd`:
constructs the Bläsius–Rutter normalization pyramid, extracts the binary-node synchronization
2-coloring instance, and solves it via BFS 2-coloring. -/
def solveAlternatingSimPQ (S : SimPQInstance) : Cslib.Algorithms.Lean.TimeM ℕ Bool := do
  let pyrOpt ← buildPyramidM S
  match pyrOpt with
  | Option.none => pure false
  | some pyr => do
    let ⟨n, es⟩ ← extractTwoColorM pyr
    solveTwoColoringM n es

/-- Unfolding equation for `solveAlternatingSimPQ`. -/
theorem solveAlternatingSimPQ_eq (S : SimPQInstance) :
    solveAlternatingSimPQ S =
      (do
        let pyrOpt ← buildPyramidM S
        match pyrOpt with
        | Option.none => pure false
        | some pyr => do
          let ⟨n, es⟩ ← extractTwoColorM pyr
          solveTwoColoringM n es) := by rfl

/-- **Soundness of `solveAlternatingSimPQ`**: every yes-instance of alternating-path `SimPQOrd`
is accepted. -/
theorem solveAlternatingSimPQ_sound (S : SimPQInstance) (hAlt : S.IsAlternatingPath)
    (hYes : S.IsYes) : (solveAlternatingSimPQ S).ret = true := by
  obtain ⟨pyr, hret, hv, hord⟩ := buildPyramidM_of_isYes S hAlt hYes
  have hsat := extractTwoColorM_sound hv hord
  rw [solveAlternatingSimPQ_eq]
  have hbind_r : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).ret = (f m.ret).ret := fun _ _ ↦ rfl
  rw [hbind_r, hret]
  dsimp only
  rw [hbind_r]
  exact (solveTwoColoringM_ret_iff _ _).mpr hsat

/-! ### Induced Child Orders at Degree-`≥ 3` P-Nodes -/

/-- Helper: given a canonical parent `T`, a degree-`≥ 3` P-node `μ = .pNode cs` of `T.tree`, a
normalized child `U` (`uMap`), and a represented leaf list `lU` of `U.tree`, extracts a
duplicate-free list of hit child indices `< cs.length` ordered identically to `lU`. -/
private theorem exists_inducedChildOrder {T U : PyramidNode} {uMap : Array ℕ}
    (hTv : NodeBasicValid T) (hUv : NodeBasicValid U)
    (harc : NormalizedArc (fun i ↦ uMap.getD i 0) U.tree T.tree)
    {cs : List (PQTree ℕ)} (hμ_sub : (PQTree.pNode cs).IsSubtreeOf T.tree) (h3 : 3 ≤ cs.length)
    {lU : List ℕ} (hlU : U.tree.Represents lU) :
    ∃ ord : List ℕ, ord.Nodup ∧ (∀ c ∈ ord, c < cs.length) ∧
      (∀ c, c ∈ ord ↔ ChildHit (.pNode cs) U uMap c) ∧
      ∀ (c₁ c₂ : ℕ) (hc₁ : c₁ < cs.length) (hc₂ : c₂ < cs.length), c₁ ≠ c₂ →
        ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
          uMap.getD y₁ 0 ∈ (cs[c₁]'hc₁).leavesList →
          uMap.getD y₂ 0 ∈ (cs[c₂]'hc₂).leavesList →
          (Precedes ord c₁ c₂ ↔ Precedes lU y₁ y₂) := by
  classical
  obtain ⟨hT_can, hT_ne, _⟩ := (nodeBasicValid_iff T).mp hTv
  obtain ⟨hU_can, _, hU_perm⟩ := (nodeBasicValid_iff U).mp hUv
  have hT_nd : T.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hT_can).1
  have hT_cs : T.tree.IsCanonicalSubtree := by
    rcases ((PQTree.isCanonical_iff _).mp hT_can).2 with h | h | hs
    · exact absurd h hT_ne
    · rw [h, PQTree.isSubtreeOf_empty] at hμ_sub; cases hμ_sub
    · exact hs
  have hU_nd : U.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hU_can).1
  have hlU_perm : lU.Perm U.tree.leavesList := hlU.perm_leavesList
  have hlU_nd : lU.Nodup := hlU_perm.nodup_iff.mpr hU_nd
  have hmem_lU : ∀ y, y ∈ lU ↔ y < U.numLeaves := fun y ↦ by
    rw [hlU_perm.mem_iff, hU_perm.mem_iff, List.mem_range]
  have hcs_nd : (cs.flatMap PQTree.leavesList).Nodup := by
    have := hμ_sub.nodup hT_nd; rwa [PQTree.leavesList_pNode] at this
  obtain ⟨L, hL_rep, _, hL_prec⟩ := harc.exists_lift hlU
  obtain ⟨flipL, pIdxL, hvL, hL_eq⟩ := PQTree.exists_realize_of_represents hT_can hL_rep
  -- Every pair of leaves landing in distinct children `c₁ ≠ c₂` has the same relative order as
  -- `c₁` vs `c₂` in `pIdxL (.pNode cs)`.
  have hprec_eq : ∀ (c₁ c₂ : ℕ) (hc₁ : c₁ < cs.length) (hc₂ : c₂ < cs.length), c₁ ≠ c₂ →
      ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
        uMap.getD y₁ 0 ∈ (cs[c₁]'hc₁).leavesList →
        uMap.getD y₂ 0 ∈ (cs[c₂]'hc₂).leavesList →
        (Precedes lU y₁ y₂ ↔ Precedes (pIdxL (.pNode cs)) c₁ c₂) := by
    intro c₁ c₂ hc₁ hc₂ hne y₁ y₂ hy₁ hy₂ hm₁ hm₂
    have hy₁' : y₁ ∈ U.tree.leavesList := hU_perm.symm.subset (List.mem_range.mpr hy₁)
    have hy₂' : y₂ ∈ U.tree.leavesList := hU_perm.symm.subset (List.mem_range.mpr hy₂)
    rw [hL_prec y₁ hy₁' y₂ hy₂', hL_eq]
    exact precedes_realize_iff_pNode3 hT_nd hT_cs hμ_sub h3 hvL hc₁ hc₂ hne hm₁ hm₂
  -- Filter `pIdxL (.pNode cs)` directly to hit children of `μ`!
  let ord : List ℕ := (pIdxL (.pNode cs)).filter fun c ↦ decide (ChildHit (.pNode cs) U uMap c)
  have hp_perm : (pIdxL (.pNode cs)).Perm (List.range cs.length) :=
    (validPIdx_iff _ _).mp hvL cs hμ_sub h3
  have hp_nd : (pIdxL (.pNode cs)).Nodup := hp_perm.nodup_iff.mpr List.nodup_range
  refine ⟨ord, hp_nd.filter _, fun c hc ↦ ?_, fun c ↦ ?_,
    fun c₁ c₂ hc₁ hc₂ hne y₁ y₂ hy₁ hy₂ hm₁ hm₂ ↦ ?_⟩
  · simp only [ord, List.mem_filter] at hc
    exact List.mem_range.mp (hp_perm.subset hc.1)
  · simp only [ord, List.mem_filter, decide_eq_true_eq, hp_perm.mem_iff, List.mem_range]
    constructor
    · exact And.right
    · intro hhit
      obtain ⟨hci, _, _, _⟩ := (childHit_iff _ _ _ _).mp hhit
      exact ⟨by simpa using hci, hhit⟩
  · have hhit₁ : ChildHit (.pNode cs) U uMap c₁ :=
      (childHit_iff _ _ _ _).mpr ⟨by simpa using hc₁, y₁, hy₁, by simpa using hm₁⟩
    have hhit₂ : ChildHit (.pNode cs) U uMap c₂ :=
      (childHit_iff _ _ _ _).mpr ⟨by simpa using hc₂, y₂, hy₂, by simpa using hm₂⟩
    rw [hprec_eq c₁ c₂ hc₁ hc₂ hne y₁ y₂ hy₁ hy₂ hm₁ hm₂]
    exact precedes_filter_iff hp_nd (decide_eq_true hhit₁) (decide_eq_true hhit₂)

/-! ### Top-Down Reconstruction Completeness (`solveAlternatingSimPQ_complete`) -/

/-- Inductive invariant for top-down reconstruction of consistent PQ-tree realizations from
diagonal `minD` up to diagonal `k - 1`. -/
private def TopDownInv (k : ℕ) (cells : Array (List PyramidNode))
    (flipAt : ℕ → ℕ → ℕ → PQTree ℕ → Bool) (minD : ℕ) : Prop :=
  ∃ ord : ℕ → ℕ → ℕ → List ℕ,
    (∀ a b, a ≤ b → b < k → minD ≤ b - a →
      ∀ (idx : ℕ) (hi : idx < (cellAt k cells a b).length),
        ∃ pIdx, ValidPIdx ((cellAt k cells a b)[idx]'hi).tree pIdx ∧
          ord a b idx = ((cellAt k cells a b)[idx]'hi).tree.realize (flipAt a b idx) pIdx) ∧
    (∀ ca cb, ca < cb → cb < k → minD + 1 ≤ cb - ca →
      ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k cells ca cb).length),
        let U := (cellAt k cells ca cb)[uIdx]'hu
        ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
          (Precedes (ord ca cb uIdx) y₁ y₂ ↔
            Precedes (ord ca (cb - 1) U.leftParentIdx)
              (U.leftMap.getD y₁ 0) (U.leftMap.getD y₂ 0)) ∧
          (Precedes (ord ca cb uIdx) y₁ y₂ ↔
            Precedes (ord (ca + 1) cb U.rightParentIdx)
              (U.rightMap.getD y₁ 0) (U.rightMap.getD y₂ 0)))

/-- Helper: given `TopDownInv (d + 1)`, every node at diagonal `d` admits a valid P-node
ordering `pIdxT` whose realization agrees with all left and right children at diagonal `d + 1`. -/
private theorem topDown_step_node {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {cells : Array (List PyramidNode)} (hvp : PyramidPartialValid S k hk (k - 1) cells)
    {flipAt : ℕ → ℕ → ℕ → PQTree ℕ → Bool}
    (hflip : ∀ a b, a ≤ b → b < k → ∀ (tIdx : ℕ) (ht : tIdx < (cellAt k cells a b).length),
      let T := (cellAt k cells a b)[tIdx]'ht
      ∀ q, q.IsSubtreeOf T.tree → q.IsBinaryNode →
        ∀ (ca cb : ℕ) (isLeft : Bool),
          ((isLeft = true ∧ b + 1 < k ∧ ca = a ∧ cb = b + 1) ∨
           (isLeft = false ∧ 0 < a ∧ ca = a - 1 ∧ cb = b)) →
          ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k cells ca cb).length),
            let U := (cellAt k cells ca cb)[uIdx]'hu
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
                      xor (decide (j₁ < j₂)) (flipAt ca cb uIdx v))
    {d : ℕ} {ord : ℕ → ℕ → ℕ → List ℕ}
    (hord_r : ∀ a b, a ≤ b → b < k → d + 1 ≤ b - a →
      ∀ (idx : ℕ) (hi : idx < (cellAt k cells a b).length),
        ∃ pIdx, ValidPIdx ((cellAt k cells a b)[idx]'hi).tree pIdx ∧
          ord a b idx = ((cellAt k cells a b)[idx]'hi).tree.realize (flipAt a b idx) pIdx)
    (hord_a : ∀ ca cb, ca < cb → cb < k → d + 2 ≤ cb - ca →
      ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k cells ca cb).length),
        let U := (cellAt k cells ca cb)[uIdx]'hu
        ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
          (Precedes (ord ca cb uIdx) y₁ y₂ ↔
            Precedes (ord ca (cb - 1) U.leftParentIdx)
              (U.leftMap.getD y₁ 0) (U.leftMap.getD y₂ 0)) ∧
          (Precedes (ord ca cb uIdx) y₁ y₂ ↔
            Precedes (ord (ca + 1) cb U.rightParentIdx)
              (U.rightMap.getD y₁ 0) (U.rightMap.getD y₂ 0)))
    {a b : ℕ} (hab : a ≤ b) (hbk : b < k) (hd : b - a = d)
    {tIdx : ℕ} (ht : tIdx < (cellAt k cells a b).length) :
    let T := (cellAt k cells a b)[tIdx]'ht
    ∃ pIdxT, ValidPIdx T.tree pIdxT ∧
      (b + 1 < k → ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k cells a (b + 1)).length),
        let U := (cellAt k cells a (b + 1))[uIdx]'hu
        U.leftParentIdx = tIdx →
        ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
          (Precedes (ord a (b + 1) uIdx) y₁ y₂ ↔
            Precedes (T.tree.realize (flipAt a b tIdx) pIdxT)
              (U.leftMap.getD y₁ 0) (U.leftMap.getD y₂ 0))) ∧
      (0 < a → ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k cells (a - 1) b).length),
        let U := (cellAt k cells (a - 1) b)[uIdx]'hu
        U.rightParentIdx = tIdx →
        ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
          (Precedes (ord (a - 1) b uIdx) y₁ y₂ ↔
            Precedes (T.tree.realize (flipAt a b tIdx) pIdxT)
              (U.rightMap.getD y₁ 0) (U.rightMap.getD y₂ 0))) := by
  classical
  set T := (cellAt k cells a b)[tIdx]'ht
  have hTv : NodeBasicValid T := hvp.basic a b hab hbk (by omega) T (List.getElem_mem ht)
  obtain ⟨hT_can, hT_ne, hT_perm⟩ := (nodeBasicValid_iff T).mp hTv
  have hT_nd : T.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hT_can).1
  have hT_cs_or : T.tree = .empty ∨ T.tree.IsCanonicalSubtree := by
    rcases ((PQTree.isCanonical_iff _).mp hT_can).2 with h | h | hs
    · exact absurd h hT_ne
    · exact Or.inl h
    · exact Or.inr hs
  -- Get normalized arc and representation for any child of `T` in `(a - 1, b)` or `(a, b + 1)`.
  have hchild_arc_L : ∀ (ha0 : 0 < a) (lIdx : ℕ) (hl : lIdx < (cellAt k cells (a - 1) b).length),
      let UL := (cellAt k cells (a - 1) b)[lIdx]'hl
      UL.rightParentIdx = tIdx →
      NodeBasicValid UL ∧
      NormalizedArc (fun i ↦ UL.rightMap.getD i 0) UL.tree T.tree ∧
      UL.tree.Represents (ord (a - 1) b lIdx) := by
    intro ha0 lIdx hl UL hp
    have hULv := hvp.basic (a - 1) b (by omega) hbk (by omega) UL (List.getElem_mem hl)
    obtain ⟨_, hrp, _, _, _, harcR, _, _⟩ :=
      hvp.parent_arcs (by omega) hbk (by omega) (List.getElem_mem hl)
    have hTeq : (cellAt k cells (a - 1 + 1) b)[UL.rightParentIdx]'hrp = T := by
      simp [T, show a - 1 + 1 = a by omega, hp]
    obtain ⟨pU, hvU, hordU⟩ := hord_r (a - 1) b (by omega) hbk (by omega) lIdx hl
    have hU_can := ((nodeBasicValid_iff UL).mp hULv).1
    have hU_ne := ((nodeBasicValid_iff UL).mp hULv).2.1
    have hU_or : UL.tree = .empty ∨ UL.tree.IsCanonicalSubtree := by
      rcases ((PQTree.isCanonical_iff _).mp hU_can).2 with h | h | hs
      · exact absurd h hU_ne
      · exact Or.inl h
      · exact Or.inr hs
    exact ⟨hULv, hTeq ▸ harcR, hordU ▸ PQTree.represents_realize hU_or hvU⟩
  have hchild_arc_R : ∀ (hb1 : b + 1 < k) (rIdx : ℕ)
      (hr : rIdx < (cellAt k cells a (b + 1)).length),
      let UR := (cellAt k cells a (b + 1))[rIdx]'hr
      UR.leftParentIdx = tIdx →
      NodeBasicValid UR ∧
      NormalizedArc (fun i ↦ UR.leftMap.getD i 0) UR.tree T.tree ∧
      UR.tree.Represents (ord a (b + 1) rIdx) := by
    intro hb1 rIdx hr UR hp
    have hURv := hvp.basic a (b + 1) (by omega) hb1 (by omega) UR (List.getElem_mem hr)
    obtain ⟨hlp, _, _, _, harcL, _, _, _⟩ :=
      hvp.parent_arcs (by omega) hb1 (by omega) (List.getElem_mem hr)
    have hTeq : (cellAt k cells a (b + 1 - 1))[UR.leftParentIdx]'hlp = T := by
      simp [T, show b + 1 - 1 = b by omega, hp]
    obtain ⟨pU, hvU, hordU⟩ := hord_r a (b + 1) (by omega) hb1 (by omega) rIdx hr
    have hU_can := ((nodeBasicValid_iff UR).mp hURv).1
    have hU_ne := ((nodeBasicValid_iff UR).mp hURv).2.1
    have hU_or : UR.tree = .empty ∨ UR.tree.IsCanonicalSubtree := by
      rcases ((PQTree.isCanonical_iff _).mp hU_can).2 with h | h | hs
      · exact absurd h hU_ne
      · exact Or.inl h
      · exact Or.inr hs
    exact ⟨hURv, hTeq ▸ harcL, hordU ▸ PQTree.represents_realize hU_or hvU⟩
  -- For each degree-`≥ 3` P-node `μ = .pNode cs` of `T.tree`, build `pIdx` extending both unique
  -- left/right hitting children via `mergeTwoChains`.
  have hp_node : ∀ cs, (PQTree.pNode cs).IsSubtreeOf T.tree → 3 ≤ cs.length →
      ∃ perm : List ℕ, perm.Perm (List.range cs.length) ∧
        (∀ (ha0 : 0 < a) (lIdx : ℕ) (hl : lIdx < (cellAt k cells (a - 1) b).length),
          let UL := (cellAt k cells (a - 1) b)[lIdx]'hl
          UL.rightParentIdx = tIdx →
          ∀ (c₁ c₂ : ℕ) (hc₁ : c₁ < cs.length) (hc₂ : c₂ < cs.length), c₁ ≠ c₂ →
            ∀ y₁ y₂, y₁ < UL.numLeaves → y₂ < UL.numLeaves →
              UL.rightMap.getD y₁ 0 ∈ (cs[c₁]'hc₁).leavesList →
              UL.rightMap.getD y₂ 0 ∈ (cs[c₂]'hc₂).leavesList →
              (Precedes (ord (a - 1) b lIdx) y₁ y₂ ↔ Precedes perm c₁ c₂)) ∧
        (∀ (hb1 : b + 1 < k) (rIdx : ℕ) (hr : rIdx < (cellAt k cells a (b + 1)).length),
          let UR := (cellAt k cells a (b + 1))[rIdx]'hr
          UR.leftParentIdx = tIdx →
          ∀ (c₁ c₂ : ℕ) (hc₁ : c₁ < cs.length) (hc₂ : c₂ < cs.length), c₁ ≠ c₂ →
            ∀ y₁ y₂, y₁ < UR.numLeaves → y₂ < UR.numLeaves →
              UR.leftMap.getD y₁ 0 ∈ (cs[c₁]'hc₁).leavesList →
              UR.leftMap.getD y₂ 0 ∈ (cs[c₂]'hc₂).leavesList →
              (Precedes (ord a (b + 1) rIdx) y₁ y₂ ↔ Precedes perm c₁ c₂)) := by
    intro cs hsub h3
    have hμ_mem : PQTree.pNode cs ∈ T.tree.pNodes3 :=
      (PQTree.mem_pNodes3_iff T.tree (.pNode cs)).mpr
        ⟨hsub, (PQTree.isPNode3_iff _).mpr ⟨cs, rfl, h3⟩⟩
    have hexL : ∃ ordL : List ℕ, ordL.Nodup ∧ (∀ c ∈ ordL, c < cs.length) ∧
        (∀ c, c ∈ ordL → ∃ (ha0 : 0 < a) (lIdx : ℕ) (hl : lIdx < (cellAt k cells (a - 1) b).length),
          let UL := (cellAt k cells (a - 1) b)[lIdx]'hl
          UL.rightParentIdx = tIdx ∧ HitsTwoChildren (.pNode cs) UL UL.rightMap ∧
          ChildHit (.pNode cs) UL UL.rightMap c) ∧
        (∀ (ha0 : 0 < a) (lIdx : ℕ) (hl : lIdx < (cellAt k cells (a - 1) b).length),
          let UL := (cellAt k cells (a - 1) b)[lIdx]'hl
          UL.rightParentIdx = tIdx → HitsTwoChildren (.pNode cs) UL UL.rightMap →
          (∀ c, c ∈ ordL ↔ ChildHit (.pNode cs) UL UL.rightMap c) ∧
          ∀ (c₁ c₂ : ℕ) (hc₁ : c₁ < cs.length) (hc₂ : c₂ < cs.length), c₁ ≠ c₂ →
            ∀ y₁ y₂, y₁ < UL.numLeaves → y₂ < UL.numLeaves →
              UL.rightMap.getD y₁ 0 ∈ (cs[c₁]'hc₁).leavesList →
              UL.rightMap.getD y₂ 0 ∈ (cs[c₂]'hc₂).leavesList →
              (Precedes ordL c₁ c₂ ↔ Precedes (ord (a - 1) b lIdx) y₁ y₂)) := by
      by_cases h : ∃ (ha0 : 0 < a) (lIdx : ℕ) (hl : lIdx < (cellAt k cells (a - 1) b).length),
          let UL := (cellAt k cells (a - 1) b)[lIdx]'hl
          UL.rightParentIdx = tIdx ∧ HitsTwoChildren (.pNode cs) UL UL.rightMap
      · obtain ⟨ha0, lIdx, hl, hp, hhit⟩ := h
        obtain ⟨hULv, harcL, hrepL⟩ := hchild_arc_L ha0 lIdx hl hp
        obtain ⟨ordL, hnd, hlt, hmem, hprec⟩ :=
          exists_inducedChildOrder hTv hULv harcL hsub h3 hrepL
        refine ⟨ordL, hnd, hlt, fun c hc ↦ ⟨ha0, lIdx, hl, hp, hhit, (hmem c).mp hc⟩,
          fun ha0' lIdx' hl' hp' hhit' ↦ ?_⟩
        have heq_idx : lIdx' = lIdx :=
          hvp.two_fixed_left ha0 hab hbk (by omega) ht hμ_mem hl' hl hp' hp hhit' hhit
        subst heq_idx
        exact ⟨hmem, hprec⟩
      · refine ⟨[], List.nodup_nil, fun _ hc ↦ (by cases hc), fun _ hc ↦ (by cases hc),
          fun ha0 lIdx hl hp hhit ↦ absurd ⟨ha0, lIdx, hl, hp, hhit⟩ h⟩
    have hexR : ∃ ordR : List ℕ, ordR.Nodup ∧ (∀ c ∈ ordR, c < cs.length) ∧
        (∀ c, c ∈ ordR → ∃ (hb1 : b + 1 < k) (rIdx : ℕ)
          (hr : rIdx < (cellAt k cells a (b + 1)).length),
          let UR := (cellAt k cells a (b + 1))[rIdx]'hr
          UR.leftParentIdx = tIdx ∧ HitsTwoChildren (.pNode cs) UR UR.leftMap ∧
          ChildHit (.pNode cs) UR UR.leftMap c) ∧
        (∀ (hb1 : b + 1 < k) (rIdx : ℕ) (hr : rIdx < (cellAt k cells a (b + 1)).length),
          let UR := (cellAt k cells a (b + 1))[rIdx]'hr
          UR.leftParentIdx = tIdx → HitsTwoChildren (.pNode cs) UR UR.leftMap →
          (∀ c, c ∈ ordR ↔ ChildHit (.pNode cs) UR UR.leftMap c) ∧
          ∀ (c₁ c₂ : ℕ) (hc₁ : c₁ < cs.length) (hc₂ : c₂ < cs.length), c₁ ≠ c₂ →
            ∀ y₁ y₂, y₁ < UR.numLeaves → y₂ < UR.numLeaves →
              UR.leftMap.getD y₁ 0 ∈ (cs[c₁]'hc₁).leavesList →
              UR.leftMap.getD y₂ 0 ∈ (cs[c₂]'hc₂).leavesList →
              (Precedes ordR c₁ c₂ ↔ Precedes (ord a (b + 1) rIdx) y₁ y₂)) := by
      by_cases h : ∃ (hb1 : b + 1 < k) (rIdx : ℕ) (hr : rIdx < (cellAt k cells a (b + 1)).length),
          let UR := (cellAt k cells a (b + 1))[rIdx]'hr
          UR.leftParentIdx = tIdx ∧ HitsTwoChildren (.pNode cs) UR UR.leftMap
      · obtain ⟨hb1, rIdx, hr, hp, hhit⟩ := h
        obtain ⟨hURv, harcR, hrepR⟩ := hchild_arc_R hb1 rIdx hr hp
        obtain ⟨ordR, hnd, hlt, hmem, hprec⟩ :=
          exists_inducedChildOrder hTv hURv harcR hsub h3 hrepR
        refine ⟨ordR, hnd, hlt, fun c hc ↦ ⟨hb1, rIdx, hr, hp, hhit, (hmem c).mp hc⟩,
          fun hb1' rIdx' hr' hp' hhit' ↦ ?_⟩
        have heq_idx : rIdx' = rIdx :=
          hvp.two_fixed_right hab hb1 (by omega) ht hμ_mem hr' hr hp' hp hhit' hhit
        subst heq_idx
        exact ⟨hmem, hprec⟩
      · refine ⟨[], List.nodup_nil, fun _ hc ↦ (by cases hc), fun _ hc ↦ (by cases hc),
          fun hb1 rIdx hr hp hhit ↦ absurd ⟨hb1, rIdx, hr, hp, hhit⟩ h⟩
    obtain ⟨ordL, hL_nd, hL_lt, hL_ex, hL_spec⟩ := hexL
    obtain ⟨ordR, hR_nd, hR_lt, hR_ex, hR_spec⟩ := hexR
    -- Agreement of `ordL` and `ordR` on shared children via level `d + 2` node `W`!
    have hagreeLR : ∀ c₁ ∈ ordL, ∀ c₂ ∈ ordL, c₁ ∈ ordR → c₂ ∈ ordR →
        (Precedes ordL c₁ c₂ ↔ Precedes ordR c₁ c₂) := by
      intro c₁ hc₁L c₂ hc₂L hc₁R hc₂R
      by_cases hce : c₁ = c₂
      · subst hce
        exact ⟨fun h ↦ absurd rfl (h.ne hL_nd), fun h ↦ absurd rfl (h.ne hR_nd)⟩
      · obtain ⟨ha0, lIdx, hl, hpL, hhitL, hc₁_L⟩ := hL_ex c₁ hc₁L
        obtain ⟨hb1, rIdx, hr, hpR, hhitR, hc₁_R⟩ := hR_ex c₁ hc₁R
        have hc₂_L : ChildHit (.pNode cs) ((cellAt k cells (a - 1) b)[lIdx]'hl)
            ((cellAt k cells (a - 1) b)[lIdx]'hl).rightMap c₂ :=
          ((hL_spec ha0 lIdx hl hpL hhitL).1 c₂).mp hc₂L
        have hc₂_R : ChildHit (.pNode cs) ((cellAt k cells a (b + 1))[rIdx]'hr)
            ((cellAt k cells a (b + 1))[rIdx]'hr).leftMap c₂ :=
          ((hR_spec hb1 rIdx hr hpR hhitR).1 c₂).mp hc₂R
        have ha_eq : a - 1 + 1 = a := by omega
        have hb_eq : b + 1 - 1 = b := by omega
        have ht' : tIdx < (cellAt k cells (a - 1 + 1) (b + 1 - 1)).length := by
          simpa [ha_eq, hb_eq] using ht
        have hμ' : PQTree.pNode cs ∈
            ((cellAt k cells (a - 1 + 1) (b + 1 - 1))[tIdx]'ht').tree.pNodes3 := by
          simpa [ha_eq, hb_eq] using hμ_mem
        have hl' : lIdx < (cellAt k cells (a - 1) (b + 1 - 1)).length := by
          simpa [hb_eq] using hl
        have hr' : rIdx < (cellAt k cells (a - 1 + 1) (b + 1)).length := by
          simpa [ha_eq] using hr
        obtain ⟨W, hW_mem, _, hW_μ, hW_lp, hW_rp, hW_cov⟩ :=
          hvp.level2_complete (a - 1) (b + 1) (by omega) hb1 (by omega) tIdx ht'
            (.pNode cs) hμ' lIdx hl' rIdx hr'
            (by simpa [hb_eq] using hpL) (by simpa [ha_eq] using hpR)
            (by simpa [hb_eq] using hhitL) (by simpa [ha_eq] using hhitR)
            ⟨c₁, c₂, hce, by simpa [hb_eq] using hc₁_L, by simpa [ha_eq] using hc₁_R,
              by simpa [hb_eq] using hc₂_L, by simpa [ha_eq] using hc₂_R⟩
        obtain ⟨idx₁, hidx₁, hmc₁⟩ :=
          hW_cov c₁ (by simpa [hb_eq] using hc₁_L) (by simpa [ha_eq] using hc₁_R)
        obtain ⟨idx₂, hidx₂, hmc₂⟩ :=
          hW_cov c₂ (by simpa [hb_eq] using hc₂_L) (by simpa [ha_eq] using hc₂_R)
        obtain ⟨wIdx, hwIdx, hW_get⟩ := List.mem_iff_getElem.mp hW_mem
        obtain ⟨_, _, hlpW, hrpW, _, _, _, _, _, _, _, _, hidxW, _⟩ :=
          hvp.level2_node (a - 1) (b + 1) (by omega) hb1 (by omega) W hW_mem
        obtain ⟨hL1_lt, hR1_lt, hc1_w, hL1_m, hR1_m⟩ := hidxW idx₁ hidx₁
        obtain ⟨hL2_lt, hR2_lt, hc2_w, hL2_m, hR2_m⟩ := hidxW idx₂ hidx₂
        have hUL_eq : (cellAt k cells (a - 1) (b + 1 - 1))[W.leftParentIdx]'hlpW =
            (cellAt k cells (a - 1) b)[lIdx]'hl := by simp [hb_eq, hW_lp]
        have hUR_eq : (cellAt k cells (a - 1 + 1) (b + 1))[W.rightParentIdx]'hrpW =
            (cellAt k cells a (b + 1))[rIdx]'hr := by simp [ha_eq, hW_rp]
        have hL1_lt' : W.leftMap.getD idx₁ 0 < ((cellAt k cells (a - 1) b)[lIdx]'hl).numLeaves :=
          hUL_eq ▸ hL1_lt
        have hL2_lt' : W.leftMap.getD idx₂ 0 < ((cellAt k cells (a - 1) b)[lIdx]'hl).numLeaves :=
          hUL_eq ▸ hL2_lt
        have hR1_lt' : W.rightMap.getD idx₁ 0 < ((cellAt k cells a (b + 1))[rIdx]'hr).numLeaves :=
          hUR_eq ▸ hR1_lt
        have hR2_lt' : W.rightMap.getD idx₂ 0 < ((cellAt k cells a (b + 1))[rIdx]'hr).numLeaves :=
          hUR_eq ▸ hR2_lt
        have hc₁_lt : c₁ < cs.length := hL_lt c₁ hc₁L
        have hc₂_lt : c₂ < cs.length := hL_lt c₂ hc₂L
        have hL1_m' : ((cellAt k cells (a - 1) b)[lIdx]'hl).rightMap.getD
            (W.leftMap.getD idx₁ 0) 0 ∈ (cs[c₁]'hc₁_lt).leavesList := by
          have h1 := hL1_m; simp only [hUL_eq, hW_μ, hmc₁, PQTree.children_pNode] at h1; exact h1
        have hL2_m' : ((cellAt k cells (a - 1) b)[lIdx]'hl).rightMap.getD
            (W.leftMap.getD idx₂ 0) 0 ∈ (cs[c₂]'hc₂_lt).leavesList := by
          have h1 := hL2_m; simp only [hUL_eq, hW_μ, hmc₂, PQTree.children_pNode] at h1; exact h1
        have hR1_m' : ((cellAt k cells a (b + 1))[rIdx]'hr).leftMap.getD
            (W.rightMap.getD idx₁ 0) 0 ∈ (cs[c₁]'hc₁_lt).leavesList := by
          have h1 := hR1_m; simp only [hUR_eq, hW_μ, hmc₁, PQTree.children_pNode] at h1; exact h1
        have hR2_m' : ((cellAt k cells a (b + 1))[rIdx]'hr).leftMap.getD
            (W.rightMap.getD idx₂ 0) 0 ∈ (cs[c₂]'hc₂_lt).leavesList := by
          have h1 := hR2_m; simp only [hUR_eq, hW_μ, hmc₂, PQTree.children_pNode] at h1; exact h1
        have hW_ag := hord_a (a - 1) (b + 1) (by omega) hb1 (by omega) wIdx hwIdx
          idx₁ idx₂ (hW_get.symm ▸ hidx₁) (hW_get.symm ▸ hidx₂)
        simp only [hW_get, hb_eq, ha_eq, hW_lp, hW_rp] at hW_ag
        rw [(hL_spec ha0 lIdx hl hpL hhitL).2 c₁ c₂ hc₁_lt hc₂_lt hce _ _ hL1_lt' hL2_lt'
            hL1_m' hL2_m',
          (hR_spec hb1 rIdx hr hpR hhitR).2 c₁ c₂ hc₁_lt hc₂_lt hce _ _ hR1_lt' hR2_lt'
            hR1_m' hR2_m']
        exact hW_ag.1.symm.trans hW_ag.2
    obtain ⟨hperm, hExtL, hExtR⟩ := mergeTwoChains_spec cs.length ordL ordR hL_nd hR_nd
      hL_lt hR_lt hagreeLR
    have hperm_nd : (mergeTwoChains cs.length ordL ordR).Nodup :=
      hperm.nodup_iff.mpr List.nodup_range
    refine ⟨mergeTwoChains cs.length ordL ordR, hperm, ?_, ?_⟩
    · intro ha0 lIdx hl UL hp c₁ c₂ hc₁ hc₂ hne y₁ y₂ hy₁ hy₂ hm₁ hm₂
      have hhit : HitsTwoChildren (.pNode cs) UL UL.rightMap :=
        (hitsTwoChildren_iff _ _ _).mpr ⟨c₁, c₂, hne,
          (childHit_iff _ _ _ _).mpr ⟨by simpa using hc₁, y₁, hy₁, by simpa using hm₁⟩,
          (childHit_iff _ _ _ _).mpr ⟨by simpa using hc₂, y₂, hy₂, by simpa using hm₂⟩⟩
      have hsp := (hL_spec ha0 lIdx hl hp hhit).2
      have h1 := hsp c₁ c₂ hc₁ hc₂ hne y₁ y₂ hy₁ hy₂ hm₁ hm₂
      have h2 := hsp c₂ c₁ hc₂ hc₁ hne.symm y₂ y₁ hy₂ hy₁ hm₂ hm₁
      obtain ⟨hULv, _, hrepL⟩ := hchild_arc_L ha0 lIdx hl hp
      have hUL_nd := ((PQTree.isCanonical_iff _).mp ((nodeBasicValid_iff UL).mp hULv).1).1
      have hordL_nd : (ord (a - 1) b lIdx).Nodup := hrepL.perm_leavesList.nodup_iff.mpr hUL_nd
      have hy_ne : y₁ ≠ y₂ := fun heq ↦ by
        subst heq
        have hcs_nd := hsub.nodup hT_nd
        rw [PQTree.leavesList_pNode] at hcs_nd
        exact disjoint_getElem_leavesList hcs_nd hc₁ hc₂ hne hm₁ hm₂
      have hUL_perm := ((nodeBasicValid_iff UL).mp hULv).2.2
      have hy₁_m : y₁ ∈ ord (a - 1) b lIdx :=
        hrepL.perm_leavesList.symm.subset (hUL_perm.symm.subset (List.mem_range.mpr hy₁))
      have hy₂_m : y₂ ∈ ord (a - 1) b lIdx :=
        hrepL.perm_leavesList.symm.subset (hUL_perm.symm.subset (List.mem_range.mpr hy₂))
      constructor
      · intro hpr; exact hExtL c₁ c₂ (h1.mpr hpr)
      · intro hpr
        rcases precedes_or_precedes_of_ne hy₁_m hy₂_m hy_ne with h | h
        · exact h
        · exact absurd (hExtL c₂ c₁ (h2.mpr h)) (hpr.not_symm hperm_nd)
    · intro hb1 rIdx hr UR hp c₁ c₂ hc₁ hc₂ hne y₁ y₂ hy₁ hy₂ hm₁ hm₂
      have hhit : HitsTwoChildren (.pNode cs) UR UR.leftMap :=
        (hitsTwoChildren_iff _ _ _).mpr ⟨c₁, c₂, hne,
          (childHit_iff _ _ _ _).mpr ⟨by simpa using hc₁, y₁, hy₁, by simpa using hm₁⟩,
          (childHit_iff _ _ _ _).mpr ⟨by simpa using hc₂, y₂, hy₂, by simpa using hm₂⟩⟩
      have hsp := (hR_spec hb1 rIdx hr hp hhit).2
      have h1 := hsp c₁ c₂ hc₁ hc₂ hne y₁ y₂ hy₁ hy₂ hm₁ hm₂
      have h2 := hsp c₂ c₁ hc₂ hc₁ hne.symm y₂ y₁ hy₂ hy₁ hm₂ hm₁
      obtain ⟨hURv, _, hrepR⟩ := hchild_arc_R hb1 rIdx hr hp
      have hUR_nd := ((PQTree.isCanonical_iff _).mp ((nodeBasicValid_iff UR).mp hURv).1).1
      have hordR_nd : (ord a (b + 1) rIdx).Nodup := hrepR.perm_leavesList.nodup_iff.mpr hUR_nd
      have hy_ne : y₁ ≠ y₂ := fun heq ↦ by
        subst heq
        have hcs_nd := hsub.nodup hT_nd
        rw [PQTree.leavesList_pNode] at hcs_nd
        exact disjoint_getElem_leavesList hcs_nd hc₁ hc₂ hne hm₁ hm₂
      have hUR_perm := ((nodeBasicValid_iff UR).mp hURv).2.2
      have hy₁_m : y₁ ∈ ord a (b + 1) rIdx :=
        hrepR.perm_leavesList.symm.subset (hUR_perm.symm.subset (List.mem_range.mpr hy₁))
      have hy₂_m : y₂ ∈ ord a (b + 1) rIdx :=
        hrepR.perm_leavesList.symm.subset (hUR_perm.symm.subset (List.mem_range.mpr hy₂))
      constructor
      · intro hpr; exact hExtR c₁ c₂ (h1.mpr hpr)
      · intro hpr
        rcases precedes_or_precedes_of_ne hy₁_m hy₂_m hy_ne with h | h
        · exact h
        · exact absurd (hExtR c₂ c₁ (h2.mpr h)) (hpr.not_symm hperm_nd)
  -- Assemble `pIdxT : PQTree ℕ → List ℕ` across all degree-`≥ 3` P-nodes of `T.tree`.
  let pIdxT : PQTree ℕ → List ℕ := fun μ ↦
    match μ with
    | .pNode cs =>
      if h : (PQTree.pNode cs).IsSubtreeOf T.tree ∧ 3 ≤ cs.length then
        (hp_node cs h.1 h.2).choose
      else List.range cs.length
    | _ => []
  have hvT : ValidPIdx T.tree pIdxT := by
    rw [validPIdx_iff]
    intro cs hsub h3
    dsimp only [pIdxT]
    rw [dite_eq_left ⟨hsub, h3⟩]
    exact (hp_node cs hsub h3).choose_spec.1
  have hT_real_nd : (T.tree.realize (flipAt a b tIdx) pIdxT).Nodup :=
    (PQTree.represents_realize hT_cs_or hvT).perm_leavesList.nodup_iff.mpr hT_nd
  -- Unified verification of child-parent `Precedes` agreement for both left and right children.
  have hagree_gen : ∀ (ca cb : ℕ) (isLeft : Bool),
      ((isLeft = true ∧ b + 1 < k ∧ ca = a ∧ cb = b + 1) ∨
       (isLeft = false ∧ 0 < a ∧ ca = a - 1 ∧ cb = b)) →
      ∀ (uIdx : ℕ) (hu : uIdx < (cellAt k cells ca cb).length),
        let U := (cellAt k cells ca cb)[uIdx]'hu
        let uMap := if isLeft then U.leftMap else U.rightMap
        (if isLeft then U.leftParentIdx else U.rightParentIdx) = tIdx →
        ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
          (Precedes (ord ca cb uIdx) y₁ y₂ ↔
            Precedes (T.tree.realize (flipAt a b tIdx) pIdxT)
              (uMap.getD y₁ 0) (uMap.getD y₂ 0)) := by
    intro ca cb isLeft hdir uIdx hu U uMap hp y₁ y₂ hy₁ hy₂
    have hcab : ca ≤ cb ∧ cb < k ∧ d + 1 ≤ cb - ca := by
      rcases hdir with ⟨_, hb1, rfl, rfl⟩ | ⟨_, ha0, rfl, rfl⟩ <;> omega
    obtain ⟨hUv, harc, hrepU⟩ : NodeBasicValid U ∧
        NormalizedArc (fun i ↦ uMap.getD i 0) U.tree T.tree ∧
        U.tree.Represents (ord ca cb uIdx) := by
      rcases hdir with ⟨rfl, hb1, rfl, rfl⟩ | ⟨rfl, ha0, rfl, rfl⟩
      · simpa only [uMap, ↓reduceIte] using hchild_arc_R hb1 uIdx hu hp
      · simpa only [uMap, Bool.false_eq_true, ↓reduceIte] using hchild_arc_L ha0 uIdx hu hp
    obtain ⟨pIdxU, hvU, hordU_eq⟩ := hord_r ca cb hcab.1 hcab.2.1 hcab.2.2 uIdx hu
    obtain ⟨hU_can, hU_ne, hU_perm⟩ := (nodeBasicValid_iff U).mp hUv
    have hU_nd := ((PQTree.isCanonical_iff _).mp hU_can).1
    have hordU_nd : (ord ca cb uIdx).Nodup := hrepU.perm_leavesList.nodup_iff.mpr hU_nd
    by_cases hy_eq : y₁ = y₂
    · subst hy_eq
      exact ⟨fun h ↦ absurd rfl (h.ne hordU_nd), fun h ↦ absurd rfl (h.ne hT_real_nd)⟩
    · have harc' := (normalizedArc_iff _ _ _).mp harc
      have hy₁_m : y₁ ∈ U.tree.leavesList := hU_perm.symm.subset (List.mem_range.mpr hy₁)
      have hy₂_m : y₂ ∈ U.tree.leavesList := hU_perm.symm.subset (List.mem_range.mpr hy₂)
      have hf_ne : uMap.getD y₁ 0 ≠ uMap.getD y₂ 0 := fun heq ↦
        hy_eq (harc'.2.2.2.2.1 y₁ hy₁_m y₂ hy₂_m heq)
      have hf₁_m : uMap.getD y₁ 0 ∈ T.tree.leavesList := harc'.2.2.2.2.2.1 y₁ hy₁_m
      have hf₂_m : uMap.getD y₂ 0 ∈ T.tree.leavesList := harc'.2.2.2.2.2.1 y₂ hy₂_m
      have hT_cs : T.tree.IsCanonicalSubtree := by
        rcases hT_cs_or with h | hs
        · rw [h, PQTree.leavesList_empty] at hf₁_m; cases hf₁_m
        · exact hs
      have hU_cs : U.tree.IsCanonicalSubtree := by
        rcases ((PQTree.isCanonical_iff _).mp hU_can).2 with h | h | hs
        · exact absurd h hU_ne
        · rw [h, PQTree.leavesList_empty] at hy₁_m; cases hy₁_m
        · exact hs
      obtain ⟨w, hw_sub, hw_sp⟩ :=
        exists_splitNode_of_mem_leavesList hT_nd hT_cs hf₁_m hf₂_m hf_ne
      by_cases hw_bin : w.IsBinaryNode
      · -- Binary split node: synchronize via `extractTwoColorM_complete` +
        -- `NormalizedArc.binaryNode_single_pair_suffices`!
        obtain ⟨z₁, z₂, hz₁, hz₂, i₁, i₂, hi₁, hi₂, hi_ne, hm₁, hm₂,
          v, hv_sub, hv_bin, j₁, j₂, hj₁, hj₂, hj_ne, hmz₁, hmz₂, hsync⟩ :=
          hflip a b hab hbk tIdx ht w hw_sub hw_bin ca cb isLeft hdir uIdx hu hp
            ⟨y₁, y₂, hy₁, hy₂, hw_sp⟩
        have hprT := precedes_realize_iff_binary hT_nd hT_cs hw_sub hw_bin hvT hi₁ hi₂ hi_ne
          hm₁ hm₂ (flip := flipAt a b tIdx)
        have hprU := precedes_realize_iff_binary hU_nd hU_cs hv_sub hv_bin hvU hj₁ hj₂ hj_ne
          hmz₁ hmz₂ (flip := flipAt ca cb uIdx)
        rw [← hordU_eq] at hprU
        have hagree₀ : Precedes (ord ca cb uIdx) z₁ z₂ ↔
            Precedes (T.tree.realize (flipAt a b tIdx) pIdxT) (uMap.getD z₁ 0) (uMap.getD z₂ 0) :=
          hprU.trans ((by rw [hsync] : _ ↔ _).trans hprT.symm)
        have hz₁_m : z₁ ∈ U.tree.leavesList := hU_perm.symm.subset (List.mem_range.mpr hz₁)
        have hz₂_m : z₂ ∈ U.tree.leavesList := hU_perm.symm.subset (List.mem_range.mpr hz₂)
        have hsp₀ : IsSplitNode w (uMap.getD z₁ 0) (uMap.getD z₂ 0) :=
          (isSplitNode_iff _ _ _).mpr ⟨i₁, i₂, hi₁, hi₂, hi_ne, hm₁, hm₂⟩
        exact harc.binaryNode_single_pair_suffices hw_sub hw_bin hrepU hvT
          hz₁_m hz₂_m hsp₀ hagree₀ hy₁_m hy₂_m hw_sp
      · -- Degree-`≥ 3` P-node: synchronize via `hp_node` (`mergeTwoChains`)!
        have hw_cs : w.IsCanonicalSubtree := hw_sub.isCanonicalSubtree hT_cs
        obtain ⟨i₁, i₂, hi₁, hi₂, hi_ne, hm₁, hm₂⟩ := (isSplitNode_iff _ _ _).mp hw_sp
        cases w with
        | null => exact absurd hw_cs PQTree.not_isCanonicalSubtree_null
        | empty => exact absurd hw_cs PQTree.not_isCanonicalSubtree_empty
        | leaf _ => simp at hi₁
        | qNode cs =>
          rw [PQTree.isCanonicalSubtree_qNode] at hw_cs
          exact absurd ((PQTree.isBinaryNode_iff _).mpr ⟨cs, Or.inl ⟨rfl, hw_cs.1⟩⟩) hw_bin
        | pNode cs =>
          rw [PQTree.isCanonicalSubtree_pNode] at hw_cs
          have h3 : 3 ≤ cs.length := by
            by_contra hlt
            have h2 : cs.length = 2 := by omega
            exact hw_bin ((PQTree.isBinaryNode_iff _).mpr ⟨cs, Or.inr ⟨rfl, h2⟩⟩)
          simp only [PQTree.children_pNode] at hi₁ hi₂ hm₁ hm₂
          rw [precedes_realize_iff_pNode3 hT_nd hT_cs hw_sub h3 hvT hi₁ hi₂ hi_ne hm₁ hm₂]
          dsimp only [pIdxT]
          rw [dite_eq_left ⟨hw_sub, h3⟩]
          rcases hdir with ⟨rfl, hb1, rfl, rfl⟩ | ⟨rfl, ha0, rfl, rfl⟩
          · exact (hp_node cs hw_sub h3).choose_spec.2.2 hb1 uIdx hu hp i₁ i₂ hi₁ hi₂ hi_ne
              y₁ y₂ hy₁ hy₂ (by simpa [uMap] using hm₁) (by simpa [uMap] using hm₂)
          · exact (hp_node cs hw_sub h3).choose_spec.2.1 ha0 uIdx hu hp i₁ i₂ hi₁ hi₂ hi_ne
              y₁ y₂ hy₁ hy₂ (by simpa [uMap] using hm₁) (by simpa [uMap] using hm₂)
  refine ⟨pIdxT, hvT, fun hb1 uIdx hu hp y₁ y₂ hy₁ hy₂ ↦ ?_,
    fun ha0 uIdx hu hp y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · simpa only [↓reduceIte] using
      hagree_gen a (b + 1) true (Or.inl ⟨rfl, hb1, rfl, rfl⟩) uIdx hu hp y₁ y₂ hy₁ hy₂
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      hagree_gen (a - 1) b false (Or.inr ⟨rfl, ha0, rfl, rfl⟩) uIdx hu hp y₁ y₂ hy₁ hy₂

/-- **Completeness of `solveAlternatingSimPQ`**: if `solveAlternatingSimPQ S` returns `true` on an
alternating-path instance `S`, then `S.IsYes`. -/
theorem solveAlternatingSimPQ_complete (S : SimPQInstance) (hAlt : S.IsAlternatingPath)
    (hret : (solveAlternatingSimPQ S).ret = true) : S.IsYes := by
  classical
  rw [solveAlternatingSimPQ_eq] at hret
  have hbind_r : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).ret = (f m.ret).ret := fun _ _ ↦ rfl
  rw [hbind_r] at hret
  cases hpyr : (buildPyramidM S).ret with
  | none =>
    rw [hpyr] at hret; simp at hret
  | some pyr =>
    rw [hpyr] at hret
    dsimp only at hret
    rw [hbind_r] at hret
    have hsat : SignedGraphSatisfiable (extractTwoColorM pyr).ret.1 (extractTwoColorM pyr).ret.2 :=
      (solveTwoColoringM_ret_iff _ _).mp hret
    have hv := buildPyramidM_valid S hAlt pyr hpyr
    rcases (pyramidValid_iff S pyr).mp hv with ⟨h0, ha0, _, _⟩ | ⟨hk, hvp⟩
    · rw [SimPQInstance.isYes_iff]
      exact ⟨fun u ↦ Fin.elim0 (h0 ▸ u), fun u ↦ Fin.elim0 (h0 ▸ u),
        fun a ha ↦ by rw [ha0] at ha; cases ha⟩
    · set k := pyr.numSinks
      set cells := pyr.cells
      obtain ⟨flipAt, hflip⟩ := extractTwoColorM_complete (k := k) rfl hvp hsat
      -- Decreasing induction on diagonal `minD = k - t` for `t = 0, ..., k`.
      have htop : ∀ t, t ≤ k → TopDownInv k cells flipAt (k - t) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨fun _ _ _ ↦ [], fun a b _ hbk hd ↦ by omega,
            fun ca cb _ hcbk hd ↦ by omega⟩
        | succ t ih =>
          intro htk
          have hprev := ih (by omega)
          have hsub_eq : k - t = (k - (t + 1)) + 1 := by omega
          rw [hsub_eq] at hprev
          obtain ⟨ord, hord_r, hord_a⟩ := hprev
          set d := k - (t + 1)
          have hstep : ∀ a b, a ≤ b → b < k → b - a = d →
              ∀ (tIdx : ℕ) (ht : tIdx < (cellAt k cells a b).length),
                ∃ pIdxT, ValidPIdx ((cellAt k cells a b)[tIdx]'ht).tree pIdxT ∧
                  (∀ (hb1 : b + 1 < k) (uIdx : ℕ)
                      (hu : uIdx < (cellAt k cells a (b + 1)).length),
                    let U := (cellAt k cells a (b + 1))[uIdx]'hu
                    U.leftParentIdx = tIdx →
                    ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
                      (Precedes (ord a (b + 1) uIdx) y₁ y₂ ↔
                        Precedes (((cellAt k cells a b)[tIdx]'ht).tree.realize
                            (flipAt a b tIdx) pIdxT)
                          (U.leftMap.getD y₁ 0) (U.leftMap.getD y₂ 0))) ∧
                  (∀ (ha0 : 0 < a) (uIdx : ℕ) (hu : uIdx < (cellAt k cells (a - 1) b).length),
                    let U := (cellAt k cells (a - 1) b)[uIdx]'hu
                    U.rightParentIdx = tIdx →
                    ∀ y₁ y₂, y₁ < U.numLeaves → y₂ < U.numLeaves →
                      (Precedes (ord (a - 1) b uIdx) y₁ y₂ ↔
                        Precedes (((cellAt k cells a b)[tIdx]'ht).tree.realize
                            (flipAt a b tIdx) pIdxT)
                          (U.rightMap.getD y₁ 0) (U.rightMap.getD y₂ 0))) :=
            fun a b hab hbk hba tIdx ht ↦
              topDown_step_node hvp hflip hord_r hord_a hab hbk hba ht
          let ord' : ℕ → ℕ → ℕ → List ℕ := fun a b idx ↦
            if h : a ≤ b ∧ b < k ∧ b - a = d ∧ idx < (cellAt k cells a b).length then
              ((cellAt k cells a b)[idx]'h.2.2.2).tree.realize (flipAt a b idx)
                (hstep a b h.1 h.2.1 h.2.2.1 idx h.2.2.2).choose
            else ord a b idx
          refine ⟨ord', fun a b hab hbk hba idx hi ↦ ?_,
            fun ca cb hcab hcbk hba uIdx hu y₁ y₂ hy₁ hy₂ ↦ ?_⟩
          · by_cases heq : b - a = d
            · have hcond : a ≤ b ∧ b < k ∧ b - a = d ∧ idx < (cellAt k cells a b).length :=
                ⟨hab, hbk, heq, hi⟩
              refine ⟨(hstep a b hab hbk heq idx hi).choose,
                (hstep a b hab hbk heq idx hi).choose_spec.1, ?_⟩
              dsimp only [ord']
              rw [dite_eq_left hcond]
            · have hgt : d + 1 ≤ b - a := by omega
              have hnot : ¬ (a ≤ b ∧ b < k ∧ b - a = d ∧ idx < (cellAt k cells a b).length) :=
                fun h ↦ heq h.2.2.1
              obtain ⟨pIdx, hvP, hord_eq⟩ := hord_r a b hab hbk hgt idx hi
              refine ⟨pIdx, hvP, ?_⟩
              dsimp only [ord']
              rw [dite_eq_right hnot]
              exact hord_eq
          · set U := (cellAt k cells ca cb)[uIdx]'hu
            have hnotU : ¬ (ca ≤ cb ∧ cb < k ∧ cb - ca = d ∧
                uIdx < (cellAt k cells ca cb).length) := fun h ↦ by omega
            have hord'_U : ord' ca cb uIdx = ord ca cb uIdx := by
              dsimp only [ord']; exact dite_eq_right hnotU
            rw [hord'_U]
            by_cases heq : cb - ca = d + 1
            · obtain ⟨hlp, hrp, _, _, _, _, _, _⟩ :=
                hvp.parent_arcs hcab hcbk (by omega) (List.getElem_mem hu)
              have hcondL : ca ≤ cb - 1 ∧ cb - 1 < k ∧ (cb - 1) - ca = d ∧
                  U.leftParentIdx < (cellAt k cells ca (cb - 1)).length :=
                ⟨by omega, by omega, by omega, hlp⟩
              have hcondR : ca + 1 ≤ cb ∧ cb < k ∧ cb - (ca + 1) = d ∧
                  U.rightParentIdx < (cellAt k cells (ca + 1) cb).length :=
                ⟨by omega, hcbk, by omega, hrp⟩
              have hord'_L : ord' ca (cb - 1) U.leftParentIdx =
                  ((cellAt k cells ca (cb - 1))[U.leftParentIdx]'hlp).tree.realize
                    (flipAt ca (cb - 1) U.leftParentIdx)
                    (hstep ca (cb - 1) hcondL.1 hcondL.2.1 hcondL.2.2.1
                      U.leftParentIdx hlp).choose := by
                dsimp only [ord']; exact dite_eq_left hcondL
              have hord'_R : ord' (ca + 1) cb U.rightParentIdx =
                  ((cellAt k cells (ca + 1) cb)[U.rightParentIdx]'hrp).tree.realize
                    (flipAt (ca + 1) cb U.rightParentIdx)
                    (hstep (ca + 1) cb hcondR.1 hcondR.2.1 hcondR.2.2.1
                      U.rightParentIdx hrp).choose := by
                dsimp only [ord']; exact dite_eq_left hcondR
              rw [hord'_L, hord'_R]
              have hcb_eq : cb - 1 + 1 = cb := by omega
              have hca_eq : ca + 1 - 1 = ca := by omega
              refine ⟨?_, ?_⟩
              · have hspL := (hstep ca (cb - 1) hcondL.1 hcondL.2.1 hcondL.2.2.1
                  U.leftParentIdx hlp).choose_spec.2.1 (by omega) uIdx (by simpa [hcb_eq] using hu)
                  (by simp [U, hcb_eq]) y₁ y₂
                  (by simpa [hcb_eq] using hy₁) (by simpa [hcb_eq] using hy₂)
                simpa only [hcb_eq] using hspL
              · have hspR := (hstep (ca + 1) cb hcondR.1 hcondR.2.1 hcondR.2.2.1
                  U.rightParentIdx hrp).choose_spec.2.2 (by omega) uIdx (by simpa [hca_eq] using hu)
                  (by simp [U, hca_eq]) y₁ y₂
                  (by simpa [hca_eq] using hy₁) (by simpa [hca_eq] using hy₂)
                simpa only [hca_eq] using hspR
            · have hnotL : ¬ (ca ≤ cb - 1 ∧ cb - 1 < k ∧ (cb - 1) - ca = d ∧
                  U.leftParentIdx < (cellAt k cells ca (cb - 1)).length) := fun h ↦ by omega
              have hnotR : ¬ (ca + 1 ≤ cb ∧ cb < k ∧ cb - (ca + 1) = d ∧
                  U.rightParentIdx < (cellAt k cells (ca + 1) cb).length) := fun h ↦ by omega
              have hord'_L :
                  ord' ca (cb - 1) U.leftParentIdx = ord ca (cb - 1) U.leftParentIdx := by
                dsimp only [ord']; exact dite_eq_right hnotL
              have hord'_R :
                  ord' (ca + 1) cb U.rightParentIdx = ord (ca + 1) cb U.rightParentIdx := by
                dsimp only [ord']; exact dite_eq_right hnotR
              rw [hord'_L, hord'_R]
              exact hord_a ca cb hcab hcbk (by omega) uIdx hu y₁ y₂ hy₁ hy₂
      have htop0 := htop k (le_refl k)
      rw [Nat.sub_self] at htop0
      obtain ⟨ord, hord_r, hord_a⟩ := htop0
      -- Convert `ord l l 0` (sinks) and `ord l (l + 1) 0` (sources) to `LinearOrder`s.
      have hlift : ∀ (n : ℕ) (l : List ℕ), l.Perm (List.range n) →
          ∃ l₀ : List (Fin n), l₀.Nodup ∧ (∀ x : Fin n, x ∈ l₀) ∧ l = l₀.map Fin.val := by
        intro n l hperm
        have hlt : ∀ a ∈ l, a < n := fun a ha ↦ List.mem_range.mp (hperm.subset ha)
        let l₀ : List (Fin n) := l.pmap (fun a ha ↦ ⟨a, ha⟩) hlt
        have hmap : l₀.map Fin.val = l := by
          dsimp only [l₀]
          rw [List.map_pmap]
          simp
        have hnd : l₀.Nodup := by
          have hl_nd : l.Nodup := hperm.nodup_iff.mpr List.nodup_range
          rw [← hmap] at hl_nd
          exact List.Nodup.of_map Fin.val hl_nd
        have hcov : ∀ x : Fin n, x ∈ l₀ := fun x ↦ by
          have hx : x.1 ∈ l := hperm.symm.subset (List.mem_range.mpr x.2)
          rw [← hmap, List.mem_map] at hx
          obtain ⟨y, hy, hyeq⟩ := hx
          exact (Fin.ext hyeq) ▸ hy
        exact ⟨l₀, hnd, hcov, hmap.symm⟩
      have hnode_ord : ∀ u : Fin S.numNodes,
          ∃ σu : LinearOrder (Fin (S.leafBound u)),
            (S.tree u).Satisfies σu ∧
            (∀ (hu : u.1 < k), (linearOrderToList σu).map Fin.val = ord u.1 u.1 0) ∧
            (∀ (hu : k ≤ u.1),
              (linearOrderToList σu).map Fin.val = ord (u.1 - k) (u.1 - k + 1) 0) := by
        intro u
        by_cases huk : u.1 < k
        · obtain ⟨N, hcN, hN_n, hN_tree⟩ := hvp.level0 u.1 huk
          have h0_lt : 0 < (cellAt k cells u.1 u.1).length := by rw [hcN]; simp
          obtain ⟨pIdx, hvP, hord_eq⟩ := hord_r u.1 u.1 (le_refl _) huk (by omega) 0 h0_lt
          have hNv := hvp.basic u.1 u.1 (le_refl _) huk (by omega) N (by rw [hcN]; simp)
          have hget : (cellAt k cells u.1 u.1)[0]'h0_lt = N := by simp [k, hcN]
          rw [hget] at hvP hord_eq
          have hN_or : N.tree = .empty ∨ N.tree.IsCanonicalSubtree := by
            rcases ((PQTree.isCanonical_iff _).mp ((nodeBasicValid_iff N).mp hNv).1).2 with
              h | h | hs
            · exact absurd h ((nodeBasicValid_iff N).mp hNv).2.1
            · exact Or.inl h
            · exact Or.inr hs
          have hrep : N.tree.Represents (ord u.1 u.1 0) :=
            hord_eq ▸ PQTree.represents_realize hN_or hvP
          have hu_eq : (⟨u.1, by omega⟩ : Fin S.numNodes) = u := Fin.ext rfl
          have hlb : S.leafBound u = N.numLeaves := by rw [← hu_eq, ← hN_n]
          have hperm : (ord u.1 u.1 0).Perm (List.range (S.leafBound u)) := by
            rw [hlb]
            exact hrep.perm_leavesList.trans ((nodeBasicValid_iff N).mp hNv).2.2
          obtain ⟨l₀, hnd, hcov, hmap⟩ := hlift (S.leafBound u) (ord u.1 u.1 0) hperm
          let σu := listToLinearOrder l₀ hcov
          have hlist : linearOrderToList σu = l₀ := linearOrderToList_listToLinearOrder l₀ hnd hcov
          have hsat_u : (S.tree u).Satisfies σu := by
            rw [PQTree.satisfies_iff]
            have hwf := S.tree_wf u
            have hcan_wf : (S.tree u).canonicalize.WellFormed :=
              (PQTree.canonicalize_isCanonical hwf).wellFormed
            have hrep_map : ((S.tree u).canonicalize.map Fin.val).Represents (l₀.map Fin.val) := by
              rw [← hmap, ← hu_eq, ← hN_tree]; exact hrep
            obtain ⟨l₁, hl₁_rep, hl₁_map⟩ :=
              (PQTree.map_represents_iff_of_inj Fin.val_injective hcan_wf _).mp hrep_map
            have hl₁_eq : l₁ = l₀ := List.map_injective_iff.mpr Fin.val_injective hl₁_map.symm
            rw [hl₁_eq] at hl₁_rep
            have hrep_T : (S.tree u).Represents l₀ :=
              (PQTree.canonicalize_represents_iff hwf l₀).mp hl₁_rep
            have hne_null : S.tree u ≠ .null := fun hn ↦ by
              rw [hn] at hrep_T; cases hrep_T
            have hres_eq : restrictOrderToList σu (S.tree u).leaves = l₀ := by
              rw [S.tree_leaves u hne_null]
              exact (eq_of_pairwise_lt_of_mem_iff σu
                (pairwise_lt_restrictOrderToList σu Finset.univ)
                (pairwise_lt_linearOrderToList σu)
                fun x ↦ by simp [mem_restrictOrderToList, mem_linearOrderToList]).trans hlist
            rw [hres_eq]; exact hrep_T
          exact ⟨σu, hsat_u, fun _ ↦ by rw [hlist, ← hmap], fun hge ↦ by omega⟩
        · have hl_lt : u.1 - k + 1 < k := by have := u.2; omega
          have h1_le : 1 ≤ k - 1 := by omega
          obtain ⟨N, hcN, hN_n, _, _, _, _, _, _, _, hN_rep⟩ := hvp.level1 (u.1 - k) hl_lt h1_le
          have h0_lt : 0 < (cellAt k cells (u.1 - k) (u.1 - k + 1)).length := by rw [hcN]; simp
          obtain ⟨pIdx, hvP, hord_eq⟩ :=
            hord_r (u.1 - k) (u.1 - k + 1) (by omega) hl_lt (by omega) 0 h0_lt
          have hNv := hvp.basic (u.1 - k) (u.1 - k + 1) (by omega) hl_lt (by omega) N
            (by rw [hcN]; simp)
          have hget : (cellAt k cells (u.1 - k) (u.1 - k + 1))[0]'h0_lt = N := by simp [k, hcN]
          rw [hget] at hvP hord_eq
          have hN_or : N.tree = .empty ∨ N.tree.IsCanonicalSubtree := by
            rcases ((PQTree.isCanonical_iff _).mp ((nodeBasicValid_iff N).mp hNv).1).2 with
              h | h | hs
            · exact absurd h ((nodeBasicValid_iff N).mp hNv).2.1
            · exact Or.inl h
            · exact Or.inr hs
          have hrep : N.tree.Represents (ord (u.1 - k) (u.1 - k + 1) 0) :=
            hord_eq ▸ PQTree.represents_realize hN_or hvP
          have hu_eq : (⟨k + (u.1 - k), by omega⟩ : Fin S.numNodes) = u :=
            Fin.ext (by dsimp; omega)
          have hlb : S.leafBound u = N.numLeaves := by rw [← hu_eq, ← hN_n]
          have hperm : (ord (u.1 - k) (u.1 - k + 1) 0).Perm (List.range (S.leafBound u)) := by
            rw [hlb]
            exact hrep.perm_leavesList.trans ((nodeBasicValid_iff N).mp hNv).2.2
          obtain ⟨l₀, hnd, hcov, hmap⟩ :=
            hlift (S.leafBound u) (ord (u.1 - k) (u.1 - k + 1) 0) hperm
          let σu := listToLinearOrder l₀ hcov
          have hlist : linearOrderToList σu = l₀ := linearOrderToList_listToLinearOrder l₀ hnd hcov
          have hsat_u : (S.tree u).Satisfies σu := by
            rw [PQTree.satisfies_iff]
            have hcast_rep : ∀ {u₁ u₂ : Fin S.numNodes} (_ : u₁ = u₂)
                (l : List (Fin (S.leafBound u₂))),
                (∀ l' : List (Fin (S.leafBound u₁)),
                  N.tree.Represents (l'.map Fin.val) → (S.tree u₁).Represents l') →
                N.tree.Represents (l.map Fin.val) → (S.tree u₂).Represents l := by
              rintro u₁ _ rfl l h hl; exact h l hl
            have hrep_T : (S.tree u).Represents l₀ :=
              hcast_rep hu_eq l₀ hN_rep (by rw [← hmap]; exact hrep)
            have hne_null : S.tree u ≠ .null := fun hn ↦ by
              rw [hn] at hrep_T; cases hrep_T
            have hres_eq : restrictOrderToList σu (S.tree u).leaves = l₀ := by
              rw [S.tree_leaves u hne_null]
              exact (eq_of_pairwise_lt_of_mem_iff σu
                (pairwise_lt_restrictOrderToList σu Finset.univ)
                (pairwise_lt_linearOrderToList σu)
                fun x ↦ by simp [mem_restrictOrderToList, mem_linearOrderToList]).trans hlist
            rw [hres_eq]; exact hrep_T
          exact ⟨σu, hsat_u, fun hlt ↦ by omega, fun _ ↦ by rw [hlist, ← hmap]⟩
      let σ : (u : Fin S.numNodes) → LinearOrder (Fin (S.leafBound u)) :=
        fun u ↦ (hnode_ord u).choose
      rw [SimPQInstance.isYes_iff]
      refine ⟨σ, fun u ↦ (hnode_ord u).choose_spec.1, fun arc harc ↦ ?_⟩
      have hlen := hvp.arcs_len
      obtain ⟨j, hj, h2j, h2j1, harc_case⟩ : ∃ (j : ℕ) (hj : j + 1 < k)
          (h2j : 2 * j < S.arcs.length) (h2j1 : 2 * j + 1 < S.arcs.length),
          arc = S.arcs[2 * j]'h2j ∨ arc = S.arcs[2 * j + 1]'h2j1 := by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp harc
        refine ⟨idx / 2, by omega, by omega, by omega, ?_⟩
        rcases Nat.even_or_odd idx with ⟨m, hm⟩ | ⟨m, hm⟩
        · left; congr 1; omega
        · right; congr 1; omega
      obtain ⟨hs1, ht1, hs2, ht2⟩ := hvp.arcs_endpoints j hj h2j h2j1
      obtain ⟨N, hcN, hN_n, hlp0, hrp0, _, _, hmaps, _, _, _⟩ := hvp.level1 j hj (by omega)
      have h0_lt : 0 < (cellAt k cells j (j + 1)).length := by rw [hcN]; simp
      have hgetN : (cellAt k cells j (j + 1))[0]'h0_lt = N := by simp [k, hcN]
      have hprec_iff_le : ∀ {n : ℕ} (τ : LinearOrder (Fin n)) (u v : Fin n),
          τ.le u v ↔ u = v ∨ Precedes ((linearOrderToList τ).map Fin.val) u.1 v.1 := by
        intro n τ u v
        rw [precedes_map_iff Fin.val_injective, precedes_linearOrderToList_iff]
        constructor
        · intro hle
          rcases @eq_or_lt_of_le (Fin n) τ.toPartialOrder u v hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr hlt
        · rintro (rfl | hlt)
          · exact @le_refl _ τ.toPreorder u
          · exact @le_of_lt _ τ.toPreorder _ _ hlt
      have hcast_val : ∀ {u₁ u₂ : Fin S.numNodes} (heq : u₁ = u₂) (z : Fin (S.leafBound u₁)),
          (heq ▸ z : Fin (S.leafBound u₂)).1 = z.1 ∧ heq.symm ▸ (heq ▸ z) = z := by
        rintro u₁ _ rfl z; exact ⟨rfl, rfl⟩
      rcases harc_case with rfl | rfl
      · intro x y
        have hsrc : (S.arcs[2 * j]'h2j).src = ⟨k + j, by omega⟩ := Fin.ext hs1
        have htgt : (S.arcs[2 * j]'h2j).tgt = ⟨j, by omega⟩ := Fin.ext ht1
        have hlm_x := (hmaps (hsrc ▸ x) h2j h2j1 hsrc (Fin.ext hs2)).1
        have hlm_y := (hmaps (hsrc ▸ y) h2j h2j1 hsrc (Fin.ext hs2)).1
        have hx_lt : x.1 < N.numLeaves := by
          rw [hN_n, ← hsrc]; exact x.2
        have hy_lt : y.1 < N.numLeaves := by
          rw [hN_n, ← hsrc]; exact y.2
        have hord_src : (linearOrderToList (σ (S.arcs[2 * j]'h2j).src)).map Fin.val =
            ord j (j + 1) 0 := by
          have h := (hnode_ord (S.arcs[2 * j]'h2j).src).choose_spec.2.2 (by rw [hs1]; omega)
          simpa [σ, k, hs1, show k + j - k = j by omega] using h
        have hord_tgt : (linearOrderToList (σ (S.arcs[2 * j]'h2j).tgt)).map Fin.val =
            ord j j 0 := by
          have h := (hnode_ord (S.arcs[2 * j]'h2j).tgt).choose_spec.2.1 (by rw [ht1]; omega)
          simpa [σ, ht1] using h
        have hag := (hord_a j (j + 1) (by omega) hj (by omega) 0 h0_lt x.1 y.1
          (by simpa [hgetN] using hx_lt) (by simpa [hgetN] using hy_lt)).1
        simp only [hgetN, hlp0, show j + 1 - 1 = j by omega] at hag
        have hmx : N.leftMap.getD x.1 0 = ((S.arcs[2 * j]'h2j).leafMap x).1 := by
          obtain ⟨h1, h2⟩ := hcast_val hsrc x
          rw [h1, h2] at hlm_x; exact hlm_x
        have hmy : N.leftMap.getD y.1 0 = ((S.arcs[2 * j]'h2j).leafMap y).1 := by
          obtain ⟨h1, h2⟩ := hcast_val hsrc y
          rw [h1, h2] at hlm_y; exact hlm_y
        rw [hprec_iff_le, hprec_iff_le, hord_src, hord_tgt, hag, hmx, hmy]
        exact or_congr ⟨fun h ↦ by subst h; rfl, fun h ↦ (S.arcs[2 * j]'h2j).leafMap_inj h⟩ Iff.rfl
      · intro x y
        have hsrc : (S.arcs[2 * j + 1]'h2j1).src = ⟨k + j, by omega⟩ := Fin.ext hs2
        have htgt : (S.arcs[2 * j + 1]'h2j1).tgt = ⟨j + 1, by omega⟩ := Fin.ext ht2
        have hrm_x := (hmaps (hsrc ▸ x) h2j h2j1 (Fin.ext hs1) hsrc).2
        have hrm_y := (hmaps (hsrc ▸ y) h2j h2j1 (Fin.ext hs1) hsrc).2
        have hx_lt : x.1 < N.numLeaves := by
          rw [hN_n, ← hsrc]; exact x.2
        have hy_lt : y.1 < N.numLeaves := by
          rw [hN_n, ← hsrc]; exact y.2
        have hord_src : (linearOrderToList (σ (S.arcs[2 * j + 1]'h2j1).src)).map Fin.val =
            ord j (j + 1) 0 := by
          have h := (hnode_ord (S.arcs[2 * j + 1]'h2j1).src).choose_spec.2.2 (by rw [hs2]; omega)
          simpa [σ, k, hs2, show k + j - k = j by omega] using h
        have hord_tgt : (linearOrderToList (σ (S.arcs[2 * j + 1]'h2j1).tgt)).map Fin.val =
            ord (j + 1) (j + 1) 0 := by
          have h := (hnode_ord (S.arcs[2 * j + 1]'h2j1).tgt).choose_spec.2.1 (by rw [ht2]; omega)
          simpa [σ, ht2] using h
        have hag := (hord_a j (j + 1) (by omega) hj (by omega) 0 h0_lt x.1 y.1
          (by simpa [hgetN] using hx_lt) (by simpa [hgetN] using hy_lt)).2
        simp only [hgetN, hrp0] at hag
        have hmx : N.rightMap.getD x.1 0 = ((S.arcs[2 * j + 1]'h2j1).leafMap x).1 := by
          obtain ⟨h1, h2⟩ := hcast_val hsrc x
          rw [h1, h2] at hrm_x; exact hrm_x
        have hmy : N.rightMap.getD y.1 0 = ((S.arcs[2 * j + 1]'h2j1).leafMap y).1 := by
          obtain ⟨h1, h2⟩ := hcast_val hsrc y
          rw [h1, h2] at hrm_y; exact hrm_y
        rw [hprec_iff_le, hprec_iff_le, hord_src, hord_tgt, hag, hmx, hmy]
        exact or_congr ⟨fun h ↦ by subst h; rfl, fun h ↦ (S.arcs[2 * j + 1]'h2j1).leafMap_inj h⟩
          Iff.rfl

/-- **Exact decision characterization of `solveAlternatingSimPQ`**. -/
theorem solveAlternatingSimPQ_ret_iff (S : SimPQInstance) (hAlt : S.IsAlternatingPath) :
    (solveAlternatingSimPQ S).ret = true ↔ S.IsYes :=
  ⟨solveAlternatingSimPQ_complete S hAlt, solveAlternatingSimPQ_sound S hAlt⟩

/-- **Quadratic time bound for `solveAlternatingSimPQ`**: every alternating-path `SimPQInstance`
is decided in `O((S.size + 1)^2)` time. -/
theorem solveAlternatingSimPQ_time_le :
    ∃ C : ℕ, ∀ S : SimPQInstance, S.IsAlternatingPath →
      (solveAlternatingSimPQ S).time ≤ C * (S.size + 1) ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := buildPyramidM_time_le
  obtain ⟨C₂, hC₂⟩ := extractTwoColorM_bounds
  refine ⟨C₁ + 8 * C₂ + 7, fun S hAlt ↦ ?_⟩
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (v : α), (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  have hS_pos : 1 ≤ (S.size + 1) ^ 2 := by
    calc 1 ≤ S.size + 1 := by omega
      _ ≤ (S.size + 1) * (S.size + 1) := Nat.le_mul_self _
      _ = (S.size + 1) ^ 2 := (sq _).symm
  rw [solveAlternatingSimPQ_eq, hbind_t]
  have hb := hC₁ S hAlt
  cases hpyr : (buildPyramidM S).ret with
  | none =>
    dsimp only; rw [hpure_t]
    have : C₁ * (S.size + 1) ^ 2 ≤ (C₁ + 8 * C₂ + 7) * (S.size + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  | some pyr =>
    dsimp only; rw [hbind_t]
    have hv := buildPyramidM_valid S hAlt pyr hpyr
    have he := hC₂ S pyr hAlt hv
    have htc := solveTwoColoringM_time_le (extractTwoColorM pyr).ret.1 (extractTwoColorM pyr).ret.2
    have hmul : (C₁ + 8 * C₂ + 7) * (S.size + 1) ^ 2 =
        C₁ * (S.size + 1) ^ 2 + 8 * (C₂ * (S.size + 1) ^ 2) + 7 * (S.size + 1) ^ 2 := by ring
    omega

/-! ### Theorem `thm:pqrob2simpq` and Corollary `cor:hvp-quartic` -/

/-- The output of `seqPQToSimPQ` is an alternating-path `SimPQInstance`. -/
theorem seqPQToSimPQ_isAlternatingPath (I : SeqPQFin) :
    (seqPQToSimPQVal I).IsAlternatingPath :=
  seqPQToSimPQVal_isAlternatingPath I

/-- Complete quadratic-time decision algorithm for Sequential PQ-Ordering (`SeqPQFin`). -/
def solveSeqPQ (I : SeqPQFin) : Cslib.Algorithms.Lean.TimeM ℕ Bool := do
  let S ← seqPQToSimPQ I
  solveAlternatingSimPQ S

/-- **Theorem `thm:pqrob2simpq` (`main.tex:486-489`)**:
There exists a linear-time reduction (`seqPQToSimPQ`) from `SeqPQOrd` to 2-fixed (max-degree-2
alternating-path) `SimPQOrd`, and the resulting instance (hence `SeqPQOrd` itself) can be solved
in quadratic time `O((I.size + 1)^2)`. -/
theorem thm_pqrob2simpq :
    (∀ I : SeqPQFin,
      ((seqPQToSimPQ I).ret.IsYes ↔ I.IsYes) ∧
      (seqPQToSimPQ I).ret.IsMaxDegTwo ∧
      (seqPQToSimPQ I).ret.IsAlternatingPath ∧
      (seqPQToSimPQ I).ret.size ≤ 12 * (I.size + 1) ∧
      (seqPQToSimPQ I).time ≤ 12 * (I.size + 1)) ∧
    ∃ C : ℕ, ∀ I : SeqPQFin,
      ((solveAlternatingSimPQ (seqPQToSimPQ I).ret).ret = true ↔ I.IsYes) ∧
      (solveAlternatingSimPQ (seqPQToSimPQ I).ret).time ≤ C * (I.size + 1) ^ 2 ∧
      ((solveSeqPQ I).ret = true ↔ I.IsYes) ∧
      (solveSeqPQ I).time ≤ C * (I.size + 1) ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := solveAlternatingSimPQ_time_le
  refine ⟨fun I ↦ ?_, 169 * C₀ + 12, fun I ↦ ?_⟩
  · obtain ⟨hy, hd, hs, ht⟩ := thm_pqrob2simpq_reduction I
    exact ⟨hy, hd, by rw [seqPQToSimPQ_ret]; exact seqPQToSimPQ_isAlternatingPath I, hs, ht⟩
  · obtain ⟨hy, _, hs, ht⟩ := thm_pqrob2simpq_reduction I
    have hAlt : (seqPQToSimPQ I).ret.IsAlternatingPath := by
      rw [seqPQToSimPQ_ret]; exact seqPQToSimPQ_isAlternatingPath I
    have hret := (solveAlternatingSimPQ_ret_iff _ hAlt).trans hy
    have ht_sim := hC₀ _ hAlt
    have hsz_sq : ((seqPQToSimPQ I).ret.size + 1) ^ 2 ≤ 169 * (I.size + 1) ^ 2 := by
      have h1 : (seqPQToSimPQ I).ret.size + 1 ≤ 13 * (I.size + 1) := by omega
      have h2 := Nat.pow_le_pow_left h1 2
      have h3 : (13 * (I.size + 1)) ^ 2 = 169 * (I.size + 1) ^ 2 := by ring
      omega
    have ht_sim' : (solveAlternatingSimPQ (seqPQToSimPQ I).ret).time ≤
        (169 * C₀) * (I.size + 1) ^ 2 := by
      calc (solveAlternatingSimPQ (seqPQToSimPQ I).ret).time
          ≤ C₀ * ((seqPQToSimPQ I).ret.size + 1) ^ 2 := ht_sim
        _ ≤ C₀ * (169 * (I.size + 1) ^ 2) := Nat.mul_le_mul_left C₀ hsz_sq
        _ = (169 * C₀) * (I.size + 1) ^ 2 := by ring
    have hI_lin : I.size + 1 ≤ (I.size + 1) ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    have hret_seq : (solveSeqPQ I).ret = (solveAlternatingSimPQ (seqPQToSimPQ I).ret).ret := rfl
    have ht_seq : (solveSeqPQ I).time =
        (seqPQToSimPQ I).time + (solveAlternatingSimPQ (seqPQToSimPQ I).ret).time := rfl
    have hmul : (169 * C₀ + 12) * (I.size + 1) ^ 2 =
        (169 * C₀) * (I.size + 1) ^ 2 + 12 * (I.size + 1) ^ 2 := by ring
    refine ⟨hret, by omega, hret_seq ▸ hret, by omega⟩

/-- Complete quadratic-time decision algorithm for `T`-Level Planarity (`TLevelFin`). -/
def solveTLP (I : TLevelFin) : Cslib.Algorithms.Lean.TimeM ℕ Bool := do
  let P ← tlpToSeqPQ I
  solveSeqPQ P

/-- Quadratic-time solvability of `T`-Level Planarity (`TLevelFin`) via `tlpToSeqPQ` and
`solveSeqPQ`. -/
theorem solveTLP_quadratic :
    ∃ C : ℕ, ∀ I : TLevelFin,
      ((solveTLP I).ret = true ↔ I.IsYes) ∧
      (solveTLP I).time ≤ C * (I.size + 1) ^ 2 := by
  obtain ⟨_, C₁, hC₁⟩ := thm_pqrob2simpq
  refine ⟨81 * C₁ + 14, fun I ↦ ?_⟩
  obtain ⟨hy, hs, ht⟩ := lem_tlp2pqprob I
  obtain ⟨_, _, hseq_r, hseq_t⟩ := hC₁ (tlpToSeqPQ I).ret
  have hret_eq : (solveTLP I).ret = (solveSeqPQ (tlpToSeqPQ I).ret).ret := rfl
  have ht_eq : (solveTLP I).time = (tlpToSeqPQ I).time + (solveSeqPQ (tlpToSeqPQ I).ret).time := rfl
  have hsz : ((tlpToSeqPQ I).ret.size + 1) ^ 2 ≤ 81 * (I.size + 1) ^ 2 := by
    have h1 : (tlpToSeqPQ I).ret.size + 1 ≤ 9 * (I.size + 1) := by omega
    have h2 := Nat.pow_le_pow_left h1 2
    have h3 : (9 * (I.size + 1)) ^ 2 = 81 * (I.size + 1) ^ 2 := by ring
    omega
  have ht2 : (solveSeqPQ (tlpToSeqPQ I).ret).time ≤ (81 * C₁) * (I.size + 1) ^ 2 := by
    calc (solveSeqPQ (tlpToSeqPQ I).ret).time
        ≤ C₁ * ((tlpToSeqPQ I).ret.size + 1) ^ 2 := hseq_t
      _ ≤ C₁ * (81 * (I.size + 1) ^ 2) := Nat.mul_le_mul_left C₁ hsz
      _ = (81 * C₁) * (I.size + 1) ^ 2 := by ring
  have hI_lin : I.size ≤ (I.size + 1) ^ 2 := by
    calc I.size ≤ I.size + 1 := by omega
      _ ≤ (I.size + 1) * (I.size + 1) := Nat.le_mul_self _
      _ = (I.size + 1) ^ 2 := (sq _).symm
  have hmul : (81 * C₁ + 14) * (I.size + 1) ^ 2 =
      (81 * C₁) * (I.size + 1) ^ 2 + 14 * (I.size + 1) ^ 2 := by ring
  exact ⟨hret_eq ▸ hseq_r.trans hy, by omega⟩

/-- Complete quartic-time decision algorithm for HV-Segment Intersection (`HVSegFin`). -/
def solveHVSeg (I : HVSegFin) : Cslib.Algorithms.Lean.TimeM ℕ Bool := do
  let T ← hvToTLP I
  solveTLP T

/-- **Corollary `cor:hvp-quartic` (`main.tex:252-254`)**:
HV-Segment Intersection (`HVSegFin`) can be solved in `O((I.size + 1)^4)` time. -/
theorem cor_hvp_quartic :
    ∃ C : ℕ, ∀ I : HVSegFin,
      ((solveHVSeg I).ret = true ↔ I.IsYes) ∧
      (solveHVSeg I).time ≤ C * (I.size + 1) ^ 4 := by
  obtain ⟨C₁, hC₁⟩ := solveTLP_quadratic
  refine ⟨36 * C₁ + 4, fun I ↦ ?_⟩
  obtain ⟨hy, _, _, hs, ht⟩ := thm_hv_to_rtlp I
  obtain ⟨htlp_r, htlp_t⟩ := hC₁ (hvToTLP I).ret
  have hret_eq : (solveHVSeg I).ret = (solveTLP (hvToTLP I).ret).ret := rfl
  have ht_eq : (solveHVSeg I).time = (hvToTLP I).time + (solveTLP (hvToTLP I).ret).time := rfl
  have h1 : 1 ≤ (I.size + 1) ^ 2 := by
    calc 1 ≤ I.size + 1 := by omega
      _ ≤ (I.size + 1) * (I.size + 1) := Nat.le_mul_self _
      _ = (I.size + 1) ^ 2 := (sq _).symm
  have hsz : ((hvToTLP I).ret.size + 1) ^ 2 ≤ 36 * (I.size + 1) ^ 4 := by
    have hle : (hvToTLP I).ret.size + 1 ≤ 6 * (I.size + 1) ^ 2 := by omega
    have hpow := Nat.pow_le_pow_left hle 2
    have hexp : (6 * (I.size + 1) ^ 2) ^ 2 = 36 * (I.size + 1) ^ 4 := by ring
    omega
  have ht2 : (solveTLP (hvToTLP I).ret).time ≤ (36 * C₁) * (I.size + 1) ^ 4 := by
    calc (solveTLP (hvToTLP I).ret).time
        ≤ C₁ * ((hvToTLP I).ret.size + 1) ^ 2 := htlp_t
      _ ≤ C₁ * (36 * (I.size + 1) ^ 4) := Nat.mul_le_mul_left C₁ hsz
      _ = (36 * C₁) * (I.size + 1) ^ 4 := by ring
  have hsq_le_4 : (I.size + 1) ^ 2 ≤ (I.size + 1) ^ 4 := by
    calc (I.size + 1) ^ 2
        ≤ (I.size + 1) ^ 2 * (I.size + 1) ^ 2 := Nat.le_mul_self _
      _ = (I.size + 1) ^ 4 := by ring
  have hmul : (36 * C₁ + 4) * (I.size + 1) ^ 4 =
      (36 * C₁) * (I.size + 1) ^ 4 + 4 * (I.size + 1) ^ 4 := by ring
  exact ⟨hret_eq ▸ htlp_r.trans hy, by omega⟩

end Papers.arxiv_2502_16621
