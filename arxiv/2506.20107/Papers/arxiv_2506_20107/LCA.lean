module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.CBTBits
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Preprocessing, Constant-Time Query LCA (Schieber–Vishkin 1988)

This module formalizes the Schieber–Vishkin (1988) lowest common ancestor (LCA) data structure
`SVLCA` on well-labelled binary trees `IdxBinTree n`:
- `SVLCA.build`: two linear DFS passes (`4 * n + 2` visits, `SVLCA.buildOps_eq`).
- `SVLCA.query`: fixed-depth `O(1)` bitwise/lookup query (`SVLCA.query_spec`).

Used for `O(m + h)` IBST hint precomputation (`lem:IBST_intervalsearch`, `main.tex:499, 923`) and
`O(z_se)` Cartesian-tree RMQ in symmetric centroid path decomposition (`thm:SymCPD_lineartime`,
`main.tex:961-962`).
-/

namespace Papers.arxiv_2506_20107

public section

/-- State threaded through Pass 1 (preorder DFS) of Schieber–Vishkin preprocessing. -/
private structure PreState (n : ℕ) where
  nextPre : ℕ
  pre : Fin n → ℕ
  subSz : Fin n → ℕ
  par : Fin n → Option (Fin n)
  ops : ℕ

private def dfsPre {n : ℕ} : IdxBinTree n → Option (Fin n) → PreState n → PreState n
  | .leaf, _, st => { st with ops := st.ops + 1 }
  | .node id l r, parentId, st =>
    let myPre := st.nextPre
    let stL := dfsPre l (some id) { st with nextPre := myPre + 1 }
    let stR := dfsPre r (some id) stL
    let mySz := stR.nextPre - myPre
    { nextPre := stR.nextPre
      pre := Function.update stR.pre id myPre
      subSz := Function.update stR.subSz id mySz
      par := Function.update stR.par id parentId
      ops := stR.ops + 1 }

private theorem dfsPre_spec {n : ℕ} (t : IdxBinTree n) (hnd : t.preorder.Nodup)
    (parentId : Option (Fin n)) (st : PreState n) :
    let st' := dfsPre t parentId st
    st'.nextPre = st.nextPre + t.size ∧
    st'.ops = st.ops + 2 * t.size + 1 ∧
    (∀ x, ¬ t.Mem x → st'.pre x = st.pre x ∧ st'.subSz x = st.subSz x ∧ st'.par x = st.par x) ∧
    (∀ x, t.Mem x →
      st.nextPre ≤ st'.pre x ∧ 1 ≤ st'.subSz x ∧
      st'.pre x + st'.subSz x ≤ st.nextPre + t.size) ∧
    (∀ x y, t.Mem x → t.Mem y →
      (t.IsAncestor x y ↔ st'.pre x ≤ st'.pre y ∧ st'.pre y < st'.pre x + st'.subSz x)) ∧
    (∀ x y, t.IsAncestor x y → st'.pre x ≤ st'.pre y ∧
      st'.pre y + st'.subSz y ≤ st'.pre x + st'.subSz x) ∧
    (∀ x y, t.Mem x → t.Mem y → ¬ t.IsAncestor x y → ¬ t.IsAncestor y x →
      st'.pre x + st'.subSz x ≤ st'.pre y ∨ st'.pre y + st'.subSz y ≤ st'.pre x) ∧
    (∀ x y, t.Mem x → t.Mem y → st'.pre x = st'.pre y → x = y) ∧
    (∀ x, t.Mem x →
      (st'.par x = parentId ∧ ∀ y, t.Mem y → t.IsAncestor x y) ∨
      (∃ p, st'.par x = some p ∧ t.Mem p ∧ t.IsAncestor p x ∧ p ≠ x ∧
        ∀ w, t.IsAncestor w x → w = x ∨ t.IsAncestor w p)) := by
  induction t generalizing parentId st with
  | leaf =>
    simp [dfsPre, IdxBinTree.size_leaf, IdxBinTree.mem_leaf, IdxBinTree.isAncestor_leaf]
  | node id l r ihl ihr =>
    simp only [IdxBinTree.preorder_node, List.nodup_cons, List.mem_append, not_or,
      List.nodup_append] at hnd
    rcases hnd with ⟨⟨hidL, hidR⟩, hlnd, hrnd, hdisj⟩
    have hidL' : ¬ l.Mem id := fun h ↦ hidL (IdxBinTree.mem_iff_mem_preorder.mp h)
    have hidR' : ¬ r.Mem id := fun h ↦ hidR (IdxBinTree.mem_iff_mem_preorder.mp h)
    have hLR : ∀ x, l.Mem x → ¬ r.Mem x := fun x hx hy ↦
      hdisj x (IdxBinTree.mem_iff_mem_preorder.mp hx) x (IdxBinTree.mem_iff_mem_preorder.mp hy) rfl
    have hRL : ∀ x, r.Mem x → ¬ l.Mem x := fun x hx hy ↦ hLR x hy hx
    let st0 : PreState n := { st with nextPre := st.nextPre + 1 }
    have hL := ihl hlnd (some id) st0
    set stL := dfsPre l (some id) st0
    have hR := ihr hrnd (some id) stL
    set stR := dfsPre r (some id) stL
    have hnextL : stL.nextPre = st.nextPre + 1 + l.size := hL.1
    have hnextR : stR.nextPre = st.nextPre + 1 + l.size + r.size := by rw [hR.1, hnextL]
    have hsz : stR.nextPre - st.nextPre = 1 + l.size + r.size := by omega
    have hmem_pre : ∀ x,
        (x = id → (dfsPre (.node id l r) parentId st).pre x = st.nextPre ∧
          (dfsPre (.node id l r) parentId st).subSz x = 1 + l.size + r.size ∧
          (dfsPre (.node id l r) parentId st).par x = parentId) ∧
        (l.Mem x → (dfsPre (.node id l r) parentId st).pre x = stL.pre x ∧
          (dfsPre (.node id l r) parentId st).subSz x = stL.subSz x ∧
          (dfsPre (.node id l r) parentId st).par x = stL.par x) ∧
        (r.Mem x → (dfsPre (.node id l r) parentId st).pre x = stR.pre x ∧
          (dfsPre (.node id l r) parentId st).subSz x = stR.subSz x ∧
          (dfsPre (.node id l r) parentId st).par x = stR.par x) := by
      intro x
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        simp only [dfsPre, Function.update_self]
        exact ⟨trivial, hsz, trivial⟩
      · intro hxL
        have hne : x ≠ id := fun h ↦ hidL' (h ▸ hxL)
        have hpresR := hR.2.2.1 x (hLR x hxL)
        simp only [dfsPre, Function.update_of_ne hne]
        exact hpresR
      · intro hxR
        have hne : x ≠ id := fun h ↦ hidR' (h ▸ hxR)
        simp only [dfsPre, Function.update_of_ne hne]
        exact ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [dfsPre, IdxBinTree.size_node]; change stR.nextPre = _; omega
    · simp only [dfsPre, IdxBinTree.size_node]
      have h1 := hL.2.1; have h2 := hR.2.1
      change stR.ops + 1 = _; dsimp only [st0] at h1; omega
    · intro x hnot
      simp only [IdxBinTree.mem_node, not_or] at hnot
      rcases hnot with ⟨hne, hnotL, hnotR⟩
      have h1 := hL.2.2.1 x hnotL
      have h2 := hR.2.2.1 x hnotR
      simp only [dfsPre, Function.update_of_ne hne]
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
    · intro x hx
      simp only [IdxBinTree.size_node]
      rcases hx with rfl | hxL | hxR
      · rcases (hmem_pre x).1 rfl with ⟨hp, hs, _⟩; rw [hp, hs]; omega
      · rcases (hmem_pre x).2.1 hxL with ⟨hp, hs, _⟩
        have hb := hL.2.2.2.1 x hxL; dsimp only [st0] at hb; rw [hp, hs]; omega
      · rcases (hmem_pre x).2.2 hxR with ⟨hp, hs, _⟩
        have hb := hR.2.2.2.1 x hxR; rw [hp, hs, hnextL] at *; omega
    · intro x y hx hy
      rcases hx with rfl | hxL | hxR
      · rcases (hmem_pre x).1 rfl with ⟨hpx, hsx, _⟩
        simp only [IdxBinTree.isAncestor_node, true_and, hpx, hsx]
        have hnotL : ¬ l.IsAncestor x y := fun h ↦ hidL' (IdxBinTree.isAncestor_mem_left h)
        have hnotR : ¬ r.IsAncestor x y := fun h ↦ hidR' (IdxBinTree.isAncestor_mem_left h)
        simp only [hnotL, hnotR, or_false]
        have hy_range : st.nextPre ≤ (dfsPre (.node x l r) parentId st).pre y ∧
            (dfsPre (.node x l r) parentId st).pre y < st.nextPre + (1 + l.size + r.size) := by
          rcases hy with rfl | hyL | hyR
          · rw [hpx]; omega
          · rcases (hmem_pre y).2.1 hyL with ⟨hpy, _, _⟩
            have hb := hL.2.2.2.1 y hyL; dsimp only [st0] at hb; rw [hpy]; omega
          · rcases (hmem_pre y).2.2 hyR with ⟨hpy, _, _⟩
            have hb := hR.2.2.2.1 y hyR; rw [hpy, hnextL] at *; omega
        exact ⟨fun _ ↦ hy_range, fun _ ↦ hy⟩
      · have hne_x : x ≠ id := fun h ↦ hidL' (h ▸ hxL)
        rcases (hmem_pre x).2.1 hxL with ⟨hpx, hsx, _⟩
        have hbx := hL.2.2.2.1 x hxL; dsimp only [st0] at hbx
        have hnotR : ¬ r.IsAncestor x y := fun h ↦ hLR x hxL (IdxBinTree.isAncestor_mem_left h)
        simp only [IdxBinTree.isAncestor_node, hne_x, false_and, false_or, hnotR, or_false,
          hpx, hsx]
        rcases hy with rfl | hyL | hyR
        · rcases (hmem_pre y).1 rfl with ⟨hpy, _, _⟩
          rw [hpy]
          exact ⟨fun h ↦ (hidL' (IdxBinTree.isAncestor_mem_right h)).elim, fun h ↦ by omega⟩
        · rcases (hmem_pre y).2.1 hyL with ⟨hpy, _, _⟩
          rw [hpy]; exact hL.2.2.2.2.1 x y hxL hyL
        · rcases (hmem_pre y).2.2 hyR with ⟨hpy, _, _⟩
          have hby := hR.2.2.2.1 y hyR
          rw [hpy]
          exact ⟨fun h ↦ (hLR y (IdxBinTree.isAncestor_mem_right h) hyR).elim, fun h ↦ by omega⟩
      · have hne_x : x ≠ id := fun h ↦ hidR' (h ▸ hxR)
        rcases (hmem_pre x).2.2 hxR with ⟨hpx, hsx, _⟩
        have hbx := hR.2.2.2.1 x hxR
        have hnotL : ¬ l.IsAncestor x y := fun h ↦ hRL x hxR (IdxBinTree.isAncestor_mem_left h)
        simp only [IdxBinTree.isAncestor_node, hne_x, false_and, false_or, hnotL, hpx, hsx]
        rcases hy with rfl | hyL | hyR
        · rcases (hmem_pre y).1 rfl with ⟨hpy, _, _⟩
          rw [hpy]
          exact ⟨fun h ↦ (hidR' (IdxBinTree.isAncestor_mem_right h)).elim, fun h ↦ by omega⟩
        · rcases (hmem_pre y).2.1 hyL with ⟨hpy, _, _⟩
          have hby := hL.2.2.2.1 y hyL; dsimp only [st0] at hby
          rw [hpy]
          exact ⟨fun h ↦ (hRL y (IdxBinTree.isAncestor_mem_right h) hyL).elim, fun h ↦ by omega⟩
        · rcases (hmem_pre y).2.2 hyR with ⟨hpy, _, _⟩
          rw [hpy]; exact hR.2.2.2.2.1 x y hxR hyR
    · intro x y hanc
      rcases hanc with ⟨rfl, hy⟩ | hancL | hancR
      · rcases (hmem_pre x).1 rfl with ⟨hpx, hsx, _⟩
        rw [hpx, hsx]
        rcases hy with rfl | hyL | hyR
        · rw [hpx, hsx]; omega
        · rcases (hmem_pre y).2.1 hyL with ⟨hpy, hsy, _⟩
          have hb := hL.2.2.2.1 y hyL; dsimp only [st0] at hb; rw [hpy, hsy]; omega
        · rcases (hmem_pre y).2.2 hyR with ⟨hpy, hsy, _⟩
          have hb := hR.2.2.2.1 y hyR; rw [hpy, hsy, hnextL] at *; omega
      · rcases (hmem_pre x).2.1 (IdxBinTree.isAncestor_mem_left hancL) with ⟨hpx, hsx, _⟩
        rcases (hmem_pre y).2.1 (IdxBinTree.isAncestor_mem_right hancL) with ⟨hpy, hsy, _⟩
        rw [hpx, hsx, hpy, hsy]; exact hL.2.2.2.2.2.1 x y hancL
      · rcases (hmem_pre x).2.2 (IdxBinTree.isAncestor_mem_left hancR) with ⟨hpx, hsx, _⟩
        rcases (hmem_pre y).2.2 (IdxBinTree.isAncestor_mem_right hancR) with ⟨hpy, hsy, _⟩
        rw [hpx, hsx, hpy, hsy]; exact hR.2.2.2.2.2.1 x y hancR
    · intro x y hx hy hxy hyx
      rcases hx with rfl | hxL | hxR
      · exact (hxy (Or.inl ⟨rfl, hy⟩)).elim
      · rcases hy with rfl | hyL | hyR
        · exact (hyx (Or.inl ⟨rfl, Or.inr (Or.inl hxL)⟩)).elim
        · rcases (hmem_pre x).2.1 hxL with ⟨hpx, hsx, _⟩
          rcases (hmem_pre y).2.1 hyL with ⟨hpy, hsy, _⟩
          rw [hpx, hsx, hpy, hsy]
          exact hL.2.2.2.2.2.2.1 x y hxL hyL
            (fun h ↦ hxy (Or.inr (Or.inl h))) (fun h ↦ hyx (Or.inr (Or.inl h)))
        · rcases (hmem_pre x).2.1 hxL with ⟨hpx, hsx, _⟩
          rcases (hmem_pre y).2.2 hyR with ⟨hpy, _, _⟩
          have hbx := hL.2.2.2.1 x hxL; dsimp only [st0] at hbx
          have hby := hR.2.2.2.1 y hyR
          rw [hpx, hsx, hpy]; left; omega
      · rcases hy with rfl | hyL | hyR
        · exact (hyx (Or.inl ⟨rfl, Or.inr (Or.inr hxR)⟩)).elim
        · rcases (hmem_pre x).2.2 hxR with ⟨hpx, _, _⟩
          rcases (hmem_pre y).2.1 hyL with ⟨hpy, hsy, _⟩
          have hbx := hR.2.2.2.1 x hxR
          have hby := hL.2.2.2.1 y hyL; dsimp only [st0] at hby
          rw [hpx, hpy, hsy]; right; omega
        · rcases (hmem_pre x).2.2 hxR with ⟨hpx, hsx, _⟩
          rcases (hmem_pre y).2.2 hyR with ⟨hpy, hsy, _⟩
          rw [hpx, hsx, hpy, hsy]
          exact hR.2.2.2.2.2.2.1 x y hxR hyR
            (fun h ↦ hxy (Or.inr (Or.inr h))) (fun h ↦ hyx (Or.inr (Or.inr h)))
    · intro x y hx hy heq
      rcases hx with rfl | hxL | hxR
      · rcases (hmem_pre x).1 rfl with ⟨hpx, _, _⟩
        rcases hy with rfl | hyL | hyR
        · rfl
        · rcases (hmem_pre y).2.1 hyL with ⟨hpy, _, _⟩
          have hby := hL.2.2.2.1 y hyL; dsimp only [st0] at hby; omega
        · rcases (hmem_pre y).2.2 hyR with ⟨hpy, _, _⟩
          have hby := hR.2.2.2.1 y hyR; omega
      · rcases (hmem_pre x).2.1 hxL with ⟨hpx, _, _⟩
        have hbx := hL.2.2.2.1 x hxL; dsimp only [st0] at hbx
        rcases hy with rfl | hyL | hyR
        · rcases (hmem_pre y).1 rfl with ⟨hpy, _, _⟩; omega
        · rcases (hmem_pre y).2.1 hyL with ⟨hpy, _, _⟩
          exact hL.2.2.2.2.2.2.2.1 x y hxL hyL (by omega)
        · rcases (hmem_pre y).2.2 hyR with ⟨hpy, _, _⟩
          have hby := hR.2.2.2.1 y hyR; omega
      · rcases (hmem_pre x).2.2 hxR with ⟨hpx, _, _⟩
        have hbx := hR.2.2.2.1 x hxR
        rcases hy with rfl | hyL | hyR
        · rcases (hmem_pre y).1 rfl with ⟨hpy, _, _⟩; omega
        · rcases (hmem_pre y).2.1 hyL with ⟨hpy, _, _⟩
          have hby := hL.2.2.2.1 y hyL; dsimp only [st0] at hby; omega
        · rcases (hmem_pre y).2.2 hyR with ⟨hpy, _, _⟩
          exact hR.2.2.2.2.2.2.2.1 x y hxR hyR (by omega)
    · intro x hx
      rcases hx with rfl | hxL | hxR
      · left; exact ⟨(hmem_pre x).1 rfl |>.2.2, fun y hy ↦ Or.inl ⟨rfl, hy⟩⟩
      · right
        rcases (hmem_pre x).2.1 hxL with ⟨_, _, hpar⟩
        rcases hL.2.2.2.2.2.2.2.2 x hxL with ⟨hparL, htopL⟩ | ⟨p, hparL, hpL, hancL, hneL, hmaxL⟩
        · refine ⟨id, hpar.trans hparL, Or.inl rfl, Or.inl ⟨rfl, Or.inr (Or.inl hxL)⟩,
            fun h ↦ hidL' (h ▸ hxL), ?_⟩
          intro w hwx
          rcases hwx with ⟨rfl, _⟩ | hwxL | hwxR
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact Or.inl (IdxBinTree.isAncestor_antisymm hlnd hwxL
              (htopL w (IdxBinTree.isAncestor_mem_left hwxL)))
          · exact (hLR x hxL (IdxBinTree.isAncestor_mem_right hwxR)).elim
        · refine ⟨p, hpar.trans hparL, Or.inr (Or.inl hpL), Or.inr (Or.inl hancL), hneL, ?_⟩
          intro w hwx
          rcases hwx with ⟨rfl, _⟩ | hwxL | hwxR
          · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl hpL)⟩)
          · rcases hmaxL w hwxL with rfl | hwp
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl hwp))
          · exact (hLR x hxL (IdxBinTree.isAncestor_mem_right hwxR)).elim
      · right
        rcases (hmem_pre x).2.2 hxR with ⟨_, _, hpar⟩
        rcases hR.2.2.2.2.2.2.2.2 x hxR with ⟨hparR, htopR⟩ | ⟨p, hparR, hpR, hancR, hneR, hmaxR⟩
        · refine ⟨id, hpar.trans hparR, Or.inl rfl, Or.inl ⟨rfl, Or.inr (Or.inr hxR)⟩,
            fun h ↦ hidR' (h ▸ hxR), ?_⟩
          intro w hwx
          rcases hwx with ⟨rfl, _⟩ | hwxL | hwxR
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact (hRL x hxR (IdxBinTree.isAncestor_mem_right hwxL)).elim
          · exact Or.inl (IdxBinTree.isAncestor_antisymm hrnd hwxR
              (htopR w (IdxBinTree.isAncestor_mem_left hwxR)))
        · refine ⟨p, hpar.trans hparR, Or.inr (Or.inr hpR), Or.inr (Or.inr hancR), hneR, ?_⟩
          intro w hwx
          rcases hwx with ⟨rfl, _⟩ | hwxL | hwxR
          · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr hpR)⟩)
          · exact (hRL x hxR (IdxBinTree.isAncestor_mem_right hwxL)).elim
          · rcases hmaxR w hwxR with rfl | hwp
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr hwp))

/-- State threaded through Pass 2 (top-down inlabel/ascendant/head DFS) of Schieber–Vishkin. -/
private structure InlState (n : ℕ) where
  inl : Fin n → ℕ
  asc : Fin n → ℕ
  head : ℕ → Option (Fin n)
  ops : ℕ

private def dfsInlabel {n : ℕ} (pre subSz : Fin n → ℕ) :
    IdxBinTree n → ℕ → ℕ → InlState n → InlState n
  | .leaf, _, _, st => { st with ops := st.ops + 1 }
  | .node id l r, ancMask, parInl, st =>
    let a := pre id
    let b := a + subSz id - 1
    let I := svInlabel a b
    let k := Nat.log 2 ((a - 1) ^^^ b)
    let newMask := ancMask ||| (1 <<< k)
    let head' := if I ≠ parInl then Function.update st.head I (some id) else st.head
    let st1 : InlState n :=
      { inl := Function.update st.inl id I
        asc := Function.update st.asc id newMask
        head := head'
        ops := st.ops + 1 }
    let stL := dfsInlabel pre subSz l newMask I st1
    dfsInlabel pre subSz r newMask I stL

private theorem dfsInlabel_spec {n : ℕ} (pre subSz : Fin n → ℕ) (t : IdxBinTree n)
    (hnd : t.preorder.Nodup) (ancMask parInl : ℕ) (st : InlState n)
    (hpre_pos : ∀ x, t.Mem x → 1 ≤ pre x ∧ 1 ≤ subSz x)
    (hpre_nest : ∀ x y, t.IsAncestor x y →
      pre x ≤ pre y ∧ pre y + subSz y ≤ pre x + subSz x)
    (hpre_disj : ∀ x y, t.Mem x → t.Mem y → ¬ t.IsAncestor x y → ¬ t.IsAncestor y x →
      pre x + subSz x ≤ pre y ∨ pre y + subSz y ≤ pre x)
    (hpar : ∀ x, t.Mem x → parInl = 0 ∨ cbtAnc parInl (svInlabel (pre x) (pre x + subSz x - 1))) :
    let st' := dfsInlabel pre subSz t ancMask parInl st
    let inlOf : Fin n → ℕ := fun x ↦ svInlabel (pre x) (pre x + subSz x - 1)
    st'.ops = st.ops + 2 * t.size + 1 ∧
    (∀ x, ¬ t.Mem x → st'.inl x = st.inl x ∧ st'.asc x = st.asc x) ∧
    (∀ x, t.Mem x →
      st'.inl x = inlOf x ∧
      ∀ k, (st'.asc x).testBit k = true ↔
        ancMask.testBit k = true ∨ ∃ w, t.IsAncestor w x ∧ ctz (inlOf w) = k) ∧
    (∀ I, (¬ ∃ x, t.Mem x ∧ inlOf x = I ∧ I ≠ parInl) → st'.head I = st.head I) ∧
    (∀ x, t.Mem x → inlOf x ≠ parInl →
      (∀ w, t.IsAncestor w x → inlOf w = inlOf x → w = x) →
      st'.head (inlOf x) = some x) := by
  induction t generalizing ancMask parInl st with
  | leaf =>
    simp [dfsInlabel, IdxBinTree.size_leaf, IdxBinTree.mem_leaf]
  | node id l r ihl ihr =>
    simp only [IdxBinTree.preorder_node, List.nodup_cons, List.mem_append, not_or,
      List.nodup_append] at hnd
    rcases hnd with ⟨⟨hidL, hidR⟩, hlnd, hrnd, hdisj⟩
    have hidL' : ¬ l.Mem id := fun h ↦ hidL (IdxBinTree.mem_iff_mem_preorder.mp h)
    have hidR' : ¬ r.Mem id := fun h ↦ hidR (IdxBinTree.mem_iff_mem_preorder.mp h)
    have hLR : ∀ x, l.Mem x → ¬ r.Mem x := fun x hx hy ↦
      hdisj x (IdxBinTree.mem_iff_mem_preorder.mp hx) x (IdxBinTree.mem_iff_mem_preorder.mp hy) rfl
    have hRL : ∀ x, r.Mem x → ¬ l.Mem x := fun x hx hy ↦ hLR x hy hx
    let inlOf : Fin n → ℕ := fun x ↦ svInlabel (pre x) (pre x + subSz x - 1)
    let a := pre id
    let b := a + subSz id - 1
    let I0 := inlOf id
    let k0 := Nat.log 2 ((a - 1) ^^^ b)
    have hid_pos := hpre_pos id (Or.inl rfl)
    have hI0_spec := svInlabel_spec (a := a) (b := b) hid_pos.1 (by omega)
    have hI0_ctz : ctz I0 = k0 := hI0_spec.2.2.1
    have hI0_anc : ∀ x, (l.Mem x ∨ r.Mem x) → cbtAnc I0 (inlOf x) := by
      intro x hx
      have hx_pos := hpre_pos x (Or.inr hx)
      have hnest := hpre_nest id x (Or.inl ⟨rfl, Or.inr hx⟩)
      have hxs := svInlabel_spec (a := pre x) (b := pre x + subSz x - 1) hx_pos.1 (by omega)
      dsimp only [inlOf, I0, a, b] at hI0_spec ⊢
      exact hI0_spec.2.2.2 _ (by omega) (by omega)
    let newMask := ancMask ||| (1 <<< k0)
    let head' := if I0 ≠ parInl then Function.update st.head I0 (some id) else st.head
    let st1 : InlState n :=
      { inl := Function.update st.inl id I0
        asc := Function.update st.asc id newMask
        head := head'
        ops := st.ops + 1 }
    have hL := ihl hlnd newMask I0 st1
      (fun x hx ↦ hpre_pos x (Or.inr (Or.inl hx)))
      (fun x y h ↦ hpre_nest x y (Or.inr (Or.inl h)))
      (fun x y hx hy h1 h2 ↦ hpre_disj x y (Or.inr (Or.inl hx)) (Or.inr (Or.inl hy))
        (fun h ↦ by
          rcases h with ⟨rfl, _⟩ | hL' | hR'
          · exact hidL' hx
          · exact h1 hL'
          · exact hLR x hx (IdxBinTree.isAncestor_mem_left hR'))
        (fun h ↦ by
          rcases h with ⟨rfl, _⟩ | hL' | hR'
          · exact hidL' hy
          · exact h2 hL'
          · exact hLR y hy (IdxBinTree.isAncestor_mem_left hR')))
      (fun x hx ↦ Or.inr (hI0_anc x (Or.inl hx)))
    set stL := dfsInlabel pre subSz l newMask I0 st1
    have hR := ihr hrnd newMask I0 stL
      (fun x hx ↦ hpre_pos x (Or.inr (Or.inr hx)))
      (fun x y h ↦ hpre_nest x y (Or.inr (Or.inr h)))
      (fun x y hx hy h1 h2 ↦ hpre_disj x y (Or.inr (Or.inr hx)) (Or.inr (Or.inr hy))
        (fun h ↦ by
          rcases h with ⟨rfl, _⟩ | hL' | hR'
          · exact hidR' hx
          · exact hRL x hx (IdxBinTree.isAncestor_mem_left hL')
          · exact h1 hR')
        (fun h ↦ by
          rcases h with ⟨rfl, _⟩ | hL' | hR'
          · exact hidR' hy
          · exact hRL y hy (IdxBinTree.isAncestor_mem_left hL')
          · exact h2 hR'))
      (fun x hx ↦ Or.inr (hI0_anc x (Or.inr hx)))
    set stR := dfsInlabel pre subSz r newMask I0 stL
    have hinl_LR_ne : ∀ x y, l.Mem x → r.Mem y → inlOf x ≠ inlOf y := by
      intro x y hx hy heq
      have hx_pos := hpre_pos x (Or.inr (Or.inl hx))
      have hy_pos := hpre_pos y (Or.inr (Or.inr hy))
      have hxs := svInlabel_spec (a := pre x) (b := pre x + subSz x - 1) hx_pos.1 (by omega)
      have hys := svInlabel_spec (a := pre y) (b := pre y + subSz y - 1) hy_pos.1 (by omega)
      have hdis := hpre_disj x y (Or.inr (Or.inl hx)) (Or.inr (Or.inr hy))
        (fun h ↦ by
          rcases h with ⟨rfl, _⟩ | hL' | hR'
          · exact hidL' hx
          · exact hRL y hy (IdxBinTree.isAncestor_mem_right hL')
          · exact hLR x hx (IdxBinTree.isAncestor_mem_left hR'))
        (fun h ↦ by
          rcases h with ⟨rfl, _⟩ | hL' | hR'
          · exact hidR' hy
          · exact hRL y hy (IdxBinTree.isAncestor_mem_left hL')
          · exact hLR x hx (IdxBinTree.isAncestor_mem_right hR'))
      dsimp only [inlOf] at heq
      rcases hdis with h1 | h2 <;> omega
    have hbit_new : ∀ k, newMask.testBit k = true ↔ ancMask.testBit k = true ∨ k0 = k := by
      intro k
      simp only [newMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, ge_iff_le,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨hk, h1⟩)
        · exact Or.inl h
        · right
          by_contra hne
          rw [show k - k0 = (k - k0 - 1) + 1 by omega, Nat.testBit_succ] at h1
          simp at h1
      · rintro (h | rfl)
        · exact Or.inl h
        · exact Or.inr ⟨le_rfl, by simp⟩
    have hpar_ne_of_ne_I0 : ∀ x, (l.Mem x ∨ r.Mem x) → inlOf x ≠ I0 → inlOf x ≠ parInl := by
      intro x hx hne heq
      rcases hpar id (Or.inl rfl) with h0 | hanc_p
      · have hx_pos := hpre_pos x (Or.inr hx)
        have hxs := svInlabel_spec (a := pre x) (b := pre x + subSz x - 1) hx_pos.1 (by omega)
        dsimp only [inlOf] at heq; omega
      · have hanc_x := hI0_anc x hx
        rw [heq] at hanc_x
        exact hne (heq.trans (cbtAnc_antisymm hanc_p hanc_x))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [dfsInlabel, IdxBinTree.size_node]
      have h1 := hL.1; have h2 := hR.1; dsimp only [st1] at h1
      change stR.ops = _; omega
    · intro x hnot
      simp only [IdxBinTree.mem_node, not_or] at hnot
      rcases hnot with ⟨hne, hnotL, hnotR⟩
      have h1 := hL.2.1 x hnotL
      have h2 := hR.2.1 x hnotR
      change stR.inl x = st.inl x ∧ stR.asc x = st.asc x
      rw [h2.1, h1.1, h2.2, h1.2]
      simp [st1, Function.update_of_ne hne]
    · intro x hx
      change stR.inl x = inlOf x ∧
        ∀ k, (stR.asc x).testBit k = true ↔
          ancMask.testBit k = true ∨
            ∃ w, (IdxBinTree.node id l r).IsAncestor w x ∧ ctz (inlOf w) = k
      rcases hx with rfl | hxL | hxR
      · have h1 := hL.2.1 x hidL'
        have h2 := hR.2.1 x hidR'
        rw [h2.1, h1.1, h2.2, h1.2]
        simp only [st1, Function.update_self]
        refine ⟨rfl, fun k ↦ ?_⟩
        rw [hbit_new k]
        constructor
        · rintro (ha | rfl)
          · exact Or.inl ha
          · exact Or.inr ⟨x, Or.inl ⟨rfl, Or.inl rfl⟩, hI0_ctz⟩
        · rintro (ha | ⟨w, hwx, hwk⟩)
          · exact Or.inl ha
          · rcases hwx with ⟨rfl, _⟩ | hL' | hR'
            · exact Or.inr (hI0_ctz.symm.trans hwk)
            · exact (hidL' (IdxBinTree.isAncestor_mem_right hL')).elim
            · exact (hidR' (IdxBinTree.isAncestor_mem_right hR')).elim
      · have h2 := hR.2.1 x (hLR x hxL)
        have h1 := hL.2.2.1 x hxL
        rw [h2.1, h2.2]
        refine ⟨h1.1, fun k ↦ ?_⟩
        rw [h1.2 k, hbit_new k]
        constructor
        · rintro ((ha | rfl) | ⟨w, hwxL, hwk⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨id, Or.inl ⟨rfl, Or.inr (Or.inl hxL)⟩, hI0_ctz⟩
          · exact Or.inr ⟨w, Or.inr (Or.inl hwxL), hwk⟩
        · rintro (ha | ⟨w, hwx, hwk⟩)
          · exact Or.inl (Or.inl ha)
          · rcases hwx with ⟨rfl, _⟩ | hwxL | hwxR
            · exact Or.inl (Or.inr (hI0_ctz.symm.trans hwk))
            · exact Or.inr ⟨w, hwxL, hwk⟩
            · exact (hLR x hxL (IdxBinTree.isAncestor_mem_right hwxR)).elim
      · have h2 := hR.2.2.1 x hxR
        refine ⟨h2.1, fun k ↦ ?_⟩
        rw [h2.2 k, hbit_new k]
        constructor
        · rintro ((ha | rfl) | ⟨w, hwxR, hwk⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨id, Or.inl ⟨rfl, Or.inr (Or.inr hxR)⟩, hI0_ctz⟩
          · exact Or.inr ⟨w, Or.inr (Or.inr hwxR), hwk⟩
        · rintro (ha | ⟨w, hwx, hwk⟩)
          · exact Or.inl (Or.inl ha)
          · rcases hwx with ⟨rfl, _⟩ | hwxL | hwxR
            · exact Or.inl (Or.inr (hI0_ctz.symm.trans hwk))
            · exact (hRL x hxR (IdxBinTree.isAncestor_mem_right hwxL)).elim
            · exact Or.inr ⟨w, hwxR, hwk⟩
    · intro I hno
      change stR.head I = st.head I
      by_cases hI0 : I = I0
      · subst hI0
        have hR_pres : stR.head I0 = stL.head I0 :=
          hR.2.2.2.1 I0 (fun ⟨_, _, _, hne⟩ ↦ hne rfl)
        have hL_pres : stL.head I0 = st1.head I0 :=
          hL.2.2.2.1 I0 (fun ⟨_, _, _, hne⟩ ↦ hne rfl)
        rw [hR_pres, hL_pres]
        have hpar_eq : I0 = parInl := by
          by_contra hne
          exact hno ⟨id, Or.inl rfl, rfl, hne⟩
        simp [st1, head', hpar_eq]
      · have hR_pres : stR.head I = stL.head I :=
          hR.2.2.2.1 I fun ⟨x, hxR, hxI, _⟩ ↦
            hno ⟨x, Or.inr (Or.inr hxR), hxI,
              hxI ▸ hpar_ne_of_ne_I0 x (Or.inr hxR) (fun h ↦ hI0 (hxI.symm.trans h))⟩
        have hL_pres : stL.head I = st1.head I :=
          hL.2.2.2.1 I fun ⟨x, hxL, hxI, _⟩ ↦
            hno ⟨x, Or.inr (Or.inl hxL), hxI,
              hxI ▸ hpar_ne_of_ne_I0 x (Or.inl hxL) (fun h ↦ hI0 (hxI.symm.trans h))⟩
        rw [hR_pres, hL_pres]
        dsimp only [st1, head']
        split_ifs
        · exact Function.update_of_ne hI0 _ _
        · rfl
    · intro x hx hxpar htop
      change stR.head (inlOf x) = some x
      rcases hx with rfl | hxL | hxR
      · have hR_pres : stR.head I0 = stL.head I0 :=
          hR.2.2.2.1 I0 (fun ⟨_, _, _, hne⟩ ↦ hne rfl)
        have hL_pres : stL.head I0 = st1.head I0 :=
          hL.2.2.2.1 I0 (fun ⟨_, _, _, hne⟩ ↦ hne rfl)
        rw [hR_pres, hL_pres]
        have hne : I0 ≠ parInl := hxpar
        dsimp only [st1, head']
        split_ifs
        exact Function.update_self _ _ _
      · have hxne0 : inlOf x ≠ I0 := fun heq ↦
          hidL' ((htop id (Or.inl ⟨rfl, Or.inr (Or.inl hxL)⟩) heq.symm) ▸ hxL)
        have hR_pres : stR.head (inlOf x) = stL.head (inlOf x) :=
          hR.2.2.2.1 (inlOf x) fun ⟨y, hyR, hyx, _⟩ ↦ hinl_LR_ne x y hxL hyR hyx.symm
        rw [hR_pres]
        exact hL.2.2.2.2 x hxL hxne0 fun w hwx hwI ↦ htop w (Or.inr (Or.inl hwx)) hwI
      · have hxne0 : inlOf x ≠ I0 := fun heq ↦
          hidR' ((htop id (Or.inl ⟨rfl, Or.inr (Or.inr hxR)⟩) heq.symm) ▸ hxR)
        exact hR.2.2.2.2 x hxR hxne0 fun w hwx hwI ↦ htop w (Or.inr (Or.inr hwx)) hwI

/-- Precomputed Schieber–Vishkin (1988) `O(n)`-size LCA data structure for a binary tree on
`Fin n`, supporting `O(1)`-time LCA queries. -/
structure SVLCA (n : ℕ) where
  /-- 1-based preorder rank `pre(v)` of each node `v`. -/
  pre : Fin n → ℕ
  /-- Parent pointer `par(v)` (or `none` for the root). -/
  par : Fin n → Option (Fin n)
  /-- Schieber–Vishkin inlabel `inlabel(v)` maximizing trailing zeros in the subtree of `v`. -/
  inl : Fin n → ℕ
  /-- Bitmask `ascendant(v)` recording inlabel heights of all ancestors of `v`. -/
  asc : Fin n → ℕ
  /-- Topmost node `head(I)` sharing inlabel `I`. -/
  head : ℕ → Option (Fin n)
  /-- Total preprocessing operations (`4 * n + 2` node visits). -/
  buildOps : ℕ

namespace SVLCA

/-- Build the Schieber–Vishkin LCA structure in `O(n)` operations (`4 * n + 2` node visits). -/
def build {n : ℕ} (t : IdxBinTree n) : SVLCA n :=
  let st0 : PreState n :=
    { nextPre := 1, pre := fun _ ↦ 0, subSz := fun _ ↦ 0, par := fun _ ↦ none, ops := 0 }
  let stPre := dfsPre t none st0
  let st1 : InlState n :=
    { inl := fun _ ↦ 0, asc := fun _ ↦ 0, head := fun _ ↦ none, ops := stPre.ops }
  let stInl := dfsInlabel stPre.pre stPre.subSz t 0 0 st1
  { pre := stPre.pre
    par := stPre.par
    inl := stInl.inl
    asc := stInl.asc
    head := stInl.head
    buildOps := stInl.ops }

/-- Exact preprocessing operation count: `(build t).buildOps = 4 * n + 2` for a well-labelled
`n`-node tree. -/
theorem buildOps_eq {n : ℕ} (t : IdxBinTree n) (hw : t.WellLabelled) :
    (build t).buildOps = 4 * n + 2 := by
  let st0 : PreState n :=
    { nextPre := 1, pre := fun _ ↦ 0, subSz := fun _ ↦ 0, par := fun _ ↦ none, ops := 0 }
  have h1 := dfsPre_spec t hw.1 none st0
  set stPre := dfsPre t none st0
  let st1 : InlState n :=
    { inl := fun _ ↦ 0, asc := fun _ ↦ 0, head := fun _ ↦ none, ops := stPre.ops }
  have h2 := dfsInlabel_spec stPre.pre stPre.subSz t hw.1 0 0 st1
    (fun x hx ↦ ⟨(h1.2.2.2.1 x hx).1, (h1.2.2.2.1 x hx).2.1⟩)
    h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 (fun _ _ ↦ Or.inl rfl)
  have hsz := hw.size_eq
  change (dfsInlabel stPre.pre stPre.subSz t 0 0 st1).ops = 4 * n + 2
  rw [h2.1]
  dsimp only [st1]
  rw [h1.2.1]
  dsimp only [st0]
  omega

/-- Constant-time (`O(1)`) Schieber–Vishkin LCA query: pure bitwise operations and array lookups,
no loops or recursion. -/
def query {n : ℕ} (sv : SVLCA n) (u v : Fin n) : Fin n :=
  let Iu := sv.inl u
  let Iv := sv.inl v
  let b := cbtLCA Iu Iv
  let kb := ctz b
  let common := (sv.asc u &&& sv.asc v) >>> kb
  let j := kb + ctz common
  let Iz := cbtAncAt Iu j
  let xHat :=
    if Iu = Iz then u
    else
      let l := Nat.log 2 (sv.asc u % 2 ^ j)
      let Iw := cbtAncAt Iu l
      match sv.head Iw with
      | some w0 => (sv.par w0).getD u
      | none => u
  let yHat :=
    if Iv = Iz then v
    else
      let l := Nat.log 2 (sv.asc v % 2 ^ j)
      let Iw := cbtAncAt Iv l
      match sv.head Iw with
      | some w0 => (sv.par w0).getD v
      | none => v
  if sv.pre xHat ≤ sv.pre yHat then xHat else yHat

/-- **Correctness of Schieber–Vishkin (1988) `O(1)`-time LCA**: for every well-labelled binary tree
`t` on `Fin n` and any nodes `u, v : Fin n`, `(SVLCA.build t).query u v = t.lca hw u v`. -/
theorem query_spec {n : ℕ} (t : IdxBinTree n) (hw : t.WellLabelled) (u v : Fin n) :
    (build t).query u v = t.lca hw u v := by
  classical
  let st0 : PreState n :=
    { nextPre := 1, pre := fun _ ↦ 0, subSz := fun _ ↦ 0, par := fun _ ↦ none, ops := 0 }
  have hpre := dfsPre_spec t hw.1 none st0
  set stPre := dfsPre t none st0
  let st1 : InlState n :=
    { inl := fun _ ↦ 0, asc := fun _ ↦ 0, head := fun _ ↦ none, ops := stPre.ops }
  have hinl := dfsInlabel_spec stPre.pre stPre.subSz t hw.1 0 0 st1
    (fun x hx ↦ ⟨(hpre.2.2.2.1 x hx).1, (hpre.2.2.2.1 x hx).2.1⟩)
    hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.1 (fun _ _ ↦ Or.inl rfl)
  set sv := build t
  set z := t.lca hw u v
  have hz := t.lca_spec hw u v
  have hpre_pos : ∀ x : Fin n, 1 ≤ sv.pre x ∧ 1 ≤ stPre.subSz x :=
    fun x ↦ ⟨(hpre.2.2.2.1 x (hw.2 x)).1, (hpre.2.2.2.1 x (hw.2 x)).2.1⟩
  have hanc_iff : ∀ x y : Fin n,
      t.IsAncestor x y ↔ sv.pre x ≤ sv.pre y ∧ sv.pre y < sv.pre x + stPre.subSz x :=
    fun x y ↦ hpre.2.2.2.2.1 x y (hw.2 x) (hw.2 y)
  have hnest : ∀ x y : Fin n, t.IsAncestor x y →
      sv.pre x ≤ sv.pre y ∧ sv.pre y + stPre.subSz y ≤ sv.pre x + stPre.subSz x :=
    hpre.2.2.2.2.2.1
  have hdisj : ∀ x y : Fin n, ¬ t.IsAncestor x y → ¬ t.IsAncestor y x →
      sv.pre x + stPre.subSz x ≤ sv.pre y ∨ sv.pre y + stPre.subSz y ≤ sv.pre x :=
    fun x y ↦ hpre.2.2.2.2.2.2.1 x y (hw.2 x) (hw.2 y)
  have hpre_inj : ∀ x y : Fin n, sv.pre x = sv.pre y → x = y :=
    fun x y ↦ hpre.2.2.2.2.2.2.2.1 x y (hw.2 x) (hw.2 y)
  have hpar_spec : ∀ x : Fin n,
      (sv.par x = none ∧ ∀ y : Fin n, t.IsAncestor x y) ∨
      (∃ p, sv.par x = some p ∧ t.IsAncestor p x ∧ p ≠ x ∧
        ∀ w, t.IsAncestor w x → w = x ∨ t.IsAncestor w p) := by
    intro x
    rcases hpre.2.2.2.2.2.2.2.2 x (hw.2 x) with ⟨hp, hall⟩ | ⟨p, hp, _, ha, hne, hm⟩
    · exact Or.inl ⟨hp, fun y ↦ hall y (hw.2 y)⟩
    · exact Or.inr ⟨p, hp, ha, hne, hm⟩
  have hinl_eq : ∀ x : Fin n, sv.inl x = svInlabel (sv.pre x) (sv.pre x + stPre.subSz x - 1) :=
    fun x ↦ (hinl.2.2.1 x (hw.2 x)).1
  have hinl_pos : ∀ x : Fin n, 1 ≤ sv.inl x := fun x ↦ by
    rw [hinl_eq x]
    have hp := hpre_pos x
    exact le_trans hp.1 (svInlabel_spec hp.1 (by omega)).1
  have hasc_bit : ∀ (x : Fin n) (k : ℕ),
      (sv.asc x).testBit k = true ↔ ∃ w, t.IsAncestor w x ∧ ctz (sv.inl w) = k := by
    intro x k
    have h := (hinl.2.2.1 x (hw.2 x)).2 k
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h
    exact h.trans (exists_congr fun w ↦ by rw [hinl_eq w]; rfl)
  have hanc_cbt : ∀ x y : Fin n, t.IsAncestor x y → cbtAnc (sv.inl x) (sv.inl y) := by
    intro x y hxy
    have hxp := hpre_pos x; have hyp := hpre_pos y
    have hne := hnest x y hxy
    have hxs := svInlabel_spec hxp.1 (by omega : sv.pre x ≤ sv.pre x + stPre.subSz x - 1)
    have hys := svInlabel_spec hyp.1 (by omega : sv.pre y ≤ sv.pre y + stPre.subSz y - 1)
    rw [hinl_eq x, hinl_eq y]
    exact hxs.2.2.2 _ (by omega) (by omega)
  have heq_inl_comp : ∀ x y : Fin n, sv.inl x = sv.inl y → t.IsAncestor x y ∨ t.IsAncestor y x := by
    intro x y heq
    by_contra hneither
    push Not at hneither
    have hxp := hpre_pos x; have hyp := hpre_pos y
    have hxs := svInlabel_spec hxp.1 (by omega : sv.pre x ≤ sv.pre x + stPre.subSz x - 1)
    have hys := svInlabel_spec hyp.1 (by omega : sv.pre y ≤ sv.pre y + stPre.subSz y - 1)
    have hd := hdisj x y hneither.1 hneither.2
    rw [hinl_eq x, hinl_eq y] at heq
    rcases hd with h1 | h2 <;> omega
  have hanc_trans : ∀ x y w : Fin n, t.IsAncestor x y → t.IsAncestor y w → t.IsAncestor x w := by
    intro x y w hxy hyw
    rw [hanc_iff] at hyw ⊢
    have hn := hnest x y hxy
    omega
  set Iu := sv.inl u
  set Iv := sv.inl v
  set b := cbtLCA Iu Iv
  set kb := ctz b
  set common := (sv.asc u &&& sv.asc v) >>> kb
  set j := kb + ctz common
  have hb := cbtLCA_spec (hinl_pos u) (hinl_pos v)
  have hIz_b : cbtAnc (sv.inl z) b := hb.2.2 (sv.inl z) (hanc_cbt z u hz.1) (hanc_cbt z v hz.2.1)
  have hkb_le : kb ≤ ctz (sv.inl z) := hIz_b.2.2.1
  have hcommon_bit : ∀ d, common.testBit d = true ↔
      (∃ w₁, t.IsAncestor w₁ u ∧ ctz (sv.inl w₁) = kb + d) ∧
      (∃ w₂, t.IsAncestor w₂ v ∧ ctz (sv.inl w₂) = kb + d) := by
    intro d
    simp only [common, Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true, hasc_bit]
  have hctz_common : ctz common = ctz (sv.inl z) - kb := by
    apply ctz_eq_of_testBit
    · rw [hcommon_bit, show kb + (ctz (sv.inl z) - kb) = ctz (sv.inl z) by omega]
      exact ⟨⟨z, hz.1, rfl⟩, ⟨z, hz.2.1, rfl⟩⟩
    · intro d hd
      by_contra htrue
      have htrue' : common.testBit d = true := Bool.eq_true_of_not_eq_false htrue
      rcases (hcommon_bit d).mp htrue' with ⟨⟨w₁, hw1u, hw1k⟩, ⟨w₂, hw2v, hw2k⟩⟩
      have hb_w1 : cbtAnc (sv.inl w₁) b := by
        have h1 := hanc_cbt w₁ u hw1u
        have h2 := hb.1
        refine ⟨h1.1, h2.1, by omega, ?_⟩
        apply Nat.eq_of_testBit_eq
        intro i
        have h1i := congrArg (fun n ↦ n.testBit i) h1.2.2.2
        have h2i := congrArg (fun n ↦ n.testBit (ctz (sv.inl w₁) - ctz b + i)) h2.2.2.2
        simp only [Nat.testBit_shiftRight] at h1i h2i ⊢
        rw [show ctz b + 1 + (ctz (sv.inl w₁) - ctz b + i) =
          ctz (sv.inl w₁) + 1 + i by omega] at h2i
        exact h1i.trans h2i.symm
      have hb_w2 : cbtAnc (sv.inl w₂) b := by
        have h1 := hanc_cbt w₂ v hw2v
        have h2 := hb.2.1
        refine ⟨h1.1, h2.1, by omega, ?_⟩
        apply Nat.eq_of_testBit_eq
        intro i
        have h1i := congrArg (fun n ↦ n.testBit i) h1.2.2.2
        have h2i := congrArg (fun n ↦ n.testBit (ctz (sv.inl w₂) - ctz b + i)) h2.2.2.2
        simp only [Nat.testBit_shiftRight] at h1i h2i ⊢
        rw [show ctz b + 1 + (ctz (sv.inl w₂) - ctz b + i) =
          ctz (sv.inl w₂) + 1 + i by omega] at h2i
        exact h1i.trans h2i.symm
      have hinl_eq12 : sv.inl w₁ = sv.inl w₂ :=
        (cbtAncAt_eq_of_cbtAnc hb_w1 hw1k).trans (cbtAncAt_eq_of_cbtAnc hb_w2 hw2k).symm
      rcases heq_inl_comp w₁ w₂ hinl_eq12 with h12 | h21
      · have hw1_z : t.IsAncestor w₁ z := hz.2.2 w₁ hw1u (hanc_trans w₁ w₂ v h12 hw2v)
        have := (hanc_cbt w₁ z hw1_z).2.2.1
        omega
      · have hw2_z : t.IsAncestor w₂ z := hz.2.2 w₂ (hanc_trans w₂ w₁ u h21 hw1u) hw2v
        have := (hanc_cbt w₂ z hw2_z).2.2.1
        omega
  have hj_eq : j = ctz (sv.inl z) := by omega
  have hIz_eq : cbtAncAt Iu j = sv.inl z :=
    (cbtAncAt_eq_of_cbtAnc (hanc_cbt z u hz.1) hj_eq.symm).symm
  have hfind : ∀ x : Fin n, t.IsAncestor z x →
      let xHat :=
        if sv.inl x = sv.inl z then x
        else
          let l := Nat.log 2 (sv.asc x % 2 ^ ctz (sv.inl z))
          let Iw := cbtAncAt (sv.inl x) l
          match sv.head Iw with
          | some w0 => (sv.par w0).getD x
          | none => x
      t.IsAncestor z xHat ∧ t.IsAncestor xHat x ∧ sv.inl xHat = sv.inl z ∧
        ∀ w, t.IsAncestor w x → sv.inl w = sv.inl z → t.IsAncestor w xHat := by
    intro x hzx xHat
    by_cases heq : sv.inl x = sv.inl z
    · have hxH : xHat = x := by simp [xHat, heq]
      rw [hxH]
      exact ⟨hzx, IdxBinTree.isAncestor_refl (hw.2 x), heq, fun w hwx _ ↦ hwx⟩
    · have hxH : xHat =
          let l := Nat.log 2 (sv.asc x % 2 ^ ctz (sv.inl z))
          let Iw := cbtAncAt (sv.inl x) l
          match sv.head Iw with
          | some w0 => (sv.par w0).getD x
          | none => x := by simp [xHat, heq]
      have hcbt_zx := hanc_cbt z x hzx
      have hctz_lt : ctz (sv.inl x) < ctz (sv.inl z) := by
        have hle := hcbt_zx.2.2.1
        by_contra hge
        have hceq : ctz (sv.inl x) = ctz (sv.inl z) := by omega
        have hrefl_x : cbtAnc (sv.inl x) (sv.inl x) :=
          ⟨hinl_pos x, hinl_pos x, le_rfl, rfl⟩
        have heq' : sv.inl x = sv.inl z :=
          (cbtAncAt_eq_of_cbtAnc hrefl_x rfl).trans
          (by rw [hceq]; exact (cbtAncAt_eq_of_cbtAnc hcbt_zx rfl).symm)
        exact heq heq'
      set rem := sv.asc x % 2 ^ ctz (sv.inl z)
      have hrem_bit : ∀ k, rem.testBit k = true ↔
          k < ctz (sv.inl z) ∧ ∃ w, t.IsAncestor w x ∧ ctz (sv.inl w) = k := by
        intro k
        simp only [rem, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, hasc_bit]
      have hrem_pos : 0 < rem := by
        by_contra h0
        have : rem = 0 := by omega
        have hbt := (hrem_bit (ctz (sv.inl x))).mpr
          ⟨hctz_lt, x, IdxBinTree.isAncestor_refl (hw.2 x), rfl⟩
        rw [this] at hbt; simp at hbt
      set l := Nat.log 2 rem
      have hl_lt : l < ctz (sv.inl z) := by
        have h1 : rem < 2 ^ ctz (sv.inl z) := Nat.mod_lt _ (Nat.two_pow_pos _)
        exact (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr h1
      have hl_bit : rem.testBit l = true := by
        by_contra hf
        have hf' : rem.testBit l = false := Bool.eq_false_iff.mpr hf
        have hge : 2 ^ l ≤ rem := Nat.pow_log_le_self 2 (by omega)
        have hlt_succ : rem < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega) rem
        have hmod : rem % 2 ^ l = rem := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_mod_two_pow]
          by_cases hi : i < l
          · simp [hi]
          · simp only [hi, decide_false, Bool.false_and]
            by_cases hil : i = l
            · subst hil; exact hf'.symm
            · exact (Nat.testBit_eq_false_of_lt
                (lt_of_lt_of_le hlt_succ (Nat.pow_le_pow_right (by omega) (by omega)))).symm
        have := Nat.mod_lt rem (Nat.two_pow_pos l)
        omega
      have hl_max : ∀ k, l < k → k < ctz (sv.inl z) → rem.testBit k = false := by
        intro k hlk _
        have hlt_succ : rem < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega) rem
        exact Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hlt_succ (Nat.pow_le_pow_right (by omega) hlk))
      rcases (hrem_bit l).mp hl_bit with ⟨_, w, hwx, hwl⟩
      set Iw := cbtAncAt (sv.inl x) l
      have hIw_eq : sv.inl w = Iw := cbtAncAt_eq_of_cbtAnc (hanc_cbt w x hwx) hwl
      have hex_top : ∃ w0, t.IsAncestor w0 w ∧ sv.inl w0 = Iw ∧
          ∀ a, t.IsAncestor a w0 → sv.inl a = Iw → a = w0 := by
        let S : Finset (Fin n) :=
          Finset.univ.filter (fun a : Fin n ↦ t.IsAncestor a w ∧ sv.inl a = Iw)
        have hSne : S.Nonempty := ⟨w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, IdxBinTree.isAncestor_refl (hw.2 w), hIw_eq⟩⟩
        rcases Finset.exists_min_image S sv.pre hSne with ⟨w0, hw0S, hmin⟩
        rcases Finset.mem_filter.mp hw0S with ⟨_, hw0w, hw0I⟩
        refine ⟨w0, hw0w, hw0I, fun a haw0 haI ↦ ?_⟩
        have haS : a ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, hanc_trans a w0 w haw0 hw0w, haI⟩
        have h1 := hmin a haS
        have h2 := (hanc_iff a w0).mp haw0
        exact hpre_inj a w0 (by omega)
      rcases hex_top with ⟨w0, hw0w, hw0I, hw0_top⟩
      have hhead : sv.head Iw = some w0 := by
        have hne0 : svInlabel (stPre.pre w0) (stPre.pre w0 + stPre.subSz w0 - 1) ≠ 0 := by
          have h1 : svInlabel (stPre.pre w0) (stPre.pre w0 + stPre.subSz w0 - 1) = sv.inl w0 :=
            (hinl_eq w0).symm
          have h2 := hinl_pos w0
          omega
        have htop' : ∀ a, t.IsAncestor a w0 →
            svInlabel (stPre.pre a) (stPre.pre a + stPre.subSz a - 1) =
              svInlabel (stPre.pre w0) (stPre.pre w0 + stPre.subSz w0 - 1) → a = w0 := by
          intro a ha haI
          have ha' : sv.inl a = sv.inl w0 := by rw [hinl_eq a, hinl_eq w0]; exact haI
          exact hw0_top a ha (ha'.trans hw0I)
        have hspec := hinl.2.2.2.2 w0 (hw.2 w0) hne0 htop'
        have hIw_eq2 : svInlabel (stPre.pre w0) (stPre.pre w0 + stPre.subSz w0 - 1) = Iw :=
          (hinl_eq w0).symm.trans hw0I
        dsimp only at hspec
        rw [hIw_eq2] at hspec
        exact hspec
      have hw0_par : ∃ p, sv.par w0 = some p ∧ t.IsAncestor p w0 ∧ p ≠ w0 ∧
          ∀ a, t.IsAncestor a w0 → a = w0 ∨ t.IsAncestor a p := by
        rcases hpar_spec w0 with ⟨_, hall⟩ | hp
        · have hw0z := hall z
          have h1 := (hanc_cbt w0 z hw0z).2.2.1
          rw [hw0I, ← hIw_eq, hwl] at h1
          omega
        · exact hp
      rcases hw0_par with ⟨p, hpar_w0, hpw0, hpne, hpmax⟩
      have hxH_eq : xHat = p := by
        rw [hxH]
        change (match sv.head Iw with | some w0 => (sv.par w0).getD x | none => x) = p
        rw [hhead]
        dsimp only
        rw [hpar_w0]
        rfl
      rw [hxH_eq]
      have hpx : t.IsAncestor p x := hanc_trans p w0 x hpw0 (hanc_trans w0 w x hw0w hwx)
      have hzw0 : t.IsAncestor z w0 := by
        have hw0x := hanc_trans w0 w x hw0w hwx
        have hcomp : t.IsAncestor z w0 ∨ t.IsAncestor w0 z := by
          by_contra hn
          push Not at hn
          have hd := hdisj z w0 hn.1 hn.2
          have h1 := (hanc_iff z x).mp hzx
          have h2 := (hanc_iff w0 x).mp hw0x
          rcases hd with h3 | h4 <;> omega
        rcases hcomp with h1 | h2
        · exact h1
        · have := (hanc_cbt w0 z h2).2.2.1
          rw [hw0I, ← hIw_eq, hwl] at this
          omega
      have hzp : t.IsAncestor z p := by
        rcases hpmax z hzw0 with rfl | h1
        · rw [hw0I, ← hIw_eq, hwl] at hl_lt; omega
        · exact h1
      have hp_ctz_gt : l < ctz (sv.inl p) := by
        have h1 := (hanc_cbt p w0 hpw0).2.2.1
        rw [hw0I, ← hIw_eq, hwl] at h1
        by_contra hle
        have hceq : ctz (sv.inl p) = l := by omega
        have hpI : sv.inl p = Iw := cbtAncAt_eq_of_cbtAnc (hanc_cbt p x hpx) hceq
        exact hpne (hw0_top p hpw0 hpI)
      have hp_ctz_eq : ctz (sv.inl p) = ctz (sv.inl z) := by
        have hle := (hanc_cbt z p hzp).2.2.1
        by_contra hne
        have hlt : ctz (sv.inl p) < ctz (sv.inl z) := by omega
        have htf := hl_max (ctz (sv.inl p)) hp_ctz_gt hlt
        have htr := (hrem_bit (ctz (sv.inl p))).mpr ⟨hlt, p, hpx, rfl⟩
        rw [htr] at htf
        exact Bool.noConfusion htf
      have hp_inl : sv.inl p = sv.inl z := by
        have h1 := cbtAncAt_eq_of_cbtAnc (hanc_cbt p x hpx) hp_ctz_eq
        have h2 := cbtAncAt_eq_of_cbtAnc hcbt_zx rfl
        exact h1.trans h2.symm
      refine ⟨hzp, hpx, hp_inl, ?_⟩
      intro a hax haI
      have hw0x := hanc_trans w0 w x hw0w hwx
      have hcomp : t.IsAncestor a w0 ∨ t.IsAncestor w0 a := by
        by_contra hn
        push Not at hn
        have hd := hdisj a w0 hn.1 hn.2
        have h1 := (hanc_iff a x).mp hax
        have h2 := (hanc_iff w0 x).mp hw0x
        rcases hd with h3 | h4 <;> omega
      rcases hcomp with haw0 | hw0a
      · rcases hpmax a haw0 with rfl | hap
        · rw [hw0I, ← hIw_eq] at haI
          have := congrArg ctz haI
          rw [hwl] at this; omega
        · exact hap
      · have := (hanc_cbt w0 a hw0a).2.2.1
        rw [hw0I, ← hIw_eq, hwl, haI] at this; omega
  have hxF := hfind u hz.1
  have hyF := hfind v hz.2.1
  set xHat := if sv.inl u = sv.inl z then u
    else
      let l := Nat.log 2 (sv.asc u % 2 ^ ctz (sv.inl z))
      let Iw := cbtAncAt (sv.inl u) l
      match sv.head Iw with
      | some w0 => (sv.par w0).getD u
      | none => u
  set yHat := if sv.inl v = sv.inl z then v
    else
      let l := Nat.log 2 (sv.asc v % 2 ^ ctz (sv.inl z))
      let Iw := cbtAncAt (sv.inl v) l
      match sv.head Iw with
      | some w0 => (sv.par w0).getD v
      | none => v
  have hq_eq : sv.query u v = if sv.pre xHat ≤ sv.pre yHat then xHat else yHat := by
    unfold query
    have hx_eq : (if Iu = cbtAncAt Iu j then u
        else
          let l := Nat.log 2 (sv.asc u % 2 ^ j)
          let Iw := cbtAncAt Iu l
          match sv.head Iw with
          | some w0 => (sv.par w0).getD u
          | none => u) = xHat := by
      rw [hIz_eq, hj_eq]
    have hy_eq : (if Iv = cbtAncAt Iu j then v
        else
          let l := Nat.log 2 (sv.asc v % 2 ^ j)
          let Iw := cbtAncAt Iv l
          match sv.head Iw with
          | some w0 => (sv.par w0).getD v
          | none => v) = yHat := by
      rw [hIz_eq, hj_eq]
    change (let xh := if Iu = cbtAncAt Iu j then u
        else
          let l := Nat.log 2 (sv.asc u % 2 ^ j)
          let Iw := cbtAncAt Iu l
          match sv.head Iw with
          | some w0 => (sv.par w0).getD u
          | none => u
      let yh := if Iv = cbtAncAt Iu j then v
        else
          let l := Nat.log 2 (sv.asc v % 2 ^ j)
          let Iw := cbtAncAt Iv l
          match sv.head Iw with
          | some w0 => (sv.par w0).getD v
          | none => v
      if sv.pre xh ≤ sv.pre yh then xh else yh) = _
    dsimp only
    rw [hx_eq, hy_eq]
  rw [hq_eq]
  have hxy_comp : t.IsAncestor xHat yHat ∨ t.IsAncestor yHat xHat :=
    heq_inl_comp xHat yHat (hxF.2.2.1.trans hyF.2.2.1.symm)
  split_ifs with hle
  · have hxy : t.IsAncestor xHat yHat := by
      rcases hxy_comp with h1 | h2
      · exact h1
      · have h2p := (hanc_iff yHat xHat).mp h2
        have heq := hpre_inj xHat yHat (by omega)
        rw [heq]; exact IdxBinTree.isAncestor_refl (hw.2 yHat)
    have hxv : t.IsAncestor xHat v := hanc_trans xHat yHat v hxy hyF.2.1
    have hxz : t.IsAncestor xHat z := hz.2.2 xHat hxF.2.1 hxv
    have h1 := (hanc_iff z xHat).mp hxF.1
    have h2 := (hanc_iff xHat z).mp hxz
    exact hpre_inj xHat z (by omega)
  · have hyx : t.IsAncestor yHat xHat := by
      rcases hxy_comp with h1 | h2
      · have h1p := (hanc_iff xHat yHat).mp h1
        omega
      · exact h2
    have hyu : t.IsAncestor yHat u := hanc_trans yHat xHat u hyx hxF.2.1
    have hyz : t.IsAncestor yHat z := hz.2.2 yHat hyu hyF.2.1
    have h1 := (hanc_iff z yHat).mp hyF.1
    have h2 := (hanc_iff yHat z).mp hyz
    exact hpre_inj yHat z (by omega)

end SVLCA

end

end Papers.arxiv_2506_20107
