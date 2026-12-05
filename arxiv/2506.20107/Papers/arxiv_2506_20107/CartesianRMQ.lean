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

public import Papers.arxiv_2506_20107.LCA
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Cartesian Tree Construction and `O(1)` Range Maximum Queries (RMQ)

This module formalizes Vuillemin's (1980) monotone-stack linear-time Cartesian tree construction
paired with Schieber–Vishkin (`SVLCA`) `O(1)`-time LCA queries to obtain an `O(n)`-preprocessing,
`O(1)`-query range maximum query (`RMQIndex`) data structure, as used in Appendix B
(`thm:SymCPD_lineartime`, `main.tex:960-962`):
- `buildCartesianTree`: builds a max-heap BST on `vals : Fin n → ℕ` in `2 * n + 1` stack ops.
- `RMQIndex.build` / `RMQIndex.query`: `6 * n + 3` preprocessing ops, `O(1)` argmax queries on
  every interval `[l, r]` (`RMQIndex.query_spec`).
-/

namespace Papers.arxiv_2506_20107

public section

/-- Pop elements strictly smaller than `v` from the right-spine stack, assembling them into the
left subtree of the incoming element. -/
private def popSmaller {n : ℕ} (vals : Fin n → ℕ) (v : ℕ) :
    List (Fin n × IdxBinTree n) → IdxBinTree n → ℕ →
      List (Fin n × IdxBinTree n) × IdxBinTree n × ℕ
  | [], acc, ops => ([], acc, ops + 1)
  | (x, lx) :: rest, acc, ops =>
    if vals x < v then
      popSmaller vals v rest (.node x lx acc) (ops + 1)
    else
      ((x, lx) :: rest, acc, ops + 1)

private def drainStack {n : ℕ} :
    List (Fin n × IdxBinTree n) → IdxBinTree n → ℕ → IdxBinTree n × ℕ
  | [], acc, ops => (acc, ops + 1)
  | (x, lx) :: rest, acc, ops => drainStack rest (.node x lx acc) (ops + 1)

private def cartesianLoop {n : ℕ} (vals : Fin n → ℕ) :
    ∀ k : ℕ, k ≤ n → List (Fin n × IdxBinTree n) → ℕ → List (Fin n × IdxBinTree n) × ℕ
  | 0, _, stk, ops => (stk, ops)
  | k + 1, hk, stk, ops =>
    let (stk0, ops0) := cartesianLoop vals k (by omega) stk ops
    let i : Fin n := ⟨k, by omega⟩
    let (stk1, leftT, ops1) := popSmaller vals (vals i) stk0 .leaf ops0
    ((i, leftT) :: stk1, ops1)

/-- Build a max-heap Cartesian tree on `vals : Fin n → ℕ` in `O(n)` time (`2 * n + 1` ops). -/
def buildCartesianTree {n : ℕ} (vals : Fin n → ℕ) : IdxBinTree n × ℕ :=
  let (stk, ops1) := cartesianLoop vals n le_rfl [] 0
  drainStack stk .leaf ops1

/-- Max-heap invariant on an `IdxBinTree`. -/
def IsMaxHeap {n : ℕ} (vals : Fin n → ℕ) : IdxBinTree n → Prop
  | .leaf => True
  | .node id l r =>
    (∀ x, l.Mem x → vals x ≤ vals id) ∧
    (∀ x, r.Mem x → vals x ≤ vals id) ∧
    IsMaxHeap vals l ∧ IsMaxHeap vals r

/-- BST-order invariant: all left descendants have strictly smaller index, all right descendants
have strictly larger index. -/
def IsBST {n : ℕ} : IdxBinTree n → Prop
  | .leaf => True
  | .node id l r =>
    (∀ x, l.Mem x → x.1 < id.1) ∧
    (∀ x, r.Mem x → id.1 < x.1) ∧
    IsBST l ∧ IsBST r

private theorem isBST_preorder_nodup {n : ℕ} {t : IdxBinTree n} (hb : IsBST t) :
    t.preorder.Nodup := by
  induction t with
  | leaf => simp [IdxBinTree.preorder_leaf]
  | node id l r ihl ihr =>
    rcases hb with ⟨hL, hR, hbL, hbR⟩
    simp only [IdxBinTree.preorder_node, List.nodup_cons, List.mem_append, not_or,
      List.nodup_append]
    refine ⟨⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, ihl hbL, ihr hbR, fun x hx y hy hxy ↦ ?_⟩
    · have := hL id (IdxBinTree.mem_iff_mem_preorder.mpr hm); omega
    · have := hR id (IdxBinTree.mem_iff_mem_preorder.mpr hm); omega
    · subst hxy
      have h1 := hL x (IdxBinTree.mem_iff_mem_preorder.mpr hx)
      have h2 := hR x (IdxBinTree.mem_iff_mem_preorder.mpr hy)
      omega

private theorem isBST_lca_rmq {n : ℕ} {vals : Fin n → ℕ} {t : IdxBinTree n}
    (hb : IsBST t) (hh : IsMaxHeap vals t)
    {u v w : Fin n} (huv : u.1 ≤ v.1)
    (hw : t.IsAncestor w u ∧ t.IsAncestor w v ∧
      ∀ z, t.IsAncestor z u → t.IsAncestor z v → t.IsAncestor z w) :
    u.1 ≤ w.1 ∧ w.1 ≤ v.1 ∧
      ∀ j : Fin n, t.Mem j → u.1 ≤ j.1 → j.1 ≤ v.1 → vals j ≤ vals w := by
  induction t with
  | leaf => exact hw.1.elim
  | node id l r ihl ihr =>
    rcases hb with ⟨hL, hR, hbL, hbR⟩
    rcases hh with ⟨hmL, hmR, hhL, hhR⟩
    have hnotL_id : ¬ l.Mem id := fun h ↦ by have := hL id h; omega
    have hnotR_id : ¬ r.Mem id := fun h ↦ by have := hR id h; omega
    have hLR : ∀ x, l.Mem x → ¬ r.Mem x := fun x hx hy ↦ by
      have := hL x hx; have := hR x hy; omega
    have hRL : ∀ x, r.Mem x → ¬ l.Mem x := fun x hx hy ↦ hLR x hy hx
    rcases hw with ⟨hwu, hwv, hmax⟩
    rcases hwu with ⟨rfl, hu⟩ | hwuL | hwuR
    · have hmem_le : ∀ j : Fin n, (IdxBinTree.node w l r).Mem j → vals j ≤ vals w := by
        rintro j (rfl | hjL | hjR)
        · exact le_rfl
        · exact hmL j hjL
        · exact hmR j hjR
      rcases hu with rfl | huL | huR
      · exact ⟨le_rfl, huv, fun j hj _ _ ↦ hmem_le j hj⟩
      · have hu_lt : u.1 < w.1 := hL u huL
        rcases hwv with ⟨_, rfl | hvL | hvR⟩ | hwvL | hwvR
        · exact ⟨le_of_lt hu_lt, le_rfl, fun j hj _ _ ↦ hmem_le j hj⟩
        · have hsome := IdxBinTree.lcaOpt_isSome_iff.mpr ⟨huL, hvL⟩
          cases hopt : l.lcaOpt u v with
          | none => rw [hopt] at hsome; simp at hsome
          | some wl =>
            have hspec := (IdxBinTree.lcaOpt_eq_some_iff (isBST_preorder_nodup hbL)).mp hopt
            have hanc := hmax wl (Or.inr (Or.inl hspec.1)) (Or.inr (Or.inl hspec.2.1))
            rcases hanc with ⟨rfl, _⟩ | hL' | hR'
            · exact (hnotL_id (IdxBinTree.isAncestor_mem_left hspec.1)).elim
            · exact (hnotL_id (IdxBinTree.isAncestor_mem_right hL')).elim
            · exact (hLR wl (IdxBinTree.isAncestor_mem_left hspec.1)
                (IdxBinTree.isAncestor_mem_left hR')).elim
        · exact ⟨le_of_lt hu_lt, le_of_lt (hR v hvR), fun j hj _ _ ↦ hmem_le j hj⟩
        · exact (hnotL_id (IdxBinTree.isAncestor_mem_left hwvL)).elim
        · exact (hnotR_id (IdxBinTree.isAncestor_mem_left hwvR)).elim
      · have hu_gt : w.1 < u.1 := hR u huR
        have hv_gt : w.1 < v.1 := lt_of_lt_of_le hu_gt huv
        have hvR : r.Mem v := by
          rcases IdxBinTree.isAncestor_mem_right hwv with rfl | hvL | hvR
          · omega
          · have := hL v hvL; omega
          · exact hvR
        have hsome := IdxBinTree.lcaOpt_isSome_iff.mpr ⟨huR, hvR⟩
        cases hopt : r.lcaOpt u v with
        | none => rw [hopt] at hsome; simp at hsome
        | some wr =>
          have hspec := (IdxBinTree.lcaOpt_eq_some_iff (isBST_preorder_nodup hbR)).mp hopt
          have hanc := hmax wr (Or.inr (Or.inr hspec.1)) (Or.inr (Or.inr hspec.2.1))
          rcases hanc with ⟨rfl, _⟩ | hL' | hR'
          · exact (hnotR_id (IdxBinTree.isAncestor_mem_left hspec.1)).elim
          · exact (hRL wr (IdxBinTree.isAncestor_mem_left hspec.1)
              (IdxBinTree.isAncestor_mem_left hL')).elim
          · exact (hnotR_id (IdxBinTree.isAncestor_mem_right hR')).elim
    · rcases hwv with ⟨rfl, _⟩ | hwvL | hwvR
      · exact (hnotL_id (IdxBinTree.isAncestor_mem_left hwuL)).elim
      · have hrec := ihl hbL hhL ⟨hwuL, hwvL, fun z hzu hzv ↦ by
          have hanc := hmax z (Or.inr (Or.inl hzu)) (Or.inr (Or.inl hzv))
          rcases hanc with ⟨rfl, _⟩ | hL' | hR'
          · exact (hnotL_id (IdxBinTree.isAncestor_mem_left hzu)).elim
          · exact hL'
          · exact (hLR z (IdxBinTree.isAncestor_mem_left hzu)
              (IdxBinTree.isAncestor_mem_left hR')).elim⟩
        refine ⟨hrec.1, hrec.2.1, fun j hj huj hjv ↦ ?_⟩
        have hv_lt : v.1 < id.1 := hL v (IdxBinTree.isAncestor_mem_right hwvL)
        rcases hj with rfl | hjL | hjR
        · omega
        · exact hrec.2.2 j hjL huj hjv
        · have := hR j hjR; omega
      · exact (hLR w (IdxBinTree.isAncestor_mem_left hwuL)
          (IdxBinTree.isAncestor_mem_left hwvR)).elim
    · rcases hwv with ⟨rfl, _⟩ | hwvL | hwvR
      · exact (hnotR_id (IdxBinTree.isAncestor_mem_left hwuR)).elim
      · exact (hRL w (IdxBinTree.isAncestor_mem_left hwuR)
          (IdxBinTree.isAncestor_mem_left hwvL)).elim
      · have hrec := ihr hbR hhR ⟨hwuR, hwvR, fun z hzu hzv ↦ by
          have hanc := hmax z (Or.inr (Or.inr hzu)) (Or.inr (Or.inr hzv))
          rcases hanc with ⟨rfl, _⟩ | hL' | hR'
          · exact (hnotR_id (IdxBinTree.isAncestor_mem_left hzu)).elim
          · exact (hRL z (IdxBinTree.isAncestor_mem_left hzu)
              (IdxBinTree.isAncestor_mem_left hL')).elim
          · exact hR'⟩
        refine ⟨hrec.1, hrec.2.1, fun j hj huj hjv ↦ ?_⟩
        have hu_gt : id.1 < u.1 := hR u (IdxBinTree.isAncestor_mem_right hwuR)
        rcases hj with rfl | hjL | hjR
        · omega
        · have := hL j hjL; omega
        · exact hrec.2.2 j hjR huj hjv

/-- Stack invariant for monotone-stack Cartesian tree construction:
`StackInv vals lo hi stk` means `stk` represents a right-spine chain covering `[lo, hi)`. -/
private inductive StackInv {n : ℕ} (vals : Fin n → ℕ) :
    ℕ → ℕ → List (Fin n × IdxBinTree n) → Prop
  | nil (lo : ℕ) : StackInv vals lo lo []
  | cons {lo mid : ℕ} {x : Fin n} {lx : IdxBinTree n} {rest : List (Fin n × IdxBinTree n)}
      (hlo : lo ≤ mid) (hmid : mid ≤ x.1)
      (hrest : StackInv vals lo mid rest)
      (hl_mem : ∀ y, lx.Mem y ↔ mid ≤ y.1 ∧ y.1 < x.1)
      (hl_bst : IsBST lx)
      (hl_heap : IsMaxHeap vals lx)
      (hl_val : ∀ y, lx.Mem y → vals y ≤ vals x)
      (hchain : ∀ y ly, (y, ly) ∈ rest → vals x ≤ vals y) :
      StackInv vals lo (x.1 + 1) ((x, lx) :: rest)

private theorem popSmaller_spec {n : ℕ} (vals : Fin n → ℕ) (v : ℕ)
    (stk : List (Fin n × IdxBinTree n)) :
    ∀ {lo mid hi : ℕ} {acc : IdxBinTree n} {ops : ℕ},
      StackInv vals lo mid stk →
      (∀ y, acc.Mem y ↔ mid ≤ y.1 ∧ y.1 < hi) →
      mid ≤ hi → IsBST acc → IsMaxHeap vals acc →
      (∀ y, acc.Mem y → vals y < v) →
      (∀ x lx, (x, lx) ∈ stk → ∀ y, acc.Mem y → vals y ≤ vals x) →
      let res := popSmaller vals v stk acc ops
      ∃ mid', lo ≤ mid' ∧ mid' ≤ hi ∧
        StackInv vals lo mid' res.1 ∧
        (∀ y, res.2.1.Mem y ↔ mid' ≤ y.1 ∧ y.1 < hi) ∧
        IsBST res.2.1 ∧ IsMaxHeap vals res.2.1 ∧
        (∀ y, res.2.1.Mem y → vals y < v) ∧
        (∀ x lx, (x, lx) ∈ res.1 → v ≤ vals x) ∧
        res.2.2 + res.1.length = ops + stk.length + 1 := by
  induction stk with
  | nil =>
    intro lo mid hi acc ops hstk hmem hle hbst hheap hlt _
    cases hstk with
    | nil =>
      refine ⟨lo, le_rfl, hle, StackInv.nil lo, hmem, hbst, hheap, hlt, ?_, ?_⟩
      · intro _ _ h; simp [popSmaller] at h
      · simp [popSmaller]
  | cons hd rest ih =>
    rcases hd with ⟨x, lx⟩
    intro lo mid hi acc ops hstk hmem hle hbst hheap hlt hdom
    cases hstk with
    | cons hlo hmid hrest hl_mem hl_bst hl_heap hl_val hchain =>
      rename_i mid0
      simp only [popSmaller]
      split_ifs with hxv
      · have hacc_mem : ∀ y, (IdxBinTree.node x lx acc).Mem y ↔ mid0 ≤ y.1 ∧ y.1 < hi := by
          intro y
          simp only [IdxBinTree.mem_node, hl_mem, hmem]
          constructor
          · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
          · rintro ⟨h1, h2⟩
            by_cases hy : y.1 = x.1
            · exact Or.inl (Fin.ext hy)
            · rcases lt_or_gt_of_ne hy with h1' | h2'
              · exact Or.inr (Or.inl ⟨h1, h1'⟩)
              · exact Or.inr (Or.inr ⟨by omega, h2⟩)
        have hacc_bst : IsBST (.node x lx acc) :=
          ⟨fun y hy ↦ ((hl_mem y).mp hy).2, fun y hy ↦ by have := (hmem y).mp hy; omega,
            hl_bst, hbst⟩
        have hacc_heap : IsMaxHeap vals (.node x lx acc) :=
          ⟨hl_val, hdom x lx (List.mem_cons_self), hl_heap, hheap⟩
        have hacc_lt : ∀ y, (IdxBinTree.node x lx acc).Mem y → vals y < v := by
          rintro y (rfl | hyL | hyR)
          · exact hxv
          · exact lt_of_le_of_lt (hl_val y hyL) hxv
          · exact hlt y hyR
        have hacc_dom : ∀ z lz, (z, lz) ∈ rest →
            ∀ y, (IdxBinTree.node x lx acc).Mem y → vals y ≤ vals z := by
          intro z lz hz y hy
          have hxz := hchain z lz hz
          rcases hy with rfl | hyL | hyR
          · exact hxz
          · exact le_trans (hl_val y hyL) hxz
          · exact le_trans (hdom x lx (List.mem_cons_self) y hyR) hxz
        rcases ih (ops := ops + 1) hrest hacc_mem (by omega) hacc_bst hacc_heap hacc_lt hacc_dom
          with ⟨mid', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        refine ⟨mid', h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
        simp only [List.length_cons] at h9 ⊢
        omega
      · refine ⟨x.1 + 1, by omega, hle,
          StackInv.cons hlo hmid hrest hl_mem hl_bst hl_heap hl_val hchain,
          hmem, hbst, hheap, hlt, ?_, ?_⟩
        · intro z lz hz
          rcases List.mem_cons.mp hz with heq | hz'
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
          · exact le_trans (by omega) (hchain z lz hz')
        · simp only [List.length_cons]; omega

private theorem drainStack_spec {n : ℕ} (vals : Fin n → ℕ)
    (stk : List (Fin n × IdxBinTree n)) :
    ∀ {lo mid hi : ℕ} {acc : IdxBinTree n} {ops : ℕ},
      StackInv vals lo mid stk →
      (∀ y, acc.Mem y ↔ mid ≤ y.1 ∧ y.1 < hi) →
      mid ≤ hi → IsBST acc → IsMaxHeap vals acc →
      (∀ x lx, (x, lx) ∈ stk → ∀ y, acc.Mem y → vals y ≤ vals x) →
      let res := drainStack stk acc ops
      (∀ y, res.1.Mem y ↔ lo ≤ y.1 ∧ y.1 < hi) ∧
      IsBST res.1 ∧ IsMaxHeap vals res.1 ∧
      res.2 = ops + stk.length + 1 := by
  induction stk with
  | nil =>
    intro lo mid hi acc ops hstk hmem _ hbst hheap _
    cases hstk with
    | nil => exact ⟨hmem, hbst, hheap, by simp [drainStack]⟩
  | cons hd rest ih =>
    rcases hd with ⟨x, lx⟩
    intro lo mid hi acc ops hstk hmem hle hbst hheap hdom
    cases hstk with
    | cons hlo hmid hrest hl_mem hl_bst hl_heap hl_val hchain =>
      rename_i mid0
      simp only [drainStack]
      have hacc_mem : ∀ y, (IdxBinTree.node x lx acc).Mem y ↔ mid0 ≤ y.1 ∧ y.1 < hi := by
        intro y
        simp only [IdxBinTree.mem_node, hl_mem, hmem]
        constructor
        · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
        · rintro ⟨h1, h2⟩
          by_cases hy : y.1 = x.1
          · exact Or.inl (Fin.ext hy)
          · rcases lt_or_gt_of_ne hy with h1' | h2'
            · exact Or.inr (Or.inl ⟨h1, h1'⟩)
            · exact Or.inr (Or.inr ⟨by omega, h2⟩)
      have hacc_bst : IsBST (.node x lx acc) :=
        ⟨fun y hy ↦ ((hl_mem y).mp hy).2, fun y hy ↦ by have := (hmem y).mp hy; omega,
          hl_bst, hbst⟩
      have hacc_heap : IsMaxHeap vals (.node x lx acc) :=
        ⟨hl_val, hdom x lx (List.mem_cons_self), hl_heap, hheap⟩
      have hacc_dom : ∀ z lz, (z, lz) ∈ rest →
          ∀ y, (IdxBinTree.node x lx acc).Mem y → vals y ≤ vals z := by
        intro z lz hz y hy
        have hxz := hchain z lz hz
        rcases hy with rfl | hyL | hyR
        · exact hxz
        · exact le_trans (hl_val y hyL) hxz
        · exact le_trans (hdom x lx (List.mem_cons_self) y hyR) hxz
      have hrec := ih (ops := ops + 1) hrest hacc_mem (by omega) hacc_bst hacc_heap hacc_dom
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
      simp only [List.length_cons] at hrec ⊢
      omega

private theorem cartesianLoop_spec {n : ℕ} (vals : Fin n → ℕ) :
    ∀ k (hk : k ≤ n),
      let res := cartesianLoop vals k hk [] 0
      StackInv vals 0 k res.1 ∧ res.2 + res.1.length = 2 * k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨StackInv.nil 0, by simp [cartesianLoop]⟩
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    set prev := cartesianLoop vals k (by omega) [] 0
    have hpop := popSmaller_spec vals (vals ⟨k, by omega⟩) prev.1 hprev.1
      (acc := .leaf) (ops := prev.2) (hi := k)
      (by intro y; simp [IdxBinTree.mem_leaf]) le_rfl trivial trivial
      (by intro y hy; exact hy.elim) (by intro _ _ _ _ hy; exact hy.elim)
    rcases hpop with ⟨mid', hlo, hmid, hstk', hl_mem, hl_bst, hl_heap, hl_lt, hchain, hops⟩
    simp only [cartesianLoop]
    refine ⟨StackInv.cons hlo hmid hstk' hl_mem hl_bst hl_heap
      (fun y hy ↦ le_of_lt (hl_lt y hy)) hchain, ?_⟩
    set pop := popSmaller vals (vals ⟨k, by omega⟩) prev.1 .leaf prev.2
    have h2 : prev.2 + prev.1.length = 2 * k := hprev.2
    have h3 : pop.2.2 + pop.1.length = prev.2 + prev.1.length + 1 := hops
    change pop.2.2 + ((⟨k, by omega⟩, pop.2.1) :: pop.1).length = 2 * (k + 1)
    simp only [List.length_cons]
    omega

theorem buildCartesianTree_spec {n : ℕ} (vals : Fin n → ℕ) :
    let res := buildCartesianTree vals
    res.1.WellLabelled ∧ IsBST res.1 ∧ IsMaxHeap vals res.1 ∧ res.2 = 2 * n + 1 := by
  have hloop := cartesianLoop_spec vals n le_rfl
  set lp := cartesianLoop vals n le_rfl [] 0
  have hdrain := drainStack_spec vals lp.1 hloop.1 (acc := .leaf) (ops := lp.2) (hi := n)
    (by intro y; simp [IdxBinTree.mem_leaf]) le_rfl trivial trivial
    (by intro _ _ _ _ hy; exact hy.elim)
  refine ⟨⟨isBST_preorder_nodup hdrain.2.1, fun x ↦ (hdrain.1 x).mpr ⟨Nat.zero_le _, x.2⟩⟩,
    hdrain.2.1, hdrain.2.2.1, ?_⟩
  change (drainStack lp.1 .leaf lp.2).2 = 2 * n + 1
  have h1 := hloop.2; have h2 := hdrain.2.2.2; omega

/-- Linear-time-built RMQ index backed by a Cartesian tree + Schieber–Vishkin LCA. -/
structure RMQIndex (n : ℕ) where
  /-- Max-heap Cartesian tree over the input array. -/
  tree : IdxBinTree n
  /-- Precomputed Schieber–Vishkin `O(1)`-time LCA index on `tree`. -/
  lca : SVLCA n
  /-- Total preprocessing operations (Cartesian tree + SVLCA). -/
  buildOps : ℕ

namespace RMQIndex

/-- Build an `O(1)`-query range maximum query index on `vals : Fin n → ℕ` in `6 * n + 3` ops. -/
def build {n : ℕ} (vals : Fin n → ℕ) : RMQIndex n :=
  let (t, ctOps) := buildCartesianTree vals
  let sv := SVLCA.build t
  { tree := t, lca := sv, buildOps := ctOps + sv.buildOps }

/-- Query the argmax index in `[l, r]` (`l ≤ r < n`) in `O(1)` time. -/
def query {n : ℕ} (rmq : RMQIndex n) (l r : Fin n) : Fin n :=
  rmq.lca.query l r

theorem build_ops_eq {n : ℕ} (vals : Fin n → ℕ) :
    (build vals).buildOps = 6 * n + 3 := by
  have hct := buildCartesianTree_spec vals
  have hsv := SVLCA.buildOps_eq (buildCartesianTree vals).1 hct.1
  change (buildCartesianTree vals).2 + (SVLCA.build (buildCartesianTree vals).1).buildOps =
    6 * n + 3
  omega

theorem query_spec {n : ℕ} (vals : Fin n → ℕ) {l r : Fin n} (hlr : l.1 ≤ r.1) :
    let w := (build vals).query l r
    l.1 ≤ w.1 ∧ w.1 ≤ r.1 ∧ ∀ j : Fin n, l.1 ≤ j.1 → j.1 ≤ r.1 → vals j ≤ vals w := by
  have hct := buildCartesianTree_spec vals
  set t := (buildCartesianTree vals).1
  have hw_eq : (build vals).query l r = t.lca hct.1 l r := SVLCA.query_spec t hct.1 l r
  have hspec := hw_eq ▸ t.lca_spec hct.1 l r
  have hrmq := isBST_lca_rmq hct.2.1 hct.2.2.1 hlr hspec
  exact ⟨hrmq.1, hrmq.2.1, fun j hlj hjr ↦ hrmq.2.2 j (hct.1.2 j) hlj hjr⟩

end RMQIndex

end

end Papers.arxiv_2506_20107
