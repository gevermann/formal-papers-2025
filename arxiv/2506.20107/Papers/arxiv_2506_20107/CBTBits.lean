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

public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Indexed Binary Trees and Complete-Binary-Tree Bit Arithmetic

This module provides:
1. `IdxBinTree n`: binary trees with node labels in `Fin n`, `WellLabelled`, `IsAncestor`, and the
   tree-theoretic lowest common ancestor `IdxBinTree.lca` (`lca_spec`).
2. Bitwise complete-binary-tree primitives for Schieber–Vishkin (1988) `O(1)`-time LCA: trailing
   zero count `ctz`, dyadic inlabel `svInlabel`, CBT ancestor relation `cbtAnc`, `cbtLCA`, and
   `cbtAncAt`.
-/

namespace Papers.arxiv_2506_20107

public section

/-! ## Indexed Binary Trees and Tree-Theoretic LCA -/

/-- A binary tree whose internal nodes carry labels in `Fin n`. -/
inductive IdxBinTree (n : ℕ) where
  | leaf : IdxBinTree n
  | node (id : Fin n) (left right : IdxBinTree n) : IdxBinTree n

namespace IdxBinTree

/-- Number of nodes in an `IdxBinTree`. -/
@[expose] def size {n : ℕ} : IdxBinTree n → ℕ
  | .leaf => 0
  | .node _ l r => 1 + l.size + r.size

theorem size_leaf {n : ℕ} : (IdxBinTree.leaf : IdxBinTree n).size = 0 := rfl

theorem size_node {n : ℕ} (id : Fin n) (l r : IdxBinTree n) :
    (IdxBinTree.node id l r).size = 1 + l.size + r.size := rfl

/-- Preorder list of node labels. -/
@[expose] def preorder {n : ℕ} : IdxBinTree n → List (Fin n)
  | .leaf => []
  | .node id l r => id :: (l.preorder ++ r.preorder)

theorem preorder_leaf {n : ℕ} : (IdxBinTree.leaf : IdxBinTree n).preorder = [] := rfl

theorem preorder_node {n : ℕ} (id : Fin n) (l r : IdxBinTree n) :
    (IdxBinTree.node id l r).preorder = id :: (l.preorder ++ r.preorder) := rfl

/-- Inorder list of node labels. -/
@[expose] def inorder {n : ℕ} : IdxBinTree n → List (Fin n)
  | .leaf => []
  | .node id l r => l.inorder ++ [id] ++ r.inorder

/-- Computable Boolean membership test. -/
def memBool {n : ℕ} (x : Fin n) : IdxBinTree n → Bool
  | .leaf => false
  | .node id l r => (x == id) || l.memBool x || r.memBool x

/-- Membership of a node label in a tree. -/
@[expose] def Mem {n : ℕ} (x : Fin n) : IdxBinTree n → Prop
  | .leaf => False
  | .node id l r => x = id ∨ l.Mem x ∨ r.Mem x

theorem mem_leaf {n : ℕ} (x : Fin n) : (IdxBinTree.leaf : IdxBinTree n).Mem x ↔ False := Iff.rfl

theorem mem_node {n : ℕ} (x id : Fin n) (l r : IdxBinTree n) :
    (IdxBinTree.node id l r).Mem x ↔ x = id ∨ l.Mem x ∨ r.Mem x := Iff.rfl

theorem memBool_eq_true_iff {n : ℕ} {t : IdxBinTree n} {x : Fin n} :
    t.memBool x = true ↔ t.Mem x := by
  induction t with
  | leaf => simp [memBool, Mem]
  | node id l r ihl ihr =>
    simp only [memBool, Mem, Bool.or_eq_true, beq_iff_eq, ihl, ihr, or_assoc]

theorem mem_iff_mem_preorder {n : ℕ} {t : IdxBinTree n} {x : Fin n} :
    t.Mem x ↔ x ∈ t.preorder := by
  induction t with
  | leaf => simp [Mem, preorder]
  | node id l r ihl ihr =>
    simp [Mem, preorder, ihl, ihr]

theorem mem_iff_mem_inorder {n : ℕ} {t : IdxBinTree n} {x : Fin n} :
    t.Mem x ↔ x ∈ t.inorder := by
  induction t with
  | leaf => simp [Mem, inorder]
  | node id l r ihl ihr =>
    simp [Mem, inorder, ihl, ihr, or_left_comm]

theorem length_preorder {n : ℕ} (t : IdxBinTree n) : t.preorder.length = t.size := by
  induction t with
  | leaf => rfl
  | node _ l r ihl ihr => simp [preorder, size, ihl, ihr]; omega

theorem length_inorder {n : ℕ} (t : IdxBinTree n) : t.inorder.length = t.size := by
  induction t with
  | leaf => rfl
  | node _ l r ihl ihr => simp [inorder, size, ihl, ihr]; omega

/-- A tree is well-labelled on `Fin n` if every `i : Fin n` occurs in `t` and no label repeats. -/
@[expose] def WellLabelled {n : ℕ} (t : IdxBinTree n) : Prop :=
  t.preorder.Nodup ∧ ∀ i : Fin n, t.Mem i

theorem WellLabelled.size_eq {n : ℕ} {t : IdxBinTree n} (hw : t.WellLabelled) : t.size = n := by
  have hperm : t.preorder.Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup hw.1 (List.nodup_finRange n)]
    intro x
    simp [← mem_iff_mem_preorder, hw.2 x]
  rw [← length_preorder, hperm.length_eq, List.length_finRange]

/-- `IsAncestor u v t`: `u` is an ancestor of `v` in `t` (reflexive: `u = v` allowed). -/
@[expose] def IsAncestor {n : ℕ} (u v : Fin n) : IdxBinTree n → Prop
  | .leaf => False
  | .node id l r =>
    (u = id ∧ (v = id ∨ l.Mem v ∨ r.Mem v)) ∨ l.IsAncestor u v ∨ r.IsAncestor u v

theorem isAncestor_leaf {n : ℕ} (u v : Fin n) :
    (IdxBinTree.leaf : IdxBinTree n).IsAncestor u v ↔ False := Iff.rfl

theorem isAncestor_node {n : ℕ} (u v id : Fin n) (l r : IdxBinTree n) :
    (IdxBinTree.node id l r).IsAncestor u v ↔
      (u = id ∧ (v = id ∨ l.Mem v ∨ r.Mem v)) ∨ l.IsAncestor u v ∨ r.IsAncestor u v := Iff.rfl

/-- Tree-theoretic lowest common ancestor of `u` and `v` in `t`. -/
def lcaOpt {n : ℕ} (u v : Fin n) : IdxBinTree n → Option (Fin n)
  | .leaf => none
  | .node id l r =>
    match l.lcaOpt u v, r.lcaOpt u v with
    | some w, _ => some w
    | none, some w => some w
    | none, none =>
      if ((u == id) || l.memBool u || r.memBool u) &&
         ((v == id) || l.memBool v || r.memBool v) then some id else none

theorem isAncestor_mem_left {n : ℕ} {t : IdxBinTree n} {u v : Fin n} (h : t.IsAncestor u v) :
    t.Mem u := by
  induction t with
  | leaf => exact h.elim
  | node id l r ihl ihr =>
    rcases h with ⟨rfl, _⟩ | hl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

theorem isAncestor_mem_right {n : ℕ} {t : IdxBinTree n} {u v : Fin n} (h : t.IsAncestor u v) :
    t.Mem v := by
  induction t with
  | leaf => exact h.elim
  | node id l r ihl ihr =>
    rcases h with ⟨_, hv⟩ | hl | hr
    · exact hv
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

theorem isAncestor_refl {n : ℕ} {t : IdxBinTree n} {u : Fin n} (hu : t.Mem u) :
    t.IsAncestor u u := by
  induction t with
  | leaf => exact hu.elim
  | node id l r ihl ihr =>
    rcases hu with rfl | hl | hr
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

theorem isAncestor_antisymm {n : ℕ} {t : IdxBinTree n} (hnd : t.preorder.Nodup) {a b : Fin n}
    (hab : t.IsAncestor a b) (hba : t.IsAncestor b a) : a = b := by
  induction t with
  | leaf => exact hab.elim
  | node id l r ihl ihr =>
    simp only [preorder, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    rcases hab with ⟨rfl, _⟩ | habL | habR
    · rcases hba with ⟨rfl, _⟩ | hbaL | hbaR
      · rfl
      · exact (hnd.1.1 (mem_iff_mem_preorder.mp (isAncestor_mem_right hbaL))).elim
      · exact (hnd.1.2 (mem_iff_mem_preorder.mp (isAncestor_mem_right hbaR))).elim
    · rcases hba with ⟨rfl, _⟩ | hbaL | hbaR
      · exact (hnd.1.1 (mem_iff_mem_preorder.mp (isAncestor_mem_right habL))).elim
      · exact ihl hnd.2.1 habL hbaL
      · exact (hnd.2.2.2 a (mem_iff_mem_preorder.mp (isAncestor_mem_left habL))
          a (mem_iff_mem_preorder.mp (isAncestor_mem_right hbaR)) rfl).elim
    · rcases hba with ⟨rfl, _⟩ | hbaL | hbaR
      · exact (hnd.1.2 (mem_iff_mem_preorder.mp (isAncestor_mem_right habR))).elim
      · exact (hnd.2.2.2 a (mem_iff_mem_preorder.mp (isAncestor_mem_right hbaL))
          a (mem_iff_mem_preorder.mp (isAncestor_mem_left habR)) rfl).elim
      · exact ihr hnd.2.2.1 habR hbaR

theorem lcaOpt_isSome_iff {n : ℕ} {t : IdxBinTree n} {u v : Fin n} :
    (t.lcaOpt u v).isSome = true ↔ t.Mem u ∧ t.Mem v := by
  induction t with
  | leaf => simp [lcaOpt, Mem]
  | node id l r ihl ihr =>
    simp only [lcaOpt]
    cases hl : l.lcaOpt u v with
    | some a =>
      rw [hl] at ihl
      have hm := ihl.mp (by simp)
      simp [Mem, hm.1, hm.2]
    | none =>
      cases hr : r.lcaOpt u v with
      | some b =>
        rw [hr] at ihr
        have hm := ihr.mp (by simp)
        simp [Mem, hm.1, hm.2]
      | none =>
        have hcond :
            (((u == id) || l.memBool u || r.memBool u) &&
              ((v == id) || l.memBool v || r.memBool v)) = true ↔
            (IdxBinTree.node id l r).Mem u ∧ (IdxBinTree.node id l r).Mem v := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, memBool_eq_true_iff, Mem,
            or_assoc]
        split_ifs with h
        · simp [hcond.mp h]
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          exact fun hm ↦ h (hcond.mpr hm)

theorem lcaOpt_eq_some_iff {n : ℕ} {t : IdxBinTree n} (hnd : t.preorder.Nodup) {u v w : Fin n} :
    t.lcaOpt u v = some w ↔
      t.IsAncestor w u ∧ t.IsAncestor w v ∧
        ∀ z, t.IsAncestor z u → t.IsAncestor z v → t.IsAncestor z w := by
  induction t generalizing w with
  | leaf =>
    simp [lcaOpt, IsAncestor]
  | node id l r ihl ihr =>
    simp only [preorder, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    rcases hnd with ⟨⟨hidL, hidR⟩, hlnd, hrnd, hdisj⟩
    have hidL' : ¬ l.Mem id := fun h ↦ hidL (mem_iff_mem_preorder.mp h)
    have hidR' : ¬ r.Mem id := fun h ↦ hidR (mem_iff_mem_preorder.mp h)
    have hLR : ∀ x, l.Mem x → ¬ r.Mem x := fun x hx hy ↦
      hdisj x (mem_iff_mem_preorder.mp hx) x (mem_iff_mem_preorder.mp hy) rfl
    have hRL : ∀ x, r.Mem x → ¬ l.Mem x := fun x hx hy ↦ hLR x hy hx
    simp only [lcaOpt]
    cases hl : l.lcaOpt u v with
    | some wl =>
      have huvL : l.Mem u ∧ l.Mem v := lcaOpt_isSome_iff.mp (by rw [hl]; rfl)
      have hspecL := (ihl hlnd).mp hl
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨Or.inr (Or.inl hspecL.1), Or.inr (Or.inl hspecL.2.1), ?_⟩
        intro z hzu hzv
        rcases hzu with ⟨rfl, _⟩ | hzuL | hzuR
        · exact Or.inl ⟨rfl, Or.inr (Or.inl (isAncestor_mem_left hspecL.1))⟩
        · rcases hzv with ⟨rfl, _⟩ | hzvL | hzvR
          · exact (hidL' (isAncestor_mem_left hzuL)).elim
          · exact Or.inr (Or.inl (hspecL.2.2 z hzuL hzvL))
          · exact (hLR z (isAncestor_mem_left hzuL) (isAncestor_mem_left hzvR)).elim
        · exact (hLR u huvL.1 (isAncestor_mem_right hzuR)).elim
      · rintro ⟨hwu, hwv, hmax⟩
        have hanc := hmax wl (Or.inr (Or.inl hspecL.1)) (Or.inr (Or.inl hspecL.2.1))
        rcases hwu with ⟨rfl, _⟩ | hwuL | hwuR
        · rcases hanc with ⟨rfl, _⟩ | hL | hR
          · exact (hidL' (isAncestor_mem_left hspecL.1)).elim
          · exact (hidL' (isAncestor_mem_right hL)).elim
          · exact (hLR wl (isAncestor_mem_left hspecL.1) (isAncestor_mem_left hR)).elim
        · rcases hwv with ⟨rfl, _⟩ | hwvL | hwvR
          · exact (hidL' (isAncestor_mem_left hwuL)).elim
          · have h1 := hspecL.2.2 w hwuL hwvL
            rcases hanc with ⟨rfl, _⟩ | hancL | hancR
            · exact (hidL' (isAncestor_mem_left hspecL.1)).elim
            · exact isAncestor_antisymm hlnd hancL h1
            · exact (hLR wl (isAncestor_mem_left hspecL.1) (isAncestor_mem_left hancR)).elim
          · exact (hLR w (isAncestor_mem_left hwuL) (isAncestor_mem_left hwvR)).elim
        · exact (hLR u huvL.1 (isAncestor_mem_right hwuR)).elim
    | none =>
      have hnotL : ¬ (l.Mem u ∧ l.Mem v) := fun h ↦ by
        have := lcaOpt_isSome_iff.mpr h; rw [hl] at this; simp at this
      cases hr : r.lcaOpt u v with
      | some wr =>
        have huvR : r.Mem u ∧ r.Mem v := lcaOpt_isSome_iff.mp (by rw [hr]; rfl)
        have hspecR := (ihr hrnd).mp hr
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨Or.inr (Or.inr hspecR.1), Or.inr (Or.inr hspecR.2.1), ?_⟩
          intro z hzu hzv
          rcases hzu with ⟨rfl, _⟩ | hzuL | hzuR
          · exact Or.inl ⟨rfl, Or.inr (Or.inr (isAncestor_mem_left hspecR.1))⟩
          · exact (hRL u huvR.1 (isAncestor_mem_right hzuL)).elim
          · rcases hzv with ⟨rfl, _⟩ | hzvL | hzvR
            · exact (hidR' (isAncestor_mem_left hzuR)).elim
            · exact (hRL z (isAncestor_mem_left hzuR) (isAncestor_mem_left hzvL)).elim
            · exact Or.inr (Or.inr (hspecR.2.2 z hzuR hzvR))
        · rintro ⟨hwu, hwv, hmax⟩
          have hanc := hmax wr (Or.inr (Or.inr hspecR.1)) (Or.inr (Or.inr hspecR.2.1))
          rcases hwu with ⟨rfl, _⟩ | hwuL | hwuR
          · rcases hanc with ⟨rfl, _⟩ | hL | hR
            · exact (hidR' (isAncestor_mem_left hspecR.1)).elim
            · exact (hRL wr (isAncestor_mem_left hspecR.1) (isAncestor_mem_left hL)).elim
            · exact (hidR' (isAncestor_mem_right hR)).elim
          · exact (hRL u huvR.1 (isAncestor_mem_right hwuL)).elim
          · rcases hwv with ⟨rfl, _⟩ | hwvL | hwvR
            · exact (hidR' (isAncestor_mem_left hwuR)).elim
            · exact (hRL w (isAncestor_mem_left hwuR) (isAncestor_mem_left hwvL)).elim
            · have h1 := hspecR.2.2 w hwuR hwvR
              rcases hanc with ⟨rfl, _⟩ | hancL | hancR
              · exact (hidR' (isAncestor_mem_left hspecR.1)).elim
              · exact (hRL wr (isAncestor_mem_left hspecR.1) (isAncestor_mem_left hancL)).elim
              · exact isAncestor_antisymm hrnd hancR h1
      | none =>
        have hnotR : ¬ (r.Mem u ∧ r.Mem v) := fun h ↦ by
          have := lcaOpt_isSome_iff.mpr h; rw [hr] at this; simp at this
        have hcond :
            (((u == id) || l.memBool u || r.memBool u) &&
              ((v == id) || l.memBool v || r.memBool v)) = true ↔
            (u = id ∨ l.Mem u ∨ r.Mem u) ∧ (v = id ∨ l.Mem v ∨ r.Mem v) := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, memBool_eq_true_iff, or_assoc]
        split_ifs with hmem
        · have hmem' := hcond.mp hmem
          simp only [Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨Or.inl ⟨rfl, hmem'.1⟩, Or.inl ⟨rfl, hmem'.2⟩, ?_⟩
            intro z hzu hzv
            rcases hzu with ⟨rfl, _⟩ | hzuL | hzuR
            · exact Or.inl ⟨rfl, Or.inl rfl⟩
            · rcases hzv with ⟨rfl, _⟩ | hzvL | hzvR
              · exact (hidL' (isAncestor_mem_left hzuL)).elim
              · exact (hnotL ⟨isAncestor_mem_right hzuL, isAncestor_mem_right hzvL⟩).elim
              · exact (hLR z (isAncestor_mem_left hzuL) (isAncestor_mem_left hzvR)).elim
            · rcases hzv with ⟨rfl, _⟩ | hzvL | hzvR
              · exact (hidR' (isAncestor_mem_left hzuR)).elim
              · exact (hRL z (isAncestor_mem_left hzuR) (isAncestor_mem_left hzvL)).elim
              · exact (hnotR ⟨isAncestor_mem_right hzuR, isAncestor_mem_right hzvR⟩).elim
          · rintro ⟨hwu, hwv, _⟩
            rcases hwu with ⟨rfl, _⟩ | hwuL | hwuR
            · rfl
            · rcases hwv with ⟨rfl, _⟩ | hwvL | hwvR
              · exact (hidL' (isAncestor_mem_left hwuL)).elim
              · exact (hnotL ⟨isAncestor_mem_right hwuL, isAncestor_mem_right hwvL⟩).elim
              · exact (hLR w (isAncestor_mem_left hwuL) (isAncestor_mem_left hwvR)).elim
            · rcases hwv with ⟨rfl, _⟩ | hwvL | hwvR
              · exact (hidR' (isAncestor_mem_left hwuR)).elim
              · exact (hRL w (isAncestor_mem_left hwuR) (isAncestor_mem_left hwvL)).elim
              · exact (hnotR ⟨isAncestor_mem_right hwuR, isAncestor_mem_right hwvR⟩).elim
        · simp only [false_iff]
          rintro ⟨hwu, hwv, _⟩
          exact hmem (hcond.mpr ⟨isAncestor_mem_right hwu, isAncestor_mem_right hwv⟩)

/-- Lowest common ancestor in a well-labelled tree `t`. -/
def lca {n : ℕ} (t : IdxBinTree n) (_hw : t.WellLabelled) (u v : Fin n) : Fin n :=
  (t.lcaOpt u v).getD u

theorem lca_spec {n : ℕ} (t : IdxBinTree n) (hw : t.WellLabelled) (u v : Fin n) :
    let w := t.lca hw u v
    t.IsAncestor w u ∧ t.IsAncestor w v ∧
      ∀ z, t.IsAncestor z u → t.IsAncestor z v → t.IsAncestor z w := by
  have hex : (t.lcaOpt u v).isSome = true := lcaOpt_isSome_iff.mpr ⟨hw.2 u, hw.2 v⟩
  cases h : t.lcaOpt u v with
  | none => rw [h] at hex; exact nomatch hex
  | some w =>
    have heq : t.lca hw u v = w := by simp [lca, h]
    rw [heq]
    exact (lcaOpt_eq_some_iff hw.1).mp h

end IdxBinTree

/-! ## Complete Binary Tree Bit Arithmetic (Schieber–Vishkin 1988) -/

/-- Number of trailing zero bits of a positive natural number (`ctz 0 = 0`). -/
def ctz (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 1 then 0
  else 1 + ctz (n / 2)
termination_by n
decreasing_by omega

theorem testBit_ctz {n : ℕ} (hn : 0 < n) : n.testBit (ctz n) = true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [ctz]
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    split_ifs with hodd
    · simp [Nat.testBit_zero, hodd]
    · rw [Nat.add_comm 1, Nat.testBit_succ]
      exact ih (n / 2) (by omega) (by omega)

theorem testBit_lt_ctz {n i : ℕ} (hn : 0 < n) (hi : i < ctz n) : n.testBit i = false := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rw [ctz] at hi
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceDIte] at hi
    split_ifs at hi with hodd
    · omega
    · cases i with
      | zero => simp [Nat.testBit_zero]; omega
      | succ i =>
        rw [Nat.testBit_succ]
        exact ih (n / 2) (by omega) (by omega) (by omega)

theorem ctz_eq_of_testBit {n k : ℕ} (hk : n.testBit k = true)
    (hlt : ∀ i < k, n.testBit i = false) : ctz n = k := by
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; simp at hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have := hlt (ctz n) h1
    rw [testBit_ctz hn] at this
    exact Bool.noConfusion this
  · have := testBit_lt_ctz hn h2
    rw [hk] at this
    exact Bool.noConfusion this

theorem two_pow_ctz_dvd {n : ℕ} (hn : 0 < n) : 2 ^ ctz n ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < ctz n
  · simp [hi, testBit_lt_ctz hn hi]
  · simp [hi]

theorem not_two_pow_ctz_succ_dvd {n : ℕ} (hn : 0 < n) : ¬ (2 ^ (ctz n + 1) ∣ n) := by
  intro hdvd
  have hmod : n % 2 ^ (ctz n + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hbit := congrArg (fun x ↦ Nat.testBit x (ctz n)) hmod
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit] at hbit
  simp [testBit_ctz hn] at hbit

/-- The Schieber–Vishkin inlabel of interval `[a, b]` (`1 ≤ a ≤ b`):
`((b >>> k) <<< k)` where `k = Nat.log 2 ((a - 1) ^^^ b)`. -/
def svInlabel (a b : ℕ) : ℕ :=
  let k := Nat.log 2 ((a - 1) ^^^ b)
  (b >>> k) <<< k

/-- Complete-binary-tree ancestor relation on positive integers. -/
@[expose] def cbtAnc (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ ctz y ≤ ctz x ∧ x >>> (ctz x + 1) = y >>> (ctz x + 1)

theorem cbtAnc_iff_interval {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    cbtAnc x y ↔ x - 2 ^ ctz x < y ∧ y < x + 2 ^ ctz x := by
  set k := ctz x
  have hbitk : x.testBit k = true := testBit_ctz hx
  set q := x / 2 ^ (k + 1)
  have hxk : x = q * 2 ^ (k + 1) + 2 ^ k := by
    have hmod : x % 2 ^ (k + 1) = 2 ^ k := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
      by_cases hi : i < k + 1
      · simp only [hi, decide_true, Bool.true_and]
        by_cases hik : k = i
        · subst hik; simpa using hbitk
        · simp [hik, testBit_lt_ctz hx (show i < ctz x by omega)]
      · simp only [hi, decide_false, Bool.false_and]
        have : k ≠ i := by omega
        simp [this]
    have hdiv := Nat.div_add_mod x (2 ^ (k + 1))
    rw [hmod] at hdiv
    dsimp only [q]
    linarith
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hlo : x - 2 ^ k = q * 2 ^ (k + 1) := by omega
  have hhi : x + 2 ^ k = (q + 1) * 2 ^ (k + 1) := by linarith
  have hsh_x : x >>> (k + 1) = q := by rw [Nat.shiftRight_eq_div_pow]
  have hsh_y : y >>> (k + 1) = y / 2 ^ (k + 1) := Nat.shiftRight_eq_div_pow _ _
  rw [cbtAnc, hlo, hhi, hsh_x, hsh_y]
  constructor
  · rintro ⟨_, _, hctz, hq⟩
    have hdiv := Nat.div_add_mod y (2 ^ (k + 1))
    have hmod_lt : y % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt y (Nat.two_pow_pos _)
    have hmod_pos : 0 < y % 2 ^ (k + 1) := by
      by_contra h0
      have hd : 2 ^ (k + 1) ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
      have hctz_ge : k + 1 ≤ ctz y := by
        by_contra hlt
        have hd2 : 2 ^ (ctz y + 1) ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
        exact not_two_pow_ctz_succ_dvd hy (dvd_trans hd2 hd)
      omega
    rw [← hq] at hdiv
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨hx, hy, ?_, ?_⟩
    · by_contra hgt
      have hd : 2 ^ (k + 1) ∣ y := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (two_pow_ctz_dvd hy)
      rcases hd with ⟨t, rfl⟩
      have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
      have hlt1 : q < t := by nlinarith
      have hlt2 : t < q + 1 := by nlinarith
      omega
    · have hdiv_eq : y / 2 ^ (k + 1) = q := by
        have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
        have hle : q ≤ y / 2 ^ (k + 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        have hlt : y / 2 ^ (k + 1) < q + 1 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
        omega
      exact hdiv_eq.symm

private theorem mod_two_pow_succ_ge_of_testBit {n k : ℕ} (hb : n.testBit k = true) :
    2 ^ k ≤ n % 2 ^ (k + 1) := by
  have hdivk : (n % 2 ^ (k + 1)) / 2 ^ k = 1 := by
    set d := (n % 2 ^ (k + 1)) / 2 ^ k
    have hlt2 : d < 2 := by
      have hlt : n % 2 ^ (k + 1) < 2 ^ k * 2 := by
        simpa [pow_succ] using Nat.mod_lt n (Nat.two_pow_pos (k + 1))
      exact Nat.div_lt_of_lt_mul hlt
    have hbt : d.testBit 0 = true := by
      change ((n % 2 ^ (k + 1)) / 2 ^ k).testBit 0 = true
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_zero,
        Nat.testBit_mod_two_pow]
      simp [hb]
    have hne0 : d ≠ 0 := by intro h0; rw [h0] at hbt; simp at hbt
    exact le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.pos_of_ne_zero hne0)
  have := Nat.div_mul_le_self (n % 2 ^ (k + 1)) (2 ^ k)
  rw [hdivk, one_mul] at this
  exact this

private theorem mod_two_pow_succ_lt_of_testBit {n k : ℕ} (hb : n.testBit k = false) :
    n % 2 ^ (k + 1) < 2 ^ k := by
  have hdivk : (n % 2 ^ (k + 1)) / 2 ^ k = 0 := by
    set d := (n % 2 ^ (k + 1)) / 2 ^ k
    have hlt2 : d < 2 := by
      have hlt : n % 2 ^ (k + 1) < 2 ^ k * 2 := by
        simpa [pow_succ] using Nat.mod_lt n (Nat.two_pow_pos (k + 1))
      exact Nat.div_lt_of_lt_mul hlt
    have hbt : d.testBit 0 = false := by
      change ((n % 2 ^ (k + 1)) / 2 ^ k).testBit 0 = false
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_zero,
        Nat.testBit_mod_two_pow]
      simp [hb]
    have hne1 : d ≠ 1 := by intro h1; rw [h1] at hbt; simp at hbt
    exact Nat.lt_one_iff.mp (lt_of_le_of_ne (Nat.le_of_lt_succ hlt2) hne1)
  have hdm := Nat.div_add_mod (n % 2 ^ (k + 1)) (2 ^ k)
  rw [hdivk, mul_zero, zero_add] at hdm
  rw [← hdm]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem svInlabel_spec {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    let I := svInlabel a b
    let k := Nat.log 2 ((a - 1) ^^^ b)
    a ≤ I ∧ I ≤ b ∧ ctz I = k ∧ ∀ z, a ≤ z → z ≤ b → cbtAnc I z := by
  set k := Nat.log 2 ((a - 1) ^^^ b)
  set I := (b >>> k) <<< k
  have hI_def : svInlabel a b = I := rfl
  change a ≤ svInlabel a b ∧ svInlabel a b ≤ b ∧ ctz (svInlabel a b) = k ∧
    ∀ z, a ≤ z → z ≤ b → cbtAnc (svInlabel a b) z
  rw [hI_def]
  have hxne : (a - 1) ^^^ b ≠ 0 := by
    intro h0
    have heq : a - 1 = b := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hb := congrArg (fun x ↦ x.testBit i) h0
      rw [Nat.testBit_xor, Nat.zero_testBit] at hb
      cases h1 : (a - 1).testBit i <;> cases h2 : b.testBit i <;> simp_all
    omega
  have hlt_pow : (a - 1) ^^^ b < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hge_pow : 2 ^ k ≤ (a - 1) ^^^ b := Nat.pow_log_le_self 2 hxne
  have hhigh : ∀ i, k < i → (a - 1).testBit i = b.testBit i := by
    intro i hi
    have h0 : ((a - 1) ^^^ b).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by omega) hi))
    rw [Nat.testBit_xor] at h0
    cases h1 : (a - 1).testBit i <;> cases h2 : b.testBit i <;> simp_all
  have hbitk_xor : ((a - 1) ^^^ b).testBit k = true := by
    by_contra hf
    have hf' : ((a - 1) ^^^ b).testBit k = false := Bool.eq_false_iff.mpr hf
    have hlt_k : (a - 1) ^^^ b < 2 ^ k := by
      have hmod : ((a - 1) ^^^ b) % 2 ^ k = (a - 1) ^^^ b := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow]
        by_cases hi : i < k
        · simp [hi]
        · simp only [hi, decide_false, Bool.false_and]
          by_cases hik : i = k
          · subst hik; exact hf'.symm
          · exact (Nat.testBit_eq_false_of_lt
              (lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by omega) (by omega)))).symm
      rw [← hmod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    omega
  have hdiv_eq : (a - 1) / 2 ^ (k + 1) = b / 2 ^ (k + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    exact hhigh (k + 1 + i) (by omega)
  have hbitk_b : b.testBit k = true := by
    by_contra hbf
    have hbf' : b.testBit k = false := Bool.eq_false_iff.mpr hbf
    rw [Nat.testBit_xor, hbf', Bool.xor_false] at hbitk_xor
    have h1 := Nat.div_add_mod (a - 1) (2 ^ (k + 1))
    have h2 := Nat.div_add_mod b (2 ^ (k + 1))
    have hma := mod_two_pow_succ_ge_of_testBit hbitk_xor
    have hmb := mod_two_pow_succ_lt_of_testBit hbf'
    rw [hdiv_eq] at h1
    omega
  have hbitk_a : (a - 1).testBit k = false := by
    rw [Nat.testBit_xor, hbitk_b] at hbitk_xor
    cases h1 : (a - 1).testBit k <;> simp_all
  have hI_eq : I = (b / 2 ^ k) * 2 ^ k := by
    simp only [I, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hI_bit : ∀ i, I.testBit i = (decide (k ≤ i) && b.testBit i) := by
    intro i
    simp only [I, Nat.testBit_shiftLeft, ge_iff_le, Nat.testBit_shiftRight]
    by_cases hi : k ≤ i
    · simp only [hi, decide_true, Bool.true_and, show k + (i - k) = i by omega]
    · simp only [hi, decide_false, Bool.false_and]
  have hI_ctz : ctz I = k := by
    apply ctz_eq_of_testBit
    · rw [hI_bit]; simp [hbitk_b]
    · intro i hi; rw [hI_bit]; simp [show ¬ (k ≤ i) by omega]
  have hI_le_b : I ≤ b := by
    rw [hI_eq]
    exact Nat.div_mul_le_self b (2 ^ k)
  have hI_pos : 0 < I := by
    by_contra h0
    have : I = 0 := by omega
    have hbt : I.testBit k = true := by rw [hI_bit]; simp [hbitk_b]
    rw [this] at hbt; simp at hbt
  set q := b / 2 ^ (k + 1)
  have hdiv_I : I / 2 ^ (k + 1) = q := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, hI_bit]
    simp only [show k ≤ k + 1 + i by omega, decide_true, Bool.true_and]
    rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
  have hmod_I : I % 2 ^ (k + 1) = 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hi : i < k + 1
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hik : k = i
      · subst hik; simpa [hI_ctz] using testBit_ctz hI_pos
      · simp [hik, testBit_lt_ctz hI_pos (show i < ctz I by rw [hI_ctz]; omega)]
    · simp only [hi, decide_false, Bool.false_and]
      have : k ≠ i := by omega
      simp [this]
  have hI_val : I = 2 ^ (k + 1) * q + 2 ^ k := by
    have hdm := Nat.div_add_mod I (2 ^ (k + 1))
    rw [hdiv_I, hmod_I] at hdm
    linarith
  have ha_le_I : a ≤ I := by
    have h1 := Nat.div_add_mod (a - 1) (2 ^ (k + 1))
    have hma_lt := mod_two_pow_succ_lt_of_testBit hbitk_a
    rw [hdiv_eq] at h1
    change 2 ^ (k + 1) * q + (a - 1) % 2 ^ (k + 1) = a - 1 at h1
    omega
  refine ⟨ha_le_I, hI_le_b, hI_ctz, ?_⟩
  intro z haz hzb
  rw [cbtAnc_iff_interval hI_pos (by omega), hI_ctz]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have h1 := Nat.div_add_mod (a - 1) (2 ^ (k + 1))
  have h2 := Nat.div_add_mod b (2 ^ (k + 1))
  have hmb_lt : b % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt b (Nat.two_pow_pos _)
  rw [hdiv_eq] at h1
  change 2 ^ (k + 1) * q + (a - 1) % 2 ^ (k + 1) = a - 1 at h1
  change 2 ^ (k + 1) * q + b % 2 ^ (k + 1) = b at h2
  omega

theorem cbtAnc_antisymm {x y : ℕ} (h1 : cbtAnc x y) (h2 : cbtAnc y x) : x = y := by
  have hk : ctz x = ctz y := le_antisymm h2.2.2.1 h1.2.2.1
  have hsh : x >>> (ctz x + 1) = y >>> (ctz x + 1) := h1.2.2.2
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < ctz x
  · rw [testBit_lt_ctz h1.1 hi, testBit_lt_ctz h1.2.1 (by omega)]
  · by_cases heq : i = ctz x
    · subst heq; rw [testBit_ctz h1.1, hk, testBit_ctz h1.2.1]
    · have hgt : ctz x + 1 ≤ i := by omega
      have htb := congrArg (fun n ↦ n.testBit (i - (ctz x + 1))) hsh
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        show ctz x + 1 + (i - (ctz x + 1)) = i by omega] at htb
      exact htb

theorem cbtAnc_trans {x y z : ℕ} (hxy : cbtAnc x y) (hyz : cbtAnc y z) : cbtAnc x z := by
  refine ⟨hxy.1, hyz.2.1, le_trans hyz.2.2.1 hxy.2.2.1, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hxy.2.2.2, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  have hge : ctz y + 1 ≤ ctz x + 1 + i := by have := hxy.2.2.1; omega
  have htb := congrArg (fun n ↦ n.testBit (ctz x + 1 + i - (ctz y + 1))) hyz.2.2.2
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    show ctz y + 1 + (ctz x + 1 + i - (ctz y + 1)) = ctz x + 1 + i by omega] at htb
  exact htb

/-- Complete-binary-tree LCA of two positive integers `x, y`. -/
def cbtLCA (x y : ℕ) : ℕ :=
  svInlabel (min x y) (max x y)

theorem cbtLCA_spec {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    let b := cbtLCA x y
    cbtAnc b x ∧ cbtAnc b y ∧ ∀ z, cbtAnc z x → cbtAnc z y → cbtAnc z b := by
  intro b
  have hspec := svInlabel_spec (a := min x y) (b := max x y) (by omega) (min_le_max)
  have hbx : cbtAnc b x := hspec.2.2.2 x (min_le_left _ _) (le_max_left _ _)
  have hby : cbtAnc b y := hspec.2.2.2 y (min_le_right _ _) (le_max_right _ _)
  refine ⟨hbx, hby, ?_⟩
  intro z hzx hzy
  have hzx' := (cbtAnc_iff_interval hzx.1 hx).mp hzx
  have hzy' := (cbtAnc_iff_interval hzy.1 hy).mp hzy
  have hmin_le : min x y ≤ b := hspec.1
  have hb_le_max : b ≤ max x y := hspec.2.1
  have hb_pos : 0 < b := by omega
  rw [cbtAnc_iff_interval hzx.1 hb_pos]
  omega

/-- The unique CBT-ancestor of `x` at height `k`: clear bits `≤ k` and set bit `k`. -/
def cbtAncAt (x k : ℕ) : ℕ :=
  ((x >>> (k + 1)) <<< (k + 1)) ||| (1 <<< k)

theorem cbtAncAt_eq_of_cbtAnc {w x k : ℕ} (h : cbtAnc w x) (hk : ctz w = k) :
    w = cbtAncAt x k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [cbtAncAt, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]
  by_cases hi : i < k
  · have h1 : ¬ (k + 1 ≤ i) := by omega
    have h2 : ¬ (k ≤ i) := by omega
    simp [h1, h2, testBit_lt_ctz h.1 (show i < ctz w by omega)]
  · by_cases heq : i = k
    · rw [heq]
      have h1 : ¬ (k + 1 ≤ k) := by omega
      simp [h1, hk ▸ testBit_ctz h.1]
    · have h1 : k + 1 ≤ i := by omega
      have h2 : k ≤ i := by omega
      have htb1 : (1 : ℕ).testBit (i - k) = false := by
        rw [show i - k = (i - k - 1) + 1 by omega, Nat.testBit_succ]
        simp
      simp only [h1, h2, decide_true, Bool.true_and, htb1, Bool.or_false]
      have hsh := congrArg (fun n ↦ n.testBit (i - (k + 1))) h.2.2.2
      rw [hk, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        show k + 1 + (i - (k + 1)) = i by omega] at hsh
      rw [show k + 1 + (i - (k + 1)) = i by omega]
      exact hsh

end

end Papers.arxiv_2506_20107
