module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2510_18584.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases

/-!
# Complete Binary Tree Gadgets and Lemma 3

This module defines the complete binary tree gadget `BinNode d` with level weights `β + 3 * depth`
and proves **Lemma 3** (`lem:tree-dec-of-trees`, `main.tex:847-864`) for complete binary trees with
dangling vertices of weights in `{1, 2}`.

## Main definitions

* `Papers.arxiv_2510_18584.BinNode`, `Papers.arxiv_2510_18584.binTreeGraph`,
  `Papers.arxiv_2510_18584.binWeight`, `Papers.arxiv_2510_18584.alphaSum`:
  complete binary tree of height `h` and root-to-leaf path weight `α_h`.
* `Papers.arxiv_2510_18584.danglingTreeGraph`: complete binary tree augmented with dangling
  vertices attached to leaves.

## Main results

* `Papers.arxiv_2510_18584.weightedTreedepth_binTreeGraph`: `wtd(T_h) = α_h`.
* `Papers.arxiv_2510_18584.weightedTreedepth_danglingTree_ge_of_mem`,
  `Papers.arxiv_2510_18584.weightedTreedepth_danglingTree_ge_add_three_of_adj`:
  weighted treedepth lower bounds of **Lemma 3** (`main.tex:847-848`).

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

/-- Graph embeddings are monotone for `weightedTreedepth`. -/
theorem weightedTreedepth_le_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H) (w : W → ℕ) :
    weightedTreedepth G (w ∘ e) ≤ weightedTreedepth H w := by
  have heq : weightedTreedepth G (w ∘ e) =
      weightedTreedepth (H.comap e.toEmbedding) (w ∘ e.toEmbedding) := by
    congr 1; ext a b; exact e.map_rel_iff.symm
  exact heq ▸ weightedTreedepth_comap_le H w e.toEmbedding

/-! ### Complete binary tree `BinNode h` and its level weights -/

/-- Vertices of a complete binary tree of height `h` (`2^(h+1) - 1` vertices, `2^h` leaves). -/
inductive BinNode : ℕ → Type where
  | root {h : ℕ} : BinNode h
  | left {h : ℕ} : BinNode h → BinNode (h + 1)
  | right {h : ℕ} : BinNode h → BinNode (h + 1)
  deriving DecidableEq

/-- Equivalence `BinNode 0 ≃ Unit`. -/
def binNodeZeroEquiv : BinNode 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .root
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Equivalence `BinNode (h + 1) ≃ Unit ⊕ BinNode h ⊕ BinNode h`. -/
def binNodeSuccEquiv (h : ℕ) : BinNode (h + 1) ≃ Unit ⊕ BinNode h ⊕ BinNode h where
  toFun
    | .root => Sum.inl ()
    | .left u => Sum.inr (Sum.inl u)
    | .right u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl u) => .left u
    | Sum.inr (Sum.inr u) => .right u
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | u | u <;> rfl

instance instFintypeBinNode : ∀ h : ℕ, Fintype (BinNode h)
  | 0 => Fintype.ofEquiv Unit binNodeZeroEquiv.symm
  | h + 1 =>
    let _ : Fintype (BinNode h) := instFintypeBinNode h
    Fintype.ofEquiv (Unit ⊕ BinNode h ⊕ BinNode h) (binNodeSuccEquiv h).symm

theorem card_binNode (h : ℕ) : Fintype.card (BinNode h) = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hcard : Fintype.card (BinNode (h + 1)) = 1 + 2 * Fintype.card (BinNode h) := by
      have heq := Fintype.card_congr (binNodeSuccEquiv h)
      simp only [Fintype.card_sum, Fintype.card_unit] at heq
      omega
    have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    rw [hcard, ih, Nat.pow_succ]
    omega

/-- Depth of a vertex in `BinNode h` (`0` at `.root`, `h` at leaves). -/
@[expose] def binDepth : {h : ℕ} → BinNode h → ℕ
  | _, .root => 0
  | _, .left u => binDepth u + 1
  | _, .right u => binDepth u + 1

theorem binDepth_root {h : ℕ} : binDepth (.root : BinNode h) = 0 := rfl

theorem binDepth_left {h : ℕ} (u : BinNode h) : binDepth (.left u) = binDepth u + 1 := rfl

theorem binDepth_right {h : ℕ} (u : BinNode h) : binDepth (.right u) = binDepth u + 1 := rfl

theorem binDepth_le {h : ℕ} (u : BinNode h) : binDepth u ≤ h := by
  induction u with
  | root => exact Nat.zero_le _
  | left u ih => simp only [binDepth]; omega
  | right u ih => simp only [binDepth]; omega

/-- Vertex weight `base + 3 * binDepth u` (`main.tex:739`). -/
@[expose] def binWeight (base : ℕ) {h : ℕ} (u : BinNode h) : ℕ :=
  base + 3 * binDepth u

theorem binWeight_apply (base : ℕ) {h : ℕ} (u : BinNode h) :
    binWeight base u = base + 3 * binDepth u := rfl

theorem binWeight_root (base h : ℕ) : binWeight base (.root : BinNode h) = base := by
  simp [binWeight, binDepth]

theorem binWeight_left (base : ℕ) {h : ℕ} (u : BinNode h) :
    binWeight base (.left u) = binWeight (base + 3) u := by
  simp only [binWeight, binDepth]; omega

theorem binWeight_right (base : ℕ) {h : ℕ} (u : BinNode h) :
    binWeight base (.right u) = binWeight (base + 3) u := by
  simp only [binWeight, binDepth]; omega

theorem binWeight_ge_add_three_of_ne_root (base : ℕ) {h : ℕ} {u : BinNode h} (hu : u ≠ .root) :
    base + 3 ≤ binWeight base u := by
  cases u with
  | root => exact False.elim (hu rfl)
  | left v => rw [binWeight_left]; simp [binWeight]
  | right v => rw [binWeight_right]; simp [binWeight]

/-- Sum of weights along any root-to-leaf path in `BinNode h` with root weight `base`
(`main.tex:740`, `α_h = ∑_{i=0}^{h} (base + 3i)`). -/
@[expose] def alphaSum (base h : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (h + 1), (base + 3 * i)

theorem alphaSum_eq (base h : ℕ) :
    alphaSum base h = ∑ i ∈ Finset.range (h + 1), (base + 3 * i) := rfl

theorem alphaSum_zero (base : ℕ) : alphaSum base 0 = base := by
  simp [alphaSum]

theorem alphaSum_succ (base h : ℕ) :
    alphaSum base (h + 1) = base + alphaSum (base + 3) h := by
  unfold alphaSum
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  omega

/-- The `v`-th leaf of `BinNode h` (`v : Fin (2 ^ h)`). -/
@[expose] def binLeaf : {h : ℕ} → Fin (2 ^ h) → BinNode h
  | 0, _ => .root
  | h + 1, v =>
    if hv : v.1 < 2 ^ h then .left (binLeaf ⟨v.1, hv⟩)
    else .right (binLeaf ⟨v.1 - 2 ^ h, by
      have hv2 : v.1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using v.2
      omega⟩)

theorem binLeaf_zero (v : Fin (2 ^ 0)) : binLeaf v = .root := rfl

theorem binLeaf_succ_of_lt {h : ℕ} {v : Fin (2 ^ (h + 1))} (hv : v.1 < 2 ^ h) :
    binLeaf v = .left (binLeaf ⟨v.1, hv⟩) := by
  simp [binLeaf, hv]

theorem binLeaf_succ_of_not_lt {h : ℕ} {v : Fin (2 ^ (h + 1))} (hv : ¬ v.1 < 2 ^ h) :
    binLeaf v = .right (binLeaf ⟨v.1 - 2 ^ h, by
      have : v.1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using v.2
      omega⟩) := by
  simp [binLeaf, hv]

theorem binLeaf_injective {h : ℕ} : Function.Injective (binLeaf (h := h)) := by
  induction h with
  | zero =>
    intro a b _; ext; have := a.2; have := b.2; omega
  | succ h ih =>
    intro a b hab
    by_cases ha : a.1 < 2 ^ h <;> by_cases hb : b.1 < 2 ^ h
    · rw [binLeaf_succ_of_lt ha, binLeaf_succ_of_lt hb] at hab
      have h1 := ih (BinNode.left.inj hab)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    · rw [binLeaf_succ_of_lt ha, binLeaf_succ_of_not_lt hb] at hab
      cases hab
    · rw [binLeaf_succ_of_not_lt ha, binLeaf_succ_of_lt hb] at hab
      cases hab
    · rw [binLeaf_succ_of_not_lt ha, binLeaf_succ_of_not_lt hb] at hab
      have h1 := ih (BinNode.right.inj hab)
      have h2 : a.1 - 2 ^ h = b.1 - 2 ^ h := by simpa using congrArg Fin.val h1
      exact Fin.ext (by omega)

theorem binDepth_binLeaf {h : ℕ} (v : Fin (2 ^ h)) : binDepth (binLeaf v) = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    unfold binLeaf
    split_ifs <;> simp [binDepth, ih]

/-- Adjacency of the complete binary tree `BinNode h`. -/
@[expose] def binTreeAdj : {h : ℕ} → BinNode h → BinNode h → Prop
  | 0, .root, .root => False
  | _ + 1, .root, .root => False
  | _ + 1, .root, .left v => v = .root
  | _ + 1, .root, .right v => v = .root
  | _ + 1, .left u, .root => u = .root
  | _ + 1, .right u, .root => u = .root
  | _ + 1, .left u, .left v => binTreeAdj u v
  | _ + 1, .right u, .right v => binTreeAdj u v
  | _ + 1, .left _, .right _ => False
  | _ + 1, .right _, .left _ => False

theorem binTreeAdj_symm {h : ℕ} {u v : BinNode h} (hadj : binTreeAdj u v) :
    binTreeAdj v u := by
  induction h with
  | zero => cases u; cases v; exact False.elim hadj
  | succ h ih =>
    cases u with
    | root =>
      cases v with
      | root => exact False.elim hadj
      | left _ => exact hadj
      | right _ => exact hadj
    | left u' =>
      cases v with
      | root => exact hadj
      | left v' => exact ih hadj
      | right _ => exact False.elim hadj
    | right u' =>
      cases v with
      | root => exact hadj
      | left _ => exact False.elim hadj
      | right v' => exact ih hadj

theorem binTreeAdj_loopless {h : ℕ} (u : BinNode h) : ¬ binTreeAdj u u := by
  induction h with
  | zero => cases u; exact id
  | succ h ih =>
    cases u with
    | root => exact id
    | left u' => exact ih u'
    | right u' => exact ih u'

/-- The complete binary tree of height `h` as a `SimpleGraph (BinNode h)`. -/
@[expose] def binTreeGraph (h : ℕ) : SimpleGraph (BinNode h) where
  Adj := binTreeAdj
  symm := ⟨fun _ _ => binTreeAdj_symm⟩
  loopless := ⟨binTreeAdj_loopless⟩

instance instDecidableRelBinTreeGraphAdj {h : ℕ} : DecidableRel (binTreeGraph h).Adj := by
  induction h with
  | zero =>
    intro u v; cases u; cases v; exact isFalse id
  | succ h ih =>
    intro u v
    cases u with
    | root =>
      cases v with
      | root => exact isFalse id
      | left _ | right _ => exact inferInstanceAs (Decidable (_ = _))
    | left u' =>
      cases v with
      | root => exact inferInstanceAs (Decidable (_ = _))
      | left v' => exact ih u' v'
      | right _ => exact isFalse id
    | right u' =>
      cases v with
      | root => exact inferInstanceAs (Decidable (_ = _))
      | left _ => exact isFalse id
      | right v' => exact ih u' v'

theorem binTreeGraph_adj_iff {h : ℕ} {u v : BinNode h} :
    (binTreeGraph h).Adj u v ↔ binTreeAdj u v := Iff.rfl

theorem binTreeAdj_zero {u v : BinNode 0} : binTreeAdj u v ↔ False := by
  cases u; cases v; exact Iff.rfl

theorem binTreeAdj_root_root {h : ℕ} : binTreeAdj (.root : BinNode h) .root ↔ False := by
  cases h <;> exact Iff.rfl

theorem binTreeAdj_root_left {h : ℕ} {v : BinNode h} :
    binTreeAdj (.root : BinNode (h + 1)) (.left v) ↔ v = .root := Iff.rfl

theorem binTreeAdj_root_right {h : ℕ} {v : BinNode h} :
    binTreeAdj (.root : BinNode (h + 1)) (.right v) ↔ v = .root := Iff.rfl

theorem binTreeAdj_left_root {h : ℕ} {u : BinNode h} :
    binTreeAdj (.left u) (.root : BinNode (h + 1)) ↔ u = .root := Iff.rfl

theorem binTreeAdj_right_root {h : ℕ} {u : BinNode h} :
    binTreeAdj (.right u) (.root : BinNode (h + 1)) ↔ u = .root := Iff.rfl

theorem binTreeAdj_left_left {h : ℕ} {u v : BinNode h} :
    binTreeAdj (.left u) (.left v) ↔ binTreeAdj u v := Iff.rfl

theorem binTreeAdj_right_right {h : ℕ} {u v : BinNode h} :
    binTreeAdj (.right u) (.right v) ↔ binTreeAdj u v := Iff.rfl

theorem binTreeAdj_left_right {h : ℕ} {u v : BinNode h} :
    binTreeAdj (.left u) (.right v) ↔ False := Iff.rfl

theorem binTreeAdj_right_left {h : ℕ} {u v : BinNode h} :
    binTreeAdj (.right u) (.left v) ↔ False := Iff.rfl

theorem binTreeGraph_connected (h : ℕ) : (binTreeGraph h).Connected := by
  have hreach_root : ∀ {k : ℕ} (u : BinNode k), (binTreeGraph k).Reachable .root u := by
    intro k
    induction k with
    | zero => intro u; cases u; exact Reachable.refl _
    | succ k ih =>
      intro u
      cases u with
      | root => exact Reachable.refl _
      | left v =>
        have hstep : (binTreeGraph (k + 1)).Adj .root (.left .root) := rfl
        let hf : binTreeGraph k →g binTreeGraph (k + 1) := ⟨BinNode.left, fun hadj => hadj⟩
        exact hstep.reachable.trans ((ih v).map hf)
      | right v =>
        have hstep : (binTreeGraph (k + 1)).Adj .root (.right .root) := rfl
        let hf : binTreeGraph k →g binTreeGraph (k + 1) := ⟨BinNode.right, fun hadj => hadj⟩
        exact hstep.reachable.trans ((ih v).map hf)
  have : Nonempty (BinNode h) := ⟨.root⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach_root u).symm.trans (hreach_root v)

/-- Natural ancestor order on `BinNode h` (root at the top, leaves at the bottom). -/
@[expose] def binTreeOrderLe : {h : ℕ} → BinNode h → BinNode h → Prop
  | _, .root, _ => True
  | _ + 1, .left u, .left v => binTreeOrderLe u v
  | _ + 1, .right u, .right v => binTreeOrderLe u v
  | _ + 1, _, _ => False

theorem binTreeOrderLe_refl {h : ℕ} (u : BinNode h) : binTreeOrderLe u u := by
  induction u with
  | root => trivial
  | left _ ih => exact ih
  | right _ ih => exact ih

theorem binTreeOrderLe_trans {h : ℕ} {u v z : BinNode h}
    (h1 : binTreeOrderLe u v) (h2 : binTreeOrderLe v z) : binTreeOrderLe u z := by
  induction h with
  | zero => cases u; trivial
  | succ h ih =>
    cases u with
    | root => trivial
    | left u' =>
      cases v with
      | root => exact False.elim h1
      | left v' =>
        cases z with
        | root => exact False.elim h2
        | left z' => exact ih h1 h2
        | right _ => exact False.elim h2
      | right _ => exact False.elim h1
    | right u' =>
      cases v with
      | root => exact False.elim h1
      | left _ => exact False.elim h1
      | right v' =>
        cases z with
        | root => exact False.elim h2
        | left _ => exact False.elim h2
        | right z' => exact ih h1 h2

theorem binTreeOrderLe_antisymm {h : ℕ} {u v : BinNode h}
    (h1 : binTreeOrderLe u v) (h2 : binTreeOrderLe v u) : u = v := by
  induction h with
  | zero => cases u; cases v; rfl
  | succ h ih =>
    cases u with
    | root =>
      cases v with
      | root => rfl
      | left _ => exact False.elim h2
      | right _ => exact False.elim h2
    | left u' =>
      cases v with
      | root => exact False.elim h1
      | left v' => exact congrArg BinNode.left (ih h1 h2)
      | right _ => exact False.elim h1
    | right u' =>
      cases v with
      | root => exact False.elim h1
      | left _ => exact False.elim h1
      | right v' => exact congrArg BinNode.right (ih h1 h2)

theorem binTreeOrderLe_total_of_le {h : ℕ} {u z v : BinNode h}
    (h1 : binTreeOrderLe u v) (h2 : binTreeOrderLe z v) :
    binTreeOrderLe u z ∨ binTreeOrderLe z u := by
  induction h with
  | zero => cases u; exact Or.inl trivial
  | succ h ih =>
    cases u with
    | root => exact Or.inl trivial
    | left u' =>
      cases z with
      | root => exact Or.inr trivial
      | left z' =>
        cases v with
        | root | right _ => exact False.elim h1
        | left v' => exact ih h1 h2
      | right _ =>
        cases v with
        | root | right _ => exact False.elim h1
        | left _ => exact False.elim h2
    | right u' =>
      cases z with
      | root => exact Or.inr trivial
      | left _ =>
        cases v with
        | root | left _ => exact False.elim h1
        | right _ => exact False.elim h2
      | right z' =>
        cases v with
        | root | left _ => exact False.elim h1
        | right v' => exact ih h1 h2

/-- Natural treedepth decomposition of `binTreeGraph h` rooted at `.root`. -/
@[expose] def binTreeForestOrder (h : ℕ) : ForestOrder (BinNode h) where
  le := binTreeOrderLe
  lt u v := binTreeOrderLe u v ∧ ¬ binTreeOrderLe v u
  le_refl := binTreeOrderLe_refl
  le_trans _ _ _ := binTreeOrderLe_trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ := binTreeOrderLe_antisymm
  le_total_of_le _ _ _ := binTreeOrderLe_total_of_le

theorem binTreeForestOrder_le {h : ℕ} {u v : BinNode h} :
    (binTreeForestOrder h).le u v ↔ binTreeOrderLe u v := Iff.rfl

theorem isTreedepthDecomposition_binTreeForestOrder (h : ℕ) :
    IsTreedepthDecomposition (binTreeGraph h) (binTreeForestOrder h) := by
  rw [isTreedepthDecomposition_iff]
  induction h with
  | zero => intro u v hadj; cases u; cases v; exact False.elim hadj
  | succ h ih =>
    intro u v hadj
    simp only [binTreeForestOrder_le]
    cases u with
    | root => exact Or.inl trivial
    | left u' =>
      cases v with
      | root => exact Or.inr trivial
      | left v' => exact ih hadj
      | right _ => exact False.elim hadj
    | right u' =>
      cases v with
      | root => exact Or.inr trivial
      | left _ => exact False.elim hadj
      | right v' => exact ih hadj

theorem pathWeight_binTreeForestOrder (base : ℕ) {h : ℕ} (u : BinNode h) :
    pathWeight (binTreeForestOrder h) (binWeight base) u =
      ∑ i ∈ Finset.range (binDepth u + 1), (base + 3 * i) := by
  classical
  induction h generalizing base with
  | zero =>
    cases u
    have hset : (binTreeForestOrder 0).closedAncestors .root = {.root} := by
      ext x; cases x; simp [ForestOrder.mem_closedAncestors]
    rw [pathWeight_eq_sum, hset, Finset.sum_singleton]
    simp [binWeight, binDepth]
  | succ h ih =>
    cases u with
    | root =>
      have hset : (binTreeForestOrder (h + 1)).closedAncestors .root = {.root} := by
        ext x
        simp only [ForestOrder.mem_closedAncestors, binTreeForestOrder_le, Finset.mem_singleton]
        cases x <;> simp [binTreeOrderLe]
      rw [pathWeight_eq_sum, hset, Finset.sum_singleton]
      simp [binWeight, binDepth]
    | left v =>
      have hset : (binTreeForestOrder (h + 1)).closedAncestors (.left v) =
          insert .root (((binTreeForestOrder h).closedAncestors v).image BinNode.left) := by
        ext x
        simp only [ForestOrder.mem_closedAncestors, binTreeForestOrder_le, Finset.mem_insert,
          Finset.mem_image]
        cases x with
        | root => simp [binTreeOrderLe]
        | left x' => simp [binTreeOrderLe]
        | right x' => simp [binTreeOrderLe]
      rw [pathWeight_eq_sum, hset, Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ he => BinNode.left.inj he), binWeight_root]
      have hsum : ∑ x ∈ (binTreeForestOrder h).closedAncestors v, binWeight base (.left x) =
          pathWeight (binTreeForestOrder h) (binWeight (base + 3)) v := by
        rw [pathWeight_eq_sum]
        exact Finset.sum_congr rfl fun x _ => binWeight_left base x
      rw [hsum, ih (base + 3) v]
      simp only [binDepth]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [Nat.add_comm base]
      exact congrArg (· + base) (Finset.sum_congr rfl fun i _ => by omega)
    | right v =>
      have hset : (binTreeForestOrder (h + 1)).closedAncestors (.right v) =
          insert .root (((binTreeForestOrder h).closedAncestors v).image BinNode.right) := by
        ext x
        simp only [ForestOrder.mem_closedAncestors, binTreeForestOrder_le, Finset.mem_insert,
          Finset.mem_image]
        cases x with
        | root => simp [binTreeOrderLe]
        | left x' => simp [binTreeOrderLe]
        | right x' => simp [binTreeOrderLe]
      rw [pathWeight_eq_sum, hset, Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ he => BinNode.right.inj he), binWeight_root]
      have hsum : ∑ x ∈ (binTreeForestOrder h).closedAncestors v, binWeight base (.right x) =
          pathWeight (binTreeForestOrder h) (binWeight (base + 3)) v := by
        rw [pathWeight_eq_sum]
        exact Finset.sum_congr rfl fun x _ => binWeight_right base x
      rw [hsum, ih (base + 3) v]
      simp only [binDepth]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [Nat.add_comm base]
      exact congrArg (· + base) (Finset.sum_congr rfl fun i _ => by omega)

theorem weightedDepth_binTreeForestOrder (base h : ℕ) :
    weightedDepth (binTreeForestOrder h) (binWeight base) = alphaSum base h := by
  apply le_antisymm
  · rw [weightedDepth_le_iff]
    intro u
    rw [pathWeight_binTreeForestOrder]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (binDepth_le u)))
  · have hleaf :
        pathWeight (binTreeForestOrder h) (binWeight base) (binLeaf ⟨0, Nat.two_pow_pos h⟩) =
        alphaSum base h := by
      rw [pathWeight_binTreeForestOrder, binDepth_binLeaf]; rfl
    exact hleaf ▸ pathWeight_le_weightedDepth _ _ _

/-- **Baseline weighted treedepth of `T_h`**: `wtd(binTreeGraph h, binWeight base) = alphaSum`. -/
theorem weightedTreedepth_binTreeGraph (base h : ℕ) :
    weightedTreedepth (binTreeGraph h) (binWeight base) = alphaSum base h := by
  classical
  apply le_antisymm
  · exact (weightedTreedepth_le_of_decomp (isTreedepthDecomposition_binTreeForestOrder h)).trans
      (le_of_eq (weightedDepth_binTreeForestOrder base h))
  · induction h generalizing base with
    | zero =>
      rw [alphaSum_zero]
      obtain ⟨T, hT, hd⟩ := hasWeightedTreedepthLe_iff.mp
        (hasWeightedTreedepthLe_weightedTreedepth (binTreeGraph 0) (binWeight base))
      exact (weight_le_pathWeight T (binWeight base) .root).trans
        ((pathWeight_le_weightedDepth T _ .root).trans hd)
    | succ h ih =>
      obtain ⟨r, hr⟩ := weightedTreedepth_eq_min_delete_of_connected
        (binTreeGraph_connected (h + 1)) (binWeight base)
      rw [hr, alphaSum_succ]
      have hleft_le : ∀ {x : BinNode (h + 1)}, (∀ u : BinNode h, BinNode.left u ≠ x) →
          alphaSum (base + 3) h ≤
            weightedTreedepth ((binTreeGraph (h + 1)).induce {z | z ≠ x})
              (binWeight base ∘ Subtype.val) := by
        intro x hx
        let emb : binTreeGraph h ↪g (binTreeGraph (h + 1)).induce {z | z ≠ x} :=
          { toFun := fun u => ⟨.left u, hx u⟩
            inj' := fun _ _ h1 => BinNode.left.inj (congrArg Subtype.val h1)
            map_rel_iff' := Iff.rfl }
        have hw : (binWeight base ∘ Subtype.val) ∘ emb = binWeight (base + 3) := by
          funext u; exact binWeight_left base u
        exact (ih (base + 3)).trans (hw ▸ weightedTreedepth_le_of_embedding emb _)
      have hright_le : ∀ {x : BinNode (h + 1)}, (∀ u : BinNode h, BinNode.right u ≠ x) →
          alphaSum (base + 3) h ≤
            weightedTreedepth ((binTreeGraph (h + 1)).induce {z | z ≠ x})
              (binWeight base ∘ Subtype.val) := by
        intro x hx
        let emb : binTreeGraph h ↪g (binTreeGraph (h + 1)).induce {z | z ≠ x} :=
          { toFun := fun u => ⟨.right u, hx u⟩
            inj' := fun _ _ h1 => BinNode.right.inj (congrArg Subtype.val h1)
            map_rel_iff' := Iff.rfl }
        have hw : (binWeight base ∘ Subtype.val) ∘ emb = binWeight (base + 3) := by
          funext u; exact binWeight_right base u
        exact (ih (base + 3)).trans (hw ▸ weightedTreedepth_le_of_embedding emb _)
      cases r with
      | root =>
        rw [binWeight_root]
        exact Nat.add_le_add_left (hleft_le fun u h1 => by cases h1) base
      | left u =>
        have hw := binWeight_ge_add_three_of_ne_root base (show BinNode.left u ≠ .root by simp)
        have hsub := hright_le (x := .left u) fun _ h1 => by cases h1
        omega
      | right u =>
        have hw := binWeight_ge_add_three_of_ne_root base (show BinNode.right u ≠ .root by simp)
        have hsub := hleft_le (x := .right u) fun _ h1 => by cases h1
        omega

/-! ### Lemma 3 (`lem:tree-dec-of-trees`, `main.tex:847-864`): Binary tree with dangling vertices -/

/-- Complete binary tree `BinNode h` augmented with a finite type `D` of dangling vertices, each
attached to leaf `binLeaf (attach d)` and carrying internal adjacency `adjD`. -/
@[expose] def danglingTreeGraph (h : ℕ) {D : Type*} (attach : D → Fin (2 ^ h))
    (adjD : SimpleGraph D) : SimpleGraph (BinNode h ⊕ D) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => (binTreeGraph h).Adj x y
    | .inl x, .inr d => x = binLeaf (attach d)
    | .inr d, .inl x => x = binLeaf (attach d)
    | .inr d₁, .inr d₂ => adjD.Adj d₁ d₂
  symm := ⟨fun u v hadj => by
    cases u <;> cases v
    · exact SimpleGraph.Adj.symm hadj
    · exact hadj
    · exact hadj
    · exact SimpleGraph.Adj.symm hadj⟩
  loopless := ⟨fun u hadj => by
    cases u with
    | inl x => exact (binTreeGraph h).ne_of_adj hadj rfl
    | inr d => exact adjD.ne_of_adj hadj rfl⟩

/-- Combined vertex weight on `BinNode h ⊕ D`. -/
@[expose] def danglingWeight (base : ℕ) {h : ℕ} {D : Type*} (wD : D → ℕ) : BinNode h ⊕ D → ℕ
  | .inl x => binWeight base x
  | .inr d => wD d

theorem danglingWeight_inl (base : ℕ) {h : ℕ} {D : Type*} (wD : D → ℕ) (x : BinNode h) :
    danglingWeight base wD (.inl x) = binWeight base x := rfl

theorem danglingWeight_inr (base : ℕ) {h : ℕ} {D : Type*} (wD : D → ℕ) (d : D) :
    danglingWeight base (h := h) wD (.inr d) = wD d := rfl

theorem danglingTreeGraph_connected (h : ℕ) {D : Type*} (attach : D → Fin (2 ^ h))
    (adjD : SimpleGraph D) : (danglingTreeGraph h attach adjD).Connected := by
  have hreach_root : ∀ u : BinNode h ⊕ D,
      (danglingTreeGraph h attach adjD).Reachable (.inl .root) u := by
    intro u
    let hf : binTreeGraph h →g danglingTreeGraph h attach adjD := ⟨Sum.inl, fun hadj => hadj⟩
    cases u with
    | inl x => exact ((binTreeGraph_connected h) .root x).map hf
    | inr d =>
      have h1 : (danglingTreeGraph h attach adjD).Reachable (.inl .root)
          (.inl (binLeaf (attach d))) :=
        ((binTreeGraph_connected h) .root (binLeaf (attach d))).map hf
      have h2 : (danglingTreeGraph h attach adjD).Adj (.inl (binLeaf (attach d))) (.inr d) := rfl
      exact h1.trans h2.reachable
  have : Nonempty (BinNode h ⊕ D) := ⟨.inl .root⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach_root u).symm.trans (hreach_root v)

/-- Subtree lower bound when deleting any non-root vertex of `BinNode (h + 1)`. -/
theorem danglingTree_delete_nonroot_ge (base h : ℕ) {D : Type*} [DecidableEq D]
    (attach : D → Fin (2 ^ (h + 1))) (adjD : SimpleGraph D) (wD : D → ℕ)
    {u : BinNode (h + 1)} (hu : u ≠ .root) [Fintype D] :
    alphaSum base (h + 1) + 3 ≤
      danglingWeight base wD (.inl u) +
        weightedTreedepth ((danglingTreeGraph (h + 1) attach adjD).induce {z | z ≠ .inl u})
          (danglingWeight base wD ∘ Subtype.val) := by
  classical
  have hw : base + 3 ≤ binWeight base u := binWeight_ge_add_three_of_ne_root base hu
  rw [alphaSum_succ]
  cases u with
  | root => exact False.elim (hu rfl)
  | left v =>
    let emb : binTreeGraph h ↪g
        (danglingTreeGraph (h + 1) attach adjD).induce {z | z ≠ .inl (.left v)} :=
      { toFun := fun x => ⟨.inl (.right x), by simp⟩
        inj' := fun _ _ h1 => BinNode.right.inj (Sum.inl.inj (congrArg Subtype.val h1))
        map_rel_iff' := Iff.rfl }
    have hwt : (danglingWeight base wD ∘ Subtype.val) ∘ emb = binWeight (base + 3) := by
      funext x; exact binWeight_right base x
    have hsub : alphaSum (base + 3) h ≤
        weightedTreedepth ((danglingTreeGraph (h + 1) attach adjD).induce {z | z ≠ .inl (.left v)})
          (danglingWeight base wD ∘ Subtype.val) := by
      rw [← weightedTreedepth_binTreeGraph (base + 3) h, ← hwt]
      exact weightedTreedepth_le_of_embedding emb _
    change alphaSum (base + 3) h ≤ _ at hsub
    dsimp only [danglingWeight]
    omega
  | right v =>
    let emb : binTreeGraph h ↪g
        (danglingTreeGraph (h + 1) attach adjD).induce {z | z ≠ .inl (.right v)} :=
      { toFun := fun x => ⟨.inl (.left x), by simp⟩
        inj' := fun _ _ h1 => BinNode.left.inj (Sum.inl.inj (congrArg Subtype.val h1))
        map_rel_iff' := Iff.rfl }
    have hwt : (danglingWeight base wD ∘ Subtype.val) ∘ emb = binWeight (base + 3) := by
      funext x; exact binWeight_left base x
    have hsub : alphaSum (base + 3) h ≤
        weightedTreedepth ((danglingTreeGraph (h + 1) attach adjD).induce {z | z ≠ .inl (.right v)})
          (danglingWeight base wD ∘ Subtype.val) := by
      rw [← weightedTreedepth_binTreeGraph (base + 3) h, ← hwt]
      exact weightedTreedepth_le_of_embedding emb _
    dsimp only [danglingWeight]
    omega

/-- **Lemma 3 (single dangling vertex lower bound)**: any single dangling vertex `d` with
`wD d ≤ 2` raises `weightedTreedepth` to at least `alphaSum base h + wD d`. -/
theorem weightedTreedepth_danglingTree_unit_ge (base h : ℕ) (v : Fin (2 ^ h))
    {w₀ : ℕ} (hw₀ : w₀ ≤ 2) :
    alphaSum base h + w₀ ≤
      weightedTreedepth (danglingTreeGraph h (fun _ : Unit => v) ⊥)
        (danglingWeight base (fun _ : Unit => w₀)) := by
  classical
  induction h generalizing base with
  | zero =>
    rw [alphaSum_zero]
    obtain ⟨r, hr⟩ := weightedTreedepth_eq_min_delete_of_connected
      (danglingTreeGraph_connected 0 (fun _ : Unit => v) ⊥)
      (danglingWeight base (fun _ : Unit => w₀))
    rw [hr]
    cases r with
    | inl x =>
      cases x
      have hrem : w₀ ≤ weightedTreedepth
          ((danglingTreeGraph 0 (fun _ : Unit => v) ⊥).induce {z | z ≠ .inl .root})
          (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val) := by
        obtain ⟨T, _, hd⟩ := hasWeightedTreedepthLe_iff.mp (hasWeightedTreedepthLe_weightedTreedepth
          ((danglingTreeGraph 0 (fun _ : Unit => v) ⊥).induce {z | z ≠ .inl .root})
          (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val))
        exact (weight_le_pathWeight T _ ⟨.inr (), by simp⟩).trans
          ((pathWeight_le_weightedDepth T _ ⟨.inr (), by simp⟩).trans hd)
      simp only [danglingWeight, binWeight_root]; omega
    | inr u =>
      cases u
      have hrem : base ≤ weightedTreedepth
          ((danglingTreeGraph 0 (fun _ : Unit => v) ⊥).induce {z | z ≠ .inr PUnit.unit})
          (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val) := by
        obtain ⟨T, _, hd⟩ := hasWeightedTreedepthLe_iff.mp (hasWeightedTreedepthLe_weightedTreedepth
          ((danglingTreeGraph 0 (fun _ : Unit => v) ⊥).induce {z | z ≠ .inr PUnit.unit})
          (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val))
        have hw1 : base ≤ pathWeight T (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val)
            ⟨.inl .root, by simp⟩ := by
          simpa [danglingWeight, binWeight_root] using
            weight_le_pathWeight T (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val)
              ⟨.inl .root, by simp⟩
        exact hw1.trans ((pathWeight_le_weightedDepth T _ ⟨.inl .root, by simp⟩).trans hd)
      have hwr : danglingWeight (h := 0) base (fun _ : Unit => w₀) (.inr PUnit.unit) = w₀ := rfl
      rw [hwr]; omega
  | succ h ih =>
    obtain ⟨r, hr⟩ := weightedTreedepth_eq_min_delete_of_connected
      (danglingTreeGraph_connected (h + 1) (fun _ : Unit => v) ⊥)
      (danglingWeight base (fun _ : Unit => w₀))
    rw [hr]
    cases r with
    | inl u =>
      by_cases hru : u = .root
      · subst hru
        rw [alphaSum_succ]
        have hwr : danglingWeight base (fun _ : Unit => w₀) (.inl .root) = base :=
          binWeight_root base (h + 1)
        rw [hwr]
        by_cases hv : v.1 < 2 ^ h
        · let emb : danglingTreeGraph h (fun _ : Unit => ⟨v.1, hv⟩) ⊥ ↪g
              (danglingTreeGraph (h + 1) (fun _ : Unit => v) ⊥).induce {z | z ≠ .inl .root} :=
            { toFun
                | .inl x => ⟨.inl (.left x), by simp⟩
                | .inr _ => ⟨.inr (), by simp⟩
              inj' := fun a b h1 => by
                cases a <;> cases b
                · exact congrArg Sum.inl (BinNode.left.inj (Sum.inl.inj (congrArg Subtype.val h1)))
                · cases congrArg Subtype.val h1
                · cases congrArg Subtype.val h1
                · rfl
              map_rel_iff' := fun {a b} => by
                cases a with
                | inl x =>
                  cases b with
                  | inl y => rfl
                  | inr _ =>
                    change BinNode.left x = binLeaf v ↔ x = binLeaf ⟨v.1, hv⟩
                    simp [binLeaf_succ_of_lt hv]
                | inr _ =>
                  cases b with
                  | inl y =>
                    change BinNode.left y = binLeaf v ↔ y = binLeaf ⟨v.1, hv⟩
                    simp [binLeaf_succ_of_lt hv]
                  | inr _ => rfl }
          have hwt : (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val) ∘ emb =
              danglingWeight (base + 3) (fun _ : Unit => w₀) := by
            funext z; cases z with | inl x => exact binWeight_left base x | inr _ => rfl
          have hsub := weightedTreedepth_le_of_embedding emb
            (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val)
          rw [hwt] at hsub
          have := ih (base + 3) ⟨v.1, hv⟩
          omega
        · have hv' : v.1 - 2 ^ h < 2 ^ h := by
            have hv2 : v.1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using v.2
            omega
          let emb : danglingTreeGraph h (fun _ : Unit => ⟨v.1 - 2 ^ h, hv'⟩) ⊥ ↪g
              (danglingTreeGraph (h + 1) (fun _ : Unit => v) ⊥).induce {z | z ≠ .inl .root} :=
            { toFun
                | .inl x => ⟨.inl (.right x), by simp⟩
                | .inr _ => ⟨.inr (), by simp⟩
              inj' := fun a b h1 => by
                cases a <;> cases b
                · exact congrArg Sum.inl (BinNode.right.inj (Sum.inl.inj (congrArg Subtype.val h1)))
                · cases congrArg Subtype.val h1
                · cases congrArg Subtype.val h1
                · rfl
              map_rel_iff' := fun {a b} => by
                cases a with
                | inl x =>
                  cases b with
                  | inl y => rfl
                  | inr _ =>
                    change BinNode.right x = binLeaf v ↔ x = binLeaf ⟨v.1 - 2 ^ h, hv'⟩
                    simp [binLeaf_succ_of_not_lt hv]
                | inr _ =>
                  cases b with
                  | inl y =>
                    change BinNode.right y = binLeaf v ↔ y = binLeaf ⟨v.1 - 2 ^ h, hv'⟩
                    simp [binLeaf_succ_of_not_lt hv]
                  | inr _ => rfl }
          have hwt : (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val) ∘ emb =
              danglingWeight (base + 3) (fun _ : Unit => w₀) := by
            funext z; cases z with | inl x => exact binWeight_right base x | inr _ => rfl
          have hsub := weightedTreedepth_le_of_embedding emb
            (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val)
          rw [hwt] at hsub
          have := ih (base + 3) ⟨v.1 - 2 ^ h, hv'⟩
          omega
      · have hnr := danglingTree_delete_nonroot_ge base h (fun _ : Unit => v) ⊥
          (fun _ : Unit => w₀) hru
        omega
    | inr u =>
      cases u
      let emb : binTreeGraph (h + 1) ↪g
          (danglingTreeGraph (h + 1) (fun _ : Unit => v) ⊥).induce {z | z ≠ .inr PUnit.unit} :=
        { toFun := fun x => ⟨.inl x, by simp⟩
          inj' := fun _ _ h1 => Sum.inl.inj (congrArg Subtype.val h1)
          map_rel_iff' := Iff.rfl }
      have hwt : (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val) ∘ emb =
          binWeight base := by funext x; rfl
      have hsub := weightedTreedepth_le_of_embedding emb
        (danglingWeight base (fun _ : Unit => w₀) ∘ Subtype.val)
      rw [hwt, weightedTreedepth_binTreeGraph] at hsub
      have hwr : danglingWeight (h := h + 1) base (fun _ : Unit => w₀) (.inr PUnit.unit) = w₀ := rfl
      rw [hwr]; omega

/-- **Lemma 3 (adjacent dangling pair lower bound)**: two adjacent dangling vertices with
`w₁ ≤ 2`, `w₂ ≤ 2`, and `3 ≤ w₁ + w₂` raise `weightedTreedepth` to at least
`alphaSum base h + 3`. -/
theorem weightedTreedepth_danglingTree_pair_ge (base h : ℕ) (v₁ v₂ : Fin (2 ^ h))
    {w₁ w₂ : ℕ} (hw₁ : w₁ ≤ 2) (hw₂ : w₂ ≤ 2) (hsum : 3 ≤ w₁ + w₂) :
    let attach : Bool → Fin (2 ^ h) := fun b => if b then v₁ else v₂
    let wD : Bool → ℕ := fun b => if b then w₁ else w₂
    alphaSum base h + 3 ≤
      weightedTreedepth (danglingTreeGraph h attach ⊤) (danglingWeight base wD) := by
  classical
  induction h generalizing base with
  | zero =>
    intro attach wD
    rw [alphaSum_zero]
    -- All 3 vertices form a triangle `K_3`, so any TD is a linear order on all 3 vertices
    obtain ⟨T, hT, hd⟩ := hasWeightedTreedepthLe_iff.mp (hasWeightedTreedepthLe_weightedTreedepth
      (danglingTreeGraph 0 attach ⊤) (danglingWeight base wD))
    have hcomp : ∀ x y : BinNode 0 ⊕ Bool, T.le x y ∨ T.le y x := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; exact Or.inl (T.le_refl _)
      · refine (isTreedepthDecomposition_iff.mp hT) ?_
        cases x with
        | inl a =>
          cases a
          cases y with
          | inl b => cases b; exact False.elim (hxy rfl)
          | inr d => simp [danglingTreeGraph, binLeaf]
        | inr d₁ =>
          cases y with
          | inl b => cases b; simp [danglingTreeGraph, binLeaf]
          | inr d₂ =>
            have hne : d₁ ≠ d₂ := fun h => hxy (congrArg Sum.inr h)
            exact hne
    obtain ⟨z, _, hzmax⟩ := Finset.exists_max_image (Finset.univ : Finset (BinNode 0 ⊕ Bool))
      T.level Finset.univ_nonempty
    have hall : ∀ x : BinNode 0 ⊕ Bool, T.le x z := by
      intro x
      rcases hcomp x z with h | h
      · exact h
      · have hlev : T.level z ≤ T.level x := T.level_le_of_le h
        have hle2 : T.level x ≤ T.level z := hzmax x (Finset.mem_univ x)
        have hxz : x = z := by
          by_contra hne
          have hlt := T.level_lt_of_lt h (Ne.symm hne)
          omega
        subst hxz; exact T.le_refl _
    have hanc : T.closedAncestors z = Finset.univ := by
      ext x; simp [ForestOrder.mem_closedAncestors, hall x]
    have hpw : pathWeight T (danglingWeight base wD) z = base + w₁ + w₂ := by
      rw [pathWeight_eq_sum, hanc]
      have huniv : (Finset.univ : Finset (BinNode 0 ⊕ Bool)) =
          {.inl .root, .inr true, .inr false} := by
        ext x; cases x with | inl a => cases a; simp | inr b => cases b <;> simp
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [danglingWeight, binWeight_root, wD]; omega
    have hle := (pathWeight_le_weightedDepth T (danglingWeight base wD) z).trans hd
    omega
  | succ h ih =>
    intro attach wD
    set G := danglingTreeGraph (h + 1) attach ⊤
    set w := danglingWeight base wD
    obtain ⟨r, hr⟩ := weightedTreedepth_eq_min_delete_of_connected
      (danglingTreeGraph_connected (h + 1) attach ⊤) w
    rw [hr]
    cases r with
    | inl u =>
      by_cases hru : u = .root
      · subst hru
        rw [alphaSum_succ]
        have hwr : w (.inl .root) = base := binWeight_root base (h + 1)
        rw [hwr]
        by_cases hv1 : v₁.1 < 2 ^ h <;> by_cases hv2 : v₂.1 < 2 ^ h
        · -- Both attach in left subtree
          let emb : danglingTreeGraph h
              (fun b : Bool => if b then ⟨v₁.1, hv1⟩ else ⟨v₂.1, hv2⟩) ⊤ ↪g
              G.induce {z | z ≠ .inl .root} :=
            { toFun
                | .inl x => ⟨.inl (.left x), by simp⟩
                | .inr b => ⟨.inr b, by simp⟩
              inj' := fun a b h1 => by
                cases a <;> cases b
                · exact congrArg Sum.inl (BinNode.left.inj (Sum.inl.inj (congrArg Subtype.val h1)))
                · cases congrArg Subtype.val h1
                · cases congrArg Subtype.val h1
                · exact congrArg Sum.inr (Sum.inr.inj (congrArg Subtype.val h1))
              map_rel_iff' := fun {a b} => by
                cases a with
                | inl x =>
                  cases b with
                  | inl y => rfl
                  | inr d =>
                    cases d
                    · change BinNode.left x = binLeaf v₂ ↔ x = binLeaf ⟨v₂.1, hv2⟩
                      simp [binLeaf_succ_of_lt hv2]
                    · change BinNode.left x = binLeaf v₁ ↔ x = binLeaf ⟨v₁.1, hv1⟩
                      simp [binLeaf_succ_of_lt hv1]
                | inr d =>
                  cases b with
                  | inl y =>
                    cases d
                    · change BinNode.left y = binLeaf v₂ ↔ y = binLeaf ⟨v₂.1, hv2⟩
                      simp [binLeaf_succ_of_lt hv2]
                    · change BinNode.left y = binLeaf v₁ ↔ y = binLeaf ⟨v₁.1, hv1⟩
                      simp [binLeaf_succ_of_lt hv1]
                  | inr d' => rfl }
          have hwt : (w ∘ Subtype.val) ∘ emb = danglingWeight (base + 3) wD := by
            funext z; cases z with | inl x => exact binWeight_left base x | inr _ => rfl
          have hsub := weightedTreedepth_le_of_embedding emb (w ∘ Subtype.val)
          rw [hwt] at hsub
          have hih := ih (base + 3) ⟨v₁.1, hv1⟩ ⟨v₂.1, hv2⟩
          dsimp only at hih
          dsimp only [G, wD] at hsub
          omega
        · -- `v₁` in left, `v₂` in right: `G - root` is STILL connected via `true — false`!
          have hv2' : v₂.1 - 2 ^ h < 2 ^ h := by
            have hv2b : v₂.1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using v₂.2
            omega
          have hconn_rem : (G.induce {z | z ≠ .inl .root}).Connected := by
            have hL : ∀ x : BinNode h, (G.induce {z | z ≠ .inl .root}).Reachable
                ⟨.inr true, by simp⟩ ⟨.inl (.left x), by simp⟩ := by
              intro x
              have ha : (G.induce {z | z ≠ .inl .root}).Adj ⟨.inr true, by simp⟩
                  ⟨.inl (.left (binLeaf ⟨v₁.1, hv1⟩)), by simp⟩ := by
                simp [G, danglingTreeGraph, attach, binLeaf_succ_of_lt hv1]
              let hf : binTreeGraph h →g G.induce {z | z ≠ .inl .root} :=
                ⟨fun y => ⟨.inl (.left y), by simp⟩, fun hadj => hadj⟩
              exact ha.reachable.trans (((binTreeGraph_connected h) (binLeaf ⟨v₁.1, hv1⟩) x).map hf)
            have hR : ∀ x : BinNode h, (G.induce {z | z ≠ .inl .root}).Reachable
                ⟨.inr true, by simp⟩ ⟨.inl (.right x), by simp⟩ := by
              intro x
              have htf : (G.induce {z | z ≠ .inl .root}).Adj ⟨.inr true, by simp⟩
                  ⟨.inr false, by simp⟩ := by simp [G, danglingTreeGraph]
              have ha : (G.induce {z | z ≠ .inl .root}).Adj ⟨.inr false, by simp⟩
                  ⟨.inl (.right (binLeaf ⟨v₂.1 - 2 ^ h, hv2'⟩)), by simp⟩ := by
                simp [G, danglingTreeGraph, attach, binLeaf_succ_of_not_lt hv2]
              let hf : binTreeGraph h →g G.induce {z | z ≠ .inl .root} :=
                ⟨fun y => ⟨.inl (.right y), by simp⟩, fun hadj => hadj⟩
              exact htf.reachable.trans (ha.reachable.trans
                (((binTreeGraph_connected h) (binLeaf ⟨v₂.1 - 2 ^ h, hv2'⟩) x).map hf))
            have : Nonempty {z : BinNode (h + 1) ⊕ Bool // z ≠ .inl .root} :=
              ⟨⟨.inr true, by simp⟩⟩
            have hall : ∀ y : {z : BinNode (h + 1) ⊕ Bool // z ≠ .inl .root},
                (G.induce {z | z ≠ .inl .root}).Reachable ⟨.inr true, by simp⟩ y := by
              rintro ⟨y, hy⟩
              cases y with
              | inl x =>
                cases x with
                | root => exact False.elim (hy rfl)
                | left x' => exact hL x'
                | right x' => exact hR x'
              | inr b =>
                cases b
                · exact SimpleGraph.Adj.reachable (show (G.induce {z | z ≠ .inl .root}).Adj
                    ⟨.inr true, by simp⟩ ⟨.inr false, by simp⟩ by simp [G, danglingTreeGraph])
                · exact Reachable.refl _
            exact SimpleGraph.Connected.mk fun a b => (hall a).symm.trans (hall b)
          obtain ⟨r₂, hr₂⟩ :=
            weightedTreedepth_eq_min_delete_of_connected hconn_rem (w ∘ Subtype.val)
          rw [hr₂]
          rcases r₂ with ⟨r₂v, hr₂ne⟩
          cases r₂v with
          | inl x =>
            cases x with
            | root => exact False.elim (hr₂ne rfl)
            | left x' =>
              have hwx : base + 3 ≤ binWeight base (.left x') :=
                binWeight_ge_add_three_of_ne_root base (by simp)
              let emb : binTreeGraph h ↪g
                  (G.induce {z | z ≠ .inl .root}).induce {z | z ≠ ⟨.inl (.left x'), hr₂ne⟩} :=
                { toFun := fun y => ⟨⟨.inl (.right y), by simp⟩, by simp⟩
                  inj' := fun _ _ h1 =>
                    BinNode.right.inj (Sum.inl.inj (congrArg (fun a => a.1.1) h1))
                  map_rel_iff' := Iff.rfl }
              have hwt : ((w ∘ Subtype.val) ∘ Subtype.val) ∘ emb = binWeight (base + 3) := by
                funext y; exact binWeight_right base y
              have hsub := weightedTreedepth_le_of_embedding emb ((w ∘ Subtype.val) ∘ Subtype.val)
              rw [hwt, weightedTreedepth_binTreeGraph] at hsub
              have hwr2 : (w ∘ Subtype.val) ⟨.inl (.left x'), hr₂ne⟩ =
                  binWeight base (.left x') := rfl
              rw [hwr2]; omega
            | right x' =>
              have hwx : base + 3 ≤ binWeight base (.right x') :=
                binWeight_ge_add_three_of_ne_root base (by simp)
              let emb : binTreeGraph h ↪g
                  (G.induce {z | z ≠ .inl .root}).induce {z | z ≠ ⟨.inl (.right x'), hr₂ne⟩} :=
                { toFun := fun y => ⟨⟨.inl (.left y), by simp⟩, by simp⟩
                  inj' := fun _ _ h1 =>
                    BinNode.left.inj (Sum.inl.inj (congrArg (fun a => a.1.1) h1))
                  map_rel_iff' := Iff.rfl }
              have hwt : ((w ∘ Subtype.val) ∘ Subtype.val) ∘ emb = binWeight (base + 3) := by
                funext y; exact binWeight_left base y
              have hsub := weightedTreedepth_le_of_embedding emb ((w ∘ Subtype.val) ∘ Subtype.val)
              rw [hwt, weightedTreedepth_binTreeGraph] at hsub
              have hwr2 : (w ∘ Subtype.val) ⟨.inl (.right x'), hr₂ne⟩ =
                  binWeight base (.right x') := rfl
              rw [hwr2]; omega
          | inr b =>
            cases b with
            | true =>
              let emb : danglingTreeGraph h (fun _ : Unit => ⟨v₂.1 - 2 ^ h, hv2'⟩) ⊥ ↪g
                  (G.induce {z | z ≠ .inl .root}).induce {z | z ≠ ⟨.inr true, hr₂ne⟩} :=
                { toFun
                    | .inl y => ⟨⟨.inl (.right y), by simp⟩, by simp⟩
                    | .inr _ => ⟨⟨.inr false, by simp⟩, by simp⟩
                  inj' := fun a c h1 => by
                    cases a <;> cases c
                    · exact congrArg Sum.inl
                        (BinNode.right.inj (Sum.inl.inj (congrArg (fun p => p.1.1) h1)))
                    · cases congrArg (fun p => p.1.1) h1
                    · cases congrArg (fun p => p.1.1) h1
                    · rfl
                  map_rel_iff' := fun {a c} => by
                    cases a with
                    | inl x =>
                      cases c with
                      | inl y => rfl
                      | inr _ =>
                        change BinNode.right x = binLeaf v₂ ↔ x = binLeaf ⟨v₂.1 - 2 ^ h, hv2'⟩
                        simp [binLeaf_succ_of_not_lt hv2]
                    | inr _ =>
                      cases c with
                      | inl y =>
                        change BinNode.right y = binLeaf v₂ ↔ y = binLeaf ⟨v₂.1 - 2 ^ h, hv2'⟩
                        simp [binLeaf_succ_of_not_lt hv2]
                      | inr _ => change (false : Bool) ≠ false ↔ False; simp }
              have hwt : ((w ∘ Subtype.val) ∘ Subtype.val) ∘ emb =
                  danglingWeight (base + 3) (fun _ : Unit => w₂) := by
                funext z; cases z with | inl y => exact binWeight_right base y | inr _ => rfl
              have hsub := weightedTreedepth_le_of_embedding emb ((w ∘ Subtype.val) ∘ Subtype.val)
              rw [hwt] at hsub
              have h1 := weightedTreedepth_danglingTree_unit_ge (base + 3) h
                ⟨v₂.1 - 2 ^ h, hv2'⟩ hw₂
              have hwr2 : (w ∘ Subtype.val) ⟨.inr true, hr₂ne⟩ = w₁ := rfl
              rw [hwr2]; omega
            | false =>
              let emb : danglingTreeGraph h (fun _ : Unit => ⟨v₁.1, hv1⟩) ⊥ ↪g
                  (G.induce {z | z ≠ .inl .root}).induce {z | z ≠ ⟨.inr false, hr₂ne⟩} :=
                { toFun
                    | .inl y => ⟨⟨.inl (.left y), by simp⟩, by simp⟩
                    | .inr _ => ⟨⟨.inr true, by simp⟩, by simp⟩
                  inj' := fun a c h1 => by
                    cases a <;> cases c
                    · exact congrArg Sum.inl
                        (BinNode.left.inj (Sum.inl.inj (congrArg (fun p => p.1.1) h1)))
                    · cases congrArg (fun p => p.1.1) h1
                    · cases congrArg (fun p => p.1.1) h1
                    · rfl
                  map_rel_iff' := fun {a c} => by
                    cases a with
                    | inl x =>
                      cases c with
                      | inl y => rfl
                      | inr _ =>
                        change BinNode.left x = binLeaf v₁ ↔ x = binLeaf ⟨v₁.1, hv1⟩
                        simp [binLeaf_succ_of_lt hv1]
                    | inr _ =>
                      cases c with
                      | inl y =>
                        change BinNode.left y = binLeaf v₁ ↔ y = binLeaf ⟨v₁.1, hv1⟩
                        simp [binLeaf_succ_of_lt hv1]
                      | inr _ => change (true : Bool) ≠ true ↔ False; simp }
              have hwt : ((w ∘ Subtype.val) ∘ Subtype.val) ∘ emb =
                  danglingWeight (base + 3) (fun _ : Unit => w₁) := by
                funext z; cases z with | inl y => exact binWeight_left base y | inr _ => rfl
              have hsub := weightedTreedepth_le_of_embedding emb ((w ∘ Subtype.val) ∘ Subtype.val)
              rw [hwt] at hsub
              have h1 := weightedTreedepth_danglingTree_unit_ge (base + 3) h ⟨v₁.1, hv1⟩ hw₁
              have hwr2 : (w ∘ Subtype.val) ⟨.inr false, hr₂ne⟩ = w₂ := rfl
              rw [hwr2]; omega
        · -- `v₁` in right, `v₂` in left: symmetric to the previous case
          have hv1' : v₁.1 - 2 ^ h < 2 ^ h := by
            have hv1b : v₁.1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using v₁.2
            omega
          have hconn_rem : (G.induce {z | z ≠ .inl .root}).Connected := by
            have hR : ∀ x : BinNode h, (G.induce {z | z ≠ .inl .root}).Reachable
                ⟨.inr true, by simp⟩ ⟨.inl (.right x), by simp⟩ := by
              intro x
              have ha : (G.induce {z | z ≠ .inl .root}).Adj ⟨.inr true, by simp⟩
                  ⟨.inl (.right (binLeaf ⟨v₁.1 - 2 ^ h, hv1'⟩)), by simp⟩ := by
                simp [G, danglingTreeGraph, attach, binLeaf_succ_of_not_lt hv1]
              let hf : binTreeGraph h →g G.induce {z | z ≠ .inl .root} :=
                ⟨fun y => ⟨.inl (.right y), by simp⟩, fun hadj => hadj⟩
              exact ha.reachable.trans
                (((binTreeGraph_connected h) (binLeaf ⟨v₁.1 - 2 ^ h, hv1'⟩) x).map hf)
            have hL : ∀ x : BinNode h, (G.induce {z | z ≠ .inl .root}).Reachable
                ⟨.inr true, by simp⟩ ⟨.inl (.left x), by simp⟩ := by
              intro x
              have htf : (G.induce {z | z ≠ .inl .root}).Adj ⟨.inr true, by simp⟩
                  ⟨.inr false, by simp⟩ := by simp [G, danglingTreeGraph]
              have ha : (G.induce {z | z ≠ .inl .root}).Adj ⟨.inr false, by simp⟩
                  ⟨.inl (.left (binLeaf ⟨v₂.1, hv2⟩)), by simp⟩ := by
                simp [G, danglingTreeGraph, attach, binLeaf_succ_of_lt hv2]
              let hf : binTreeGraph h →g G.induce {z | z ≠ .inl .root} :=
                ⟨fun y => ⟨.inl (.left y), by simp⟩, fun hadj => hadj⟩
              exact htf.reachable.trans (ha.reachable.trans
                (((binTreeGraph_connected h) (binLeaf ⟨v₂.1, hv2⟩) x).map hf))
            have : Nonempty {z : BinNode (h + 1) ⊕ Bool // z ≠ .inl .root} :=
              ⟨⟨.inr true, by simp⟩⟩
            have hall : ∀ y : {z : BinNode (h + 1) ⊕ Bool // z ≠ .inl .root},
                (G.induce {z | z ≠ .inl .root}).Reachable ⟨.inr true, by simp⟩ y := by
              rintro ⟨y, hy⟩
              cases y with
              | inl x =>
                cases x with
                | root => exact False.elim (hy rfl)
                | left x' => exact hL x'
                | right x' => exact hR x'
              | inr b =>
                cases b
                · exact SimpleGraph.Adj.reachable (show (G.induce {z | z ≠ .inl .root}).Adj
                    ⟨.inr true, by simp⟩ ⟨.inr false, by simp⟩ by simp [G, danglingTreeGraph])
                · exact Reachable.refl _
            exact SimpleGraph.Connected.mk fun a b => (hall a).symm.trans (hall b)
          obtain ⟨r₂, hr₂⟩ :=
            weightedTreedepth_eq_min_delete_of_connected hconn_rem (w ∘ Subtype.val)
          rw [hr₂]
          rcases r₂ with ⟨r₂v, hr₂ne⟩
          cases r₂v with
          | inl x =>
            cases x with
            | root => exact False.elim (hr₂ne rfl)
            | left x' =>
              have hwx : base + 3 ≤ binWeight base (.left x') :=
                binWeight_ge_add_three_of_ne_root base (by simp)
              let emb : binTreeGraph h ↪g
                  (G.induce {z | z ≠ .inl .root}).induce {z | z ≠ ⟨.inl (.left x'), hr₂ne⟩} :=
                { toFun := fun y => ⟨⟨.inl (.right y), by simp⟩, by simp⟩
                  inj' := fun _ _ h1 =>
                    BinNode.right.inj (Sum.inl.inj (congrArg (fun a => a.1.1) h1))
                  map_rel_iff' := Iff.rfl }
              have hwt : ((w ∘ Subtype.val) ∘ Subtype.val) ∘ emb = binWeight (base + 3) := by
                funext y; exact binWeight_right base y
              have hsub := weightedTreedepth_le_of_embedding emb ((w ∘ Subtype.val) ∘ Subtype.val)
              rw [hwt, weightedTreedepth_binTreeGraph] at hsub
              have hwr2 : (w ∘ Subtype.val) ⟨.inl (.left x'), hr₂ne⟩ =
                  binWeight base (.left x') := rfl
              rw [hwr2]; omega
            | right x' =>
              have hwx : base + 3 ≤ binWeight base (.right x') :=
                binWeight_ge_add_three_of_ne_root base (by simp)
              let emb : binTreeGraph h ↪g
                  (G.induce {z | z ≠ .inl .root}).induce {z | z ≠ ⟨.inl (.right x'), hr₂ne⟩} :=
                { toFun := fun y => ⟨⟨.inl (.left y), by simp⟩, by simp⟩
                  inj' := fun _ _ h1 =>
                    BinNode.left.inj (Sum.inl.inj (congrArg (fun a => a.1.1) h1))
                  map_rel_iff' := Iff.rfl }
              have hwt : ((w ∘ Subtype.val) ∘ Subtype.val) ∘ emb = binWeight (base + 3) := by
                funext y; exact binWeight_left base y
              have hsub := weightedTreedepth_le_of_embedding emb ((w ∘ Subtype.val) ∘ Subtype.val)
              rw [hwt, weightedTreedepth_binTreeGraph] at hsub
              have hwr2 : (w ∘ Subtype.val) ⟨.inl (.right x'), hr₂ne⟩ =
                  binWeight base (.right x') := rfl
              rw [hwr2]; omega
          | inr b =>
            cases b with
            | true =>
              let emb : danglingTreeGraph h (fun _ : Unit => ⟨v₂.1, hv2⟩) ⊥ ↪g
                  (G.induce {z | z ≠ .inl .root}).induce {z | z ≠ ⟨.inr true, hr₂ne⟩} :=
                { toFun
                    | .inl y => ⟨⟨.inl (.left y), by simp⟩, by simp⟩
                    | .inr _ => ⟨⟨.inr false, by simp⟩, by simp⟩
                  inj' := fun a c h1 => by
                    cases a <;> cases c
                    · exact congrArg Sum.inl
                        (BinNode.left.inj (Sum.inl.inj (congrArg (fun p => p.1.1) h1)))
                    · cases congrArg (fun p => p.1.1) h1
                    · cases congrArg (fun p => p.1.1) h1
                    · rfl
                  map_rel_iff' := fun {a c} => by
                    cases a with
                    | inl x =>
                      cases c with
                      | inl y => rfl
                      | inr _ =>
                        change BinNode.left x = binLeaf v₂ ↔ x = binLeaf ⟨v₂.1, hv2⟩
                        simp [binLeaf_succ_of_lt hv2]
                    | inr _ =>
                      cases c with
                      | inl y =>
                        change BinNode.left y = binLeaf v₂ ↔ y = binLeaf ⟨v₂.1, hv2⟩
                        simp [binLeaf_succ_of_lt hv2]
                      | inr _ => change (false : Bool) ≠ false ↔ False; simp }
              have hwt : ((w ∘ Subtype.val) ∘ Subtype.val) ∘ emb =
                  danglingWeight (base + 3) (fun _ : Unit => w₂) := by
                funext z; cases z with | inl y => exact binWeight_left base y | inr _ => rfl
              have hsub := weightedTreedepth_le_of_embedding emb ((w ∘ Subtype.val) ∘ Subtype.val)
              rw [hwt] at hsub
              have h1 := weightedTreedepth_danglingTree_unit_ge (base + 3) h ⟨v₂.1, hv2⟩ hw₂
              have hwr2 : (w ∘ Subtype.val) ⟨.inr true, hr₂ne⟩ = w₁ := rfl
              rw [hwr2]; omega
            | false =>
              let emb : danglingTreeGraph h (fun _ : Unit => ⟨v₁.1 - 2 ^ h, hv1'⟩) ⊥ ↪g
                  (G.induce {z | z ≠ .inl .root}).induce {z | z ≠ ⟨.inr false, hr₂ne⟩} :=
                { toFun
                    | .inl y => ⟨⟨.inl (.right y), by simp⟩, by simp⟩
                    | .inr _ => ⟨⟨.inr true, by simp⟩, by simp⟩
                  inj' := fun a c h1 => by
                    cases a <;> cases c
                    · exact congrArg Sum.inl
                        (BinNode.right.inj (Sum.inl.inj (congrArg (fun p => p.1.1) h1)))
                    · cases congrArg (fun p => p.1.1) h1
                    · cases congrArg (fun p => p.1.1) h1
                    · rfl
                  map_rel_iff' := fun {a c} => by
                    cases a with
                    | inl x =>
                      cases c with
                      | inl y => rfl
                      | inr _ =>
                        change BinNode.right x = binLeaf v₁ ↔ x = binLeaf ⟨v₁.1 - 2 ^ h, hv1'⟩
                        simp [binLeaf_succ_of_not_lt hv1]
                    | inr _ =>
                      cases c with
                      | inl y =>
                        change BinNode.right y = binLeaf v₁ ↔ y = binLeaf ⟨v₁.1 - 2 ^ h, hv1'⟩
                        simp [binLeaf_succ_of_not_lt hv1]
                      | inr _ => change (true : Bool) ≠ true ↔ False; simp }
              have hwt : ((w ∘ Subtype.val) ∘ Subtype.val) ∘ emb =
                  danglingWeight (base + 3) (fun _ : Unit => w₁) := by
                funext z; cases z with | inl y => exact binWeight_right base y | inr _ => rfl
              have hsub := weightedTreedepth_le_of_embedding emb ((w ∘ Subtype.val) ∘ Subtype.val)
              rw [hwt] at hsub
              have h1 := weightedTreedepth_danglingTree_unit_ge (base + 3) h
                ⟨v₁.1 - 2 ^ h, hv1'⟩ hw₁
              have hwr2 : (w ∘ Subtype.val) ⟨.inr false, hr₂ne⟩ = w₂ := rfl
              rw [hwr2]; omega
        · -- Both attach in right subtree
          have hv1' : v₁.1 - 2 ^ h < 2 ^ h := by
            have hv1b : v₁.1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using v₁.2
            omega
          have hv2' : v₂.1 - 2 ^ h < 2 ^ h := by
            have hv2b : v₂.1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using v₂.2
            omega
          let emb : danglingTreeGraph h
              (fun b : Bool => if b then ⟨v₁.1 - 2 ^ h, hv1'⟩ else ⟨v₂.1 - 2 ^ h, hv2'⟩) ⊤ ↪g
              G.induce {z | z ≠ .inl .root} :=
            { toFun
                | .inl x => ⟨.inl (.right x), by simp⟩
                | .inr b => ⟨.inr b, by simp⟩
              inj' := fun a b h1 => by
                cases a <;> cases b
                · exact congrArg Sum.inl (BinNode.right.inj (Sum.inl.inj (congrArg Subtype.val h1)))
                · cases congrArg Subtype.val h1
                · cases congrArg Subtype.val h1
                · exact congrArg Sum.inr (Sum.inr.inj (congrArg Subtype.val h1))
              map_rel_iff' := fun {a b} => by
                cases a with
                | inl x =>
                  cases b with
                  | inl y => rfl
                  | inr d =>
                    cases d
                    · change BinNode.right x = binLeaf v₂ ↔ x = binLeaf ⟨v₂.1 - 2 ^ h, hv2'⟩
                      simp [binLeaf_succ_of_not_lt hv2]
                    · change BinNode.right x = binLeaf v₁ ↔ x = binLeaf ⟨v₁.1 - 2 ^ h, hv1'⟩
                      simp [binLeaf_succ_of_not_lt hv1]
                | inr d =>
                  cases b with
                  | inl y =>
                    cases d
                    · change BinNode.right y = binLeaf v₂ ↔ y = binLeaf ⟨v₂.1 - 2 ^ h, hv2'⟩
                      simp [binLeaf_succ_of_not_lt hv2]
                    · change BinNode.right y = binLeaf v₁ ↔ y = binLeaf ⟨v₁.1 - 2 ^ h, hv1'⟩
                      simp [binLeaf_succ_of_not_lt hv1]
                  | inr d' => rfl }
          have hwt : (w ∘ Subtype.val) ∘ emb = danglingWeight (base + 3) wD := by
            funext z; cases z with | inl x => exact binWeight_right base x | inr _ => rfl
          have hsub := weightedTreedepth_le_of_embedding emb (w ∘ Subtype.val)
          rw [hwt] at hsub
          have hih := ih (base + 3) ⟨v₁.1 - 2 ^ h, hv1'⟩ ⟨v₂.1 - 2 ^ h, hv2'⟩
          dsimp only at hih
          dsimp only [G, wD] at hsub
          omega
      · exact danglingTree_delete_nonroot_ge base h attach ⊤ wD hru
    | inr b =>
      cases b with
      | true =>
        let emb : danglingTreeGraph (h + 1) (fun _ : Unit => v₂) ⊥ ↪g
            G.induce {z | z ≠ .inr true} :=
          { toFun
              | .inl x => ⟨.inl x, by simp⟩
              | .inr _ => ⟨.inr false, by simp⟩
            inj' := fun a c h1 => by
              cases a <;> cases c
              · exact congrArg Sum.inl (Sum.inl.inj (congrArg Subtype.val h1))
              · cases congrArg Subtype.val h1
              · cases congrArg Subtype.val h1
              · rfl
            map_rel_iff' := fun {a c} => by
              cases a <;> cases c
              · rfl
              · rfl
              · rfl
              · change (false : Bool) ≠ false ↔ False; simp }
        have hwt : (w ∘ Subtype.val) ∘ emb = danglingWeight base (fun _ : Unit => w₂) := by
          funext z; cases z <;> rfl
        have hsub := weightedTreedepth_le_of_embedding emb (w ∘ Subtype.val)
        rw [hwt] at hsub
        have h1 := weightedTreedepth_danglingTree_unit_ge base (h + 1) v₂ hw₂
        have hwr : w (.inr true) = w₁ := rfl
        rw [hwr]; dsimp only [G] at hsub ⊢; omega
      | false =>
        let emb : danglingTreeGraph (h + 1) (fun _ : Unit => v₁) ⊥ ↪g
            G.induce {z | z ≠ .inr false} :=
          { toFun
              | .inl x => ⟨.inl x, by simp⟩
              | .inr _ => ⟨.inr true, by simp⟩
            inj' := fun a c h1 => by
              cases a <;> cases c
              · exact congrArg Sum.inl (Sum.inl.inj (congrArg Subtype.val h1))
              · cases congrArg Subtype.val h1
              · cases congrArg Subtype.val h1
              · rfl
            map_rel_iff' := fun {a c} => by
              cases a <;> cases c
              · rfl
              · rfl
              · rfl
              · change (true : Bool) ≠ true ↔ False; simp }
        have hwt : (w ∘ Subtype.val) ∘ emb = danglingWeight base (fun _ : Unit => w₁) := by
          funext z; cases z <;> rfl
        have hsub := weightedTreedepth_le_of_embedding emb (w ∘ Subtype.val)
        rw [hwt] at hsub
        have h1 := weightedTreedepth_danglingTree_unit_ge base (h + 1) v₁ hw₁
        have hwr : w (.inr false) = w₂ := rfl
        rw [hwr]; dsimp only [G] at hsub ⊢; omega

/-- General Part 1 of **Lemma 3** (`lem:tree-dec-of-trees`, `main.tex:847-848`) on any finite
type `D` of dangling vertices:
- lower bound `alphaSum base h` always,
- lower bound `alphaSum base h + wD d` for every `d : D` with `wD d ≤ 2`,
- lower bound `alphaSum base h + 3` if two dangling vertices are adjacent with `3 ≤ wD d₁ + wD d₂`,
- exact value `alphaSum base h + Finset.univ.sup wD` when there are no edges between dangling
  vertices (`adjD = ⊥`). -/
theorem weightedTreedepth_danglingTree_ge_alpha (base h : ℕ) {D : Type*} [Fintype D]
    (attach : D → Fin (2 ^ h)) (adjD : SimpleGraph D) (wD : D → ℕ) :
    alphaSum base h ≤
      weightedTreedepth (danglingTreeGraph h attach adjD) (danglingWeight base wD) := by
  let emb : binTreeGraph h ↪g danglingTreeGraph h attach adjD :=
    { toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }
  have hwt : danglingWeight base wD ∘ emb = binWeight base := rfl
  rw [← weightedTreedepth_binTreeGraph base h, ← hwt]
  exact weightedTreedepth_le_of_embedding emb _

theorem weightedTreedepth_danglingTree_ge_of_mem (base h : ℕ) {D : Type*} [Fintype D]
    (attach : D → Fin (2 ^ h)) (adjD : SimpleGraph D) (wD : D → ℕ)
    {d : D} (hwd : wD d ≤ 2) :
    alphaSum base h + wD d ≤
      weightedTreedepth (danglingTreeGraph h attach adjD) (danglingWeight base wD) := by
  let emb : danglingTreeGraph h (fun _ : Unit => attach d) ⊥ ↪g danglingTreeGraph h attach adjD :=
    { toFun | .inl x => .inl x | .inr () => .inr d
      inj' := fun a b h1 => by cases a <;> cases b <;> simp at h1 <;> simp [h1]
      map_rel_iff' := fun {a b} => by
        cases a <;> cases b
        · rfl
        · rfl
        · rfl
        · simp [danglingTreeGraph] }
  have hwt : danglingWeight base wD ∘ emb = danglingWeight base (fun _ : Unit => wD d) := by
    funext z; cases z <;> rfl
  exact (weightedTreedepth_danglingTree_unit_ge base h (attach d) hwd).trans
    (hwt ▸ weightedTreedepth_le_of_embedding emb _)

theorem weightedTreedepth_danglingTree_ge_add_three_of_adj (base h : ℕ) {D : Type*} [Fintype D]
    (attach : D → Fin (2 ^ h)) (adjD : SimpleGraph D) (wD : D → ℕ)
    {d₁ d₂ : D} (hadj : adjD.Adj d₁ d₂) (hw₁ : wD d₁ ≤ 2) (hw₂ : wD d₂ ≤ 2)
    (hsum : 3 ≤ wD d₁ + wD d₂) :
    alphaSum base h + 3 ≤
      weightedTreedepth (danglingTreeGraph h attach adjD) (danglingWeight base wD) := by
  have hne : d₁ ≠ d₂ := adjD.ne_of_adj hadj
  have hadj' : adjD.Adj d₂ d₁ := SimpleGraph.Adj.symm hadj
  let emb : danglingTreeGraph h (fun b : Bool => if b then attach d₁ else attach d₂) ⊤ ↪g
      danglingTreeGraph h attach adjD :=
    { toFun | .inl x => .inl x | .inr true => .inr d₁ | .inr false => .inr d₂
      inj' := fun a b h1 => by
        cases a with
        | inl x =>
          cases b with
          | inl y => exact congrArg Sum.inl (Sum.inl.inj h1)
          | inr d => cases d <;> cases h1
        | inr d =>
          cases d with
          | true =>
            cases b with
            | inl _ => cases h1
            | inr d' =>
              cases d' with
              | true => rfl
              | false => exact False.elim (hne (Sum.inr.inj h1))
          | false =>
            cases b with
            | inl _ => cases h1
            | inr d' =>
              cases d' with
              | true => exact False.elim (hne.symm (Sum.inr.inj h1))
              | false => rfl
      map_rel_iff' := fun {a b} => by
        cases a with
        | inl x =>
          cases b with | inl y => rfl | inr d => cases d <;> rfl
        | inr d =>
          cases d with
          | true =>
            cases b with
            | inl _ => rfl
            | inr d' =>
              cases d' with
              | true => simp [danglingTreeGraph]
              | false => exact ⟨fun _ => by simp [danglingTreeGraph], fun _ => hadj⟩
          | false =>
            cases b with
            | inl _ => rfl
            | inr d' =>
              cases d' with
              | true => exact ⟨fun _ => by simp [danglingTreeGraph], fun _ => hadj'⟩
              | false => simp [danglingTreeGraph] }
  have hwt : danglingWeight base wD ∘ emb =
      danglingWeight base (fun b : Bool => if b then wD d₁ else wD d₂) := by
    funext z; cases z with | inl _ => rfl | inr b => cases b <;> rfl
  exact (weightedTreedepth_danglingTree_pair_ge base h (attach d₁) (attach d₂)
    hw₁ hw₂ hsum).trans (hwt ▸ weightedTreedepth_le_of_embedding emb _)

end Papers.arxiv_2510_18584
