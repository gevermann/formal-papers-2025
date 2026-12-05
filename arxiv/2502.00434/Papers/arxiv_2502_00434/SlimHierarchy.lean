module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.SlimBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slim Function Hierarchy: Complete OBDDs to Complete SDNNFs

Formalization of the compilation of complete OBDDs into complete d-SDNNFs from Section 3.1 of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF* (`arXiv:2502.00434`), building on `SlimBase`:

1. **General complete OBDD to complete d-SDNNF (`lemma:slimOBDDgiveNiceSDNNF`)**:
   `CompleteOBDD.toCompleteSDNNF` (width `≤ 4 * B.width ^ 3` on arbitrary vtrees, deterministic)
   and `IsSlimForCompleteOBDD.isSlimForCompleteSDNNF` (`h`-slim for complete OBDDs implies
   `4 * h ^ 3`-slim for complete SDNNFs).
2. **Right-linear OBDD compilation (`claim:split_OBDD`)**:
   `CompleteOBDD.toCompleteSDNNF_of_rightLinear` (width `≤ 4 * B.width` on right-linear vtrees).
3. **Concrete nontrivial witnesses**: balanced cut on a 4-leaf vtree and OBDD-to-SDNNF
   compilation on parity (both general and right-linear vtrees).

## Source correspondence

Corresponds to `main.tex`:
- `\label{claim:split_OBDD}`: `CompleteOBDD.toCompleteSDNNF_of_rightLinear`.
- `\label{lemma:slimOBDDgiveNiceSDNNF}`: `CompleteOBDD.toCompleteSDNNF`,
  `IsSlimForCompleteOBDD.isSlimForCompleteSDNNF`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Compiling Complete OBDDs into Complete SDNNFs -/

section OBDDToSDNNF

private def subtreeOf {V : Type*} (τ : Vtree V) (p : {p : List Bool // p ∈ τ.ValidPos}) : Vtree V :=
  (τ.subtreeAt p.1).get p.2

private lemma subtreeAt_eq_subtreeOf {V : Type*} (τ : Vtree V)
    (p : {p : List Bool // p ∈ τ.ValidPos}) : τ.subtreeAt p.1 = some (subtreeOf τ p) :=
  (Option.some_get p.2).symm

private lemma leftChild_valid {V : Type*} {τ l r : Vtree V}
    {p : {p : List Bool // p ∈ τ.ValidPos}} (h : subtreeOf τ p = .node l r) :
    p.1 ++ [false] ∈ τ.ValidPos := by
  rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_append, subtreeAt_eq_subtreeOf, h]; simp

private lemma rightChild_valid {V : Type*} {τ l r : Vtree V}
    {p : {p : List Bool // p ∈ τ.ValidPos}} (h : subtreeOf τ p = .node l r) :
    p.1 ++ [true] ∈ τ.ValidPos := by
  rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_append, subtreeAt_eq_subtreeOf, h]; simp

private lemma posRange_lt_len {V : Type*} {n : ℕ} {π : Fin n ≃ V} {τ : Vtree V}
    (hvars : τ.vars = List.ofFn π) (p : {p : List Bool // p ∈ τ.ValidPos}) :
    (Vtree.posRange τ p.1).1 < (Vtree.posRange τ p.1).2 ∧
    (Vtree.posRange τ p.1).2 ≤ n ∧
    (Vtree.posRange τ p.1).2 = (Vtree.posRange τ p.1).1 + (subtreeOf τ p).vars.length ∧
    ∀ (t : ℕ) (ht : t < (subtreeOf τ p).vars.length),
      π ⟨(Vtree.posRange τ p.1).1 + t, by
        have hb := Vtree.posRange_bounds τ p.1 (subtreeOf τ p) (subtreeAt_eq_subtreeOf τ p)
        have hlen : τ.vars.length = n := by rw [hvars, List.length_ofFn]
        omega⟩ = (subtreeOf τ p).vars[t]'ht := by
  obtain ⟨h1, h2, h3⟩ := Vtree.posRange_spec τ p.1 (subtreeOf τ p) (subtreeAt_eq_subtreeOf τ p)
  have hlen : τ.vars.length = n := by rw [hvars, List.length_ofFn]
  have hpos := (subtreeOf τ p).one_le_vars_length
  refine ⟨by omega, by omega, h1, fun t ht ↦ ?_⟩
  have hv := h3 t ht
  have hlt : (Vtree.posRange τ p.1).1 + t < (List.ofFn π).length := by simp; omega
  have hget : τ.vars[(Vtree.posRange τ p.1).1 + t]'(by omega) =
      (List.ofFn π)[(Vtree.posRange τ p.1).1 + t]'hlt := by simp [hvars]
  rw [hget, List.getElem_ofFn] at hv; exact hv

private def sStart {V : Type*} (τ : Vtree V) (p : {p : List Bool // p ∈ τ.ValidPos}) : ℕ :=
  (Vtree.posRange τ p.1).1

private def sStop {V : Type*} (τ : Vtree V) (p : {p : List Bool // p ∈ τ.ValidPos}) : ℕ :=
  (Vtree.posRange τ p.1).2

private def isNodeTree {V : Type*} : Vtree V → Bool
  | .leaf _ => false | .node _ _ => true

private def leftLenTree {V : Type*} : Vtree V → ℕ
  | .leaf _ => 0 | .node l _ => l.vars.length

private def leafVar {V : Type*} (v₀ : V) : Vtree V → V
  | .leaf v => v | .node _ _ => v₀

private def sMid {V : Type*} (τ : Vtree V) (p : {p : List Bool // p ∈ τ.ValidPos}) : ℕ :=
  sStart τ p + leftLenTree (subtreeOf τ p)

private lemma obdd_cast_eq_iff {n : ℕ} {w : Fin n → ℕ} {i j : Fin (n + 1)} (h : i = j)
    (u : OBDDNode w i) (v : OBDDNode w j) :
    OBDDNode.cast h u = v ↔ u = OBDDNode.cast h.symm v := by subst h; rfl

private lemma sliceReach_cast {V : Type*} {n : ℕ} {π : Fin n ≃ V} (B : CompleteOBDD V π)
    (α : V → Bool) {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (hle₁ : i₁ ≤ j₁) (hj₁ : j₁ ≤ n) (hle₂ : i₂ ≤ j₂) (hj₂ : j₂ ≤ n)
    (u : OBDDNode B.levelWidth ⟨i₂, by omega⟩)
    (v : OBDDNode B.levelWidth ⟨j₂, Nat.lt_succ_of_le hj₂⟩) :
    (B.sliceReach α i₁ j₁ hle₁ hj₁ (OBDDNode.cast (i := ⟨i₂, by omega⟩)
        (j := ⟨i₁, by omega⟩) (Fin.ext hi.symm) u) =
      OBDDNode.cast (i := ⟨j₂, Nat.lt_succ_of_le hj₂⟩)
        (j := ⟨j₁, Nat.lt_succ_of_le hj₁⟩) (Fin.ext hj.symm) v) ↔
    (B.sliceReach α i₂ j₂ hle₂ hj₂ u = v) := by subst hi; subst hj; rfl

section SliceCompilation

private lemma sStart_lt_sStop {V : Type*} {n : ℕ} {π : Fin n ≃ V} {τ : Vtree V}
    (hvars : τ.vars = List.ofFn π) (p : {p : List Bool // p ∈ τ.ValidPos}) :
    sStart τ p < sStop τ p := (posRange_lt_len hvars p).1

private lemma sStop_le {V : Type*} {n : ℕ} {π : Fin n ≃ V} {τ : Vtree V}
    (hvars : τ.vars = List.ofFn π) (p : {p : List Bool // p ∈ τ.ValidPos}) :
    sStop τ p ≤ n := (posRange_lt_len hvars p).2.1

private lemma sStart_lt {V : Type*} {n : ℕ} {π : Fin n ≃ V} {τ : Vtree V}
    (hvars : τ.vars = List.ofFn π) (p : {p : List Bool // p ∈ τ.ValidPos}) :
    sStart τ p < n := Nat.lt_of_lt_of_le (sStart_lt_sStop hvars p) (sStop_le hvars p)

private lemma sMid_bounds {V : Type*} {n : ℕ} {π : Fin n ≃ V} {τ : Vtree V}
    (hvars : τ.vars = List.ofFn π) (p : {p : List Bool // p ∈ τ.ValidPos})
    (hn : isNodeTree (subtreeOf τ p) = true) :
    sStart τ p < sMid τ p ∧ sMid τ p < sStop τ p := by
  cases h : subtreeOf τ p with
  | leaf _ => simp [isNodeTree, h] at hn
  | node l r =>
    have h2 := (posRange_lt_len hvars p).2.2.1; rw [h, Vtree.vars_node, List.length_append] at h2
    have hl := l.one_le_vars_length; have hr := r.one_le_vars_length
    dsimp only [sMid, sStart, sStop] at h2 ⊢; rw [h]; dsimp only [leftLenTree]; omega

private lemma sMid_lt {V : Type*} {n : ℕ} {π : Fin n ≃ V} {τ : Vtree V}
    (hvars : τ.vars = List.ofFn π) (p : {p : List Bool // p ∈ τ.ValidPos})
    (hn : isNodeTree (subtreeOf τ p) = true) : sMid τ p < n :=
  Nat.lt_of_lt_of_le (sMid_bounds hvars p hn).2 (sStop_le hvars p)

private lemma sStop_of_not_isNode {V : Type*} {n : ℕ} {π : Fin n ≃ V} {τ : Vtree V}
    (hvars : τ.vars = List.ofFn π) {p : {p : List Bool // p ∈ τ.ValidPos}}
    (hl : isNodeTree (subtreeOf τ p) = false) : sStop τ p = sStart τ p + 1 := by
  cases h : subtreeOf τ p with
  | node _ _ => simp [isNodeTree, h] at hl
  | leaf _ => have h2 := (posRange_lt_len hvars p).2.2.1; rw [h] at h2; exact h2

private lemma leftChild_valid_of_isNode {V : Type*} {τ : Vtree V}
    {p : {p : List Bool // p ∈ τ.ValidPos}} (hn : isNodeTree (subtreeOf τ p) = true) :
    p.1 ++ [false] ∈ τ.ValidPos := by
  cases h : subtreeOf τ p with
  | leaf _ => simp [isNodeTree, h] at hn
  | node _ _ => exact leftChild_valid h

private lemma rightChild_valid_of_isNode {V : Type*} {τ : Vtree V}
    {p : {p : List Bool // p ∈ τ.ValidPos}} (hn : isNodeTree (subtreeOf τ p) = true) :
    p.1 ++ [true] ∈ τ.ValidPos := by
  cases h : subtreeOf τ p with
  | leaf _ => simp [isNodeTree, h] at hn
  | node _ _ => exact rightChild_valid h

private lemma posRange_children_of_isNode {V : Type*} (τ : Vtree V)
    {p : {p : List Bool // p ∈ τ.ValidPos}} (hn : isNodeTree (subtreeOf τ p) = true) :
    let pL : {q : List Bool // q ∈ τ.ValidPos} := ⟨p.1 ++ [false], leftChild_valid_of_isNode hn⟩
    let pR : {q : List Bool // q ∈ τ.ValidPos} := ⟨p.1 ++ [true], rightChild_valid_of_isNode hn⟩
    sStart τ pL = sStart τ p ∧ sStop τ pL = sMid τ p ∧
    sStart τ pR = sMid τ p ∧ sStop τ pR = sStop τ p := by
  cases h : subtreeOf τ p with
  | leaf _ => simp [isNodeTree, h] at hn
  | node l r =>
    have hch := Vtree.posRange_append_children τ p.1 l r
      ((subtreeAt_eq_subtreeOf τ p).trans (congrArg some h))
    simpa [sStart, sStop, sMid, leftLenTree, h] using hch

private inductive SliceGate {V : Type*} (τ : Vtree V) (W : ℕ) : Type where
  | leaf (p : {p : List Bool // p ∈ τ.ValidPos})
      (hl : isNodeTree (subtreeOf τ p) = false) (tag : Fin 4)
  | node (p : {p : List Bool // p ∈ τ.ValidPos})
      (hn : isNodeTree (subtreeOf τ p) = true)
      (k : Fin W) (m : Fin (2 * W)) (step : Fin (2 * W - 1))

private def SliceLocal {V : Type*} (τ : Vtree V) (W : ℕ)
    (p : {p : List Bool // p ∈ τ.ValidPos}) : Type :=
  if isNodeTree (subtreeOf τ p) = true then Fin W × Fin (2 * W) × Fin (2 * W - 1) else Fin 4

private instance instFintypeSliceLocal {V : Type*} (τ : Vtree V) (W : ℕ)
    (p : {p : List Bool // p ∈ τ.ValidPos}) : Fintype (SliceLocal τ W p) := by
  dsimp only [SliceLocal]; split_ifs <;> infer_instance

private instance instDecidableEqSliceLocal {V : Type*} (τ : Vtree V) (W : ℕ)
    (p : {p : List Bool // p ∈ τ.ValidPos}) : DecidableEq (SliceLocal τ W p) := by
  dsimp only [SliceLocal]; split_ifs <;> infer_instance

private def sliceGateEquiv {V : Type*} (τ : Vtree V) (W : ℕ) :
    SliceGate τ W ≃ (Σ p : {p : List Bool // p ∈ τ.ValidPos}, SliceLocal τ W p) where
  toFun
    | .leaf p hl tag => ⟨p, _root_.cast (by simp [SliceLocal, hl]) tag⟩
    | .node p hn k m step => ⟨p, _root_.cast (by simp [SliceLocal, hn]) (k, m, step)⟩
  invFun x :=
    if h : isNodeTree (subtreeOf τ x.1) = true then
      let t : Fin W × Fin (2 * W) × Fin (2 * W - 1) := _root_.cast (by simp [SliceLocal, h]) x.2
      .node x.1 h t.1 t.2.1 t.2.2
    else
      let tag : Fin 4 := _root_.cast (by simp [SliceLocal, h]) x.2
      .leaf x.1 (Bool.eq_false_iff.mpr h) tag
  left_inv g := by
    cases g with
    | leaf p hl _ =>
      have hnot : ¬ isNodeTree (subtreeOf τ p) = true := by simp [hl]
      simp [hnot]
    | node _ hn _ _ _ => simp [hn]
  right_inv x := by
    rcases x with ⟨p, _⟩; by_cases h : isNodeTree (subtreeOf τ p) = true <;> simp [h]

private instance instFintypeSliceGate {V : Type*} (τ : Vtree V) (W : ℕ) :
    Fintype (SliceGate τ W) := Fintype.ofEquiv _ (sliceGateEquiv τ W).symm

private instance instDecidableEqSliceGate {V : Type*} (τ : Vtree V) (W : ℕ) :
    DecidableEq (SliceGate τ W) := (sliceGateEquiv τ W).decidableEq

private def slicePos {V : Type*} {τ : Vtree V} {W : ℕ} :
    SliceGate τ W → {p : List Bool // p ∈ τ.ValidPos}
  | .leaf p _ _ => p | .node p _ _ _ _ => p

variable {V : Type*} {n : ℕ} {π : Fin n ≃ V} (B : CompleteOBDD V π) (τ : Vtree V)
  (hvars : τ.vars = List.ofFn π) (hn1 : 1 ≤ n)

private def sliceNodeAt (p : {p : List Bool // p ∈ τ.ValidPos})
    (hn : isNodeTree (subtreeOf τ p) = true)
    (u : OBDDNode B.levelWidth ⟨sStart τ p, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars p))⟩)
    (v : OBDDNode B.levelWidth ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩)
    (st : Fin (2 * B.width - 1)) : SliceGate τ B.width :=
  let ku := u.toFin (sStart_lt hvars p)
  let mv := OBDDNode.equivFinCount B.levelWidth _ v
  .node p hn ⟨ku.val, ku.isLt.trans_le (B.levelWidth_le_width _)⟩
    ⟨mv.val, mv.isLt.trans_le (B.nodeCount_le_two_mul_width hn1 _)⟩ st

private def sliceOut (p : {p : List Bool // p ∈ τ.ValidPos})
    (u : OBDDNode B.levelWidth ⟨sStart τ p, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars p))⟩)
    (v : OBDDNode B.levelWidth ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩) :
    SliceGate τ B.width :=
  if h : isNodeTree (subtreeOf τ p) = true then
    let M := B.levelWidth ⟨sMid τ p, sMid_lt hvars p h⟩
    have hM : 1 ≤ M := B.levelWidth_pos _
    have hMw : M ≤ B.width := B.levelWidth_le_width _
    sliceNodeAt B τ hvars hn1 p h u v ⟨2 * (M - 1), by omega⟩
  else
    let hl : isNodeTree (subtreeOf τ p) = false := Bool.eq_false_iff.mpr h
    let idx : Fin n := ⟨sStart τ p, sStart_lt hvars p⟩
    let ku := u.toFin (sStart_lt hvars p)
    let v' : OBDDNode B.levelWidth idx.succ :=
      OBDDNode.cast (i := ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩) (j := idx.succ)
        (Fin.ext (sStop_of_not_isNode hvars hl)) v
    .leaf p hl (if B.low idx ku = v' then (if B.high idx ku = v' then 1 else 2)
      else (if B.high idx ku = v' then 3 else 0))

@[simp]
private lemma slicePos_sliceOut (p : {p : List Bool // p ∈ τ.ValidPos})
    (u : OBDDNode B.levelWidth ⟨sStart τ p, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars p))⟩)
    (v : OBDDNode B.levelWidth ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩) :
    slicePos (sliceOut B τ hvars hn1 p u v) = p := by
  dsimp only [sliceOut, sliceNodeAt]; split_ifs <;> rfl

private def sliceAndPair (p : {p : List Bool // p ∈ τ.ValidPos})
    (hn : isNodeTree (subtreeOf τ p) = true)
    (u : OBDDNode B.levelWidth ⟨sStart τ p, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars p))⟩)
    (v : OBDDNode B.levelWidth ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩)
    (hIdx : Fin (B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩)) : NNFGate V (SliceGate τ B.width) :=
  let pL : {q : List Bool // q ∈ τ.ValidPos} := ⟨p.1 ++ [false], leftChild_valid_of_isNode hn⟩
  let pR : {q : List Bool // q ∈ τ.ValidPos} := ⟨p.1 ++ [true], rightChild_valid_of_isNode hn⟩
  have hch := posRange_children_of_isNode τ hn
  let uMid := OBDDNode.ofFin (sMid_lt hvars p hn) hIdx
  .and (sliceOut B τ hvars hn1 pL
      (OBDDNode.cast (i := ⟨sStart τ p, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars p))⟩)
        (j := ⟨sStart τ pL, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars pL))⟩)
        (Fin.ext hch.1.symm) u)
      (OBDDNode.cast (i := ⟨sMid τ p, Nat.lt_succ_of_le (Nat.le_of_lt (sMid_lt hvars p hn))⟩)
        (j := ⟨sStop τ pL, Nat.lt_succ_of_le (sStop_le hvars pL)⟩)
        (Fin.ext hch.2.1.symm) uMid))
    (sliceOut B τ hvars hn1 pR
      (OBDDNode.cast (i := ⟨sMid τ p, Nat.lt_succ_of_le (Nat.le_of_lt (sMid_lt hvars p hn))⟩)
        (j := ⟨sStart τ pR, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars pR))⟩)
        (Fin.ext hch.2.2.1.symm) uMid)
      (OBDDNode.cast (i := ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩)
        (j := ⟨sStop τ pR, Nat.lt_succ_of_le (sStop_le hvars pR)⟩)
        (Fin.ext hch.2.2.2.symm) v))

private def sliceGateFn : SliceGate τ B.width → NNFGate V (SliceGate τ B.width)
  | .leaf p _ tag =>
    let v := leafVar (τ.vars.head τ.vars_nonempty) (subtreeOf τ p)
    match tag with
    | ⟨0, _⟩ => .const false | ⟨1, _⟩ => .const true
    | ⟨2, _⟩ => .lit v false | ⟨3, _⟩ => .lit v true
  | .node p hn k m step =>
    if hk : k.val < B.levelWidth ⟨sStart τ p, sStart_lt hvars p⟩ then
      if hm : m.val < OBDDNode.nodeCount B.levelWidth
          ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩ then
        let u := OBDDNode.ofFin (sStart_lt hvars p) ⟨k.val, hk⟩
        let v := (OBDDNode.equivFinCount B.levelWidth _).symm ⟨m.val, hm⟩
        if step.val = 0 then sliceAndPair B τ hvars hn1 p hn u v ⟨0, B.levelWidth_pos _⟩
        else if step.val % 2 = 1 then
          if ht : (step.val + 1) / 2 < B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩ then
            sliceAndPair B τ hvars hn1 p hn u v ⟨(step.val + 1) / 2, ht⟩
          else .const false
        else .or (.node p hn k m ⟨step.val - 2, by have := step.isLt; omega⟩)
                 (.node p hn k m ⟨step.val - 1, by have := step.isLt; omega⟩)
      else .const false
    else .const false

private def sliceRankFn : SliceGate τ B.width → ℕ
  | .leaf p _ _ => (sStop τ p - sStart τ p) * (2 * B.width)
  | .node p _ _ _ step => (sStop τ p - sStart τ p) * (2 * B.width) + step.val

private lemma sliceRank_and_lt :
    ∀ (g g₁ g₂ : SliceGate τ B.width), sliceGateFn B τ hvars hn1 g = .and g₁ g₂ →
      sliceRankFn B τ g₁ < sliceRankFn B τ g ∧ sliceRankFn B τ g₂ < sliceRankFn B τ g := by
  have step_lt : ∀ g : SliceGate τ B.width,
      (match g with | .leaf _ _ _ => 0 | .node _ _ _ _ step => step.val) < 2 * B.width := by
    intro g; cases g with
    | leaf _ _ _ => have := B.width_pos hn1; dsimp only; omega
    | node _ _ _ _ step => have := step.isLt; dsimp only; omega
  have rank_child : ∀ (p : {p : List Bool // p ∈ τ.ValidPos}) (g' : SliceGate τ B.width),
      sStop τ (slicePos g') - sStart τ (slicePos g') < sStop τ p - sStart τ p →
      sliceRankFn B τ g' < (sStop τ p - sStart τ p) * (2 * B.width) := by
    intro p g' hlen_lt; have hs' := step_lt g'
    have hmul : (sStop τ (slicePos g') - sStart τ (slicePos g') + 1) * (2 * B.width) ≤
        (sStop τ p - sStart τ p) * (2 * B.width) := Nat.mul_le_mul_right _ hlen_lt
    rw [Nat.succ_mul] at hmul
    cases g' <;> dsimp only [sliceRankFn, slicePos] at hs' hmul ⊢ <;> omega
  intro g g₁ g₂ hg; cases g with
  | leaf _ _ tag => fin_cases tag <;> cases hg
  | node p hn k m step =>
    dsimp only [sliceGateFn] at hg; have hch := posRange_children_of_isNode τ hn
    have hmb := sMid_bounds hvars p hn
    have pair_lt : ∀ u v hIdx, sliceAndPair B τ hvars hn1 p hn u v hIdx = .and g₁ g₂ →
        sliceRankFn B τ g₁ < sliceRankFn B τ (.node p hn k m step) ∧
        sliceRankFn B τ g₂ < sliceRankFn B τ (.node p hn k m step) := by
      intro u v hIdx hpair; dsimp only [sliceAndPair] at hpair; cases hpair
      exact ⟨(rank_child p _ (by rw [slicePos_sliceOut]; omega)).trans_le
          (by dsimp only [sliceRankFn]; omega),
        (rank_child p _ (by rw [slicePos_sliceOut]; omega)).trans_le
          (by dsimp only [sliceRankFn]; omega)⟩
    split_ifs at hg <;> exact pair_lt _ _ _ hg

private lemma sliceRank_or_lt :
    ∀ (g g₁ g₂ : SliceGate τ B.width), sliceGateFn B τ hvars hn1 g = .or g₁ g₂ →
      sliceRankFn B τ g₁ < sliceRankFn B τ g ∧ sliceRankFn B τ g₂ < sliceRankFn B τ g := by
  intro g g₁ g₂ hg; cases g with
  | leaf _ _ tag => fin_cases tag <;> cases hg
  | node p hn k m step =>
    dsimp only [sliceGateFn] at hg
    split_ifs at hg <;> cases hg
    exact ⟨by dsimp only [sliceRankFn]; omega, by dsimp only [sliceRankFn]; omega⟩

private def sliceDagSpec : DagSpec V τ :=
  { Gate := SliceGate τ B.width, fintype := instFintypeSliceGate τ B.width,
    decEq := instDecidableEqSliceGate τ B.width, rank := sliceRankFn B τ,
    gate := sliceGateFn B τ hvars hn1, pos := slicePos,
    and_lt := sliceRank_and_lt B τ hvars hn1, or_lt := sliceRank_or_lt B τ hvars hn1 }

private lemma sliceGateFn_node_eq (p : {p : List Bool // p ∈ τ.ValidPos})
    (hn : isNodeTree (subtreeOf τ p) = true)
    (u : OBDDNode B.levelWidth ⟨sStart τ p, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars p))⟩)
    (v : OBDDNode B.levelWidth ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩) :
    (sliceDagSpec B τ hvars hn1).gate (sliceNodeAt B τ hvars hn1 p hn u v ⟨0,
        by have := B.width_pos hn1; omega⟩) =
      sliceAndPair B τ hvars hn1 p hn u v ⟨0, B.levelWidth_pos _⟩ ∧
    (∀ (t : ℕ) (ht : t + 1 < B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩)
        (hs : 2 * t + 1 < 2 * B.width - 1),
      (sliceDagSpec B τ hvars hn1).gate (sliceNodeAt B τ hvars hn1 p hn u v ⟨2 * t + 1, hs⟩) =
        sliceAndPair B τ hvars hn1 p hn u v ⟨t + 1, ht⟩) ∧
    (∀ (t : ℕ) (hs : 2 * (t + 1) < 2 * B.width - 1),
      (sliceDagSpec B τ hvars hn1).gate (sliceNodeAt B τ hvars hn1 p hn u v ⟨2 * (t + 1), hs⟩) =
        .or (sliceNodeAt B τ hvars hn1 p hn u v ⟨2 * t, by omega⟩)
            (sliceNodeAt B τ hvars hn1 p hn u v ⟨2 * t + 1, by omega⟩)) := by
  have hk : (u.toFin (sStart_lt hvars p)).val < B.levelWidth ⟨sStart τ p, sStart_lt hvars p⟩ :=
    (u.toFin (sStart_lt hvars p)).isLt
  have hm : (OBDDNode.equivFinCount B.levelWidth _ v).val <
      OBDDNode.nodeCount B.levelWidth ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩ :=
    (OBDDNode.equivFinCount B.levelWidth _ v).isLt
  have hu_eq : OBDDNode.ofFin (sStart_lt hvars p) ⟨(u.toFin (sStart_lt hvars p)).val, hk⟩ = u :=
    OBDDNode.ofFin_toFin (sStart_lt hvars p) u
  have hv_eq : (OBDDNode.equivFinCount B.levelWidth _).symm
      ⟨(OBDDNode.equivFinCount B.levelWidth _ v).val, hm⟩ = v := Equiv.symm_apply_apply _ v
  refine ⟨?_, fun t ht hs ↦ ?_, fun t hs ↦ ?_⟩
  · dsimp only [sliceDagSpec, sliceGateFn, sliceNodeAt]
    simp only [hk, hm, ↓reduceDIte, ↓reduceIte, hu_eq, hv_eq]
  · dsimp only [sliceDagSpec, sliceGateFn, sliceNodeAt]
    simp only [hk, hm, ↓reduceDIte, show 2 * t + 1 ≠ 0 by omega, ↓reduceIte,
      show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega, ht,
      hu_eq, hv_eq]
  · dsimp only [sliceDagSpec, sliceGateFn, sliceNodeAt]
    simp only [hk, hm, ↓reduceDIte, show 2 * (t + 1) ≠ 0 by omega, ↓reduceIte,
      show 2 * (t + 1) % 2 ≠ 1 by omega]; congr 2

private lemma sliceDagSpec_eval_main (α : V → Bool) :
    ∀ sz : ℕ, ∀ (p : {p : List Bool // p ∈ τ.ValidPos}), sStop τ p - sStart τ p = sz →
      (∀ u v, (sliceDagSpec B τ hvars hn1).eval α (sliceOut B τ hvars hn1 p u v) = true ↔
        B.sliceReach α (sStart τ p) (sStop τ p) (Nat.le_of_lt (sStart_lt_sStop hvars p))
          (sStop_le hvars p) u = v) ∧
      (∀ (hn : isNodeTree (subtreeOf τ p) = true) u v
          (t : ℕ) (ht : t < B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩),
        have hMw : B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩ ≤ B.width := B.levelWidth_le_width _
        (sliceDagSpec B τ hvars hn1).eval α
            (sliceNodeAt B τ hvars hn1 p hn u v ⟨2 * t, by omega⟩) = true ↔
          ∃ hIdx : Fin (B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩), hIdx.val ≤ t ∧
            B.sliceReach α (sStart τ p) (sMid τ p) (Nat.le_of_lt (sMid_bounds hvars p hn).1)
              (Nat.le_of_lt (sMid_lt hvars p hn)) u = OBDDNode.ofFin (sMid_lt hvars p hn) hIdx ∧
            B.sliceReach α (sMid τ p) (sStop τ p) (Nat.le_of_lt (sMid_bounds hvars p hn).2)
              (sStop_le hvars p) (OBDDNode.ofFin (sMid_lt hvars p hn) hIdx) = v) := by
  intro sz; induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro p hsz; by_cases hn : isNodeTree (subtreeOf τ p) = true
    · have hch := posRange_children_of_isNode τ hn; have hmb := sMid_bounds hvars p hn
      let pL : {q : List Bool // q ∈ τ.ValidPos} := ⟨p.1 ++ [false], leftChild_valid_of_isNode hn⟩
      let pR : {q : List Bool // q ∈ τ.ValidPos} := ⟨p.1 ++ [true], rightChild_valid_of_isNode hn⟩
      have hltL : sStop τ pL - sStart τ pL < sz := by dsimp only [pL] at hch ⊢; omega
      have hltR : sStop τ pR - sStart τ pR < sz := by dsimp only [pR] at hch ⊢; omega
      have ihL := (ih _ hltL pL rfl).1; have ihR := (ih _ hltR pR rfl).1
      let M := B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩
      have hMw : M ≤ B.width := B.levelWidth_le_width _
      have hpair_eval : ∀ u v (hIdx : Fin M),
          (sliceDagSpec B τ hvars hn1).eval α (sliceOut B τ hvars hn1 pL
            (OBDDNode.cast (i := ⟨sStart τ p,
                Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars p))⟩)
              (j := ⟨sStart τ pL, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars pL))⟩)
              (Fin.ext hch.1.symm) u)
            (OBDDNode.cast (i := ⟨sMid τ p,
                Nat.lt_succ_of_le (Nat.le_of_lt (sMid_lt hvars p hn))⟩)
              (j := ⟨sStop τ pL, Nat.lt_succ_of_le (sStop_le hvars pL)⟩)
              (Fin.ext hch.2.1.symm) (OBDDNode.ofFin (sMid_lt hvars p hn) hIdx))) = true ∧
          (sliceDagSpec B τ hvars hn1).eval α (sliceOut B τ hvars hn1 pR
            (OBDDNode.cast (i := ⟨sMid τ p,
                Nat.lt_succ_of_le (Nat.le_of_lt (sMid_lt hvars p hn))⟩)
              (j := ⟨sStart τ pR, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars pR))⟩)
              (Fin.ext hch.2.2.1.symm) (OBDDNode.ofFin (sMid_lt hvars p hn) hIdx))
            (OBDDNode.cast (i := ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩)
              (j := ⟨sStop τ pR, Nat.lt_succ_of_le (sStop_le hvars pR)⟩)
              (Fin.ext hch.2.2.2.symm) v)) = true ↔
          (B.sliceReach α (sStart τ p) (sMid τ p) (Nat.le_of_lt hmb.1)
              (Nat.le_of_lt (sMid_lt hvars p hn)) u = OBDDNode.ofFin (sMid_lt hvars p hn) hIdx ∧
           B.sliceReach α (sMid τ p) (sStop τ p) (Nat.le_of_lt hmb.2) (sStop_le hvars p)
              (OBDDNode.ofFin (sMid_lt hvars p hn) hIdx) = v) := by
        intro u v hIdx; rw [ihL, ihR]
        rw [sliceReach_cast B α hch.1 hch.2.1 _ _ _ _ u
          (OBDDNode.ofFin (sMid_lt hvars p hn) hIdx)]
        rw [sliceReach_cast B α hch.2.2.1 hch.2.2.2 _ _ _ _
          (OBDDNode.ofFin (sMid_lt hvars p hn) hIdx) v]
      have hchain : ∀ u v (t : ℕ) (ht : t < M),
          (sliceDagSpec B τ hvars hn1).eval α
              (sliceNodeAt B τ hvars hn1 p hn u v ⟨2 * t, by omega⟩) = true ↔
            ∃ hIdx : Fin M, hIdx.val ≤ t ∧
              B.sliceReach α (sStart τ p) (sMid τ p) (Nat.le_of_lt hmb.1)
                (Nat.le_of_lt (sMid_lt hvars p hn)) u = OBDDNode.ofFin (sMid_lt hvars p hn) hIdx ∧
              B.sliceReach α (sMid τ p) (sStop τ p) (Nat.le_of_lt hmb.2) (sStop_le hvars p)
                (OBDDNode.ofFin (sMid_lt hvars p hn) hIdx) = v := by
        intro u v t; have hgn := sliceGateFn_node_eq B τ hvars hn1 p hn u v; induction t with
        | zero =>
          intro _; rw [DagSpec.eval_and hgn.1, Bool.and_eq_true]
          rw [hpair_eval u v ⟨0, B.levelWidth_pos _⟩]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨0, B.levelWidth_pos _⟩, le_rfl, h1, h2⟩,
            fun ⟨hIdx, hle, h1, h2⟩ ↦
              (Fin.ext (Nat.eq_zero_of_le_zero hle) : hIdx = ⟨0, B.levelWidth_pos _⟩) ▸ ⟨h1, h2⟩⟩
        | succ t iht =>
          intro ht
          rw [DagSpec.eval_or (hgn.2.2 t (by omega)), Bool.or_eq_true, iht (Nat.lt_of_succ_lt ht),
            DagSpec.eval_and (hgn.2.1 t ht (by omega)), Bool.and_eq_true]
          rw [hpair_eval u v ⟨t + 1, ht⟩]; refine ⟨?_, ?_⟩
          · rintro (⟨hIdx, hle, h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨hIdx, Nat.le_succ_of_le hle, h1, h2⟩
            · exact ⟨⟨t + 1, ht⟩, le_rfl, h1, h2⟩
          · rintro ⟨hIdx, hle, h1, h2⟩; rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
            · exact .inl ⟨hIdx, Nat.lt_succ_iff.mp hlt', h1, h2⟩
            · exact .inr ((Fin.ext heq' : hIdx = ⟨t + 1, ht⟩) ▸ ⟨h1, h2⟩)
      refine ⟨fun u v ↦ ?_, fun _ u v t ht ↦ hchain u v t ht⟩
      dsimp only [sliceOut]; simp only [hn, ↓reduceDIte]
      have hM1 : 1 ≤ M := B.levelWidth_pos _
      rw [hchain u v (M - 1) (by omega),
        B.sliceReach_trans α (Nat.le_of_lt hmb.1) (Nat.le_of_lt hmb.2) (sStop_le hvars p)]
      refine ⟨fun ⟨_, _, h1, h2⟩ ↦ h1 ▸ h2, fun heq ↦ ?_⟩
      let uMid := B.sliceReach α (sStart τ p) (sMid τ p) (Nat.le_of_lt hmb.1)
        (Nat.le_of_lt (sMid_lt hvars p hn)) u
      exact ⟨uMid.toFin (sMid_lt hvars p hn), Nat.le_pred_of_lt (uMid.toFin _).isLt,
        (OBDDNode.ofFin_toFin _ uMid).symm, by rw [OBDDNode.ofFin_toFin _ uMid]; exact heq⟩
    · refine ⟨fun u v ↦ ?_, fun hn' ↦ absurd hn' hn⟩
      have hl : isNodeTree (subtreeOf τ p) = false := Bool.eq_false_iff.mpr hn
      obtain ⟨w, hw⟩ : ∃ w, subtreeOf τ p = .leaf w := by
        cases h : subtreeOf τ p with
        | leaf w => exact ⟨w, rfl⟩
        | node _ _ => simp [isNodeTree, h] at hl
      have hstop1 : sStop τ p = sStart τ p + 1 := sStop_of_not_isNode hvars hl
      let idx : Fin n := ⟨sStart τ p, sStart_lt hvars p⟩
      have hπ : π idx = w := by
        have := (posRange_lt_len hvars p).2.2.2 0 (by rw [hw]; simp)
        simpa [idx, hw, sStart] using this
      let ku := u.toFin (sStart_lt hvars p)
      let v' : OBDDNode B.levelWidth idx.succ :=
        OBDDNode.cast (i := ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩) (j := idx.succ)
          (Fin.ext hstop1) v
      have hreach : B.sliceReach α (sStart τ p) (sStop τ p)
          (Nat.le_of_lt (sStart_lt_sStop hvars p)) (sStop_le hvars p) u =
          OBDDNode.cast (i := idx.succ) (j := ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩)
            (Fin.ext hstop1.symm) (if α w then B.high idx ku else B.low idx ku) := by
        have hstep : ∀ (j : ℕ) (hj : j = sStart τ p + 1) (hle : sStart τ p ≤ j) (hjn : j ≤ n),
            B.sliceReach α (sStart τ p) j hle hjn u =
              OBDDNode.cast (i := idx.succ) (j := ⟨j, Nat.lt_succ_of_le hjn⟩)
                (Fin.ext hj.symm) (if α (π idx) then B.high idx ku else B.low idx ku) := by
          intro j hj hle hjn; subst hj
          rw [CompleteOBDD.sliceReach_succ B α le_rfl hjn, CompleteOBDD.sliceReach_self]; rfl
        simpa [hπ] using hstep (sStop τ p) hstop1
          (Nat.le_of_lt (sStart_lt_sStop hvars p)) (sStop_le hvars p)
      rw [hreach, obdd_cast_eq_iff (Fin.ext hstop1.symm)]
      change _ ↔ (if α w then B.high idx ku else B.low idx ku) = v'
      have hslice : sliceOut B τ hvars hn1 p u v = .leaf p hl
          (if B.low idx ku = v' then (if B.high idx ku = v' then 1 else 2)
           else (if B.high idx ku = v' then 3 else 0)) := by
        dsimp only [sliceOut]; by_cases h : isNodeTree (subtreeOf τ p) = true
        · exact absurd h hn
        · simp only [h]; rfl
      rw [hslice]; have hlv : leafVar (τ.vars.head τ.vars_nonempty) (subtreeOf τ p) = w := by
        simp [leafVar, hw]
      by_cases hb0 : B.low idx ku = v' <;> by_cases hb1 : B.high idx ku = v'
      · simp only [hb0, hb1, ↓reduceIte]
        rw [DagSpec.eval_const (show (sliceDagSpec B τ hvars hn1).gate (.leaf p hl 1) =
          .const true by simp [sliceDagSpec, sliceGateFn])]; cases α w <;> simp [*]
      · simp only [hb0, hb1, ↓reduceIte]
        rw [DagSpec.eval_lit (show (sliceDagSpec B τ hvars hn1).gate (.leaf p hl 2) =
          .lit w false by simp [sliceDagSpec, sliceGateFn, hlv])]; cases α w <;> simp [*]
      · simp only [hb0, hb1, ↓reduceIte]
        rw [DagSpec.eval_lit (show (sliceDagSpec B τ hvars hn1).gate (.leaf p hl 3) =
          .lit w true by simp [sliceDagSpec, sliceGateFn, hlv])]; cases α w <;> simp [*]
      · simp only [hb0, hb1, ↓reduceIte]
        rw [DagSpec.eval_const (show (sliceDagSpec B τ hvars hn1).gate (.leaf p hl 0) =
          .const false by simp [sliceDagSpec, sliceGateFn])]; cases α w <;> simp [*]

private lemma sliceDagSpec_str_lit (g : (sliceDagSpec B τ hvars hn1).Gate) (v : V) (pos : Bool)
    (hg : (sliceDagSpec B τ hvars hn1).gate g = .lit v pos) :
    τ.subtreeAt ((sliceDagSpec B τ hvars hn1).pos g).1 = some (.leaf v) := by
  cases g with
  | leaf p hl tag =>
    obtain ⟨v', hv⟩ : ∃ v', subtreeOf τ p = .leaf v' := by
      cases h : subtreeOf τ p with
      | leaf v' => exact ⟨v', rfl⟩
      | node _ _ => simp [isNodeTree, h] at hl
    have hlv : leafVar (τ.vars.head τ.vars_nonempty) (subtreeOf τ p) = v' := by simp [leafVar, hv]
    fin_cases tag <;> dsimp only [sliceDagSpec, sliceGateFn] at hg <;> try rw [hlv] at hg
    all_goals cases hg
    · dsimp only [sliceDagSpec, slicePos]
      exact (subtreeAt_eq_subtreeOf τ p).trans (congrArg some hv)
    · dsimp only [sliceDagSpec, slicePos]
      exact (subtreeAt_eq_subtreeOf τ p).trans (congrArg some hv)
  | node _ _ _ _ _ => dsimp only [sliceDagSpec, sliceGateFn] at hg; split_ifs at hg <;> cases hg

private lemma sliceDagSpec_str_or (g g₁ g₂ : (sliceDagSpec B τ hvars hn1).Gate)
    (hg : (sliceDagSpec B τ hvars hn1).gate g = .or g₁ g₂) :
    (sliceDagSpec B τ hvars hn1).pos g = (sliceDagSpec B τ hvars hn1).pos g₁ ∧
    (sliceDagSpec B τ hvars hn1).pos g = (sliceDagSpec B τ hvars hn1).pos g₂ := by
  cases g with
  | leaf _ _ tag => fin_cases tag <;> cases hg
  | node _ _ _ _ _ =>
    dsimp only [sliceDagSpec, sliceGateFn] at hg; split_ifs at hg <;> cases hg; exact ⟨rfl, rfl⟩

private lemma sliceDagSpec_str_and (g g₁ g₂ : (sliceDagSpec B τ hvars hn1).Gate)
    (hg : (sliceDagSpec B τ hvars hn1).gate g = .and g₁ g₂) :
    τ.isInternalPos ((sliceDagSpec B τ hvars hn1).pos g).1 ∧
    ((((sliceDagSpec B τ hvars hn1).pos g₁).1 = ((sliceDagSpec B τ hvars hn1).pos g).1 ++ [false] ∧
      ((sliceDagSpec B τ hvars hn1).pos g₂).1 = ((sliceDagSpec B τ hvars hn1).pos g).1 ++ [true]) ∨
     (((sliceDagSpec B τ hvars hn1).pos g₁).1 = ((sliceDagSpec B τ hvars hn1).pos g).1 ++ [true] ∧
      ((sliceDagSpec B τ hvars hn1).pos g₂).1 =
        ((sliceDagSpec B τ hvars hn1).pos g).1 ++ [false])) := by
  cases g with
  | leaf _ _ tag => fin_cases tag <;> cases hg
  | node p hn _ _ _ =>
    obtain ⟨l, r, h⟩ : ∃ l r, subtreeOf τ p = .node l r := by
      cases h : subtreeOf τ p with
      | leaf _ => simp [isNodeTree, h] at hn
      | node l r => exact ⟨l, r, rfl⟩
    have hint : τ.isInternalPos p.1 := ⟨l, r, (subtreeAt_eq_subtreeOf τ p).trans (congrArg some h)⟩
    dsimp only [sliceDagSpec, sliceGateFn] at hg
    split_ifs at hg <;>
      (dsimp only [sliceAndPair] at hg; cases hg; dsimp only [sliceDagSpec]
       exact ⟨hint, .inl ⟨by rw [slicePos_sliceOut]; rfl, by rw [slicePos_sliceOut]; rfl⟩⟩)

private lemma sliceDagSpec_det :
    ∀ g g₁ g₂, (sliceDagSpec B τ hvars hn1).gate g = .or g₁ g₂ →
      ∀ α, ¬ ((sliceDagSpec B τ hvars hn1).eval α g₁ = true ∧
        (sliceDagSpec B τ hvars hn1).eval α g₂ = true) := by
  intro g g₁ g₂ hg α ⟨e1, e2⟩; cases g with
  | leaf _ _ tag => fin_cases tag <;> cases hg
  | node p hn k m step =>
    dsimp only [sliceDagSpec, sliceGateFn] at hg
    by_cases hk : k.val < B.levelWidth ⟨sStart τ p, sStart_lt hvars p⟩
    · simp only [hk, ↓reduceDIte] at hg
      by_cases hm : m.val < OBDDNode.nodeCount B.levelWidth
          ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩
      · simp only [hm, ↓reduceDIte] at hg
        by_cases h0 : step.val = 0
        · simp only [h0, ↓reduceIte] at hg; cases hg
        · simp only [h0, ↓reduceIte] at hg
          by_cases hodd : step.val % 2 = 1
          · simp only [hodd, ↓reduceIte] at hg
            by_cases ht : (step.val + 1) / 2 < B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩
            · simp only [ht, ↓reduceDIte] at hg; cases hg
            · simp only [ht, ↓reduceDIte] at hg; cases hg
          · simp only [hodd, ↓reduceIte] at hg; cases hg
            let u := OBDDNode.ofFin (i := ⟨sStart τ p,
              Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars p))⟩) (sStart_lt hvars p) ⟨k.val, hk⟩
            let v := (OBDDNode.equivFinCount B.levelWidth
              ⟨sStop τ p, Nat.lt_succ_of_le (sStop_le hvars p)⟩).symm ⟨m.val, hm⟩
            let M := B.levelWidth ⟨sMid τ p, sMid_lt hvars p hn⟩
            let t := (step.val - 2) / 2; have ht1 : step.val - 2 = 2 * t := by omega
            have hgn := sliceGateFn_node_eq B τ hvars hn1 p hn u v
            have hk_eq : (⟨(u.toFin (sStart_lt hvars p)).val,
                (u.toFin (sStart_lt hvars p)).isLt.trans_le (B.levelWidth_le_width _)⟩ :
                  Fin B.width) = k := Fin.ext (by simp [u, OBDDNode.toFin_ofFin])
            have hm_eq : (⟨(OBDDNode.equivFinCount B.levelWidth _ v).val,
                (OBDDNode.equivFinCount B.levelWidth _ v).isLt.trans_le
                  (B.nodeCount_le_two_mul_width hn1 _)⟩ : Fin (2 * B.width)) = m :=
              Fin.ext (by simp [v, Equiv.apply_symm_apply])
            by_cases ht1_lt : t + 1 < M
            · have hg2 : (sliceDagSpec B τ hvars hn1).gate
                  (.node p hn k m ⟨step.val - 1, by have := step.isLt; omega⟩) =
                  sliceAndPair B τ hvars hn1 p hn u v ⟨t + 1, ht1_lt⟩ := by
                have hnode_eq : SliceGate.node p hn k m ⟨step.val - 1, by
                    have := step.isLt; omega⟩ =
                    sliceNodeAt B τ hvars hn1 p hn u v ⟨2 * t + 1, by
                      have := step.isLt; omega⟩ := by
                  dsimp only [sliceNodeAt]; congr 1
                  · exact hk_eq.symm
                  · exact hm_eq.symm
                  · ext; dsimp only [t]; omega
                rw [hnode_eq]; exact hgn.2.1 t ht1_lt (by have := step.isLt; omega)
              rw [DagSpec.eval_and hg2, Bool.and_eq_true] at e2; have e2L := e2.1
              change (sliceDagSpec B τ hvars hn1).eval α
                (sliceOut B τ hvars hn1 _ _ _) = true at e2L
              rw [(sliceDagSpec_eval_main B τ hvars hn1 α _ _ rfl).1] at e2L
              have hch := posRange_children_of_isNode τ hn
              let idx1 : Fin M := ⟨t + 1, ht1_lt⟩
              have hL2 := (sliceReach_cast B α hch.1 hch.2.1 _ _
                (Nat.le_of_lt (sMid_bounds hvars p hn).1) (Nat.le_of_lt (sMid_lt hvars p hn)) u
                (OBDDNode.ofFin (i := ⟨sMid τ p,
                  Nat.lt_succ_of_le (Nat.le_of_lt (sMid_lt hvars p hn))⟩)
                  (sMid_lt hvars p hn) idx1)).mp e2L
              have he1' : (sliceDagSpec B τ hvars hn1).eval α
                  (sliceNodeAt B τ hvars hn1 p hn u v ⟨2 * t, by omega⟩) = true := by
                dsimp only [sliceNodeAt]
                rw [hk_eq, hm_eq, show (⟨2 * t, by omega⟩ : Fin (2 * B.width - 1)) =
                  ⟨step.val - 2, by have := step.isLt; omega⟩ from Fin.ext ht1.symm]
                exact e1
              obtain ⟨hIdx, _, hL1, _⟩ :=
                (sliceDagSpec_eval_main B τ hvars hn1 α _ p rfl).2 hn u v t (by omega) |>.mp he1'
              have h_eq : hIdx = idx1 := by
                have := congrArg (OBDDNode.toFin (sMid_lt hvars p hn)) (hL1.symm.trans hL2)
                simpa [OBDDNode.toFin_ofFin] using this
              have := congrArg Fin.val h_eq; dsimp only [idx1] at this; omega
            · dsimp only [M] at ht1_lt
              have hg2 : (sliceDagSpec B τ hvars hn1).gate
                  (.node p hn k m ⟨step.val - 1, by have := step.isLt; omega⟩) = .const false := by
                dsimp only [sliceDagSpec, sliceGateFn]
                simp only [hk, hm, ↓reduceDIte, show step.val - 1 ≠ 0 by omega, ↓reduceIte,
                  show (step.val - 1) % 2 = 1 by omega,
                  show (step.val - 1 + 1) / 2 = t + 1 by omega, ht1_lt]
              rw [DagSpec.eval_const hg2] at e2; cases e2
      · simp only [hm, ↓reduceDIte] at hg; cases hg
    · simp only [hk, ↓reduceDIte] at hg; cases hg

private lemma sliceDagSpec_width :
    ∀ p : {p : List Bool // p ∈ τ.ValidPos},
      (Finset.univ.filter fun g : (sliceDagSpec B τ hvars hn1).Gate ↦
        (sliceDagSpec B τ hvars hn1).pos g = p).card ≤ 4 * B.width ^ 3 := by
  have hw1 := B.width_pos hn1; intro p
  by_cases hn : isNodeTree (subtreeOf τ p) = true
  · let emb : Fin B.width × Fin (2 * B.width) × Fin (2 * B.width - 1) → SliceGate τ B.width :=
      fun ⟨k, m, st⟩ ↦ .node p hn k m st
    have hsub : (Finset.univ.filter fun g : SliceGate τ B.width ↦ slicePos g = p) ⊆
        Finset.univ.image emb := by
      intro g hg; have hp : slicePos g = p := (Finset.mem_filter.mp hg).2
      cases g with
      | leaf _ hl _ => dsimp only [slicePos] at hp; subst hp; simp [hl] at hn
      | node _ _ k m st =>
        dsimp only [slicePos] at hp; subst hp
        exact Finset.mem_image.mpr ⟨(k, m, st), Finset.mem_univ _, rfl⟩
    have hcu : (Finset.univ :
        Finset (Fin B.width × Fin (2 * B.width) × Fin (2 * B.width - 1))).card =
        B.width * (2 * B.width * (2 * B.width - 1)) := by simp [Fintype.card_prod]
    calc (Finset.univ.filter fun g : SliceGate τ B.width ↦ slicePos g = p).card
        ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset _).card := Finset.card_image_le
      _ = _ := hcu
      _ ≤ B.width * (2 * B.width * (2 * B.width)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 4 * B.width ^ 3 := by ring
  · have hl : isNodeTree (subtreeOf τ p) = false := Bool.eq_false_iff.mpr hn
    have hsub : (Finset.univ.filter fun g : SliceGate τ B.width ↦ slicePos g = p) ⊆
        Finset.univ.image (fun tag : Fin 4 ↦ SliceGate.leaf p hl tag) := by
      intro g hg; have hp : slicePos g = p := (Finset.mem_filter.mp hg).2
      cases g with
      | node _ hq _ _ _ => dsimp only [slicePos] at hp; subst hp; exact absurd hq hn
      | leaf _ _ tag =>
        dsimp only [slicePos] at hp; subst hp
        exact Finset.mem_image.mpr ⟨tag, Finset.mem_univ _, rfl⟩
    calc (Finset.univ.filter fun g : SliceGate τ B.width ↦ slicePos g = p).card
        ≤ (Finset.univ.image (fun tag : Fin 4 ↦ SliceGate.leaf p hl tag)).card :=
          Finset.card_le_card hsub
      _ ≤ 4 := (Finset.card_image_le).trans_eq (by simp)
      _ ≤ 4 * B.width ^ 3 := by nlinarith [pow_pos (by omega : 0 < B.width) 3]

end SliceCompilation

/-- **Compilation of complete OBDDs to complete SDNNFs (`lemma:slimOBDDgiveNiceSDNNF`)**:
for any vtree `τ` whose left-to-right leaf list is `List.ofFn π`, every complete `π`-OBDD `B`
translates to an equivalent complete d-SDNNF structured by `τ` of width at most
`4 * B.width ^ 3`. -/
theorem CompleteOBDD.toCompleteSDNNF {V : Type*} {n : ℕ} {π : Fin n ≃ V}
    (B : CompleteOBDD V π) (τ : Vtree V) (hvars : τ.vars = List.ofFn π) :
    ∃ (D : NNFCircuit V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      D.IsCompleteStructuredBy τ lam ∧ D.IsDSDNNF τ lam ∧
      D.sdnnfWidth τ lam ≤ 4 * B.width ^ 3 ∧ ∀ α, D.eval α = B.eval α := by
  have hlen : τ.vars.length = n := by rw [hvars, List.length_ofFn]
  have hn : 1 ≤ n := hlen ▸ τ.one_le_vars_length
  let rootP : {p : List Bool // p ∈ τ.ValidPos} := ⟨[], τ.nil_mem_validPos⟩
  have hroot0 : sStart τ rootP = 0 := by simp [sStart, rootP, Vtree.posRange_nil]
  have hrootN : sStop τ rootP = n := by simp [sStop, rootP, Vtree.posRange_nil, hlen]
  let u0 := OBDDNode.cast (i := ⟨0, Nat.zero_lt_succ n⟩)
    (j := ⟨sStart τ rootP, Nat.lt_succ_of_le (Nat.le_of_lt (sStart_lt hvars rootP))⟩)
    (Fin.ext hroot0.symm) B.root
  let v0 := OBDDNode.cast (i := ⟨n, Nat.lt_succ_self n⟩)
    (j := ⟨sStop τ rootP, Nat.lt_succ_of_le (sStop_le hvars rootP)⟩)
    (Fin.ext hrootN.symm) (OBDDNode.ofBool (w := B.levelWidth) (i := ⟨n, Nat.lt_succ_self n⟩)
      (Nat.lt_irrefl n) true)
  obtain ⟨D, lam, hcomp, hds, hDw, hDev⟩ :=
    (sliceDagSpec B τ hvars hn).toNNFCircuit (sliceOut B τ hvars hn rootP u0 v0) (4 * B.width ^ 3)
      (sliceDagSpec_str_lit B τ hvars hn) (sliceDagSpec_str_or B τ hvars hn)
      (sliceDagSpec_str_and B τ hvars hn) (sliceDagSpec_det B τ hvars hn)
      (sliceDagSpec_width B τ hvars hn)
  refine ⟨D, lam, hcomp, hds, hDw, fun α ↦ ?_⟩
  rw [Bool.eq_iff_iff, hDev α, (sliceDagSpec_eval_main B τ hvars hn α _ rootP rfl).1 u0 v0]
  dsimp only [u0, v0]
  rw [sliceReach_cast B α hroot0 hrootN (Nat.le_of_lt (sStart_lt_sStop hvars rootP))
      (sStop_le hvars rootP) (Nat.zero_le n) le_rfl B.root
      (OBDDNode.ofBool (w := B.levelWidth) (i := ⟨n, Nat.lt_succ_self n⟩) (Nat.lt_irrefl n) true),
    B.eval_eq_toBool_sliceReach α]
  change (B.sliceReach α 0 n (Nat.zero_le n) le_rfl B.root =
      OBDDNode.ofBool (Nat.lt_irrefl n) true) ↔ _
  exact ⟨fun h ↦ by rw [h, OBDDNode.toBool_ofBool],
    fun h ↦ by
      rw [← OBDDNode.ofBool_toBool (Nat.lt_irrefl n)
        (B.sliceReach α 0 n (Nat.zero_le n) le_rfl B.root), h]⟩

/-- **Lemma (`lemma:slimOBDDgiveNiceSDNNF`)**: any class of Boolean functions that is `h`-slim for
complete OBDDs is `(fun n ↦ 4 * h n ^ 3)`-slim for complete SDNNFs. -/
theorem IsSlimForCompleteOBDD.isSlimForCompleteSDNNF
    {ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)} {h : ℕ → ℕ}
    (hslim : IsSlimForCompleteOBDD ℱ h) :
    IsSlimForCompleteSDNNF ℱ (fun n ↦ 4 * h n ^ 3) := by
  rw [isSlimForCompleteSDNNF_iff]; intro n f hf τ hτ
  let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans hτ.varsEquiv
  have hvars : τ.vars = List.ofFn π := by
    rw [Vtree.vars_eq_list_ofFn_varsEquiv hτ]
    refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
    simp only [List.getElem_ofFn, π, Equiv.trans_apply, finCongr_symm, finCongr_apply]; rfl
  obtain ⟨B, hBw, hBev⟩ := (isSlimForCompleteOBDD_iff.mp hslim) n f hf π
  obtain ⟨D, lam, hcomp, _, hDw, hDev⟩ := B.toCompleteSDNNF τ hvars
  exact hasCompleteSDNNFWidthLe_iff.mpr ⟨D, lam, hcomp,
    hDw.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hBw 3)), fun α ↦ (hDev α).trans (hBev α)⟩

private inductive RLGate (n : ℕ) (w : Fin n → ℕ) : Type where
  | lit (i : Fin n) (hi : i.val + 1 < n) (b : Bool)
  | node (i : Fin n) (hi : i.val + 1 < n) (k : Fin (w i)) (tag : Fin 3)
  | last (tag : Fin 4)

private def rlGateEquiv (n : ℕ) (w : Fin n → ℕ) :
    RLGate n w ≃ (({i : Fin n // i.val + 1 < n} × Bool) ⊕
      (Σ i : {i : Fin n // i.val + 1 < n}, Fin (w i.1) × Fin 3)) ⊕ Fin 4 where
  toFun | .lit i hi b => .inl (.inl (⟨i, hi⟩, b))
        | .node i hi k t => .inl (.inr ⟨⟨i, hi⟩, k, t⟩) | .last t => .inr t
  invFun | .inl (.inl (⟨i, hi⟩, b)) => .lit i hi b
         | .inl (.inr ⟨⟨i, hi⟩, k, t⟩) => .node i hi k t | .inr t => .last t
  left_inv g := by cases g <;> rfl
  right_inv x := by rcases x with (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _, _⟩) | _ <;> rfl

private instance instFintypeRLGate (n : ℕ) (w : Fin n → ℕ) : Fintype (RLGate n w) :=
  Fintype.ofEquiv _ (rlGateEquiv n w).symm

private instance instDecidableEqRLGate (n : ℕ) (w : Fin n → ℕ) : DecidableEq (RLGate n w) :=
  (rlGateEquiv n w).decidableEq

/-- **Right-linear OBDD compilation (`claim:split_OBDD`)**: any complete `π`-OBDD `B` compiles on
the matching right-linear vtree `τ` (`τ.vars = List.ofFn π`) to an equivalent complete d-SDNNF of
width at most `4 * B.width`. -/
theorem CompleteOBDD.toCompleteSDNNF_of_rightLinear {V : Type*} {n : ℕ} {π : Fin n ≃ V}
    (B : CompleteOBDD V π) (τ : Vtree V) (hlin : τ.IsRightLinear)
    (hvars : τ.vars = List.ofFn π) :
    ∃ (D : NNFCircuit V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
      D.IsCompleteStructuredBy τ lam ∧ D.IsDSDNNF τ lam ∧
      D.sdnnfWidth τ lam ≤ 4 * B.width ∧ ∀ α, D.eval α = B.eval α := by
  have hlen : τ.vars.length = n := by rw [hvars, List.length_ofFn]
  have hn1 : 1 ≤ n := hlen ▸ τ.one_le_vars_length; have hw1 := B.width_pos hn1
  obtain ⟨hsp, hclass⟩ := Vtree.rightLinear_pos_spec τ n π hlin hvars
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let outAt (i : Fin n) (k : Fin (B.levelWidth i)) : RLGate n B.levelWidth :=
    if hi : i.val + 1 < n then .node i hi k 2
    else .last (if (B.low i k).toBool (by simp; omega) then
      (if (B.high i k).toBool (by simp; omega) then 1 else 2)
      else (if (B.high i k).toBool (by simp; omega) then 3 else 0))
  let posFn : RLGate n B.levelWidth → {p : List Bool // p ∈ τ.ValidPos} := fun
    | .lit i hi _ => ⟨Vtree.spinePos i.val ++ [false], by
        rw [Vtree.mem_validPos_iff, ((hsp i).2.1 hi).2]; rfl⟩
    | .node i _ _ _ => ⟨Vtree.spinePos i.val, (hsp i).1⟩
    | .last _ => ⟨Vtree.spinePos iLast.val, (hsp iLast).1⟩
  let rankFn : RLGate n B.levelWidth → ℕ := fun
    | .lit _ _ _ => 0 | .last _ => 0 | .node i _ _ t => 3 * (n - i.val) + t.val
  let gateFn : RLGate n B.levelWidth → NNFGate V (RLGate n B.levelWidth) := fun
    | .lit i _ b => .lit (π i) b
    | .last ⟨0, _⟩ => .const false | .last ⟨1, _⟩ => .const true
    | .last ⟨2, _⟩ => .lit (π iLast) false | .last ⟨3, _⟩ => .lit (π iLast) true
    | .node i hi k ⟨0, _⟩ => .and (.lit i hi false) (outAt ⟨i.val + 1, hi⟩ ((B.low i k).toFin hi))
    | .node i hi k ⟨1, _⟩ => .and (.lit i hi true) (outAt ⟨i.val + 1, hi⟩ ((B.high i k).toFin hi))
    | .node i hi k ⟨2, _⟩ => .or (.node i hi k 0) (.node i hi k 1)
  have hrank_and : ∀ g g₁ g₂, gateFn g = .and g₁ g₂ →
      rankFn g₁ < rankFn g ∧ rankFn g₂ < rankFn g := by
    intro g g₁ g₂ hg; cases g with
    | lit _ _ _ => cases hg
    | last t => fin_cases t <;> cases hg
    | node _ _ _ t =>
      fin_cases t <;> cases hg <;> exact ⟨by dsimp [rankFn]; omega,
        by dsimp only [outAt]; split_ifs <;> dsimp [rankFn] <;> omega⟩
  have hrank_or : ∀ g g₁ g₂, gateFn g = .or g₁ g₂ →
      rankFn g₁ < rankFn g ∧ rankFn g₂ < rankFn g := by
    intro g g₁ g₂ hg; cases g with
    | lit _ _ _ => cases hg
    | last t => fin_cases t <;> cases hg
    | node _ _ _ t =>
      fin_cases t <;> cases hg; exact ⟨by dsimp [rankFn]; omega, by dsimp [rankFn]; omega⟩
  let S : DagSpec V τ :=
    { Gate := RLGate n B.levelWidth, fintype := instFintypeRLGate n B.levelWidth,
      decEq := instDecidableEqRLGate n B.levelWidth, rank := rankFn, gate := gateFn,
      pos := posFn, and_lt := hrank_and, or_lt := hrank_or }
  have hS_eval : ∀ (α : V → Bool) (i : Fin n) (k : Fin (B.levelWidth i)),
      S.eval α (outAt i k) = B.evalFrom α i.castSucc (OBDDNode.ofFin i.isLt k) := by
    intro α
    have step : ∀ d : ℕ, ∀ (i : Fin n), n - 1 - i.val = d → ∀ k,
        S.eval α (outAt i k) = B.evalFrom α i.castSucc (OBDDNode.ofFin i.isLt k) := by
      intro d; induction d with
      | zero =>
        intro i hd k; have hnot : ¬ i.val + 1 < n := by omega
        have hiLast : i = iLast := Fin.ext (by simp [iLast]; omega)
        rw [CompleteOBDD.evalFrom_castSucc]
        have hlast : i.succ = Fin.last n := Fin.ext (by simp; omega)
        have eval_last_node : ∀ u : OBDDNode B.levelWidth i.succ,
            B.evalFrom α i.succ u = u.toBool hnot := by
          intro u; have : ∀ (j : Fin (n + 1)) (hj : j = Fin.last n) (u' : OBDDNode B.levelWidth j),
              B.evalFrom α j u' = u'.toBool (by rw [hj]; exact Nat.lt_irrefl n) := by
            intro j hj u'; subst hj; exact B.evalFrom_last α u'
          exact this i.succ hlast u
        have hlow := eval_last_node (B.low i k); have hhigh := eval_last_node (B.high i k)
        have hout_last : outAt i k = .last (if (B.low i k).toBool hnot then
            (if (B.high i k).toBool hnot then 1 else 2)
            else (if (B.high i k).toBool hnot then 3 else 0)) := by
          dsimp only [outAt]; by_cases hlt_i : i.val + 1 < n
          · exact absurd hlt_i hnot
          · simp only [hlt_i, ↓reduceDIte]
        rw [hout_last]
        cases hb0 : (B.low i k).toBool hnot <;> cases hb1 : (B.high i k).toBool hnot
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [S.eval_const (show S.gate (.last 0) = .const false by rfl)]
          cases α (π i)
          · simp only [Bool.false_eq_true, ↓reduceIte, hlow, hb0]
          · simp only [↓reduceIte, hhigh, hb1]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [S.eval_lit (show S.gate (.last 3) = .lit (π iLast) true by rfl), ← hiLast]
          cases α (π i)
          · simp only [Bool.false_eq_true, ↓reduceIte, hlow, hb0]
          · simp only [↓reduceIte, hhigh, hb1]
        · simp only [↓reduceIte, Bool.false_eq_true]
          rw [S.eval_lit (show S.gate (.last 2) = .lit (π iLast) false by rfl), ← hiLast]
          cases α (π i)
          · simp only [Bool.false_eq_true, ↓reduceIte, hlow, hb0]; rfl
          · simp only [↓reduceIte, hhigh, hb1]; rfl
        · simp only [↓reduceIte]
          rw [S.eval_const (show S.gate (.last 1) = .const true by rfl)]
          cases α (π i)
          · simp only [Bool.false_eq_true, ↓reduceIte, hlow, hb0]
          · simp only [↓reduceIte, hhigh, hb1]
      | succ d ih =>
        intro i hd k; have hi : i.val + 1 < n := by omega
        rw [CompleteOBDD.evalFrom_castSucc]; dsimp only [outAt]; simp only [hi, ↓reduceDIte]
        have hor := S.eval_or (α := α) (g := .node i hi k 2) (g₁ := .node i hi k 0)
          (g₂ := .node i hi k 1) rfl
        have ha0 := S.eval_and (α := α) (g := .node i hi k 0) (g₁ := .lit i hi false)
          (g₂ := outAt ⟨i.val + 1, hi⟩ ((B.low i k).toFin hi)) rfl
        have ha1 := S.eval_and (α := α) (g := .node i hi k 1) (g₁ := .lit i hi true)
          (g₂ := outAt ⟨i.val + 1, hi⟩ ((B.high i k).toFin hi)) rfl
        have hl0 := S.eval_lit (α := α) (g := .lit i hi false) (v := π i) (pos := false) rfl
        have hl1 := S.eval_lit (α := α) (g := .lit i hi true) (v := π i) (pos := true) rfl
        rw [hor, ha0, ha1, hl0, hl1, ih ⟨i.val + 1, hi⟩ (by simp; omega),
          ih ⟨i.val + 1, hi⟩ (by simp; omega)]
        have hof0 : OBDDNode.ofFin hi ((B.low i k).toFin hi) = B.low i k :=
          OBDDNode.ofFin_toFin hi _
        have hof1 : OBDDNode.ofFin hi ((B.high i k).toFin hi) = B.high i k :=
          OBDDNode.ofFin_toFin hi _
        rw [hof0, hof1]
        change ((if false = true then α (π i) else !(α (π i))) &&
            B.evalFrom α i.succ (B.low i k) ||
          (if true = true then α (π i) else !(α (π i))) &&
            B.evalFrom α i.succ (B.high i k)) = _
        cases α (π i) <;> simp
    exact fun i k ↦ step (n - 1 - i.val) i rfl k
  have hS_str_lit : ∀ g v pos, S.gate g = .lit v pos →
      τ.subtreeAt (S.pos g).1 = some (.leaf v) := by
    intro g v pos hg; cases g with
    | lit i hi _ => cases hg; exact ((hsp i).2.1 hi).2
    | node _ _ _ t => fin_cases t <;> cases hg
    | last t => fin_cases t <;> cases hg <;> exact (hsp iLast).2.2 (by simp [iLast]; omega)
  have hS_str_or : ∀ g g₁ g₂, S.gate g = .or g₁ g₂ →
      S.pos g = S.pos g₁ ∧ S.pos g = S.pos g₂ := by
    intro g g₁ g₂ hg; cases g with
    | lit _ _ _ => cases hg
    | last t => fin_cases t <;> cases hg
    | node _ _ _ t => fin_cases t <;> cases hg; exact ⟨rfl, rfl⟩
  have hS_str_and : ∀ g g₁ g₂, S.gate g = .and g₁ g₂ → τ.isInternalPos (S.pos g).1 ∧
      (((S.pos g₁).1 = (S.pos g).1 ++ [false] ∧ (S.pos g₂).1 = (S.pos g).1 ++ [true]) ∨
       ((S.pos g₁).1 = (S.pos g).1 ++ [true] ∧ (S.pos g₂).1 = (S.pos g).1 ++ [false])) := by
    intro g g₁ g₂ hg; cases g with
    | lit _ _ _ => cases hg
    | last t => fin_cases t <;> cases hg
    | node i hi _ t =>
      have houtPos : ∀ (j : Fin n) (u : Fin (B.levelWidth j)),
          (posFn (outAt j u)).1 = Vtree.spinePos j.val := by
        intro j u; dsimp only [outAt]; by_cases hj : j.val + 1 < n
        · simp only [hj, ↓reduceDIte]; rfl
        · simp only [hj, ↓reduceDIte]
          have hjLast : j = iLast := Fin.ext (by simp [iLast]; omega); subst hjLast; rfl
      fin_cases t <;> cases hg <;>
        exact ⟨((hsp i).2.1 hi).1, .inl ⟨rfl, by rw [houtPos, Vtree.spinePos_succ]⟩⟩
  have hS_det : ∀ g g₁ g₂, S.gate g = .or g₁ g₂ →
      ∀ α, ¬ (S.eval α g₁ = true ∧ S.eval α g₂ = true) := by
    intro g g₁ g₂ hg α ⟨e1, e2⟩; cases g with
    | lit _ _ _ => cases hg
    | last t => fin_cases t <;> cases hg
    | node i hi k t =>
      fin_cases t
      · cases hg
      · cases hg
      · cases hg
        rw [S.eval_and (g := .node i hi k 0) rfl, S.eval_lit (g := .lit i hi false) rfl,
          Bool.and_eq_true] at e1
        rw [S.eval_and (g := .node i hi k 1) rfl, S.eval_lit (g := .lit i hi true) rfl,
          Bool.and_eq_true] at e2
        cases hα : α (π i) <;> simp [hα] at e1 e2
  have hS_w : ∀ p : {p : List Bool // p ∈ τ.ValidPos},
      (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p).card ≤ 4 * B.width := by
    intro p; rcases hclass p.1 p.2 with ⟨i, hi_eq⟩ | ⟨i, hi, hi_eq⟩
    · by_cases hilt : i.val + 1 < n
      · let emb : Fin (B.levelWidth i) × Fin 3 → S.Gate := fun ⟨k, t⟩ ↦ .node i hilt k t
        have hsub : (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p) ⊆
            Finset.univ.image emb := by
          intro g hg
          have hp : (posFn g).1 = Vtree.spinePos i.val := by
            have hg' := congrArg Subtype.val (Finset.mem_filter.mp hg).2
            change (posFn g).1 = p.1 at hg'; rw [hg', hi_eq]
          cases g with
          | lit _ _ _ => exact absurd hp.symm Vtree.spinePos_ne_append_false
          | last _ => have hlen_eq := congrArg List.length hp; simp [posFn, iLast] at hlen_eq; omega
          | node j _ k t =>
            have hlen_eq := congrArg List.length hp
            simp only [posFn, Vtree.length_spinePos] at hlen_eq
            obtain rfl : j = i := Fin.ext hlen_eq
            exact Finset.mem_image.mpr ⟨(k, t), Finset.mem_univ _, rfl⟩
        calc (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p).card
            ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin (B.levelWidth i) × Fin 3)).card := Finset.card_image_le
          _ = B.levelWidth i * 3 := by simp
          _ ≤ 4 * B.width := by have := B.levelWidth_le_width i; omega
      · have hiLast : i = iLast := Fin.ext (by simp [iLast]; omega)
        have hsub : (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p) ⊆
            Finset.univ.image RLGate.last := by
          intro g hg
          have hp : (posFn g).1 = Vtree.spinePos iLast.val := by
            have hg' := congrArg Subtype.val (Finset.mem_filter.mp hg).2
            change (posFn g).1 = p.1 at hg'; rw [hg', hi_eq, hiLast]
          cases g with
          | lit _ _ _ => exact absurd hp.symm Vtree.spinePos_ne_append_false
          | node _ _ _ _ =>
            have hlen_eq := congrArg List.length hp; simp [posFn, iLast] at hlen_eq; omega
          | last t => exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
        calc (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p).card
            ≤ (Finset.univ.image RLGate.last).card := Finset.card_le_card hsub
          _ ≤ 4 := (Finset.card_image_le).trans_eq (by simp)
          _ ≤ 4 * B.width := by omega
    · have hsub : (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p) ⊆
          Finset.univ.image (fun b : Bool ↦ RLGate.lit i hi b) := by
        intro g hg
        have hp : (posFn g).1 = Vtree.spinePos i.val ++ [false] := by
          have hg' := congrArg Subtype.val (Finset.mem_filter.mp hg).2
          change (posFn g).1 = p.1 at hg'; rw [hg', hi_eq]
        cases g with
        | node _ _ _ _ => exact absurd hp Vtree.spinePos_ne_append_false
        | last _ => exact absurd hp Vtree.spinePos_ne_append_false
        | lit j _ b =>
          have hlen_eq := congrArg List.length hp
          simp only [posFn, List.length_append, Vtree.length_spinePos, List.length_singleton,
            Nat.add_right_cancel_iff] at hlen_eq
          obtain rfl : j = i := Fin.ext hlen_eq
          exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      calc (Finset.univ.filter fun g : S.Gate ↦ S.pos g = p).card
          ≤ (Finset.univ.image (fun b : Bool ↦ RLGate.lit i hi b)).card := Finset.card_le_card hsub
        _ ≤ 2 := (Finset.card_image_le).trans_eq (by simp)
        _ ≤ 4 * B.width := by omega
  have h0n : (0 : Fin (n + 1)).val < n := hn1
  let i0 : Fin n := ⟨0, h0n⟩; let k0 : Fin (B.levelWidth i0) := B.root.toFin h0n
  obtain ⟨D, lam, hcomp, hds, hDw, hDev⟩ :=
    S.toNNFCircuit (outAt i0 k0) (4 * B.width) hS_str_lit hS_str_or hS_str_and hS_det hS_w
  refine ⟨D, lam, hcomp, hds, hDw, fun α ↦ ?_⟩
  rw [hDev α, hS_eval α i0 k0, CompleteOBDD.eval_def]
  change B.evalFrom α 0 (OBDDNode.ofFin h0n k0) = B.evalFrom α 0 B.root
  rw [OBDDNode.ofFin_toFin]

end OBDDToSDNNF

/-! ### 2. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive witness for `Vtree.exists_balanced_cut`, `CompleteOBDD.toCompleteSDNNF`, and
`CompleteOBDD.toCompleteSDNNF_of_rightLinear` on `balancedVtree4` and `parityOBDD`. -/
theorem slimHierarchy_witness :
    (∃ p ∈ balancedVtree4.ValidPos,
      (4 : ℝ) / 3 ≤ ((balancedVtree4.posVars p ∩ Set.univ).ncard : ℝ) ∧
      ((balancedVtree4.posVars p ∩ Set.univ).ncard : ℝ) ≤ 8 / 3) ∧
    (HasCompleteSDNNFWidthLe (parityOBDD (Equiv.refl (Fin 4))).eval balancedVtree4 32) ∧
    (HasCompleteSDNNFWidthLe (parityOBDD (Equiv.refl (Fin 4))).eval
      (Vtree.ofList ([0, 1, 2, 3] : List (Fin 4)) (by simp)) 8) := by
  have hbal_full := vtree_witness.2.2.2.2.2.1
  have hcard4 : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
  obtain ⟨p, hp, hlo, hhi, _, _⟩ := balancedVtree4.exists_balanced_cut hbal_full.1 Set.finite_univ
    (fun v _ ↦ Vtree.mem_varSet_iff.mpr (hbal_full.2 v)) (by rw [hcard4]; decide)
  rw [hcard4] at hlo hhi
  have hvars4 : balancedVtree4.vars = List.ofFn (Equiv.refl (Fin 4)) := by decide
  obtain ⟨D4, lam4, hcomp4, _, hDw4, hDev4⟩ :=
    (parityOBDD (Equiv.refl (Fin 4))).toCompleteSDNNF balancedVtree4 hvars4
  have hpw4 : (parityOBDD (Equiv.refl (Fin 4))).width ≤ 2 := by
    rw [CompleteOBDD.width_def]; exact Finset.sup_le fun _ _ ↦ le_rfl
  let τlin := Vtree.ofList ([0, 1, 2, 3] : List (Fin 4)) (by simp)
  have hlin : τlin.IsRightLinear := Vtree.isRightLinear_ofList _ _
  have hvars_lin : τlin.vars = List.ofFn (Equiv.refl (Fin 4)) := by rw [Vtree.vars_ofList]; decide
  obtain ⟨Dl, laml, hcompl, _, hDwl, hDevl⟩ :=
    (parityOBDD (Equiv.refl (Fin 4))).toCompleteSDNNF_of_rightLinear τlin hlin hvars_lin
  refine ⟨⟨p, hp, hlo, by linarith⟩, ⟨D4, lam4, hcomp4, hDw4.trans (by
    calc 4 * (parityOBDD (Equiv.refl (Fin 4))).width ^ 3 ≤ 4 * 2 ^ 3 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hpw4 3)
      _ = 32 := by norm_num), hDev4⟩, ⟨Dl, laml, hcompl, hDwl.trans (by omega), hDevl⟩⟩

end Witnesses

end Papers.arxiv_2502_00434
