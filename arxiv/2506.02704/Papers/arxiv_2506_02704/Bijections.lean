module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2506_02704.Defs
public import TauCeti.Combinatorics.Tree.ReducedPlanar

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs

/-!
# Bijections with Schröder Trees and Parentheses Words (`arXiv:2506.02704`, §5.3–5.4)

This module formalizes Section 5.3 and Section 5.4 of Bastien Auvray, Julien David, Richard
Groult, and Thierry Lecroq, *Cartesian Forest Matching* (`arXiv:2506.02704`, `main.tex:529-633`).

## Main definitions

* `SchroderTree` (`def:st`, `main.tex:531-533`): direct reuse (`public abbrev`) of
  `TauCeti.ReducedPlanarTree`, the canonical type of planar rooted trees whose internal nodes
  have at least two subtrees.
* `cfToST` (`algo:CF_to_ST`, `main.tex:547-564`) and its inverse `stToCF`.
* `ParenSym`, `IsParenthesesWord` (`def:parentheses`, `main.tex:599-610`), and `cfToW`
  (`algo:CF_to_W`, `main.tex:567-584`).
* `cfToSTTimeM` and `cfToWTimeM`: `Cslib.Algorithms.Lean.TimeM`-instrumented implementations
  of Algorithms 2 and 3 tracking exact step counts.

## Main results

* `cfEquivST` and `cfEquivSTNodes`: explicit bijections between Cartesian Forests with `n`
  nodes and Schröder Trees with `n + 1` leaves (`lm:CF_to_ST`, `main.tex:623-626`).
* `cfEquivParenthesesWord` and `cfEquivParenthesesWordNodes`: explicit bijections between
  Cartesian Forests with `n` nodes and Parentheses Words with `n + 1` `□` symbols
  (`lm:CF_to_ST`, `main.tex:623-626`).
* `lemma_CF_to_ST_complexity`: `Θ(n)` time and `Θ(n)` worst-case space bounds for both
  Algorithms 2 and 3 (`lm:CF_to_ST`, `main.tex:625`).
-/

public section

namespace Papers.arxiv_2506_02704

open Cslib.Algorithms.Lean

/-! ### Section 5.3: Schröder Trees (`def:st`) and Algorithm `CFtoST` (`algo:CF_to_ST`) -/

/-- A Schröder Tree (`def:st`, `main.tex:531-533`): a planar tree whose internal nodes have
two or more subtrees, directly reusing `TauCeti.ReducedPlanarTree`. -/
abbrev SchroderTree : Type := TauCeti.ReducedPlanarTree

/-- Access the `i`-th right sub-forest of a sibling sequence. -/
def CartesianSibling.get : (s : CartesianSibling) → Fin s.length → CartesianForest
  | .nil, i => absurd i.isLt (by simp)
  | .cons r _, ⟨0, _⟩ => r
  | .cons _ s, ⟨k + 1, hk⟩ =>
    CartesianSibling.get s ⟨k, by simp only [CartesianSibling.length_cons] at hk; omega⟩

/-- Build a `CartesianSibling` from a finite family of right sub-forests. -/
def CartesianSibling.ofFn : {m : ℕ} → (Fin m → CartesianForest) → CartesianSibling
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (CartesianSibling.ofFn fun i => f i.succ)

@[simp] theorem CartesianSibling.length_ofFn :
    ∀ {m : ℕ} (f : Fin m → CartesianForest), (CartesianSibling.ofFn f).length = m
  | 0, _ => by simp [CartesianSibling.ofFn]
  | _ + 1, f => by
    simp only [CartesianSibling.ofFn, CartesianSibling.length_cons,
      CartesianSibling.length_ofFn]
    omega

/-- `CartesianSibling.get` on `ofFn` recovers `f`. -/
theorem CartesianSibling.get_ofFn :
    ∀ {m : ℕ} (f : Fin m → CartesianForest) (i : Fin m),
      (CartesianSibling.ofFn f).get ⟨i.val, by rw [CartesianSibling.length_ofFn]; exact i.isLt⟩ =
        f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, ⟨0, _⟩ => by simp [CartesianSibling.ofFn, CartesianSibling.get]
  | _ + 1, f, ⟨k + 1, hk⟩ => by
    have ih := CartesianSibling.get_ofFn (fun j => f j.succ) ⟨k, by omega⟩
    simpa only [CartesianSibling.ofFn, CartesianSibling.get, Fin.succ_mk] using ih

/-- `ofFn` applied to `s.get` reconstructs `s`. -/
theorem CartesianSibling.ofFn_get :
    ∀ s : CartesianSibling, CartesianSibling.ofFn s.get = s
  | .nil => by
    have h0 : ∀ (m : ℕ) (hm : m = 0) (f : Fin m → CartesianForest),
        CartesianSibling.ofFn f = .nil := by
      intro m hm _; subst hm; rfl
    exact h0 _ CartesianSibling.length_nil _
  | .cons r s => by
    have hcast : ∀ (m : ℕ) (h : m = s.length + 1) (f : Fin m → CartesianForest),
        CartesianSibling.ofFn f =
          CartesianSibling.cons (f ⟨0, by omega⟩)
            (CartesianSibling.ofFn fun i : Fin s.length => f ⟨i.val + 1, by omega⟩) := by
      intro m h f
      subst h
      rfl
    rw [hcast _ (by simp [Nat.add_comm])]
    have h0 : (CartesianSibling.cons r s).get ⟨0, by simp⟩ = r := by simp [CartesianSibling.get]
    have htail : (fun i : Fin s.length =>
        (CartesianSibling.cons r s).get ⟨i.val + 1, by simp; omega⟩) = s.get := by
      funext ⟨k, hk⟩
      simp [CartesianSibling.get]
    rw [h0, htail, CartesianSibling.ofFn_get s]

/-- Each right sub-forest of a sibling sequence has strictly fewer nodes than the sibling
sequence itself. -/
theorem CartesianSibling.numNodes_get_lt :
    ∀ (s : CartesianSibling) (i : Fin s.length), (s.get i).numNodes < s.numNodes
  | .nil, i => absurd i.isLt (by simp)
  | .cons r s, ⟨0, _⟩ => by
    simp only [CartesianSibling.get, CartesianSibling.numNodes_cons]; omega
  | .cons r s, ⟨k + 1, hk⟩ => by
    have ih := CartesianSibling.numNodes_get_lt s
      ⟨k, by simp only [CartesianSibling.length_cons] at hk; omega⟩
    simp only [CartesianSibling.get, CartesianSibling.numNodes_cons]
    omega

/-- `s.numNodes` equals `∑ i, (1 + (s.get i).numNodes)`. -/
theorem CartesianSibling.numNodes_eq_sum_get :
    ∀ s : CartesianSibling, s.numNodes = ∑ i : Fin s.length, (1 + (s.get i).numNodes)
  | .nil => by
    have h0 : ∀ (m : ℕ) (hm : m = 0) (f : Fin m → ℕ), ∑ i : Fin m, f i = 0 := by
      intro m hm _; subst hm; simp
    rw [CartesianSibling.numNodes_nil, h0 _ CartesianSibling.length_nil]
  | .cons r s => by
    have ih := CartesianSibling.numNodes_eq_sum_get s
    have hsum : (∑ i : Fin (CartesianSibling.cons r s).length,
        (1 + ((CartesianSibling.cons r s).get i).numNodes)) =
      (1 + r.numNodes) + ∑ i : Fin s.length, (1 + (s.get i).numNodes) := by
      let e : Fin (s.length + 1) ≃ Fin (CartesianSibling.cons r s).length :=
        finCongr (by simp [Nat.add_comm])
      rw [← Equiv.sum_comp e]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum, ← ih, CartesianSibling.numNodes_cons]

/-- `s.toList` equals `List.ofFn s.get`. -/
theorem CartesianSibling.toList_eq_ofFn_get :
    ∀ s : CartesianSibling, s.toList = List.ofFn s.get
  | .nil => by
    refine List.ext_getElem (by simp) ?_
    intro i hi1 _; simp at hi1
  | .cons r s => by
    have ih := CartesianSibling.toList_eq_ofFn_get s
    refine List.ext_getElem (by simp [CartesianSibling.length_eq_toList_length]) ?_
    intro i hi1 hi2
    cases i with
    | zero =>
      simp only [CartesianSibling.toList_cons, List.getElem_cons_zero, List.getElem_ofFn]
      change r = (CartesianSibling.cons r s).get ⟨0, by simp⟩
      simp [CartesianSibling.get]
    | succ k =>
      have hk : k < s.toList.length := by simpa using hi1
      simp only [CartesianSibling.toList_cons, List.getElem_cons_succ, List.getElem_ofFn]
      have hget_s : (CartesianSibling.cons r s).get ⟨k + 1, by simpa using hi2⟩ =
          s.get ⟨k, by rw [CartesianSibling.length_eq_toList_length]; exact hk⟩ := by
        simp [CartesianSibling.get]
      rw [hget_s]
      have hk' : k < (List.ofFn s.get).length := by rwa [← ih]
      have hget := congrArg (fun l : List CartesianForest => l[k]?) ih
      simp only [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.some.injEq,
        List.getElem_ofFn] at hget
      exact hget

/-- Algorithm 2 (`algo:CF_to_ST`, `main.tex:547-564`): recursively maps a Cartesian Forest `F`
with `n` nodes and `k` roots to a Schröder Tree with `n + 1` leaves. -/
def cfToST : CartesianForest → SchroderTree
  | .empty => .leaf
  | .node l r s =>
    .node s.length fun i =>
      match i with
      | ⟨0, _⟩ => cfToST l
      | ⟨1, _⟩ => cfToST r
      | ⟨k + 2, hk⟩ => cfToST (s.get ⟨k, by omega⟩)
termination_by F => F.numNodes
decreasing_by
  · simp only [CartesianForest.numNodes_node]; omega
  · simp only [CartesianForest.numNodes_node]; omega
  · have hlt := CartesianSibling.numNodes_get_lt s ⟨k, by omega⟩
    simp only [CartesianForest.numNodes_node]; omega

@[simp] theorem cfToST_empty : cfToST .empty = .leaf := by
  simp [cfToST]

/-- Unfolding equation for `cfToST` on a nonempty Cartesian Forest. -/
theorem cfToST_node (l r : CartesianForest) (s : CartesianSibling) :
    cfToST (.node l r s) =
      .node s.length fun i =>
        match i with
        | ⟨0, _⟩ => cfToST l
        | ⟨1, _⟩ => cfToST r
        | ⟨k + 2, hk⟩ => cfToST (s.get ⟨k, by omega⟩) := by
  rw [cfToST]
  congr 1

/-- Explicit inverse of Algorithm 2: converts a Schröder Tree back to a Cartesian Forest. -/
def stToCF : SchroderTree → CartesianForest
  | .leaf => .empty
  | .node m children =>
    .node (stToCF (children ⟨0, by omega⟩)) (stToCF (children ⟨1, by omega⟩))
      (CartesianSibling.ofFn fun i : Fin m => stToCF (children ⟨i.val + 2, by omega⟩))

@[simp] theorem stToCF_leaf : stToCF .leaf = .empty := by
  simp [stToCF]

/-- Unfolding equation for `stToCF` on an internal node. -/
theorem stToCF_node (m : ℕ) (children : Fin (m + 2) → SchroderTree) :
    stToCF (.node m children) =
      .node (stToCF (children ⟨0, by omega⟩)) (stToCF (children ⟨1, by omega⟩))
        (CartesianSibling.ofFn fun i : Fin m => stToCF (children ⟨i.val + 2, by omega⟩)) := by
  simp [stToCF]

/-- Left inverse: `stToCF (cfToST F) = F`. -/
theorem stToCF_cfToST (F : CartesianForest) : stToCF (cfToST F) = F := by
  induction hn : F.numNodes using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    cases F with
    | empty => subst hn; simp
    | node l r s =>
      rw [cfToST_node, stToCF_node]
      simp only [CartesianForest.numNodes_node] at hn
      have hl : stToCF (cfToST l) = l := ih l.numNodes (by omega) l rfl
      have hr : stToCF (cfToST r) = r := ih r.numNodes (by omega) r rfl
      rw [hl, hr]
      congr 1
      have hfun : (fun i : Fin s.length => stToCF (cfToST (s.get i))) = s.get := by
        funext i
        have hlt := CartesianSibling.numNodes_get_lt s i
        exact ih (s.get i).numNodes (by omega) (s.get i) rfl
      simpa only [hfun] using CartesianSibling.ofFn_get s

/-- Right inverse: `cfToST (stToCF T) = T`. -/
theorem cfToST_stToCF (T : SchroderTree) : cfToST (stToCF T) = T := by
  induction T with
  | leaf => simp
  | node m children ih =>
    rw [stToCF_node, cfToST_node]
    have hlen : (CartesianSibling.ofFn fun i : Fin m =>
        stToCF (children ⟨i.val + 2, by omega⟩)).length = m :=
      CartesianSibling.length_ofFn _
    have hheq : ∀ (m' : ℕ) (hm : m' = m)
        (f : Fin (m' + 2) → SchroderTree) (g : Fin (m + 2) → SchroderTree),
        (∀ (k : ℕ) (hk : k < m + 2), f ⟨k, by omega⟩ = g ⟨k, hk⟩) →
        TauCeti.ReducedPlanarTree.node m' f = TauCeti.ReducedPlanarTree.node m g := by
      intro m' hm f g hfg
      subst hm
      congr 1
      funext ⟨k, hk⟩
      exact hfg k hk
    refine hheq _ hlen _ _ ?_
    intro k hk
    cases k with
    | zero => exact ih ⟨0, by omega⟩
    | succ k' =>
      cases k' with
      | zero => exact ih ⟨1, by omega⟩
      | succ j =>
        have hj : j < m := by omega
        have hget := CartesianSibling.get_ofFn
          (fun i : Fin m => stToCF (children ⟨i.val + 2, by omega⟩)) ⟨j, hj⟩
        simpa only [hget] using ih ⟨j + 2, hk⟩

/-- `cfToST` maps a Cartesian Forest with `n` nodes to a Schröder Tree with `n + 1` leaves
(`lm:CF_to_ST`, `main.tex:624`). -/
theorem cfToST_numLeaves (F : CartesianForest) : (cfToST F).numLeaves = F.numNodes + 1 := by
  induction hn : F.numNodes using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    cases F with
    | empty => subst hn; simp
    | node l r s =>
      rw [cfToST_node, TauCeti.ReducedPlanarTree.numLeaves_node]
      simp only [CartesianForest.numNodes_node] at hn ⊢
      have hsplit : ∀ (m : ℕ) (f : Fin (m + 2) → ℕ),
          (∑ i : Fin (m + 2), f i) =
            f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ i : Fin m, f ⟨i.val + 2, by omega⟩ := by
        intro m f
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Nat.add_assoc]
        rfl
      rw [hsplit]
      have hl := ih l.numNodes (by omega) l rfl
      have hr := ih r.numNodes (by omega) r rfl
      rw [hl, hr]
      have hs : (∑ i : Fin s.length, (cfToST (s.get i)).numLeaves) = s.numNodes := by
        rw [CartesianSibling.numNodes_eq_sum_get]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlt := CartesianSibling.numNodes_get_lt s i
        rw [ih (s.get i).numNodes (by omega) (s.get i) rfl, Nat.add_comm]
      rw [hs]
      omega

/-- Explicit equivalence between all Cartesian Forests and all Schröder Trees. -/
def cfEquivST : CartesianForest ≃ SchroderTree where
  toFun := cfToST
  invFun := stToCF
  left_inv := stToCF_cfToST
  right_inv := cfToST_stToCF

/-- Explicit bijection between Cartesian Forests with `n` nodes and Schröder Trees with
`n + 1` leaves (`lm:CF_to_ST`, `main.tex:623-624`). -/
def cfEquivSTNodes (n : ℕ) :
    {F : CartesianForest // F.numNodes = n} ≃ TauCeti.ReducedPlanarTree.Arity (n + 1) where
  toFun F := ⟨cfToST F.val, by rw [cfToST_numLeaves, F.property]⟩
  invFun T := ⟨stToCF T.val, by
    have h := cfToST_numLeaves (stToCF T.val)
    rw [cfToST_stToCF] at h
    have ht := T.property
    omega⟩
  left_inv F := Subtype.ext (stToCF_cfToST F.val)
  right_inv T := Subtype.ext (cfToST_stToCF T.val)

/-- Finiteness of Cartesian Forests with `n` nodes, transferred from
`TauCeti.ReducedPlanarTree.Arity (n + 1)`. -/
noncomputable instance instFintypeCartesianForestNodes (n : ℕ) :
    Fintype {F : CartesianForest // F.numNodes = n} :=
  Fintype.ofEquiv _ (cfEquivSTNodes n).symm

/-- Finiteness of sibling sequences with `n` nodes, via the embedding
`S ↦ node .empty .empty S` into Cartesian Forests with `n + 1` nodes. -/
noncomputable instance instFintypeCartesianSiblingNodes (n : ℕ) :
    Fintype {S : CartesianSibling // S.numNodes = n} := by
  let _ : Finite {S : CartesianSibling // S.numNodes = n} :=
    Finite.of_injective
      (fun S : {S : CartesianSibling // S.numNodes = n} =>
        (⟨CartesianForest.node .empty .empty S.val, by simp [S.property]; omega⟩ :
          {F : CartesianForest // F.numNodes = n + 1}))
      (fun S₁ S₂ h => by
        have hval := congrArg Subtype.val h
        simp only [CartesianForest.node.injEq, true_and] at hval
        exact Subtype.ext hval)
  exact Fintype.ofFinite _

/-! ### Section 5.4: Parentheses Words (`def:parentheses`) and Algorithm `CFtoW` (`algo:CF_to_W`) -/

/-- The 3-letter alphabet `{(, □, )}` of Parentheses Words (`def:parentheses`,
`main.tex:602`). -/
inductive ParenSym : Type
  | lparen : ParenSym
  | box : ParenSym
  | rparen : ParenSym
  deriving DecidableEq, Repr

/-- Inductive grammar of Parentheses Words (`def:parentheses`, `main.tex:599-610`):
either `□` or `(w₁ ⋯ w_k)` with `k ≥ 2` and each `w_i` a Parentheses Word. -/
inductive IsParenthesesWord : List ParenSym → Prop
  | box : IsParenthesesWord [.box]
  | paren (ws : List (List ParenSym)) (hge : 2 ≤ ws.length)
      (hmem : ∀ w ∈ ws, IsParenthesesWord w) :
      IsParenthesesWord ([.lparen] ++ ws.flatten ++ [.rparen])

/-- Map a Schröder Tree directly to its Parentheses Word (`main.tex:586-587`). -/
def stToW : SchroderTree → List ParenSym
  | .leaf => [.box]
  | .node m children =>
    [.lparen] ++ (List.ofFn fun i : Fin (m + 2) => stToW (children i)).flatten ++ [.rparen]

-- Mutual structural recursion for Algorithm 3 (`algo:CF_to_W`, `main.tex:567-584`).
mutual
  /-- Algorithm 3 (`algo:CF_to_W`, `main.tex:567-584`): maps a Cartesian Forest `F` directly
  to its Parentheses Word. -/
  def cfToW : CartesianForest → List ParenSym
    | .empty => [.box]
    | .node l r s =>
      [.lparen] ++ (cfToW l :: cfToW r :: cfToWSib s).flatten ++ [.rparen]

  /-- Sibling helper for `cfToW`: maps each right sub-forest in a sibling sequence to its
  Parentheses Word. -/
  def cfToWSib : CartesianSibling → List (List ParenSym)
    | .nil => []
    | .cons r s => cfToW r :: cfToWSib s
end

@[simp] theorem cfToW_empty : cfToW .empty = [.box] := by
  simp [cfToW]

private theorem cfToWSib_eq_map : ∀ s : CartesianSibling, cfToWSib s = s.toList.map cfToW
  | .nil => by simp [cfToWSib]
  | .cons r s => by simp [cfToWSib, cfToWSib_eq_map s]

/-- Unfolding equation for `cfToW` on a nonempty Cartesian Forest. -/
theorem cfToW_node (l r : CartesianForest) (s : CartesianSibling) :
    cfToW (.node l r s) =
      [.lparen] ++ (cfToW l :: cfToW r :: s.toList.map cfToW).flatten ++ [.rparen] := by
  rw [cfToW, cfToWSib_eq_map]

/-- Algorithm 3 factors through Algorithm 2 via `stToW` (`main.tex:586-587`). -/
theorem cfToW_eq_stToW_cfToST (F : CartesianForest) : cfToW F = stToW (cfToST F) := by
  induction hn : F.numNodes using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    cases F with
    | empty => simp [stToW]
    | node l r s =>
      rw [cfToW_node, cfToST_node, stToW]
      congr 2
      congr 1
      simp only [CartesianForest.numNodes_node] at hn
      have hl : cfToW l = stToW (cfToST l) := ih l.numNodes (by omega) l rfl
      have hr : cfToW r = stToW (cfToST r) := ih r.numNodes (by omega) r rfl
      refine List.ext_getElem (by simp [CartesianSibling.length_eq_toList_length]) ?_
      intro i hi1 hi2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_ofFn]
        exact hl
      | succ k =>
        cases k with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_ofFn]
          exact hr
        | succ j =>
          have hj : j < s.length := by
            simp only [List.length_cons, List.length_map,
              ← CartesianSibling.length_eq_toList_length] at hi1
            omega
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn]
          have hget : s.toList[j]'(by rwa [← CartesianSibling.length_eq_toList_length]) =
              s.get ⟨j, hj⟩ := by
            have hEq := CartesianSibling.toList_eq_ofFn_get s
            have hk1 : j < s.toList.length := by rwa [← CartesianSibling.length_eq_toList_length]
            have hk2 : j < (List.ofFn s.get).length := by rwa [← hEq]
            have h := congrArg (fun u : List CartesianForest => u[j]?) hEq
            simp only [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
              Option.some.injEq, List.getElem_ofFn] at h
            exact h
          rw [hget]
          have hlt := CartesianSibling.numNodes_get_lt s ⟨j, hj⟩
          exact ih (s.get ⟨j, hj⟩).numNodes (by omega) (s.get ⟨j, hj⟩) rfl

/-- Every output of `stToW` satisfies `IsParenthesesWord`. -/
theorem stToW_isParenthesesWord (T : SchroderTree) : IsParenthesesWord (stToW T) := by
  induction T with
  | leaf => simpa [stToW] using IsParenthesesWord.box
  | node m children ih =>
    rw [stToW]
    refine IsParenthesesWord.paren _ (by simp) ?_
    intro w hw
    simp only [List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    exact ih i

/-- Every output of `cfToW` satisfies `IsParenthesesWord`. -/
theorem cfToW_isParenthesesWord (F : CartesianForest) : IsParenthesesWord (cfToW F) := by
  rw [cfToW_eq_stToW_cfToST]
  exact stToW_isParenthesesWord _

/-- `stToW T` has `T.numLeaves` occurrences of `□`. -/
theorem stToW_count_box (T : SchroderTree) : (stToW T).count .box = T.numLeaves := by
  induction T with
  | leaf => simp [stToW]
  | node m children ih =>
    rw [stToW, TauCeti.ReducedPlanarTree.numLeaves_node]
    have hcount_flatten : ∀ ws : List (List ParenSym),
        ws.flatten.count .box = (ws.map fun w => w.count .box).sum := by
      intro ws
      induction ws with
      | nil => simp
      | cons w ws ihw => simp [List.count_append, ihw]
    simp only [List.count_append, List.count_singleton, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      zero_add, add_zero, hcount_flatten, List.map_ofFn]
    have hsum_ofFn : ∀ {k : ℕ} (f : Fin k → ℕ), (List.ofFn f).sum = ∑ i : Fin k, f i := by
      intro k f
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ihk]
    rw [hsum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ih i

/-- `cfToW F` has `F.numNodes + 1` occurrences of `□` (`lm:CF_to_ST`, `main.tex:624`). -/
theorem cfToW_count_box (F : CartesianForest) : (cfToW F).count .box = F.numNodes + 1 := by
  rw [cfToW_eq_stToW_cfToST, stToW_count_box, cfToST_numLeaves]

/-! ### Prefix-Free Property and Bijectivity of `stToW` and `cfToW` -/

private theorem count_lparen_flatten (ws : List (List ParenSym)) :
    ws.flatten.count .lparen = (ws.map fun w => w.count .lparen).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [List.count_append, ih]

private theorem count_rparen_flatten (ws : List (List ParenSym)) :
    ws.flatten.count .rparen = (ws.map fun w => w.count .rparen).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [List.count_append, ih]

/-- Every Parentheses Word has balanced parentheses (`count '(' = count ')'`), and every
prefix has `count '(' ≥ count ')'`, with strict inequality on nonempty proper prefixes of
parenthesized words. -/
private theorem paren_balance {w : List ParenSym} (hw : IsParenthesesWord w) :
    w.count .lparen = w.count .rparen ∧
      ∀ p s, p ++ s = w → p ≠ [] → s ≠ [] → p.count .rparen < p.count .lparen := by
  induction hw with
  | box =>
    refine ⟨by simp, ?_⟩
    intro p s hps hp hs
    cases p with
    | nil => exact absurd rfl hp
    | cons a p' =>
      cases p' with
      | nil =>
        cases s with
        | nil => exact absurd rfl hs
        | cons _ _ =>
          have := congrArg List.length hps
          simp at this
      | cons _ _ =>
        have := congrArg List.length hps
        simp at this
  | paren ws hge hmem ih =>
    have hbal_list : ∀ us : List (List ParenSym),
        (∀ u ∈ us, u.count .lparen = u.count .rparen ∧
          ∀ p s, p ++ s = u → p ≠ [] → s ≠ [] → p.count .rparen < p.count .lparen) →
        us.flatten.count .lparen = us.flatten.count .rparen ∧
          ∀ p s, p ++ s = us.flatten → p.count .rparen ≤ p.count .lparen := by
      intro us hus
      induction us with
      | nil =>
        refine ⟨by simp, ?_⟩
        intro p s hps
        have hp : p = [] := (List.append_eq_nil_iff.mp hps).1
        subst hp; simp
      | cons u us ihu =>
        have hu := hus u List.mem_cons_self
        have hus' := ihu (fun v hv => hus v (List.mem_cons_of_mem u hv))
        refine ⟨by simp [List.count_append, hu.1, hus'.1], ?_⟩
        intro p s hps
        rw [List.flatten_cons] at hps
        rcases List.append_eq_append_iff.mp hps with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
        · -- u = p ++ t, s = t ++ us.flatten
          by_cases hp0 : p = []
          · subst hp0; simp
          · by_cases ht0 : t = []
            · subst ht0
              have : p = u := by simpa using ht1.symm
              subst this; omega
            · exact le_of_lt (hu.2 p t ht1.symm hp0 ht0)
        · -- p = u ++ t, us.flatten = t ++ s
          have hle := hus'.2 t s ht2.symm
          rw [ht1, List.count_append, List.count_append]
          omega
    have hflat := hbal_list ws ih
    refine ⟨?_, ?_⟩
    · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
        beq_iff_eq, reduceCtorEq]
      omega
    · intro p s hps hp hs
      cases p with
      | nil => exact absurd rfl hp
      | cons a p' =>
        have hps' : a :: (p' ++ s) = .lparen :: (ws.flatten ++ [.rparen]) := by
          simpa [List.append_assoc] using hps
        have ha : a = .lparen := (List.cons.inj hps').1
        have htail : p' ++ s = ws.flatten ++ [.rparen] := (List.cons.inj hps').2
        subst ha
        have hs_nonempty : ∃ s', s = s' ++ [.rparen] := by
          have := List.eq_nil_or_concat s
          rcases this with rfl | ⟨s', b, rfl⟩
          · exact absurd rfl hs
          · have hlast : p' ++ s' ++ [b] = ws.flatten ++ [.rparen] := by
              simpa [List.append_assoc] using htail
            have hb : b = .rparen := by
              have hrev := congrArg List.reverse hlast
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.cons.injEq] at hrev
              exact hrev.1
            exact ⟨s', by rw [hb]; simp⟩
        rcases hs_nonempty with ⟨s', rfl⟩
        have hflat_eq : p' ++ s' = ws.flatten := by
          have h1 : (p' ++ s') ++ [.rparen] = ws.flatten ++ [.rparen] := by
            simpa [List.append_assoc] using htail
          exact List.append_cancel_right h1
        have hle := hflat.2 p' s' hflat_eq
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq]
        omega

/-- Parentheses Words form a prefix-free language: if `u ++ r₁ = v ++ r₂` with both `u`
and `v` Parentheses Words, then `u = v` and `r₁ = r₂`. -/
theorem IsParenthesesWord.prefix_free {u v r₁ r₂ : List ParenSym}
    (hu : IsParenthesesWord u) (hv : IsParenthesesWord v) (heq : u ++ r₁ = v ++ r₂) :
    u = v ∧ r₁ = r₂ := by
  have hu_ne : u ≠ [] := by cases hu <;> simp
  have hv_ne : v ≠ [] := by cases hv <;> simp
  rcases List.append_eq_append_iff.mp heq with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
  · -- v = u ++ t
    by_cases ht : t = []
    · subst ht; exact ⟨by simpa using ht1.symm, by simpa using ht2⟩
    · have hbu := (paren_balance hu).1
      have hbv := (paren_balance hv).2 u t ht1.symm hu_ne ht
      omega
  · -- u = v ++ t
    by_cases ht : t = []
    · subst ht; exact ⟨by simpa using ht1, by simpa using ht2.symm⟩
    · have hbv := (paren_balance hv).1
      have hbu := (paren_balance hu).2 v t ht1.symm hv_ne ht
      omega

/-- Flattening lists of Parentheses Words is injective. -/
theorem IsParenthesesWord.flatten_injective :
    ∀ {us vs : List (List ParenSym)},
      (∀ u ∈ us, IsParenthesesWord u) →
      (∀ v ∈ vs, IsParenthesesWord v) →
      us.flatten = vs.flatten → us = vs
  | [], [], _, _, _ => rfl
  | [], v :: _, _, hv, heq => by
    have hv0 : v ≠ [] := by cases hv v List.mem_cons_self <;> simp
    simp only [List.flatten_nil, List.flatten_cons] at heq
    exact absurd (List.append_eq_nil_iff.mp heq.symm).1 hv0
  | u :: _, [], hu, _, heq => by
    have hu0 : u ≠ [] := by cases hu u List.mem_cons_self <;> simp
    simp only [List.flatten_nil, List.flatten_cons] at heq
    exact absurd (List.append_eq_nil_iff.mp heq).1 hu0
  | u :: us, v :: vs, hu, hv, heq => by
    simp only [List.flatten_cons] at heq
    have ⟨huv, hrest⟩ := IsParenthesesWord.prefix_free
      (hu u List.mem_cons_self) (hv v List.mem_cons_self) heq
    subst huv
    congr 1
    exact IsParenthesesWord.flatten_injective
      (fun a ha => hu a (List.mem_cons_of_mem u ha))
      (fun b hb => hv b (List.mem_cons_of_mem u hb)) hrest

/-- `stToW` is injective on Schröder Trees. -/
theorem stToW_injective : Function.Injective stToW := by
  intro T₁
  induction T₁ with
  | leaf =>
    intro T₂ h
    cases T₂ with
    | leaf => rfl
    | node m cs => simp [stToW] at h
  | node m₁ cs₁ ih₁ =>
    intro T₂ h
    cases T₂ with
    | leaf => simp [stToW] at h
    | node m₂ cs₂ =>
      simp only [stToW] at h
      have h1 : (List.ofFn fun i : Fin (m₁ + 2) => stToW (cs₁ i)).flatten ++ [.rparen] =
          (List.ofFn fun i : Fin (m₂ + 2) => stToW (cs₂ i)).flatten ++ [.rparen] := by
        simpa [List.append_assoc] using h
      have hflat : (List.ofFn fun i : Fin (m₁ + 2) => stToW (cs₁ i)).flatten =
          (List.ofFn fun i : Fin (m₂ + 2) => stToW (cs₂ i)).flatten :=
        List.append_cancel_right h1
      have hlists := IsParenthesesWord.flatten_injective
        (fun u hu => by
          simp only [List.mem_ofFn] at hu
          rcases hu with ⟨i, rfl⟩
          exact stToW_isParenthesesWord _)
        (fun v hv => by
          simp only [List.mem_ofFn] at hv
          rcases hv with ⟨i, rfl⟩
          exact stToW_isParenthesesWord _)
        hflat
      have hlen : m₁ + 2 = m₂ + 2 := by
        have := congrArg List.length hlists
        simpa using this
      have hm : m₁ = m₂ := by omega
      subst hm
      congr 1
      funext i
      have hget := congrArg (fun l : List (List ParenSym) => l[i.val]?) hlists
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
      exact ih₁ i hget

/-- `stToW` surjects onto all Parentheses Words. -/
theorem stToW_surjective {w : List ParenSym} (hw : IsParenthesesWord w) :
    ∃ T : SchroderTree, stToW T = w := by
  induction hw with
  | box => exact ⟨.leaf, by simp [stToW]⟩
  | paren ws hge hmem ih =>
    have hex : ∀ i : Fin ws.length, ∃ T : SchroderTree, stToW T = ws[i] := by
      intro i
      exact ih ws[i] (List.getElem_mem i.isLt)
    choose children hchildren using hex
    have hlen : ws.length - 2 + 2 = ws.length := by omega
    refine ⟨.node (ws.length - 2) (fun i => children (Fin.cast hlen i)), ?_⟩
    rw [stToW]
    congr 2
    congr 1
    refine List.ext_getElem (by simp [hlen]) ?_
    intro i hi1 hi2
    simp only [List.getElem_ofFn]
    exact hchildren ⟨i, hi2⟩

/-- `cfToW` is injective (`main.tex:621`). -/
theorem cfToW_injective : Function.Injective cfToW := by
  intro F₁ F₂ h
  rw [cfToW_eq_stToW_cfToST, cfToW_eq_stToW_cfToST] at h
  exact cfEquivST.injective (stToW_injective h)

/-- `cfToW` surjects onto all Parentheses Words (`lm:CF_to_ST`, `main.tex:623-624`). -/
theorem cfToW_surjective {w : List ParenSym} (hw : IsParenthesesWord w) :
    ∃ F : CartesianForest, cfToW F = w := by
  obtain ⟨T, rfl⟩ := stToW_surjective hw
  exact ⟨stToCF T, by rw [cfToW_eq_stToW_cfToST, cfToST_stToCF]⟩

/-- Explicit bijection between Cartesian Forests and Parentheses Words. -/
noncomputable def cfEquivParenthesesWord :
    CartesianForest ≃ {w : List ParenSym // IsParenthesesWord w} :=
  Equiv.ofBijective
    (fun F => ⟨cfToW F, cfToW_isParenthesesWord F⟩)
    ⟨fun _ _ h => cfToW_injective (congrArg Subtype.val h),
     fun ⟨w, hw⟩ => by
       obtain ⟨F, hF⟩ := cfToW_surjective hw
       exact ⟨F, Subtype.ext hF⟩⟩

/-- Explicit bijection between Cartesian Forests with `n` nodes and Parentheses Words with
`n + 1` `□` symbols (`lm:CF_to_ST`, `main.tex:623-624`). -/
noncomputable def cfEquivParenthesesWordNodes (n : ℕ) :
    {F : CartesianForest // F.numNodes = n} ≃
      {w : List ParenSym // IsParenthesesWord w ∧ w.count .box = n + 1} :=
  Equiv.ofBijective
    (fun F => ⟨cfToW F.val, cfToW_isParenthesesWord F.val, by rw [cfToW_count_box, F.property]⟩)
    ⟨fun _ _ h => Subtype.ext (cfToW_injective (congrArg Subtype.val h)),
     fun ⟨w, hw, hcnt⟩ => by
       obtain ⟨F, rfl⟩ := cfToW_surjective hw
       have hnodes : F.numNodes = n := by
         have := cfToW_count_box F
         omega
       exact ⟨⟨F, hnodes⟩, Subtype.ext rfl⟩⟩

/-! ### Complexity Part of Lemma `lm:CF_to_ST` (`main.tex:625`): `Θ(n)` Time and Space -/

-- Mutual structural recursion for `TimeM`-instrumented Algorithm 2 (`algo:CF_to_ST`).
mutual
  /-- `TimeM`-instrumented Algorithm 2 (`algo:CF_to_ST`) counting 1 unit per leaf/empty base
  case and 1 unit per root processed. -/
  def cfToSTTimeM : CartesianForest → TimeM ℕ SchroderTree
    | .empty => do
      TimeM.tick 1
      pure .leaf
    | .node l r s => do
      TimeM.tick 1
      let tl ← cfToSTTimeM l
      let tr ← cfToSTTimeM r
      let ts ← cfToSTSibTimeM s
      pure (.node s.length fun i =>
        match i with
        | ⟨0, _⟩ => tl
        | ⟨1, _⟩ => tr
        | ⟨k + 2, hk⟩ => ts ⟨k, by omega⟩)

  /-- Sibling helper for `cfToSTTimeM`. -/
  def cfToSTSibTimeM : (s : CartesianSibling) → TimeM ℕ (Fin s.length → SchroderTree)
    | .nil => pure fun i => absurd i.isLt (by simp)
    | .cons r s => do
      TimeM.tick 1
      let tr ← cfToSTTimeM r
      let rest ← cfToSTSibTimeM s
      pure fun i =>
        match i with
        | ⟨0, _⟩ => tr
        | ⟨k + 1, hk⟩ => rest ⟨k, by simp only [CartesianSibling.length_cons] at hk; omega⟩
end

/-- `cfToSTTimeM` returns `cfToST F` in exact time `2 * F.numNodes + 1`. -/
theorem cfToSTTimeM_spec (F : CartesianForest) :
    (cfToSTTimeM F).ret = cfToST F ∧ (cfToSTTimeM F).time = 2 * F.numNodes + 1 := by
  refine CartesianForest.rec
    (motive_1 := fun F =>
      (cfToSTTimeM F).ret = cfToST F ∧ (cfToSTTimeM F).time = 2 * F.numNodes + 1)
    (motive_2 := fun s =>
      (∀ i : Fin s.length, (cfToSTSibTimeM s).ret i = cfToST (s.get i)) ∧
      (cfToSTSibTimeM s).time = 2 * s.numNodes)
    ?_ ?_ ?_ ?_ F
  · simp [cfToSTTimeM]
  · intro l r s hl hr hs
    refine ⟨?_, ?_⟩
    · rw [cfToSTTimeM, cfToST_node]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      congr 1
      funext ⟨k, hk⟩
      cases k with
      | zero => exact hl.1
      | succ k' =>
        cases k' with
        | zero => exact hr.1
        | succ j => exact hs.1 ⟨j, by omega⟩
    · rw [cfToSTTimeM]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hl.2, hr.2, hs.2,
        CartesianForest.numNodes_node]
      omega
  · refine ⟨fun i => absurd i.isLt (by simp), ?_⟩
    simp [cfToSTSibTimeM]
  · intro r s hr hs
    refine ⟨?_, ?_⟩
    · intro ⟨k, hk⟩
      cases k with
      | zero =>
        simpa [cfToSTSibTimeM, TimeM.ret_bind, CartesianSibling.get] using hr.1
      | succ j =>
        simpa [cfToSTSibTimeM, TimeM.ret_bind, CartesianSibling.get] using
          hs.1 ⟨j, by simp only [CartesianSibling.length_cons] at hk; omega⟩
    · rw [cfToSTSibTimeM]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hr.2, hs.2,
        CartesianSibling.numNodes_cons]
      omega

-- Mutual structural recursion for accumulator-based `TimeM`-instrumented Algorithm 3.
mutual
  /-- Accumulator-based `TimeM`-instrumented Algorithm 3 (`algo:CF_to_W`), emitting each output
  symbol in `O(1)` time without quadratic list concatenation. -/
  def cfToWAccTimeM (acc : List ParenSym) : CartesianForest → TimeM ℕ (List ParenSym)
    | .empty => do
      TimeM.tick 1
      pure (.box :: acc)
    | .node l r s => do
      TimeM.tick 2
      let a1 ← cfToWSibAccTimeM (.rparen :: acc) s
      let a2 ← cfToWAccTimeM a1 r
      let a3 ← cfToWAccTimeM a2 l
      pure (.lparen :: a3)

  /-- Sibling helper for `cfToWAccTimeM`. -/
  def cfToWSibAccTimeM (acc : List ParenSym) : CartesianSibling → TimeM ℕ (List ParenSym)
    | .nil => pure acc
    | .cons r s => do
      let a1 ← cfToWSibAccTimeM acc s
      cfToWAccTimeM a1 r
end

/-- `TimeM`-instrumented Algorithm 3 (`algo:CF_to_W`). -/
def cfToWTimeM (F : CartesianForest) : TimeM ℕ (List ParenSym) :=
  cfToWAccTimeM [] F

/-- Exact output and exact linear-time specification for `cfToWAccTimeM`. -/
theorem cfToWAccTimeM_spec (F : CartesianForest) (acc : List ParenSym) :
    (cfToWAccTimeM acc F).ret = cfToW F ++ acc ∧
      (cfToWAccTimeM acc F).time = (cfToW F).length := by
  refine CartesianForest.rec
    (motive_1 := fun F => ∀ acc,
      (cfToWAccTimeM acc F).ret = cfToW F ++ acc ∧
      (cfToWAccTimeM acc F).time = (cfToW F).length)
    (motive_2 := fun s => ∀ acc,
      (cfToWSibAccTimeM acc s).ret = (s.toList.map cfToW).flatten ++ acc ∧
      (cfToWSibAccTimeM acc s).time = (s.toList.map cfToW).flatten.length)
    ?_ ?_ ?_ ?_ F acc
  · intro a
    simp [cfToWAccTimeM]
  · intro l r s ihl ihr ihs a
    have hs := ihs (.rparen :: a)
    have hr := ihr (cfToWSibAccTimeM (.rparen :: a) s).ret
    have hl := ihl (cfToWAccTimeM (cfToWSibAccTimeM (.rparen :: a) s).ret r).ret
    refine ⟨?_, ?_⟩
    · rw [cfToWAccTimeM, cfToW_node]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      rw [hl.1, hr.1, hs.1]
      simp [List.append_assoc]
    · rw [cfToWAccTimeM, cfToW_node]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hl.2, hr.2, hs.2,
        List.length_append, List.length_singleton, List.flatten_cons]
      omega
  · intro a
    simp [cfToWSibAccTimeM]
  · intro r s ihr ihs a
    have hs := ihs a
    have hr := ihr (cfToWSibAccTimeM a s).ret
    refine ⟨?_, ?_⟩
    · rw [cfToWSibAccTimeM]
      simp only [TimeM.ret_bind]
      rw [hr.1, hs.1]
      simp [List.append_assoc]
    · rw [cfToWSibAccTimeM]
      simp only [TimeM.time_bind, hr.2, hs.2, CartesianSibling.toList_cons, List.map_cons,
        List.flatten_cons, List.length_append]
      omega

/-- Total number of vertices (leaves + internal nodes) of a Schröder Tree. -/
def SchroderTree.totalNodes (T : SchroderTree) : ℕ :=
  T.numLeaves + T.numInternal

/-- Exact length of `stToW T` in terms of leaves and internal nodes. -/
theorem stToW_length (T : SchroderTree) : (stToW T).length = T.numLeaves + 2 * T.numInternal := by
  induction T with
  | leaf => simp [stToW]
  | node m children ih =>
    rw [stToW, TauCeti.ReducedPlanarTree.numLeaves_node,
      TauCeti.ReducedPlanarTree.numInternal_node]
    have hflat_len : ∀ ws : List (List ParenSym),
        ws.flatten.length = (ws.map List.length).sum := by
      intro ws
      induction ws with
      | nil => simp
      | cons w ws ihw => simp [ihw]
    have hsum_ofFn : ∀ {k : ℕ} (f : Fin k → ℕ), (List.ofFn f).sum = ∑ i : Fin k, f i := by
      intro k f
      induction k with
      | zero => simp
      | succ k ihk => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ihk]
    simp only [List.length_append, List.length_singleton, hflat_len, List.map_ofFn, hsum_ofFn,
      Function.comp_apply]
    have hsum : (∑ i : Fin (m + 2), (stToW (children i)).length) =
        (∑ i : Fin (m + 2), (children i).numLeaves) +
        2 * (∑ i : Fin (m + 2), (children i).numInternal) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => ih i
    rw [hsum]
    omega

-- Recursion stack depth of a Cartesian Forest.
mutual
  /-- Recursion depth of a Cartesian Forest (1 for `.empty`, `1 + max` of sub-forests). -/
  def CartesianForest.depth : CartesianForest → ℕ
    | .empty => 1
    | .node l r s => 1 + max (max l.depth r.depth) s.depth

  /-- Maximum recursion depth among the right sub-forests of a `CartesianSibling`. -/
  def CartesianSibling.depth : CartesianSibling → ℕ
    | .nil => 0
    | .cons r s => max r.depth s.depth
end

/-- Recursion depth of any Cartesian Forest with `n` nodes is at most `n + 1`. -/
theorem CartesianForest.depth_le_numNodes_add_one (F : CartesianForest) :
    F.depth ≤ F.numNodes + 1 := by
  refine CartesianForest.rec
    (motive_1 := fun F => F.depth ≤ F.numNodes + 1)
    (motive_2 := fun S => S.depth ≤ S.numNodes + 1)
    ?_ ?_ ?_ ?_ F
  · simp [CartesianForest.depth]
  · intro l r s ihl ihr ihs
    simp only [CartesianForest.depth, CartesianForest.numNodes_node]
    omega
  · simp [CartesianSibling.depth]
  · intro r s ihr ihs
    simp only [CartesianSibling.depth, CartesianSibling.numNodes_cons]
    omega

/-- Worst-case left-leaning chain of `n` nodes achieving recursion depth `n + 1`. -/
def leftChain : ℕ → CartesianForest
  | 0 => .empty
  | n + 1 => .node (leftChain n) .empty .nil

/-- `leftChain n` has `n` nodes and recursion depth `n + 1`. -/
theorem leftChain_spec (n : ℕ) :
    (leftChain n).numNodes = n ∧ (leftChain n).depth = n + 1 := by
  induction n with
  | zero => simp [leftChain, CartesianForest.depth]
  | succ n ih =>
    simp only [leftChain, CartesianForest.numNodes_node, CartesianForest.numNodes_empty,
      CartesianSibling.numNodes_nil, CartesianForest.depth, CartesianSibling.depth, ih.1, ih.2]
    omega

/-- Complete statement of Lemma `lm:CF_to_ST` (`main.tex:623-626`): both `cfToST` and `cfToW`
are bijections mapping `n`-node Cartesian Forests to `(n+1)`-leaf Schröder Trees / `(n+1)`-`□`
Parentheses Words, with `Θ(n)` time complexity and `Θ(n)` worst-case output and stack space. -/
theorem lemma_CF_to_ST_complexity (F : CartesianForest) :
    (cfToSTTimeM F).ret = cfToST F ∧
    (cfToWTimeM F).ret = cfToW F ∧
    (F.numNodes + 1 ≤ (cfToSTTimeM F).time ∧ (cfToSTTimeM F).time ≤ 3 * F.numNodes + 1) ∧
    (F.numNodes + 1 ≤ (cfToWTimeM F).time ∧ (cfToWTimeM F).time ≤ 3 * F.numNodes + 1) ∧
    (F.numNodes + 1 ≤ (cfToST F).totalNodes ∧ (cfToST F).totalNodes ≤ 2 * F.numNodes + 1) ∧
    (F.numNodes + 1 ≤ (cfToW F).length ∧ (cfToW F).length ≤ 3 * F.numNodes + 1) ∧
    F.depth ≤ F.numNodes + 1 := by
  have hst := cfToSTTimeM_spec F
  have hw := cfToWAccTimeM_spec F []
  have hleaves := cfToST_numLeaves F
  have hint := TauCeti.ReducedPlanarTree.numInternal_add_one_le_numLeaves (cfToST F)
  have hwlen : (cfToW F).length = (cfToST F).numLeaves + 2 * (cfToST F).numInternal := by
    rw [cfToW_eq_stToW_cfToST, stToW_length]
  have hwtime : (cfToWTimeM F).time = (cfToW F).length := hw.2
  refine ⟨hst.1, by simpa [cfToWTimeM] using hw.1, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩,
    ⟨by simp only [SchroderTree.totalNodes]; omega,
     by simp only [SchroderTree.totalNodes]; omega⟩,
    ⟨by omega, by omega⟩,
    F.depth_le_numNodes_add_one⟩

end Papers.arxiv_2506_02704
