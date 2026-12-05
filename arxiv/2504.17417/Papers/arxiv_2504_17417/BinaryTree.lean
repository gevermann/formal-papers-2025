module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2504_17417.OutputPBH
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Case Study I: Binary Tree Network

This module formalizes Case Study I (the binary tree network of height `h`) from Section IV.C.1
of Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi, *"Obtaining Structural Network
Controllability with Higher-Order Local Dynamics"* (`arXiv:2504.17417`):

1. **First-order binary tree network** (`binaryTreeNetwork h` on `2 ^ (h + 1) - 1` states with
   a single root input):
   - input accessibility (`binaryTreeNetwork_isInputAccessible`);
   - membership in the Y-network class for `1 ≤ h` (`binaryTreeNetwork_isYNetwork`);
   - exact maximum vertex-disjoint stem-cycle cover size `h + 1`
     (`binaryTreeNetwork_maxDisjointCoverSize`), witnessed by the leftmost root-to-leaf branch.
2. **Extended binary tree network** (`binaryTreeExtension h`, assigning order-`2` heterogeneous
   local dynamics to the `2 ^ h - 1` internal nodes and order-`1` homogeneous dynamics to the
   `2 ^ h` leaves, with rank-`1` left/right off-diagonal interconnection masks):
   - higher-order subsystem count `2 ^ h - 1` (`binaryTreeExtension_higherOrderCount`),
     maximum subsystem order `2` for `1 ≤ h` (`binaryTreeExtension_maxOrder`), and strict
     positivity of extra local dimension on heterogeneous nodes
     (`binaryTreeExtension_isHetero_imp_pos`);
   - structural output controllability (`binaryTreeExtension_isStructurallyOutputControllable`)
     via an explicit real realization `(A, B, C)` with `[[0, μ_j], [μ_j, 0]]` (`μ_j = j + 1`) on
     internal diagonal blocks, unit tree-edge weights, root input `[1, 0]ᵀ`, and unit first-
     coordinate outputs, verifying the single-uncontrollable-eigenvalue PBH criterion at `0`.

## Main declarations

- `Papers.arxiv_2504_17417.binaryTreeNetwork`,
  `Papers.arxiv_2504_17417.binaryTreeNetwork_isInputAccessible`,
  `Papers.arxiv_2504_17417.binaryTreeNetwork_isYNetwork`,
  `Papers.arxiv_2504_17417.binaryTreeNetwork_maxDisjointCoverSize`.
- `Papers.arxiv_2504_17417.binaryTreeExtension`,
  `Papers.arxiv_2504_17417.binaryTreeExtension_higherOrderCount`,
  `Papers.arxiv_2504_17417.binaryTreeExtension_maxOrder`,
  `Papers.arxiv_2504_17417.binaryTreeExtension_isHetero_imp_pos`,
  `Papers.arxiv_2504_17417.binaryTreeExtension_isStructurallyOutputControllable`.

## Source correspondence

- Section IV.C.1, Fig. `\ref{fig:tree}`(a), lines 443–455: `binaryTreeNetwork`,
  `binaryTreeNetwork_isInputAccessible`, `binaryTreeNetwork_isYNetwork`,
  `binaryTreeNetwork_maxDisjointCoverSize`.
- Section IV.C.1, Fig. `\ref{fig:tree}`(b) and Eq. `\label{eqn:tree_off_diag}`, lines 455–496:
  `binaryTreeExtension`, `binaryTreeExtension_higherOrderCount`, `binaryTreeExtension_maxOrder`,
  `binaryTreeExtension_isHetero_imp_pos`.
- Section IV.C.1, Proposition 3, lines 499–517:
  `binaryTreeExtension_isStructurallyOutputControllable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_17417

open scoped Matrix

/-! ### 1. Tree Index Arithmetic and First-Order Binary Tree Network -/

private lemma tree_node_pos (h : ℕ) : 0 < 2 ^ (h + 1) - 1 := by
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

private lemma tree_two_le_pow {h : ℕ} (hh : 1 ≤ h) : 2 ≤ 2 ^ h := by
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh

private lemma tree_child_lt {h j : ℕ} (hj : j < 2 ^ h - 1) : 2 * j + 2 < 2 ^ (h + 1) - 1 := by
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

private lemma tree_parent_lt {h i : ℕ} (hi0 : 0 < i) (hi : i < 2 ^ (h + 1) - 1) :
    (i - 1) / 2 < 2 ^ h - 1 := by
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

private lemma tree_internal_le_total (h : ℕ) : 2 ^ h - 1 ≤ 2 ^ (h + 1) - 1 := by
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

/-- First-order binary tree network of height `h` with `2 ^ (h + 1) - 1` state vertices
(`0`-indexed so `v` corresponds to 1-indexed node `v + 1`) and a single input at root `0`. Each
internal node `j < 2 ^ h - 1` has directed edges to its left child `2 * j + 1` and right child
`2 * j + 2`. -/
def binaryTreeNetwork (h : ℕ) : FirstOrderNetwork (Fin (2 ^ (h + 1) - 1)) (Fin 1) where
  adj j i := decide (j.1 < 2 ^ h - 1 ∧ (i.1 = 2 * j.1 + 1 ∨ i.1 = 2 * j.1 + 2))
  inputAdj _ i := decide (i.1 = 0)

private lemma bt_adj_inl_iff (h : ℕ) (j i : Fin (2 ^ (h + 1) - 1)) :
    (binaryTreeNetwork h).systemDigraph.Adj (.inl j) (.inl i) ↔
      j.1 < 2 ^ h - 1 ∧ (i.1 = 2 * j.1 + 1 ∨ i.1 = 2 * j.1 + 2) := by
  change (decide (i ≠ j) && (binaryTreeNetwork h).adj j i) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, binaryTreeNetwork, ne_eq, Fin.ext_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

private lemma bt_adj_inr_iff (h : ℕ) (s : Fin 1) (i : Fin (2 ^ (h + 1) - 1)) :
    (binaryTreeNetwork h).systemDigraph.Adj (.inr s) (.inl i) ↔ i.1 = 0 := by
  change (binaryTreeNetwork h).inputAdj s i = true ↔ i.1 = 0
  simp [binaryTreeNetwork]

private lemma bt_lt_of_adj {h : ℕ} {j i : Fin (2 ^ (h + 1) - 1)}
    (hadj : (binaryTreeNetwork h).systemDigraph.Adj (.inl j) (.inl i)) : j.1 < i.1 := by
  rw [bt_adj_inl_iff] at hadj; omega

private lemma bt_double_succ_le_of_adj {h : ℕ} {j i : Fin (2 ^ (h + 1) - 1)}
    (hadj : (binaryTreeNetwork h).systemDigraph.Adj (.inl j) (.inl i)) :
    2 * (j.1 + 1) ≤ i.1 + 1 := by
  rw [bt_adj_inl_iff] at hadj; omega

private lemma bt_not_adj_of_leaf {h : ℕ} {l : Fin (2 ^ (h + 1) - 1)} (hl : 2 ^ h - 1 ≤ l.1)
    (w : SystemNode (Fin (2 ^ (h + 1) - 1)) (Fin 1)) :
    ¬ (binaryTreeNetwork h).systemDigraph.Adj (.inl l) w := by
  cases w with
  | inl i => rw [bt_adj_inl_iff]; omega
  | inr s => exact (binaryTreeNetwork h).toStructuredSystem.systemDigraph_not_adj_inr (.inl l) s

private lemma le_getLast_of_isChain_lt {V : Type*} (f : V → ℕ) {xs : List V}
    (hch : xs.IsChain (fun a b ↦ f a < f b)) (hne : xs ≠ []) :
    ∀ x ∈ xs, f x ≤ f (xs.getLast hne) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx; simp
    | cons b t' =>
      rw [List.isChain_cons_cons] at hch
      have hlast : f ((a :: b :: t').getLast (List.cons_ne_nil _ _)) =
          f ((b :: t').getLast (List.cons_ne_nil _ _)) := rfl
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_of_lt (lt_of_lt_of_le hch.1 (ih hch.2 (List.cons_ne_nil _ _) b List.mem_cons_self))
      · exact hlast ▸ ih hch.2 (List.cons_ne_nil _ _) x hxt

private lemma getLast?_eq_some_of_isChain_of_not_adj {α : Type*} {R : α → α → Prop}
    {S : List α} (hch : S.IsChain R) {x : α} (hx : x ∈ S) (hout : ∀ y, ¬ R x y) :
    S.getLast? = some x := by
  induction S with
  | nil => cases hx
  | cons a t ih =>
    cases t with
    | nil => simp only [List.mem_singleton] at hx; subst hx; rfl
    | cons b t' =>
      rw [List.isChain_cons_cons] at hch
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact (hout b hch.1).elim
      · simpa [List.getLast?_cons_cons] using ih hch.2 hxt

private lemma bt_exists_stem_ending_at (h : ℕ) (n : ℕ) :
    ∀ v : Fin (2 ^ (h + 1) - 1), v.1 = n →
      ∃ S : List (SystemNode (Fin (2 ^ (h + 1) - 1)) (Fin 1)),
        IsStem (binaryTreeNetwork h).systemDigraph S ∧ S.getLast? = some (.inl v) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hvn
    by_cases hn0 : n = 0
    · refine ⟨[.inr 0, .inl v], ⟨⟨List.cons_ne_nil _ _, by simp, ?_⟩, ⟨0, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
      rw [List.isChain_cons_cons]
      exact ⟨(bt_adj_inr_iff h 0 v).mpr (hvn.trans hn0), List.isChain_singleton _⟩
    · have hvpos : 0 < v.1 := by omega
      let p : Fin (2 ^ (h + 1) - 1) := ⟨(v.1 - 1) / 2, by omega⟩
      have hp1 : p.1 = (v.1 - 1) / 2 := rfl
      obtain ⟨S, hS, hSlast⟩ := ih p.1 (by omega) p rfl
      obtain ⟨u, xs, hxs_ne, _, rfl⟩ := hS.eq_inr_cons_map_inl
      have hxs_last : xs.getLast hxs_ne = p := by
        rw [← Option.some.injEq, ← List.getLast?_eq_some_getLast hxs_ne]
        obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hxs_ne
        rw [hat] at hSlast ⊢
        rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map] at hSlast
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hSlast ⊢
        simpa only [Option.map_some, Option.some.injEq, Sum.inl.injEq] using hSlast
      have hxs_ch : xs.IsChain (fun a b ↦ a.1 < b.1) := by
        have hch : (List.map Sum.inl xs).IsChain (binaryTreeNetwork h).systemDigraph.Adj :=
          (List.isChain_cons.mp hS.1.isChain).2
        rw [List.isChain_map] at hch
        exact hch.imp fun _ _ hadj ↦ bt_lt_of_adj hadj
      have hv_notMem_xs : v ∉ xs := by
        intro hvmem
        have hle := le_getLast_of_isChain_lt Fin.val hxs_ch hxs_ne v hvmem
        rw [hxs_last] at hle; omega
      have hadj_pv : (binaryTreeNetwork h).systemDigraph.Adj (.inl p) (.inl v) := by
        rw [bt_adj_inl_iff]; exact ⟨tree_parent_lt hvpos v.isLt, by omega⟩
      have hlast_app :
          ((Sum.inr u :: xs.map Sum.inl : List (SystemNode (Fin (2 ^ (h + 1) - 1)) (Fin 1))) ++
            [Sum.inl v]).getLast? = some (Sum.inl v) := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      refine ⟨(.inr u :: xs.map .inl) ++ [.inl v], ⟨?_, ⟨u, rfl⟩, ⟨v, hlast_app⟩⟩, hlast_app⟩
      refine ⟨by simp, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hS.1.nodup, List.nodup_singleton _, fun w hw w' hw' ↦ ?_⟩
        simp only [List.mem_singleton] at hw'
        subst hw'
        rcases List.mem_cons.mp hw with rfl | hwmap
        · simp
        · obtain ⟨x, hx, hxw⟩ := List.mem_map.mp hwmap
          intro heq
          exact hv_notMem_xs ((Sum.inl.inj (hxw.trans heq)) ▸ hx)
      · rw [List.isChain_append]
        refine ⟨hS.1.isChain, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hx' : x = .inl p := by
          rw [hSlast, Option.mem_def] at hx
          exact (Option.some.inj hx).symm
        exact hx' ▸ hadj_pv

/-- The first-order binary tree network of any height `h` is input-accessible: every state node
`v` is reached by a directed stem starting at the root input `0`. -/
theorem binaryTreeNetwork_isInputAccessible (h : ℕ) :
    (binaryTreeNetwork h).IsInputAccessible :=
  fun v ↦ bt_exists_stem_ending_at h v.1 v rfl

private lemma bt_not_isElemCycle (h : ℕ)
    (Q : List (SystemNode (Fin (2 ^ (h + 1) - 1)) (Fin 1))) :
    ¬ IsElemCycle (binaryTreeNetwork h).systemDigraph Q := by
  intro hQ
  obtain ⟨xs, hxs_ne, _, hxs_eq⟩ := hQ.eq_map_inl
  subst hxs_eq
  have hch_map := hQ.isChain
  rw [List.isChain_map] at hch_map
  have hch : xs.IsChain (fun a b ↦ a.1 < b.1) := hch_map.imp fun _ _ hadj ↦ bt_lt_of_adj hadj
  have hlast_adj := hQ.adj_getLast_head
  rw [List.getLast_map, List.head_map] at hlast_adj
  have hlt := bt_lt_of_adj hlast_adj
  have hle := le_getLast_of_isChain_lt Fin.val hch hxs_ne (xs.head hxs_ne) (List.head_mem hxs_ne)
  omega

private lemma bt_cycles_eq_nil {h : ℕ}
    {C : StemCycleCover (Fin (2 ^ (h + 1) - 1)) (Fin 1)}
    (hval : C.IsValidIn (binaryTreeNetwork h).systemDigraph) : C.cycles = [] := by
  by_contra hne
  obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil C.cycles hne
  exact bt_not_isElemCycle h Q (hval.2 Q hQ)

/-- For every height `1 ≤ h`, the first-order binary tree network is a Y-network: it is
input-accessible, has no elementary cycles or multiple inputs, and forces every spanning
stem-cycle cover to contain at least two distinct stems starting at the single input `0`. -/
theorem binaryTreeNetwork_isYNetwork {h : ℕ} (hh : 1 ≤ h) :
    (binaryTreeNetwork h).IsYNetwork := by
  refine ⟨binaryTreeNetwork_isInputAccessible h, fun C _ _ hval hcov ↦ ?_⟩
  have hcyc : C.cycles = [] := bt_cycles_eq_nil hval
  have hnot : ¬ C.HasStateOnlyCriticalInter := by
    rintro (⟨_, _, _, hQ, _⟩ | ⟨i, _⟩ | ⟨_, _, u₁, u₂, hne, _⟩)
    · rw [hcyc] at hQ; cases hQ
    · exact Fin.elim0 (Fin.cast (by simp [hcyc]) i)
    · exact hne (Subsingleton.elim u₁ u₂)
  refine ⟨?_, hnot⟩
  have h2 : 2 ≤ 2 ^ h := tree_two_le_pow hh
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  let l₁ : Fin (2 ^ (h + 1) - 1) := ⟨2 ^ h - 1, by omega⟩
  let l₂ : Fin (2 ^ (h + 1) - 1) := ⟨2 ^ h, by omega⟩
  have hlne : l₁ ≠ l₂ := by simp [l₁, l₂, Fin.ext_iff]; omega
  obtain ⟨P₁, hP₁, hl₁P₁⟩ := hcov l₁
  obtain ⟨P₂, hP₂, hl₂P₂⟩ := hcov l₂
  have hP₁_st : P₁ ∈ C.stems := by
    change P₁ ∈ C.stems ++ C.cycles at hP₁
    simpa [hcyc] using hP₁
  have hP₂_st : P₂ ∈ C.stems := by
    change P₂ ∈ C.stems ++ C.cycles at hP₂
    simpa [hcyc] using hP₂
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hP₁_st
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hP₂_st
  have hlast₁ : P₁.getLast? = some (.inl l₁) :=
    getLast?_eq_some_of_isChain_of_not_adj (hval.1 P₁ hP₁_st).1.isChain hl₁P₁
      (bt_not_adj_of_leaf (by simp [l₁]))
  have hlast₂ : P₂.getLast? = some (.inl l₂) :=
    getLast?_eq_some_of_isChain_of_not_adj (hval.1 P₂ hP₂_st).1.isChain hl₂P₂
      (bt_not_adj_of_leaf (by simp [l₂]))
  have hij : (⟨i, hi⟩ : Fin C.stems.length) ≠ ⟨j, hj⟩ := by
    intro heq
    have hPeq : P₁ = P₂ := by rw [← hi_eq, ← hj_eq]; exact congrArg (C.stems[·.1]) heq
    have hsome : (some (.inl l₁) : Option (SystemNode _ (Fin 1))) = some (.inl l₂) :=
      hlast₁.symm.trans (hPeq ▸ hlast₂)
    exact hlne (Sum.inl.inj (Option.some.inj hsome))
  obtain ⟨u₁, hu₁⟩ := (hval.1 P₁ hP₁_st).2.1
  obtain ⟨u₂, hu₂⟩ := (hval.1 P₂ hP₂_st).2.1
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, u₁, hij, by simpa [hi_eq] using hu₁,
    by simpa [hj_eq, Subsingleton.elim u₁ u₂] using hu₂⟩

private lemma isChain_of_forall_getElem {α : Type*} {R : α → α → Prop} (l : List α)
    (h : ∀ (i : ℕ) (hi : i + 1 < l.length), R l[i] l[i + 1]) : l.IsChain R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons]
      exact ⟨h 0 (by simp), ih fun i hi ↦ h (i + 1) (by simpa using hi)⟩

private lemma bt_chain_depth_bound {h : ℕ} (a : Fin (2 ^ (h + 1) - 1))
    (rest : List (Fin (2 ^ (h + 1) - 1)))
    (hch : (a :: rest).IsChain (fun x y ↦ 2 * (x.1 + 1) ≤ y.1 + 1)) :
    ∃ last ∈ (a :: rest), 2 ^ rest.length * (a.1 + 1) ≤ last.1 + 1 := by
  induction rest generalizing a with
  | nil => exact ⟨a, List.mem_cons_self, by simp⟩
  | cons b t ih =>
    rw [List.isChain_cons_cons] at hch
    obtain ⟨last, hmem, hle⟩ := ih b hch.2
    refine ⟨last, List.mem_cons_of_mem a hmem, ?_⟩
    calc
      2 ^ (b :: t).length * (a.1 + 1) = 2 ^ t.length * (2 * (a.1 + 1)) := by
        simp [pow_succ]; ring
      _ ≤ 2 ^ t.length * (b.1 + 1) := Nat.mul_le_mul_left _ hch.1
      _ ≤ last.1 + 1 := hle

/-- The maximum number of state nodes covered by vertex-disjoint stems and elementary cycles in the
first-order binary tree network of height `h` equals `h + 1`, achieved by a single root-to-leaf
stem along the leftmost branch. -/
theorem binaryTreeNetwork_maxDisjointCoverSize (h : ℕ) :
    (binaryTreeNetwork h).toStructuredSystem.maxDisjointCoverSize = h + 1 := by
  let net := binaryTreeNetwork h
  let sys := net.toStructuredSystem
  have hlb : h + 1 ≤ sys.maxDisjointCoverSize := by
    have hpow_le : ∀ d : ℕ, d ≤ h → 2 ^ d - 1 < 2 ^ (h + 1) - 1 := by
      intro d hd
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hlt : 2 ^ d < 2 ^ (h + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hd)
      omega
    let xs : List (Fin (2 ^ (h + 1) - 1)) :=
      List.ofFn fun d : Fin (h + 1) ↦ ⟨2 ^ d.1 - 1, hpow_le d.1 (Nat.lt_succ_iff.mp d.isLt)⟩
    have hxs_len : xs.length = h + 1 := List.length_ofFn
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hval := congrArg Fin.val hij
      simp only [xs, List.getElem_ofFn, Fin.val_mk] at hval
      have hi1 : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_two_pow
      have hj1 : 1 ≤ 2 ^ (j : ℕ) := Nat.one_le_two_pow
      have hpow_eq : 2 ^ (i : ℕ) = 2 ^ (j : ℕ) := by omega
      exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq)
    have hxs_ch : xs.IsChain (fun x y ↦ net.systemDigraph.Adj (.inl x) (.inl y)) := by
      refine isChain_of_forall_getElem xs fun i hi ↦ ?_
      rw [List.length_ofFn] at hi
      simp only [xs, List.getElem_ofFn]
      rw [bt_adj_inl_iff]
      dsimp only
      have h1i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have hpow_i : 2 ^ i < 2 ^ h := Nat.pow_lt_pow_right (by decide) (by omega)
      have hpow_s : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
      exact ⟨by omega, Or.inl (by omega)⟩
    let S : List (SystemNode (Fin (2 ^ (h + 1) - 1)) (Fin 1)) := .inr 0 :: xs.map .inl
    have hS_stem : IsStem net.systemDigraph S := by
      refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, ⟨0, rfl⟩, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨by simp, hxs_nd.map Sum.inl_injective⟩
      · rw [List.isChain_cons]
        have hch_map : (xs.map Sum.inl).IsChain net.systemDigraph.Adj :=
          (List.isChain_map Sum.inl).mpr hxs_ch
        refine ⟨fun b hb ↦ ?_, hch_map⟩
        have hxs_ne : xs ≠ [] := by intro h0; simp [h0] at hxs_len
        have hb0 : b = .inl xs[0] := by
          obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hxs_ne
          simp only [hat, List.map_cons, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hb
          simp [hb, hat]
        subst hb0
        rw [bt_adj_inr_iff]; simp [xs]
      · refine ⟨xs[h]'(by simp [hxs_len]), ?_⟩
        have hxs_ne : xs ≠ [] := by intro h0; simp [h0] at hxs_len
        have hS_last : (Sum.inr (0 : Fin 1) :: xs.map Sum.inl).getLast? =
            (xs.map Sum.inl).getLast? := by
          obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hxs_ne
          rw [hat, List.map_cons, List.getLast?_cons_cons, ← List.map_cons, ← hat]
        dsimp only [S]
        rw [hS_last, List.getLast?_map, List.getLast?_eq_some_getLast hxs_ne]
        simp [List.getLast_eq_getElem, hxs_len]
    let C : StemCycleCover (Fin (2 ^ (h + 1) - 1)) (Fin 1) := ⟨[S], []⟩
    have hcov : sys.IsDisjointCoverable xs.toFinset := by
      refine ⟨C, ⟨fun P hP ↦ ?_, fun _ hQ ↦ nomatch hQ⟩, List.pairwise_singleton _ _, fun v hv ↦ ?_⟩
      · simp only [C, List.mem_singleton] at hP; exact hP ▸ hS_stem
      · exact ⟨S, by change S ∈ C.stems ++ C.cycles; simp [C],
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, List.mem_toFinset.mp hv, rfl⟩)⟩
    have hcard := StructuredSystem.card_le_maxDisjointCoverSize hcov
    rwa [List.toFinset_card_of_nodup hxs_nd, hxs_len] at hcard
  refine le_antisymm ?_ hlb
  obtain ⟨Z, ⟨C, hval, hdisj, hcov⟩, hZcard⟩ := sys.exists_disjointCoverable_card_eq
  rw [← hZcard]
  have hcyc : C.cycles = [] := bt_cycles_eq_nil hval
  rcases hst : C.stems with _ | ⟨S, rest⟩
  · have hZempty : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨P, hP, _⟩ := hcov v hv
      change P ∈ C.stems ++ C.cycles at hP
      simp [hst, hcyc] at hP
    simp [hZempty]
  · have hrest_nil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons S' rest' =>
        have hpair : C.allPaths.Pairwise List.Disjoint := hdisj
        change (C.stems ++ C.cycles).Pairwise List.Disjoint at hpair
        simp only [hst, hcyc, List.append_nil, List.pairwise_cons] at hpair
        have hdisj_SS' : List.Disjoint S S' := hpair.1 S' List.mem_cons_self
        obtain ⟨u, hu⟩ := (hval.1 S (by simp [hst])).2.1
        obtain ⟨u', hu'⟩ := (hval.1 S' (by simp [hst])).2.1
        exact (hdisj_SS' (List.mem_of_head? hu)
          (List.mem_of_head? ((Subsingleton.elim u u') ▸ hu'))).elim
    subst hrest_nil
    obtain ⟨u, xs, hxs_ne, _, hS_eq⟩ := (hval.1 S (by simp [hst])).eq_inr_cons_map_inl
    have hxs_ch : xs.IsChain (fun x y ↦ 2 * (x.1 + 1) ≤ y.1 + 1) := by
      have hch := (hval.1 S (by simp [hst])).1.isChain
      rw [hS_eq, List.isChain_cons] at hch
      have hch2 := hch.2
      rw [List.isChain_map] at hch2
      exact hch2.imp fun _ _ hadj ↦ bt_double_succ_le_of_adj hadj
    have hxs_len : xs.length ≤ h + 1 := by
      cases xs with
      | nil => exact absurd rfl hxs_ne
      | cons a rest' =>
        obtain ⟨last, _, hpow_le⟩ := bt_chain_depth_bound a rest' hxs_ch
        have hlt : 2 ^ rest'.length < 2 ^ (h + 1) := by
          have ha1 : 1 ≤ a.1 + 1 := Nat.succ_pos _
          have h1 : 2 ^ rest'.length ≤ 2 ^ rest'.length * (a.1 + 1) :=
            Nat.le_mul_of_pos_right _ ha1
          have hlast := last.isLt
          omega
        simpa using Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
    have hZ_sub : Z ⊆ xs.toFinset := by
      intro v hv
      obtain ⟨P, hP, hvP⟩ := hcov v hv
      have hPS : P = S := by
        change P ∈ C.stems ++ C.cycles at hP
        simpa [hst, hcyc] using hP
      subst hPS
      rw [hS_eq] at hvP
      rcases List.mem_cons.mp hvP with hvinr | hvmap
      · cases hvinr
      · obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hvmap
        exact List.mem_toFinset.mpr ((Sum.inl.inj hxv) ▸ hx)
    exact (Finset.card_le_card hZ_sub).trans (xs.toFinset_card_le.trans hxs_len)

/-! ### 2. Extended Binary Tree Network and Structural Counts -/

/-- Extended binary tree network of height `h`: every internal node `i < 2 ^ h - 1` is replaced by
a second-order heterogeneous subsystem (`subsysDim = 1`, full `2 × 2` internal mask), while each
of the `2 ^ h` leaves retains homogeneous first-order dynamics (`subsysDim = 0`). Left-child
interconnection blocks select `(0, 0)` and right-child blocks select `(0, 1)`, and the root
input block acts generically on both local coordinates of node `0`. -/
def binaryTreeExtension (h : ℕ) : ExtendedNetwork (Fin (2 ^ (h + 1) - 1)) (Fin 1) where
  subsysDim i := if i.1 < 2 ^ h - 1 then 1 else 0
  isHetero i := decide (i.1 < 2 ^ h - 1)
  intraMask i _ _ := decide (i.1 < 2 ^ h - 1)
  interMask i j r c :=
    if i.1 = 2 * j.1 + 1 then decide (r.1 = 0 ∧ c.1 = 0)
    else if i.1 = 2 * j.1 + 2 then decide (r.1 = 0 ∧ c.1 = 1)
    else false
  inMask i _ _ := decide (i.1 = 0)

private lemma bt_internal_filter_card (h : ℕ) :
    (Finset.univ.filter fun i : Fin (2 ^ (h + 1) - 1) ↦ i.1 < 2 ^ h - 1).card = 2 ^ h - 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin (2 ^ (h + 1) - 1) ↦ i.1 < 2 ^ h - 1) =
      Finset.univ.image (Fin.castLE (tree_internal_le_total h)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hlt ↦ ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
    Fintype.card_fin]

/-- The extended binary tree network of height `h` has `2 ^ h - 1` higher-order subsystems. -/
theorem binaryTreeExtension_higherOrderCount (h : ℕ) :
    (binaryTreeExtension h).higherOrderCount = 2 ^ h - 1 := by
  change (Finset.univ.filter fun i : Fin (2 ^ (h + 1) - 1) ↦
    0 < (binaryTreeExtension h).subsysDim i).card = 2 ^ h - 1
  rw [← bt_internal_filter_card h]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  dsimp only [binaryTreeExtension]
  split_ifs with hlt <;> simp [hlt]

/-- For `1 ≤ h`, the maximum subsystem order of `binaryTreeExtension h` is `2`. -/
theorem binaryTreeExtension_maxOrder {h : ℕ} (hh : 1 ≤ h) :
    (binaryTreeExtension h).maxOrder = 2 := by
  have h2 : 2 ≤ 2 ^ h := tree_two_le_pow hh
  let root : Fin (2 ^ (h + 1) - 1) := ⟨0, tree_node_pos h⟩
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
  · change (binaryTreeExtension h).subsysDim i + 1 ≤ 2
    simp only [binaryTreeExtension]
    split_ifs <;> omega
  · have hroot : (binaryTreeExtension h).order root = 2 := by
      change (binaryTreeExtension h).subsysDim root + 1 = 2
      simp [binaryTreeExtension, root, show 0 < 2 ^ h - 1 by omega]
    exact hroot.symm.trans_le ((binaryTreeExtension h).order_le_maxOrder root)

/-- Every heterogeneous subsystem in `binaryTreeExtension h` has positive extra local dimension
(`0 < subsysDim i`). -/
theorem binaryTreeExtension_isHetero_imp_pos (h : ℕ) (i : Fin (2 ^ (h + 1) - 1)) :
    (binaryTreeExtension h).isHetero i = true → 0 < (binaryTreeExtension h).subsysDim i := by
  intro hi
  simp only [binaryTreeExtension, decide_eq_true_eq] at hi ⊢
  rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hi).elim)]
  exact Nat.one_pos

/-! ### 3. Structural Output Controllability of `binaryTreeExtension` -/

private def extZero (h : ℕ) (j : Fin (2 ^ (h + 1) - 1)) :
    ExtState (binaryTreeExtension h).subsysDim :=
  ⟨j, ⟨0, Nat.succ_pos _⟩⟩

private def extOne {h : ℕ} {j : Fin (2 ^ (h + 1) - 1)} (hj : j.1 < 2 ^ h - 1) :
    ExtState (binaryTreeExtension h).subsysDim :=
  ⟨j, ⟨1, by simp [binaryTreeExtension, hj]⟩⟩

private lemma extState_ext {h : ℕ} {p q : ExtState (binaryTreeExtension h).subsysDim}
    (h1 : p.1.1 = q.1.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨i₁, ⟨r₁, hr₁⟩⟩
  rcases q with ⟨i₂, ⟨r₂, hr₂⟩⟩
  dsimp only at h1 h2
  have hi : i₁ = i₂ := Fin.ext h1
  subst hi
  have hr : r₁ = r₂ := h2
  subst hr
  rfl

private lemma extState_snd_lt_two {h : ℕ} (q : ExtState (binaryTreeExtension h).subsysDim) :
    q.2.1 < 2 := by
  have := q.2.isLt
  dsimp only [binaryTreeExtension] at this
  split_ifs at this <;> omega

private lemma extState_eq_zero_of_leaf {h : ℕ} {j : Fin (2 ^ (h + 1) - 1)}
    (hj : ¬ j.1 < 2 ^ h - 1) (q : ExtState (binaryTreeExtension h).subsysDim) (hq : q.1 = j) :
    q = extZero h j := by
  rcases q with ⟨j', ⟨r, hr⟩⟩
  dsimp only at hq; subst hq
  simp only [binaryTreeExtension, ite_eq_right_iff.mpr (fun hlt ↦ (hj hlt).elim),
    Nat.zero_add] at hr
  have hr0 : r = 0 := by omega
  subst hr0; rfl

private lemma ext_internal_eq_zero {h : ℕ} {j : Fin (2 ^ (h + 1) - 1)}
    (hj : j.1 < 2 ^ h - 1) {x : ExtState (binaryTreeExtension h).subsysDim → ℂ}
    (hx0 : x (extZero h j) = 0) (hx1 : x (extOne hj) = 0)
    (r : Fin ((binaryTreeExtension h).subsysDim j + 1)) : x ⟨j, r⟩ = 0 := by
  have hr2 : r.1 < 2 := extState_snd_lt_two ⟨j, r⟩
  have hr01 : r.1 = 0 ∨ r.1 = 1 := by omega
  rcases hr01 with hr0 | hr1
  · rw [show (⟨j, r⟩ : ExtState (binaryTreeExtension h).subsysDim) = extZero h j from
      extState_ext rfl hr0]
    exact hx0
  · rw [show (⟨j, r⟩ : ExtState (binaryTreeExtension h).subsysDim) = extOne hj from
      extState_ext rfl hr1]
    exact hx1

private def btA (h : ℕ) :
    Matrix (ExtState (binaryTreeExtension h).subsysDim)
      (ExtState (binaryTreeExtension h).subsysDim) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if p.1.1 < 2 ^ h - 1 ∧ p.2.1 ≠ q.2.1 then (p.1.1 + 1 : ℝ) else 0
    else if ((binaryTreeExtension h).toStructuredSystem (binaryTreeNetwork h)).aMask p q then 1
    else 0

private def btB (h : ℕ) :
    Matrix (ExtState (binaryTreeExtension h).subsysDim) (Fin 1) ℝ :=
  Matrix.of fun p _ ↦ if p.1.1 = 0 ∧ p.2.1 = 0 then 1 else 0

private lemma bt_aMask_eq_of_eq {h : ℕ} {p q : ExtState (binaryTreeExtension h).subsysDim}
    (hpq : p.1 = q.1) :
    ((binaryTreeExtension h).toStructuredSystem (binaryTreeNetwork h)).aMask p q =
      ((binaryTreeExtension h).isHetero p.1 &&
        (binaryTreeExtension h).intraMask p.1 p.2 (hpq ▸ q.2)) := by
  change (if h0 : p.1 = q.1 then
      (binaryTreeExtension h).isHetero p.1 &&
        (binaryTreeExtension h).intraMask p.1 p.2 (h0 ▸ q.2)
    else (binaryTreeNetwork h).adj q.1 p.1 &&
      (binaryTreeExtension h).interMask p.1 q.1 p.2 q.2) = _
  split_ifs
  rfl

private lemma bt_aMask_eq_of_ne {h : ℕ} {p q : ExtState (binaryTreeExtension h).subsysDim}
    (hpq : p.1 ≠ q.1) :
    ((binaryTreeExtension h).toStructuredSystem (binaryTreeNetwork h)).aMask p q =
      ((binaryTreeNetwork h).adj q.1 p.1 &&
        (binaryTreeExtension h).interMask p.1 q.1 p.2 q.2) := by
  change (if h0 : p.1 = q.1 then
      (binaryTreeExtension h).isHetero p.1 &&
        (binaryTreeExtension h).intraMask p.1 p.2 (h0 ▸ q.2)
    else (binaryTreeNetwork h).adj q.1 p.1 &&
      (binaryTreeExtension h).interMask p.1 q.1 p.2 q.2) = _
  split_ifs with h0
  · exact (hpq h0).elim
  · rfl

private lemma btA_isRealization (h : ℕ) :
    ((binaryTreeExtension h).toStructuredSystem (binaryTreeNetwork h)).IsRealization
      (btA h) (btB h) := by
  refine ⟨fun p q hmask ↦ ?_, fun p s hmask ↦ ?_⟩
  · simp only [btA, Matrix.of_apply]
    split_ifs with hpq hlt
    · exfalso
      rw [bt_aMask_eq_of_eq hpq] at hmask
      simp only [Bool.and_eq_false_iff, binaryTreeExtension, decide_eq_false_iff_not] at hmask
      rcases hmask with hnot | hnot <;> exact hnot hlt.1
    · rfl
    · simp only [hmask, Bool.false_eq_true] at *
    · rfl
  · change ((binaryTreeNetwork h).inputAdj s p.1 &&
      (binaryTreeExtension h).inMask p.1 s p.2) = false at hmask
    simp only [binaryTreeNetwork, binaryTreeExtension, Bool.and_self,
      decide_eq_false_iff_not] at hmask
    simp [btB, hmask]

private lemma btA_apply (h : ℕ) (p q : ExtState (binaryTreeExtension h).subsysDim) :
    btA h p q =
      if p.1 = q.1 then
        if p.1.1 < 2 ^ h - 1 ∧ p.2.1 ≠ q.2.1 then (p.1.1 + 1 : ℝ) else 0
      else if q.1.1 < 2 ^ h - 1 ∧
          ((p.1.1 = 2 * q.1.1 + 1 ∧ p.2.1 = 0 ∧ q.2.1 = 0) ∨
            (p.1.1 = 2 * q.1.1 + 2 ∧ p.2.1 = 0 ∧ q.2.1 = 1)) then 1
      else 0 := by
  simp only [btA, Matrix.of_apply]
  split_ifs with hpq h1 h2 h3 h4
  · rfl
  · rfl
  · rfl
  · exfalso; apply h3
    rw [bt_aMask_eq_of_ne hpq] at h2
    simp only [Bool.and_eq_true, binaryTreeNetwork, binaryTreeExtension, decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨hq, hch⟩, hint⟩
    rcases hch with hc1 | hc2
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hc1).elim), decide_eq_true_eq] at hint
      exact ⟨hq, Or.inl ⟨hc1, hint.1, hint.2⟩⟩
    · have hne : p.1.1 ≠ 2 * q.1.1 + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun hn ↦ (hne hn).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hc2).elim), decide_eq_true_eq] at hint
      exact ⟨hq, Or.inr ⟨hc2, hint.1, hint.2⟩⟩
  · exfalso; apply h2
    rw [bt_aMask_eq_of_ne hpq]
    simp only [Bool.and_eq_true, binaryTreeNetwork, binaryTreeExtension, decide_eq_true_eq]
    rcases h4 with ⟨hq, ⟨hc1, hr0, hc0⟩ | ⟨hc2, hr0, hc1⟩⟩
    · exact ⟨⟨hq, Or.inl hc1⟩,
        by rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hc1).elim)]; exact decide_eq_true ⟨hr0, hc0⟩⟩
    · have hne : p.1.1 ≠ 2 * q.1.1 + 1 := by omega
      exact ⟨⟨hq, Or.inr hc2⟩,
        by rw [ite_eq_right_iff.mpr (fun hn ↦ (hne hn).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hc2).elim)]; exact decide_eq_true ⟨hr0, hc1⟩⟩
  · rfl

private lemma btA_map_apply (h : ℕ) (p q : ExtState (binaryTreeExtension h).subsysDim) :
    (btA h).map (algebraMap ℝ ℂ) p q =
      if p.1 = q.1 then
        if p.1.1 < 2 ^ h - 1 ∧ p.2.1 ≠ q.2.1 then (p.1.1 + 1 : ℂ) else 0
      else if q.1.1 < 2 ^ h - 1 ∧
          ((p.1.1 = 2 * q.1.1 + 1 ∧ p.2.1 = 0 ∧ q.2.1 = 0) ∨
            (p.1.1 = 2 * q.1.1 + 2 ∧ p.2.1 = 0 ∧ q.2.1 = 1)) then 1
      else 0 := by
  rw [Matrix.map_apply, btA_apply]
  split_ifs <;> simp

private lemma btA_map_col_leaf_eq_zero {h : ℕ}
    {q p : ExtState (binaryTreeExtension h).subsysDim} (hp : ¬ p.1.1 < 2 ^ h - 1) :
    (btA h).map (algebraMap ℝ ℂ) q p = 0 := by
  rw [btA_map_apply]
  split_ifs with hqp h1 h2
  · exact (hp (hqp ▸ h1.1)).elim
  · rfl
  · exact (hp h2.1).elim
  · rfl

private lemma pencil_mulVec_leaf {h : ℕ} (μ : ℂ)
    (x : ExtState (binaryTreeExtension h).subsysDim → ℂ)
    {j : Fin (2 ^ (h + 1) - 1)} (hj : ¬ j.1 < 2 ^ h - 1) :
    ((μ • (1 : Matrix _ _ ℂ) - ((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ x) (extZero h j) =
      μ * x (extZero h j) := by
  have htr : (((btA h).map (algebraMap ℝ ℂ)).transpose *ᵥ x) (extZero h j) = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [btA_map_col_leaf_eq_zero hj, zero_mul]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, htr, sub_zero]

private lemma pencil_mulVec_internal_zero {h : ℕ} (μ : ℂ)
    (x : ExtState (binaryTreeExtension h).subsysDim → ℂ)
    {j : Fin (2 ^ (h + 1) - 1)} (hj : j.1 < 2 ^ h - 1) :
    ((μ • (1 : Matrix _ _ ℂ) - ((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ x) (extZero h j) =
      μ * x (extZero h j) - (j.1 + 1 : ℂ) * x (extOne hj) -
        x (extZero h ⟨2 * j.1 + 1, by have := tree_child_lt hj; omega⟩) := by
  let q₁ : ExtState (binaryTreeExtension h).subsysDim := extOne hj
  let q₂ : ExtState (binaryTreeExtension h).subsysDim :=
    extZero h ⟨2 * j.1 + 1, by have := tree_child_lt hj; omega⟩
  have hqne : q₂ ≠ q₁ := by
    intro heq
    have hfst := congrArg (fun p : ExtState _ ↦ p.1.1) heq
    simp only [q₁, q₂, extZero, extOne] at hfst
    omega
  have htr : (((btA h).map (algebraMap ℝ ℂ)).transpose *ᵥ x) (extZero h j) =
      (j.1 + 1 : ℂ) * x q₁ + x q₂ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁), Finset.sum_eq_single q₂ _
      (fun hm ↦ (hm (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ _⟩)).elim)]
    · have ha1 : (btA h).map (algebraMap ℝ ℂ) q₁ (extZero h j) = (j.1 + 1 : ℂ) := by
        have h1 : q₁.1 = (extZero h j).1 := rfl
        have hcond : q₁.1.1 < 2 ^ h - 1 ∧ q₁.2.1 ≠ (extZero h j).2.1 :=
          ⟨hj, by simp [q₁, extOne, extZero]⟩
        rw [btA_map_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)]
        rfl
      have ha2 : (btA h).map (algebraMap ℝ ℂ) q₂ (extZero h j) = 1 := by
        have hne : q₂.1 ≠ (extZero h j).1 := by
          intro hq; have := congrArg Fin.val hq; simp [q₂, extZero] at this; omega
        have hcond : (extZero h j).1.1 < 2 ^ h - 1 ∧
            ((q₂.1.1 = 2 * (extZero h j).1.1 + 1 ∧ q₂.2.1 = 0 ∧ (extZero h j).2.1 = 0) ∨
              (q₂.1.1 = 2 * (extZero h j).1.1 + 2 ∧ q₂.2.1 = 0 ∧ (extZero h j).2.1 = 1)) :=
          ⟨hj, Or.inl ⟨by simp [q₂, extZero], rfl, rfl⟩⟩
        rw [btA_map_apply, ite_eq_right_iff.mpr (fun hq ↦ (hne hq).elim),
          ite_eq_left_iff.mpr (fun hc ↦ (hc hcond).elim)]
      rw [ha1, ha2, one_mul]
    · intro q hq1 hq2
      have hne1 : q ≠ q₁ := (Finset.mem_erase.mp hq1).1
      have ha0 : (btA h).map (algebraMap ℝ ℂ) q (extZero h j) = 0 := by
        rw [btA_map_apply]
        split_ifs with hqj hdiag hchild <;> try rfl
        · exfalso; apply hne1
          have h2 := extState_snd_lt_two q
          have hr1 : q.2.1 = 1 := by simp only [extZero] at hdiag; omega
          exact extState_ext (congrArg Fin.val hqj) hr1
        · exfalso; apply hq2
          rcases hchild with ⟨_, ⟨hc1, hr0, _⟩ | ⟨_, _, h1⟩⟩
          · exact extState_ext hc1 hr0
          · simp [extZero] at h1
      rw [ha0, zero_mul]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, htr]
  ring

private lemma pencil_mulVec_internal_one {h : ℕ} (μ : ℂ)
    (x : ExtState (binaryTreeExtension h).subsysDim → ℂ)
    {j : Fin (2 ^ (h + 1) - 1)} (hj : j.1 < 2 ^ h - 1) :
    ((μ • (1 : Matrix _ _ ℂ) - ((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ x) (extOne hj) =
      μ * x (extOne hj) - (j.1 + 1 : ℂ) * x (extZero h j) -
        x (extZero h ⟨2 * j.1 + 2, tree_child_lt hj⟩) := by
  let q₁ : ExtState (binaryTreeExtension h).subsysDim := extZero h j
  let q₂ : ExtState (binaryTreeExtension h).subsysDim := extZero h ⟨2 * j.1 + 2, tree_child_lt hj⟩
  have hqne : q₂ ≠ q₁ := by
    intro heq
    have hfst := congrArg (fun p : ExtState _ ↦ p.1.1) heq
    simp only [q₁, q₂, extZero] at hfst
    omega
  have htr : (((btA h).map (algebraMap ℝ ℂ)).transpose *ᵥ x) (extOne hj) =
      (j.1 + 1 : ℂ) * x q₁ + x q₂ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁), Finset.sum_eq_single q₂ _
      (fun hm ↦ (hm (Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ _⟩)).elim)]
    · have ha1 : (btA h).map (algebraMap ℝ ℂ) q₁ (extOne hj) = (j.1 + 1 : ℂ) := by
        have h1 : q₁.1 = (extOne hj).1 := rfl
        have hcond : q₁.1.1 < 2 ^ h - 1 ∧ q₁.2.1 ≠ (extOne hj).2.1 :=
          ⟨hj, by simp [q₁, extZero, extOne]⟩
        rw [btA_map_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)]
        rfl
      have ha2 : (btA h).map (algebraMap ℝ ℂ) q₂ (extOne hj) = 1 := by
        have hne : q₂.1 ≠ (extOne hj).1 := by
          intro hq; have := congrArg Fin.val hq; simp [q₂, extZero, extOne] at this; omega
        have hcond : (extOne hj).1.1 < 2 ^ h - 1 ∧
            ((q₂.1.1 = 2 * (extOne hj).1.1 + 1 ∧ q₂.2.1 = 0 ∧ (extOne hj).2.1 = 0) ∨
              (q₂.1.1 = 2 * (extOne hj).1.1 + 2 ∧ q₂.2.1 = 0 ∧ (extOne hj).2.1 = 1)) :=
          ⟨hj, Or.inr ⟨by simp [q₂, extZero, extOne], rfl, rfl⟩⟩
        rw [btA_map_apply, ite_eq_right_iff.mpr (fun hq ↦ (hne hq).elim),
          ite_eq_left_iff.mpr (fun hc ↦ (hc hcond).elim)]
      rw [ha1, ha2, one_mul]
    · intro q hq1 hq2
      have hne1 : q ≠ q₁ := (Finset.mem_erase.mp hq1).1
      have ha0 : (btA h).map (algebraMap ℝ ℂ) q (extOne hj) = 0 := by
        rw [btA_map_apply]
        split_ifs with hqj hdiag hchild <;> try rfl
        · exfalso; apply hne1
          have h2 := extState_snd_lt_two q
          have hr0 : q.2.1 = 0 := by simp only [extOne] at hdiag; omega
          exact extState_ext (congrArg Fin.val hqj) hr0
        · exfalso; apply hq2
          rcases hchild with ⟨_, ⟨_, _, h0⟩ | ⟨hc2, hr0, _⟩⟩
          · simp [extOne] at h0
          · exact extState_ext hc2 hr0
      rw [ha0, zero_mul]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, htr]
  ring

private lemma complex_two_by_two_elim {μ a x₀ x₁ y₀ y₁ : ℂ}
    (h0 : μ * x₀ - a * x₁ = y₀) (h1 : μ * x₁ - a * x₀ = y₁) :
    (μ ^ 2 - a ^ 2) * x₀ = μ * y₀ + a * y₁ ∧ (μ ^ 2 - a ^ 2) * x₁ = μ * y₁ + a * y₀ :=
  ⟨by linear_combination μ * h0 + a * h1, by linear_combination μ * h1 + a * h0⟩

private lemma complex_sq_eq_iff_val_eq (a b : ℕ) :
    ((a + 1 : ℂ) ^ 2 = (b + 1 : ℂ) ^ 2) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hfac : ((a + 1 + (b + 1) : ℕ) : ℂ) * ((a : ℂ) - (b : ℂ)) = 0 := by
    push_cast; linear_combination h
  rcases mul_eq_zero.mp hfac with hsum | hdiff
  · exfalso; rw [Nat.cast_eq_zero] at hsum; omega
  · exact Nat.cast_injective (sub_eq_zero.mp hdiff)

private lemma bt_zero_pencil_sq_zero_imp (h : ℕ)
    {u : ExtState (binaryTreeExtension h).subsysDim → ℂ}
    (hsq : (-((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ
        ((-((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ u) = 0) :
    (-((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ u = 0 := by
  let Aℂ := (btA h).map (algebraMap ℝ ℂ)
  let w := ((0 : ℂ) • (1 : Matrix _ _ ℂ) - Aℂ.transpose) *ᵥ u
  have hw : ((0 : ℂ) • (1 : Matrix _ _ ℂ) - ((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ w =
      0 := by
    dsimp only [w, Aℂ]
    rw [zero_smul, zero_sub]
    exact hsq
  have hdown : ∀ k : ℕ, ∀ j : Fin (2 ^ (h + 1) - 1),
      2 ^ (h + 1) - 1 - j.1 = k → ∀ r, w ⟨j, r⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hk r
      by_cases hj : j.1 < 2 ^ h - 1
      · let c₀ : Fin (2 ^ (h + 1) - 1) := ⟨2 * j.1 + 1, by have := tree_child_lt hj; omega⟩
        let c₁ : Fin (2 ^ (h + 1) - 1) := ⟨2 * j.1 + 2, tree_child_lt hj⟩
        have hchild0 : w (extZero h c₀) = 0 :=
          ih (2 ^ (h + 1) - 1 - c₀.1) (by simp [c₀]; omega) c₀ rfl _
        have hchild1 : w (extZero h c₁) = 0 :=
          ih (2 ^ (h + 1) - 1 - c₁.1) (by simp [c₁]; omega) c₁ rfl _
        have h0 := congrFun hw (extZero h j)
        have h1 := congrFun hw (extOne hj)
        rw [pencil_mulVec_internal_zero 0 w hj] at h0
        rw [pencil_mulVec_internal_one 0 w hj] at h1
        change 0 * w (extZero h j) - (j.1 + 1 : ℂ) * w (extOne hj) - w (extZero h c₀) = 0 at h0
        change 0 * w (extOne hj) - (j.1 + 1 : ℂ) * w (extZero h j) - w (extZero h c₁) = 0 at h1
        simp only [zero_mul, zero_sub, hchild0, hchild1, sub_zero, neg_eq_zero,
          mul_eq_zero] at h0 h1
        have hμne : (j.1 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j.1
        exact ext_internal_eq_zero hj (h1.resolve_left hμne) (h0.resolve_left hμne) r
      · have hleaf : w (extZero h j) = 0 := by
          dsimp only [w, Aℂ]
          rw [pencil_mulVec_leaf 0 u hj, zero_mul]
        rw [extState_eq_zero_of_leaf hj ⟨j, r⟩ rfl]; exact hleaf
  ext ⟨j, r⟩
  have hres := hdown (2 ^ (h + 1) - 1 - j.1) j rfl r
  dsimp only [w, Aℂ] at hres
  rwa [zero_smul, zero_sub] at hres

private lemma bt_nonzero_pencil_sq_zero_imp (h : ℕ) {μ : ℂ} (hμ : μ ≠ 0)
    {u : ExtState (binaryTreeExtension h).subsysDim → ℂ}
    (hsq : (μ • (1 : Matrix _ _ ℂ) - ((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ
        ((μ • (1 : Matrix _ _ ℂ) - ((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ u) = 0) :
    (μ • (1 : Matrix _ _ ℂ) - ((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ u = 0 := by
  let Aℂ := (btA h).map (algebraMap ℝ ℂ)
  let M := μ • (1 : Matrix _ _ ℂ) - Aℂ.transpose
  let w := M *ᵥ u
  have hw : M *ᵥ w = 0 := hsq
  have hdown : ∀ k : ℕ, ∀ j : Fin (2 ^ (h + 1) - 1),
      2 ^ (h + 1) - 1 - j.1 = k →
      (∀ r, w ⟨j, r⟩ = 0) ∧
        ((∀ j' : Fin (2 ^ (h + 1) - 1), j'.1 < 2 ^ h - 1 → j.1 ≤ j'.1 →
          μ ^ 2 ≠ (j'.1 + 1 : ℂ) ^ 2) → ∀ r, u ⟨j, r⟩ = 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hk
      by_cases hj : j.1 < 2 ^ h - 1
      · let c₀ : Fin (2 ^ (h + 1) - 1) := ⟨2 * j.1 + 1, by have := tree_child_lt hj; omega⟩
        let c₁ : Fin (2 ^ (h + 1) - 1) := ⟨2 * j.1 + 2, tree_child_lt hj⟩
        have ih0 := ih (2 ^ (h + 1) - 1 - c₀.1) (by simp [c₀]; omega) c₀ rfl
        have ih1 := ih (2 ^ (h + 1) - 1 - c₁.1) (by simp [c₁]; omega) c₁ rfl
        have hwc0 : w (extZero h c₀) = 0 := ih0.1 _
        have hwc1 : w (extZero h c₁) = 0 := ih1.1 _
        have hw0 := congrFun hw (extZero h j)
        have hw1 := congrFun hw (extOne hj)
        rw [pencil_mulVec_internal_zero μ w hj] at hw0
        rw [pencil_mulVec_internal_one μ w hj] at hw1
        change μ * w (extZero h j) - (j.1 + 1 : ℂ) * w (extOne hj) - w (extZero h c₀) = 0 at hw0
        change μ * w (extOne hj) - (j.1 + 1 : ℂ) * w (extZero h j) - w (extZero h c₁) = 0 at hw1
        rw [hwc0, sub_zero] at hw0
        rw [hwc1, sub_zero] at hw1
        have hu0_eq : μ * u (extZero h j) - (j.1 + 1 : ℂ) * u (extOne hj) - u (extZero h c₀) =
            w (extZero h j) := (pencil_mulVec_internal_zero μ u hj).symm
        have hu1_eq : μ * u (extOne hj) - (j.1 + 1 : ℂ) * u (extZero h j) - u (extZero h c₁) =
            w (extOne hj) := (pencil_mulVec_internal_one μ u hj).symm
        by_cases hres : μ ^ 2 = (j.1 + 1 : ℂ) ^ 2
        · have hc_cond : ∀ (c : Fin (2 ^ (h + 1) - 1)), j.1 < c.1 →
              ∀ j' : Fin (2 ^ (h + 1) - 1), j'.1 < 2 ^ h - 1 → c.1 ≤ j'.1 →
                μ ^ 2 ≠ (j'.1 + 1 : ℂ) ^ 2 := by
            intro c hjc j' _ hcj' heq
            have := (complex_sq_eq_iff_val_eq j'.1 j.1).mp (heq.symm.trans hres)
            omega
          have huc0 : u (extZero h c₀) = 0 := ih0.2 (hc_cond c₀ (by simp [c₀]; omega)) _
          have huc1 : u (extZero h c₁) = 0 := ih1.2 (hc_cond c₁ (by simp [c₁]; omega)) _
          rw [huc0, sub_zero] at hu0_eq
          rw [huc1, sub_zero] at hu1_eq
          have hw_eq : w (extZero h j) = 0 ∧ w (extOne hj) = 0 := by
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hres with hμ_eq | hμ_eq
            · have hsum : w (extZero h j) + w (extOne hj) = 0 := by
                rw [← hu0_eq, ← hu1_eq, hμ_eq]; ring
              have h2μ : 2 * μ * w (extZero h j) = 0 := by
                rw [hμ_eq] at hw0 ⊢
                linear_combination hw0 + (j.1 + 1 : ℂ) * hsum
              have h0 : w (extZero h j) = 0 :=
                (mul_eq_zero.mp h2μ).resolve_left (mul_ne_zero two_ne_zero hμ)
              exact ⟨h0, by linear_combination hsum - h0⟩
            · have hdiff : w (extZero h j) - w (extOne hj) = 0 := by
                rw [← hu0_eq, ← hu1_eq, hμ_eq]; ring
              have h2μ : 2 * μ * w (extZero h j) = 0 := by
                rw [hμ_eq] at hw0 ⊢
                linear_combination hw0 - (j.1 + 1 : ℂ) * hdiff
              have h0 : w (extZero h j) = 0 :=
                (mul_eq_zero.mp h2μ).resolve_left (mul_ne_zero two_ne_zero hμ)
              exact ⟨h0, by linear_combination h0 - hdiff⟩
          exact ⟨ext_internal_eq_zero hj hw_eq.1 hw_eq.2, fun hfor ↦ (hfor j hj le_rfl hres).elim⟩
        · have hne_sub : μ ^ 2 - (j.1 + 1 : ℂ) ^ 2 ≠ 0 := sub_ne_zero.mpr hres
          obtain ⟨hw0', hw1'⟩ := complex_two_by_two_elim hw0 hw1
          simp only [mul_zero, add_zero, mul_eq_zero, hne_sub, false_or] at hw0' hw1'
          refine ⟨ext_internal_eq_zero hj hw0' hw1', fun hfor ↦ ?_⟩
          have huc0 : u (extZero h c₀) = 0 :=
            ih0.2 (fun j' hj' hle ↦ hfor j' hj' (by simp [c₀] at hle; omega)) _
          have huc1 : u (extZero h c₁) = 0 :=
            ih1.2 (fun j' hj' hle ↦ hfor j' hj' (by simp [c₁] at hle; omega)) _
          rw [huc0, sub_zero, hw0'] at hu0_eq
          rw [huc1, sub_zero, hw1'] at hu1_eq
          obtain ⟨hu0', hu1'⟩ := complex_two_by_two_elim hu0_eq hu1_eq
          simp only [mul_zero, add_zero, mul_eq_zero, hne_sub, false_or] at hu0' hu1'
          exact ext_internal_eq_zero hj hu0' hu1'
      · have hw_leaf : w (extZero h j) = μ * u (extZero h j) := pencil_mulVec_leaf μ u hj
        have hww : μ * w (extZero h j) = 0 := by
          have := congrFun hw (extZero h j); rwa [pencil_mulVec_leaf μ w hj] at this
        have hw0 : w (extZero h j) = 0 := (mul_eq_zero.mp hww).resolve_left hμ
        have hu0 : u (extZero h j) = 0 :=
          (mul_eq_zero.mp (hw0 ▸ hw_leaf).symm).resolve_left hμ
        exact ⟨fun r ↦ (extState_eq_zero_of_leaf hj ⟨j, r⟩ rfl) ▸ hw0,
          fun _ r ↦ (extState_eq_zero_of_leaf hj ⟨j, r⟩ rfl) ▸ hu0⟩
  ext ⟨j, r⟩
  exact (hdown (2 ^ (h + 1) - 1 - j.1) j rfl).1 r

private lemma bt_nontrivialJordan_eq_bot (h : ℕ) :
    nontrivialJordanEigenvectorSubspace ((btA h).map (algebraMap ℝ ℂ)) = ⊥ := by
  rw [nontrivialJordanEigenvectorSubspace_def, iSup_eq_bot]
  intro μ
  rw [eq_bot_iff]
  rintro _ ⟨hx_ker, u, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx_ker ⊢
  rw [Submodule.mem_bot]
  by_cases hμ : μ = 0
  · subst hμ
    simpa only [zero_smul, zero_sub] using
      bt_zero_pencil_sq_zero_imp h (by simpa only [zero_smul, zero_sub] using hx_ker)
  · exact bt_nonzero_pencil_sq_zero_imp h hμ hx_ker

private lemma bt_extState_card (h : ℕ) :
    Fintype.card (ExtState (binaryTreeExtension h).subsysDim) = 2 * (2 ^ h - 1) + 2 ^ h := by
  classical
  rw [Fintype.card_sigma,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 ^ (h + 1) - 1) ↦
      i.1 < 2 ^ h - 1)]
  have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (h + 1) - 1) ↦ i.1 < 2 ^ h - 1),
      (Fintype.card (Fin ((binaryTreeExtension h).subsysDim i + 1))) = 2 * (2 ^ h - 1) := by
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (h + 1) - 1) ↦ i.1 < 2 ^ h - 1),
        Fintype.card (Fin ((binaryTreeExtension h).subsysDim i + 1)) = 2 := fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2, binaryTreeExtension]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
      bt_internal_filter_card]
  have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (h + 1) - 1) ↦ ¬ i.1 < 2 ^ h - 1),
      (Fintype.card (Fin ((binaryTreeExtension h).subsysDim i + 1))) = 2 ^ h := by
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (h + 1) - 1) ↦ ¬ i.1 < 2 ^ h - 1),
        Fintype.card (Fin ((binaryTreeExtension h).subsysDim i + 1)) = 1 := fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2, binaryTreeExtension]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
    have htot := Finset.card_filter_add_card_filter_not
      (fun i : Fin (2 ^ (h + 1) - 1) ↦ i.1 < 2 ^ h - 1) (s := Finset.univ)
    rw [bt_internal_filter_card, Finset.card_univ, Fintype.card_fin] at htot
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega
  rw [hsum1, hsum2]

private lemma bt_zero_isUncontrollable {h : ℕ} (hh : 1 ≤ h) :
    IsUncontrollableEigenvalue ((btA h).map (algebraMap ℝ ℂ)) ((btB h).map (algebraMap ℝ ℂ)) 0 := by
  let Aℂ := (btA h).map (algebraMap ℝ ℂ)
  let Bℂ := (btB h).map (algebraMap ℝ ℂ)
  let M : Matrix (ExtState (binaryTreeExtension h).subsysDim)
      (ExtState (binaryTreeExtension h).subsysDim ⊕ Fin 1) ℂ :=
    Matrix.fromCols ((0 : ℂ) • (1 : Matrix _ _ ℂ) - Aℂ) Bℂ
  let g : (Fin (2 ^ h - 1) × Fin 2) ⊕ Fin 1 →
      ExtState (binaryTreeExtension h).subsysDim ⊕ Fin 1
    | .inl (j, r) => .inl ⟨⟨j.1, lt_of_lt_of_le j.isLt (tree_internal_le_total h)⟩,
        ⟨r.1, by
          have hr : r.1 < 2 := r.isLt
          dsimp only [binaryTreeExtension]
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn j.isLt).elim)]
          exact hr⟩⟩
    | .inr s => .inr s
  have hrange_le : LinearMap.range M.mulVecLin ≤ Submodule.span ℂ (Set.range (M.col ∘ g)) := by
    rintro _ ⟨x, rfl⟩
    have hmul :
        M *ᵥ x = ∑ c : ExtState (binaryTreeExtension h).subsysDim ⊕ Fin 1, x c • M.col c := by
      ext p
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, mul_comm]
    rw [Matrix.mulVecLin_apply, hmul]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    cases c with
    | inl q =>
      by_cases hq : q.1.1 < 2 ^ h - 1
      · have hr2 : q.2.1 < 2 := extState_snd_lt_two q
        have hgq : g (.inl (⟨q.1.1, hq⟩, ⟨q.2.1, hr2⟩)) = .inl q :=
          congrArg Sum.inl (extState_ext rfl rfl)
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨.inl (⟨q.1.1, hq⟩, ⟨q.2.1, hr2⟩), congrArg M.col hgq⟩)
      · have hcol0 : M.col (.inl q) = 0 := by
          ext p
          dsimp only [M, Aℂ]
          rw [Matrix.col_apply, Matrix.fromCols_apply_inl, Matrix.sub_apply, zero_smul,
            Matrix.zero_apply, zero_sub, btA_map_col_leaf_eq_zero hq, neg_zero, Pi.zero_apply]
        rw [hcol0, smul_zero]; exact Submodule.zero_mem _
    | inr s => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr s, rfl⟩)
  have hrank_le : M.rank ≤ 2 * (2 ^ h - 1) + 1 := by
    change Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ _
    refine (Submodule.finrank_mono hrange_le).trans ?_
    refine (finrank_range_le_card (M.col ∘ g)).trans ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [mul_comm]
  have h2 : 2 ≤ 2 ^ h := tree_two_le_pow hh
  have hcard := bt_extState_card h
  rw [isUncontrollableEigenvalue_def]
  change M.rank < Fintype.card (ExtState (binaryTreeExtension h).subsysDim)
  calc
    M.rank ≤ 2 * (2 ^ h - 1) + 1 := hrank_le
    _ < 2 * (2 ^ h - 1) + 2 ^ h := by omega
    _ = Fintype.card (ExtState (binaryTreeExtension h).subsysDim) := hcard.symm

private def isTreeAnc : ℕ → ℕ → Prop
  | a, 0 => a = 0
  | a, b + 1 => a = b + 1 ∨ isTreeAnc a (b / 2)

private lemma isTreeAnc_self (a : ℕ) : isTreeAnc a a := by
  cases a <;> simp [isTreeAnc]

private lemma isTreeAnc_zero (b : ℕ) : isTreeAnc 0 b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp [isTreeAnc]
    | succ b' => rw [isTreeAnc]; exact Or.inr (ih (b' / 2) (by omega))

private lemma isTreeAnc_le {a b : ℕ} (h : isTreeAnc a b) : a ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp only [isTreeAnc] at h; omega
    | succ b' =>
      rw [isTreeAnc] at h
      rcases h with rfl | h'
      · exact le_rfl
      · exact le_trans (ih (b' / 2) (by omega) h') (by omega)

private lemma isTreeAnc_pair_comparable {x y b : ℕ}
    (hx : isTreeAnc x b) (hy : isTreeAnc y b) (hxy : x ≤ y) : isTreeAnc x y := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp only [isTreeAnc] at hx hy; subst hx; subst hy; exact isTreeAnc_self 0
    | succ b' =>
      rw [isTreeAnc] at hx hy
      rcases hy with rfl | hy'
      · rw [isTreeAnc]; exact hx
      · have hy_le : y ≤ b' / 2 := isTreeAnc_le hy'
        have hx_ne : x ≠ b' + 1 := by omega
        rcases hx with rfl | hx'
        · exact (hx_ne rfl).elim
        · exact ih (b' / 2) (by omega) hx' hy'

private lemma not_both_children_isTreeAnc {k b : ℕ}
    (h1 : isTreeAnc (2 * k + 1) b) (h2 : isTreeAnc (2 * k + 2) b) : False := by
  have hcomp := isTreeAnc_pair_comparable h1 h2 (by omega)
  simp only [isTreeAnc] at hcomp
  rcases hcomp with heq | h'
  · omega
  · have hle := isTreeAnc_le h'
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv] at hle; omega

private lemma isTreeAnc_child_of_lt {k b : ℕ} (hanc : isTreeAnc k b) (hlt : k < b) :
    isTreeAnc (2 * k + 1) b ∨ isTreeAnc (2 * k + 2) b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => omega
    | succ b' =>
      rw [isTreeAnc] at hanc
      have hk_ne : k ≠ b' + 1 := by omega
      have hanc' : isTreeAnc k (b' / 2) := hanc.resolve_left hk_ne
      by_cases hpar : k = b' / 2
      · by_cases hev : b' % 2 = 0
        · left; rw [show b' + 1 = 2 * k + 1 by omega]; exact isTreeAnc_self _
        · right; rw [show b' + 1 = 2 * k + 2 by omega]; exact isTreeAnc_self _
      · have hle : k ≤ b' / 2 := isTreeAnc_le hanc'
        rcases ih (b' / 2) (by omega) hanc' (by omega) with hl | hr
        · left; rw [isTreeAnc]; exact Or.inr hl
        · right; rw [isTreeAnc]; exact Or.inr hr

private lemma isTreeAnc_of_child {c k b : ℕ} (hc : c = 2 * k + 1 ∨ c = 2 * k + 2)
    (hanc : isTreeAnc c b) : isTreeAnc k b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp only [isTreeAnc] at hanc; omega
    | succ b' =>
      rw [isTreeAnc] at hanc ⊢
      rcases hanc with rfl | h'
      · have hdiv : b' / 2 = k := by omega
        exact Or.inr (hdiv ▸ isTreeAnc_self k)
      · exact Or.inr (ih (b' / 2) (by omega) h')

private lemma bt_nonzero_isControllable (h : ℕ) {μ : ℂ} (hμ : μ ≠ 0) :
    ¬ IsUncontrollableEigenvalue ((btA h).map (algebraMap ℝ ℂ))
        ((btB h).map (algebraMap ℝ ℂ)) μ := by
  intro hunc
  obtain ⟨v, hv0, hvA, hvB⟩ :=
    (isUncontrollableEigenvalue_iff_exists_left_eigenvector _ _ μ).mp hunc
  have hMv : (μ • (1 : Matrix _ _ ℂ) - ((btA h).map (algebraMap ℝ ℂ)).transpose) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hvA, sub_self]
  have hv_leaf : ∀ j : Fin (2 ^ (h + 1) - 1), ¬ j.1 < 2 ^ h - 1 → ∀ r, v ⟨j, r⟩ = 0 := by
    intro j hj r
    have h0 := congrFun hMv (extZero h j)
    rw [pencil_mulVec_leaf μ v hj, Pi.zero_apply] at h0
    exact (extState_eq_zero_of_leaf hj ⟨j, r⟩ rfl) ▸ (mul_eq_zero.mp h0).resolve_left hμ
  let S : Finset (Fin (2 ^ (h + 1) - 1)) := Finset.univ.filter fun j ↦ ∃ r, v ⟨j, r⟩ ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hsemp
    apply hv0; ext ⟨j, r⟩
    by_contra hvr
    exact hsemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hvr⟩⟩
  let jmax : Fin (2 ^ (h + 1) - 1) := S.max' hS_ne
  have hjmax_mem : jmax ∈ S := Finset.max'_mem S hS_ne
  have hjmax_gt : ∀ k : Fin (2 ^ (h + 1) - 1), jmax.1 < k.1 → ∀ r, v ⟨k, r⟩ = 0 := by
    intro k hk r; by_contra hvk
    exact absurd hk (not_lt.mpr
      (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hvk⟩)))
  have hjmax_int : jmax.1 < 2 ^ h - 1 := by
    by_contra hn
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hjmax_mem).2
    exact hr (hv_leaf jmax hn r)
  have hvc0_jm : v (extZero h ⟨2 * jmax.1 + 1, by have := tree_child_lt hjmax_int; omega⟩) = 0 :=
    hjmax_gt _ (by simp; omega) _
  have hvc1_jm : v (extZero h ⟨2 * jmax.1 + 2, tree_child_lt hjmax_int⟩) = 0 :=
    hjmax_gt _ (by simp; omega) _
  have hjmax_eq0 := congrFun hMv (extZero h jmax)
  have hjmax_eq1 := congrFun hMv (extOne hjmax_int)
  rw [pencil_mulVec_internal_zero μ v hjmax_int, Pi.zero_apply, hvc0_jm, sub_zero] at hjmax_eq0
  rw [pencil_mulVec_internal_one μ v hjmax_int, Pi.zero_apply, hvc1_jm, sub_zero] at hjmax_eq1
  have hres : μ ^ 2 = (jmax.1 + 1 : ℂ) ^ 2 := by
    by_contra hne
    obtain ⟨h0, h1⟩ := complex_two_by_two_elim hjmax_eq0 hjmax_eq1
    have hsub : μ ^ 2 - (jmax.1 + 1 : ℂ) ^ 2 ≠ 0 := sub_ne_zero.mpr hne
    simp only [mul_zero, add_zero, mul_eq_zero, hsub, false_or] at h0 h1
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hjmax_mem).2
    exact hr (ext_internal_eq_zero hjmax_int h0 h1 r)
  have hjmax_v0 : v (extZero h jmax) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hjmax_eq0
    have hμj : (jmax.1 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero jmax.1
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hjmax_mem).2
    exact hr (ext_internal_eq_zero hjmax_int h0 (hjmax_eq0.resolve_left hμj) r)
  have hnon_anc : ∀ d : ℕ, ∀ k : Fin (2 ^ (h + 1) - 1),
      2 ^ (h + 1) - 1 - k.1 = d → ¬ isTreeAnc k.1 jmax.1 → ∀ r, v ⟨k, r⟩ = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk hno r
      by_cases hgt : jmax.1 < k.1
      · exact hjmax_gt k hgt r
      · have hne : k.1 ≠ jmax.1 := fun hjk ↦ hno (hjk ▸ isTreeAnc_self k.1)
        have hk_lt : k.1 < jmax.1 := by omega
        have hk_int : k.1 < 2 ^ h - 1 := lt_trans hk_lt hjmax_int
        have hvc0 : v (extZero h ⟨2 * k.1 + 1, by have := tree_child_lt hk_int; omega⟩) = 0 :=
          ih (2 ^ (h + 1) - 1 - (2 * k.1 + 1)) (by omega) _ rfl
            (fun hc ↦ hno (isTreeAnc_of_child (Or.inl rfl) hc)) _
        have hvc1 : v (extZero h ⟨2 * k.1 + 2, tree_child_lt hk_int⟩) = 0 :=
          ih (2 ^ (h + 1) - 1 - (2 * k.1 + 2)) (by omega) _ rfl
            (fun hc ↦ hno (isTreeAnc_of_child (Or.inr rfl) hc)) _
        have heq0 := congrFun hMv (extZero h k)
        have heq1 := congrFun hMv (extOne hk_int)
        rw [pencil_mulVec_internal_zero μ v hk_int, Pi.zero_apply, hvc0, sub_zero] at heq0
        rw [pencil_mulVec_internal_one μ v hk_int, Pi.zero_apply, hvc1, sub_zero] at heq1
        have hres_ne : μ ^ 2 ≠ (k.1 + 1 : ℂ) ^ 2 := fun hkeq ↦ by
          have := (complex_sq_eq_iff_val_eq k.1 jmax.1).mp (hkeq.symm.trans hres)
          omega
        obtain ⟨h0, h1⟩ := complex_two_by_two_elim heq0 heq1
        have hsub : μ ^ 2 - (k.1 + 1 : ℂ) ^ 2 ≠ 0 := sub_ne_zero.mpr hres_ne
        simp only [mul_zero, add_zero, mul_eq_zero, hsub, false_or] at h0 h1
        exact ext_internal_eq_zero hk_int h0 h1 r
  have hanc_nz : ∀ d : ℕ, ∀ k : Fin (2 ^ (h + 1) - 1),
      2 ^ (h + 1) - 1 - k.1 = d → isTreeAnc k.1 jmax.1 → v (extZero h k) ≠ 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk hanc
      by_cases hkj : k.1 = jmax.1
      · exact (Fin.ext hkj : k = jmax) ▸ hjmax_v0
      · have hk_lt : k.1 < jmax.1 := lt_of_le_of_ne (isTreeAnc_le hanc) hkj
        have hk_int : k.1 < 2 ^ h - 1 := lt_trans hk_lt hjmax_int
        let c₀ : Fin (2 ^ (h + 1) - 1) := ⟨2 * k.1 + 1, by have := tree_child_lt hk_int; omega⟩
        let c₁ : Fin (2 ^ (h + 1) - 1) := ⟨2 * k.1 + 2, tree_child_lt hk_int⟩
        have heq0 := congrFun hMv (extZero h k)
        have heq1 := congrFun hMv (extOne hk_int)
        rw [pencil_mulVec_internal_zero μ v hk_int, Pi.zero_apply] at heq0
        rw [pencil_mulVec_internal_one μ v hk_int, Pi.zero_apply] at heq1
        have heq0' : μ * v (extZero h k) - (k.1 + 1 : ℂ) * v (extOne hk_int) =
            v (extZero h c₀) := sub_eq_zero.mp heq0
        have heq1' : μ * v (extOne hk_int) - (k.1 + 1 : ℂ) * v (extZero h k) =
            v (extZero h c₁) := sub_eq_zero.mp heq1
        have hcomb := (complex_two_by_two_elim heq0' heq1').1
        rcases isTreeAnc_child_of_lt hanc hk_lt with hc0 | hc1
        · have hvc0_nz : v (extZero h c₀) ≠ 0 :=
            ih (2 ^ (h + 1) - 1 - c₀.1) (by simp [c₀]; omega) c₀ rfl hc0
          have hvc1_z : v (extZero h c₁) = 0 :=
            hnon_anc _ c₁ rfl (fun h1 ↦ not_both_children_isTreeAnc hc0 h1) _
          rw [hvc1_z, mul_zero, add_zero] at hcomb
          intro hk0; rw [hk0, mul_zero] at hcomb
          exact mul_ne_zero hμ hvc0_nz hcomb.symm
        · have hvc1_nz : v (extZero h c₁) ≠ 0 :=
            ih (2 ^ (h + 1) - 1 - c₁.1) (by simp [c₁]; omega) c₁ rfl hc1
          have hvc0_z : v (extZero h c₀) = 0 :=
            hnon_anc _ c₀ rfl (fun h0 ↦ not_both_children_isTreeAnc h0 hc1) _
          rw [hvc0_z, mul_zero, zero_add] at hcomb
          intro hk0; rw [hk0, mul_zero] at hcomb
          have hμk : (k.1 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k.1
          exact mul_ne_zero hμk hvc1_nz hcomb.symm
  have hroot_nz := hanc_nz _ ⟨0, tree_node_pos h⟩ rfl (isTreeAnc_zero jmax.1)
  have hB0 : (((btB h).map (algebraMap ℝ ℂ)).transpose *ᵥ v) 0 = 0 := congrFun hvB 0
  have hBv : (((btB h).map (algebraMap ℝ ℂ)).transpose *ᵥ v) 0 =
      v (extZero h ⟨0, tree_node_pos h⟩) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single (extZero h ⟨0, tree_node_pos h⟩)]
    · simp [btB, extZero]
    · intro q _ hq
      have hB0q : (btB h).map (algebraMap ℝ ℂ) q 0 = 0 := by
        simp only [Matrix.map_apply, btB, Matrix.of_apply]
        split_ifs with hq0
        · exfalso; exact hq (extState_ext hq0.1 hq0.2)
        · simp
      rw [hB0q, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact hroot_nz (hBv ▸ hB0)

private def btColMap (h : ℕ) (c : Fin (2 ^ (h + 1) - 1)) :
    Fin 1 ⊕ ExtState (binaryTreeExtension h).subsysDim :=
  if hc : c.1 = 0 then Sum.inl 0
  else
    let j : Fin (2 ^ (h + 1) - 1) := ⟨(c.1 - 1) / 2, by omega⟩
    have hj : j.1 < 2 ^ h - 1 := tree_parent_lt (Nat.pos_of_ne_zero hc) c.isLt
    Sum.inr ⟨j, ⟨(c.1 - 1) % 2,
      by simp only [binaryTreeExtension, ite_eq_left_iff.mpr (fun hn ↦ (hn hj).elim)]; omega⟩⟩

private lemma btColVal_btColMap (h : ℕ) (c : Fin (2 ^ (h + 1) - 1)) :
    (match btColMap h c with
     | .inl _ => 0
     | .inr q => 2 * q.1.1 + q.2.1 + 1) = c.1 := by
  dsimp only [btColMap]
  split_ifs with hc
  · exact hc.symm
  · dsimp only; rw [Nat.div_add_mod, Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)]

private lemma btColMap_injective (h : ℕ) : Function.Injective (btColMap h) := by
  intro c₁ c₂ hEq
  have hval := congrArg (fun x : Fin 1 ⊕ ExtState (binaryTreeExtension h).subsysDim ↦
    match x with
    | .inl _ => 0
    | .inr q => 2 * q.1.1 + q.2.1 + 1) hEq
  rw [btColVal_btColMap, btColVal_btColMap] at hval
  exact Fin.ext hval

private lemma bt_unitFirstCoordOutput_mul_apply {h : ℕ} {β : Type*}
    (M : Matrix (ExtState (binaryTreeExtension h).subsysDim) β ℝ)
    (r : Fin (2 ^ (h + 1) - 1)) (y : β) :
    ((binaryTreeExtension h).unitFirstCoordOutput * M) r y = M (extZero h r) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (extZero h r)]
  · change (if r = (extZero h r).1 ∧ (extZero h r).2.1 = 0 then (1 : ℝ) else 0) *
        M (extZero h r) y = M (extZero h r) y
    simp [extZero]
  · intro q _ hq
    have hc0 : (binaryTreeExtension h).unitFirstCoordOutput r q = 0 := by
      change (if r = q.1 ∧ q.2.1 = 0 then (1 : ℝ) else 0) = 0
      split_ifs with hqr
      · exfalso; exact hq (extState_ext (congrArg Fin.val hqr.1).symm hqr.2)
      · rfl
    rw [hc0, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma bt_full_row_rank_zero (h : ℕ) :
    ((binaryTreeExtension h).unitFirstCoordOutput * Matrix.fromCols (btB h) (btA h)).rank =
      Fintype.card (Fin (2 ^ (h + 1) - 1)) := by
  let M := (binaryTreeExtension h).unitFirstCoordOutput * Matrix.fromCols (btB h) (btA h)
  let e : Fin (2 ^ (h + 1) - 1) ↪ Fin 1 ⊕ ExtState (binaryTreeExtension h).subsysDim :=
    ⟨btColMap h, btColMap_injective h⟩
  let T : Matrix (Fin (2 ^ (h + 1) - 1)) (Fin (2 ^ (h + 1) - 1)) ℝ := M.submatrix id e
  have hT_entry : ∀ r c : Fin (2 ^ (h + 1) - 1),
      (c = r → T r c = 1) ∧ (c < r → T r c = 0) := by
    intro r c
    change (c = r → M r (btColMap h c) = 1) ∧ (c < r → M r (btColMap h c) = 0)
    dsimp only [M]
    rw [bt_unitFirstCoordOutput_mul_apply]
    dsimp only [btColMap]
    split_ifs with hc0
    · rw [Matrix.fromCols_apply_inl, btB, Matrix.of_apply]
      exact ⟨fun hcr ↦ by subst hcr; simp [extZero, hc0],
        fun hcr ↦ by simp only [extZero]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd hcr (by omega)⟩
    · have hj : (c.1 - 1) / 2 < 2 ^ h - 1 := tree_parent_lt (Nat.pos_of_ne_zero hc0) c.isLt
      rw [Matrix.fromCols_apply_inr, btA_apply]
      constructor
      · rintro rfl
        have hrj : (extZero h c).1 ≠ ⟨(c.1 - 1) / 2, by omega⟩ := by
          simp [extZero, Fin.ext_iff]; omega
        rw [ite_eq_right_iff.mpr (fun hn ↦ (hrj hn).elim)]
        split_ifs with hmask
        · rfl
        · exfalso; apply hmask
          refine ⟨hj, ?_⟩
          simp only [extZero]
          by_cases hpar : (c.1 - 1) % 2 = 0
          · exact Or.inl ⟨by omega, trivial, hpar⟩
          · exact Or.inr ⟨by omega, trivial, by omega⟩
      · intro hcr
        have hrj : (extZero h r).1 ≠ ⟨(c.1 - 1) / 2, by omega⟩ := by
          simp [extZero, Fin.ext_iff]; omega
        rw [ite_eq_right_iff.mpr (fun hn ↦ (hrj hn).elim)]
        split_ifs with hmask
        · exfalso
          simp only [extZero] at hmask
          rcases hmask with ⟨_, ⟨h1, _, hpar⟩ | ⟨h2, _, hpar⟩⟩ <;> omega
        · rfl
  have hT_ut : T.IsUpperTriangular := fun _ _ hlt ↦ (hT_entry _ _).2 hlt
  have hT_det : T.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hT_ut, Finset.prod_eq_one fun i _ ↦ (hT_entry i i).1 rfl]
    exact one_ne_zero
  change M.rank = Fintype.card (Fin (2 ^ (h + 1) - 1))
  refine le_antisymm (by simpa using M.rank_le_card_height) ?_
  have hle : 2 ^ (h + 1) - 1 ≤ M.rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨Function.Embedding.refl _, e, hT_det⟩
  simpa only [Fintype.card_fin] using hle

/-- For every height `h`, the extended binary tree network `binaryTreeExtension h` is structurally
output controllable over the first-order binary tree network `binaryTreeNetwork h`. -/
theorem binaryTreeExtension_isStructurallyOutputControllable (h : ℕ) :
    (binaryTreeExtension h).IsStructurallyOutputControllable (binaryTreeNetwork h) := by
  by_cases hh : 1 ≤ h
  · let ext := binaryTreeExtension h
    let net := binaryTreeNetwork h
    let C := ext.unitFirstCoordOutput
    refine ⟨btA h, btB h, C, ⟨btA_isRealization h, ext.isOutputMatrix_unitFirstCoordOutput net⟩, ?_⟩
    have hC : C.rank = Fintype.card (Fin (2 ^ (h + 1) - 1)) := ext.rank_unitFirstCoordOutput
    have hN : nontrivialJordanEigenvectorSubspace ((btA h).map (algebraMap ℝ ℂ)) ⊓
        LinearMap.ker ((btB h).map (algebraMap ℝ ℂ)).transpose.mulVecLin ≤
        LinearMap.range (C.map (algebraMap ℝ ℂ)).transpose.mulVecLin := by
      rw [bt_nontrivialJordan_eq_bot h, bot_inf_eq]; exact bot_le
    have huniq : IsUncontrollableEigenvalue ((btA h).map (algebraMap ℝ ℂ))
          ((btB h).map (algebraMap ℝ ℂ)) 0 ∧
        ∀ μ : ℂ, IsUncontrollableEigenvalue ((btA h).map (algebraMap ℝ ℂ))
          ((btB h).map (algebraMap ℝ ℂ)) μ → μ = 0 :=
      ⟨bt_zero_isUncontrollable hh,
        fun μ hunc ↦ by_contra fun hμ ↦ bt_nonzero_isControllable h hμ hunc⟩
    exact (outputPBH_cor_real_zero hC hN huniq).mpr (bt_full_row_rank_zero h)
  · have hh0 : h = 0 := by omega
    subst hh0
    let ext := binaryTreeExtension 0
    let net := binaryTreeNetwork 0
    let C := ext.unitFirstCoordOutput
    refine ⟨0, btB 0, C, ⟨⟨fun _ _ _ ↦ rfl, (btA_isRealization 0).2⟩,
      ext.isOutputMatrix_unitFirstCoordOutput net⟩, ?_⟩
    rw [isOutputControllable_iff]
    refine le_antisymm
      (by simpa using (outputControllabilityMatrix 0 (btB 0) C).rank_le_card_height) ?_
    let q0 : Fin (Fintype.card (ExtState ext.subsysDim)) × Fin 1 := (⟨0, by simp⟩, 0)
    have hnz : outputControllabilityMatrix (0 : Matrix _ _ ℝ) (btB 0) C *ᵥ
        Pi.single q0 (1 : ℝ) ≠ 0 := by
      intro h0
      have hi := congrFun h0 ⟨0, by decide⟩
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply,
        outputControllabilityMatrix_apply, q0, pow_zero, Matrix.mul_one] at hi
      dsimp only [C, ext] at hi
      rw [bt_unitFirstCoordOutput_mul_apply] at hi
      simp [btB, extZero] at hi
    rw [Matrix.rank]
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨_, ⟨Pi.single q0 1, rfl⟩, hnz⟩))

end Papers.arxiv_2504_17417
