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
# Case Study II: Single Bifurcation Y-Network

This module formalizes Case Study II (the even-height single bifurcation Y-network and its
second-order heterogeneous extension on the even nodes of the right branch) from Section IV.B of
Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi, *"Obtaining Structural Network
Controllability with Higher-Order Local Dynamics"* (`arXiv:2504.17417`):

1. **First-order single bifurcation network** (`singleBifurcationNetwork k` on `4 * k + 1` nodes
   of even height `h = 2 * k` with a single input at root `0`, left branch `1, …, 2 * k`, and right
   branch `2 * k + 1, …, 4 * k`):
   proving input-accessibility (`singleBifurcationNetwork_isInputAccessible`), the Y-network
   property for `1 ≤ k` (`singleBifurcationNetwork_isYNetwork`), and exact maximum disjoint
   stem-cycle cover size `2 * k + 1` (`singleBifurcationNetwork_maxDisjointCoverSize`).
2. **Extended single bifurcation network** (`singleBifurcationExtension k`):
   promoting the `k` even right-branch nodes `2 * k + 1 + 2 * m` (`m < k`) to second-order
   heterogeneous subsystems while keeping the remaining `3 * k + 1` nodes first-order homogeneous
   (`singleBifurcationExtension_higherOrderCount`, `singleBifurcationExtension_maxOrder`,
   `singleBifurcationExtension_isHetero_imp_pos`).
3. **Structural output controllability**
   (`singleBifurcationExtension_isStructurallyOutputControllable`):
   constructing the explicit realization `(Ā, B̄, C̄)` with distinct `2 × 2` blocks
   `[[0, m + 1], [m + 1, 0]]`, verifying full row rank of `C̄`, showing that length-`≥ 2` Jordan
   chains of `Āᵀ` vanish outside root `0` (hence intersect `ker B̄ᵀ` trivially), proving `0` is
   the unique uncontrollable complex eigenvalue of `(Ā, B̄)`, and exhibiting a nonsingular
   lower-triangular `(4 * k + 1) × (4 * k + 1)` submatrix of `C̄ [B̄, Ā]` for
   `outputPBH_cor_real_zero`.

## Main declarations

- `Papers.arxiv_2504_17417.singleBifurcationNetwork`,
  `Papers.arxiv_2504_17417.singleBifurcationNetwork_adj_iff`,
  `Papers.arxiv_2504_17417.singleBifurcationNetwork_inputAdj`,
  `Papers.arxiv_2504_17417.singleBifurcationNetwork_isInputAccessible`,
  `Papers.arxiv_2504_17417.singleBifurcationNetwork_isYNetwork`,
  `Papers.arxiv_2504_17417.singleBifurcationNetwork_maxDisjointCoverSize`.
- `Papers.arxiv_2504_17417.singleBifurcationExtension`,
  `Papers.arxiv_2504_17417.singleBifurcationExtension_higherOrderCount`,
  `Papers.arxiv_2504_17417.singleBifurcationExtension_maxOrder`,
  `Papers.arxiv_2504_17417.singleBifurcationExtension_isHetero_imp_pos`,
  `Papers.arxiv_2504_17417.singleBifurcationExtension_isStructurallyOutputControllable`.

## Source correspondence

- Section IV.B, Case study II (`\label{fig:bifurcation}`, Eq. `\label{eqn:bif_off_diag}`,
  Proposition 4, lines 522–591 of `paper.tex`, and
  `img/single_bifurcation/single_bifurcation.tex`):
  - Fig. 5(a): `singleBifurcationNetwork`,
    `singleBifurcationNetwork_isInputAccessible`, `singleBifurcationNetwork_isYNetwork`,
    `singleBifurcationNetwork_maxDisjointCoverSize`.
  - Fig. 5(b) and Eq.: `singleBifurcationExtension`,
    `singleBifurcationExtension_higherOrderCount`, `singleBifurcationExtension_maxOrder`,
    `singleBifurcationExtension_isHetero_imp_pos`.
  - Proposition 4: `singleBifurcationExtension_isStructurallyOutputControllable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_17417

open scoped Matrix

/-! ### 1. First-Order Single Bifurcation Network and Graph Properties -/

section FirstOrderNetworkProperties

/-- First-order single bifurcation network of even height `h = 2 * k` (`4 * k + 1` nodes and `1`
input at root `0`, left branch `1, …, 2 * k`, and right branch `2 * k + 1, …, 4 * k`). -/
def singleBifurcationNetwork (k : ℕ) : FirstOrderNetwork (Fin (4 * k + 1)) (Fin 1) where
  adj j i :=
    decide ((j.1 < 2 * k ∧ i.1 = j.1 + 1) ∨
      (j.1 = 0 ∧ 0 < k ∧ i.1 = 2 * k + 1) ∨
      (2 * k + 1 ≤ j.1 ∧ j.1 < 4 * k ∧ i.1 = j.1 + 1))
  inputAdj _ i := decide (i.1 = 0)

/-- Characterization of the state interconnection edges of `singleBifurcationNetwork k`. -/
theorem singleBifurcationNetwork_adj_iff (k : ℕ) (j i : Fin (4 * k + 1)) :
    (singleBifurcationNetwork k).adj j i = true ↔
      (j.1 < 2 * k ∧ i.1 = j.1 + 1) ∨
        (j.1 = 0 ∧ 0 < k ∧ i.1 = 2 * k + 1) ∨
        (2 * k + 1 ≤ j.1 ∧ j.1 < 4 * k ∧ i.1 = j.1 + 1) := by
  simp [singleBifurcationNetwork]

/-- Characterization of the input adjacency relation of `singleBifurcationNetwork k`. -/
@[simp]
theorem singleBifurcationNetwork_inputAdj (k : ℕ) (s : Fin 1) (i : Fin (4 * k + 1)) :
    (singleBifurcationNetwork k).inputAdj s i = decide (i.1 = 0) := rfl

private lemma net_adj_lt {k : ℕ} {j i : Fin (4 * k + 1)}
    (h : (singleBifurcationNetwork k).adj j i = true) : j.1 < i.1 := by
  rw [singleBifurcationNetwork_adj_iff] at h; omega

private lemma bifNet_sysDigraph_inl_inl (k : ℕ) (i j : Fin (4 * k + 1)) :
    (singleBifurcationNetwork k).systemDigraph.Adj (.inl i) (.inl j) ↔
      j ≠ i ∧ (singleBifurcationNetwork k).adj i j = true := by
  change (decide (j ≠ i) && (singleBifurcationNetwork k).adj i j) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq]

private lemma bifNet_sysDigraph_inr_inl (k : ℕ) (s : Fin 1) (j : Fin (4 * k + 1)) :
    (singleBifurcationNetwork k).systemDigraph.Adj (.inr s) (.inl j) ↔
      (singleBifurcationNetwork k).inputAdj s j = true :=
  Iff.rfl

private lemma allPaths_eq {V U : Type*} (C : StemCycleCover V U) :
    C.allPaths = C.stems ++ C.cycles := rfl

private lemma isVertexDisjoint_iff {V U : Type*} (C : StemCycleCover V U) :
    C.IsVertexDisjoint ↔ (C.stems ++ C.cycles).Pairwise List.Disjoint := Iff.rfl

private lemma sys_adj_inl_lt {k : ℕ} {j i : Fin (4 * k + 1)}
    (h : (singleBifurcationNetwork k).systemDigraph.Adj (.inl j) (.inl i)) : j.1 < i.1 := by
  rw [bifNet_sysDigraph_inl_inl] at h
  exact net_adj_lt h.2

private lemma isChain_lt_le_getLast {k : ℕ} {xs : List (Fin (4 * k + 1))} (hne : xs ≠ [])
    (hch : xs.IsChain fun a b : Fin (4 * k + 1) ↦ a.1 < b.1) :
    ∀ x ∈ xs, x.1 ≤ (xs.getLast hne).1 := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
    | cons b tail =>
      rw [List.isChain_cons_cons] at hch
      have hne' : b :: tail ≠ [] := List.cons_ne_nil b tail
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (hch.1.trans_le (ih hne' hch.2 b List.mem_cons_self)).le
      · exact ih hne' hch.2 x hx'

private lemma cycles_eq_nil_of_valid {k : ℕ} {C : StemCycleCover (Fin (4 * k + 1)) (Fin 1)}
    (hval : C.IsValidIn (singleBifurcationNetwork k).systemDigraph) : C.cycles = [] := by
  cases h : C.cycles with
  | nil => rfl
  | cons Q _ =>
    exfalso
    have hQ : Q ∈ C.cycles := by simp [h]
    have hCyc := hval.2 Q hQ
    obtain ⟨xs, hxs_ne, _, rfl⟩ := hCyc.eq_map_inl
    have hch := hCyc.isChain
    rw [List.isChain_map] at hch
    have hch_lt := hch.imp fun _ _ hab ↦ sys_adj_inl_lt hab
    have hclose := hCyc.adj_getLast_head
    rw [List.getLast_map, List.head_map] at hclose
    have hlt := sys_adj_inl_lt hclose
    have hle := isChain_lt_le_getLast hxs_ne hch_lt (xs.head hxs_ne) (List.head_mem hxs_ne)
    omega

private lemma isStem_of_chain {k : ℕ} {u : Fin 1} {xs : List (Fin (4 * k + 1))}
    (hxs_ne : xs ≠ []) (hxs_nd : xs.Nodup)
    (hin : (singleBifurcationNetwork k).inputAdj u (xs.head hxs_ne) = true)
    (hch : xs.IsChain fun a b : Fin (4 * k + 1) ↦ (singleBifurcationNetwork k).adj a b = true) :
    IsStem (singleBifurcationNetwork k).systemDigraph (.inr u :: xs.map .inl) := by
  have hmap_ne : (xs.map Sum.inl : List (SystemNode (Fin (4 * k + 1)) (Fin 1))) ≠ [] :=
    mt List.map_eq_nil_iff.mp hxs_ne
  have hmap_ch : (xs.map Sum.inl).IsChain (singleBifurcationNetwork k).systemDigraph.Adj := by
    rw [List.isChain_map]
    exact hch.imp fun a b hab ↦
      (bifNet_sysDigraph_inl_inl k a b).mpr
        ⟨Fin.val_ne_iff.mp (Nat.ne_of_gt (net_adj_lt hab)), hab⟩
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, ⟨u, rfl⟩, ⟨xs.getLast hxs_ne, ?_⟩⟩
  · exact List.nodup_cons.mpr ⟨by simp, hxs_nd.map Sum.inl_injective⟩
  · rw [List.isChain_cons]
    refine ⟨fun y hy ↦ ?_, hmap_ch⟩
    cases xs with
    | nil => exact absurd rfl hxs_ne
    | cons x₀ _ =>
      simp only [List.map_cons, List.head?_cons, Option.mem_some_iff] at hy
      subst hy
      exact (bifNet_sysDigraph_inr_inl k u x₀).mpr hin
  · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons hmap_ne,
      List.getLast_map]

private lemma leftPrefix_stem_props (k m : ℕ) (hm : m ≤ 2 * k) :
    let xs : List (Fin (4 * k + 1)) := List.ofFn fun t : Fin (m + 1) ↦ ⟨t.1, by omega⟩
    xs ≠ [] ∧ xs.Nodup ∧ IsStem (singleBifurcationNetwork k).systemDigraph (.inr 0 :: xs.map .inl) ∧
      (∀ hne, xs.getLast hne = ⟨m, by omega⟩) := by
  intro xs
  have hne : xs ≠ [] := List.ne_nil_of_length_pos (by simp [xs])
  have hnd : xs.Nodup := List.nodup_ofFn.mpr fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
  have hin : (singleBifurcationNetwork k).inputAdj 0 (xs.head hne) = true := by
    rw [List.head_eq_getElem_zero]; simp [xs]
  have hch : xs.IsChain fun a b ↦ (singleBifurcationNetwork k).adj a b = true := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [xs, List.length_ofFn] at hi
    simp only [xs, List.getElem_ofFn, singleBifurcationNetwork_adj_iff]
    exact Or.inl ⟨by omega, trivial⟩
  refine ⟨hne, hnd, isStem_of_chain hne hnd hin hch, fun hne' ↦ ?_⟩
  rw [List.getLast_eq_getElem]
  exact Fin.ext (by simp only [xs, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn])

/-- Every node in `singleBifurcationNetwork k` is input-accessible from input `0`. -/
theorem singleBifurcationNetwork_isInputAccessible (k : ℕ) :
    (singleBifurcationNetwork k).IsInputAccessible := by
  intro v
  by_cases hv : v.1 ≤ 2 * k
  · obtain ⟨hne, _, hstem, hlast⟩ := leftPrefix_stem_props k v.1 hv
    have hmap_ne :
        ((List.ofFn fun t : Fin (v.1 + 1) ↦ (⟨t.1, by omega⟩ : Fin (4 * k + 1))).map Sum.inl :
          List (SystemNode (Fin (4 * k + 1)) (Fin 1))) ≠ [] :=
      mt List.map_eq_nil_iff.mp hne
    refine ⟨_, hstem, ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons hmap_ne,
      List.getLast_map, hlast hne]
  · have hv' : 2 * k + 1 ≤ v.1 := by omega
    have hk : 0 < k := by omega
    let m : ℕ := v.1 - 2 * k
    let ys : List (Fin (4 * k + 1)) := List.ofFn fun t : Fin m ↦ ⟨2 * k + 1 + t.1, by omega⟩
    let xs : List (Fin (4 * k + 1)) := ⟨0, by omega⟩ :: ys
    have hxs_ne : xs ≠ [] := List.cons_ne_nil _ _
    have hys_nd : ys.Nodup :=
      List.nodup_ofFn.mpr fun a b hab ↦ Fin.ext (by have := Fin.mk.inj hab; omega)
    have hxs_nd : xs.Nodup := List.nodup_cons.mpr ⟨by simp [ys, Fin.ext_iff], hys_nd⟩
    have hch_ys : ys.IsChain fun a b ↦ (singleBifurcationNetwork k).adj a b = true := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [ys, List.length_ofFn] at hi
      simp only [ys, List.getElem_ofFn, singleBifurcationNetwork_adj_iff]
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    have hch : xs.IsChain fun a b ↦ (singleBifurcationNetwork k).adj a b = true := by
      rw [List.isChain_cons]
      refine ⟨fun y hy ↦ ?_, hch_ys⟩
      cases hy_ys : ys with
      | nil => have hlen := congrArg List.length hy_ys; simp [ys, m] at hlen; omega
      | cons y₀ _ =>
        simp only [hy_ys, List.head?_cons, Option.mem_some_iff] at hy
        have hy0 : y₀ = ⟨2 * k + 1, by omega⟩ := by
          have := congrArg (fun l ↦ l[0]?) hy_ys
          simp only [ys, List.getElem?_ofFn, show 0 < m by omega, ↓reduceDIte,
            List.getElem?_cons_zero, Option.some.injEq] at this
          exact this.symm
        subst hy; rw [hy0, singleBifurcationNetwork_adj_iff]
        exact Or.inr (Or.inl ⟨rfl, hk, rfl⟩)
    have hmap_ne : (xs.map Sum.inl : List (SystemNode (Fin (4 * k + 1)) (Fin 1))) ≠ [] :=
      mt List.map_eq_nil_iff.mp hxs_ne
    have hys_ne : ys ≠ [] := fun h ↦ by have := congrArg List.length h; simp [ys, m] at this; omega
    have hlast : xs.getLast hxs_ne = v := by
      rw [List.getLast_cons hys_ne, List.getLast_eq_getElem]
      exact Fin.ext (by simp only [ys, List.length_ofFn, List.getElem_ofFn]; omega)
    refine ⟨_, isStem_of_chain (u := 0) hxs_ne hxs_nd (by simp [xs]) hch, ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons hmap_ne,
      List.getLast_map, hlast]

private lemma eq_getLast_of_isChain_no_out {α : Type*} {R : α → α → Prop}
    {xs : List α} (hne : xs ≠ []) (hch : xs.IsChain R) {a : α} (ha : a ∈ xs)
    (hno : ∀ b, ¬ R a b) : a = xs.getLast hne := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil => simp only [List.mem_singleton] at ha; simpa using ha
    | cons y tail =>
      rw [List.isChain_cons_cons] at hch
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (hno y hch.1).elim
      · exact ih (List.cons_ne_nil y tail) hch.2 ha'

/-- For every `1 ≤ k`, `singleBifurcationNetwork k` is a Y-network. -/
theorem singleBifurcationNetwork_isYNetwork {k : ℕ} (hk : 1 ≤ k) :
    (singleBifurcationNetwork k).IsYNetwork := by
  refine ⟨singleBifurcationNetwork_isInputAccessible k, fun C _ _ hval hcov ↦ ?_⟩
  have hcyc_nil := cycles_eq_nil_of_valid hval
  refine ⟨?_, ?_⟩
  · let lNode : Fin (4 * k + 1) := ⟨2 * k, by omega⟩
    let rNode : Fin (4 * k + 1) := ⟨4 * k, by omega⟩
    obtain ⟨S₁, hS₁_mem, hl⟩ := hcov lNode
    obtain ⟨S₂, hS₂_mem, hr⟩ := hcov rNode
    rw [allPaths_eq, hcyc_nil, List.append_nil] at hS₁_mem hS₂_mem
    have hneS : S₁ ≠ S₂ := by
      rintro rfl
      obtain ⟨u, xs, hxs_ne, _, hSeq⟩ := (hval.1 S₁ hS₁_mem).eq_inr_cons_map_inl
      have hch_inl : (xs.map Sum.inl).IsChain (singleBifurcationNetwork k).systemDigraph.Adj := by
        have hch := (hval.1 S₁ hS₁_mem).1.isChain
        rw [hSeq, List.isChain_cons] at hch; exact hch.2
      have hch_adj : xs.IsChain fun a b ↦ (singleBifurcationNetwork k).adj a b = true := by
        rw [List.isChain_map] at hch_inl
        exact hch_inl.imp fun a b hab ↦ ((bifNet_sysDigraph_inl_inl k a b).mp hab).2
      have hno_out : ∀ b, ¬ (singleBifurcationNetwork k).adj lNode b = true := by
        intro b hb; rw [singleBifurcationNetwork_adj_iff] at hb; dsimp [lNode] at hb; omega
      have hl_xs : lNode ∈ xs := by rw [hSeq] at hl; simpa using hl
      have hr_xs : rNode ∈ xs := by rw [hSeq] at hr; simpa using hr
      have hl_last := eq_getLast_of_isChain_no_out hxs_ne hch_adj hl_xs hno_out
      have hr_le := isChain_lt_le_getLast hxs_ne
        (hch_adj.imp fun _ _ hab ↦ net_adj_lt hab) rNode hr_xs
      rw [← hl_last] at hr_le; dsimp [lNode, rNode] at hr_le; omega
    obtain ⟨i, hi, hSi⟩ := List.mem_iff_getElem.mp hS₁_mem
    obtain ⟨j, hj, hSj⟩ := List.mem_iff_getElem.mp hS₂_mem
    obtain ⟨u₁, xs₁, _, _, hu₁⟩ := (hval.1 S₁ hS₁_mem).eq_inr_cons_map_inl
    obtain ⟨u₂, xs₂, _, _, hu₂⟩ := (hval.1 S₂ hS₂_mem).eq_inr_cons_map_inl
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, 0, fun hij ↦ hneS ?_, ?_, ?_⟩
    · have : i = j := congrArg Fin.val hij; subst this; rw [← hSi, ← hSj]
    · simp [hSi, hu₁, Subsingleton.elim u₁ 0]
    · simp [hSj, hu₂, Subsingleton.elim u₂ 0]
  · rintro (⟨_, _, Q, hQ, _⟩ | ⟨i, _, _⟩ | ⟨_, _, u₁, u₂, hu, _⟩)
    · rw [hcyc_nil] at hQ; cases hQ
    · have hi := i.isLt; simp [hcyc_nil] at hi
    · exact hu (Subsingleton.elim u₁ u₂)

private lemma chain_length_bound {k : ℕ} {l : List (Fin (4 * k + 1))} (hl : l ≠ [])
    (hch : l.IsChain fun a b ↦ (singleBifurcationNetwork k).adj a b = true)
    (lo hi : ℕ) (hlo : lo ≤ (l.head hl).1) (hhi : (l.head hl).1 ≤ hi)
    (hstep : ∀ a b : Fin (4 * k + 1), (singleBifurcationNetwork k).adj a b = true →
      lo ≤ a.1 → a.1 ≤ hi → b.1 = a.1 + 1 ∧ lo ≤ b.1 ∧ b.1 ≤ hi) :
    l.length + (l.head hl).1 ≤ hi + 1 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a tail ih =>
    cases tail with
    | nil => simp only [List.length_singleton, List.head_cons] at hhi ⊢; omega
    | cons b rest =>
      rw [List.isChain_cons_cons] at hch
      obtain ⟨hba, hblo, hbhi⟩ := hstep a b hch.1 hlo hhi
      have hle := ih (List.cons_ne_nil b rest) hch.2 hblo hbhi
      simp only [List.length_cons, List.head_cons] at hle ⊢; omega

/-- The maximum cardinality of a state subset covered by vertex-disjoint stems and elementary
cycles in `singleBifurcationNetwork k` is `2 * k + 1`. -/
theorem singleBifurcationNetwork_maxDisjointCoverSize (k : ℕ) :
    (singleBifurcationNetwork k).toStructuredSystem.maxDisjointCoverSize = 2 * k + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Z, ⟨C, hval, hdisj, hZ⟩, hcard⟩ :=
      (singleBifurcationNetwork k).toStructuredSystem.exists_disjointCoverable_card_eq
    have hcyc_nil := cycles_eq_nil_of_valid hval
    have hstems_le : C.stems.length ≤ 1 := by
      by_contra hgt
      rcases hst : C.stems with _ | ⟨S₁, _ | ⟨S₂, rest⟩⟩
      · simp [hst] at hgt
      · simp [hst] at hgt
      · have hpw : (S₁ :: S₂ :: rest).Pairwise List.Disjoint := by
          rw [isVertexDisjoint_iff, hst, hcyc_nil, List.append_nil] at hdisj
          exact hdisj
        have hdisj12 := (List.pairwise_cons.mp hpw).1 S₂ List.mem_cons_self
        obtain ⟨u₁, _, _, _, rfl⟩ := (hval.1 S₁ (by simp [hst])).eq_inr_cons_map_inl
        obtain ⟨u₂, _, _, _, rfl⟩ := (hval.1 S₂ (by simp [hst])).eq_inr_cons_map_inl
        rw [Subsingleton.elim u₁ u₂] at hdisj12
        exact hdisj12 List.mem_cons_self List.mem_cons_self
    rw [← hcard]
    rcases hst : C.stems with _ | ⟨S, rest⟩
    · have hZ0 : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        obtain ⟨P, hP, _⟩ := hZ v hv
        rw [allPaths_eq, hst, hcyc_nil] at hP; cases hP
      simp [hZ0]
    · have hrest : rest = [] := by
        have : (S :: rest).length ≤ 1 := hst ▸ hstems_le
        cases rest with | nil => rfl | cons _ _ => simp at this
      subst hrest
      have hS := hval.1 S (by simp [hst])
      obtain ⟨u, xs, hxs_ne, _, hSeq⟩ := hS.eq_inr_cons_map_inl
      have hsub : Z ⊆ xs.toFinset := fun v hv ↦ by
        obtain ⟨P, hP, hvP⟩ := hZ v hv
        rw [allPaths_eq, hst, hcyc_nil, List.append_nil, List.mem_singleton] at hP
        subst hP; rw [hSeq] at hvP; simpa using hvP
      have hxs_len : xs.length ≤ 2 * k + 1 := by
        have hch_all := hS.1.isChain
        rw [hSeq, List.isChain_cons] at hch_all
        have hch_adj : xs.IsChain fun a b ↦ (singleBifurcationNetwork k).adj a b = true := by
          rw [List.isChain_map] at hch_all
          exact hch_all.2.imp fun a b hab ↦ ((bifNet_sysDigraph_inl_inl k a b).mp hab).2
        cases xs with
        | nil => exact absurd rfl hxs_ne
        | cons x₀ tail =>
          cases tail with
          | nil => simp
          | cons x₁ rest =>
            have hx₀ : x₀.1 = 0 := by
              have hhd : (singleBifurcationNetwork k).systemDigraph.Adj (.inr u) (.inl x₀) :=
                hch_all.1 (.inl x₀) rfl
              rw [bifNet_sysDigraph_inr_inl, singleBifurcationNetwork_inputAdj,
                decide_eq_true_eq] at hhd
              exact hhd
            rw [List.isChain_cons_cons] at hch_adj
            have hadj01 := hch_adj.1
            rw [singleBifurcationNetwork_adj_iff, hx₀] at hadj01
            rcases hadj01 with ⟨hk, hx₁⟩ | ⟨_, hk, hx₁⟩ | ⟨hge, _⟩
            · have hbd := chain_length_bound (List.cons_ne_nil x₁ rest) hch_adj.2 1 (2 * k)
                (by simp [hx₁]) (by simp [hx₁]; omega) fun a b hab _ _ ↦ by
                  rw [singleBifurcationNetwork_adj_iff] at hab; omega
              simp only [List.length_cons, List.head_cons, hx₁] at hbd ⊢; omega
            · have hbd := chain_length_bound (List.cons_ne_nil x₁ rest) hch_adj.2
                (2 * k + 1) (4 * k) (by simp [hx₁]) (by simp [hx₁]; omega) fun a b hab _ _ ↦ by
                  rw [singleBifurcationNetwork_adj_iff] at hab
                  have hb_lt := b.isLt; omega
              simp only [List.length_cons, List.head_cons, hx₁] at hbd ⊢; omega
            · omega
      exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le xs).trans hxs_len)
  · obtain ⟨hne, hnd, hstem, _⟩ := leftPrefix_stem_props k (2 * k) le_rfl
    let xs : List (Fin (4 * k + 1)) := List.ofFn fun t : Fin (2 * k + 1) ↦ ⟨t.1, by omega⟩
    let S : List (SystemNode (Fin (4 * k + 1)) (Fin 1)) := .inr 0 :: xs.map .inl
    have hcov :
        (singleBifurcationNetwork k).toStructuredSystem.IsDisjointCoverable xs.toFinset := by
      refine ⟨⟨[S], []⟩, ⟨fun P hP ↦ ?_, fun _ hQ ↦ nomatch hQ⟩,
        List.pairwise_singleton _ _, fun v hv ↦ ⟨S, ?_, ?_⟩⟩
      · simp only [List.mem_singleton] at hP; subst hP; exact hstem
      · rw [allPaths_eq]; simp
      · rw [List.mem_toFinset] at hv; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv)
    calc 2 * k + 1 = xs.length := by simp [xs]
      _ = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (singleBifurcationNetwork k).toStructuredSystem.maxDisjointCoverSize :=
          StructuredSystem.card_le_maxDisjointCoverSize hcov

end FirstOrderNetworkProperties

/-! ### 2. Extended Single Bifurcation Network and Subsystem Counts -/

section ExtendedNetworkProperties

/-- Extended single bifurcation network modifying the `k` even nodes
`2 * k + 1, 2 * k + 3, …, 4 * k - 1` of the right branch into second-order heterogeneous
subsystems with locality-respecting off-diagonal interconnections. -/
def singleBifurcationExtension (k : ℕ) : ExtendedNetwork (Fin (4 * k + 1)) (Fin 1) where
  subsysDim i :=
    if 2 * k + 1 ≤ i.1 ∧ (i.1 - (2 * k + 1)) % 2 = 0 then 1 else 0
  isHetero i :=
    decide (2 * k + 1 ≤ i.1 ∧ (i.1 - (2 * k + 1)) % 2 = 0)
  intraMask i _ _ :=
    decide (2 * k + 1 ≤ i.1 ∧ (i.1 - (2 * k + 1)) % 2 = 0)
  interMask i j r c :=
    if j.1 < 2 * k ∧ i.1 = j.1 + 1 then true
    else if j.1 = 0 ∧ i.1 = 2 * k + 1 then decide (r.1 = 1 ∧ c.1 = 0)
    else if 2 * k + 1 ≤ j.1 ∧ (j.1 - (2 * k + 1)) % 2 = 0 ∧ i.1 = j.1 + 1 then
      decide (r.1 = 0 ∧ c.1 = 1)
    else if 2 * k + 1 ≤ j.1 ∧ (j.1 - (2 * k + 1)) % 2 = 1 ∧ i.1 = j.1 + 1 then
      decide (r.1 = 1 ∧ c.1 = 0)
    else false
  inMask i _ _ := decide (i.1 = 0)

private lemma bifExt_higherOrderCount_eq (k : ℕ) :
    (singleBifurcationExtension k).higherOrderCount =
      (Finset.univ.filter fun i : Fin (4 * k + 1) ↦
        0 < (singleBifurcationExtension k).subsysDim i).card := rfl

private lemma bifExt_order_eq (k : ℕ) (i : Fin (4 * k + 1)) :
    (singleBifurcationExtension k).order i = (singleBifurcationExtension k).subsysDim i + 1 := rfl

/-- The number of higher-order subsystems in `singleBifurcationExtension k` is `k`. -/
theorem singleBifurcationExtension_higherOrderCount (k : ℕ) :
    (singleBifurcationExtension k).higherOrderCount = k := by
  rw [bifExt_higherOrderCount_eq]
  let f : Fin k → Fin (4 * k + 1) := fun m ↦ ⟨2 * k + 1 + 2 * m.1, by omega⟩
  have hfinj : Function.Injective f := fun a b hab ↦
    Fin.ext (by have := Fin.mk.inj hab; omega)
  have hset : (Finset.univ.filter fun i : Fin (4 * k + 1) ↦
      0 < (singleBifurcationExtension k).subsysDim i) = Finset.univ.image f := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hi⟩
      dsimp only [singleBifurcationExtension] at hi
      split_ifs at hi with h
      · exact ⟨⟨(i.1 - (2 * k + 1)) / 2, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp [f]; omega)⟩
      · omega
    · rintro ⟨m, _, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [singleBifurcationExtension, f]
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn ⟨by omega, by omega⟩).elim]
      exact Nat.zero_lt_one
  rw [hset, Finset.card_image_of_injective Finset.univ hfinj, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ k`, the maximum subsystem order in `singleBifurcationExtension k` is `2`. -/
theorem singleBifurcationExtension_maxOrder {k : ℕ} (hk : 1 ≤ k) :
    (singleBifurcationExtension k).maxOrder = 2 := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
  · rw [bifExt_order_eq]; dsimp only [singleBifurcationExtension]; split_ifs <;> omega
  · let i₀ : Fin (4 * k + 1) := ⟨2 * k + 1, by omega⟩
    have hi₀ : (singleBifurcationExtension k).order i₀ = 2 := by
      rw [bifExt_order_eq]; dsimp only [singleBifurcationExtension, i₀]
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn ⟨le_rfl, by simp⟩).elim]
    exact hi₀ ▸ (singleBifurcationExtension k).order_le_maxOrder i₀

/-- Every heterogeneous subsystem of `singleBifurcationExtension k` has positive extra dimension
(`subsysDim > 0`). -/
theorem singleBifurcationExtension_isHetero_imp_pos (k : ℕ) (i : Fin (4 * k + 1)) :
    (singleBifurcationExtension k).isHetero i = true →
      0 < (singleBifurcationExtension k).subsysDim i := by
  simp only [singleBifurcationExtension, decide_eq_true_eq]
  intro h; simp [h]

end ExtendedNetworkProperties

/-! ### 3. Structural Output Controllability (PBH Proof) -/

section StructuralOutputControllability

private abbrev BifState (k : ℕ) : Type :=
  ExtState (singleBifurcationExtension k).subsysDim

private lemma bifState_ext {k : ℕ} {p q : BifState k} (h1 : p.1.1 = q.1.1) (h2 : p.2.1 = q.2.1) :
    p = q := by
  rcases p with ⟨i, r⟩; rcases q with ⟨j, c⟩
  have hij : i = j := Fin.ext h1; subst hij; congr 1; exact Fin.ext h2

private lemma subsysDim_eq_one_of {k : ℕ} {i : Fin (4 * k + 1)}
    (h1 : 2 * k + 1 ≤ i.1) (h2 : (i.1 - (2 * k + 1)) % 2 = 0) :
    (singleBifurcationExtension k).subsysDim i = 1 := by
  dsimp only [singleBifurcationExtension]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn ⟨h1, h2⟩).elim

private lemma subsysDim_eq_zero_of {k : ℕ} {i : Fin (4 * k + 1)}
    (h : ¬ (2 * k + 1 ≤ i.1 ∧ (i.1 - (2 * k + 1)) % 2 = 0)) :
    (singleBifurcationExtension k).subsysDim i = 0 := by
  dsimp only [singleBifurcationExtension]
  exact ite_eq_right_iff.mpr fun hy ↦ (h hy).elim

private lemma bifState_snd_eq_zero_of {k : ℕ} (q : BifState k)
    (h : ¬ (2 * k + 1 ≤ q.1.1 ∧ (q.1.1 - (2 * k + 1)) % 2 = 0)) : q.2.1 = 0 :=
  Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq q.2.isLt (congrArg (· + 1) (subsysDim_eq_zero_of h)))

private lemma bifState_snd_lt_two_of {k : ℕ} (q : BifState k)
    (h1 : 2 * k + 1 ≤ q.1.1) (h2 : (q.1.1 - (2 * k + 1)) % 2 = 0) : q.2.1 < 2 :=
  Nat.lt_of_lt_of_eq q.2.isLt (congrArg (· + 1) (subsysDim_eq_one_of h1 h2))

private lemma bifExt_aMask_eq {k : ℕ} (p q : BifState k) :
    ((singleBifurcationExtension k).toStructuredSystem (singleBifurcationNetwork k)).aMask p q =
      if h : p.1 = q.1 then
        (singleBifurcationExtension k).isHetero p.1 &&
          (singleBifurcationExtension k).intraMask p.1 p.2 (h ▸ q.2)
      else
        (singleBifurcationNetwork k).adj q.1 p.1 &&
          (singleBifurcationExtension k).interMask p.1 q.1 p.2 q.2 := rfl

private lemma bifExt_bMask_eq {k : ℕ} (p : BifState k) (s : Fin 1) :
    ((singleBifurcationExtension k).toStructuredSystem (singleBifurcationNetwork k)).bMask p s =
      ((singleBifurcationNetwork k).inputAdj s p.1 &&
        (singleBifurcationExtension k).inMask p.1 s p.2) := rfl

private lemma bifExt_cSpec_eq {k : ℕ} (i : Fin (4 * k + 1)) :
    ((singleBifurcationExtension k).toStructuredSystem (singleBifurcationNetwork k)).cSpec i =
      if (singleBifurcationExtension k).subsysDim i = 0 then
        OutputRowSpec.fixed fun q ↦ if i = q.1 then 1 else 0
      else
        OutputRowSpec.structured fun q ↦ decide (i = q.1) := rfl

private lemma interMask_left {k : ℕ} {i j : Fin (4 * k + 1)}
    (r : Fin ((singleBifurcationExtension k).subsysDim i + 1))
    (c : Fin ((singleBifurcationExtension k).subsysDim j + 1))
    (hj : j.1 < 2 * k) (hij : i.1 = j.1 + 1) :
    (singleBifurcationExtension k).interMask i j r c = true := by
  dsimp only [singleBifurcationExtension]; split_ifs <;> first | rfl | omega

private lemma interMask_root_right {k : ℕ} {i j : Fin (4 * k + 1)}
    (r : Fin ((singleBifurcationExtension k).subsysDim i + 1))
    (c : Fin ((singleBifurcationExtension k).subsysDim j + 1))
    (hj : j.1 = 0) (hi : i.1 = 2 * k + 1) :
    (singleBifurcationExtension k).interMask i j r c = decide (r.1 = 1 ∧ c.1 = 0) := by
  dsimp only [singleBifurcationExtension]; split_ifs <;> first | rfl | omega

private lemma interMask_even_odd {k : ℕ} {i j : Fin (4 * k + 1)}
    (r : Fin ((singleBifurcationExtension k).subsysDim i + 1))
    (c : Fin ((singleBifurcationExtension k).subsysDim j + 1))
    (hj1 : 2 * k + 1 ≤ j.1) (hj2 : (j.1 - (2 * k + 1)) % 2 = 0) (hij : i.1 = j.1 + 1) :
    (singleBifurcationExtension k).interMask i j r c = decide (r.1 = 0 ∧ c.1 = 1) := by
  dsimp only [singleBifurcationExtension]; split_ifs <;> first | rfl | omega

private lemma interMask_odd_even {k : ℕ} {i j : Fin (4 * k + 1)}
    (r : Fin ((singleBifurcationExtension k).subsysDim i + 1))
    (c : Fin ((singleBifurcationExtension k).subsysDim j + 1))
    (hj1 : 2 * k + 1 ≤ j.1) (hj2 : (j.1 - (2 * k + 1)) % 2 = 1) (hij : i.1 = j.1 + 1) :
    (singleBifurcationExtension k).interMask i j r c = decide (r.1 = 1 ∧ c.1 = 0) := by
  dsimp only [singleBifurcationExtension]; split_ifs <;> first | rfl | omega

private def mkState0 {k : ℕ} (i : Fin (4 * k + 1)) : BifState k := ⟨i, ⟨0, Nat.succ_pos _⟩⟩
private def evenState0 (k m : ℕ) (hm : m < k) : BifState k := mkState0 ⟨2 * k + 1 + 2 * m, by omega⟩
private def evenState1 (k m : ℕ) (hm : m < k) : BifState k :=
  ⟨⟨2 * k + 1 + 2 * m, by omega⟩,
    ⟨1, by rw [subsysDim_eq_one_of (by dsimp; omega) (by dsimp; omega)]; decide⟩⟩
private def oddState0 (k m : ℕ) (hm : m < k) : BifState k := mkState0 ⟨2 * k + 2 + 2 * m, by omega⟩

private lemma bifState_cases {k : ℕ} (p : BifState k) :
    p = mkState0 0 ∨
      (∃ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k), p = mkState0 ⟨i, by omega⟩) ∨
      (∃ (m : ℕ) (hm : m < k), p = evenState0 k m hm) ∨
      (∃ (m : ℕ) (hm : m < k), p = evenState1 k m hm) ∨
      (∃ (m : ℕ) (hm : m < k), p = oddState0 k m hm) := by
  rcases p with ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
  by_cases hi0 : i = 0
  · subst hi0
    have hr0 : r = 0 := bifState_snd_eq_zero_of ⟨⟨0, hi⟩, ⟨r, hr⟩⟩ (by dsimp; omega)
    exact Or.inl (bifState_ext rfl hr0)
  · by_cases hle : i ≤ 2 * k
    · have hr0 : r = 0 := bifState_snd_eq_zero_of ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ (by dsimp; omega)
      exact Or.inr (Or.inl ⟨i, Nat.pos_of_ne_zero hi0, hle, bifState_ext rfl hr0⟩)
    · let m : ℕ := (i - (2 * k + 1)) / 2
      have hm : m < k := by omega
      by_cases hev : (i - (2 * k + 1)) % 2 = 0
      · have hr2 : r < 2 := bifState_snd_lt_two_of ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ (by dsimp; omega) hev
        by_cases hr0 : r = 0
        · exact Or.inr (Or.inr (Or.inl ⟨m, hm,
            bifState_ext (by dsimp [evenState0, mkState0]; omega) hr0⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm,
            bifState_ext (by dsimp [evenState1]; omega) (by dsimp [evenState1]; omega)⟩)))
      · have hr0 : r = 0 := bifState_snd_eq_zero_of ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ (by dsimp; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hm,
          bifState_ext (by dsimp [oddState0, mkState0]; omega) hr0⟩)))

private noncomputable def realA (k : ℕ) : Matrix (BifState k) (BifState k) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if (singleBifurcationExtension k).isHetero p.1 = true ∧ p.2.1 ≠ q.2.1 then
        (((p.1.1 - (2 * k + 1)) / 2 + 1 : ℕ) : ℝ)
      else 0
    else
      if ((singleBifurcationExtension k).toStructuredSystem
          (singleBifurcationNetwork k)).aMask p q then 1 else 0

private def realB (k : ℕ) : Matrix (BifState k) (Fin 1) ℝ :=
  Matrix.of fun p _ ↦ if p.1.1 = 0 then 1 else 0

private def realC (k : ℕ) : Matrix (Fin (4 * k + 1)) (BifState k) ℝ :=
  Matrix.of fun i q ↦
    if i = q.1 ∧ q.2.1 = (singleBifurcationExtension k).subsysDim i then 1 else 0

private lemma isRealization_realAB (k : ℕ) :
    ((singleBifurcationExtension k).toStructuredSystem
      (singleBifurcationNetwork k)).IsRealization (realA k) (realB k) := by
  refine ⟨fun p q hpq ↦ ?_, fun p s hps ↦ ?_⟩
  · dsimp [realA]
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨i, r⟩; rcases q with ⟨j, c⟩
      dsimp at h1; subst h1
      rw [bifExt_aMask_eq] at hpq
      simp only [↓reduceDIte] at hpq
      simp only [↓reduceIte]
      split_ifs with hhet
      · have hintra : (singleBifurcationExtension k).intraMask i r c = true := by
          simpa [singleBifurcationExtension] using hhet.1
        simp [hhet.1, hintra] at hpq
      · rfl
    · rw [bifExt_aMask_eq] at hpq
      simp only [h1, ↓reduceDIte] at hpq
      simp only [h1, ↓reduceIte]
      rw [bifExt_aMask_eq]
      simp [h1, hpq]
  · dsimp [realB]
    rw [bifExt_bMask_eq] at hps
    have hp0 : p.1.1 ≠ 0 := by
      intro hp0
      have hp1 : p.1 = 0 := Fin.ext hp0
      simp [singleBifurcationNetwork, singleBifurcationExtension, hp1] at hps
    simp [hp0]

private lemma isOutputMatrix_realC (k : ℕ) :
    ((singleBifurcationExtension k).toStructuredSystem
      (singleBifurcationNetwork k)).IsOutputMatrix (realC k) := by
  intro i
  rw [bifExt_cSpec_eq]
  split_ifs with h0
  · intro q
    by_cases hij : i = q.1
    · subst hij
      have hr0 : q.2.1 = 0 :=
        Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq q.2.isLt (congrArg (· + 1) h0))
      simp [realC, h0, hr0]
    · simp [realC, hij]
  · intro q hq
    have hij : i ≠ q.1 := by simpa using hq
    simp [realC, hij]

private lemma realC_mul_transpose (k : ℕ) :
    realC k * (realC k).transpose = (1 : Matrix (Fin (4 * k + 1)) (Fin (4 * k + 1)) ℝ) := by
  ext i j; rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single ⟨i, ⟨(singleBifurcationExtension k).subsysDim i, Nat.lt_succ_self _⟩⟩]
    · simp [realC]
    · intro q _ hne
      have : ¬ (i = q.1 ∧ q.2.1 = (singleBifurcationExtension k).subsysDim i) :=
        fun ⟨h1, h2⟩ ↦ hne (bifState_ext (congrArg Fin.val h1.symm) h2)
      simp [realC, this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [Matrix.one_apply, hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hiq : i = q.1
    · have hjq : j ≠ q.1 := fun h ↦ hij (hiq.trans h.symm); simp [realC, hjq]
    · simp [realC, hiq]

private lemma realC_rank (k : ℕ) : (realC k).rank = Fintype.card (Fin (4 * k + 1)) := by
  refine le_antisymm (realC k).rank_le_card_height ?_
  have h1 : (1 : Matrix (Fin (4 * k + 1)) (Fin (4 * k + 1)) ℝ).rank ≤ (realC k).rank := by
    rw [← realC_mul_transpose k]; exact Matrix.rank_mul_le_left _ _
  simpa [Matrix.rank_one] using h1

private lemma realA_offdiag_apply {k : ℕ} {p q : BifState k} (hne : p.1 ≠ q.1) :
    realA k p q =
      if (singleBifurcationNetwork k).adj q.1 p.1 &&
          (singleBifurcationExtension k).interMask p.1 q.1 p.2 q.2 then 1 else 0 := by
  dsimp [realA]
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, bifExt_aMask_eq]
  simp only [hne, ↓reduceDIte]

private lemma realA_offdiag_one {k : ℕ} {p q : BifState k} (hne : p.1 ≠ q.1)
    (ha : (singleBifurcationNetwork k).adj q.1 p.1 = true)
    (hm : (singleBifurcationExtension k).interMask p.1 q.1 p.2 q.2 = true) :
    realA k p q = 1 := by
  rw [realA_offdiag_apply hne, ha, hm]; rfl

private lemma realA_diag_block {k m : ℕ} (p q : BifState k)
    (hpq : p.1 = q.1) (hp1 : p.1.1 = 2 * k + 1 + 2 * m) (hne : p.2.1 ≠ q.2.1) :
    realA k p q = ((m + 1 : ℕ) : ℝ) := by
  have hhet : (singleBifurcationExtension k).isHetero p.1 = true := by
    dsimp only [singleBifurcationExtension]; rw [decide_eq_true_eq]; omega
  dsimp only [realA]
  rw [Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ (h hpq).elim,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨hhet, hne⟩).elim]
  congr 2; omega

private lemma realA_eq_zero_of {k : ℕ} {q p : BifState k}
    (hdiag : q.1 = p.1 → (singleBifurcationExtension k).isHetero p.1 = false ∨ q.2.1 = p.2.1)
    (hoff : q.1 ≠ p.1 → (singleBifurcationNetwork k).adj p.1 q.1 = false ∨
      (singleBifurcationExtension k).interMask q.1 p.1 q.2 p.2 = false) :
    realA k q p = 0 := by
  by_cases h1 : q.1 = p.1
  · dsimp [realA]; simp only [h1, ↓reduceIte]
    rcases hdiag h1 with hh | he
    · simp [hh]
    · simp [he]
  · rw [realA_offdiag_apply h1]
    rcases hoff h1 with ha | hm
    · simp [ha]
    · simp [hm]

private lemma sum_bifState_single {k : ℕ} (v : BifState k → ℂ) (p q₀ : BifState k)
    (hzero : ∀ q, q ≠ q₀ → realA k q p = 0) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) p = ((realA k q₀ p : ℝ) : ℂ) * v q₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
  rw [Finset.sum_eq_single_of_mem q₀ (Finset.mem_univ q₀) fun q _ hq ↦ by simp [hzero q hq]]
  rfl

private lemma sum_bifState_two {k : ℕ} (v : BifState k → ℂ) (p q₁ q₂ : BifState k) (hne : q₂ ≠ q₁)
    (hzero : ∀ q, q ≠ q₁ → q ≠ q₂ → realA k q p = 0) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) p =
      ((realA k q₁ p : ℝ) : ℂ) * v q₁ + ((realA k q₂ p : ℝ) : ℂ) * v q₂ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q₂⟩),
    Finset.sum_eq_zero, add_zero]
  · rfl
  · intro q hq
    have h2 := (Finset.mem_erase.mp hq).1
    have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    simp [hzero q h1 h2]

private lemma sum_bifState_zero {k : ℕ} (v : BifState k → ℂ) (p : BifState k)
    (hzero : ∀ q, realA k q p = 0) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) p = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
  exact Finset.sum_eq_zero fun q _ ↦ by simp [hzero q]

private lemma realA_transpose_mulVec_root {k : ℕ} (hk : 1 ≤ k) (v : BifState k → ℂ) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) (mkState0 0) =
      v (mkState0 ⟨1, by omega⟩) + v (evenState1 k 0 hk) := by
  have hne : evenState1 k 0 hk ≠ mkState0 ⟨1, by omega⟩ := by
    intro h; have := congrArg (fun q ↦ q.1.1) h; simp [evenState1, mkState0] at this; omega
  rw [sum_bifState_two v _ _ _ hne]
  · have h1 : realA k (mkState0 ⟨1, by omega⟩) (mkState0 0) = 1 :=
      realA_offdiag_one (by simp [mkState0, Fin.ext_iff])
        ((singleBifurcationNetwork_adj_iff k _ _).mpr (Or.inl ⟨by simp [mkState0]; omega, by
          simp [mkState0]⟩))
        (interMask_left _ _ (by simp [mkState0]; omega) (by simp [mkState0]))
    have h2 : realA k (evenState1 k 0 hk) (mkState0 0) = 1 :=
      realA_offdiag_one (by simp [evenState1, mkState0, Fin.ext_iff])
        ((singleBifurcationNetwork_adj_iff k _ _).mpr
          (Or.inr (Or.inl ⟨by simp [mkState0], hk, by simp [evenState1]⟩)))
        (by rw [interMask_root_right _ _ (by simp [mkState0]) (by simp [evenState1])]; rfl)
    rw [h1, h2]; simp
  · intro q hq1 hq2
    refine realA_eq_zero_of (fun _ ↦ Or.inl (by
        dsimp only [singleBifurcationExtension, mkState0]
        rw [Fin.val_zero, decide_eq_false_iff_not]; omega))
      fun _ ↦ ?_
    by_cases ha : (singleBifurcationNetwork k).adj (mkState0 0).1 q.1 = true
    · rw [singleBifurcationNetwork_adj_iff] at ha
      simp only [mkState0, Fin.val_zero] at ha
      rcases ha with ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨hge, _⟩
      · exfalso; apply hq1
        exact bifState_ext (by simpa [mkState0] using h1)
          (bifState_snd_eq_zero_of q (by omega))
      · right; by_contra hm
        have hm' := interMask_root_right q.2 (mkState0 0).2 (by simp [mkState0]) h2
        rw [hm'] at hm
        have hq21 : q.2.1 = 1 := by
          by_contra hq_ne
          exact hm (decide_eq_false fun ⟨hq1', _⟩ ↦ hq_ne hq1')
        exact hq2 (bifState_ext (by dsimp [evenState1]; omega)
          (by dsimp [evenState1]; exact hq21))
      · omega
    · exact Or.inl (Bool.eq_false_iff.mpr ha)

private lemma realA_transpose_mulVec_left {k s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < 2 * k)
    (v : BifState k → ℂ) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) (mkState0 ⟨s, by omega⟩) =
      v (mkState0 ⟨s + 1, by omega⟩) := by
  rw [sum_bifState_single v _ (mkState0 ⟨s + 1, by omega⟩)]
  · have h1 : realA k (mkState0 ⟨s + 1, by omega⟩) (mkState0 ⟨s, by omega⟩) = 1 :=
      realA_offdiag_one (by simp [mkState0, Fin.ext_iff])
        ((singleBifurcationNetwork_adj_iff k _ _).mpr (Or.inl ⟨hs2, rfl⟩))
        (interMask_left _ _ hs2 rfl)
    rw [h1]; simp
  · intro q hq
    refine realA_eq_zero_of (fun h ↦ Or.inl (by
        dsimp only [singleBifurcationExtension, mkState0] at h ⊢
        rw [decide_eq_false_iff_not]; omega))
      fun _ ↦ Or.inl (Bool.eq_false_iff.mpr fun ha ↦ ?_)
    rw [singleBifurcationNetwork_adj_iff] at ha
    rcases ha with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨hge, _⟩
    · apply hq
      exact bifState_ext (by simpa [mkState0] using h1) (bifState_snd_eq_zero_of q (by omega))
    · dsimp [mkState0] at h0; omega
    · dsimp [mkState0] at hge; omega

private lemma realA_transpose_mulVec_left_leaf {k : ℕ} (v : BifState k → ℂ) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) (mkState0 ⟨2 * k, by omega⟩) = 0 := by
  refine sum_bifState_zero v _ fun q ↦ realA_eq_zero_of
    (fun h ↦ Or.inl (by
      dsimp only [singleBifurcationExtension, mkState0] at h ⊢
      rw [decide_eq_false_iff_not]; omega))
    fun _ ↦ Or.inl (Bool.eq_false_iff.mpr fun ha ↦ ?_)
  rw [singleBifurcationNetwork_adj_iff] at ha
  dsimp [mkState0] at ha; omega

private lemma realA_transpose_mulVec_even0 {k m : ℕ} (hm : m < k) (v : BifState k → ℂ) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) (evenState0 k m hm) =
      ((m + 1 : ℕ) : ℂ) * v (evenState1 k m hm) := by
  rw [sum_bifState_single v _ (evenState1 k m hm)]
  · have h1 : realA k (evenState1 k m hm) (evenState0 k m hm) = ((m + 1 : ℕ) : ℝ) :=
      realA_diag_block _ _ rfl rfl (by simp [evenState1, evenState0, mkState0])
    rw [h1]; simp
  · intro q hq
    refine realA_eq_zero_of (fun h ↦ ?_) fun _ ↦ ?_
    · right; by_contra hne
      have hq_val : q.1.1 = 2 * k + 1 + 2 * m := congrArg Fin.val h
      have hlt := bifState_snd_lt_two_of q (by omega) (by omega)
      dsimp [evenState0, mkState0] at hne
      exact hq (bifState_ext (by dsimp [evenState1]; omega) (by dsimp [evenState1]; omega))
    · by_cases ha : (singleBifurcationNetwork k).adj (evenState0 k m hm).1 q.1 = true
      · right; rw [singleBifurcationNetwork_adj_iff] at ha; dsimp [evenState0, mkState0] at ha
        rw [interMask_even_odd q.2 (evenState0 k m hm).2
          (by dsimp [evenState0, mkState0]; omega)
          (by dsimp [evenState0, mkState0]; omega)
          (by dsimp [evenState0, mkState0]; omega)]
        dsimp [evenState0, mkState0]; simp
      · exact Or.inl (Bool.eq_false_iff.mpr ha)

private lemma realA_transpose_mulVec_even1 {k m : ℕ} (hm : m < k) (v : BifState k → ℂ) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) (evenState1 k m hm) =
      ((m + 1 : ℕ) : ℂ) * v (evenState0 k m hm) + v (oddState0 k m hm) := by
  have hne : oddState0 k m hm ≠ evenState0 k m hm := by
    intro h; have := congrArg (fun q ↦ q.1.1) h; simp [oddState0, evenState0, mkState0] at this
  rw [sum_bifState_two v _ _ _ hne]
  · have h1 : realA k (evenState0 k m hm) (evenState1 k m hm) = ((m + 1 : ℕ) : ℝ) :=
      realA_diag_block _ _ rfl rfl (by simp [evenState0, evenState1, mkState0])
    have h2 : realA k (oddState0 k m hm) (evenState1 k m hm) = 1 :=
      realA_offdiag_one (by simp [oddState0, evenState1, mkState0, Fin.ext_iff])
        ((singleBifurcationNetwork_adj_iff k _ _).mpr
          (Or.inr (Or.inr ⟨by dsimp [evenState1]; omega, by dsimp [evenState1]; omega,
            by dsimp [oddState0, mkState0, evenState1]; omega⟩)))
        (by rw [interMask_even_odd _ _ (by dsimp [evenState1]; omega)
              (by dsimp [evenState1]; omega) (by dsimp [oddState0, mkState0, evenState1]; omega)]
            rfl)
    rw [h1, h2]; simp
  · intro q hq1 hq2
    refine realA_eq_zero_of (fun h ↦ ?_) fun _ ↦ Or.inl (Bool.eq_false_iff.mpr fun ha ↦ ?_)
    · right; by_contra hne01
      have hq_val : q.1.1 = 2 * k + 1 + 2 * m := congrArg Fin.val h
      have hlt := bifState_snd_lt_two_of q (by omega) (by omega)
      dsimp [evenState1] at hne01
      exact hq1 (bifState_ext (by dsimp [evenState0, mkState0]; omega)
        (by dsimp [evenState0, mkState0]; omega))
    · rw [singleBifurcationNetwork_adj_iff] at ha; dsimp [evenState1] at ha
      have hq_val : q.1.1 = 2 * k + 2 + 2 * m := by omega
      exact hq2 (bifState_ext (by dsimp [oddState0, mkState0]; omega)
        (bifState_snd_eq_zero_of q (by omega)))

private lemma realA_transpose_mulVec_odd0 {k m : ℕ} (hm : m < k) (v : BifState k → ℂ) :
    (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) (oddState0 k m hm) =
      if h : m + 1 < k then v (evenState1 k (m + 1) h) else 0 := by
  by_cases hnext : m + 1 < k
  · simp only [hnext, ↓reduceDIte]
    rw [sum_bifState_single v _ (evenState1 k (m + 1) hnext)]
    · have h1 : realA k (evenState1 k (m + 1) hnext) (oddState0 k m hm) = 1 :=
        realA_offdiag_one (by simp [evenState1, oddState0, mkState0, Fin.ext_iff]; omega)
          ((singleBifurcationNetwork_adj_iff k _ _).mpr
            (Or.inr (Or.inr ⟨by dsimp [oddState0, mkState0]; omega,
              by dsimp [oddState0, mkState0]; omega,
              by dsimp [evenState1, oddState0, mkState0]; omega⟩)))
          (by rw [interMask_odd_even _ _ (by dsimp [oddState0, mkState0]; omega)
                (by dsimp [oddState0, mkState0]; omega)
                (by dsimp [evenState1, oddState0, mkState0]; omega)]
              rfl)
      rw [h1]; simp
    · intro q hq
      refine realA_eq_zero_of (fun h ↦ Or.inl (by
          dsimp only [singleBifurcationExtension, oddState0, mkState0] at h ⊢
          rw [decide_eq_false_iff_not]; omega)) fun _ ↦ ?_
      by_cases ha : (singleBifurcationNetwork k).adj (oddState0 k m hm).1 q.1 = true
      · right; rw [singleBifurcationNetwork_adj_iff] at ha; dsimp [oddState0, mkState0] at ha
        have hq_val : q.1.1 = 2 * k + 1 + 2 * (m + 1) := by omega
        rw [interMask_odd_even q.2 (oddState0 k m hm).2
          (by dsimp [oddState0, mkState0]; omega)
          (by dsimp [oddState0, mkState0]; omega)
          (by dsimp [oddState0, mkState0]; omega)]
        by_contra hm_mask
        have hq1 : q.2.1 = 1 := by
          by_contra hq_ne
          exact hm_mask (decide_eq_false fun ⟨hq1', _⟩ ↦ hq_ne hq1')
        exact hq (bifState_ext (by dsimp [evenState1]; omega) (by dsimp [evenState1]; exact hq1))
      · exact Or.inl (Bool.eq_false_iff.mpr ha)
  · simp only [hnext, ↓reduceDIte]
    refine sum_bifState_zero v _ fun q ↦ realA_eq_zero_of
      (fun h ↦ Or.inl (by
        dsimp only [singleBifurcationExtension, oddState0, mkState0] at h ⊢
        rw [decide_eq_false_iff_not]; omega))
      fun _ ↦ Or.inl (Bool.eq_false_iff.mpr fun ha ↦ ?_)
    rw [singleBifurcationNetwork_adj_iff] at ha; dsimp [oddState0, mkState0] at ha; omega

private lemma realB_transpose_mulVec_zero (k : ℕ) (v : BifState k → ℂ) :
    (((realB k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) 0 = v (mkState0 0) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
  rw [Finset.sum_eq_single_of_mem (mkState0 0) (Finset.mem_univ _)]
  · simp [realB, mkState0]
  · intro q _ hne
    have hq : q.1 ≠ 0 := fun h0 ↦ hne (bifState_ext
      (congrArg Fin.val (by simpa [mkState0] using h0))
      (bifState_snd_eq_zero_of q (by have hq0 : q.1.1 = 0 := congrArg Fin.val h0; omega)))
    simp [realB, hq]

private lemma jordan_vanish_right_zero {k : ℕ} (w u : BifState k → ℂ)
    (heq_w : ∀ p, (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ w) p = 0)
    (heq_u : ∀ p, w p = -(((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ u) p) :
    ∀ m (hm : m < k),
      w (evenState0 k m hm) = 0 ∧ w (evenState1 k m hm) = 0 ∧ w (oddState0 k m hm) = 0 := by
  have hw1 : ∀ m (hm : m < k), w (evenState1 k m hm) = 0 := by
    intro m hm
    have h := heq_w (evenState0 k m hm); rw [realA_transpose_mulVec_even0 hm] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have hw0_odd : ∀ d : ℕ, ∀ m (hm : m < k), k - m ≤ d →
      w (evenState0 k m hm) = 0 ∧ w (oddState0 k m hm) = 0 := by
    intro d
    induction d with
    | zero => intro m hm hle; omega
    | succ d ih =>
      intro m hm hle
      have hw_odd : w (oddState0 k m hm) = 0 := by
        have hu_odd := heq_u (oddState0 k m hm); rw [realA_transpose_mulVec_odd0 hm] at hu_odd
        by_cases hnext : m + 1 < k
        · simp only [hnext, ↓reduceDIte] at hu_odd
          have hu_e0 := heq_u (evenState0 k (m + 1) hnext)
          rw [realA_transpose_mulVec_even0 hnext, (ih (m + 1) hnext (by omega)).1] at hu_e0
          have hne : ((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hu1 : u (evenState1 k (m + 1) hnext) = 0 :=
            (mul_eq_zero.mp (neg_eq_zero.mp hu_e0.symm)).resolve_left hne
          simpa [hu1] using hu_odd
        · simp only [hnext, ↓reduceDIte, neg_zero] at hu_odd; exact hu_odd
      have hw_e0 : w (evenState0 k m hm) = 0 := by
        have h := heq_w (evenState1 k m hm)
        rw [realA_transpose_mulVec_even1 hm, hw_odd, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      exact ⟨hw_e0, hw_odd⟩
  intro m hm
  exact ⟨(hw0_odd k m hm (Nat.sub_le k m)).1, hw1 m hm, (hw0_odd k m hm (Nat.sub_le k m)).2⟩

private lemma jordan_vanish_right_nz {k : ℕ} {μ : ℂ} (hμ : μ ≠ 0) (w u : BifState k → ℂ)
    (heq_w : ∀ p, (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ w) p = μ * w p)
    (heq_u : ∀ p, w p = μ * u p - (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ u) p) :
    ∀ m (hm : m < k),
      w (evenState0 k m hm) = 0 ∧ w (evenState1 k m hm) = 0 ∧ w (oddState0 k m hm) = 0 := by
  have hmain : ∀ d : ℕ, ∀ m (hm : m < k), k - m ≤ d →
      (w (evenState0 k m hm) = 0 ∧ w (evenState1 k m hm) = 0 ∧ w (oddState0 k m hm) = 0) ∧
      ((∀ j (hj : j < k), m ≤ j → μ ^ 2 ≠ ((j + 1 : ℕ) : ℂ) ^ 2) →
        u (evenState0 k m hm) = 0 ∧ u (evenState1 k m hm) = 0 ∧ u (oddState0 k m hm) = 0) := by
    intro d
    induction d with
    | zero => intro m hm hle; omega
    | succ d ih =>
      intro m hm hle
      have hw_odd : w (oddState0 k m hm) = 0 := by
        have h := heq_w (oddState0 k m hm); rw [realA_transpose_mulVec_odd0 hm] at h
        by_cases hnext : m + 1 < k
        · simp only [hnext, ↓reduceDIte, (ih (m + 1) hnext (by omega)).1.2.1] at h
          exact (mul_eq_zero.mp h.symm).resolve_left hμ
        · simp only [hnext, ↓reduceDIte] at h; exact (mul_eq_zero.mp h.symm).resolve_left hμ
      have he0 := heq_w (evenState0 k m hm); rw [realA_transpose_mulVec_even0 hm] at he0
      have he1 := heq_w (evenState1 k m hm)
      rw [realA_transpose_mulVec_even1 hm, hw_odd, add_zero] at he1
      let μm : ℂ := ((m + 1 : ℕ) : ℂ)
      by_cases hsq : μ ^ 2 = μm ^ 2
      · have hnext_u1 : ∀ hnext : m + 1 < k, u (evenState1 k (m + 1) hnext) = 0 := fun hnext ↦
          ((ih (m + 1) hnext (by omega)).2 fun j hj hmj hbad ↦ by
            have hcast : ((j + 1 : ℕ) : ℂ) ^ 2 = ((m + 1 : ℕ) : ℂ) ^ 2 := hbad.symm.trans hsq
            norm_cast at hcast; nlinarith).2.1
        have hu_odd : u (oddState0 k m hm) = 0 := by
          have hu := heq_u (oddState0 k m hm); rw [realA_transpose_mulVec_odd0 hm, hw_odd] at hu
          by_cases hnext : m + 1 < k
          · simp only [hnext, ↓reduceDIte, hnext_u1 hnext, sub_zero] at hu
            exact (mul_eq_zero.mp hu.symm).resolve_left hμ
          · simp only [hnext, ↓reduceDIte, sub_zero] at hu
            exact (mul_eq_zero.mp hu.symm).resolve_left hμ
        have hu0 := heq_u (evenState0 k m hm); rw [realA_transpose_mulVec_even0 hm] at hu0
        have hu1 := heq_u (evenState1 k m hm)
        rw [realA_transpose_mulVec_even1 hm, hu_odd, add_zero] at hu1
        have h2μ : 2 * μ * w (evenState0 k m hm) = 0 := by
          have h01 : μ * w (evenState0 k m hm) + μm * w (evenState1 k m hm) =
              (μ ^ 2 - μm ^ 2) * u (evenState0 k m hm) := by linear_combination μ * hu0 + μm * hu1
          rw [hsq, sub_self, zero_mul] at h01
          linear_combination h01 - he0
        have hw0 : w (evenState0 k m hm) = 0 :=
          (mul_eq_zero.mp h2μ).resolve_left (mul_ne_zero two_ne_zero hμ)
        have hw1 : w (evenState1 k m hm) = 0 := by
          rw [hw0, mul_zero] at he1; exact (mul_eq_zero.mp he1.symm).resolve_left hμ
        exact ⟨⟨hw0, hw1, hw_odd⟩, fun hfor ↦ (hfor m hm le_rfl hsq).elim⟩
      · have hdiff_ne : μ ^ 2 - μm ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
        have hprod0 : (μ ^ 2 - μm ^ 2) * w (evenState0 k m hm) = 0 := by
          linear_combination μ * he0.symm + μm * he1.symm
        have hw0 : w (evenState0 k m hm) = 0 := (mul_eq_zero.mp hprod0).resolve_left hdiff_ne
        have hw1 : w (evenState1 k m hm) = 0 := by
          rw [hw0, mul_zero] at he1; exact (mul_eq_zero.mp he1.symm).resolve_left hμ
        refine ⟨⟨hw0, hw1, hw_odd⟩, fun hfor ↦ ?_⟩
        have hu_odd : u (oddState0 k m hm) = 0 := by
          have hu := heq_u (oddState0 k m hm); rw [realA_transpose_mulVec_odd0 hm, hw_odd] at hu
          by_cases hnext : m + 1 < k
          · have hnext_u1 :=
              ((ih (m + 1) hnext (by omega)).2 fun j hj hmj ↦ hfor j hj (by omega)).2.1
            simp only [hnext, ↓reduceDIte, hnext_u1, sub_zero] at hu
            exact (mul_eq_zero.mp hu.symm).resolve_left hμ
          · simp only [hnext, ↓reduceDIte, sub_zero] at hu
            exact (mul_eq_zero.mp hu.symm).resolve_left hμ
        have hu0 := heq_u (evenState0 k m hm); rw [realA_transpose_mulVec_even0 hm, hw0] at hu0
        have hu1 := heq_u (evenState1 k m hm)
        rw [realA_transpose_mulVec_even1 hm, hw1, hu_odd, add_zero] at hu1
        have hu0_eq : u (evenState0 k m hm) = 0 :=
          (mul_eq_zero.mp (show (μ ^ 2 - μm ^ 2) * u _ = 0 by
            linear_combination -(μ * hu0) - μm * hu1)).resolve_left hdiff_ne
        have hu1_eq : u (evenState1 k m hm) = 0 :=
          (mul_eq_zero.mp (show μ * u _ = 0 by
            linear_combination -hu1 + μm * hu0_eq)).resolve_left hμ
        exact ⟨hu0_eq, hu1_eq, hu_odd⟩
  intro m hm; exact (hmain k m hm (Nat.sub_le k m)).1

private lemma left_branch_vanish_of_eig {k : ℕ} {μ : ℂ} (hμ : μ ≠ 0) (v : BifState k → ℂ)
    (heq : ∀ p, (((realA k).map (algebraMap ℝ ℂ)).transpose *ᵥ v) p = μ * v p) :
    ∀ d : ℕ, ∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k), 2 * k - i ≤ d →
      v (mkState0 ⟨i, by omega⟩) = 0 := by
  intro d
  induction d with
  | zero =>
    intro i hi1 hi2 hle
    have hi_eq : i = 2 * k := by omega
    subst hi_eq
    have h := heq (mkState0 ⟨2 * k, by omega⟩); rw [realA_transpose_mulVec_left_leaf] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hμ
  | succ d ih =>
    intro i hi1 hi2 hle
    by_cases hilt : i < 2 * k
    · have h := heq (mkState0 ⟨i, by omega⟩)
      rw [realA_transpose_mulVec_left hi1 hilt, ih (i + 1) (by omega) hilt (by omega)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hμ
    · have hi_eq : i = 2 * k := by omega
      subst hi_eq
      have h := heq (mkState0 ⟨2 * k, by omega⟩); rw [realA_transpose_mulVec_left_leaf] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hμ

private lemma nontrivialJordan_inf_kerB_le_rangeC {k : ℕ} (hk : 1 ≤ k) :
    let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
    nontrivialJordanEigenvectorSubspace ((realA k).map φ) ⊓
        LinearMap.ker ((realB k).map φ).transpose.mulVecLin ≤
      LinearMap.range ((realC k).map φ).transpose.mulVecLin := by
  intro φ
  let L : Submodule ℂ (BifState k → ℂ) :=
    { carrier := {w | ∀ p : BifState k, p.1.1 ≠ 0 → w p = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb p hp ↦ by simp [ha p hp, hb p hp]
      smul_mem' := fun c _ ha p hp ↦ by simp [ha p hp] }
  have hNJ_le : nontrivialJordanEigenvectorSubspace ((realA k).map φ) ≤ L := by
    rw [nontrivialJordanEigenvectorSubspace_def]
    refine iSup_le fun μ ↦ ?_
    rintro w ⟨hw_ker, u, hu⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw_ker
    rw [Matrix.mulVecLin_apply] at hu
    have heq_w : ∀ p, (((realA k).map φ).transpose *ᵥ w) p = μ * w p := fun p ↦ by
      have hp := congrFun hw_ker p
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hp
      exact hp.symm
    have heq_u : ∀ p, ((μ • (1 : Matrix _ _ ℂ) - ((realA k).map φ).transpose) *ᵥ u) p =
        μ * u p - (((realA k).map φ).transpose *ᵥ u) p := fun p ↦ by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hright : ∀ m (hm : m < k),
        w (evenState0 k m hm) = 0 ∧ w (evenState1 k m hm) = 0 ∧ w (oddState0 k m hm) = 0 := by
      by_cases hμ : μ = 0
      · subst hμ
        exact jordan_vanish_right_zero w u
          (fun p ↦ by have h := heq_w p; rw [zero_mul] at h; exact h)
          (fun p ↦ by rw [← hu, heq_u p, zero_mul, zero_sub])
      · exact jordan_vanish_right_nz hμ w u heq_w (fun p ↦ hu ▸ heq_u p)
    have hleft : ∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k), w (mkState0 ⟨i, by omega⟩) = 0 := by
      by_cases hμ : μ = 0
      · subst hμ; intro i hi1 hi2; rcases i with _ | r; · omega
        by_cases hr0 : r = 0
        · subst hr0
          have h0 := heq_w (mkState0 0)
          rw [realA_transpose_mulVec_root hk, (hright 0 hk).2.1, add_zero, zero_mul] at h0
          exact h0
        · have hr := heq_w (mkState0 ⟨r, by omega⟩)
          rw [realA_transpose_mulVec_left (Nat.pos_of_ne_zero hr0) (by omega), zero_mul] at hr
          exact hr
      · intro i hi1 hi2
        exact left_branch_vanish_of_eig hμ w heq_w (2 * k) i hi1 hi2 (Nat.sub_le (2 * k) i)
    intro p hp
    rcases bifState_cases p with h0 | ⟨i, hi1, hi2, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ |
        ⟨m, hm, rfl⟩
    · exfalso; apply hp; simp [h0, mkState0]
    · exact hleft i hi1 hi2
    · exact (hright m hm).1
    · exact (hright m hm).2.1
    · exact (hright m hm).2.2
  intro w ⟨hwJ, hwB⟩
  have hw0 : w (mkState0 0) = 0 := by
    have hB0 := congrFun (LinearMap.mem_ker.mp hwB) 0
    rwa [Matrix.mulVecLin_apply, realB_transpose_mulVec_zero] at hB0
  have hw_eq : w = 0 := by
    ext p
    by_cases hp : p.1.1 = 0
    · have hp_eq : p = mkState0 0 :=
        bifState_ext (by simpa [mkState0] using hp) (bifState_snd_eq_zero_of p (by omega))
      rw [hp_eq, hw0, Pi.zero_apply]
    · exact hNJ_le hwJ p hp
  rw [hw_eq]; exact Submodule.zero_mem _

private lemma zero_isUncontrollableEigenvalue {k : ℕ} (hk : 1 ≤ k) :
    let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
    IsUncontrollableEigenvalue ((realA k).map φ) ((realB k).map φ) 0 := by
  intro φ; rw [isUncontrollableEigenvalue_iff_exists_left_eigenvector]
  let v : BifState k → ℂ := fun p ↦
    if p = evenState0 k 0 hk then 1 else if p = oddState0 k 0 hk then -1 else 0
  have hne_left : ∀ i (hi : i ≤ 2 * k), v (mkState0 ⟨i, by omega⟩) = 0 := fun i hi ↦ by
    have h1 : mkState0 (k := k) ⟨i, by omega⟩ ≠ evenState0 k 0 hk := fun h ↦ by
      have := congrArg (fun q ↦ q.1.1) h; simp [mkState0, evenState0] at this; omega
    have h2 : mkState0 (k := k) ⟨i, by omega⟩ ≠ oddState0 k 0 hk := fun h ↦ by
      have := congrArg (fun q ↦ q.1.1) h; simp [mkState0, oddState0] at this; omega
    simp [v, h1, h2]
  have hne_e1 : ∀ m (hm : m < k), v (evenState1 k m hm) = 0 := fun m hm ↦ by
    have h1 : evenState1 k m hm ≠ evenState0 k 0 hk := fun h ↦ by
      have := congrArg (fun q ↦ q.2.1) h; simp [evenState1, evenState0, mkState0] at this
    have h2 : evenState1 k m hm ≠ oddState0 k 0 hk := fun h ↦ by
      have := congrArg (fun q ↦ q.2.1) h; simp [evenState1, oddState0, mkState0] at this
    simp [v, h1, h2]
  refine ⟨v, fun h0 ↦ by have := congrFun h0 (evenState0 k 0 hk); simp [v] at this, ?_, ?_⟩
  · rw [zero_smul]; ext p; rw [Pi.zero_apply]
    rcases bifState_cases p with rfl | ⟨i, hi1, hi2, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ |
        ⟨m, hm, rfl⟩
    · rw [realA_transpose_mulVec_root hk, hne_left 1 (by omega), hne_e1 0 hk, add_zero]
    · rcases Nat.lt_or_eq_of_le hi2 with hilt | rfl
      · rw [realA_transpose_mulVec_left hi1 hilt, hne_left (i + 1) (by omega)]
      · exact realA_transpose_mulVec_left_leaf v
    · rw [realA_transpose_mulVec_even0 hm, hne_e1 m hm, mul_zero]
    · rw [realA_transpose_mulVec_even1 hm]
      rcases eq_or_ne m 0 with rfl | hm0
      · have hne : oddState0 k 0 hk ≠ evenState0 k 0 hk := fun h ↦ by
          have := congrArg (fun q ↦ q.1.1) h; simp [oddState0, evenState0, mkState0] at this
        simp [v, hne]
      · have h1 : evenState0 k m hm ≠ evenState0 k 0 hk := fun h ↦ by
          have := congrArg (fun q ↦ q.1.1) h; simp [evenState0, mkState0] at this; omega
        have h2 : evenState0 k m hm ≠ oddState0 k 0 hk := fun h ↦ by
          have := congrArg (fun q ↦ q.1.1) h; simp [evenState0, oddState0, mkState0] at this; omega
        have h3 : oddState0 k m hm ≠ evenState0 k 0 hk := fun h ↦ by
          have := congrArg (fun q ↦ q.1.1) h; simp [oddState0, evenState0, mkState0] at this; omega
        have h4 : oddState0 k m hm ≠ oddState0 k 0 hk := fun h ↦ by
          have := congrArg (fun q ↦ q.1.1) h; simp [oddState0, mkState0] at this; omega
        simp [v, h1, h2, h3, h4]
    · rw [realA_transpose_mulVec_odd0 hm]; split_ifs with hnext
      · exact hne_e1 (m + 1) hnext
      · rfl
  · ext s; rw [Subsingleton.elim s 0, realB_transpose_mulVec_zero, Pi.zero_apply]
    exact hne_left 0 (Nat.zero_le _)

private lemma ne_zero_not_isUncontrollableEigenvalue {k : ℕ} (hk : 1 ≤ k) {μ : ℂ} (hμ : μ ≠ 0) :
    let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
    ¬ IsUncontrollableEigenvalue ((realA k).map φ) ((realB k).map φ) μ := by
  intro φ hunc
  obtain ⟨v, hv0, hvA, hvB⟩ :=
    (isUncontrollableEigenvalue_iff_exists_left_eigenvector _ _ _).mp hunc
  have heq : ∀ p, (((realA k).map φ).transpose *ᵥ v) p = μ * v p := fun p ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hvA p
  have hv_root : v (mkState0 0) = 0 := by
    have hB0 := congrFun hvB 0; rwa [realB_transpose_mulVec_zero] at hB0
  have hv_left := left_branch_vanish_of_eig hμ v heq (2 * k)
  have hv_e1_0 : v (evenState1 k 0 hk) = 0 := by
    have h0 := heq (mkState0 0)
    rw [realA_transpose_mulVec_root hk, hv_root, hv_left 1 le_rfl (by omega) (Nat.sub_le _ _),
      mul_zero, zero_add] at h0
    exact h0
  have hv_e1 : ∀ m (hm : m < k), v (evenState1 k m hm) = 0 := by
    intro m; induction m with
    | zero => intro _; exact hv_e1_0
    | succ m ih =>
      intro hm'; have hm : m < k := Nat.lt_of_succ_lt hm'; have hprev := ih hm
      have he0 := heq (evenState0 k m hm)
      rw [realA_transpose_mulVec_even0 hm, hprev, mul_zero] at he0
      have hv_e0 : v (evenState0 k m hm) = 0 := (mul_eq_zero.mp he0.symm).resolve_left hμ
      have he1 := heq (evenState1 k m hm)
      rw [realA_transpose_mulVec_even1 hm, hv_e0, hprev, mul_zero, zero_add, mul_zero] at he1
      have hodd := heq (oddState0 k m hm)
      rw [realA_transpose_mulVec_odd0 hm] at hodd
      simp only [hm', ↓reduceDIte, he1, mul_zero] at hodd
      exact hodd
  apply hv0; ext p; rw [Pi.zero_apply]
  rcases bifState_cases p with rfl | ⟨i, hi1, hi2, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ |
      ⟨m, hm, rfl⟩
  · exact hv_root
  · exact hv_left i hi1 hi2 (Nat.sub_le _ _)
  · have h := heq (evenState0 k m hm)
    rw [realA_transpose_mulVec_even0 hm, hv_e1 m hm, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hμ
  · exact hv_e1 m hm
  · have he0 := heq (evenState0 k m hm)
    rw [realA_transpose_mulVec_even0 hm, hv_e1 m hm, mul_zero] at he0
    have hv_e0 : v (evenState0 k m hm) = 0 := (mul_eq_zero.mp he0.symm).resolve_left hμ
    have he1 := heq (evenState1 k m hm)
    rw [realA_transpose_mulVec_even1 hm, hv_e0, hv_e1 m hm, mul_zero, zero_add, mul_zero] at he1
    exact he1

private lemma realC_mul_apply {α : Type*} (k : ℕ) (M : Matrix (BifState k) α ℝ)
    (r : Fin (4 * k + 1)) (x : α) :
    (realC k * M) r x =
      M ⟨r, ⟨(singleBifurcationExtension k).subsysDim r, Nat.lt_succ_self _⟩⟩ x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single
    (⟨r, ⟨(singleBifurcationExtension k).subsysDim r, Nat.lt_succ_self _⟩⟩ : BifState k)]
  · simp [realC]
  · intro q _ hne
    have : ¬ (r = q.1 ∧ q.2.1 = (singleBifurcationExtension k).subsysDim r) :=
      fun ⟨h1, h2⟩ ↦ hne (bifState_ext (congrArg Fin.val h1.symm) h2)
    simp [realC, this]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private def colFn (k : ℕ) (c : Fin (4 * k + 1)) : Fin 1 ⊕ BifState k :=
  if hc0 : c.1 = 0 then .inl 0
  else if hcL : c.1 ≤ 2 * k then .inr (mkState0 ⟨c.1 - 1, by omega⟩)
  else if hcE : (c.1 - (2 * k + 1)) % 2 = 0 then .inr (mkState0 c)
  else .inr ⟨⟨c.1 - 1, by omega⟩, ⟨1, by
    rw [subsysDim_eq_one_of (i := ⟨c.1 - 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
    decide⟩⟩

private lemma colFn_injective (k : ℕ) : Function.Injective (colFn k) := by
  intro a b hab
  dsimp only [colFn] at hab
  split_ifs at hab with ha0 haL haE hb0 hbL hbE hb0' hbL' hbE' hb0'' hbL'' hbE'' <;>
    first
    | (cases hab; done)
    | exact absurd (congrArg (fun q : BifState k ↦ q.2.1) (Sum.inr.inj hab))
        (by dsimp [mkState0]; omega)
    | exact Fin.ext (by
        first
        | omega
        | (have h1 := congrArg (fun q : BifState k ↦ q.1.1) (Sum.inr.inj hab)
           dsimp [mkState0] at h1; omega))

private lemma rank_realC_mul_fromCols_eq (k : ℕ) :
    (realC k * Matrix.fromCols (realB k) (realA k)).rank = Fintype.card (Fin (4 * k + 1)) := by
  let M := realC k * Matrix.fromCols (realB k) (realA k)
  refine le_antisymm M.rank_le_card_height ?_
  let T : Matrix (Fin (4 * k + 1)) (Fin (4 * k + 1)) ℝ := M.submatrix id (colFn k)
  have hT_entry : ∀ r c : Fin (4 * k + 1),
      T r c = Matrix.fromCols (realB k) (realA k)
        ⟨r, ⟨(singleBifurcationExtension k).subsysDim r, Nat.lt_succ_self _⟩⟩ (colFn k c) := by
    intro r c
    exact realC_mul_apply k (Matrix.fromCols (realB k) (realA k)) r (colFn k c)
  have hT_low : T.IsLowerTriangular := by
    intro r c hrc; have hlt : r.1 < c.1 := hrc; rw [hT_entry]; dsimp [colFn]
    split_ifs with hc0 hcL hcE
    · omega
    · rw [Matrix.fromCols_apply_inr]
      exact realA_eq_zero_of (fun h ↦ Or.inl (by
          have hr_eq : r.1 = c.1 - 1 := by simpa [mkState0] using congrArg Fin.val h
          dsimp only [singleBifurcationExtension, mkState0]
          rw [decide_eq_false_iff_not]; omega))
        fun _ ↦ Or.inl (Bool.eq_false_iff.mpr fun ha ↦ by
          have := net_adj_lt ha; dsimp [mkState0] at this; omega)
    · rw [Matrix.fromCols_apply_inr]
      exact realA_eq_zero_of (fun h ↦ (Nat.ne_of_lt hlt (congrArg Fin.val h)).elim)
        fun _ ↦ Or.inl (Bool.eq_false_iff.mpr fun ha ↦ by
          have := net_adj_lt ha; dsimp [mkState0] at this; omega)
    · rw [Matrix.fromCols_apply_inr]
      exact realA_eq_zero_of (fun h ↦ Or.inr (by
          have hr_eq : r.1 = c.1 - 1 := congrArg Fin.val h
          exact subsysDim_eq_one_of (by omega) (by omega)))
        fun _ ↦ Or.inl (Bool.eq_false_iff.mpr fun ha ↦ by
          have := net_adj_lt ha; dsimp at this; omega)
  have hT_diag : ∀ c : Fin (4 * k + 1), T.diag c ≠ 0 := by
    intro c; rw [Matrix.diag_apply, hT_entry]; dsimp [colFn]
    split_ifs with hc0 hcL hcE
    · rw [Matrix.fromCols_apply_inl]; have hc0' : c = 0 := Fin.ext hc0; simp [realB, hc0']
    · rw [Matrix.fromCols_apply_inr]
      rw [realA_offdiag_one (by simp [mkState0, Fin.ext_iff]; omega)
        ((singleBifurcationNetwork_adj_iff k _ _).mpr
          (Or.inl ⟨by dsimp [mkState0]; omega, by dsimp [mkState0]; omega⟩))
        (interMask_left _ _ (by dsimp [mkState0]; omega) (by dsimp [mkState0]; omega))]
      exact one_ne_zero
    · rw [Matrix.fromCols_apply_inr]
      have hdim : (singleBifurcationExtension k).subsysDim c = 1 :=
        subsysDim_eq_one_of (by omega) hcE
      have hval := realA_diag_block (m := (c.1 - (2 * k + 1)) / 2)
        ⟨c, ⟨(singleBifurcationExtension k).subsysDim c, Nat.lt_succ_self _⟩⟩ (mkState0 c)
        rfl (by dsimp; omega) (by dsimp [mkState0]; omega)
      rw [hval]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    · rw [Matrix.fromCols_apply_inr]
      have hdim : (singleBifurcationExtension k).subsysDim c = 0 :=
        subsysDim_eq_zero_of (by omega)
      rw [realA_offdiag_one (by simp [Fin.ext_iff]; omega)
        ((singleBifurcationNetwork_adj_iff k _ _).mpr
          (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
        (by rw [interMask_even_odd _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
            exact decide_eq_true_eq.mpr ⟨hdim, rfl⟩)]
      exact one_ne_zero
  have hdet : T.det ≠ 0 := hT_low.det_ne_zero_iff.mpr hT_diag
  let e : Fin (Fintype.card (Fin (4 * k + 1))) ≃ Fin (4 * k + 1) :=
    Equiv.cast (congrArg Fin (Fintype.card_fin _))
  let rEmb : Fin (Fintype.card (Fin (4 * k + 1))) ↪ Fin (4 * k + 1) := e.toEmbedding
  let col : Fin (Fintype.card (Fin (4 * k + 1))) ↪ Fin 1 ⊕ BifState k :=
    ⟨colFn k ∘ e, (colFn_injective k).comp e.injective⟩
  have hdet' : (M.submatrix rEmb col).det ≠ 0 := by
    have heq : M.submatrix rEmb col = T.reindex e.symm e.symm := by
      ext i j; simp [T, rEmb, col, Matrix.reindex_apply]
    rw [heq, Matrix.det_reindex_self]; exact hdet
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rEmb, col, hdet'⟩

/-- For every `1 ≤ k`, `singleBifurcationExtension k` makes `singleBifurcationNetwork k`
structurally output controllable. -/
theorem singleBifurcationExtension_isStructurallyOutputControllable {k : ℕ} (hk : 1 ≤ k) :
    (singleBifurcationExtension k).IsStructurallyOutputControllable
      (singleBifurcationNetwork k) := by
  refine ⟨realA k, realB k, realC k, ⟨isRealization_realAB k, isOutputMatrix_realC k⟩, ?_⟩
  exact (outputPBH_cor_real_zero (realC_rank k) (nontrivialJordan_inf_kerB_le_rangeC hk)
    ⟨zero_isUncontrollableEigenvalue hk, fun μ hunc ↦ by
      by_contra hne
      exact ne_zero_not_isUncontrollableEigenvalue hk hne hunc⟩).mpr
    (rank_realC_mul_fromCols_eq k)

end StructuralOutputControllability

end Papers.arxiv_2504_17417
