module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2510_19681.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split-Graph First Zagreb Decomposition and Bipartite Replacement

Split-graph cross-bipartite graphs, exact edge-count and first Zagreb index decompositions, and
split-graph reassembly with bipartite replacement, formalized under standard Lean axioms
(`arXiv:2510.19681`).

## Main declarations

* **Cross-bipartite decomposition**: `splitCrossBipartiteLeft`, `splitCrossBipartiteRight`,
  `isBipartiteWith_splitCrossBipartiteLeft`, `isBipartiteWith_splitCrossBipartiteRight`,
  `degree_split_lt_left`, `degree_split_ge_left`, `degree_split_lt_right`,
  `degree_split_ge_right`, `card_edgeFinset_eq_choose_two_add_splitCrossBipartiteLeft`,
  `card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight`,
  `firstZagrebIndex_eq_splitCrossBipartiteLeft`,
  `firstZagrebIndex_eq_splitCrossBipartiteRight`.
* **Split-graph assembly and bipartite replacement**: `splitAssembleLeft`,
  `isClique_splitAssembleLeft`, `isIndepSet_splitAssembleLeft`,
  `splitCrossBipartiteLeft_splitAssembleLeft`, `card_edgeFinset_splitAssembleLeft`,
  `firstZagrebIndex_splitAssembleLeft`, `mem_constrainedGraphFamily_splitAssembleLeft`,
  `splitAssembleRight`, `isClique_splitAssembleRight`, `isIndepSet_splitAssembleRight`,
  `splitCrossBipartiteRight_splitAssembleRight`, `card_edgeFinset_splitAssembleRight`,
  `firstZagrebIndex_splitAssembleRight`, `mem_constrainedGraphFamily_splitAssembleRight`.

## Source correspondence

Corresponds to Sections 4 and 5 (`Star_main_revision.tex`,
lines 848--880, 908--936, 952--985, and 1157--1163):
`\label{EQ:Z_{1}(G)_equals_Z_{1}(B_1)}`, `\label{EQ:Z_{1}(G)-B2-omega1}`,
`\label{EQ:Z_{1}(G)-B2-omega2}`, `\label{EQ:Z_{1}(G)-B2-omega2-n/5}`, and the bipartite
replacement graphs $G^{\ast}$ and $\hat{G}$ (`arXiv:2510.19681`).

## Formalization Notes

None in the split-graph decompositions and bipartite replacements formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Private Transport and Counting Helpers -/

private lemma firstZagrebIndex_congr_dec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.firstZagrebIndex V _ G d₁ = @SimpleGraph.firstZagrebIndex V _ G d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma degree_congr_dec {V : Type*} (G : SimpleGraph V) (v : V)
    (d₁ : Fintype (G.neighborSet v)) (d₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v d₁ = @SimpleGraph.degree V G v d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma card_edgeFinset_congr_dec {V : Type*} (G : SimpleGraph V)
    (d₁ : Fintype G.edgeSet) (d₂ : Fintype G.edgeSet) :
    #(@SimpleGraph.edgeFinset V G d₁) = #(@SimpleGraph.edgeFinset V G d₂) := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma firstZagrebIndex_congr_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (h : G = H) (d₁ : DecidableRel G.Adj) (d₂ : DecidableRel H.Adj) :
    @SimpleGraph.firstZagrebIndex V _ G d₁ = @SimpleGraph.firstZagrebIndex V _ H d₂ := by
  subst h; exact firstZagrebIndex_congr_dec G d₁ d₂

private lemma degree_congr_eq {V : Type*} {G H : SimpleGraph V} (h : G = H) (v : V)
    (d₁ : Fintype (G.neighborSet v)) (d₂ : Fintype (H.neighborSet v)) :
    @SimpleGraph.degree V G v d₁ = @SimpleGraph.degree V H v d₂ := by
  subst h; exact degree_congr_dec G v d₁ d₂

private lemma card_edgeFinset_congr_eq {V : Type*} {G H : SimpleGraph V} (h : G = H)
    (d₁ : Fintype G.edgeSet) (d₂ : Fintype H.edgeSet) :
    #(@SimpleGraph.edgeFinset V G d₁) = #(@SimpleGraph.edgeFinset V H d₂) := by
  subst h; exact card_edgeFinset_congr_dec G d₁ d₂

private lemma card_fin_lt {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ u.1 < a) = a := by
  have heq : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) =
      Finset.univ.map (Fin.castLEEmb ha) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun h ↦ ⟨⟨u.1, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma two_mul_choose_two_eq (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ r ih =>
    have hstep : (r + 1).choose 2 = r.choose 2 + r := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ r 1
    rw [hstep, mul_add, ih]
    rcases r with _ | t <;> simp
    ring

/-! ### 2. Cross-Bipartite Graphs of a Split Graph -/

/-- Cross-bipartite graph of `G : SimpleGraph (Fin n)` across `[c, n)` (left part `Fin (n - c)`)
and `[0, c)` (right part `Fin c`). -/
def splitCrossBipartiteLeft {n : ℕ} (c : ℕ) (hc : c ≤ n) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (n - c) ⊕ Fin c) where
  Adj u v :=
    match u, v with
    | .inl i, .inr j =>
      G.Adj ⟨c + i.1, by have := i.isLt; omega⟩ ⟨j.1, by have := j.isLt; omega⟩
    | .inr j, .inl i =>
      G.Adj ⟨j.1, by have := j.isLt; omega⟩ ⟨c + i.1, by have := i.isLt; omega⟩
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional unfolding of `splitCrossBipartiteLeft`. -/
theorem splitCrossBipartiteLeft_def {n : ℕ} (c : ℕ) (hc : c ≤ n) (G : SimpleGraph (Fin n)) :
    splitCrossBipartiteLeft c hc G =
      { Adj := fun u v ↦
          match u, v with
          | .inl i, .inr j =>
            G.Adj ⟨c + i.1, by have := i.isLt; omega⟩ ⟨j.1, by have := j.isLt; omega⟩
          | .inr j, .inl i =>
            G.Adj ⟨j.1, by have := j.isLt; omega⟩ ⟨c + i.1, by have := i.isLt; omega⟩
          | _, _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [G.adj_comm]⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := by rfl

/-- Left-to-right adjacency in `splitCrossBipartiteLeft`. -/
@[simp, grind =]
theorem splitCrossBipartiteLeft_adj_inl_inr {n c : ℕ} {hc : c ≤ n} {G : SimpleGraph (Fin n)}
    {i : Fin (n - c)} {j : Fin c} :
    (splitCrossBipartiteLeft c hc G).Adj (.inl i) (.inr j) ↔
      G.Adj ⟨c + i.1, by have := i.isLt; omega⟩ ⟨j.1, by have := j.isLt; omega⟩ := by rfl

/-- Right-to-left adjacency in `splitCrossBipartiteLeft`. -/
@[simp, grind =]
theorem splitCrossBipartiteLeft_adj_inr_inl {n c : ℕ} {hc : c ≤ n} {G : SimpleGraph (Fin n)}
    {i : Fin (n - c)} {j : Fin c} :
    (splitCrossBipartiteLeft c hc G).Adj (.inr j) (.inl i) ↔
      G.Adj ⟨j.1, by have := j.isLt; omega⟩ ⟨c + i.1, by have := i.isLt; omega⟩ := by rfl

/-- No left-to-left adjacency in `splitCrossBipartiteLeft`. -/
@[simp]
theorem not_splitCrossBipartiteLeft_adj_inl_inl {n c : ℕ} {hc : c ≤ n}
    {G : SimpleGraph (Fin n)} {i₁ i₂ : Fin (n - c)} :
    ¬ (splitCrossBipartiteLeft c hc G).Adj (.inl i₁) (.inl i₂) := fun h ↦ h

/-- No right-to-right adjacency in `splitCrossBipartiteLeft`. -/
@[simp]
theorem not_splitCrossBipartiteLeft_adj_inr_inr {n c : ℕ} {hc : c ≤ n}
    {G : SimpleGraph (Fin n)} {j₁ j₂ : Fin c} :
    ¬ (splitCrossBipartiteLeft c hc G).Adj (.inr j₁) (.inr j₂) := fun h ↦ h

/-- Decidable adjacency instance for `splitCrossBipartiteLeft`. -/
instance instDecidableRelSplitCrossBipartiteLeftAdj {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (splitCrossBipartiteLeft c hc G).Adj
  | .inl _, .inl _ => isFalse not_splitCrossBipartiteLeft_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff _ splitCrossBipartiteLeft_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ splitCrossBipartiteLeft_adj_inr_inl.symm
  | .inr _, .inr _ => isFalse not_splitCrossBipartiteLeft_adj_inr_inr

/-- Cross-bipartite graph of `G : SimpleGraph (Fin n)` across `[0, c)` (left part `Fin c`) and
`[c, n)` (right part `Fin (n - c)`). -/
def splitCrossBipartiteRight {n : ℕ} (c : ℕ) (hc : c ≤ n) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin c ⊕ Fin (n - c)) where
  Adj u v :=
    match u, v with
    | .inl j, .inr i =>
      G.Adj ⟨j.1, by have := j.isLt; omega⟩ ⟨c + i.1, by have := i.isLt; omega⟩
    | .inr i, .inl j =>
      G.Adj ⟨c + i.1, by have := i.isLt; omega⟩ ⟨j.1, by have := j.isLt; omega⟩
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional unfolding of `splitCrossBipartiteRight`. -/
theorem splitCrossBipartiteRight_def {n : ℕ} (c : ℕ) (hc : c ≤ n) (G : SimpleGraph (Fin n)) :
    splitCrossBipartiteRight c hc G =
      { Adj := fun u v ↦
          match u, v with
          | .inl j, .inr i =>
            G.Adj ⟨j.1, by have := j.isLt; omega⟩ ⟨c + i.1, by have := i.isLt; omega⟩
          | .inr i, .inl j =>
            G.Adj ⟨c + i.1, by have := i.isLt; omega⟩ ⟨j.1, by have := j.isLt; omega⟩
          | _, _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [G.adj_comm]⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := by rfl

/-- Left-to-right adjacency in `splitCrossBipartiteRight`. -/
@[simp, grind =]
theorem splitCrossBipartiteRight_adj_inl_inr {n c : ℕ} {hc : c ≤ n} {G : SimpleGraph (Fin n)}
    {j : Fin c} {i : Fin (n - c)} :
    (splitCrossBipartiteRight c hc G).Adj (.inl j) (.inr i) ↔
      G.Adj ⟨j.1, by have := j.isLt; omega⟩ ⟨c + i.1, by have := i.isLt; omega⟩ := by rfl

/-- Right-to-left adjacency in `splitCrossBipartiteRight`. -/
@[simp, grind =]
theorem splitCrossBipartiteRight_adj_inr_inl {n c : ℕ} {hc : c ≤ n} {G : SimpleGraph (Fin n)}
    {j : Fin c} {i : Fin (n - c)} :
    (splitCrossBipartiteRight c hc G).Adj (.inr i) (.inl j) ↔
      G.Adj ⟨c + i.1, by have := i.isLt; omega⟩ ⟨j.1, by have := j.isLt; omega⟩ := by rfl

/-- No left-to-left adjacency in `splitCrossBipartiteRight`. -/
@[simp]
theorem not_splitCrossBipartiteRight_adj_inl_inl {n c : ℕ} {hc : c ≤ n}
    {G : SimpleGraph (Fin n)} {j₁ j₂ : Fin c} :
    ¬ (splitCrossBipartiteRight c hc G).Adj (.inl j₁) (.inl j₂) := fun h ↦ h

/-- No right-to-right adjacency in `splitCrossBipartiteRight`. -/
@[simp]
theorem not_splitCrossBipartiteRight_adj_inr_inr {n c : ℕ} {hc : c ≤ n}
    {G : SimpleGraph (Fin n)} {i₁ i₂ : Fin (n - c)} :
    ¬ (splitCrossBipartiteRight c hc G).Adj (.inr i₁) (.inr i₂) := fun h ↦ h

/-- Decidable adjacency instance for `splitCrossBipartiteRight`. -/
instance instDecidableRelSplitCrossBipartiteRightAdj {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (splitCrossBipartiteRight c hc G).Adj
  | .inl _, .inl _ => isFalse not_splitCrossBipartiteRight_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff _ splitCrossBipartiteRight_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ splitCrossBipartiteRight_adj_inr_inl.symm
  | .inr _, .inr _ => isFalse not_splitCrossBipartiteRight_adj_inr_inr

private lemma isBipartiteWith_of_no_same {α β : Type*} {H : SimpleGraph (α ⊕ β)}
    (hl : ∀ a₁ a₂ : α, ¬ H.Adj (.inl a₁) (.inl a₂))
    (hr : ∀ b₁ b₂ : β, ¬ H.Adj (.inr b₁) (.inr b₂)) :
    H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
  mem_of_adj u v huv := by
    cases u with
    | inl a => cases v with
      | inl a' => exact absurd huv (hl a a')
      | inr b => exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    | inr b => cases v with
      | inl a => exact Or.inr ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
      | inr b' => exact absurd huv (hr b b')

/-- `splitCrossBipartiteLeft c hc G` is bipartite with parts `range Sum.inl` and
`range Sum.inr`. -/
theorem isBipartiteWith_splitCrossBipartiteLeft {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (G : SimpleGraph (Fin n)) :
    (splitCrossBipartiteLeft c hc G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same (fun _ _ ↦ not_splitCrossBipartiteLeft_adj_inl_inl)
    (fun _ _ ↦ not_splitCrossBipartiteLeft_adj_inr_inr)

/-- `splitCrossBipartiteRight c hc G` is bipartite with parts `range Sum.inl` and
`range Sum.inr`. -/
theorem isBipartiteWith_splitCrossBipartiteRight {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (G : SimpleGraph (Fin n)) :
    (splitCrossBipartiteRight c hc G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same (fun _ _ ↦ not_splitCrossBipartiteRight_adj_inl_inl)
    (fun _ _ ↦ not_splitCrossBipartiteRight_adj_inr_inr)

private lemma splitCrossBipartiteRight_eq_comap {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (G : SimpleGraph (Fin n)) :
    splitCrossBipartiteRight c hc G =
      (splitCrossBipartiteLeft c hc G).comap (Equiv.sumComm (Fin c) (Fin (n - c))) := by
  ext u v; cases u <;> cases v <;> simp

private def splitSuffixEmb {n : ℕ} (c : ℕ) (hc : c ≤ n) : Fin (n - c) ↪ Fin n :=
  ⟨fun i ↦ ⟨c + i.1, by have := i.isLt; omega⟩,
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩

private lemma splitSuffixEmb_apply {n c : ℕ} (hc : c ≤ n) (i : Fin (n - c)) :
    splitSuffixEmb c hc i = ⟨c + i.1, by have := i.isLt; omega⟩ := rfl

private lemma sum_fin_split {n c : ℕ} (hc : c ≤ n) {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) :
    ∑ x : Fin n, f x =
      (∑ j : Fin c, f ⟨j.1, by have := j.isLt; omega⟩) +
        ∑ i : Fin (n - c), f ⟨c + i.1, by have := i.isLt; omega⟩ := by
  let A := Finset.univ.filter fun x : Fin n ↦ x.1 < c
  let B := Finset.univ.filter fun x : Fin n ↦ c ≤ x.1
  have hdisj : Disjoint A B := by rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  have huniv : A ∪ B = Finset.univ := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; omega
  rw [← huniv, Finset.sum_union hdisj]
  have hA : A = Finset.univ.map (Fin.castLEEmb hc) := by
    ext x
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  have hB : B = Finset.univ.map (splitSuffixEmb c hc) := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      splitSuffixEmb_apply, Fin.ext_iff]
    exact ⟨fun hx ↦ ⟨⟨x.1 - c, by have := x.isLt; omega⟩, by dsimp; omega⟩,
      fun ⟨i, hi⟩ ↦ by omega⟩
  rw [hA, hB, Finset.sum_map, Finset.sum_map]
  rfl

/-! ### 3. Degree and First Zagreb Index Decompositions -/

/-- Clique-part vertex degree in a split graph `G` with clique `[0, c)` and independent `[c, n)`
in terms of `splitCrossBipartiteLeft`. -/
theorem degree_split_lt_left {n c : ℕ} (hc : c ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hclq : G.IsClique {x : Fin n | x.1 < c})
    (_hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) (j : Fin c) :
    G.degree ⟨j.1, by have := j.isLt; omega⟩ =
      (c - 1) + (splitCrossBipartiteLeft c hc G).degree (.inr j) := by
  let v : Fin n := ⟨j.1, by have := j.isLt; omega⟩
  let C₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < c
  let K : Finset (Fin n) := C₀.erase v
  let R : Finset (Fin n) :=
    (Finset.univ.filter fun i : Fin (n - c) ↦
      (splitCrossBipartiteLeft c hc G).Adj (.inr j) (.inl i)).map (splitSuffixEmb c hc)
  have hdisj : Disjoint K R := by
    rw [Finset.disjoint_left]
    intro x hxK hxR
    have hx_lt := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxK)).2
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxR
    rw [splitSuffixEmb_apply] at hx_lt
    dsimp at hx_lt
    omega
  have hnb : G.neighborFinset v = K ∪ R := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, K, C₀, R, Finset.mem_union, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      splitCrossBipartiteLeft_adj_inr_inl, splitSuffixEmb_apply]
    constructor
    · intro hAdj
      by_cases hx : x.1 < c
      · exact Or.inl ⟨hAdj.ne.symm, hx⟩
      · refine Or.inr ⟨⟨x.1 - c, by have := x.isLt; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        rwa [show (⟨c + (x.1 - c), by have := x.isLt; omega⟩ : Fin n) = x from
          Fin.ext (by dsimp; omega)]
    · rintro (⟨hne, hx⟩ | ⟨i, hAdj, rfl⟩)
      · exact hclq j.2 hx hne.symm
      · exact hAdj
  have hv_mem : v ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  have hKcard : #K = c - 1 := by
    rw [Finset.card_erase_of_mem hv_mem, card_fin_lt hc]
  have hRcard : #R = (splitCrossBipartiteLeft c hc G).degree (.inr j) := by
    rw [← (splitCrossBipartiteLeft c hc G).card_neighborFinset_eq_degree, Finset.card_map]
    have heq : (splitCrossBipartiteLeft c hc G).neighborFinset (.inr j) =
        (Finset.univ.filter fun i : Fin (n - c) ↦
          (splitCrossBipartiteLeft c hc G).Adj (.inr j) (.inl i)).map
          Function.Embedding.inl := by
      ext u; cases u <;> simp
    rw [heq, Finset.card_map]
  rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj, hKcard, hRcard]

/-- Independent-part vertex degree in a split graph `G` with independent `[c, n)` in terms of
`splitCrossBipartiteLeft`. -/
theorem degree_split_ge_left {n c : ℕ} (hc : c ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) (i : Fin (n - c)) :
    G.degree ⟨c + i.1, by have := i.isLt; omega⟩ =
      (splitCrossBipartiteLeft c hc G).degree (.inl i) := by
  let u : Fin n := ⟨c + i.1, by have := i.isLt; omega⟩
  have hnbG : G.neighborFinset u =
      (Finset.univ.filter fun j : Fin c ↦
        (splitCrossBipartiteLeft c hc G).Adj (.inl i) (.inr j)).map (Fin.castLEEmb hc) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.castLEEmb_apply, splitCrossBipartiteLeft_adj_inl_inr]
    refine ⟨fun hAdj ↦ ?_, fun ⟨j, hAdj, hxj⟩ ↦ hxj ▸ hAdj⟩
    have hx_lt : x.1 < c := by
      by_contra hx_ge
      exact hind (show c ≤ u.1 by dsimp [u]; omega) (show c ≤ x.1 by omega) hAdj.ne hAdj
    exact ⟨⟨x.1, hx_lt⟩, hAdj, rfl⟩
  have hnbB : (splitCrossBipartiteLeft c hc G).neighborFinset (.inl i) =
      (Finset.univ.filter fun j : Fin c ↦
        (splitCrossBipartiteLeft c hc G).Adj (.inl i) (.inr j)).map
        Function.Embedding.inr := by
    ext w; cases w <;> simp
  rw [← G.card_neighborFinset_eq_degree,
    ← (splitCrossBipartiteLeft c hc G).card_neighborFinset_eq_degree,
    hnbG, hnbB, Finset.card_map, Finset.card_map]

/-- Clique-part vertex degree in a split graph `G` in terms of `splitCrossBipartiteRight`. -/
theorem degree_split_lt_right {n c : ℕ} (hc : c ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hclq : G.IsClique {x : Fin n | x.1 < c})
    (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) (j : Fin c) :
    G.degree ⟨j.1, by have := j.isLt; omega⟩ =
      (c - 1) + (splitCrossBipartiteRight c hc G).degree (.inl j) := by
  rw [degree_split_lt_left hc hclq hind j]
  congr 1
  exact ((degree_congr_eq (splitCrossBipartiteRight_eq_comap c hc G) (.inl j) _ _).trans
    (degree_comap_equiv (splitCrossBipartiteLeft c hc G)
      (Equiv.sumComm (Fin c) (Fin (n - c))) (.inl j))).symm

/-- Independent-part vertex degree in a split graph `G` in terms of `splitCrossBipartiteRight`. -/
theorem degree_split_ge_right {n c : ℕ} (hc : c ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) (i : Fin (n - c)) :
    G.degree ⟨c + i.1, by have := i.isLt; omega⟩ =
      (splitCrossBipartiteRight c hc G).degree (.inr i) := by
  rw [degree_split_ge_left hc hind i]
  exact ((degree_congr_eq (splitCrossBipartiteRight_eq_comap c hc G) (.inr i) _ _).trans
    (degree_comap_equiv (splitCrossBipartiteLeft c hc G)
      (Equiv.sumComm (Fin c) (Fin (n - c))) (.inr i))).symm

/-- Exact edge-count decomposition of a split graph `G` with clique `[0, c)` and independent
`[c, n)` via `splitCrossBipartiteLeft`. -/
theorem card_edgeFinset_eq_choose_two_add_splitCrossBipartiteLeft {n c : ℕ} (hc : c ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hclq : G.IsClique {x : Fin n | x.1 < c})
    (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) :
    #G.edgeFinset = c.choose 2 + #(splitCrossBipartiteLeft c hc G).edgeFinset := by
  have h2G := G.sum_degrees_eq_twice_card_edges
  have h2B := (splitCrossBipartiteLeft c hc G).sum_degrees_eq_twice_card_edges
  rw [sum_fin_split hc (fun x ↦ G.degree x)] at h2G
  simp_rw [degree_split_lt_left hc hclq hind, degree_split_ge_left hc hind] at h2G
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h2G
  rw [Fintype.sum_sum_type] at h2B
  have hc2 := two_mul_choose_two_eq c
  rw [← hc2] at h2G
  omega

/-- Exact edge-count decomposition of a split graph `G` with clique `[0, c)` and independent
`[c, n)` via `splitCrossBipartiteRight`. -/
theorem card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight {n c : ℕ} (hc : c ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hclq : G.IsClique {x : Fin n | x.1 < c})
    (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) :
    #G.edgeFinset = c.choose 2 + #(splitCrossBipartiteRight c hc G).edgeFinset := by
  rw [card_edgeFinset_eq_choose_two_add_splitCrossBipartiteLeft hc hclq hind]
  congr 1
  exact (card_edgeFinset_comap_equiv (splitCrossBipartiteLeft c hc G)
    (Equiv.sumComm (Fin c) (Fin (n - c)))).symm.trans
    (card_edgeFinset_congr_eq (splitCrossBipartiteRight_eq_comap c hc G).symm _ _)

/-- Exact first Zagreb index decomposition of a split graph `G` with clique `[0, c)` and
independent `[c, n)` via `splitCrossBipartiteLeft`:
$Z_1(G) = c(c - 1)^2 + 2(c - 1)\bigl(|E(G)| - \binom{c}{2}\bigr) + Z_1(B)$. -/
theorem firstZagrebIndex_eq_splitCrossBipartiteLeft {n c : ℕ} (hc : c ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hclq : G.IsClique {x : Fin n | x.1 < c})
    (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) :
    G.firstZagrebIndex =
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) ^ 2 +
        2 * ((c - 1 : ℕ) : ℝ) * ((#G.edgeFinset : ℝ) - (c.choose 2 : ℝ)) +
        (splitCrossBipartiteLeft c hc G).firstZagrebIndex := by
  rw [G.firstZagrebIndex_eq_sum_degree_sq,
    (splitCrossBipartiteLeft c hc G).firstZagrebIndex_eq_sum_degree_sq,
    sum_fin_split hc (fun x ↦ (G.degree x : ℝ) ^ 2), Fintype.sum_sum_type]
  simp_rw [degree_split_lt_left hc hclq hind, degree_split_ge_left hc hind]
  have hexp : ∀ j : Fin c,
      (((c - 1) + (splitCrossBipartiteLeft c hc G).degree (.inr j) : ℕ) : ℝ) ^ 2 =
        ((c - 1 : ℕ) : ℝ) ^ 2 +
          2 * ((c - 1 : ℕ) : ℝ) * ((splitCrossBipartiteLeft c hc G).degree (.inr j) : ℝ) +
          ((splitCrossBipartiteLeft c hc G).degree (.inr j) : ℝ) ^ 2 :=
    fun j ↦ by push_cast; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_inr :
      ∑ j : Fin c, (splitCrossBipartiteLeft c hc G).degree (.inr j) =
        #(splitCrossBipartiteLeft c hc G).edgeFinset := by
    have h := (splitCrossBipartiteLeft c hc G).isBipartiteWith_sum_degrees_eq_card_edges'
      (s := Finset.univ.map Function.Embedding.inl) (t := Finset.univ.map Function.Embedding.inr)
      (by simpa using isBipartiteWith_splitCrossBipartiteLeft c hc G)
    rwa [Finset.sum_map] at h
  have hsum_inrR :
      ∑ j : Fin c, ((splitCrossBipartiteLeft c hc G).degree (.inr j) : ℝ) =
        (#(splitCrossBipartiteLeft c hc G).edgeFinset : ℝ) :=
    mod_cast hsum_inr
  have hedges : (#G.edgeFinset : ℝ) =
      (c.choose 2 : ℝ) + (#(splitCrossBipartiteLeft c hc G).edgeFinset : ℝ) :=
    mod_cast card_edgeFinset_eq_choose_two_add_splitCrossBipartiteLeft hc hclq hind
  rw [hsum_inrR, hedges]
  ring

/-- Exact first Zagreb index decomposition of a split graph `G` with clique `[0, c)` and
independent `[c, n)` via `splitCrossBipartiteRight`:
$Z_1(G) = c(c - 1)^2 + 2(c - 1)\bigl(|E(G)| - \binom{c}{2}\bigr) + Z_1(B)$. -/
theorem firstZagrebIndex_eq_splitCrossBipartiteRight {n c : ℕ} (hc : c ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hclq : G.IsClique {x : Fin n | x.1 < c})
    (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) :
    G.firstZagrebIndex =
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) ^ 2 +
        2 * ((c - 1 : ℕ) : ℝ) * ((#G.edgeFinset : ℝ) - (c.choose 2 : ℝ)) +
        (splitCrossBipartiteRight c hc G).firstZagrebIndex := by
  rw [firstZagrebIndex_eq_splitCrossBipartiteLeft hc hclq hind]
  congr 1
  exact (firstZagrebIndex_comap_equiv (splitCrossBipartiteLeft c hc G)
    (Equiv.sumComm (Fin c) (Fin (n - c)))).symm.trans
    (firstZagrebIndex_congr_eq (splitCrossBipartiteRight_eq_comap c hc G).symm _ _)

/-! ### 4. Split-Graph Assembly and Bipartite Replacement -/

/-- Split-graph assembly on `Fin n` from a left cross-bipartite graph
`H : SimpleGraph (Fin (n - c) ⊕ Fin c)`: places a clique on `[0, c)`, an independent set on
`[c, n)`, and `H`'s cross-edges between `[c, n)` (`Fin (n - c)`) and `[0, c)` (`Fin c`). -/
def splitAssembleLeft {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin (n - c) ⊕ Fin c)) : SimpleGraph (Fin n) where
  Adj x y :=
    if hx : x.1 < c then
      if hy : y.1 < c then x ≠ y
      else H.Adj (.inl ⟨y.1 - c, by have := y.isLt; omega⟩) (.inr ⟨x.1, hx⟩)
    else
      if hy : y.1 < c then H.Adj (.inl ⟨x.1 - c, by have := x.isLt; omega⟩) (.inr ⟨y.1, hy⟩)
      else False
  symm := ⟨fun x y h ↦ by
    by_cases hx : x.1 < c <;> by_cases hy : y.1 < c <;>
      simp only [hx, hy, ↓reduceDIte] at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    by_cases hx : x.1 < c <;> simp only [hx, ↓reduceDIte] at h
    exact h rfl⟩

/-- Definitional unfolding of `splitAssembleLeft`. -/
theorem splitAssembleLeft_def {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin (n - c) ⊕ Fin c)) :
    splitAssembleLeft c hc H =
      { Adj := fun x y ↦
          if hx : x.1 < c then
            if hy : y.1 < c then x ≠ y
            else H.Adj (.inl ⟨y.1 - c, by have := y.isLt; omega⟩) (.inr ⟨x.1, hx⟩)
          else
            if hy : y.1 < c then H.Adj (.inl ⟨x.1 - c, by have := x.isLt; omega⟩) (.inr ⟨y.1, hy⟩)
            else False
        symm := ⟨fun x y h ↦ by
          by_cases hx : x.1 < c <;> by_cases hy : y.1 < c <;>
            simp only [hx, hy, ↓reduceDIte] at h ⊢
          · exact h.symm
          · exact h
          · exact h⟩
        loopless := ⟨fun x h ↦ by
          by_cases hx : x.1 < c <;> simp only [hx, ↓reduceDIte] at h
          exact h rfl⟩ } := by rfl

/-- Adjacency of `splitAssembleLeft c hc H` inside `[0, c)`. -/
theorem splitAssembleLeft_adj_of_lt_of_lt {n c : ℕ} {hc : c ≤ n}
    {H : SimpleGraph (Fin (n - c) ⊕ Fin c)} {x y : Fin n} (hx : x.1 < c) (hy : y.1 < c) :
    (splitAssembleLeft c hc H).Adj x y ↔ x ≠ y := by
  change (if hx' : x.1 < c then _ else _) ↔ _
  simp [hx, hy]

/-- Adjacency of `splitAssembleLeft c hc H` between `x ∈ [c, n)` and `y ∈ [0, c)`. -/
theorem splitAssembleLeft_adj_of_ge_of_lt {n c : ℕ} {hc : c ≤ n}
    {H : SimpleGraph (Fin (n - c) ⊕ Fin c)} {x y : Fin n} (hx : c ≤ x.1) (hy : y.1 < c) :
    (splitAssembleLeft c hc H).Adj x y ↔
      H.Adj (.inl ⟨x.1 - c, by have := x.isLt; omega⟩) (.inr ⟨y.1, hy⟩) := by
  have hx' : ¬ x.1 < c := by omega
  change (if hx0 : x.1 < c then _ else _) ↔ _
  simp [hx', hy]

/-- Adjacency of `splitAssembleLeft c hc H` between `x ∈ [0, c)` and `y ∈ [c, n)`. -/
theorem splitAssembleLeft_adj_of_lt_of_ge {n c : ℕ} {hc : c ≤ n}
    {H : SimpleGraph (Fin (n - c) ⊕ Fin c)} {x y : Fin n} (hx : x.1 < c) (hy : c ≤ y.1) :
    (splitAssembleLeft c hc H).Adj x y ↔
      H.Adj (.inl ⟨y.1 - c, by have := y.isLt; omega⟩) (.inr ⟨x.1, hx⟩) := by
  have hy' : ¬ y.1 < c := by omega
  change (if hx0 : x.1 < c then _ else _) ↔ _
  simp [hx, hy']

/-- Non-adjacency of `splitAssembleLeft c hc H` inside `[c, n)`. -/
theorem not_splitAssembleLeft_adj_of_ge_of_ge {n c : ℕ} {hc : c ≤ n}
    {H : SimpleGraph (Fin (n - c) ⊕ Fin c)} {x y : Fin n} (hx : c ≤ x.1) (hy : c ≤ y.1) :
    ¬ (splitAssembleLeft c hc H).Adj x y := by
  have hx' : ¬ x.1 < c := by omega
  have hy' : ¬ y.1 < c := by omega
  change ¬ (if hx0 : x.1 < c then _ else _)
  simp [hx', hy']

/-- Decidable adjacency instance for `splitAssembleLeft`. -/
instance instDecidableRelSplitAssembleLeftAdj {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin (n - c) ⊕ Fin c)) [DecidableRel H.Adj] :
    DecidableRel (splitAssembleLeft c hc H).Adj := fun x y ↦
  if hx : x.1 < c then
    if hy : y.1 < c then
      decidable_of_iff (x ≠ y) (splitAssembleLeft_adj_of_lt_of_lt hx hy).symm
    else
      decidable_of_iff (H.Adj (.inl ⟨y.1 - c, by have := y.isLt; omega⟩) (.inr ⟨x.1, hx⟩))
        (splitAssembleLeft_adj_of_lt_of_ge hx (by omega)).symm
  else
    if hy : y.1 < c then
      decidable_of_iff (H.Adj (.inl ⟨x.1 - c, by have := x.isLt; omega⟩) (.inr ⟨y.1, hy⟩))
        (splitAssembleLeft_adj_of_ge_of_lt (by omega) hy).symm
    else
      isFalse (not_splitAssembleLeft_adj_of_ge_of_ge (by omega) (by omega))

/-- The prefix `[0, c)` is a clique in `splitAssembleLeft c hc H`. -/
theorem isClique_splitAssembleLeft {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin (n - c) ⊕ Fin c)) :
    (splitAssembleLeft c hc H).IsClique {x : Fin n | x.1 < c} :=
  fun _ hx _ hy hne ↦ (splitAssembleLeft_adj_of_lt_of_lt hx hy).mpr hne

/-- The suffix `[c, n)` is an independent set in `splitAssembleLeft c hc H`. -/
theorem isIndepSet_splitAssembleLeft {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin (n - c) ⊕ Fin c)) :
    (splitAssembleLeft c hc H).IsIndepSet {x : Fin n | c ≤ x.1} :=
  fun _ hx _ hy _ ↦ not_splitAssembleLeft_adj_of_ge_of_ge hx hy

/-- Round-trip identity `splitCrossBipartiteLeft c hc (splitAssembleLeft c hc H) = H` when `H`
has no internal edges within `Fin (n - c)` or `Fin c`. -/
theorem splitCrossBipartiteLeft_splitAssembleLeft {n : ℕ} (c : ℕ) (hc : c ≤ n)
    {H : SimpleGraph (Fin (n - c) ⊕ Fin c)}
    (hl : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inl i₁) (.inl i₂))
    (hr : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inr j₁) (.inr j₂)) :
    splitCrossBipartiteLeft c hc (splitAssembleLeft c hc H) = H := by
  ext u v
  cases u with
  | inl i => cases v with
    | inl i' => simp [hl i i']
    | inr j =>
      rw [splitCrossBipartiteLeft_adj_inl_inr,
        splitAssembleLeft_adj_of_ge_of_lt (by dsimp; omega) (by dsimp; exact j.isLt)]
      simp
  | inr j => cases v with
    | inl i =>
      rw [splitCrossBipartiteLeft_adj_inr_inl,
        splitAssembleLeft_adj_of_lt_of_ge (by dsimp; exact j.isLt) (by dsimp; omega), H.adj_comm]
      simp
    | inr j' => simp [hr j j']

/-- Edge count of `splitAssembleLeft c hc H` when `H` has no same-side edges. -/
theorem card_edgeFinset_splitAssembleLeft {n : ℕ} (c : ℕ) (hc : c ≤ n)
    {H : SimpleGraph (Fin (n - c) ⊕ Fin c)} [DecidableRel H.Adj]
    (hl : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inl i₁) (.inl i₂))
    (hr : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inr j₁) (.inr j₂)) :
    #(splitAssembleLeft c hc H).edgeFinset = c.choose 2 + #H.edgeFinset := by
  rw [card_edgeFinset_eq_choose_two_add_splitCrossBipartiteLeft hc
    (isClique_splitAssembleLeft c hc H) (isIndepSet_splitAssembleLeft c hc H)]
  congr 1
  exact card_edgeFinset_congr_eq (splitCrossBipartiteLeft_splitAssembleLeft c hc hl hr) _ _

/-- First Zagreb index of `splitAssembleLeft c hc H` when `H` has no same-side edges. -/
theorem firstZagrebIndex_splitAssembleLeft {n : ℕ} (c : ℕ) (hc : c ≤ n)
    {H : SimpleGraph (Fin (n - c) ⊕ Fin c)} [DecidableRel H.Adj]
    (hl : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inl i₁) (.inl i₂))
    (hr : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inr j₁) (.inr j₂)) :
    (splitAssembleLeft c hc H).firstZagrebIndex =
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) ^ 2 +
        2 * ((c - 1 : ℕ) : ℝ) * (#H.edgeFinset : ℝ) +
        H.firstZagrebIndex := by
  rw [firstZagrebIndex_eq_splitCrossBipartiteLeft hc
    (isClique_splitAssembleLeft c hc H) (isIndepSet_splitAssembleLeft c hc H),
    card_edgeFinset_splitAssembleLeft c hc hl hr,
    firstZagrebIndex_congr_eq (splitCrossBipartiteLeft_splitAssembleLeft c hc hl hr)
      _ inferInstance]
  push_cast; ring

/-- Feasibility of `splitAssembleLeft c hc H` in `constrainedGraphFamily n m l k` when `H` has no
same-side edges, `c.choose 2 + #H.edgeFinset = m`, and `H` has `l` left vertices of degree at
least `k`. -/
theorem mem_constrainedGraphFamily_splitAssembleLeft {n m l k c : ℕ} (hc : c ≤ n)
    {H : SimpleGraph (Fin (n - c) ⊕ Fin c)} [DecidableRel H.Adj]
    (hl : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inl i₁) (.inl i₂))
    (hr : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inr j₁) (.inr j₂))
    (hm : c.choose 2 + #H.edgeFinset = m)
    {I₀ : Finset (Fin (n - c))} (hI₀_card : #I₀ = l)
    (hI₀_deg : ∀ i ∈ I₀, k ≤ H.degree (.inl i)) :
    splitAssembleLeft c hc H ∈ constrainedGraphFamily n m l k := by
  refine mem_constrainedGraphFamily_iff_degree.mpr
    ⟨(card_edgeFinset_splitAssembleLeft c hc hl hr).trans hm, I₀.map (splitSuffixEmb c hc), ?_,
      (Finset.card_map (splitSuffixEmb c hc)).trans hI₀_card, ?_⟩
  · refine (isIndepSet_splitAssembleLeft c hc H).mono ?_
    rintro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    rw [splitSuffixEmb_apply]
    exact Nat.le_add_right c i.1
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    rw [splitSuffixEmb_apply,
      degree_split_ge_left hc (isIndepSet_splitAssembleLeft c hc H) i,
      degree_congr_eq (splitCrossBipartiteLeft_splitAssembleLeft c hc hl hr) (.inl i) _ _]
    exact hI₀_deg i hi

/-- Split-graph assembly on `Fin n` from a right cross-bipartite graph
`H : SimpleGraph (Fin c ⊕ Fin (n - c))`: places a clique on `[0, c)`, an independent set on
`[c, n)`, and `H`'s cross-edges between `[0, c)` (`Fin c`) and `[c, n)` (`Fin (n - c)`). -/
def splitAssembleRight {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin c ⊕ Fin (n - c))) : SimpleGraph (Fin n) :=
  splitAssembleLeft c hc (H.comap (Equiv.sumComm (Fin (n - c)) (Fin c)))

/-- Definitional unfolding of `splitAssembleRight`. -/
theorem splitAssembleRight_def {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin c ⊕ Fin (n - c))) :
    splitAssembleRight c hc H =
      splitAssembleLeft c hc (H.comap (Equiv.sumComm (Fin (n - c)) (Fin c))) := by rfl

/-- Adjacency characterization of `splitAssembleRight c hc H`. -/
theorem splitAssembleRight_adj_iff {n c : ℕ} {hc : c ≤ n}
    {H : SimpleGraph (Fin c ⊕ Fin (n - c))} {x y : Fin n} :
    (splitAssembleRight c hc H).Adj x y ↔
      (splitAssembleLeft c hc (H.comap (Equiv.sumComm (Fin (n - c)) (Fin c)))).Adj x y := by
  rw [splitAssembleRight_def]

/-- Decidable adjacency instance for `splitAssembleRight`. -/
instance instDecidableRelSplitAssembleRightAdj {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin c ⊕ Fin (n - c))) [DecidableRel H.Adj] :
    DecidableRel (splitAssembleRight c hc H).Adj := fun x y ↦
  decidable_of_iff
    ((splitAssembleLeft c hc (H.comap (Equiv.sumComm (Fin (n - c)) (Fin c)))).Adj x y)
    splitAssembleRight_adj_iff.symm

/-- The prefix `[0, c)` is a clique in `splitAssembleRight c hc H`. -/
theorem isClique_splitAssembleRight {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin c ⊕ Fin (n - c))) :
    (splitAssembleRight c hc H).IsClique {x : Fin n | x.1 < c} :=
  isClique_splitAssembleLeft c hc _

/-- The suffix `[c, n)` is an independent set in `splitAssembleRight c hc H`. -/
theorem isIndepSet_splitAssembleRight {n : ℕ} (c : ℕ) (hc : c ≤ n)
    (H : SimpleGraph (Fin c ⊕ Fin (n - c))) :
    (splitAssembleRight c hc H).IsIndepSet {x : Fin n | c ≤ x.1} :=
  isIndepSet_splitAssembleLeft c hc _

/-- Round-trip identity `splitCrossBipartiteRight c hc (splitAssembleRight c hc H) = H` when `H`
has no internal edges within `Fin c` or `Fin (n - c)`. -/
theorem splitCrossBipartiteRight_splitAssembleRight {n : ℕ} (c : ℕ) (hc : c ≤ n)
    {H : SimpleGraph (Fin c ⊕ Fin (n - c))}
    (hl : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inl j₁) (.inl j₂))
    (hr : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inr i₁) (.inr i₂)) :
    splitCrossBipartiteRight c hc (splitAssembleRight c hc H) = H := by
  rw [splitCrossBipartiteRight_eq_comap, splitAssembleRight_def,
    splitCrossBipartiteLeft_splitAssembleLeft c hc (fun i₁ i₂ ↦ hr i₁ i₂)
      (fun j₁ j₂ ↦ hl j₁ j₂)]
  ext u v; cases u <;> cases v <;> simp

/-- Edge count of `splitAssembleRight c hc H` when `H` has no same-side edges. -/
theorem card_edgeFinset_splitAssembleRight {n : ℕ} (c : ℕ) (hc : c ≤ n)
    {H : SimpleGraph (Fin c ⊕ Fin (n - c))} [DecidableRel H.Adj]
    (hl : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inl j₁) (.inl j₂))
    (hr : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inr i₁) (.inr i₂)) :
    #(splitAssembleRight c hc H).edgeFinset = c.choose 2 + #H.edgeFinset := by
  rw [card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight hc
    (isClique_splitAssembleRight c hc H) (isIndepSet_splitAssembleRight c hc H)]
  congr 1
  exact card_edgeFinset_congr_eq (splitCrossBipartiteRight_splitAssembleRight c hc hl hr) _ _

/-- First Zagreb index of `splitAssembleRight c hc H` when `H` has no same-side edges. -/
theorem firstZagrebIndex_splitAssembleRight {n : ℕ} (c : ℕ) (hc : c ≤ n)
    {H : SimpleGraph (Fin c ⊕ Fin (n - c))} [DecidableRel H.Adj]
    (hl : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inl j₁) (.inl j₂))
    (hr : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inr i₁) (.inr i₂)) :
    (splitAssembleRight c hc H).firstZagrebIndex =
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) ^ 2 +
        2 * ((c - 1 : ℕ) : ℝ) * (#H.edgeFinset : ℝ) +
        H.firstZagrebIndex := by
  rw [firstZagrebIndex_eq_splitCrossBipartiteRight hc
    (isClique_splitAssembleRight c hc H) (isIndepSet_splitAssembleRight c hc H),
    card_edgeFinset_splitAssembleRight c hc hl hr,
    firstZagrebIndex_congr_eq (splitCrossBipartiteRight_splitAssembleRight c hc hl hr)
      _ inferInstance]
  push_cast; ring

/-- Feasibility of `splitAssembleRight c hc H` in `constrainedGraphFamily n m l k` when `H` has no
same-side edges, `c.choose 2 + #H.edgeFinset = m`, and `H` has `l` right vertices of degree at
least `k`. -/
theorem mem_constrainedGraphFamily_splitAssembleRight {n m l k c : ℕ} (hc : c ≤ n)
    {H : SimpleGraph (Fin c ⊕ Fin (n - c))} [DecidableRel H.Adj]
    (hl : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inl j₁) (.inl j₂))
    (hr : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inr i₁) (.inr i₂))
    (hm : c.choose 2 + #H.edgeFinset = m)
    {I₀ : Finset (Fin (n - c))} (hI₀_card : #I₀ = l)
    (hI₀_deg : ∀ i ∈ I₀, k ≤ H.degree (.inr i)) :
    splitAssembleRight c hc H ∈ constrainedGraphFamily n m l k := by
  rw [splitAssembleRight_def]
  let H' := H.comap (Equiv.sumComm (Fin (n - c)) (Fin c))
  have hcardH' : #H'.edgeFinset = #H.edgeFinset :=
    card_edgeFinset_comap_equiv H (Equiv.sumComm (Fin (n - c)) (Fin c))
  refine mem_constrainedGraphFamily_splitAssembleLeft hc
    (fun i₁ i₂ ↦ hr i₁ i₂) (fun j₁ j₂ ↦ hl j₁ j₂) (by rw [hcardH']; exact hm) hI₀_card ?_
  intro i hi
  rw [show H'.degree (.inl i) = H.degree (.inr i) from
    degree_comap_equiv H (Equiv.sumComm (Fin (n - c)) (Fin c)) (.inl i)]
  exact hI₀_deg i hi

end Papers.arxiv_2510_19681
