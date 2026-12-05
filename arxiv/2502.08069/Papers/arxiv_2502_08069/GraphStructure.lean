module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Da Silva, Emma Naguit, Jenna
   Rajchgot, "A note on toric ideals of graphs and Knutson-Miller-Yong decompositions",
   arXiv:2502.08069, https://arxiv.org/abs/2502.08069, DOI:
   https://doi.org/10.1142/s0219498828500727. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.RingTheory.ReesAlgebra.EdgeIdealRees

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Cycle Structure, Chromatic Reduction, and Zero Edge Toric Ideals of Simple Graphs

This module establishes the pure graph-theoretic structural results underlying Knutson-Miller-Yong
decompositions and Gröbner chromatic bounds for toric ideals of simple graphs:

1. **Single-edge deletion to a bipartite graph**: if `G` is non-bipartite and `G.deleteEdges {e}`
   is bipartite, then `e` belongs to `G.edgeSet`, lies on no even simple cycle of `G`, and lies on
   every odd simple cycle of `G`.
2. **Chromatic reduction under edge deletion**: deleting a single edge reduces the chromatic number
   by at most `1`, and deleting a finite set `S` of edges reduces the chromatic number by at most
   `S.card`.
3. **Graphs with vanishing edge toric ideal**: over any nontrivial commutative ring `K`, a simple
   graph `G` with `G.edgeToricIdeal K = ⊥` contains no even simple cycles; if `G` is also
   connected, any two simple cycles in `G` have identical edge sets (so `G` has at most one
   unoriented simple cycle). Consequently, a connected finite simple graph with
   `G.edgeToricIdeal K = ⊥` is either a tree (when bipartite) or unicyclic with a unique odd cycle
   (when non-bipartite), and every finite simple graph with `G.edgeToricIdeal K = ⊥` is
   `3`-colorable (`G.chromaticNumber ≤ 3`).

## Main declarations

All declarations below live in `namespace Papers.«arxiv-2502.08069»`:

* `mem_edgeSet_of_not_isBipartite_of_deleteEdges_isBipartite`,
  `mem_edges_of_isCycle_odd_of_deleteEdges_isBipartite`,
  `notMem_edges_of_isCycle_even_of_deleteEdges_isBipartite`,
  `only_in_odd_cycles`:
  characterization of cycle parity membership for an edge whose deletion makes a non-bipartite
  graph bipartite.
* `chromaticNumber_deleteEdges_le`,
  `colorable_of_deleteEdges_singleton`,
  `chromaticNumber_le_deleteEdges_singleton_add_one`,
  `chromaticNumber_deleteEdges_bounds`,
  `toNat_chromaticNumber_sub_le_one`,
  `colorable_of_deleteEdges_finset`,
  `chromaticNumber_le_deleteEdges_add_card`:
  single-edge and iterated finite-set chromatic reduction bounds.
* `not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot`,
  `edges_eq_of_isCycle_of_edgeToricIdeal_eq_bot`,
  `card_allSimpleCycles_le_one_of_edgeToricIdeal_eq_bot`,
  `isTree_of_isBipartite_of_edgeToricIdeal_eq_bot`,
  `ncard_edgeSet_add_one_of_isBipartite_of_edgeToricIdeal_eq_bot`,
  `isUnicyclic_of_not_isBipartite_of_edgeToricIdeal_eq_bot`,
  `ncard_edgeSet_of_not_isBipartite_of_edgeToricIdeal_eq_bot`,
  `exists_deleteEdge_isTree_of_not_isBipartite_of_edgeToricIdeal_eq_bot`,
  `colorable_three_of_edgeToricIdeal_eq_bot`,
  `chromaticNumber_le_three_of_edgeToricIdeal_eq_bot`:
  cycle uniqueness, tree/unicyclic dichotomy, and `3`-colorability when `G.edgeToricIdeal K = ⊥`.

## Source correspondence

* `RevisedManuscript.tex` (`arXiv:2502.08069v2`):
  * Lemma 1.5 (`\label{lemma:only in odd}`):
    `mem_edges_of_isCycle_odd_of_deleteEdges_isBipartite`,
    `notMem_edges_of_isCycle_even_of_deleteEdges_isBipartite`,
    `only_in_odd_cycles`.
  * Lemma 2.2 (`\label{lemma: I_G=0}`):
    `not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot`,
    `edges_eq_of_isCycle_of_edgeToricIdeal_eq_bot`,
    `card_allSimpleCycles_le_one_of_edgeToricIdeal_eq_bot`.
  * Remark (`\label{rem: zero cases}`):
    `isTree_of_isBipartite_of_edgeToricIdeal_eq_bot`,
    `ncard_edgeSet_add_one_of_isBipartite_of_edgeToricIdeal_eq_bot`,
    `isUnicyclic_of_not_isBipartite_of_edgeToricIdeal_eq_bot`,
    `ncard_edgeSet_of_not_isBipartite_of_edgeToricIdeal_eq_bot`,
    `exists_deleteEdge_isTree_of_not_isBipartite_of_edgeToricIdeal_eq_bot`,
    `colorable_three_of_edgeToricIdeal_eq_bot`,
    `chromaticNumber_le_three_of_edgeToricIdeal_eq_bot`.
  * Lemma 3.1 (`\label{lem: chromatic_reduction}`):
    `chromaticNumber_deleteEdges_le`,
    `colorable_of_deleteEdges_singleton`,
    `chromaticNumber_le_deleteEdges_singleton_add_one`,
    `chromaticNumber_deleteEdges_bounds`,
    `toNat_chromaticNumber_sub_le_one`,
    `colorable_of_deleteEdges_finset`,
    `chromaticNumber_le_deleteEdges_add_card`.
-/

public section

namespace Papers.arxiv_2502_08069

open SimpleGraph

/-! ### 1. Cycle Parity Under Single-Edge Deletion to a Bipartite Graph -/

section BipartiteEdgeDeletion

variable {V : Type*} {G : SimpleGraph V} {e : Sym2 V}

/-- If `G` is not bipartite and deleting `{e}` produces a bipartite graph, then `e` is an edge of
`G`. -/
theorem mem_edgeSet_of_not_isBipartite_of_deleteEdges_isBipartite
    (hnb : ¬ G.IsBipartite) (hbip : (G.deleteEdges {e}).IsBipartite) :
    e ∈ G.edgeSet := by
  by_contra hne
  have hdisj : Disjoint G.edgeSet {e} := Set.disjoint_singleton_right.mpr hne
  rw [(G.deleteEdges_eq_self (s := {e})).mpr hdisj] at hbip
  exact hnb hbip

/-- If `G.deleteEdges {e}` is bipartite, then every odd simple cycle of `G` contains `e`. -/
theorem mem_edges_of_isCycle_odd_of_deleteEdges_isBipartite
    (hbip : (G.deleteEdges {e}).IsBipartite) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hodd : Odd c.length) :
    e ∈ c.edges := by
  by_contra hnot
  have hp : ∀ x ∈ c.edges, x ∉ ({e} : Set (Sym2 V)) := by
    intro x hx hxe
    rw [Set.mem_singleton_iff] at hxe
    exact hnot (hxe ▸ hx)
  let c' : (G.deleteEdges ({e} : Set (Sym2 V))).Walk u u :=
    c.toDeleteEdges ({e} : Set (Sym2 V)) hp
  have hc' : c'.IsCycle := hc.transfer _
  have hodd' : Odd c'.length := by
    change Odd (c.transfer _ _).length
    rwa [Walk.length_transfer]
  exact isBipartite_iff_not_exists_odd_isCycle.mp hbip ⟨u, c', hc', hodd'⟩

/-- If `G` is not bipartite and `G.deleteEdges {e}` is bipartite, then no even simple cycle of `G`
contains `e`. -/
theorem notMem_edges_of_isCycle_even_of_deleteEdges_isBipartite
    (hnb : ¬ G.IsBipartite) (hbip : (G.deleteEdges {e}).IsBipartite)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (heven : Even c.length) :
    e ∉ c.edges := by
  classical
  intro he
  rw [isBipartite_iff_not_exists_odd_isCycle] at hnb
  push Not at hnb
  obtain ⟨v₀, c₀, hc₀, hodd₀⟩ := hnb
  have he₀ : e ∈ c₀.edges := mem_edges_of_isCycle_odd_of_deleteEdges_isBipartite hbip hc₀ hodd₀
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a ∈ c.support := c.fst_mem_support_of_mem_edges he
    have ha₀ : a ∈ c₀.support := c₀.fst_mem_support_of_mem_edges he₀
    let cr : G.Walk a a := c.rotate a ha
    let cr₀ : G.Walk a a := c₀.rotate a ha₀
    have hcr : cr.IsCycle := hc.rotate ha
    have hcr₀ : cr₀.IsCycle := hc₀.rotate ha₀
    have her : s(a, b) ∈ cr.edges := (c.rotate_edges a ha).mem_iff.mpr he
    have her₀ : s(a, b) ∈ cr₀.edges := (c₀.rotate_edges a ha₀).mem_iff.mpr he₀
    have extractPath : ∀ {d : G.Walk a a}, d.IsCycle → s(a, b) ∈ d.edges →
        ∃ q : (G.deleteEdges {s(a, b)}).Walk b a, q.length + 1 = d.length := by
      intro d hd hed
      have hd' : d.snd = b ∨ d.reverse.snd = b := by
        rcases hd.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hed with hb | hb
        · exact Or.inl hb.symm
        · exact Or.inr (by rw [Walk.snd_reverse]; exact hb.symm)
      have fromFirst : ∀ {w : G.Walk a a}, w.IsCycle → w.length = d.length → w.snd = b →
          ∃ q : (G.deleteEdges {s(a, b)}).Walk b a, q.length + 1 = d.length := by
        intro w hw hlen hsnd
        cases w with
        | nil => exact False.elim (hw.ne_nil rfl)
        | @cons _ b' _ hadj p =>
          have hbb : b' = b := by simpa using hsnd
          subst b'
          rcases (Walk.cons_isCycle_iff p hadj).mp hw with ⟨_, hnotp⟩
          have hp_del : ∀ x ∈ p.edges, x ∉ ({s(a, b)} : Set (Sym2 V)) := by
            intro x hx hxs
            rw [Set.mem_singleton_iff] at hxs
            exact hnotp (hxs ▸ hx)
          refine ⟨p.toDeleteEdges {s(a, b)} hp_del, ?_⟩
          change (p.transfer _ _).length + 1 = d.length
          rw [Walk.length_transfer, ← hlen, Walk.length_cons]
      rcases hd' with hsnd | hsnd
      · exact fromFirst hd rfl hsnd
      · exact fromFirst hd.reverse (Walk.length_reverse d) hsnd
    obtain ⟨q₁, hq₁⟩ := extractPath hcr her
    obtain ⟨q₂, hq₂⟩ := extractPath hcr₀ her₀
    have hclosed_even : Even (q₁.append q₂.reverse).length :=
      isBipartite_iff_forall_walk_even.mp hbip b (q₁.append q₂.reverse)
    rw [Walk.length_append, Walk.length_reverse] at hclosed_even
    have hlen_cr : cr.length = c.length := c.length_rotate a ha
    have hlen_cr₀ : cr₀.length = c₀.length := c₀.length_rotate a ha₀
    rw [hlen_cr] at hq₁
    rw [hlen_cr₀] at hq₂
    rcases heven with ⟨m₁, hm₁⟩
    rcases hodd₀ with ⟨m₂, hm₂⟩
    rcases hclosed_even with ⟨m₃, hm₃⟩
    omega

/-- If `G` is not bipartite and `G.deleteEdges {e}` is bipartite, then `e` belongs to no even
simple cycle of `G` and belongs to every odd simple cycle of `G`. -/
theorem only_in_odd_cycles
    (hnb : ¬ G.IsBipartite) (hbip : (G.deleteEdges {e}).IsBipartite) :
    (∀ (u : V) (c : G.Walk u u), c.IsCycle → Even c.length → e ∉ c.edges) ∧
      (∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length → e ∈ c.edges) :=
  ⟨fun _ _ hc heven ↦ notMem_edges_of_isCycle_even_of_deleteEdges_isBipartite hnb hbip hc heven,
   fun _ _ hc hodd ↦ mem_edges_of_isCycle_odd_of_deleteEdges_isBipartite hbip hc hodd⟩

end BipartiteEdgeDeletion

/-! ### 2. Chromatic Reduction Under Edge Deletion -/

section ChromaticReduction

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting a set of edges can only decrease or preserve the chromatic number. -/
theorem chromaticNumber_deleteEdges_le (s : Set (Sym2 V)) :
    (G.deleteEdges s).chromaticNumber ≤ G.chromaticNumber :=
  chromaticNumber_mono G (G.deleteEdges_le s)

/-- If `G.deleteEdges {e}` is `k`-colorable, then `G` is `(k + 1)`-colorable. -/
theorem colorable_of_deleteEdges_singleton {e : Sym2 V} {k : ℕ}
    (hc : (G.deleteEdges {e}).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := hc
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    refine ⟨Coloring.mk
      (fun x ↦ if x = u₀ then Fin.last k else (C x).castSucc) ?_⟩
    intro v w hadj
    by_cases hvu : v = u₀
    · subst hvu
      have hwu : w ≠ v := hadj.ne.symm
      simp only [↓reduceIte, hwu]
      exact (Fin.castSucc_lt_last (C w)).ne'
    · by_cases hwu : w = u₀
      · subst hwu
        simp only [hvu, ↓reduceIte]
        exact (Fin.castSucc_lt_last (C v)).ne
      · simp only [hvu, hwu, ↓reduceIte]
        have hne_edge : s(v, w) ≠ s(u₀, v₀) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hvu rfl
          · exact hwu rfl
        have hadj' : (G.deleteEdges {s(u₀, v₀)}).Adj v w := by
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hadj, hne_edge⟩
        exact Fin.castSucc_injective k |>.ne (C.valid hadj')

/-- Deleting a single edge decreases the chromatic number by at most `1`:
`G.chromaticNumber ≤ (G.deleteEdges {e}).chromaticNumber + 1`. -/
theorem chromaticNumber_le_deleteEdges_singleton_add_one (e : Sym2 V) :
    G.chromaticNumber ≤ (G.deleteEdges {e}).chromaticNumber + 1 := by
  by_cases htop : (G.deleteEdges {e}).chromaticNumber = ⊤
  · simp [htop]
  · have hcol := colorable_of_chromaticNumber_ne_top htop
    have hcolG : G.Colorable ((G.deleteEdges {e}).chromaticNumber.toNat + 1) :=
      colorable_of_deleteEdges_singleton hcol
    calc G.chromaticNumber
        ≤ (((G.deleteEdges {e}).chromaticNumber.toNat + 1 : ℕ) : ℕ∞) := hcolG.chromaticNumber_le
      _ = ((G.deleteEdges {e}).chromaticNumber.toNat : ℕ∞) + 1 := by push_cast; rfl
      _ = (G.deleteEdges {e}).chromaticNumber + 1 := by rw [ENat.natCast_toNat htop]

/-- Combined single-edge chromatic reduction inequalities in `ℕ∞`:
`(G.deleteEdges {e}).chromaticNumber ≤ G.chromaticNumber` and
`G.chromaticNumber ≤ (G.deleteEdges {e}).chromaticNumber + 1`. -/
theorem chromaticNumber_deleteEdges_bounds (e : Sym2 V) :
    (G.deleteEdges {e}).chromaticNumber ≤ G.chromaticNumber ∧
      G.chromaticNumber ≤ (G.deleteEdges {e}).chromaticNumber + 1 :=
  ⟨chromaticNumber_deleteEdges_le {e}, chromaticNumber_le_deleteEdges_singleton_add_one e⟩

/-- Natural-number form of single-edge chromatic reduction on a finite vertex type `V`:
`0 ≤ χ(G) - χ(G \ e) ≤ 1`. -/
theorem toNat_chromaticNumber_sub_le_one [Finite V] (e : Sym2 V) :
    (G.deleteEdges {e}).chromaticNumber.toNat ≤ G.chromaticNumber.toNat ∧
      G.chromaticNumber.toNat - (G.deleteEdges {e}).chromaticNumber.toNat ≤ 1 := by
  have : Fintype V := Fintype.ofFinite V
  have hGtop : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hDelTop : (G.deleteEdges {e}).chromaticNumber ≠ ⊤ :=
    ((chromaticNumber_deleteEdges_le {e}).trans_lt (lt_top_iff_ne_top.mpr hGtop)).ne
  have h1 : (G.deleteEdges {e}).chromaticNumber.toNat ≤ G.chromaticNumber.toNat :=
    ENat.toNat_le_toNat (chromaticNumber_deleteEdges_le {e}) hGtop
  have h2_enat : (G.chromaticNumber.toNat : ℕ∞) ≤
      (((G.deleteEdges {e}).chromaticNumber.toNat + 1 : ℕ) : ℕ∞) := by
    rw [ENat.natCast_toNat hGtop, Nat.cast_add, Nat.cast_one, ENat.natCast_toNat hDelTop]
    exact chromaticNumber_le_deleteEdges_singleton_add_one e
  have h2 := ENat.natCast_le_natCast.mp h2_enat
  exact ⟨h1, by omega⟩

/-- Iterated colorability bound: if `G.deleteEdges (S : Set (Sym2 V))` is `k`-colorable for a
finite edge set `S`, then `G` is `(k + S.card)`-colorable. -/
theorem colorable_of_deleteEdges_finset {S : Finset (Sym2 V)} {k : ℕ}
    (hc : (G.deleteEdges (S : Set (Sym2 V))).Colorable k) :
    G.Colorable (k + S.card) := by
  classical
  induction S using Finset.induction_on generalizing G with
  | empty =>
    simpa [deleteEdges_empty] using hc
  | @insert e S he ih =>
    have hdel : (G.deleteEdges {e}).deleteEdges (S : Set (Sym2 V)) =
        G.deleteEdges (↑(insert e S) : Set (Sym2 V)) := by
      rw [deleteEdges_deleteEdges, Finset.coe_insert, Set.insert_eq]
    have hc' : ((G.deleteEdges {e}).deleteEdges (S : Set (Sym2 V))).Colorable k := hdel ▸ hc
    have hstep : (G.deleteEdges {e}).Colorable (k + S.card) := ih hc'
    have hG : G.Colorable ((k + S.card) + 1) := colorable_of_deleteEdges_singleton hstep
    rwa [Finset.card_insert_of_notMem he, ← add_assoc]

/-- Iterated chromatic reduction bound: for any finite set `S : Finset (Sym2 V)`,
`G.chromaticNumber ≤ (G.deleteEdges S).chromaticNumber + S.card`. -/
theorem chromaticNumber_le_deleteEdges_add_card (S : Finset (Sym2 V)) :
    G.chromaticNumber ≤ (G.deleteEdges (S : Set (Sym2 V))).chromaticNumber + S.card := by
  by_cases htop : (G.deleteEdges (S : Set (Sym2 V))).chromaticNumber = ⊤
  · simp [htop]
  · have hcol := colorable_of_chromaticNumber_ne_top htop
    have hcolG := colorable_of_deleteEdges_finset hcol
    calc G.chromaticNumber
        ≤ (((G.deleteEdges (S : Set (Sym2 V))).chromaticNumber.toNat + S.card : ℕ) : ℕ∞) :=
          hcolG.chromaticNumber_le
      _ = ((G.deleteEdges (S : Set (Sym2 V))).chromaticNumber.toNat : ℕ∞) + S.card := by
          push_cast; rfl
      _ = (G.deleteEdges (S : Set (Sym2 V))).chromaticNumber + S.card := by
          rw [ENat.natCast_toNat htop]

end ChromaticReduction

/-! ### 3. Graphs with Vanishing Edge Toric Ideal -/

section ZeroEdgeToricIdeal

variable {V K : Type*} [CommRing K]

private lemma finsupp_prod_X_eq_monomial {α : Type*} (n : ℕ) (f : Fin n → α) :
    (∏ i : Fin n, MvPolynomial.X (R := K) (f i)) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih (fun i ↦ f i.castSucc),
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finsupp_sum_single_apply_eq_zero {α : Type*} {n : ℕ} (f : Fin n → α) (a : α)
    (h : ∀ j : Fin n, f j ≠ a) :
    (∑ j : Fin n, Finsupp.single (f j) (1 : ℕ)) a = 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Finsupp.add_apply,
      ih (fun j ↦ f j.castSucc) (fun j ↦ h j.castSucc),
      Finsupp.single_eq_of_ne (h (Fin.last m)).symm, zero_add]

private lemma finsupp_sum_single_apply_pos {α : Type*} {n : ℕ} (f : Fin n → α) (i₀ : Fin n) :
    1 ≤ (∑ j : Fin n, Finsupp.single (f j) (1 : ℕ)) (f i₀) := by
  classical
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Finsupp.add_apply]
    rcases Fin.eq_castSucc_or_eq_last i₀ with ⟨j, rfl⟩ | rfl
    · have := ih (fun j ↦ f j.castSucc) j
      omega
    · have : Finsupp.single (f (Fin.last m)) (1 : ℕ) (f (Fin.last m)) = 1 :=
        Finsupp.single_eq_same
      omega

/-- If an indexed even closed walk `W` has an edge appearing in `W.oddEdges` and not in
`W.evenEdges`, then its walk binomial `W.binomial K` is nonzero over any nontrivial commutative
ring `K`. -/
private lemma binomial_ne_zero_of_oddEdge_notMem_evenEdges [Nontrivial K]
    {G : SimpleGraph V} {t : ℕ} (W : G.EvenClosedWalk t) (i₀ : Fin t)
    (hnot : W.oddEdge i₀ ∉ W.evenEdges) :
    W.binomial K ≠ 0 := by
  classical
  have heven : W.evenMonomial K =
      MvPolynomial.monomial (∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1) 1 := by
    rw [EvenClosedWalk.evenMonomial_def, finsupp_prod_X_eq_monomial]
  have hodd : W.oddMonomial K =
      MvPolynomial.monomial (∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1) 1 := by
    rw [EvenClosedWalk.oddMonomial_def, finsupp_prod_X_eq_monomial]
  let α_even := ∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1
  let α_odd := ∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1
  have hne : α_even ≠ α_odd := by
    intro heq
    have happ := congrArg (fun g : G.edgeSet →₀ ℕ ↦ g (W.oddEdgeElem i₀)) heq
    have hzero : α_even (W.oddEdgeElem i₀) = 0 :=
      finsupp_sum_single_apply_eq_zero W.evenEdgeElem (W.oddEdgeElem i₀)
        (fun j hj ↦ hnot ⟨j, congrArg Subtype.val hj⟩)
    have hpos : 1 ≤ α_odd (W.oddEdgeElem i₀) :=
      finsupp_sum_single_apply_pos W.oddEdgeElem i₀
    omega
  intro h0
  have hc := congrArg (fun p : MvPolynomial G.edgeSet K ↦ p.coeff α_even) h0
  rw [EvenClosedWalk.binomial_def, heven, hodd, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne.symm h)),
    sub_zero] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

/-- If a closed even walk `w` has an edge `e` occurring at a unique index in `w.edges`, then
`G.edgeToricIdeal K ≠ ⊥`. -/
private lemma edgeToricIdeal_ne_bot_of_even_walk_unique_edge [Nontrivial K]
    {G : SimpleGraph V} {u : V} (w : G.Walk u u) (heven : Even w.length)
    {e : Sym2 V} (hmem : e ∈ w.edges) (huniq : ∀ i j : ℕ, (hi : i < w.edges.length) →
      (hj : j < w.edges.length) → w.edges[i] = e → w.edges[j] = e → i = j) :
    G.edgeToricIdeal K ≠ ⊥ := by
  intro hbot
  have hpos : 0 < w.length := by
    rw [← w.length_edges]
    exact List.length_pos_of_mem hmem
  rcases heven with ⟨t, ht_eq⟩
  have ht : 1 ≤ t := by omega
  have hw_len : w.length = 2 * t := by omega
  let W : G.EvenClosedWalk t := EvenClosedWalk.ofWalk w hw_len
  obtain ⟨k, hk_raw, hke⟩ := List.getElem_of_mem hmem
  have hk : k < 2 * t := by rwa [w.length_edges, hw_len] at hk_raw
  have edge_at : ∀ m : ℕ, (hm : m < 2 * t) →
      (w.edges[m]'(by rw [w.length_edges, hw_len]; exact hm)) =
        s(w.getVert m, w.getVert (m + 1)) :=
    fun m _ ↦ w.getElem_edges _
  have oddEdge_eq : ∀ i : Fin t,
      W.oddEdge i = w.edges[2 * i.val]'(by rw [w.length_edges, hw_len]; omega) := by
    intro i
    rw [edge_at (2 * i.val) (by omega), EvenClosedWalk.oddEdge_def,
      EvenClosedWalk.ofWalk_x, EvenClosedWalk.ofWalk_y]
  have evenEdge_eq : ∀ i : Fin t,
      W.evenEdge i = w.edges[2 * i.val + 1]'(by rw [w.length_edges, hw_len]; omega) := by
    intro i
    rw [edge_at (2 * i.val + 1) (by omega), EvenClosedWalk.evenEdge_def,
      EvenClosedWalk.ofWalk_y, EvenClosedWalk.ofWalk_x]
    congr 1
    rw [val_finCyclicSucc]
    rcases Nat.lt_or_ge (i.val + 1) t with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, Nat.mul_add, mul_one]
    · have hi_eq : i.val + 1 = t := by omega
      rw [hi_eq, Nat.mod_self, mul_zero, w.getVert_zero,
        show 2 * i.val + 1 + 1 = w.length by omega, w.getVert_length]
  have hbin_mem := W.binomial_mem_edgeToricIdeal K
  rw [hbot, Ideal.mem_bot] at hbin_mem
  rcases Nat.even_or_odd' k with ⟨i₀, rfl | rfl⟩
  · let idx : Fin t := ⟨i₀, by omega⟩
    have hnot : W.oddEdge idx ∉ W.evenEdges := by
      rintro ⟨j, hj⟩
      have hj' : w.edges[2 * j.val + 1]'(by rw [w.length_edges, hw_len]; omega) = e := by
        rw [← evenEdge_eq j, hj, oddEdge_eq idx, hke]
      have heq := huniq (2 * i₀) (2 * j.val + 1)
        (by rw [w.length_edges, hw_len]; omega)
        (by rw [w.length_edges, hw_len]; omega) hke hj'
      omega
    exact binomial_ne_zero_of_oddEdge_notMem_evenEdges W idx hnot hbin_mem
  · let idx : Fin t := ⟨i₀, by omega⟩
    have hswap_zero : W.swap.binomial K = 0 := by
      rw [EvenClosedWalk.binomial_swap, hbin_mem, neg_zero]
    have hnot : W.swap.oddEdge idx ∉ W.swap.evenEdges := by
      rw [EvenClosedWalk.oddEdge_swap, EvenClosedWalk.evenEdges_swap]
      rintro ⟨j, hj⟩
      have hj' : w.edges[2 * j.val]'(by rw [w.length_edges, hw_len]; omega) = e := by
        rw [← oddEdge_eq j, hj, evenEdge_eq idx, hke]
      have heq := huniq (2 * i₀ + 1) (2 * j.val)
        (by rw [w.length_edges, hw_len]; omega)
        (by rw [w.length_edges, hw_len]; omega) hke hj'
      omega
    exact binomial_ne_zero_of_oddEdge_notMem_evenEdges W.swap idx hnot hswap_zero

private lemma unique_index_of_count_eq_one [DecidableEq V] {l : List (Sym2 V)} {e : Sym2 V}
    (hcount : l.count e = 1) :
    e ∈ l ∧ ∀ i j : ℕ, (hi : i < l.length) → (hj : j < l.length) →
      l[i] = e → l[j] = e → i = j := by
  have hmem : e ∈ l := List.count_pos_iff.mp (by omega)
  refine ⟨hmem, fun i j hi hj hie hje ↦ ?_⟩
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this j i hj hi hje hie (Ne.symm hne) (by omega)
  have hsplit : l = l.take (i + 1) ++ l.drop (i + 1) := (List.take_append_drop (i + 1) l).symm
  have hmem1 : e ∈ l.take (i + 1) := by
    have hi_take : i < (l.take (i + 1)).length := by rw [List.length_take]; omega
    have hget_take : (l.take (i + 1))[i] = e := by rw [List.getElem_take]; exact hie
    rw [← hget_take]
    exact List.getElem_mem hi_take
  have hmem2 : e ∈ l.drop (i + 1) := by
    have hj_drop : j - (i + 1) < (l.drop (i + 1)).length := by
      rw [List.length_drop]; omega
    have hget_drop : (l.drop (i + 1))[j - (i + 1)] = e := by
      rw [List.getElem_drop]
      convert hje using 2
      omega
    rw [← hget_drop]
    exact List.getElem_mem hj_drop
  have hc1 : 1 ≤ (l.take (i + 1)).count e := List.one_le_count_iff.mpr hmem1
  have hc2 : 1 ≤ (l.drop (i + 1)).count e := List.one_le_count_iff.mpr hmem2
  have hcsum : l.count e = (l.take (i + 1)).count e + (l.drop (i + 1)).count e := by
    conv_lhs => rw [hsplit]
    exact List.count_append
  omega

/-- Over a nontrivial commutative ring `K`, if `G.edgeToricIdeal K = ⊥`, then `G` has no simple
cycle of even length. -/
theorem not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot [Nontrivial K]
    {G : SimpleGraph V} (hzero : G.edgeToricIdeal K = ⊥)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ¬ Even c.length := by
  classical
  intro heven
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges (Walk.edges_eq_nil.not.mpr hc.not_nil)
  have hcount : c.edges.count e = 1 := List.count_eq_one_of_mem hc.isTrail.edges_nodup he
  obtain ⟨_, huniq⟩ := unique_index_of_count_eq_one hcount
  exact edgeToricIdeal_ne_bot_of_even_walk_unique_edge c heven he huniq hzero

/-- Over a nontrivial commutative ring `K`, if `G` is connected and `G.edgeToricIdeal K = ⊥`,
then no two simple cycles in `G` can be edge-disjoint. -/
private lemma not_disjoint_edges_of_isCycle_of_edgeToricIdeal_eq_bot [Nontrivial K]
    {G : SimpleGraph V} (hconn : G.Connected) (hzero : G.edgeToricIdeal K = ⊥)
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) :
    ¬ c₁.edges.Disjoint c₂.edges := by
  classical
  intro hdisj
  have hodd₁ : Odd c₁.length :=
    Nat.not_even_iff_odd.mp (not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot hzero hc₁)
  have hodd₂ : Odd c₂.length :=
    Nat.not_even_iff_odd.mp (not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot hzero hc₂)
  by_cases hshare : ∃ w, w ∈ c₁.support ∧ w ∈ c₂.support
  · obtain ⟨w, hw₁, hw₂⟩ := hshare
    let r₁ := c₁.rotate w hw₁
    let r₂ := c₂.rotate w hw₂
    let W := r₁.append r₂
    have hevenW : Even W.length := by
      change Even ((c₁.rotate w hw₁).append (c₂.rotate w hw₂)).length
      rw [Walk.length_append, c₁.length_rotate w hw₁, c₂.length_rotate w hw₂]
      exact hodd₁.add_odd hodd₂
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil r₁.edges
      (Walk.edges_eq_nil.not.mpr (hc₁.rotate hw₁).not_nil)
    have he_c₁ : e ∈ c₁.edges := (c₁.rotate_edges w hw₁).mem_iff.mp he
    have he_not_r₂ : e ∉ r₂.edges := fun h2 ↦
      hdisj he_c₁ ((c₂.rotate_edges w hw₂).mem_iff.mp h2)
    have hcount₁ : r₁.edges.count e = 1 :=
      List.count_eq_one_of_mem (hc₁.rotate hw₁).isTrail.edges_nodup he
    have hcount₂ : r₂.edges.count e = 0 := List.count_eq_zero.mpr he_not_r₂
    have hcountW : W.edges.count e = 1 := by
      rw [Walk.edges_append, List.count_append, hcount₁, hcount₂]
    obtain ⟨heW, huniq⟩ := unique_index_of_count_eq_one hcountW
    exact edgeToricIdeal_ne_bot_of_even_walk_unique_edge W hevenW heW huniq hzero
  · push Not at hshare
    let S : Set ℕ := {n | ∃ (x y : V) (p : G.Walk x y),
      x ∈ c₁.support ∧ y ∈ c₂.support ∧ p.length = n}
    have hS_ne : S.Nonempty := by
      obtain ⟨p⟩ := hconn u₁ u₂
      exact ⟨p.length, u₁, u₂, p, c₁.start_mem_support, c₂.start_mem_support, rfl⟩
    obtain ⟨x, y, p, hx, hy, hplen⟩ := Nat.find_spec hS_ne
    have hp_notMem_c₁ : ∀ e ∈ c₁.edges, e ∉ p.edges := by
      intro e he_c₁ he_p
      induction e using Sym2.ind with
      | _ a b =>
        have ha_p : a ∈ p.support := p.fst_mem_support_of_mem_edges he_p
        have hb_p : b ∈ p.support := p.snd_mem_support_of_mem_edges he_p
        have ha_c₁ : a ∈ c₁.support := c₁.fst_mem_support_of_mem_edges he_c₁
        have hb_c₁ : b ∈ c₁.support := c₁.snd_mem_support_of_mem_edges he_c₁
        have hab_ne : a ≠ b := (c₁.adj_of_mem_edges he_c₁).ne
        by_cases hax : a = x
        · have hbx : b ≠ x := fun h ↦ hab_ne (hax.trans h.symm)
          let q := p.dropUntil b hb_p
          have hlt : q.length < p.length := p.length_dropUntil_lt_length hb_p hbx
          have hqS : q.length ∈ S := ⟨b, y, q, hb_c₁, hy, rfl⟩
          exact Nat.find_min hS_ne (hplen ▸ hlt) hqS
        · let q := p.dropUntil a ha_p
          have hlt : q.length < p.length := p.length_dropUntil_lt_length ha_p hax
          have hqS : q.length ∈ S := ⟨a, y, q, ha_c₁, hy, rfl⟩
          exact Nat.find_min hS_ne (hplen ▸ hlt) hqS
    let r₁ := c₁.rotate x hx
    let r₂ := c₂.rotate y hy
    let W : G.Walk x x := r₁.append (p.append (r₂.append p.reverse))
    have hevenW : Even W.length := by
      have hlenW : W.length = c₁.length + (p.length + (c₂.length + p.length)) := by
        simp only [W, r₁, r₂, Walk.length_append, Walk.length_reverse,
          c₁.length_rotate x hx, c₂.length_rotate y hy]
      rcases hodd₁ with ⟨m₁, hm₁⟩
      rcases hodd₂ with ⟨m₂, hm₂⟩
      exact ⟨m₁ + m₂ + p.length + 1, by omega⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil r₁.edges
      (Walk.edges_eq_nil.not.mpr (hc₁.rotate hx).not_nil)
    have he_c₁ : e ∈ c₁.edges := (c₁.rotate_edges x hx).mem_iff.mp he
    have he_not_r₂ : e ∉ r₂.edges := fun h2 ↦
      hdisj he_c₁ ((c₂.rotate_edges y hy).mem_iff.mp h2)
    have he_not_p : e ∉ p.edges := hp_notMem_c₁ e he_c₁
    have he_not_prev : e ∉ p.reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse]
      exact he_not_p
    have hcount₁ : r₁.edges.count e = 1 :=
      List.count_eq_one_of_mem (hc₁.rotate hx).isTrail.edges_nodup he
    have hcountW : W.edges.count e = 1 := by
      simp only [W, Walk.edges_append, List.count_append, hcount₁,
        List.count_eq_zero.mpr he_not_p, List.count_eq_zero.mpr he_not_r₂,
        List.count_eq_zero.mpr he_not_prev]
    obtain ⟨heW, huniq⟩ := unique_index_of_count_eq_one hcountW
    exact edgeToricIdeal_ne_bot_of_even_walk_unique_edge W hevenW heW huniq hzero

/-- Extract a chord/ear path along a simple cycle `c₁` through an edge `e ∈ c₁.edges \ c₂.edges`
whose endpoints lie in `c₂.support` and whose internal vertices lie outside `c₂.support`. -/
private lemma exists_ear_along_cycle {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hshare : ∃ w, w ∈ c₁.support ∧ w ∈ c₂.support)
    {e : Sym2 V} (he₁ : e ∈ c₁.edges) (he₂ : e ∉ c₂.edges) :
    (∃ (w : V) (q : G.Walk w w), q.IsCycle ∧ q.edges.Disjoint c₂.edges) ∨
      ∃ (x y : V) (q : G.Walk x y),
        x ≠ y ∧ q.IsPath ∧ x ∈ c₂.support ∧ y ∈ c₂.support ∧
        q.edges.Disjoint c₂.edges ∧
        ∀ z ∈ q.support, z ∈ c₂.support → z = x ∨ z = y := by
  classical
  obtain ⟨w₀, hw₀₁, hw₀₂⟩ := hshare
  let r := c₁.rotate w₀ hw₀₁
  have hr : r.IsCycle := hc₁.rotate hw₀₁
  have her : e ∈ r.edges := (c₁.rotate_edges w₀ hw₀₁).mem_iff.mpr he₁
  obtain ⟨k, hk_edges, hke⟩ := List.getElem_of_mem her
  have hk_lt : k < r.length := by rwa [r.length_edges] at hk_edges
  let P₁ : ℕ → Prop := fun m ↦ m ≤ k ∧ r.getVert (k - m) ∈ c₂.support
  have hP₁ : ∃ m, P₁ m := ⟨k, le_rfl, by simpa [P₁] using hw₀₂⟩
  let m₁ := Nat.find hP₁
  have hm₁_spec : m₁ ≤ k ∧ r.getVert (k - m₁) ∈ c₂.support := Nat.find_spec hP₁
  let i := k - m₁
  let P₂ : ℕ → Prop := fun j ↦ k + 1 ≤ j ∧ j ≤ r.length ∧ r.getVert j ∈ c₂.support
  have hP₂ : ∃ j, P₂ j := ⟨r.length, by omega, le_rfl, by simpa [P₂] using hw₀₂⟩
  let j := Nat.find hP₂
  have hj_spec : k + 1 ≤ j ∧ j ≤ r.length ∧ r.getVert j ∈ c₂.support := Nat.find_spec hP₂
  have hij : i < j := by omega
  have hint_notMem : ∀ t : ℕ, 0 < t → t < j - i → r.getVert (i + t) ∉ c₂.support := by
    intro t ht_pos ht_lt hmem
    rcases le_or_gt (i + t) k with hle | hgt
    · have hm_lt : k - (i + t) < m₁ := by omega
      exact Nat.find_min hP₁ hm_lt ⟨by omega, by convert hmem using 2; omega⟩
    · have hj_lt : i + t < j := by omega
      exact Nat.find_min hP₂ hj_lt ⟨by omega, by omega, hmem⟩
  by_cases hij_full : i = 0 ∧ j = r.length
  · rcases hij_full with ⟨hi0, hjr⟩
    refine Or.inl ⟨w₀, r, hr, List.disjoint_left.mpr fun f hfr hfc₂ ↦ ?_⟩
    obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hfr
    have hm_len : m < r.length := by rwa [r.length_edges] at hm_lt
    have hf_eq : r.edges[m] = s(r.getVert m, r.getVert (m + 1)) := r.getElem_edges _
    rw [hf_eq] at hfc₂
    have hv₁ : r.getVert m ∈ c₂.support := c₂.fst_mem_support_of_mem_edges hfc₂
    have hv₂ : r.getVert (m + 1) ∈ c₂.support := c₂.snd_mem_support_of_mem_edges hfc₂
    have hr3 := hr.three_le_length
    rcases eq_or_ne m 0 with rfl | hm0
    · exact hint_notMem 1 (by omega) (by omega) (by simpa [hi0] using hv₂)
    · exact hint_notMem m (by omega) (by omega) (by simpa [hi0] using hv₁)
  · let x := r.getVert i
    let y := r.getVert j
    let q : G.Walk x y := ((r.take j).drop i).copy
      (by rw [r.take_getVert j i, Nat.min_eq_right (by omega)]) rfl
    have hq_len : q.length = j - i := by
      simp [q, Walk.drop_length, Walk.take_length, Nat.min_eq_left hj_spec.2.1]
    have hq_getVert : ∀ t ≤ j - i, q.getVert t = r.getVert (i + t) := by
      intro t ht
      simp only [q, Walk.getVert_copy, Walk.drop_getVert, Walk.take_getVert]
      rw [Nat.min_eq_right (by omega)]
    have hq_inj : Set.InjOn q.getVert {a | a ≤ q.length} := by
      intro a ha b hb hab
      simp only [Set.mem_ofPred_eq, hq_len] at ha hb
      rw [hq_getVert a ha, hq_getVert b hb] at hab
      by_cases hi0 : i = 0
      · have hjlt : j < r.length := by omega
        have := hr.getVert_injOn' (by omega : i + a ≤ r.length - 1)
          (by omega : i + b ≤ r.length - 1) hab
        omega
      · have := hr.getVert_injOn (by omega : 1 ≤ i + a ∧ i + a ≤ r.length)
          (by omega : 1 ≤ i + b ∧ i + b ≤ r.length) hab
        omega
    have hq_path : q.IsPath := (Walk.IsPath.getVert_injOn_iff q).mp hq_inj
    have hxy_ne : x ≠ y := by
      intro hxy
      have h0j : q.getVert 0 = q.getVert (j - i) := by
        rw [hq_getVert 0 (by omega), hq_getVert (j - i) le_rfl, Nat.add_zero,
          Nat.add_sub_of_le (by omega)]
        exact hxy
      have := hq_inj (by simp) (by simp [hq_len]) h0j
      omega
    have hq_internal : ∀ z ∈ q.support, z ∈ c₂.support → z = x ∨ z = y := by
      intro z hz hzc₂
      obtain ⟨t, rfl, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      rw [hq_len] at ht_le
      rcases eq_or_ne t 0 with rfl | ht0
      · exact Or.inl q.getVert_zero
      · rcases eq_or_ne t (j - i) with rfl | htj
        · exact Or.inr (by rw [← hq_len, Walk.getVert_length])
        · exfalso
          rw [hq_getVert t ht_le] at hzc₂
          exact hint_notMem t (by omega) (by omega) hzc₂
    have hq_disj : q.edges.Disjoint c₂.edges := by
      rw [List.disjoint_left]
      intro f hfq hfc₂
      by_cases hjlen : j - i = 1
      · have hik : i = k := by omega
        have hjk : j = k + 1 := by omega
        have hq_edges : q.edges = [e] := by
          apply List.ext_getElem
          · rw [q.length_edges, hq_len, hjlen, List.length_singleton]
          · intro n hn₁ _
            have hn0 : n = 0 := by rw [q.length_edges, hq_len, hjlen] at hn₁; omega
            subst hn0
            rw [List.getElem_singleton, q.getElem_edges _,
              hq_getVert 0 (by omega), hq_getVert 1 (by omega),
              show i + 0 = k by omega, show i + 1 = k + 1 by omega,
              ← r.getElem_edges hk_edges, hke]
        rw [hq_edges, List.mem_singleton] at hfq
        exact he₂ (hfq ▸ hfc₂)
      · obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hfq
        have hm_len : m < j - i := by rwa [q.length_edges, hq_len] at hm_lt
        have hf_eq : q.edges[m] = s(q.getVert m, q.getVert (m + 1)) := q.getElem_edges _
        rw [hf_eq] at hfc₂
        have hv₁ : q.getVert m ∈ c₂.support := c₂.fst_mem_support_of_mem_edges hfc₂
        have hv₂ : q.getVert (m + 1) ∈ c₂.support := c₂.snd_mem_support_of_mem_edges hfc₂
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [hq_getVert 1 (by omega)] at hv₂
          exact hint_notMem 1 (by omega) (by omega) hv₂
        · rw [hq_getVert m (by omega)] at hv₁
          exact hint_notMem m (by omega) (by omega) hv₁
    exact Or.inr ⟨x, y, q, hxy_ne, hq_path, hm₁_spec.2, hj_spec.2.2, hq_disj, hq_internal⟩

/-- Over a nontrivial commutative ring `K`, if `G` is connected and `G.edgeToricIdeal K = ⊥`,
then any two simple cycles in `G` have the exact same set of edges. -/
theorem edges_eq_of_isCycle_of_edgeToricIdeal_eq_bot [Nontrivial K]
    {G : SimpleGraph V} (hconn : G.Connected) (hzero : G.edgeToricIdeal K = ⊥)
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (e : Sym2 V) :
    e ∈ c₁.edges ↔ e ∈ c₂.edges := by
  classical
  suffices hsub : ∀ {v₁ v₂ : V} {d₁ : G.Walk v₁ v₁} {d₂ : G.Walk v₂ v₂},
      d₁.IsCycle → d₂.IsCycle → ∀ f, f ∈ d₁.edges → f ∈ d₂.edges from
    ⟨hsub hc₁ hc₂ e, hsub hc₂ hc₁ e⟩
  intro v₁ v₂ d₁ d₂ hd₁ hd₂ f hf₁
  by_contra hf₂
  have hnot_disj := not_disjoint_edges_of_isCycle_of_edgeToricIdeal_eq_bot hconn hzero hd₁ hd₂
  rw [List.disjoint_left] at hnot_disj
  push Not at hnot_disj
  obtain ⟨g, hg₁, hg₂⟩ := hnot_disj
  have hshare : ∃ w, w ∈ d₁.support ∧ w ∈ d₂.support := by
    induction g using Sym2.ind with
    | _ a _ =>
      exact ⟨a, d₁.fst_mem_support_of_mem_edges hg₁, d₂.fst_mem_support_of_mem_edges hg₂⟩
  rcases exists_ear_along_cycle hd₁ hshare hf₁ hf₂ with
    ⟨w, q, hq, hq_disj⟩ | ⟨x, y, q, hxy_ne, hq_path, hx₂, hy₂, hq_disj, hq_int⟩
  · exact not_disjoint_edges_of_isCycle_of_edgeToricIdeal_eq_bot hconn hzero hq hd₂ hq_disj
  · let c₂r := d₂.rotate x hx₂
    have hc₂r : c₂r.IsCycle := hd₂.rotate hx₂
    have hy_r : y ∈ c₂r.support := (d₂.mem_support_rotate_iff x hx₂).mpr hy₂
    let p₁ : G.Walk x y := c₂r.takeUntil y hy_r
    let p₂_rev : G.Walk y x := c₂r.dropUntil y hy_r
    let p₂ : G.Walk x y := p₂_rev.reverse
    have hp₁_path : p₁.IsPath := hc₂r.isPath_takeUntil hy_r
    have hp₂_path : p₂.IsPath := by
      have happ_cyc : (p₁.append p₂_rev).IsCycle := by
        change ((c₂r.takeUntil y hy_r).append (c₂r.dropUntil y hy_r)).IsCycle
        rwa [c₂r.take_spec hy_r]
      exact (happ_cyc.isPath_of_append_right (Walk.not_nil_of_ne hxy_ne)).reverse
    have hdisj_tail : ∀ {p : G.Walk x y}, p.IsPath → p.edges ⊆ c₂r.edges →
        (∀ z ∈ p.support, z ∈ d₂.support) →
        q.support.tail.Disjoint p.reverse.support.tail ∧
          (1 < q.length ∨ 1 < p.reverse.length) := by
      intro p hp hp_edges hp_supp
      refine ⟨List.disjoint_left.mpr fun z hzq hzp ↦ ?_, ?_⟩
      · have hzq_supp : z ∈ q.support := List.mem_of_mem_tail hzq
        have hzp_supp : z ∈ p.reverse.support := List.mem_of_mem_tail hzp
        have hzd₂ : z ∈ d₂.support :=
          hp_supp z (by rwa [Walk.support_reverse, List.mem_reverse] at hzp_supp)
        rcases hq_int z hzq_supp hzd₂ with rfl | rfl
        · have hnd := hq_path.support_nodup
          have hq_nn : ¬ q.Nil := Walk.not_nil_of_ne hxy_ne
          rw [← q.cons_support_tail hq_nn, q.support_tail_of_not_nil hq_nn,
            List.nodup_cons] at hnd
          exact hnd.1 hzq
        · have hnd := hp.reverse.support_nodup
          have hp_nn : ¬ p.reverse.Nil := Walk.not_nil_of_ne hxy_ne.symm
          rw [← p.reverse.cons_support_tail hp_nn, p.reverse.support_tail_of_not_nil hp_nn,
            List.nodup_cons] at hnd
          exact hnd.1 hzp
      · by_contra hle1
        push Not at hle1
        have hq_pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hxy_ne)
        have hp_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hxy_ne)
        rw [Walk.length_reverse] at hle1
        have hq1 : q.length = 1 := by omega
        have hp1 : p.length = 1 := by omega
        have hxy_adj_q : s(x, y) ∈ q.edges := by
          cases q with
          | nil => simp at hq1
          | @cons _ z _ hadj q' =>
            cases q' with
            | nil => simp
            | cons _ _ => simp at hq1
        have hxy_adj_p : s(x, y) ∈ p.edges := by
          cases p with
          | nil => simp at hp1
          | @cons _ z _ hadj p' =>
            cases p' with
            | nil => simp
            | cons _ _ => simp at hp1
        have hxy_c₂ : s(x, y) ∈ d₂.edges :=
          (d₂.rotate_edges x hx₂).mem_iff.mp (hp_edges hxy_adj_p)
        exact List.disjoint_left.mp hq_disj hxy_adj_q hxy_c₂
    have hc_p₁ : (q.append p₁.reverse).IsCycle := by
      obtain ⟨hd, hl⟩ := hdisj_tail hp₁_path (c₂r.edges_takeUntil_subset_edges hy_r)
        (fun z hz ↦ (d₂.mem_support_rotate_iff x hx₂).mp
          (c₂r.support_takeUntil_subset_support hy_r hz))
      exact hq_path.isCycle_append hp₁_path.reverse hd hl
    have hc_p₂ : (q.append p₂.reverse).IsCycle := by
      obtain ⟨hd, hl⟩ := hdisj_tail hp₂_path
        (fun f hf ↦ c₂r.edges_dropUntil_subset_edges hy_r (by
          change f ∈ p₂_rev.reverse.edges at hf
          rwa [Walk.edges_reverse, List.mem_reverse] at hf))
        (fun z hz ↦ (d₂.mem_support_rotate_iff x hx₂).mp
          (c₂r.support_dropUntil_subset_support hy_r (by
            change z ∈ p₂_rev.reverse.support at hz
            rwa [Walk.support_reverse, List.mem_reverse] at hz)))
      exact hq_path.isCycle_append hp₂_path.reverse hd hl
    have hsum_odd : Odd (p₁.length + p₂.length) := by
      have hlen_eq : p₁.length + p₂.length = d₂.length := by
        have hts := congrArg Walk.length (c₂r.take_spec hy_r)
        rw [Walk.length_append, d₂.length_rotate x hx₂] at hts
        simpa [p₁, p₂, p₂_rev] using hts
      rw [hlen_eq]
      exact Nat.not_even_iff_odd.mp
        (not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot hzero hd₂)
    have hnot_even₁ := not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot hzero hc_p₁
    have hnot_even₂ := not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot hzero hc_p₂
    rw [Walk.length_append, Walk.length_reverse] at hnot_even₁ hnot_even₂
    rcases Nat.even_or_odd' q.length with ⟨mq, hmq | hmq⟩ <;>
      rcases Nat.even_or_odd' p₁.length with ⟨mp₁, hmp₁ | hmp₁⟩ <;>
      rcases Nat.even_or_odd' p₂.length with ⟨mp₂, hmp₂ | hmp₂⟩
    · exact hnot_even₁ ⟨mq + mp₁, by omega⟩
    · exact hnot_even₁ ⟨mq + mp₁, by omega⟩
    · exact hnot_even₂ ⟨mq + mp₂, by omega⟩
    · rcases hsum_odd with ⟨ms, hms⟩; omega
    · rcases hsum_odd with ⟨ms, hms⟩; omega
    · exact hnot_even₂ ⟨mq + mp₂ + 1, by omega⟩
    · exact hnot_even₁ ⟨mq + mp₁ + 1, by omega⟩
    · exact hnot_even₁ ⟨mq + mp₁ + 1, by omega⟩

/-- Over a nontrivial commutative ring `K`, a connected finite simple graph `G` with
`G.edgeToricIdeal K = ⊥` has at most one unoriented simple cycle (`G.allSimpleCycles.card ≤ 1`). -/
theorem card_allSimpleCycles_le_one_of_edgeToricIdeal_eq_bot [Nontrivial K]
    [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hzero : G.edgeToricIdeal K = ⊥) :
    G.allSimpleCycles.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun γ₁ _ γ₂ _ ↦ ?_
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := γ₁.exists_ofWalk_eq
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := γ₂.exists_ofWalk_eq
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff]
  exact edges_eq_of_isCycle_of_edgeToricIdeal_eq_bot hconn hzero hc₁ hc₂ e

/-- Over a nontrivial commutative ring `K`, a connected bipartite simple graph with
`G.edgeToricIdeal K = ⊥` is a tree. -/
theorem isTree_of_isBipartite_of_edgeToricIdeal_eq_bot [Nontrivial K]
    {G : SimpleGraph V} (hconn : G.Connected) (hzero : G.edgeToricIdeal K = ⊥)
    (hbip : G.IsBipartite) :
    G.IsTree := by
  refine ⟨hconn, fun u c hc ↦ ?_⟩
  have heven : Even c.length := isBipartite_iff_forall_walk_even.mp hbip u c
  exact not_even_length_of_isCycle_of_edgeToricIdeal_eq_bot hzero hc heven

/-- Over a nontrivial commutative ring `K`, a connected bipartite finite simple graph with
`G.edgeToricIdeal K = ⊥` satisfies `G.edgeSet.ncard + 1 = Nat.card V`. -/
theorem ncard_edgeSet_add_one_of_isBipartite_of_edgeToricIdeal_eq_bot [Nontrivial K]
    [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (hzero : G.edgeToricIdeal K = ⊥)
    (hbip : G.IsBipartite) :
    G.edgeSet.ncard + 1 = Nat.card V :=
  (isTree_of_isBipartite_of_edgeToricIdeal_eq_bot hconn hzero hbip).ncard_edgeSet_add_one

/-- Over a nontrivial commutative ring `K`, a connected non-bipartite finite simple graph with
`G.edgeToricIdeal K = ⊥` is unicyclic. -/
theorem isUnicyclic_of_not_isBipartite_of_edgeToricIdeal_eq_bot [Nontrivial K]
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hzero : G.edgeToricIdeal K = ⊥) (hnb : ¬ G.IsBipartite) :
    G.IsUnicyclic := by
  classical
  rw [isUnicyclic_iff_connected_and_card_allSimpleCycles_eq_one]
  refine ⟨hconn, le_antisymm ?_ ?_⟩
  · exact card_allSimpleCycles_le_one_of_edgeToricIdeal_eq_bot hconn hzero
  · rw [isBipartite_iff_not_exists_odd_isCycle] at hnb
    push Not at hnb
    obtain ⟨u, c, hc, _⟩ := hnb
    exact Finset.card_pos.mpr ⟨SimpleCycle.ofWalk c hc, mem_allSimpleCycles G _⟩

/-- Over a nontrivial commutative ring `K`, a connected non-bipartite finite simple graph with
`G.edgeToricIdeal K = ⊥` satisfies `G.edgeSet.ncard = Nat.card V`. -/
theorem ncard_edgeSet_of_not_isBipartite_of_edgeToricIdeal_eq_bot [Nontrivial K]
    [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (hzero : G.edgeToricIdeal K = ⊥)
    (hnb : ¬ G.IsBipartite) :
    G.edgeSet.ncard = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have huni := isUnicyclic_of_not_isBipartite_of_edgeToricIdeal_eq_bot hconn hzero hnb
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  exact huni.2

/-- Over a nontrivial commutative ring `K`, a connected non-bipartite finite simple graph with
`G.edgeToricIdeal K = ⊥` is obtained from a tree by adding a single edge (equivalently, deleting a
suitable edge of `G` yields a tree). -/
theorem exists_deleteEdge_isTree_of_not_isBipartite_of_edgeToricIdeal_eq_bot [Nontrivial K]
    [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (hzero : G.edgeToricIdeal K = ⊥)
    (hnb : ¬ G.IsBipartite) :
    ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsTree := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact (isUnicyclic_of_not_isBipartite_of_edgeToricIdeal_eq_bot hconn hzero hnb)
    |>.exists_deleteEdge_isTree

/-- Pulling back a vanishing edge toric ideal along an injective graph homomorphism preserves
vanishing of the edge toric ideal. -/
private lemma edgeToricIdeal_eq_bot_of_hom_injective {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H →g G) (hf : Function.Injective f)
    (hzero : G.edgeToricIdeal K = ⊥) :
    H.edgeToricIdeal K = ⊥ := by
  let φ : H.edgeSet → G.edgeSet := fun e ↦
    ⟨e.1.map f, by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => exact f.map_adj hs⟩
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ heq
    apply Subtype.ext
    exact Sym2.map.injective hf (congrArg Subtype.val heq)
  have hcomm : ∀ p : MvPolynomial H.edgeSet K,
      MvPolynomial.rename f (H.edgeToricHom K p) =
        G.edgeToricHom K (MvPolynomial.rename φ p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p e hp =>
      simp only [map_mul, hp, edgeToricHom_X, MvPolynomial.rename_X, φ]
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => simp [edgeSym2Monomial_mk]
  rw [eq_bot_iff]
  intro p hp
  rw [mem_edgeToricIdeal_iff] at hp
  have hmemG : MvPolynomial.rename φ p ∈ G.edgeToricIdeal K := by
    rw [mem_edgeToricIdeal_iff, ← hcomm, hp, map_zero]
  rw [hzero, Ideal.mem_bot] at hmemG
  exact MvPolynomial.rename_injective φ hφ_inj hmemG

/-- Over a nontrivial commutative ring `K`, every finite simple graph `G` with
`G.edgeToricIdeal K = ⊥` is `3`-colorable. -/
theorem colorable_three_of_edgeToricIdeal_eq_bot [Nontrivial K] [Finite V]
    {G : SimpleGraph V} (hzero : G.edgeToricIdeal K = ⊥) :
    G.Colorable 3 := by
  rw [colorable_iff_forall_connectedComponent]
  intro c
  have : Finite c := Subtype.finite
  have hconn_c : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
  have hinj_c : Function.Injective c.toSimpleGraph_hom := Subtype.val_injective
  have hzero_c : c.toSimpleGraph.edgeToricIdeal K = ⊥ :=
    edgeToricIdeal_eq_bot_of_hom_injective c.toSimpleGraph_hom hinj_c hzero
  by_cases hbip : c.toSimpleGraph.IsBipartite
  · exact hbip.mono (by omega : 2 ≤ 3)
  · obtain ⟨e, _, htree⟩ :=
      exists_deleteEdge_isTree_of_not_isBipartite_of_edgeToricIdeal_eq_bot hconn_c hzero_c hbip
    exact colorable_of_deleteEdges_singleton htree.colorable_two

/-- Over a nontrivial commutative ring `K`, every finite simple graph `G` with
`G.edgeToricIdeal K = ⊥` has chromatic number at most `3`. -/
theorem chromaticNumber_le_three_of_edgeToricIdeal_eq_bot [Nontrivial K] [Finite V]
    {G : SimpleGraph V} (hzero : G.edgeToricIdeal K = ⊥) :
    G.chromaticNumber ≤ 3 :=
  (colorable_three_of_edgeToricIdeal_eq_bot hzero).chromaticNumber_le

end ZeroEdgeToricIdeal

end Papers.arxiv_2502_08069
