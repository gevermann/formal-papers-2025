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

public import Papers.arxiv_2502_08069.PrimitiveBinomials
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Classification of Primitive Closed Even Walks

This module formalizes the structural classification of primitive binomials and their underlying
subgraphs in a simple graph `G : SimpleGraph V`:

1. **Primitive subgraph `primitiveSubgraph G u v`**: the subgraph spanned by all edges in
   `(u + v).support`, together with `primitiveSubgraph_def`, `primitiveSubgraph_le`,
   `edgeSet_primitiveSubgraph`, `mem_edgeSet_primitiveSubgraph_iff`, and reachability of all
   edge-incident vertices (`IsPrimitiveBinomial.reachable_of_adj_primitiveSubgraph`).
2. **Degree and exponent bounds**: total degree at least `2` (`IsPrimitiveBinomial.two_le_sum`,
   `IsPrimitiveBinomial.two_le_totalDegree`), exponent bound `u y ≤ 2` and `u y < deg(u)`
   (`IsPrimitiveBinomial.le_two_and_lt_sum`, `IsPrimitiveBinomial.le_two_and_lt_sum_of_le`), and
   finiteness of primitive binomial exponent pairs on a finite vertex type
   (`finite_primitiveBinomials`).
3. **Subgraph classification**: odd simple cycle extraction from odd closed walks
   (`exists_isCycle_odd_edges_subset`), the even-cycle / two-edge-disjoint-odd-cycles dichotomy
   for `primitiveSubgraph G u v`
   (`IsPrimitiveBinomial.isEvenCycle_or_exists_two_edgeDisjoint_odd_cycles`), the combined
   four-part classification (`IsPrimitiveBinomial.structure_classification`), and existence of a
   non-bridge cycle edge in `(u + v).support` (`IsPrimitiveBinomial.exists_edge_mem_cycle`,
   `IsPrimitiveBinomial.exists_edge_not_isBridge`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2502.08069»`:

* `Papers.«arxiv-2502.08069».primitiveSubgraph`,
  `Papers.«arxiv-2502.08069».primitiveSubgraph_def`,
  `Papers.«arxiv-2502.08069».primitiveSubgraph_le`,
  `Papers.«arxiv-2502.08069».edgeSet_primitiveSubgraph`,
  `Papers.«arxiv-2502.08069».mem_edgeSet_primitiveSubgraph_iff`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.reachable_of_adj_primitiveSubgraph`.
* `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.two_le_sum`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.two_le_totalDegree`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.le_two_and_lt_sum`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.le_two_and_lt_sum_of_le`,
  `Papers.«arxiv-2502.08069».finite_primitiveBinomials`.
* `Papers.«arxiv-2502.08069».exists_isCycle_odd_edges_subset`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.isEvenCycle_or_exists_two_edgeDisjoint_odd_cycles`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.exists_edge_mem_cycle`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.exists_edge_not_isBridge`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.structure_classification`.

## Source correspondence

Corresponds to `RevisedManuscript.tex` (`arXiv:2502.08069v2`),
Theorem 1.3 (`\label{theorem: pcew classification}`):
* Combined statement (parts (i)–(iv)):
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.structure_classification`.
* Connectedness of the subgraph of a primitive binomial:
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.reachable_of_adj_primitiveSubgraph`.
* Part (i):
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.isEvenCycle_or_exists_two_edgeDisjoint_odd_cycles`.
* Part (ii): `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.two_le_sum`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.two_le_totalDegree`.
* Part (iii): `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.le_two_and_lt_sum`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.le_two_and_lt_sum_of_le`.
* Consequences (cycle edge and non-bridge edge in support, finiteness):
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.exists_edge_mem_cycle`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.exists_edge_not_isBridge`,
  `Papers.«arxiv-2502.08069».finite_primitiveBinomials`.
-/

public section

namespace Papers.arxiv_2502_08069

open Finset MvPolynomial SimpleGraph

variable {V : Type*}

/-! ### Classification of primitive closed even walks -/

section Classification

private lemma finsupp_sum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) :
    ((∑ j ∈ s, f j).sum fun _ m ↦ m) = ∑ j ∈ s, (f j).sum fun _ m ↦ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
      Finset.sum_insert ha]

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finsupp.add_apply, ih, Finset.sum_insert hj]

private lemma sum_finsupp_single_fin_card {α : Type*} {t : ℕ} (f : Fin t → α) :
    ((∑ i : Fin t, Finsupp.single (f i) 1).sum fun _ n ↦ n) = t := by
  rw [finsupp_sum_finset_sum]; simp

private lemma sum_single_pos_at {α : Type*} {t : ℕ} (f : Fin t → α) (i : Fin t) :
    0 < (∑ j : Fin t, Finsupp.single (f j) 1) (f i) := by
  classical
  rw [finsupp_finset_sum_apply]
  exact lt_of_lt_of_le (by simp : 0 < Finsupp.single (f i) 1 (f i))
    (Finset.single_le_sum (f := fun j : Fin t ↦ Finsupp.single (f j) 1 (f i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma isPrimitive_rotate {G : SimpleGraph V} {t : ℕ} {W : G.EvenClosedWalk t}
    (hW : W.IsPrimitive) (k : ℕ) : (W.rotate k).IsPrimitive := by
  have hrot : ∀ (f : Fin t → V), Function.Injective f →
      Function.Injective (fun i : Fin t ↦ f ⟨(i.val + k) % t, Nat.mod_lt _ i.pos⟩) := by
    intro f hf i j hij
    have hval := congrArg Fin.val (hf hij)
    dsimp only at hval
    have hmod : (i.val + k) % t = (j.val + k) % t := hval
    have hi := i.isLt
    have hj := j.isLt
    have h1 : ((i.val + k) % t + (t - k % t)) % t = ((j.val + k) % t + (t - k % t)) % t :=
      congrArg (fun n ↦ (n + (t - k % t)) % t) hmod
    have hkr : k % t < t := Nat.mod_lt k i.pos
    have hdiv : k = t * (k / t) + k % t := (Nat.div_add_mod k t).symm
    have hLHS : ((i.val + k) % t + (t - k % t)) % t = i.val := by
      rw [Nat.mod_add_mod,
        show i.val + k + (t - k % t) = i.val + t + t * (k / t) by omega,
        Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hRHS : ((j.val + k) % t + (t - k % t)) % t = j.val := by
      rw [Nat.mod_add_mod,
        show j.val + k + (t - k % t) = j.val + t + t * (k / t) by omega,
        Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    exact Fin.ext (hLHS.symm.trans (h1.trans hRHS))
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [EvenClosedWalk.rotate_x, EvenClosedWalk.rotate_x] at hij
    exact hrot W.x hW.1 hij
  · rw [EvenClosedWalk.rotate_y, EvenClosedWalk.rotate_y] at hij
    exact hrot W.y hW.2 hij

/-- The subgraph of `G` spanned by the edges appearing in the support of `u + v`. -/
noncomputable def primitiveSubgraph (G : SimpleGraph V) (u v : G.edgeSet →₀ ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' ((u + v).support : Set G.edgeSet))

/-- Definitional unfolding of `primitiveSubgraph`. -/
theorem primitiveSubgraph_def (G : SimpleGraph V) (u v : G.edgeSet →₀ ℕ) :
    primitiveSubgraph G u v =
      SimpleGraph.fromEdgeSet (Subtype.val '' ((u + v).support : Set G.edgeSet)) := by
  rfl

/-- `primitiveSubgraph G u v` is a subgraph of `G`. -/
theorem primitiveSubgraph_le (G : SimpleGraph V) (u v : G.edgeSet →₀ ℕ) :
    primitiveSubgraph G u v ≤ G := by
  intro a b hab
  rw [primitiveSubgraph_def, fromEdgeSet_adj] at hab
  rcases hab.1 with ⟨⟨e, he⟩, _, rfl⟩
  exact G.mem_edgeSet.mp he

/-- The edge set of `primitiveSubgraph G u v` is precisely the image of `(u + v).support` in
`Sym2 V`. -/
@[simp, grind =]
theorem edgeSet_primitiveSubgraph (G : SimpleGraph V) (u v : G.edgeSet →₀ ℕ) :
    (primitiveSubgraph G u v).edgeSet = Subtype.val '' ((u + v).support : Set G.edgeSet) := by
  rw [primitiveSubgraph_def, edgeSet_fromEdgeSet, sdiff_eq_left]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨⟨e, he⟩, _, rfl⟩ hdiag
  exact G.not_isDiag_of_mem_edgeSet he hdiag

/-- Membership in `(primitiveSubgraph G u v).edgeSet` in terms of `u` and `v`. -/
theorem mem_edgeSet_primitiveSubgraph_iff (G : SimpleGraph V) (u v : G.edgeSet →₀ ℕ)
    {e : G.edgeSet} :
    (e : Sym2 V) ∈ (primitiveSubgraph G u v).edgeSet ↔ 0 < u e ∨ 0 < v e := by
  rw [edgeSet_primitiveSubgraph]
  constructor
  · rintro ⟨e', he', hval⟩
    have hee' : e' = e := Subtype.ext hval
    subst hee'
    have hpos : (u + v) e' ≠ 0 := Finsupp.mem_support_iff.mp he'
    rw [Finsupp.add_apply] at hpos; omega
  · intro h
    refine ⟨e, ?_, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega

private lemma exists_evenClosedWalk_primitiveSubgraph {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) :
    let H := primitiveSubgraph G u v
    ∃ (t : ℕ) (WH : H.EvenClosedWalk t),
      2 ≤ t ∧ WH.IsPrimitive ∧ WH.edgeSet = H.edgeSet ∧
      u = ∑ i : Fin t, Finsupp.single ⟨WH.oddEdge i,
        edgeSet_mono (primitiveSubgraph_le G u v) (WH.oddEdge_mem_edgeSet_graph i)⟩ 1 ∧
      v = ∑ i : Fin t, Finsupp.single ⟨WH.evenEdge i,
        edgeSet_mono (primitiveSubgraph_le G u v) (WH.evenEdge_mem_edgeSet_graph i)⟩ 1 := by
  classical
  let H := primitiveSubgraph G u v
  obtain ⟨t, W, ht2, hprim, hu, hv⟩ := h.exists_evenClosedWalk
  have hodd_H : ∀ i : Fin t, W.oddEdge i ∈ H.edgeSet := fun i ↦ by
    change (W.oddEdgeElem i : Sym2 V) ∈ (primitiveSubgraph G u v).edgeSet
    rw [mem_edgeSet_primitiveSubgraph_iff]; exact Or.inl (hu ▸ sum_single_pos_at W.oddEdgeElem i)
  have heven_H : ∀ i : Fin t, W.evenEdge i ∈ H.edgeSet := fun i ↦ by
    change (W.evenEdgeElem i : Sym2 V) ∈ (primitiveSubgraph G u v).edgeSet
    rw [mem_edgeSet_primitiveSubgraph_iff]; exact Or.inr (hv ▸ sum_single_pos_at W.evenEdgeElem i)
  let WH : H.EvenClosedWalk t :=
    { x := W.x, y := W.y, adj_odd := fun i ↦ H.mem_edgeSet.mp (hodd_H i)
      adj_even := fun i ↦ H.mem_edgeSet.mp (heven_H i) }
  have hWH_edgeSet : WH.edgeSet = H.edgeSet := by
    ext e; constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [hodd_H i, heven_H i]
    · intro he
      obtain ⟨e', he'_supp, rfl⟩ := (edgeSet_primitiveSubgraph G u v ▸ he :
        e ∈ Subtype.val '' ((u + v).support : Set G.edgeSet))
      have hpos : (u + v) e' ≠ 0 := Finsupp.mem_support_iff.mp he'_supp
      rw [Finsupp.add_apply] at hpos
      by_cases hu_pos : u e' ≠ 0
      · rw [hu, finsupp_finset_sum_apply] at hu_pos
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_pos
        have hei : W.oddEdgeElem i = e' := by
          by_contra hne; exact hi (Finsupp.single_eq_of_ne (Ne.symm hne))
        exact Or.inl ⟨i, congrArg Subtype.val hei⟩
      · have hv_pos : v e' ≠ 0 := by omega
        rw [hv, finsupp_finset_sum_apply] at hv_pos
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv_pos
        have hei : W.evenEdgeElem i = e' := by
          by_contra hne; exact hi (Finsupp.single_eq_of_ne (Ne.symm hne))
        exact Or.inr ⟨i, congrArg Subtype.val hei⟩
  refine ⟨t, WH, ht2, hprim, hWH_edgeSet, ?_, ?_⟩
  · refine hu.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine congrArg (fun e ↦ Finsupp.single e 1) (Subtype.ext ?_)
    change W.oddEdge i = WH.oddEdge i
    rw [EvenClosedWalk.oddEdge_def, EvenClosedWalk.oddEdge_def]
  · refine hv.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine congrArg (fun e ↦ Finsupp.single e 1) (Subtype.ext ?_)
    change W.evenEdge i = WH.evenEdge i
    rw [EvenClosedWalk.evenEdge_def, EvenClosedWalk.evenEdge_def]

/-- Any two vertices incident to edges of `primitiveSubgraph G u v` are reachable from one another
in `primitiveSubgraph G u v`. -/
theorem IsPrimitiveBinomial.reachable_of_adj_primitiveSubgraph {G : SimpleGraph V}
    {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v) {a₁ b₁ a₂ b₂ : V}
    (h₁ : (primitiveSubgraph G u v).Adj a₁ b₁)
    (h₂ : (primitiveSubgraph G u v).Adj a₂ b₂) :
    (primitiveSubgraph G u v).Reachable a₁ a₂ := by
  classical
  let H := primitiveSubgraph G u v
  obtain ⟨t, WH, ht2, _, hWH_edgeSet, _, _⟩ := exists_evenClosedWalk_primitiveSubgraph h
  have ht1 : 1 ≤ t := by omega
  let p := WH.toWalk ht1
  have hp_reach : ∀ {a b : V}, H.Adj a b → H.Reachable (WH.x ⟨0, by omega⟩) a := by
    intro a b hab
    have he : s(a, b) ∈ p.edges := by
      rw [← Walk.mem_edgeSet, WH.edgeSet_toWalk ht1, hWH_edgeSet]
      exact H.mem_edgeSet.mpr hab
    exact ⟨p.takeUntil a (Walk.fst_mem_support_of_mem_edges p he)⟩
  exact (hp_reach h₁).symm.trans (hp_reach h₂)

/-- Both monomials of a primitive binomial have total degree at least `2`. -/
theorem IsPrimitiveBinomial.two_le_sum {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) :
    2 ≤ (u.sum fun _ n ↦ n) ∧ 2 ≤ (v.sum fun _ n ↦ n) := by
  obtain ⟨t, W, ht2, _, hu, hv⟩ := h.exists_evenClosedWalk
  rw [hu, hv, sum_finsupp_single_fin_card, sum_finsupp_single_fin_card]
  exact ⟨ht2, ht2⟩

/-- Over any nontrivial commutative ring `K`, a primitive binomial has total degree at least `2`. -/
theorem IsPrimitiveBinomial.two_le_totalDegree (K : Type*) [CommRing K] [Nontrivial K]
    {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v) :
    2 ≤ (MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1).totalDegree := by
  classical
  have hne : u ≠ v := (isPrimitiveBinomial_def G u v ▸ h).1
  have hu_mem : u ∈ (MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1).support := by
    rw [MvPolynomial.mem_support_iff]
    simp [hne.symm]
  exact h.two_le_sum.1.trans (MvPolynomial.le_totalDegree hu_mem)

/-- Every variable `y` occurs in `u` with exponent at most `2` and strictly less than the total
degree of `u` for any primitive binomial `(u, v)`. -/
theorem IsPrimitiveBinomial.le_two_and_lt_sum {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) (y : G.edgeSet) :
    u y ≤ 2 ∧ u y < (u.sum fun _ n ↦ n) := by
  classical
  obtain ⟨t, W, ht2, hprim, hu, _⟩ := h.exists_evenClosedWalk
  have hsum : (u.sum fun _ n ↦ n) = t := by rw [hu]; exact sum_finsupp_single_fin_card _
  have huy_card : u y = (Finset.univ.filter fun i : Fin t ↦ W.oddEdgeElem i = y).card := by
    rw [hu, finsupp_finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  have hle2 : u y ≤ 2 := by
    rw [huy_card]
    rcases y with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      let S := Finset.univ.filter fun i : Fin t ↦ W.oddEdgeElem i = ⟨s(a, b), hs⟩
      have hsub : S ⊆ (Finset.univ.filter fun i : Fin t ↦ W.x i = a) ∪
          (Finset.univ.filter fun i : Fin t ↦ W.x i = b) := by
        intro i hi
        have heq : s(W.x i, W.y i) = s(a, b) := congrArg Subtype.val (Finset.mem_filter.mp hi).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨Finset.mem_univ _, h1⟩
        · exact Or.inr ⟨Finset.mem_univ _, h1⟩
      have hcard_a : (Finset.univ.filter fun i : Fin t ↦ W.x i = a).card ≤ 1 :=
        Finset.card_le_one.mpr fun i hi j hj ↦
          hprim.1 ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      have hcard_b : (Finset.univ.filter fun i : Fin t ↦ W.x i = b).card ≤ 1 :=
        Finset.card_le_one.mpr fun i hi j hj ↦
          hprim.1 ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  refine ⟨hle2, ?_⟩
  rw [hsum]
  by_contra hnot
  have ht_eq : t = 2 := by omega
  have huy2 : u y = 2 := by omega
  have hall : ∀ i : Fin t, W.oddEdgeElem i = y := by
    have hcard : (Finset.univ.filter fun i : Fin t ↦ W.oddEdgeElem i = y).card =
        (Finset.univ : Finset (Fin t)).card := by
      rw [← huy_card, huy2, Finset.card_univ, Fintype.card_fin, ht_eq]
    have hfeq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    intro i
    have : i ∈ Finset.univ.filter fun j : Fin t ↦ W.oddEdgeElem j = y := by
      rw [hfeq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp this).2
  let i0 : Fin t := ⟨0, by omega⟩
  let i1 : Fin t := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro heq; have := congrArg Fin.val heq; simp [i0, i1] at this
  have hsame : s(W.x i0, W.y i0) = s(W.x i1, W.y i1) :=
    (congrArg Subtype.val (hall i0)).trans (congrArg Subtype.val (hall i1)).symm
  rcases Sym2.eq_iff.mp hsame with ⟨hx, _⟩ | ⟨_, hyx⟩
  · exact h01 (hprim.1 hx)
  · have hsucc0 : finCyclicSucc i0 = i1 := by ext; simp [i0, i1, ht_eq]
    have hadj : G.Adj (W.y i0) (W.x i1) := hsucc0 ▸ W.adj_even i0
    exact G.irrefl (hyx ▸ hadj)

/-- If `d ≤ u y` for a primitive binomial `(u, v)`, then `d ≤ 2` and `d < deg(u)`. -/
theorem IsPrimitiveBinomial.le_two_and_lt_sum_of_le {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) {y : G.edgeSet} {d : ℕ} (hd : d ≤ u y) :
    d ≤ 2 ∧ d < (u.sum fun _ n ↦ n) :=
  let ⟨h1, h2⟩ := h.le_two_and_lt_sum y
  ⟨hd.trans h1, lt_of_le_of_lt hd h2⟩

/-- Finiteness of the set of primitive binomial exponent pairs on a finite vertex type `V`. -/
theorem finite_primitiveBinomials [Finite V] (G : SimpleGraph V) :
    {p : (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) | IsPrimitiveBinomial G p.1 p.2}.Finite := by
  have : Finite G.edgeSet := Subtype.finite
  let S := {p : (G.edgeSet →₀ ℕ) × (G.edgeSet →₀ ℕ) | IsPrimitiveBinomial G p.1 p.2}
  let f : S → (G.edgeSet → Fin 3) × (G.edgeSet → Fin 3) := fun ⟨⟨u, v⟩, h⟩ ↦
    (fun e ↦ ⟨u e, Nat.lt_succ_of_le (h.le_two_and_lt_sum e).1⟩,
     fun e ↦ ⟨v e, Nat.lt_succ_of_le (h.symm.le_two_and_lt_sum e).1⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨u₁, v₁⟩, _⟩ ⟨⟨u₂, v₂⟩, _⟩ heq
    apply Subtype.ext; apply Prod.ext
    · ext e; exact congrArg Fin.val (congrFun (congrArg Prod.fst heq) e)
    · ext e; exact congrArg Fin.val (congrFun (congrArg Prod.snd heq) e)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

private lemma isCycle_of_odd_length_of_nodup_tail {G : SimpleGraph V} {u : V} {w : G.Walk u u}
    (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  cases w with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
    rw [Walk.cons_isCycle_iff]
    refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr rfl hodd
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rcases Sym2.eq_iff.mp heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · have h := hqpath.support_nodup
            rw [Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at h
            exact h.2.1 (huy ▸ q''.end_mem_support)
        · have hx_in := Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

private lemma exists_closed_subwalk_of_not_nodup_support {G : SimpleGraph V} {a b : V}
    (q : G.Walk a b) (hnodup : ¬ q.support.Nodup) :
    ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · exact ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, by simp⟩
    · obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih (fun hr ↦ hnodup ⟨hxr, hr⟩)
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

/-- Every closed walk of odd length in a simple graph contains a simple cycle of odd length whose
edges and vertices are subsets of those of the walk. -/
theorem exists_isCycle_odd_edges_subset {G : SimpleGraph V} {a : V} (w : G.Walk a a)
    (hodd : Odd w.length) :
    ∃ (b : V) (c : G.Walk b b),
      c.IsCycle ∧ Odd c.length ∧
      (∀ e ∈ c.edges, e ∈ w.edges) ∧
      (∀ x ∈ c.support, x ∈ w.support) := by
  suffices ∀ n, ∀ {a : V} (w : G.Walk a a), w.length = n → Odd w.length →
      ∃ (b : V) (c : G.Walk b b),
        c.IsCycle ∧ Odd c.length ∧
        (∀ e ∈ c.edges, e ∈ w.edges) ∧ (∀ x ∈ c.support, x ∈ w.support) from
    this w.length w rfl hodd
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a w hlen hodd
    by_cases hnodup : w.support.tail.Nodup
    · exact ⟨a, w, isCycle_of_odd_length_of_nodup_tail hodd hnodup, hodd, fun _ h ↦ h, fun _ h ↦ h⟩
    · cases w with
      | nil => simp at hodd
      | @cons _ x _ h₁ q =>
        obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ :=
          exists_closed_subwalk_of_not_nodup_support q (by simpa using hnodup)
        let w' : G.Walk a a := Walk.cons h₁ (q₁.append q₃)
        have hsum : w'.length + q₂.length = n := by
          subst hlen; simp only [w', Walk.length_cons, Walk.length_append]; omega
        have hw'pos : 0 < w'.length := by simp [w']
        have hodd_or : Odd w'.length ∨ Odd q₂.length := by
          by_contra! hneven
          exact (Nat.not_even_iff_odd.mpr (hlen ▸ hodd)) (hsum ▸ hneven.1.add hneven.2)
        rcases hodd_or with hoddw' | hoddq₂
        · obtain ⟨b, c, hc, hcodd, hcedges, hcsupp⟩ := ih w'.length (by omega) w' rfl hoddw'
          refine ⟨b, c, hc, hcodd, fun e he ↦ ?_, fun y hy ↦ ?_⟩
          · have he' := hcedges e he
            simp only [w', Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append]
              at he' ⊢; tauto
          · have hy' := hcsupp y hy
            simp only [w', Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
              at hy' ⊢; tauto
        · obtain ⟨b, c, hc, hcodd, hcedges, hcsupp⟩ := ih q₂.length (by omega) q₂ rfl hoddq₂
          refine ⟨b, c, hc, hcodd, fun e he ↦ ?_, fun y hy ↦ ?_⟩
          · have he' := hcedges e he
            simp only [Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append]; tauto
          · have hy' := hcsupp y hy
            simp only [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]; tauto

private lemma walk_of_range {G : SimpleGraph V} {t : ℕ} (W : G.EvenClosedWalk t) (ht : 1 ≤ t)
    (a : ℕ) :
    ∀ b : ℕ, a ≤ b → b ≤ 2 * t →
    ∃ p : G.Walk ((W.toWalk ht).getVert a) ((W.toWalk ht).getVert b),
      p.length = b - a ∧
      (∀ k (hk₁ : k < p.edges.length) (hk₂ : a + k < (W.toWalk ht).edges.length),
        p.edges[k] = (W.toWalk ht).edges[a + k]) ∧
      (∀ e ∈ p.edges, ∃ k : Fin (W.toWalk ht).edges.length,
        a ≤ k.val ∧ k.val < b ∧ e = (W.toWalk ht).edges[k.val]) ∧
      (∀ z ∈ p.support, ∃ k, a ≤ k ∧ k ≤ b ∧ z = (W.toWalk ht).getVert k) := by
  intro b hab hbt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    refine ⟨Walk.nil, by simp, fun k hk _ ↦ by simp at hk, fun e he ↦ by simp at he, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact ⟨a, le_rfl, le_rfl, hz⟩
  | succ d ih =>
    have hadj : G.Adj ((W.toWalk ht).getVert (a + d)) ((W.toWalk ht).getVert (a + d + 1)) :=
      (W.toWalk ht).adj_getVert_succ (by rw [W.length_toWalk ht]; omega)
    obtain ⟨p, hplen, hpget, hpedges, hpsupp⟩ := ih (Nat.le_add_right a d) (by omega)
    refine ⟨p.concat hadj, by rw [Walk.length_concat, hplen]; omega,
      fun k hk₁ hk₂ ↦ ?_, fun e he ↦ ?_, fun z hz ↦ ?_⟩
    · have hp_ed : p.edges.length = d := by rw [Walk.length_edges, hplen]; omega
      have hkd : k < d + 1 := by rw [Walk.length_edges, Walk.length_concat, hplen] at hk₁; omega
      simp only [Walk.edges_concat, List.concat_eq_append]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkd) with hlt | rfl
      · rw [List.getElem_append_left (by omega)]
        exact hpget k (by omega) hk₂
      · rw [List.getElem_append_right (by omega)]
        simp only [hp_ed, Nat.sub_self, List.getElem_singleton]
        rw [Walk.getElem_edges hk₂, Nat.add_assoc]
    · rw [Walk.edges_concat] at he
      rcases List.mem_append.mp (List.concat_eq_append ▸ he) with he | he
      · obtain ⟨k, hk1, hk2, hke⟩ := hpedges e he
        exact ⟨k, hk1, by omega, hke⟩
      · rw [List.mem_singleton] at he
        have hk_lt : a + d < (W.toWalk ht).edges.length := by
          rw [Walk.length_edges, W.length_toWalk ht]; omega
        refine ⟨⟨a + d, hk_lt⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        rw [he, Walk.getElem_edges hk_lt, Nat.add_assoc]
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · obtain ⟨k, hk1, hk2, hkz⟩ := hpsupp z hz
        exact ⟨k, hk1, by omega, hkz⟩
      · exact ⟨a + d + 1, by omega, le_rfl, rfl⟩

private lemma evenClosedWalk_of_double_oddEdge_subcase1 {G : SimpleGraph V} {t : ℕ}
    {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v)
    (W : G.EvenClosedWalk t) (hu : u = ∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1)
    (hv : v = ∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1)
    {q a b : ℕ} (ha1 : 1 ≤ a) (haq : a < q) (hqb : q < b) (hbt : b < t)
    (hxy_q : W.x ⟨0, by omega⟩ = W.y ⟨q, by omega⟩)
    (hcross : W.x ⟨a, by omega⟩ = W.y ⟨b, hbt⟩) : False := by
  classical
  have ht1 : 1 ≤ t := by omega
  let p₀ := W.toWalk ht1
  have hlen : p₀.length = 2 * t := W.length_toWalk ht1
  have h2t_eq : p₀.getVert (2 * t) = W.x ⟨0, by omega⟩ := by rw [← hlen, Walk.getVert_length]
  obtain ⟨p₁, hp₁_len, hp₁_get, _, _⟩ := walk_of_range W ht1 (2 * a) (2 * q) (by omega) (by omega)
  obtain ⟨p₂, hp₂_len, hp₂_get, _, _⟩ :=
    walk_of_range W ht1 (2 * b + 1) (2 * t) (by omega) le_rfl
  have hax : p₀.getVert (2 * a) = W.x ⟨a, by omega⟩ := W.getVert_toWalk_two_mul ht1 ⟨a, by omega⟩
  have hqx : p₀.getVert (2 * q) = W.x ⟨q, by omega⟩ := W.getVert_toWalk_two_mul ht1 ⟨q, by omega⟩
  have hby : p₀.getVert (2 * b + 1) = W.y ⟨b, hbt⟩ :=
    W.getVert_toWalk_two_mul_add_one ht1 ⟨b, hbt⟩
  let step : G.Walk (W.x ⟨q, by omega⟩) (W.x ⟨0, by omega⟩) :=
    Walk.cons (hxy_q.symm ▸ W.adj_odd ⟨q, by omega⟩) Walk.nil
  let p_close : G.Walk (W.x ⟨a, by omega⟩) (W.x ⟨a, by omega⟩) :=
    ((p₁.copy hax hqx).append step).append
      ((p₂.copy hby h2t_eq).reverse.copy rfl hcross.symm)
  let s := (q - a) + (t - b)
  have hs1 : 1 ≤ s := by omega
  have hs_len : p_close.length = 2 * s := by
    simp [p_close, step, Walk.length_append, Walk.length_copy, Walk.length_reverse, hp₁_len,
      hp₂_len]
    omega
  let W' := EvenClosedWalk.ofWalk p_close hs_len
  have hget_even : ∀ m (hm : m < t),
      p₀.edges[2 * m]'(by rw [Walk.length_edges, hlen]; omega) = W.oddEdge ⟨m, hm⟩ := by
    intro m hm
    rw [Walk.getElem_edges (by rw [Walk.length_edges, hlen]; omega)]
    rw [show p₀ = W.toWalk ht1 from rfl, W.getVert_toWalk_two_mul ht1 ⟨m, hm⟩,
      W.getVert_toWalk_two_mul_add_one ht1 ⟨m, hm⟩, EvenClosedWalk.oddEdge_def]
  have hget_odd : ∀ m (hm : m < t),
      p₀.edges[2 * m + 1]'(by rw [Walk.length_edges, hlen]; omega) = W.evenEdge ⟨m, hm⟩ := by
    intro m hm
    rw [Walk.getElem_edges (by rw [Walk.length_edges, hlen]; omega),
      W.getVert_toWalk_two_mul_add_one ht1 ⟨m, hm⟩]
    rcases Nat.lt_or_ge (m + 1) t with hlt | hge
    · have hcs : finCyclicSucc (⟨m, hm⟩ : Fin t) = ⟨m + 1, hlt⟩ := by
        ext; simp [Nat.mod_eq_of_lt hlt]
      rw [show 2 * m + 1 + 1 = 2 * (⟨m + 1, hlt⟩ : Fin t).val by simp; omega,
        W.getVert_toWalk_two_mul ht1 ⟨m + 1, hlt⟩, EvenClosedWalk.evenEdge_def, hcs]
    · have hcs : finCyclicSucc (⟨m, hm⟩ : Fin t) = ⟨0, ht1⟩ := by
        ext; simp [show m + 1 = t by omega]
      rw [show 2 * m + 1 + 1 = 2 * t by omega, h2t_eq, EvenClosedWalk.evenEdge_def, hcs]
  have hW'_step : ∀ k (hk : k < 2 * s),
      (W'.toWalk hs1).edges[k]'(by rw [Walk.length_edges, W'.length_toWalk hs1]; exact hk) =
        (p₁.edges ++ [s(W.x ⟨q, by omega⟩, W.x ⟨0, by omega⟩)] ++ p₂.edges.reverse)[k]'(by
          rw [List.length_append, List.length_append, List.length_singleton, List.length_reverse,
            Walk.length_edges, Walk.length_edges, hp₁_len, hp₂_len]; omega) := fun k hk ↦ by
    have hce : (W'.toWalk hs1).edges =
        p₁.edges ++ [s(W.x ⟨q, by omega⟩, W.x ⟨0, by omega⟩)] ++ p₂.edges.reverse := by
      have htw := congrArg Walk.edges (EvenClosedWalk.toWalk_ofWalk p_close hs_len hs1)
      rw [Walk.edges_copy] at htw
      dsimp only [W']
      simpa [p_close, step, Walk.edges_append, Walk.edges_reverse] using htw
    congr 1
  have hW'_even_idx : ∀ i : Fin s,
      (W'.toWalk hs1).edges[2 * i.val]'(by rw [Walk.length_edges, W'.length_toWalk hs1]; omega) =
        W'.oddEdge i := fun i ↦ by
    rw [Walk.getElem_edges, W'.getVert_toWalk_two_mul hs1 i,
      W'.getVert_toWalk_two_mul_add_one hs1 i, EvenClosedWalk.oddEdge_def]
  have hW'_odd_idx : ∀ i : Fin s,
      (W'.toWalk hs1).edges[2 * i.val + 1]'(by
          rw [Walk.length_edges, W'.length_toWalk hs1]; omega) =
        W'.evenEdge i := fun i ↦ by
    rw [Walk.getElem_edges, W'.getVert_toWalk_two_mul_add_one hs1 i]
    rcases Nat.lt_or_ge (i.val + 1) s with hlt | hge
    · have hcs : finCyclicSucc i = ⟨i.val + 1, hlt⟩ := by ext; simp [Nat.mod_eq_of_lt hlt]
      rw [show 2 * i.val + 1 + 1 = 2 * (⟨i.val + 1, hlt⟩ : Fin s).val by simp; omega,
        W'.getVert_toWalk_two_mul hs1 ⟨i.val + 1, hlt⟩, EvenClosedWalk.evenEdge_def, hcs]
    · have hcs : finCyclicSucc i = ⟨0, hs1⟩ := by ext; simp [show i.val + 1 = s by omega]
      rw [show 2 * i.val + 1 + 1 = (W'.toWalk hs1).length by rw [W'.length_toWalk hs1]; omega,
        Walk.getVert_length, EvenClosedWalk.evenEdge_def, hcs]
  let φ : Fin s → Fin t := fun i ↦
    if hi : i.val < q - a then ⟨a + i.val, by omega⟩
    else if hi2 : i.val = q - a then ⟨q, by omega⟩
    else ⟨t - (i.val - (q - a)), by have := i.isLt; omega⟩
  let ψ : Fin s → Fin t := fun i ↦
    if hi : i.val < q - a then ⟨a + i.val, by omega⟩
    else if hi2 : i.val + 1 < s then ⟨t - (i.val + 1 - (q - a)), by have := i.isLt; omega⟩
    else ⟨b, hbt⟩
  have hφ_inj : Function.Injective φ := by
    have hval : ∀ k : Fin s,
        ((φ k).val = a + k.val ∧ k.val < q - a) ∨ ((φ k).val = q ∧ k.val = q - a) ∨
        ((φ k).val = t - (k.val - (q - a)) ∧ q - a < k.val ∧ b < t - (k.val - (q - a))) :=
      fun k ↦ by
        have hk := k.isLt; dsimp only [φ]
        by_cases h1 : k.val < q - a
        · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact Or.inl ⟨rfl, h1⟩
        · rw [dite_eq_right_of_eq_false (eq_false h1)]
          by_cases h2 : k.val = q - a
          · rw [dite_eq_left_of_eq_true (eq_true h2)]; exact Or.inr (Or.inl ⟨rfl, h2⟩)
          · rw [dite_eq_right_of_eq_false (eq_false h2)]
            exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
    intro i j hij; have hv := congrArg Fin.val hij
    rcases hval i with ⟨hi, hi1⟩ | ⟨hi, hi1⟩ | ⟨hi, hi1, hi2⟩ <;>
      rcases hval j with ⟨hj, hj1⟩ | ⟨hj, hj1⟩ | ⟨hj, hj1, hj2⟩ <;> (ext; omega)
  have hψ_inj : Function.Injective ψ := by
    have hval : ∀ k : Fin s,
        ((ψ k).val = a + k.val ∧ k.val < q - a) ∨
        ((ψ k).val = t - (k.val + 1 - (q - a)) ∧ q - a ≤ k.val ∧ k.val + 1 < s ∧
          b < t - (k.val + 1 - (q - a))) ∨ ((ψ k).val = b ∧ k.val + 1 = s) := fun k ↦ by
      have hk := k.isLt; dsimp only [ψ]
      by_cases h1 : k.val < q - a
      · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact Or.inl ⟨rfl, h1⟩
      · rw [dite_eq_right_of_eq_false (eq_false h1)]
        by_cases h2 : k.val + 1 < s
        · rw [dite_eq_left_of_eq_true (eq_true h2)]
          exact Or.inr (Or.inl ⟨rfl, by omega, h2, by omega⟩)
        · rw [dite_eq_right_of_eq_false (eq_false h2)]; exact Or.inr (Or.inr ⟨rfl, by omega⟩)
    intro i j hij; have hv := congrArg Fin.val hij
    rcases hval i with ⟨hi, hi1⟩ | ⟨hi, hi1, hi2, hi3⟩ | ⟨hi, hi1⟩ <;>
      rcases hval j with ⟨hj, hj1⟩ | ⟨hj, hj1, hj2, hj3⟩ | ⟨hj, hj1⟩ <;> (ext; omega)
  have hp1_ed : p₁.edges.length = 2 * (q - a) := by rw [Walk.length_edges, hp₁_len]; omega
  have hp2_ed : p₂.edges.length = 2 * (t - b) - 1 := by rw [Walk.length_edges, hp₂_len]; omega
  have hW_ed : (W.toWalk ht1).edges.length = 2 * t := by rw [Walk.length_edges]; exact hlen
  have hW'_odd : ∀ i : Fin s, W'.oddEdge i = W.oddEdge (φ i) := fun i ↦ by
    have hi_lt := i.isLt; rw [← hW'_even_idx i, hW'_step (2 * i.val) (by omega)]; dsimp only [φ]
    by_cases h1 : i.val < q - a
    · rw [dite_eq_left_of_eq_true (eq_true h1), List.getElem_append_left (by simp [hp1_ed]; omega),
        List.getElem_append_left (by simp [hp1_ed]; omega),
        hp₁_get (2 * i.val) (by simp [hp1_ed]; omega) (by rw [hW_ed]; omega)]
      simpa [show 2 * a + 2 * i.val = 2 * (a + i.val) by omega] using
        hget_even (a + i.val) (by omega)
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : i.val = q - a
      · rw [dite_eq_left_of_eq_true (eq_true h2),
          List.getElem_append_left (by simp [hp1_ed]; omega),
          List.getElem_append_right (by simp [hp1_ed]; omega)]
        simp [EvenClosedWalk.oddEdge_def, hxy_q]
      · rw [dite_eq_right_of_eq_false (eq_false h2),
          List.getElem_append_right (by simp [hp1_ed]; omega),
          List.getElem_reverse (by simp [hp1_ed, hp2_ed]; omega),
          hp₂_get _ (by simp [hp1_ed, hp2_ed]; omega)
            (by rw [hW_ed]; simp [hp₂_len, hp1_ed]; omega)]
        have hk : 2 * b + 1 + (p₂.length - 1 - (2 * i.val - (p₁.length + 1))) =
            2 * (t - (i.val - (q - a))) := by omega
        simpa [hk, p₀] using hget_even (t - (i.val - (q - a))) (by omega)
  have hW'_even : ∀ i : Fin s, W'.evenEdge i = W.evenEdge (ψ i) := fun i ↦ by
    have hi_lt := i.isLt; rw [← hW'_odd_idx i, hW'_step (2 * i.val + 1) (by omega)]; dsimp only [ψ]
    by_cases h1 : i.val < q - a
    · rw [dite_eq_left_of_eq_true (eq_true h1), List.getElem_append_left (by simp [hp1_ed]; omega),
        List.getElem_append_left (by simp [hp1_ed]; omega),
        hp₁_get (2 * i.val + 1) (by simp [hp1_ed]; omega) (by rw [hW_ed]; omega)]
      simpa [show 2 * a + (2 * i.val + 1) = 2 * (a + i.val) + 1 by omega] using
        hget_odd (a + i.val) (by omega)
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : i.val + 1 < s
      · rw [dite_eq_left_of_eq_true (eq_true h2),
          List.getElem_append_right (by simp [hp1_ed]; omega),
          List.getElem_reverse (by simp [hp1_ed, hp2_ed]; omega),
          hp₂_get _ (by simp [hp1_ed, hp2_ed]; omega)
            (by rw [hW_ed]; simp [hp₂_len, hp1_ed]; omega)]
        have hk : 2 * b + 1 + (p₂.length - 1 - (2 * i.val - p₁.length)) =
            2 * (t - (i.val + 1 - (q - a))) + 1 := by omega
        simpa [hk, p₀] using hget_odd (t - (i.val + 1 - (q - a))) (by omega)
      · rw [dite_eq_right_of_eq_false (eq_false h2),
          List.getElem_append_right (by simp [hp1_ed]; omega),
          List.getElem_reverse (by simp [hp1_ed, hp2_ed]; omega),
          hp₂_get _ (by simp [hp1_ed, hp2_ed]; omega)
            (by rw [hW_ed]; simp [hp₂_len, hp1_ed]; omega)]
        have hk : 2 * b + 1 + (p₂.length - 1 - (2 * i.val - p₁.length)) = 2 * b + 1 := by omega
        simpa [hk, p₀] using hget_odd b hbt
  let u' := ∑ i : Fin s, Finsupp.single (W'.oddEdgeElem i) 1
  let v' := ∑ i : Fin s, Finsupp.single (W'.evenEdgeElem i) 1
  have hu'_le : u' ≤ u := by
    rw [hu, show u' = ∑ j ∈ Finset.univ.image φ, Finsupp.single (W.oddEdgeElem j) 1 from by
      rw [Finset.sum_image fun _ _ _ _ heq ↦ hφ_inj heq]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun e ↦ Finsupp.single e 1)
        (Subtype.ext (hW'_odd i))]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hv'_le : v' ≤ v := by
    rw [hv, show v' = ∑ j ∈ Finset.univ.image ψ, Finsupp.single (W.evenEdgeElem j) 1 from by
      rw [Finset.sum_image fun _ _ _ _ heq ↦ hψ_inj heq]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun e ↦ Finsupp.single e 1)
        (Subtype.ext (hW'_even i))]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hne' : u' ≠ v' := fun heq ↦ by
    have h0 : 0 < u' (W'.oddEdgeElem ⟨0, by omega⟩) := sum_single_pos_at W'.oddEdgeElem _
    have hu_e : 0 < u (W'.oddEdgeElem ⟨0, by omega⟩) := lt_of_lt_of_le h0 (hu'_le _)
    have hv0 : 0 < v' (W'.oddEdgeElem ⟨0, by omega⟩) := by rwa [← heq]
    exact absurd (h.eq_zero_of_pos hu_e) (Nat.ne_of_gt (lt_of_lt_of_le hv0 (hv'_le _)))
  have hu'_eq := ((isPrimitiveBinomial_def G u v ▸ h).2.2 u' v' hne'
    (evenClosedWalk_linearCombination_oddEdgeElem_eq_evenEdgeElem W') hu'_le hv'_le).1
  have hs' : (u'.sum fun _ n ↦ n) = s := sum_finsupp_single_fin_card _
  have hst : (u.sum fun _ n ↦ n) = t := by rw [hu]; exact sum_finsupp_single_fin_card _
  rw [hu'_eq, hst] at hs'; omega

private lemma exists_two_edgeDisjoint_odd_cycles_of_not_isCycle_of_isCircuit {G : SimpleGraph V}
    {t : ℕ} (W : G.EvenClosedWalk t) (ht : 2 ≤ t) (hprim : W.IsPrimitive)
    (hcirc : W.IsCircuit) (hnotcyc : ¬ W.IsCycle) :
    ∃ (w₁ w₂ : V) (c₁ : G.Walk w₁ w₁) (c₂ : G.Walk w₂ w₂),
      c₁.IsCycle ∧ Odd c₁.length ∧ c₂.IsCycle ∧ Odd c₂.length ∧
      ∀ e, e ∈ c₁.edges → e ∉ c₂.edges := by
  have hnot_disj : ¬ Disjoint (Set.range W.x) (Set.range W.y) := fun hd ↦
    hnotcyc ⟨ht, hprim.1, hprim.2, hd⟩
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨_, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hnot_disj
  let W' := W.rotate i.val
  have hcirc' : W'.IsCircuit := (W.isCircuit_rotate i.val).mpr hcirc
  let k : ℕ := (j.val + t - i.val) % t
  have hk_lt : k < t := Nat.mod_lt _ (by omega)
  have hxy : W'.x ⟨0, by omega⟩ = W'.y ⟨k, hk_lt⟩ := by
    simp only [W', EvenClosedWalk.rotate_x, EvenClosedWalk.rotate_y, zero_add]
    rw [show (⟨i.val % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = i from
        Fin.ext (Nat.mod_eq_of_lt i.isLt),
      show (⟨(k + i.val) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = j by
        ext; dsimp only [k]; rw [Nat.mod_add_mod,
          show j.val + t - i.val + i.val = j.val + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt],
      hi, hj]
  have ht1 : 1 ≤ t := by omega
  let p₀ := W'.toWalk ht1
  have hnd : p₀.edges.Nodup := ((W'.isCircuit_iff_toWalk_isCircuit ht1).mp hcirc').edges_nodup
  obtain ⟨p₁, hp₁_len, _, hp₁_edges, _⟩ :=
    walk_of_range W' ht1 0 (2 * k + 1) (by omega) (by omega)
  obtain ⟨p₂, hp₂_len, _, hp₂_edges, _⟩ :=
    walk_of_range W' ht1 (2 * k + 1) (2 * t) (by omega) le_rfl
  let w₁ : G.Walk (W'.x ⟨0, by omega⟩) (W'.x ⟨0, by omega⟩) :=
    p₁.copy (W'.getVert_toWalk_two_mul ht1 ⟨0, by omega⟩)
      ((W'.getVert_toWalk_two_mul_add_one ht1 ⟨k, hk_lt⟩).trans hxy.symm)
  let w₂ : G.Walk (W'.x ⟨0, by omega⟩) (W'.x ⟨0, by omega⟩) :=
    p₂.copy ((W'.getVert_toWalk_two_mul_add_one ht1 ⟨k, hk_lt⟩).trans hxy.symm)
      (by rw [← W'.length_toWalk ht1, Walk.getVert_length])
  obtain ⟨a₁, c₁, hc₁, hc₁_odd, hc₁_e, _⟩ :=
    exists_isCycle_odd_edges_subset w₁ ⟨k, by rw [Walk.length_copy, hp₁_len]; omega⟩
  obtain ⟨a₂, c₂, hc₂, hc₂_odd, hc₂_e, _⟩ :=
    exists_isCycle_odd_edges_subset w₂ ⟨t - k - 1, by rw [Walk.length_copy, hp₂_len]; omega⟩
  refine ⟨a₁, a₂, c₁, c₂, hc₁, hc₁_odd, hc₂, hc₂_odd, fun e he₁ he₂ ↦ ?_⟩
  obtain ⟨m₁, _, hm₁_lt, hm₁_eq⟩ := hp₁_edges e (by simpa [w₁] using hc₁_e e he₁)
  obtain ⟨m₂, hm₂_ge, _, hm₂_eq⟩ := hp₂_edges e (by simpa [w₂] using hc₂_e e he₂)
  have hval := congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) (hm₁_eq.symm.trans hm₂_eq))
  dsimp only at hval
  omega

private lemma exists_two_edgeDisjoint_odd_cycles_of_double_oddEdge {G : SimpleGraph V} {t : ℕ}
    {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v)
    (W : G.EvenClosedWalk t) (ht : 2 ≤ t) (hprim : W.IsPrimitive)
    (hu : u = ∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1)
    (hv : v = ∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1)
    {p q : Fin t} (hpq : p ≠ q) (heq_edge : W.oddEdge p = W.oddEdge q) :
    ∃ (w₁ w₂ : V) (c₁ : G.Walk w₁ w₁) (c₂ : G.Walk w₂ w₂),
      c₁.IsCycle ∧ Odd c₁.length ∧ c₂.IsCycle ∧ Odd c₂.length ∧
      ∀ e, e ∈ c₁.edges → e ∉ c₂.edges := by
  let W' := W.rotate p.val
  have hprim' : W'.IsPrimitive := isPrimitive_rotate hprim p.val
  have hu' : u = ∑ i : Fin t, Finsupp.single (W'.oddEdgeElem i) 1 := by
    rw [evenClosedWalk_sum_single_oddEdgeElem_rotate W, hu]
  have hv' : v = ∑ i : Fin t, Finsupp.single (W'.evenEdgeElem i) 1 := by
    rw [evenClosedWalk_sum_single_evenEdgeElem_rotate W, hv]
  let q' : ℕ := (q.val + t - p.val) % t
  have hq'_lt : q' < t := Nat.mod_lt _ (by omega)
  have hq'_pos : 1 ≤ q' := by
    by_contra h0; have hz : q' = 0 := by omega
    have hp := p.isLt; have hq := q.isLt
    rcases Nat.lt_or_ge q.val p.val with hlt | hge
    · have := Nat.mod_eq_of_lt (a := q.val + t - p.val) (b := t) (by omega); omega
    · have : q' = q.val - p.val := by
        dsimp [q']; rw [show q.val + t - p.val = (q.val - p.val) + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      exact hpq (Fin.ext (by omega))
  have hodd_eq' : W'.oddEdge ⟨0, by omega⟩ = W'.oddEdge ⟨q', hq'_lt⟩ := by
    simp only [W', EvenClosedWalk.oddEdge_rotate, zero_add]
    rw [show (⟨p.val % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = p from
        Fin.ext (Nat.mod_eq_of_lt p.isLt),
      show (⟨(q' + p.val) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = q by
        ext; dsimp only [q']; rw [Nat.mod_add_mod,
          show q.val + t - p.val + p.val = q.val + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt q.isLt],
      heq_edge]
  have hxy_yx : W'.x ⟨0, by omega⟩ = W'.y ⟨q', hq'_lt⟩ ∧
      W'.y ⟨0, by omega⟩ = W'.x ⟨q', hq'_lt⟩ := by
    rcases Sym2.eq_iff.mp hodd_eq' with ⟨hx, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (hprim'.1 hx); dsimp only at this; omega
    · exact ⟨h1, h2⟩
  rcases hxy_yx with ⟨hxy_q', hyx_q'⟩
  have ht1 : 1 ≤ t := by omega
  let p₀ := W'.toWalk ht1
  obtain ⟨p₁, hp₁_len, _, _, hp₁_supp⟩ := walk_of_range W' ht1 1 (2 * q') (by omega) (by omega)
  obtain ⟨p₂, hp₂_len, _, _, hp₂_supp⟩ :=
    walk_of_range W' ht1 (2 * q' + 1) (2 * t) (by omega) le_rfl
  have hv_2t : p₀.getVert (2 * t) = W'.x ⟨0, by omega⟩ := by
    rw [← W'.length_toWalk ht1, Walk.getVert_length]
  let w₁ : G.Walk (W'.x ⟨q', hq'_lt⟩) (W'.x ⟨q', hq'_lt⟩) :=
    p₁.copy ((W'.getVert_toWalk_two_mul_add_one ht1 ⟨0, by omega⟩).trans hyx_q')
      (W'.getVert_toWalk_two_mul ht1 ⟨q', hq'_lt⟩)
  let w₂ : G.Walk (W'.x ⟨0, by omega⟩) (W'.x ⟨0, by omega⟩) :=
    p₂.copy ((W'.getVert_toWalk_two_mul_add_one ht1 ⟨q', hq'_lt⟩).trans hxy_q'.symm) hv_2t
  have hvdisj : ∀ z, z ∈ p₁.support → z ∉ p₂.support := fun z hz₁ hz₂ ↦ by
    obtain ⟨k₁, hk₁_ge, hk₁_le, hzk₁⟩ := hp₁_supp z hz₁
    obtain ⟨k₂, hk₂_ge, hk₂_le, hzk₂⟩ := hp₂_supp z hz₂
    have heq_v : p₀.getVert k₁ = p₀.getVert k₂ := hzk₁.symm.trans hzk₂
    rcases Nat.even_or_odd' k₁ with ⟨a, rfl | rfl⟩
    · have ha1 : 1 ≤ a := by omega
      rw [W'.getVert_toWalk_two_mul ht1 ⟨a, by omega⟩] at heq_v
      rcases Nat.even_or_odd' k₂ with ⟨b, rfl | rfl⟩
      · rcases lt_or_eq_of_le (show b ≤ t by omega) with hbt | rfl
        · rw [W'.getVert_toWalk_two_mul ht1 ⟨b, hbt⟩] at heq_v
          have := congrArg Fin.val (hprim'.1 heq_v); dsimp only at this; omega
        · rw [hv_2t] at heq_v
          have := congrArg Fin.val (hprim'.1 heq_v); dsimp only at this; omega
      · have hbt : b < t := by omega
        rw [W'.getVert_toWalk_two_mul_add_one ht1 ⟨b, hbt⟩] at heq_v
        have hne_b : b ≠ q' := fun hbeq ↦ by
          subst hbeq; rw [← hxy_q'] at heq_v
          have := congrArg Fin.val (hprim'.1 heq_v); dsimp only at this; omega
        have hne_a : a ≠ q' := fun haeq ↦ by
          subst haeq; rw [← hyx_q'] at heq_v
          have := congrArg Fin.val (hprim'.2 heq_v); dsimp only at this; omega
        exact evenClosedWalk_of_double_oddEdge_subcase1 h W' hu' hv'
          ha1 (by omega) (by omega) hbt hxy_q' heq_v
    · have ha_lt : a < q' := by omega
      rw [W'.getVert_toWalk_two_mul_add_one ht1 ⟨a, by omega⟩] at heq_v
      rcases Nat.even_or_odd' k₂ with ⟨b, rfl | rfl⟩
      · rcases lt_or_eq_of_le (show b ≤ t by omega) with hbt | rfl
        · have hbq : q' < b := by omega
          rw [W'.getVert_toWalk_two_mul ht1 ⟨b, hbt⟩] at heq_v
          have hne_a : a ≠ 0 := fun ha0 ↦ by
            subst ha0; rw [hyx_q'] at heq_v
            have := congrArg Fin.val (hprim'.1 heq_v); dsimp only at this; omega
          let W'' := W'.rotate q'
          have hxy'' : W''.x ⟨0, by omega⟩ = W''.y ⟨t - q', by omega⟩ := by
            simp only [W'', EvenClosedWalk.rotate_x, EvenClosedWalk.rotate_y, zero_add,
              Nat.mod_eq_of_lt hq'_lt, show t - q' + q' = t by omega, Nat.mod_self]
            exact hyx_q'.symm
          have hcross'' : W''.x ⟨b - q', by omega⟩ = W''.y ⟨t - q' + a, by omega⟩ := by
            simp only [W'', EvenClosedWalk.rotate_x, EvenClosedWalk.rotate_y,
              show b - q' + q' = b by omega, Nat.mod_eq_of_lt hbt,
              show t - q' + a + q' = a + t by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : a < t)]
            exact heq_v.symm
          exact evenClosedWalk_of_double_oddEdge_subcase1 h W''
            (by rw [evenClosedWalk_sum_single_oddEdgeElem_rotate W', hu'])
            (by rw [evenClosedWalk_sum_single_evenEdgeElem_rotate W', hv'])
            (by omega) (by omega) (by omega) (by omega) hxy'' hcross''
        · rw [hv_2t, hxy_q'] at heq_v
          have := congrArg Fin.val (hprim'.2 heq_v); dsimp only at this; omega
      · have hbt : b < t := by omega
        rw [W'.getVert_toWalk_two_mul_add_one ht1 ⟨b, hbt⟩] at heq_v
        have := congrArg Fin.val (hprim'.2 heq_v); dsimp only at this; omega
  obtain ⟨a₁, c₁, hc₁, hc₁_odd, _, hc₁_supp⟩ :=
    exists_isCycle_odd_edges_subset w₁ ⟨q' - 1, by rw [Walk.length_copy, hp₁_len]; omega⟩
  obtain ⟨a₂, c₂, hc₂, hc₂_odd, _, hc₂_supp⟩ :=
    exists_isCycle_odd_edges_subset w₂ ⟨t - q' - 1, by rw [Walk.length_copy, hp₂_len]; omega⟩
  refine ⟨a₁, a₂, c₁, c₂, hc₁, hc₁_odd, hc₂, hc₂_odd, fun e he₁ he₂ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    exact hvdisj x (by simpa [w₁] using hc₁_supp x (Walk.fst_mem_support_of_mem_edges c₁ he₁))
      (by simpa [w₂] using hc₂_supp x (Walk.fst_mem_support_of_mem_edges c₂ he₂))

/-- The subgraph `H = primitiveSubgraph G u v` of a primitive binomial `(u, v)` is either an even
simple cycle (spanning all edges of `H`), or contains two edge-disjoint odd simple cycles. -/
theorem IsPrimitiveBinomial.isEvenCycle_or_exists_two_edgeDisjoint_odd_cycles
    {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v) :
    let H := primitiveSubgraph G u v
    (∃ (t : ℕ) (W : H.EvenClosedWalk t), W.IsCycle ∧ W.edgeSet = H.edgeSet) ∨
    (∃ (w₁ w₂ : V) (c₁ : H.Walk w₁ w₁) (c₂ : H.Walk w₂ w₂),
      c₁.IsCycle ∧ Odd c₁.length ∧ c₂.IsCycle ∧ Odd c₂.length ∧
      ∀ e, e ∈ c₁.edges → e ∉ c₂.edges) := by
  classical
  dsimp only
  let H := primitiveSubgraph G u v
  obtain ⟨t, WH, ht2, hprim_WH, hWH_edgeSet, hu_WH, hv_WH⟩ :=
    exists_evenClosedWalk_primitiveSubgraph h
  let ι : H.edgeSet → G.edgeSet := fun e ↦ ⟨e.1, edgeSet_mono (primitiveSubgraph_le G u v) e.2⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (fun x : G.edgeSet ↦ x.1) hab)
  let uH : H.edgeSet →₀ ℕ := ∑ i : Fin t, Finsupp.single (WH.oddEdgeElem i) 1
  let vH : H.edgeSet →₀ ℕ := ∑ i : Fin t, Finsupp.single (WH.evenEdgeElem i) 1
  have hu_map : uH.mapDomain ι = u := by
    rw [Finsupp.mapDomain_finsetSum]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.mapDomain_single]; rfl).trans hu_WH.symm
  have hv_map : vH.mapDomain ι = v := by
    rw [Finsupp.mapDomain_finsetSum]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.mapDomain_single]; rfl).trans hv_WH.symm
  have hlin_map : ∀ f : H.edgeSet →₀ ℕ,
      Finsupp.linearCombination ℕ H.edgeExponent f =
        Finsupp.linearCombination ℕ G.edgeExponent (f.mapDomain ι) := fun f ↦ by
    rw [Finsupp.linearCombination_mapDomain]; rfl
  have hH : IsPrimitiveBinomial H uH vH := by
    rw [isPrimitiveBinomial_def]
    have h' := isPrimitiveBinomial_def G u v ▸ h
    refine ⟨fun heq ↦ h'.1 (by rw [← hu_map, ← hv_map, heq]),
      by rw [hlin_map, hlin_map, hu_map, hv_map]; exact h'.2.1,
      fun u' v' hne' hlin' hu' hv' ↦ ?_⟩
    have hne_m : u'.mapDomain ι ≠ v'.mapDomain ι := fun heq ↦
      hne' (Finsupp.mapDomain_injective hι_inj heq)
    have hlin_m : Finsupp.linearCombination ℕ G.edgeExponent (u'.mapDomain ι) =
        Finsupp.linearCombination ℕ G.edgeExponent (v'.mapDomain ι) := by
      rw [← hlin_map, ← hlin_map]; exact hlin'
    obtain ⟨h1, h2⟩ := h'.2.2 _ _ hne_m hlin_m
      (hu_map ▸ Finsupp.mapDomain_mono hu') (hv_map ▸ Finsupp.mapDomain_mono hv')
    exact ⟨Finsupp.mapDomain_injective hι_inj (h1.trans hu_map.symm),
      Finsupp.mapDomain_injective hι_inj (h2.trans hv_map.symm)⟩
  by_cases hcyc : WH.IsCycle
  · exact Or.inl ⟨t, WH, hcyc, hWH_edgeSet⟩
  · right
    by_cases hcirc : WH.IsCircuit
    · exact exists_two_edgeDisjoint_odd_cycles_of_not_isCycle_of_isCircuit WH ht2 hprim_WH
        hcirc hcyc
    · rw [EvenClosedWalk.isCircuit_iff] at hcirc
      have hdisj_WH : Disjoint WH.oddEdges WH.evenEdges := by
        rw [Set.disjoint_left]; rintro e ⟨i, rfl⟩ ⟨j, hj⟩
        have heq_elem : WH.oddEdgeElem i = WH.evenEdgeElem j := Subtype.ext hj.symm
        exact absurd (hH.eq_zero_of_pos (sum_single_pos_at WH.oddEdgeElem i))
          (Nat.ne_of_gt (heq_elem ▸ sum_single_pos_at WH.evenEdgeElem j))
      by_cases hodd_inj : Function.Injective WH.oddEdge
      · have heven_not_inj : ¬ Function.Injective WH.evenEdge := fun h2 ↦
          hcirc ⟨hodd_inj, h2, hdisj_WH⟩
        rw [Function.Injective] at heven_not_inj; push Not at heven_not_inj
        obtain ⟨p, q, heq, hpq⟩ := heven_not_inj
        exact exists_two_edgeDisjoint_odd_cycles_of_double_oddEdge hH.symm WH.swap ht2
          ⟨hprim_WH.2, hprim_WH.1.comp (finCyclicSucc_injective t)⟩ rfl
          (evenClosedWalk_sum_single_evenEdgeElem_swap WH).symm hpq heq
      · rw [Function.Injective] at hodd_inj; push Not at hodd_inj
        obtain ⟨p, q, heq, hpq⟩ := hodd_inj
        exact exists_two_edgeDisjoint_odd_cycles_of_double_oddEdge hH WH ht2
          hprim_WH rfl rfl hpq heq

/-- Every primitive binomial `(u, v)` of `G` has an edge `e` in its support `(u + v).support`
that belongs to a simple cycle of `G`. -/
theorem IsPrimitiveBinomial.exists_edge_mem_cycle {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) :
    ∃ (e : G.edgeSet) (w : V) (c : G.Walk w w),
      (0 < u e ∨ 0 < v e) ∧ c.IsCycle ∧ (e : Sym2 V) ∈ c.edges := by
  have hle : primitiveSubgraph G u v ≤ G := primitiveSubgraph_le G u v
  rcases h.isEvenCycle_or_exists_two_edgeDisjoint_odd_cycles with
    ⟨t, W, hcyc, hWedge⟩ | ⟨w₁, _, c₁, _, hc₁, _, _, _, _⟩
  · have ht1 : 1 ≤ t := by have := hcyc.1; omega
    let cH := W.toWalk ht1
    have hcG : (cH.mapLe hle).IsCycle := ((W.isCycle_iff_toWalk_isCycle ht1).mp hcyc).mapLe hle
    let eSym : Sym2 V := W.oddEdge ⟨0, by omega⟩
    have heH : eSym ∈ (primitiveSubgraph G u v).edgeSet := hWedge ▸ W.oddEdge_mem_edgeSet _
    let eG : G.edgeSet := ⟨eSym, edgeSet_mono hle heH⟩
    have he_supp : 0 < u eG ∨ 0 < v eG := (mem_edgeSet_primitiveSubgraph_iff G u v).mp heH
    have he_mem : eSym ∈ (cH.mapLe hle).edges := by
      rw [Walk.edges_mapLe_eq_edges]
      exact Walk.mem_edgeSet.mp (by rw [W.edgeSet_toWalk ht1]; exact W.oddEdge_mem_edgeSet _)
    exact ⟨eG, _, cH.mapLe hle, he_supp, hcG, he_mem⟩
  · have hcG : (c₁.mapLe hle).IsCycle := hc₁.mapLe hle
    have hne : c₁.edges ≠ [] := fun hnil ↦ by
      have hlen := congrArg List.length hnil
      rw [Walk.length_edges, List.length_nil] at hlen; have := hc₁.three_le_length; omega
    obtain ⟨eSym, he_c1⟩ := List.exists_mem_of_ne_nil c₁.edges hne
    have heH : eSym ∈ (primitiveSubgraph G u v).edgeSet := c₁.edges_subset_edgeSet he_c1
    let eG : G.edgeSet := ⟨eSym, edgeSet_mono hle heH⟩
    exact ⟨eG, _, c₁.mapLe hle, (mem_edgeSet_primitiveSubgraph_iff G u v).mp heH, hcG,
      by rw [Walk.edges_mapLe_eq_edges]; exact he_c1⟩

/-- Every primitive binomial `(u, v)` of `G` contains an edge `e` in its support that is not a
bridge of `G`. -/
theorem IsPrimitiveBinomial.exists_edge_not_isBridge {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) :
    ∃ e : G.edgeSet, (0 < u e ∨ 0 < v e) ∧ ¬ G.IsBridge e.1 := by
  obtain ⟨e, _, c, he_supp, hc, he_mem⟩ := h.exists_edge_mem_cycle
  exact ⟨e, he_supp, fun hbr ↦ (G.isBridge_iff_forall_cycle_notMem e.2).mp hbr c hc he_mem⟩

/-- Structural classification of a primitive binomial `(u, v)` and its underlying subgraph
`H = primitiveSubgraph G u v`: `H` is either a spanning even simple cycle or contains two
edge-disjoint odd simple cycles; both monomials have total degree at least `2`; every edge
variable dividing `u` occurs with exponent at most `2` and strictly less than the total degree of
`u`; and no edge variable divides both `u` and `v`. -/
theorem IsPrimitiveBinomial.structure_classification {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) :
    let H := primitiveSubgraph G u v
    ((∃ (t : ℕ) (W : H.EvenClosedWalk t), W.IsCycle ∧ W.edgeSet = H.edgeSet) ∨
      (∃ (w₁ w₂ : V) (c₁ : H.Walk w₁ w₁) (c₂ : H.Walk w₂ w₂),
        c₁.IsCycle ∧ Odd c₁.length ∧ c₂.IsCycle ∧ Odd c₂.length ∧
        ∀ e, e ∈ c₁.edges → e ∉ c₂.edges)) ∧
    (2 ≤ (u.sum fun _ k ↦ k) ∧ 2 ≤ (v.sum fun _ k ↦ k)) ∧
    (∀ y : G.edgeSet, 0 < u y → u y ≤ 2 ∧ u y < u.sum fun _ k ↦ k) ∧
    (∀ y : G.edgeSet, 0 < u y → v y = 0) :=
  ⟨h.isEvenCycle_or_exists_two_edgeDisjoint_odd_cycles, h.two_le_sum,
    fun y _ ↦ h.le_two_and_lt_sum y, fun _ hy ↦ h.eq_zero_of_pos hy⟩

end Classification

end Papers.arxiv_2502_08069
