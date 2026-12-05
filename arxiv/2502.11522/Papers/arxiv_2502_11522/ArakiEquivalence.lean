module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11522.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Araki's Characterization of Completely Independent Spanning Trees

This module formalizes Araki's equivalence between the existence of $k$ completely independent
spanning trees (CISTs) and the existence of a $k$-CIST-partition in a finite connected simple graph
$G$ in Lean with standard axioms, together with the complete-graph corollary for $k = 2$ and
order $|V(G)| \ge 4$ and the one-vertex degenerate case.

## Main declarations

* `Papers.arxiv_2502_11522.hasCISTPartition_one_iff_connected`: a graph admits a
  $1$-CIST-partition if and only if it is connected.
* `Papers.arxiv_2502_11522.hasCISTs_of_hasCISTPartition`: every connected graph admitting a
  $k$-CIST-partition ($k \ge 1$) has $k$ completely independent spanning trees.
* `Papers.arxiv_2502_11522.hasCISTPartition_of_hasCISTs`: every finite connected graph having $k$
  completely independent spanning trees (with $k = 1$ or $|V(G)| \ge 2$) admits a
  $k$-CIST-partition.
* `Papers.arxiv_2502_11522.hasCISTs_iff_hasCISTPartition`,
  `Papers.arxiv_2502_11522.hasCISTs_iff_hasCISTPartition_two`: Araki's equivalence theorem for
  general $k \ge 1$ and $k = 2$.
* `Papers.arxiv_2502_11522.hasCISTs_top_two`: every complete graph on at least $4$ vertices has
  two completely independent spanning trees.
* `Papers.arxiv_2502_11522.hasCISTs_bot_unit`,
  `Papers.arxiv_2502_11522.not_hasCISTPartition_bot_unit`: the $1$-vertex sanity check showing
  why $|V(G)| \ge 2$ is required for the forward direction when $k \ge 2$.

## Source correspondence

* Section 1 (`thm1`, citing T. Araki, 2014) and Section 3 complete-graph base
  case of Jie Ma and Junqing Cai, *Fan's condition for completely independent spanning trees*,
  `arXiv:2502.11522v1`:
  `Papers.arxiv_2502_11522.hasCISTs_of_hasCISTPartition`,
  `Papers.arxiv_2502_11522.hasCISTPartition_of_hasCISTs`,
  `Papers.arxiv_2502_11522.hasCISTs_iff_hasCISTPartition`,
  `Papers.arxiv_2502_11522.hasCISTs_iff_hasCISTPartition_two`,
  `Papers.arxiv_2502_11522.hasCISTs_top_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Shared path and cycle vertex helpers -/

private lemma exists_two_adj_of_mem_support_ne {V : Type*} {H : SimpleGraph V} {u v z : V}
    {p : H.Walk u v} (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∃ a b : V, a ≠ b ∧ H.Adj z a ∧ H.Adj z b := by
  classical
  obtain ⟨q, r, hqr⟩ := p.mem_support_iff_exists_append.mp hz
  have hpqr : (q.append r).IsPath := hqr ▸ hp
  have hqnil : ¬ q.Nil := fun h => hzu h.eq.symm
  have hrnil : ¬ r.Nil := fun h => hzv h.eq
  have hdisj : q.support.Disjoint r.support.tail := (Walk.isPath_append q r).mp hpqr |>.2.2
  have hqpen_mem : q.penultimate ∈ q.support := q.getVert_mem_support (q.length - 1)
  have hrsnd_mem : r.snd ∈ r.support.tail := Walk.snd_mem_tail_support hrnil
  refine ⟨q.penultimate, r.snd, ?_, (q.adj_penultimate hqnil).symm, r.adj_snd hrnil⟩
  exact fun h => hdisj hqpen_mem (h ▸ hrsnd_mem)

private lemma two_le_degree_of_mem_support_ne {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {u v z : V} {p : H.Walk u v} (hp : p.IsPath)
    (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) : 2 ≤ H.degree z := by
  classical
  obtain ⟨a, b, hab, hza, hzb⟩ := exists_two_adj_of_mem_support_ne hp hz hzu hzv
  have hsub : ({a, b} : Finset V) ⊆ H.neighborFinset z := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact (mem_neighborFinset H z _).mpr ‹_›
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  rw [← H.card_neighborFinset_eq_degree, ← hcard]
  exact Finset.card_le_card hsub

private lemma exists_two_adj_of_mem_support_isCycle {V : Type*} {H : SimpleGraph V} {u z : V}
    {c : H.Walk u u} (hc : c.IsCycle) (hz : z ∈ c.support) :
    ∃ a b : V, a ≠ b ∧ H.Adj z a ∧ H.Adj z b := by
  classical
  let c' := c.rotate z hz
  have hc' : c'.IsCycle := hc.rotate hz
  exact ⟨c'.snd, c'.penultimate, hc'.snd_ne_penultimate,
    c'.adj_snd hc'.not_nil, (c'.adj_penultimate hc'.not_nil).symm⟩

/-! ### The `k = 1` CIST-partition characterization -/

/-- A graph admits a `1`-CIST-partition if and only if it is connected. -/
theorem hasCISTPartition_one_iff_connected {V : Type*} {G : SimpleGraph V} :
    HasCISTPartition G 1 ↔ G.Connected := by
  rw [hasCISTPartition_def]
  constructor
  · rintro ⟨P, hP⟩
    rw [isCISTPartition_def, isVertexPartition_def] at hP
    have hP0 : P 0 = Set.univ := by
      have hu := hP.1.2
      rw [Set.iUnion_eq_univ_iff] at hu
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := hu v
      rwa [Subsingleton.elim i 0] at hi
    have hconn0 : (G.induce (P 0)).Connected := hP.2.1 0
    rw [hP0] at hconn0
    exact (induceUnivIso G).connected_iff.mp hconn0
  · intro hG
    refine ⟨fun _ => Set.univ, ?_⟩
    rw [isCISTPartition_def, isVertexPartition_def]
    refine ⟨⟨fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩, fun _ => ?_, ?_⟩
    · ext v
      simp
    · exact (induceUnivIso G).connected_iff.mpr hG
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim

/-! ### Sufficient condition (`HasCISTPartition G k → HasCISTs G k`) -/

private lemma exists_cycle_oriented_step_component {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) {u₀ : C} {c : C.toSimpleGraph.Walk u₀ u₀} (hc : c.IsCycle) :
    ∃ g : C → C, (∀ x, C.toSimpleGraph.Adj x (g x)) ∧ (∀ x, g (g x) ≠ x) := by
  classical
  let HC := C.toSimpleGraph
  have hconn : HC.Connected := C.connected_toSimpleGraph
  have hhex : ∀ x : C, ∃ d : ℕ, ∃ v ∈ c.support, HC.dist x v = d :=
    fun x => ⟨HC.dist x u₀, u₀, c.start_mem_support, rfl⟩
  let dC : C → ℕ := fun x => Nat.find (hhex x)
  have hdC_pos : ∀ {x : C}, x ∉ c.support → 0 < dC x := by
    intro x hx
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨v, hv, hdv⟩ := Nat.find_spec (hhex x)
    dsimp only [dC] at h0
    rw [h0, hconn.dist_eq_zero_iff] at hdv
    exact hx (hdv ▸ hv)
  let stepOut : ∀ x : C, x ∉ c.support → C := fun x hx =>
    let v := (Nat.find_spec (hhex x)).choose
    let p := (hconn.exists_walk_length_eq_dist x v).choose
    p.snd
  have stepOut_adj : ∀ {x : C} (hx : x ∉ c.support), HC.Adj x (stepOut x hx) := by
    intro x hx
    let spec := Nat.find_spec (hhex x)
    let v := spec.choose
    let hv : v ∈ c.support ∧ HC.dist x v = dC x := spec.choose_spec
    let pspec := hconn.exists_walk_length_eq_dist x v
    let p := pspec.choose
    have hp : p.length = HC.dist x v := pspec.choose_spec
    have hnil : ¬ p.Nil := by
      rw [Walk.not_nil_iff_lt_length, hp, hv.2]
      exact hdC_pos hx
    exact p.adj_snd hnil
  have stepOut_dist_lt : ∀ {x : C} (hx : x ∉ c.support),
      stepOut x hx ∈ c.support ∨ dC (stepOut x hx) < dC x := by
    intro x hx
    by_cases hy : stepOut x hx ∈ c.support
    · exact .inl hy
    · right
      let spec := Nat.find_spec (hhex x)
      let v := spec.choose
      let hv : v ∈ c.support ∧ HC.dist x v = dC x := spec.choose_spec
      let pspec := hconn.exists_walk_length_eq_dist x v
      let p := pspec.choose
      have hp : p.length = HC.dist x v := pspec.choose_spec
      have hnil : ¬ p.Nil := by
        rw [Walk.not_nil_iff_lt_length, hp, hv.2]
        exact hdC_pos hx
      have htail : p.tail.length + 1 = p.length := p.length_tail_add_one hnil
      have hdist_le : HC.dist (stepOut x hx) v ≤ p.tail.length := HC.dist_le p.tail
      have hfind_le : dC (stepOut x hx) ≤ HC.dist (stepOut x hx) v :=
        Nat.find_min' (hhex (stepOut x hx)) ⟨v, hv.1, rfl⟩
      omega
  have hidx_ex : ∀ {x : C}, x ∈ c.support → ∃ i < c.length, c.getVert i = x := by
    intro x hx
    obtain ⟨i, hix, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ⟨i, hlt, hix⟩
    · refine ⟨0, Nat.lt_of_lt_of_le (by decide) hc.three_le_length, ?_⟩
      simpa using hix
  let idx : ∀ {x : C}, x ∈ c.support → ℕ := fun hx => Nat.find (hidx_ex hx)
  let nextOnCycle : ∀ x : C, x ∈ c.support → C := fun x hx => c.getVert (idx hx + 1)
  have nextOnCycle_adj : ∀ {x : C} (hx : x ∈ c.support), HC.Adj x (nextOnCycle x hx) := by
    intro x hx
    have hspec := Nat.find_spec (hidx_ex hx)
    have hadj := c.adj_getVert_succ hspec.1
    simpa [nextOnCycle, hspec.2] using hadj
  have nextOnCycle_mem : ∀ {x : C} (hx : x ∈ c.support), nextOnCycle x hx ∈ c.support :=
    fun hx => c.getVert_mem_support (idx hx + 1)
  have nextOnCycle_ne2 : ∀ {x : C} (hx : x ∈ c.support),
      nextOnCycle (nextOnCycle x hx) (nextOnCycle_mem hx) ≠ x := by
    intro x hx heq
    have hL : 3 ≤ c.length := hc.three_le_length
    have hix := Nat.find_spec (hidx_ex hx)
    have hiy := Nat.find_spec (hidx_ex (nextOnCycle_mem hx))
    have hi_lt : idx hx < c.length := hix.1
    have hj_lt : idx (nextOnCycle_mem hx) < c.length := hiy.1
    have hinj := hc.getVert_injOn'
    have hj_val : idx (nextOnCycle_mem hx) =
        if idx hx + 1 < c.length then idx hx + 1 else 0 := by
      split_ifs with hi1
      · refine hinj (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) ?_
        exact hiy.2
      · refine hinj (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) ?_
        have hi_eq : idx hx + 1 = c.length := by omega
        calc
          c.getVert (idx (nextOnCycle_mem hx)) = c.getVert (idx hx + 1) := hiy.2
          _ = c.getVert c.length := by rw [hi_eq]
          _ = u₀ := c.getVert_length
          _ = c.getVert 0 := c.getVert_zero.symm
    have hiz : (if idx (nextOnCycle_mem hx) + 1 < c.length then
        idx (nextOnCycle_mem hx) + 1 else 0) = idx hx := by
      split_ifs with hj1
      · refine hinj (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) ?_
        calc
          c.getVert (idx (nextOnCycle_mem hx) + 1) =
              nextOnCycle (nextOnCycle x hx) (nextOnCycle_mem hx) := rfl
          _ = x := heq
          _ = c.getVert (idx hx) := hix.2.symm
      · refine hinj (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) ?_
        have hj_eq : idx (nextOnCycle_mem hx) + 1 = c.length := by omega
        calc
          c.getVert 0 = u₀ := c.getVert_zero
          _ = c.getVert c.length := c.getVert_length.symm
          _ = c.getVert (idx (nextOnCycle_mem hx) + 1) := by rw [hj_eq]
          _ = nextOnCycle (nextOnCycle x hx) (nextOnCycle_mem hx) := rfl
          _ = x := heq
          _ = c.getVert (idx hx) := hix.2.symm
    split_ifs at hj_val
    · split_ifs at hiz <;> omega
    · split_ifs at hiz <;> omega
  refine ⟨fun x => if hx : x ∈ c.support then nextOnCycle x hx else stepOut x hx, fun x => ?_,
    fun x => ?_⟩
  · dsimp only
    split_ifs with hx
    · exact nextOnCycle_adj hx
    · exact stepOut_adj hx
  · by_cases hx : x ∈ c.support
    · dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hx),
        dite_eq_left_of_eq_true (eq_true (nextOnCycle_mem hx))]
      exact nextOnCycle_ne2 hx
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hx)]
      by_cases hy : stepOut x hx ∈ c.support
      · rw [dite_eq_left_of_eq_true (eq_true hy)]
        exact fun h => hx (h ▸ nextOnCycle_mem hy)
      · rw [dite_eq_right_of_eq_false (eq_false hy)]
        rcases stepOut_dist_lt hx with hy' | _
        · exact (hy hy').elim
        · rcases stepOut_dist_lt hy with hz | hlt2
          · exact fun h => hx (h ▸ hz)
          · intro h
            rw [h] at hlt2
            omega

private lemma exists_cycle_oriented_step {W : Type*} {H : SimpleGraph W}
    (hcyc : ∀ C : H.ConnectedComponent, ∃ (u : C) (c : C.toSimpleGraph.Walk u u), c.IsCycle) :
    ∃ f : W → W, (∀ x, H.Adj x (f x)) ∧ (∀ x, f (f x) ≠ x) := by
  classical
  have hcomp : ∀ C : H.ConnectedComponent,
      ∃ g : C → C, (∀ x, C.toSimpleGraph.Adj x (g x)) ∧ (∀ x, g (g x) ≠ x) := by
    intro C
    obtain ⟨u₀, c, hc⟩ := hcyc C
    exact exists_cycle_oriented_step_component C hc
  let g : ∀ C : H.ConnectedComponent, C → C := fun C => (hcomp C).choose
  have hg_adj : ∀ (C : H.ConnectedComponent) (x : C), C.toSimpleGraph.Adj x (g C x) :=
    fun C => (hcomp C).choose_spec.1
  have hg_ne2 : ∀ (C : H.ConnectedComponent) (x : C), g C (g C x) ≠ x :=
    fun C => (hcomp C).choose_spec.2
  let f : W → W := fun x =>
    (g (H.connectedComponentMk x) ⟨x, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩).1
  have hf_eq : ∀ {C : H.ConnectedComponent} {x : W} (hx : x ∈ C.supp),
      f x = (g C ⟨x, hx⟩).1 := by
    intro C x hx
    have hC : H.connectedComponentMk x = C := (C.mem_supp_iff x).mp hx
    subst hC
    rfl
  refine ⟨f, fun x => ?_, fun x => ?_⟩
  · have hxC : x ∈ (H.connectedComponentMk x).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    have hadj := hg_adj (H.connectedComponentMk x) ⟨x, hxC⟩
    exact ((H.connectedComponentMk x).toSimpleGraph_adj
      hxC (g (H.connectedComponentMk x) ⟨x, hxC⟩).2).mp hadj
  · let C := H.connectedComponentMk x
    have hxC : x ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    let y : C := g C ⟨x, hxC⟩
    have hy : f x = y.1 := hf_eq hxC
    have hfy : f (f x) = (g C y).1 := by
      rw [hy]
      exact hf_eq y.2
    rw [hfy]
    intro h
    exact hg_ne2 C ⟨x, hxC⟩ (Subtype.ext h)

private lemma areCISTs_of_isCISTPartition {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} (hP : IsCISTPartition G P) :
    ∃ T : Fin k → SimpleGraph V, AreCISTs G T := by
  classical
  have hP' := isCISTPartition_iff_exists_isCycle.mp hP
  have hpart_mem : ∀ v : V, ∃ i : Fin k, v ∈ P i := by
    intro v
    have hv : v ∈ ⋃ i, P i := by
      rw [hP.iUnion_eq_univ]
      trivial
    exact Set.mem_iUnion.mp hv
  let partIdx : V → Fin k := fun v => (hpart_mem v).choose
  have mem_partIdx : ∀ v : V, v ∈ P (partIdx v) := fun v => (hpart_mem v).choose_spec
  have partIdx_eq_of_mem : ∀ {v : V} {i : Fin k}, v ∈ P i → partIdx v = i := by
    intro v i hvi
    by_contra hne
    exact Set.disjoint_left.mp (hP.pairwise_disjoint hne) (mem_partIdx v) hvi
  have hS_ex : ∀ i : Fin k, ∃ S ≤ G.induce (P i), S.IsTree :=
    fun i => (hP.connected_induce i).exists_isTree_le
  let S : ∀ i : Fin k, SimpleGraph ↥(P i) := fun i => (hS_ex i).choose
  have hSle : ∀ i : Fin k, S i ≤ G.induce (P i) := fun i => (hS_ex i).choose_spec.1
  have hStree : ∀ i : Fin k, (S i).IsTree := fun i => (hS_ex i).choose_spec.2
  have hdir_ex : ∀ (p q : Fin k), p < q →
      ∃ f : ↥(P p ∪ P q) → ↥(P p ∪ P q),
        (∀ x, (bipartiteCutGraph G (P p) (P q)).Adj x (f x)) ∧ (∀ x, f (f x) ≠ x) :=
    fun p q hpq => exists_cycle_oriented_step (hP'.2.2 hpq.ne)
  let dirOrd : ∀ (p q : Fin k), p < q → ↥(P p ∪ P q) → ↥(P p ∪ P q) :=
    fun p q hpq => (hdir_ex p q hpq).choose
  have dirOrd_adj : ∀ {p q : Fin k} (hpq : p < q) (x : ↥(P p ∪ P q)),
      (bipartiteCutGraph G (P p) (P q)).Adj x (dirOrd p q hpq x) :=
    fun hpq x => (hdir_ex _ _ hpq).choose_spec.1 x
  have dirOrd_ne2 : ∀ {p q : Fin k} (hpq : p < q) (x : ↥(P p ∪ P q)),
      dirOrd p q hpq (dirOrd p q hpq x) ≠ x :=
    fun hpq x => (hdir_ex _ _ hpq).choose_spec.2 x
  let out : Fin k → V → V := fun i v =>
    if hv : v ∈ P i then v
    else
      let j := partIdx v
      if hij : i < j then
        (dirOrd i j hij ⟨v, Set.mem_union_right (P i) (mem_partIdx v)⟩).1
      else
        let hji : j < i := lt_of_le_of_ne (not_lt.mp hij) fun h => hv (h ▸ mem_partIdx v)
        (dirOrd j i hji ⟨v, Set.mem_union_left (P i) (mem_partIdx v)⟩).1
  have out_mem_and_adj : ∀ {i : Fin k} {v : V}, v ∉ P i →
      out i v ∈ P i ∧ G.Adj v (out i v) := by
    intro i v hv
    let j := partIdx v
    have hvj : v ∈ P j := mem_partIdx v
    have hij_ne : i ≠ j := fun h => hv (h ▸ hvj)
    dsimp [out]
    rw [dite_eq_right_of_eq_false (eq_false hv)]
    split_ifs with hij
    · have hbip := dirOrd_adj hij ⟨v, Set.mem_union_right (P i) hvj⟩
      rw [bipartiteCutGraph_adj] at hbip
      rcases hbip.2 with ⟨hvi, _⟩ | ⟨_, hpi⟩
      · exact (hv hvi).elim
      · exact ⟨hpi, hbip.1⟩
    · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm
      have hbip := dirOrd_adj hji ⟨v, Set.mem_union_left (P i) hvj⟩
      rw [bipartiteCutGraph_adj] at hbip
      rcases hbip.2 with ⟨_, hpi⟩ | ⟨hvi, _⟩
      · exact ⟨hpi, hbip.1⟩
      · exact (hv hvi).elim
  have congr_dirOrd_r : ∀ {p q q' : Fin k} (hq : q = q') (hpq : p < q) (hpq' : p < q')
      {x : V} (hx : x ∈ P p ∪ P q) (hx' : x ∈ P p ∪ P q'),
      (dirOrd p q hpq ⟨x, hx⟩).1 = (dirOrd p q' hpq' ⟨x, hx'⟩).1 := by
    rintro p q _ rfl _ _ x _ _
    rfl
  have congr_dirOrd_l : ∀ {p p' q : Fin k} (hp : p = p') (hpq : p < q) (hpq' : p' < q)
      {x : V} (hx : x ∈ P p ∪ P q) (hx' : x ∈ P p' ∪ P q),
      (dirOrd p q hpq ⟨x, hx⟩).1 = (dirOrd p' q hpq' ⟨x, hx'⟩).1 := by
    rintro p _ q rfl _ _ x _ _
    rfl
  have out_eq_lt : ∀ {i j : Fin k} (hlt : i < j) {v : V} (hvj : v ∈ P j),
      out i v = (dirOrd i j hlt ⟨v, Set.mem_union_right (P i) hvj⟩).1 := by
    intro i j hlt v hvj
    have hvi : v ∉ P i := fun hvi => Set.disjoint_left.mp (hP.pairwise_disjoint hlt.ne) hvi hvj
    have hpv : partIdx v = j := partIdx_eq_of_mem hvj
    dsimp only [out]
    rw [dite_eq_right_of_eq_false (eq_false hvi),
      dite_eq_left_of_eq_true (eq_true (hpv ▸ hlt))]
    exact congr_dirOrd_r hpv (hpv ▸ hlt) hlt _ _
  have out_eq_gt : ∀ {i j : Fin k} (hgt : j < i) {v : V} (hvj : v ∈ P j),
      out i v = (dirOrd j i hgt ⟨v, Set.mem_union_left (P i) hvj⟩).1 := by
    intro i j hgt v hvj
    have hvi : v ∉ P i :=
      fun hvi => Set.disjoint_left.mp (hP.pairwise_disjoint hgt.ne.symm) hvi hvj
    have hpv : partIdx v = j := partIdx_eq_of_mem hvj
    dsimp only [out]
    have hnot : ¬ i < partIdx v := by
      rw [hpv]
      exact not_lt.mpr (le_of_lt hgt)
    rw [dite_eq_right_of_eq_false (eq_false hvi),
      dite_eq_right_of_eq_false (eq_false hnot)]
    exact congr_dirOrd_l hpv (hpv ▸ hgt) hgt _ _
  have out_ne2 : ∀ {i j : Fin k} (hij : i ≠ j) {v : V} (hv : v ∈ P j),
      out j (out i v) ≠ v := by
    intro i j hij v hvj heq
    have hvi : v ∉ P i := fun hvi => Set.disjoint_left.mp (hP.pairwise_disjoint hij) hvi hvj
    have huj : out i v ∈ P i := (out_mem_and_adj hvi).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hu_eq := out_eq_lt hlt hvj
      have hv_eq := out_eq_gt hlt huj
      have h1 : dirOrd i j hlt ⟨v, Set.mem_union_right (P i) hvj⟩ =
          ⟨out i v, Set.mem_union_left (P j) huj⟩ := Subtype.ext hu_eq.symm
      have h2 : dirOrd i j hlt (dirOrd i j hlt ⟨v, Set.mem_union_right (P i) hvj⟩) =
          ⟨v, Set.mem_union_right (P i) hvj⟩ := by
        rw [h1]
        exact Subtype.ext (hv_eq.symm.trans heq)
      exact dirOrd_ne2 hlt ⟨v, Set.mem_union_right (P i) hvj⟩ h2
    · have hu_eq := out_eq_gt hgt hvj
      have hv_eq := out_eq_lt hgt huj
      have h1 : dirOrd j i hgt ⟨v, Set.mem_union_left (P i) hvj⟩ =
          ⟨out i v, Set.mem_union_right (P j) huj⟩ := Subtype.ext hu_eq.symm
      have h2 : dirOrd j i hgt (dirOrd j i hgt ⟨v, Set.mem_union_left (P i) hvj⟩) =
          ⟨v, Set.mem_union_left (P i) hvj⟩ := by
        rw [h1]
        exact Subtype.ext (hv_eq.symm.trans heq)
      exact dirOrd_ne2 hgt ⟨v, Set.mem_union_left (P i) hvj⟩ h2
  let T : Fin k → SimpleGraph V := fun i =>
    { Adj := fun u v =>
        (∃ (hu : u ∈ P i) (hv : v ∈ P i), (S i).Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (u ∉ P i ∧ v = out i u) ∨
        (v ∉ P i ∧ u = out i v)
      symm := ⟨fun u v h => by
        rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact .inl ⟨hv, hu, hadj.symm⟩
        · exact .inr (.inr ⟨hu, rfl⟩)
        · exact .inr (.inl ⟨hv, rfl⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hu, _, hadj⟩ | ⟨hu, heq⟩ | ⟨hu, heq⟩
        · exact (S i).loopless.irrefl ⟨u, hu⟩ hadj
        · exact hu (heq.symm ▸ (out_mem_and_adj hu).1)
        · exact hu (heq ▸ (out_mem_and_adj hu).1)⟩ }
  have hT_le : ∀ i : Fin k, T i ≤ G := by
    intro i u v huv
    rcases huv with ⟨hu, hv, hadj⟩ | ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hSle i hadj
    · exact (out_mem_and_adj hu).2
    · exact (out_mem_and_adj hv).2.symm
  have hT_unique_out : ∀ {i : Fin k} {u v : V}, u ∉ P i → (T i).Adj u v → v = out i u := by
    intro i u v hu huv
    rcases huv with ⟨hu', _, _⟩ | ⟨_, rfl⟩ | ⟨hv, rfl⟩
    · exact (hu hu').elim
    · rfl
    · exact (hu (out_mem_and_adj hv).1).elim
  have hT_mem_of_two_adj : ∀ {i : Fin k} {z a b : V},
      a ≠ b → (T i).Adj z a → (T i).Adj z b → z ∈ P i := by
    intro i z a b hab hza hzb
    by_contra hz
    have ha := hT_unique_out hz hza
    have hb := hT_unique_out hz hzb
    exact hab (ha.trans hb.symm)
  have hT_tree : ∀ i : Fin k, (T i).IsTree := by
    intro i
    refine ⟨?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hP.nonempty_part i
      refine (connected_iff_exists_forall_reachable (T i)).mpr ⟨x₀, fun v => ?_⟩
      let homS : S i →g T i :=
        { toFun := fun x => x.1
          map_rel' := fun {a b} hab => .inl ⟨a.2, b.2, hab⟩ }
      by_cases hv : v ∈ P i
      · exact ((hStree i).connected ⟨x₀, hx₀⟩ ⟨v, hv⟩).map homS
      · have hv_adj : (T i).Adj (out i v) v := .inr (.inr ⟨hv, rfl⟩)
        have hout_reach : (T i).Reachable x₀ (out i v) :=
          ((hStree i).connected ⟨x₀, hx₀⟩ ⟨out i v, (out_mem_and_adj hv).1⟩).map homS
        exact hout_reach.trans hv_adj.reachable
    · intro u c hc
      have hc_mem : ∀ z ∈ c.support, z ∈ P i := by
        intro z hz
        obtain ⟨a, b, hab, hza, hzb⟩ := exists_two_adj_of_mem_support_isCycle hc hz
        exact hT_mem_of_two_adj hab hza hzb
      let c_ind := c.induce (P i) hc_mem
      have hc_ind : c_ind.IsCycle := by
        rw [← Walk.isCycle_map_iff_of_injective
          (f := (Embedding.induce (G := T i) (P i)).toHom)
          (Embedding.induce (G := T i) (P i)).injective, Walk.map_induce]
        exact hc
      let isoS : (T i).induce (P i) ≃g S i :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by
            rintro ⟨a, ha⟩ ⟨b, hb⟩
            constructor
            · intro hab
              exact .inl ⟨ha, hb, hab⟩
            · rintro (⟨_, _, hab⟩ | ⟨hna, _⟩ | ⟨hnb, _⟩)
              · exact hab
              · exact (hna ha).elim
              · exact (hnb hb).elim }
      exact (hStree i).isAcyclic _ (hc_ind.map (f := isoS.toHom) isoS.injective)
  refine ⟨T, ?_⟩
  rw [areCISTs_iff]
  refine ⟨fun i => ⟨hT_le i, hT_tree i⟩, ?_⟩
  intro u v huv i j hij p q hp hq
  constructor
  · rw [List.disjoint_left]
    intro e hep heq
    induction e using Sym2.ind with
    | _ a b =>
      have hai : (T i).Adj a b := (mem_edgeSet (G := T i)).mp (p.edges_subset_edgeSet hep)
      have haj : (T j).Adj a b := (mem_edgeSet (G := T j)).mp (q.edges_subset_edgeSet heq)
      have hdisj := hP.pairwise_disjoint hij
      rcases hai with ⟨ha, hb, _⟩ | ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · have hanj : a ∉ P j := Set.disjoint_left.mp hdisj ha
        have hbnj : b ∉ P j := Set.disjoint_left.mp hdisj hb
        rcases haj with ⟨ha', _, _⟩ | ⟨_, hbout⟩ | ⟨_, haout⟩
        · exact hanj ha'
        · exact hbnj (hbout ▸ (out_mem_and_adj hanj).1)
        · exact hanj (haout ▸ (out_mem_and_adj hbnj).1)
      · have hbi : out i a ∈ P i := (out_mem_and_adj ha).1
        have hbnj : out i a ∉ P j := Set.disjoint_left.mp hdisj hbi
        rcases haj with ⟨_, hb', _⟩ | ⟨hanj, hbout⟩ | ⟨_, haout⟩
        · exact hbnj hb'
        · exact hbnj (hbout ▸ (out_mem_and_adj hanj).1)
        · exact out_ne2 hij (haout ▸ (out_mem_and_adj hbnj).1) haout.symm
      · have hai' : out i b ∈ P i := (out_mem_and_adj hb).1
        have hanj : out i b ∉ P j := Set.disjoint_left.mp hdisj hai'
        rcases haj with ⟨ha', _, _⟩ | ⟨_, hbout⟩ | ⟨hbnj, haout⟩
        · exact hanj ha'
        · exact out_ne2 hij (hbout ▸ (out_mem_and_adj hanj).1) hbout.symm
        · exact hanj (haout ▸ (out_mem_and_adj hbnj).1)
  · intro w hwp hwq
    by_contra hnot
    push Not at hnot
    obtain ⟨a₁, b₁, hab₁, hwa₁, hwb₁⟩ :=
      exists_two_adj_of_mem_support_ne hp hwp hnot.1 hnot.2
    obtain ⟨a₂, b₂, hab₂, hwa₂, hwb₂⟩ :=
      exists_two_adj_of_mem_support_ne hq hwq hnot.1 hnot.2
    have hwi : w ∈ P i := hT_mem_of_two_adj hab₁ hwa₁ hwb₁
    have hwj : w ∈ P j := hT_mem_of_two_adj hab₂ hwa₂ hwb₂
    exact Set.disjoint_left.mp (hP.pairwise_disjoint hij) hwi hwj

/-- Every connected graph admitting a `k`-CIST-partition (`1 ≤ k`) has `k` completely independent
spanning trees. -/
theorem hasCISTs_of_hasCISTPartition {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hpart : HasCISTPartition G k) :
    HasCISTs G k := by
  rcases Nat.eq_or_lt_of_le hk with rfl | _
  · exact hasCISTs_one_iff_connected.mpr hG
  · rw [hasCISTPartition_def] at hpart
    obtain ⟨P, hP⟩ := hpart
    rw [hasCISTs_def]
    exact areCISTs_of_isCISTPartition hP

/-! ### Necessary condition (`HasCISTs G k → HasCISTPartition G k`) -/

private lemma four_le_card_of_areCISTs {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hn : 2 ≤ Fintype.card V) {T : Fin k → SimpleGraph V} (hT : AreCISTs G T) :
    4 ≤ Fintype.card V := by
  classical
  let n := Fintype.card V
  have htree_cards : ∀ i : Fin k, (T i).edgeFinset.card = n - 1 := by
    intro i
    have hcard := (hT.isTree i).card_edgeFinset
    omega
  have hdisj : Pairwise (Disjoint on fun i : Fin k => (T i).edgeFinset) := by
    intro i j hij
    exact Finset.disjoint_iff_inter_eq_empty.mpr (by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_inter, mem_edgeFinset, mem_edgeFinset] at he
      exact Set.disjoint_left.mp (hT.pairwise_disjoint_edgeSet hij) he.1 he.2)
  have hsub : (Finset.univ : Finset (Fin k)).biUnion (fun i => (T i).edgeFinset) ⊆
      G.edgeFinset := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, _, hei⟩ := he
    rw [mem_edgeFinset] at hei ⊢
    exact edgeSet_mono (hT.le i) hei
  have hsum_le : ∑ i : Fin k, (T i).edgeFinset.card ≤ G.edgeFinset.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
    exact Finset.card_le_card hsub
  have hk_mul_le : k * (n - 1) ≤ G.edgeFinset.card := by
    simpa [htree_cards] using hsum_le
  have hdeg_le : ∀ v : V, G.degree v ≤ n - 1 := fun v =>
    Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have htwo_mul_le : 2 * G.edgeFinset.card ≤ n * (n - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, (n - 1) := Finset.sum_le_sum fun v _ => hdeg_le v
      _ = n * (n - 1) := by simp [n]
  have hmul_le : 2 * k * (n - 1) ≤ n * (n - 1) := by
    calc
      2 * k * (n - 1) = 2 * (k * (n - 1)) := Nat.mul_assoc 2 k (n - 1)
      _ ≤ 2 * G.edgeFinset.card := Nat.mul_le_mul_left 2 hk_mul_le
      _ ≤ n * (n - 1) := htwo_mul_le
  have h2k_le : 2 * k ≤ n := Nat.le_of_mul_le_mul_right hmul_le (by omega)
  dsimp only [n] at h2k_le
  omega

private noncomputable def treeFirstStep {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hH : H.IsTree) (v x : V) : V :=
  if _ : x = v then v else (hH.existsUnique_path v x).choose.snd

private lemma treeFirstStep_eq_snd_of_isPath {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hH : H.IsTree) {v x : V} (hx : x ≠ v) {p : H.Walk v x} (hp : p.IsPath) :
    p.snd = treeFirstStep hH v x := by
  dsimp only [treeFirstStep]
  split_ifs with h
  · exact (hx h).elim
  · have heq : p = (hH.existsUnique_path v x).choose :=
      (hH.existsUnique_path v x).unique hp (hH.existsUnique_path v x).choose_spec.1
    rw [heq]

private lemma treeFirstStep_of_adj {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hH : H.IsTree) {v w : V} (hadj : H.Adj v w) : treeFirstStep hH v w = w := by
  have hw : w ≠ v := hadj.ne.symm
  simpa using (treeFirstStep_eq_snd_of_isPath hH hw hadj.isPath_toWalk).symm

private lemma exists_shared_path_through_of_treeFirstStep_ne {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} (hH : H.IsTree) {v a b : V} (ha : a ≠ v) (hb : b ≠ v)
    (hne : treeFirstStep hH v a ≠ treeFirstStep hH v b) :
    a ≠ b ∧ ∃ q : H.Walk a b, q.IsPath ∧ v ∈ q.support := by
  obtain ⟨pa, hpa, _⟩ := hH.existsUnique_path v a
  obtain ⟨pb, hpb, _⟩ := hH.existsUnique_path v b
  have hsa : pa.snd = treeFirstStep hH v a := treeFirstStep_eq_snd_of_isPath hH ha hpa
  have hsb : pb.snd = treeFirstStep hH v b := treeFirstStep_eq_snd_of_isPath hH hb hpb
  have hdisj : pa.reverse.support.Disjoint pb.support.tail := by
    rw [List.disjoint_left]
    intro z hza hzb
    rw [Walk.support_reverse, List.mem_reverse] at hza
    have hz_pb : z ∈ pb.support := List.mem_of_mem_tail hzb
    have hzv : z ≠ v := by
      rintro rfl
      have hnd := hpb.support_nodup
      rw [← pb.cons_tail_support] at hnd
      exact (List.nodup_cons.mp hnd).1 hzb
    have htake : pa.takeUntil z hza = pb.takeUntil z hz_pb := by
      have hp1 : (pa.takeUntil z hza).IsPath := hpa.takeUntil hza
      have hp2 : (pb.takeUntil z hz_pb).IsPath := hpb.takeUntil hz_pb
      exact Subtype.ext_iff.mp (hH.isAcyclic.subsingleton_path v z |>.elim ⟨_, hp1⟩ ⟨_, hp2⟩)
    have hsnd : (pa.takeUntil z hza).snd = (pb.takeUntil z hz_pb).snd :=
      congrArg Walk.snd htake
    rw [Walk.snd_takeUntil hzv, Walk.snd_takeUntil hzv, hsa, hsb] at hsnd
    exact hne hsnd
  have hq : (pa.reverse.append pb).IsPath :=
    (Walk.isPath_append pa.reverse pb).mpr ⟨hpa.reverse, hpb.tail, hdisj⟩
  have hvq : v ∈ (pa.reverse.append pb).support :=
    (Walk.mem_support_append_iff pa.reverse pb).mpr (.inr pb.start_mem_support)
  refine ⟨?_, pa.reverse.append pb, hq, hvq⟩
  rintro rfl
  have hnil : (pa.reverse.append pb).Nil := Walk.isPath_iff_nil.mp hq
  rw [Walk.nil_iff_support_eq.mp hnil, List.mem_singleton] at hvq
  exact ha hvq.symm

private lemma disjoint_internalVerts_of_areCISTs {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hn : 2 ≤ Fintype.card V) {T : Fin k → SimpleGraph V}
    [∀ i, DecidableRel (T i).Adj] (hT : AreCISTs G T) :
    Pairwise (Disjoint on fun i : Fin k => {v : V | 2 ≤ (T i).degree v}) := by
  classical
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro v hvi hvj
  have hti := hT.isTree i
  have htj := hT.isTree j
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := exists_ne v
  have hci : 1 < ((T i).neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hvi
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := Finset.exists_mem_ne hci (treeFirstStep hti v a)
  rw [mem_neighborFinset] at hx₁_mem
  have hx₁v : x₁ ≠ v := hx₁_mem.ne.symm
  have hx₁_step : treeFirstStep hti v x₁ ≠ treeFirstStep hti v a := by
    rwa [treeFirstStep_of_adj hti hx₁_mem]
  have contra_pair : ∀ {u w : V}, u ≠ v → w ≠ v →
      treeFirstStep hti v u ≠ treeFirstStep hti v w →
      treeFirstStep htj v u ≠ treeFirstStep htj v w → False := by
    intro u w huv hwv hfi hfj
    obtain ⟨huw, p, hp, hvp⟩ := exists_shared_path_through_of_treeFirstStep_ne hti huv hwv hfi
    obtain ⟨_, q, hq, hvq⟩ := exists_shared_path_through_of_treeFirstStep_ne htj huv hwv hfj
    have hdisj := (areCISTs_iff.mp hT).2 huw hij p q hp hq |>.2 v hvp hvq
    rcases hdisj with rfl | rfl
    · exact huv rfl
    · exact hwv rfl
  by_cases hja : treeFirstStep htj v x₁ ≠ treeFirstStep htj v a
  · exact contra_pair hx₁v ha hx₁_step hja
  · push Not at hja
    have hcj : 1 < ((T j).neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hvj
    obtain ⟨y₁, hy₁_mem, hy₁_ne⟩ := Finset.exists_mem_ne hcj (treeFirstStep htj v a)
    rw [mem_neighborFinset] at hy₁_mem
    have hy₁v : y₁ ≠ v := hy₁_mem.ne.symm
    have hy₁_stepj_a : treeFirstStep htj v y₁ ≠ treeFirstStep htj v a := by
      rwa [treeFirstStep_of_adj htj hy₁_mem]
    have hy₁_stepj_x₁ : treeFirstStep htj v y₁ ≠ treeFirstStep htj v x₁ :=
      hja ▸ hy₁_stepj_a
    by_cases hia : treeFirstStep hti v y₁ ≠ treeFirstStep hti v a
    · exact contra_pair hy₁v ha hia hy₁_stepj_a
    · push Not at hia
      have hix₁ : treeFirstStep hti v y₁ ≠ treeFirstStep hti v x₁ := by
        rw [hia]
        exact hx₁_step.symm
      exact contra_pair hy₁v hx₁v hix₁ hy₁_stepj_x₁

private lemma nonempty_internalVerts_of_isTree {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hn : 3 ≤ Fintype.card V) (hH : H.IsTree) :
    {v : V | 2 ≤ H.degree v}.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hle1 : ∀ v : V, H.degree v ≤ 1 := by
    intro v
    have hv : v ∉ ({v : V | 2 ≤ H.degree v} : Set V) := by
      rw [hne]
      exact Set.notMem_empty v
    simp only [Set.mem_ofPred, not_le] at hv
    omega
  have hsum : ∑ v : V, H.degree v ≤ Fintype.card V := by
    calc
      ∑ v : V, H.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => hle1 v
      _ = Fintype.card V := by simp
  have he := hH.card_edgeFinset
  have hs := H.sum_degrees_eq_twice_card_edges
  omega

private lemma connected_induce_internalVerts_of_isTree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hn : 3 ≤ Fintype.card V) (hH : H.IsTree) :
    (H.induce {v : V | 2 ≤ H.degree v}).Connected := by
  obtain ⟨v₀, hv₀⟩ := nonempty_internalVerts_of_isTree hn hH
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v₀, hv₀⟩, fun ⟨v, hv⟩ => ?_⟩
  obtain ⟨p, hp⟩ := hH.connected.exists_isPath v₀ v
  have hsupp : ∀ z ∈ p.support, z ∈ ({w : V | 2 ≤ H.degree w} : Set V) := by
    intro z hz
    by_cases hzv₀ : z = v₀
    · exact hzv₀ ▸ hv₀
    · by_cases hzv : z = v
      · exact hzv ▸ hv
      · exact two_le_degree_of_mem_support_ne hp hz hzv₀ hzv
  exact (p.induce {w : V | 2 ≤ H.degree w} hsupp).reachable

private lemma exists_unique_adj_internalVerts_of_not_mem {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hn : 3 ≤ Fintype.card V) (hH : H.IsTree)
    {v : V} (hv : ¬ 2 ≤ H.degree v) :
    ∃ w : V, 2 ≤ H.degree w ∧ H.Adj v w := by
  classical
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 1 ≤ H.degree v := hH.connected.preconnected.degree_pos_of_nontrivial v
  have hdeg1 : H.degree v = 1 := by omega
  obtain ⟨w, hvw, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
  refine ⟨w, ?_, hvw⟩
  have hex_z : ∃ z : V, z ≠ v ∧ z ≠ w := by
    have hlt : ({v, w} : Finset V).card < (Finset.univ : Finset V).card := by
      have hle : ({v, w} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]
      omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨z, hz.1, hz.2⟩
  obtain ⟨z, hzv, hzw⟩ := hex_z
  obtain ⟨p, hp⟩ := hH.connected.exists_isPath v z
  have hnil : ¬ p.Nil := fun h => hzv h.eq.symm
  have hp_snd : p.snd = w := hw_uniq p.snd (p.adj_snd hnil)
  cases p with
  | nil => exact (hzv rfl).elim
  | @cons _ u _ hadj q =>
    have huw : u = w := by simpa using hp_snd
    subst u
    have hq_path : q.IsPath := (Walk.cons_isPath_iff hadj q).mp hp |>.1
    have hv_not : v ∉ q.support := (Walk.cons_isPath_iff hadj q).mp hp |>.2
    have hq_nil : ¬ q.Nil := fun h => hzw h.eq.symm
    have hq_snd_mem : q.snd ∈ q.support := Walk.getVert_mem_support q 1
    have hne_vsnd : v ≠ q.snd := fun h => hv_not (h ▸ hq_snd_mem)
    have hsub : ({v, q.snd} : Finset V) ⊆ H.neighborFinset w := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx_eq | hx_eq
      · rw [hx_eq]
        exact (mem_neighborFinset H w v).mpr hvw.symm
      · rw [hx_eq]
        exact (mem_neighborFinset H w q.snd).mpr (q.adj_snd hq_nil)
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_pair hne_vsnd]
    exact Finset.card_le_card hsub

private def iterWalk {W : Type*} {B : SimpleGraph W} (step : W → W)
    (hadj : ∀ z, B.Adj z (step z)) (x : W) : (n : ℕ) → B.Walk x (step^[n] x)
  | 0 => Walk.nil
  | n + 1 =>
    Walk.cons (hadj x) ((iterWalk step hadj (step x) n).copy rfl
      (Function.iterate_succ_apply step n x).symm)

private lemma iterWalk_getVert {W : Type*} {B : SimpleGraph W} (step : W → W)
    (hadj : ∀ z, B.Adj z (step z)) (x : W) :
    ∀ (n i : ℕ), i ≤ n → (iterWalk step hadj x n).getVert i = step^[i] x
  | 0, 0, _ => rfl
  | n + 1, 0, _ => rfl
  | n + 1, i + 1, hi => by
    simp only [iterWalk, Walk.getVert_cons_succ, Walk.getVert_copy]
    rw [iterWalk_getVert step hadj (step x) n i (Nat.le_of_succ_le_succ hi)]
    exact (Function.iterate_succ_apply step i x).symm

private lemma iterWalk_length {W : Type*} {B : SimpleGraph W} (step : W → W)
    (hadj : ∀ z, B.Adj z (step z)) (x : W) :
    ∀ n : ℕ, (iterWalk step hadj x n).length = n
  | 0 => rfl
  | n + 1 => by
    simp [iterWalk, iterWalk_length step hadj (step x) n]

private lemma exists_reachable_isCycle_of_step {W : Type*} [Finite W] {B : SimpleGraph W}
    (step : W → W) (hadj : ∀ z, B.Adj z (step z)) (hne2 : ∀ z, step (step z) ≠ z)
    (x : W) : ∃ (u : W) (c : B.Walk u u), B.Reachable x u ∧ c.IsCycle := by
  classical
  have := Fintype.ofFinite W
  have hex_rep : ∃ m₂ : ℕ, ∃ m₁ < m₂, step^[m₁] x = step^[m₂] x := by
    have hlt : Fintype.card W < Fintype.card (Fin (Fintype.card W + 1)) := by simp
    obtain ⟨a, b, hab, hfab⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card W + 1) => step^[i.1] x) hlt
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hab) with h | h
    · exact ⟨b.1, a.1, h, hfab⟩
    · exact ⟨a.1, b.1, h, hfab.symm⟩
  let m₂ := Nat.find hex_rep
  obtain ⟨m₁, hm₁₂, heq_rep⟩ := Nat.find_spec hex_rep
  let L := m₂ - m₁
  let u := step^[m₁] x
  have huL : step^[L] u = u := by
    dsimp [u, L]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm₁₂.le]
    exact heq_rep.symm
  have hL_ne0 : L ≠ 0 := by omega
  have hL_ne1 : L ≠ 1 := by
    intro h1
    have hstep : step u = u := by simpa [h1] using huL
    exact B.loopless.irrefl u (by simpa [hstep] using hadj u)
  have hL_ne2 : L ≠ 2 := by
    intro h2
    have hstep2 : step (step u) = u := by simpa [h2, Function.iterate_succ_apply'] using huL
    exact hne2 u hstep2
  have h3L : 3 ≤ L := by omega
  let c : B.Walk u u := (iterWalk step hadj u L).copy rfl huL
  have hc_len : c.length = L := by
    simpa [c] using iterWalk_length step hadj u L
  have hc_tail_len : c.tail.length = L - 1 := by
    have hc_nil : ¬ c.Nil := by
      rw [Walk.not_nil_iff_lt_length, hc_len]
      omega
    have := c.length_tail_add_one hc_nil
    omega
  have hc_tail_path : c.tail.IsPath := by
    have hlt_contra : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ L - 1 →
        c.tail.getVert t₁ = c.tail.getVert t₂ → False := by
      intro t₁ t₂ ht₁₂ ht₂ hvt
      have hc_get : ∀ t, t ≤ L - 1 → c.tail.getVert t = step^[m₁ + 1 + t] x := by
        intro t ht
        rw [Walk.getVert_tail, Walk.getVert_copy,
          iterWalk_getVert step hadj u L (t + 1) (by omega)]
        dsimp [u]
        rw [← Function.iterate_succ_apply step t (step^[m₁] x), ← Function.iterate_add_apply]
        congr 1
        omega
      rw [hc_get t₁ (by omega), hc_get t₂ ht₂] at hvt
      let r₁ := m₁ + 1 + t₁
      let r₂ := m₁ + 1 + t₂
      rcases lt_or_eq_of_le (by omega : r₂ ≤ m₂) with hr₂_lt | hr₂_eq
      · exact Nat.find_min hex_rep hr₂_lt ⟨r₁, by omega, hvt⟩
      · have hr₁_lt : r₁ < m₂ := by omega
        have hr₂_eq' : r₂ = Nat.find hex_rep := hr₂_eq
        have hm_eq : step^[m₁] x = step^[r₁] x := by rw [heq_rep, ← hr₂_eq', ← hvt]
        exact Nat.find_min hex_rep hr₁_lt ⟨m₁, by omega, hm_eq⟩
    rw [← Walk.IsPath.getVert_injOn_iff]
    intro t₁ ht₁ t₂ ht₂ hvt
    simp only [Set.mem_ofPred_eq, hc_tail_len] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact (hlt_contra t₁ t₂ h ht₂ hvt).elim
    · rfl
    · exact (hlt_contra t₂ t₁ h ht₁ hvt.symm).elim
  have hc_cyc : c.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hc_tail_path, by omega⟩
  exact ⟨u, c, (iterWalk step hadj x m₁).reachable, hc_cyc⟩

/-- Every finite connected graph having `k` completely independent spanning trees (with `k = 1` or
`|V| ≥ 2`) admits a `k`-CIST-partition. -/
theorem hasCISTPartition_of_hasCISTs {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hcard : k = 1 ∨ 2 ≤ Fintype.card V)
    (hcist : HasCISTs G k) :
    HasCISTPartition G k := by
  classical
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · exact hasCISTPartition_one_iff_connected.mpr hG
  · have hn2 : 2 ≤ Fintype.card V := hcard.resolve_left (by omega)
    rw [hasCISTs_def] at hcist
    obtain ⟨T, hT⟩ := hcist
    have hn4 : 4 ≤ Fintype.card V := four_le_card_of_areCISTs hk2 hn2 hT
    have hn3 : 3 ≤ Fintype.card V := by omega
    let I : Fin k → Set V := fun i => {v : V | 2 ≤ (T i).degree v}
    have hI_disj : Pairwise (Disjoint on I) := disjoint_internalVerts_of_areCISTs hn2 hT
    have hI_conn : ∀ i : Fin k, (G.induce (I i)).Connected := fun i =>
      (connected_induce_internalVerts_of_isTree hn3 (hT.isTree i)).mono
        (comap_monotone _ (hT.le i))
    have hI_ne : ∀ i : Fin k, (I i).Nonempty :=
      fun i => nonempty_internalVerts_of_isTree hn3 (hT.isTree i)
    let R : Set V := (⋃ i : Fin k, I i)ᶜ
    let i₀ : Fin k := ⟨0, by omega⟩
    let P : Fin k → Set V := fun i => if i = i₀ then I i₀ ∪ R else I i
    have hP_part : IsVertexPartition P := by
      rw [isVertexPartition_def]
      refine ⟨fun i j hij => ?_, ?_⟩
      · dsimp only [Function.onFun, P]
        split_ifs with hi hj hj'
        · exact (hij (hi.trans hj.symm)).elim
        · rw [Set.disjoint_union_left]
          refine ⟨hi ▸ hI_disj hij, Set.disjoint_left.mpr fun v hvR hvIj => ?_⟩
          exact hvR (Set.mem_iUnion.mpr ⟨j, hvIj⟩)
        · rw [Set.disjoint_union_right]
          refine ⟨hj' ▸ hI_disj hij, Set.disjoint_left.mpr fun v hvIi hvR => ?_⟩
          exact hvR (Set.mem_iUnion.mpr ⟨i, hvIi⟩)
        · exact hI_disj hij
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hv : v ∈ ⋃ i : Fin k, I i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
          refine ⟨i, ?_⟩
          dsimp [P]
          split_ifs with h
          · exact .inl (h ▸ hi)
          · exact hi
        · refine ⟨i₀, ?_⟩
          dsimp only [P]
          split_ifs with h
          · exact .inr hv
          · exact (h rfl).elim
    have hnb : ∀ (i : Fin k) {v : V}, v ∉ I i → ∃ w : V, w ∈ I i ∧ (T i).Adj v w :=
      fun i {v} hv => exists_unique_adj_internalVerts_of_not_mem hn3 (hT.isTree i) hv
    have hP_conn : ∀ i : Fin k, (G.induce (P i)).Connected := by
      intro i
      dsimp only [P]
      by_cases hi : i = i₀
      · subst hi
        split_ifs with h
        · obtain ⟨u₀, hu₀⟩ := hI_ne i₀
          refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u₀, .inl hu₀⟩, fun ⟨v, hv⟩ => ?_⟩
          let homI : G.induce (I i₀) →g G.induce (I i₀ ∪ R) :=
            { toFun := fun x => ⟨x.1, .inl x.2⟩
              map_rel' := id }
          rcases hv with hvI | hvR
          · exact ((hI_conn i₀) ⟨u₀, hu₀⟩ ⟨v, hvI⟩).map homI
          · have hv_not : v ∉ I i₀ := fun h => hvR (Set.mem_iUnion.mpr ⟨i₀, h⟩)
            obtain ⟨w, hwI, hvw⟩ := hnb i₀ hv_not
            have hreach_w : (G.induce (I i₀ ∪ R)).Reachable ⟨u₀, .inl hu₀⟩ ⟨w, .inl hwI⟩ :=
              ((hI_conn i₀) ⟨u₀, hu₀⟩ ⟨w, hwI⟩).map homI
            have hvw_ind : (G.induce (I i₀ ∪ R)).Adj ⟨w, .inl hwI⟩ ⟨v, .inr hvR⟩ :=
              (hT.le i₀ hvw).symm
            exact hreach_w.trans hvw_ind.reachable
        · exact (h rfl).elim
      · have hP_eq : (if i = i₀ then I i₀ ∪ R else I i) = I i := by split_ifs; rfl
        rw [hP_eq]
        exact hI_conn i
    have hP_not_tree : ∀ ⦃i j : Fin k⦄, i ≠ j →
        ∀ C : (bipartiteCutGraph G (P i) (P j)).ConnectedComponent,
          ¬ C.toSimpleGraph.IsTree := by
      intro i j hij
      rw [forall_connectedComponent_not_isTree_iff_forall_reachable_cycle]
      have not_mem_I_of_mem_P : ∀ {a b : Fin k}, a ≠ b → ∀ {x : V}, x ∈ P a → x ∉ I b := by
        intro a b hab x hxa
        dsimp [P] at hxa
        split_ifs at hxa with ha
        · subst ha
          rcases hxa with hI | hR
          · exact Set.disjoint_left.mp (hI_disj hab) hI
          · exact fun hIb => hR (Set.mem_iUnion.mpr ⟨b, hIb⟩)
        · exact Set.disjoint_left.mp (hI_disj hab) hxa
      have hI_sub_P : ∀ (a : Fin k), I a ⊆ P a := by
        intro a x hx
        dsimp [P]
        split_ifs with ha
        · exact .inl (ha ▸ hx)
        · exact hx
      let B := bipartiteCutGraph G (P i) (P j)
      let step : ↥(P i ∪ P j) → ↥(P i ∪ P j) := fun z =>
        if hzi : z.1 ∈ P i then
          let w := (hnb j (not_mem_I_of_mem_P hij hzi)).choose
          ⟨w, .inr (hI_sub_P j (hnb j (not_mem_I_of_mem_P hij hzi)).choose_spec.1)⟩
        else
          let hzj : z.1 ∈ P j := z.2.resolve_left hzi
          let w := (hnb i (not_mem_I_of_mem_P hij.symm hzj)).choose
          ⟨w, .inl (hI_sub_P i (hnb i (not_mem_I_of_mem_P hij.symm hzj)).choose_spec.1)⟩
      have hstep_adj : ∀ z, B.Adj z (step z) := by
        intro z
        rw [bipartiteCutGraph_adj]
        dsimp [step]
        split_ifs with hzi
        · have hspec := (hnb j (not_mem_I_of_mem_P hij hzi)).choose_spec
          exact ⟨hT.le j hspec.2, .inl ⟨hzi, hI_sub_P j hspec.1⟩⟩
        · have hzj : z.1 ∈ P j := z.2.resolve_left hzi
          have hspec := (hnb i (not_mem_I_of_mem_P hij.symm hzj)).choose_spec
          exact ⟨hT.le i hspec.2, .inr ⟨hzj, hI_sub_P i hspec.1⟩⟩
      have hstep_pi : ∀ {z : ↥(P i ∪ P j)}, z.1 ∈ P i →
          (step z).1 ∈ P j ∧ (T j).Adj z.1 (step z).1 := by
        intro z hzi
        dsimp only [step]
        split_ifs
        have hspec := (hnb j (not_mem_I_of_mem_P hij hzi)).choose_spec
        exact ⟨hI_sub_P j hspec.1, hspec.2⟩
      have hstep_pj : ∀ {z : ↥(P i ∪ P j)}, z.1 ∈ P j →
          (step z).1 ∈ P i ∧ (T i).Adj z.1 (step z).1 := by
        intro z hzj
        dsimp only [step]
        split_ifs with h
        · exact (Set.disjoint_left.mp (hP_part.1 hij) h hzj).elim
        · have hspec := (hnb i (not_mem_I_of_mem_P hij.symm (z.2.resolve_left h))).choose_spec
          exact ⟨hI_sub_P i hspec.1, hspec.2⟩
      have hstep_ne2 : ∀ z, step (step z) ≠ z := by
        intro z heq
        have hdisj_edge := hT.pairwise_disjoint_edgeSet hij
        by_cases hzi : z.1 ∈ P i
        · obtain ⟨hyj, hadj_j⟩ := hstep_pi hzi
          obtain ⟨_, hadj_i⟩ := hstep_pj hyj
          have hadj_i' : (T i).Adj z.1 (step z).1 := by
            have hz_eq : (step (step z)).1 = z.1 := congrArg Subtype.val heq
            exact (hz_eq ▸ hadj_i).symm
          have hei : s(z.1, (step z).1) ∈ (T i).edgeSet := by simpa using hadj_i'
          have hej : s(z.1, (step z).1) ∈ (T j).edgeSet := by simpa using hadj_j
          exact Set.disjoint_left.mp hdisj_edge hei hej
        · have hzj : z.1 ∈ P j := z.2.resolve_left hzi
          obtain ⟨hyi, hadj_i⟩ := hstep_pj hzj
          obtain ⟨_, hadj_j⟩ := hstep_pi hyi
          have hadj_j' : (T j).Adj z.1 (step z).1 := by
            have hz_eq : (step (step z)).1 = z.1 := congrArg Subtype.val heq
            exact (hz_eq ▸ hadj_j).symm
          have hei : s(z.1, (step z).1) ∈ (T i).edgeSet := by simpa using hadj_i
          have hej : s(z.1, (step z).1) ∈ (T j).edgeSet := by simpa using hadj_j'
          exact Set.disjoint_left.mp hdisj_edge hei hej
      exact exists_reachable_isCycle_of_step step hstep_adj hstep_ne2
    rw [hasCISTPartition_def]
    refine ⟨P, ?_⟩
    rw [isCISTPartition_def]
    exact ⟨hP_part, hP_conn, hP_not_tree⟩

/-- Araki's characterization of completely independent spanning trees: a finite connected graph
(with `k = 1` or `2 ≤ Fintype.card V`) has `k` completely independent spanning trees if and only
if it admits a `k`-CIST-partition. -/
theorem hasCISTs_iff_hasCISTPartition {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hcard : k = 1 ∨ 2 ≤ Fintype.card V) :
    HasCISTs G k ↔ HasCISTPartition G k :=
  ⟨hasCISTPartition_of_hasCISTs hG hk hcard, hasCISTs_of_hasCISTPartition hG hk⟩

/-- Two-tree form of Araki's characterization: a finite connected graph on at least `2` vertices
has `2` completely independent spanning trees if and only if it admits a `2`-CIST-partition. -/
theorem hasCISTs_iff_hasCISTPartition_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    HasCISTs G 2 ↔ HasCISTPartition G 2 :=
  hasCISTs_iff_hasCISTPartition hG (by decide) (.inr hcard)

/-! ### Complete-graph CISTs and the one-vertex degenerate case -/

/-- Every complete graph on at least `4` vertices has two completely independent spanning trees. -/
theorem hasCISTs_top_two {V : Type*} [Fintype V] (hn : 4 ≤ Fintype.card V) :
    HasCISTs (⊤ : SimpleGraph V) 2 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact hasCISTs_of_hasCISTPartition connected_top (by decide) (hasCISTPartition_top_two hn)

/-- On a one-vertex graph `⊥ : SimpleGraph Unit`, any `k`-tuple of copies of `⊥` vacuously
satisfies `AreCISTs`. -/
theorem hasCISTs_bot_unit (k : ℕ) : HasCISTs (⊥ : SimpleGraph Unit) k := by
  rw [hasCISTs_def]
  refine ⟨fun _ => ⊥, ?_⟩
  rw [areCISTs_iff]
  refine ⟨fun _ => ⟨le_rfl, IsTree.of_subsingleton⟩, fun u v huv => ?_⟩
  exact (huv (Subsingleton.elim u v)).elim

/-- A one-vertex graph admits no `k`-CIST-partition whenever `2 ≤ k`, showing that the nontriviality
condition `2 ≤ Fintype.card V` is required for the forward direction of Araki's equivalence when
`2 ≤ k`. -/
theorem not_hasCISTPartition_bot_unit {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasCISTPartition (⊥ : SimpleGraph Unit) k := by
  rw [hasCISTPartition_def]
  rintro ⟨P, hP⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  obtain ⟨u₀, hu₀⟩ := hP.nonempty_part i₀
  obtain ⟨u₁, hu₁⟩ := hP.nonempty_part i₁
  rw [Subsingleton.elim u₁ u₀] at hu₁
  exact Set.disjoint_left.mp (hP.pairwise_disjoint hne) hu₀ hu₁

end Papers.arxiv_2502_11522
