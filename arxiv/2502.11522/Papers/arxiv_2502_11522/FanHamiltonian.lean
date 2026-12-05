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

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.Linarith

/-!
# Fan's Degree Condition for Hamiltonian Cycles

This module proves Fan's theorem for Hamiltonian cycles in Lean with standard axioms: every
`2`-vertex-connected finite simple graph `G` of order `n ≥ 3` in which every pair of vertices at
graph distance `2` contains a vertex of degree at least `n / 2` has a Hamiltonian cycle.

## Proof architecture

Partition the vertex set `V` into the *heavy* set `H = {v | n ≤ 2 * G.degree v}` and the *light*
set `L = {v | 2 * G.degree v < n}`:

1. If `L` is empty, every vertex satisfies `n ≤ 2 * G.degree v`, and Dirac's theorem yields
   Hamiltonicity directly.
2. Under Fan's distance-`2` condition, two distinct non-adjacent light vertices cannot share any
   common neighbor in `V`. Consequently, `L` decomposes into pairwise vertex-disjoint cliques of
   `G` that have no edges to one another and whose neighborhoods in `H` are pairwise disjoint.
3. Using `2`-vertex-connectivity of `G`, one shows `2 ≤ #H`, each light clique `K` has at least two
   heavy neighbors, and `G` contains a path with distinct endpoints in `N_H(K)` whose internal
   vertices traverse `K` bijectively.
4. Passing to the Bondy–Chvátal closure `C = bondyChvatalClosure G`, the heavy set `H` becomes a
   clique in `C`. Stitching the pairwise vertex-disjoint heavy-bounded clique traversals together
   with any remaining vertices of `H` along `H`-clique edges produces a Hamiltonian cycle in `C`,
   and Hamiltonicity invariance of the Bondy–Chvátal closure transfers the cycle back to `G`.

We also construct explicit six-vertex witnesses demonstrating non-vacuity outside the Dirac and Ore
regimes as well as sharpness of the `2`-vertex-connectivity hypothesis.

## Main declarations

* `Papers.arxiv_2502_11522.isHamiltonian_of_fan_nat`: natural-number form of Fan's Hamiltonian
  cycle theorem (`Fintype.card V ≤ 2 * max (G.degree u) (G.degree v)` at distance `2`).
* `Papers.arxiv_2502_11522.isHamiltonian_of_fan`: real-division form of Fan's Hamiltonian cycle
  theorem (`(Fintype.card V : ℝ) / 2 ≤ (max (G.degree u) (G.degree v) : ℝ)` at distance `2`).
* `Papers.arxiv_2502_11522.fanSixWitnessGraph`,
  `Papers.arxiv_2502_11522.isHamiltonian_fanSixWitnessGraph`,
  `Papers.arxiv_2502_11522.not_ore_fanSixWitnessGraph`: six-vertex `2`-connected graph with
  nonempty light vertices satisfying Fan's condition while violating Dirac's and Ore's conditions.
* `Papers.arxiv_2502_11522.fanCutSharpnessGraph`,
  `Papers.arxiv_2502_11522.not_isHamiltonian_fanCutSharpnessGraph`: connected six-vertex graph
  with a cut vertex satisfying Fan's distance-`2` degree bound that is not Hamiltonian.

## Source correspondence

* Theorem 1.6 (`\label{th6}`, citing G. Fan, 1984) of Jie Ma and Junqing Cai, *Fan's condition
  for completely independent spanning trees*, `arXiv:2502.11522v1`:
  `Papers.arxiv_2502_11522.isHamiltonian_of_fan`,
  `Papers.arxiv_2502_11522.isHamiltonian_of_fan_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_11522

open Finset

/-! ### Walk and Heavy-Bounded Segment Assembly -/

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u v : V) (mid : List V), List.IsChain G.Adj (u :: (mid ++ [v])) → G.Walk u v
  | _, _, [], h =>
    SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1 SimpleGraph.Walk.nil
  | _, v, w :: ws, h =>
    SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain w v ws (List.isChain_cons_cons.mp h).2)

private lemma support_walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u v : V) (mid : List V) (h : List.IsChain G.Adj (u :: (mid ++ [v]))),
      (walkOfChain u v mid h).support = u :: (mid ++ [v])
  | _, _, [], _ => rfl
  | _, v, w :: ws, _ => by
    simp only [walkOfChain, SimpleGraph.Walk.support_cons, List.cons_append]
    rw [support_walkOfChain w v ws]

private lemma isChain_of_nodup_clique {V : Type*} {R : V → V → Prop} {l : List V}
    (hnd : l.Nodup) (hcl : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y) : List.IsChain R l := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · exact .singleton a
    · rw [List.nodup_cons] at hnd
      refine List.isChain_cons_cons.mpr ⟨hcl a List.mem_cons_self b (by simp)
        (fun h ↦ hnd.1 (h ▸ List.mem_cons_self)),
        ih hnd.2 fun x hx y hy hne ↦ hcl x (List.mem_cons_of_mem a hx)
          y (List.mem_cons_of_mem a hy) hne⟩

private lemma isHamiltonian_of_hamiltonian_walk_adj {V : Type*} [Fintype V] [DecidableEq V]
    {C : SimpleGraph V} {u v : V} (hn : 3 ≤ Fintype.card V)
    (p : C.Walk v u) (hp : p.IsHamiltonian) (hadj : C.Adj u v) : C.IsHamiltonian := by
  have hp_path : p.IsPath := hp.isPath
  have hp_len : p.length = Fintype.card V - 1 := hp.length_eq
  cases p with
  | nil => simp at hp_len; omega
  | @cons _ w _ hvw q =>
    have ⟨hq_path, hv_notMem⟩ := (SimpleGraph.Walk.cons_isPath_iff hvw q).mp hp_path
    have hq_len : 1 ≤ q.length := by simp at hp_len; omega
    have hwu : w ≠ u := by
      rintro rfl
      exact absurd (hq_path.nil_iff_eq.mpr rfl).length_eq_zero (by omega)
    have hnot_edge : s(u, v) ∉ (SimpleGraph.Walk.cons hvw q).edges := by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      rintro (heq | hmem)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact C.irrefl hadj
        · exact hwu rfl
      · exact hv_notMem (q.snd_mem_support_of_mem_edges hmem)
    have hcyc : (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hvw q)).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff _ hadj).mpr ⟨hp_path, hnot_edge⟩
    have hcyc_len :
        (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hvw q)).length = Fintype.card V := by
      rw [SimpleGraph.Walk.length_cons, hp_len]; omega
    exact (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨hcyc, hcyc_len⟩).isHamiltonian

private structure HeavyPathSeg {V : Type*} (C : SimpleGraph V) (H : Finset V) where
  startVert : V
  endVert : V
  mid : List V
  start_mem : startVert ∈ H
  end_mem : endVert ∈ H
  nodup : (startVert :: (mid ++ [endVert])).Nodup
  chain : List.IsChain C.Adj (startVert :: (mid ++ [endVert]))

private def HeavyPathSeg.verts {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (s : HeavyPathSeg C H) : List V :=
  s.startVert :: (s.mid ++ [s.endVert])

private lemma HeavyPathSeg.startVert_mem_verts {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (s : HeavyPathSeg C H) : s.startVert ∈ s.verts :=
  List.mem_cons_self

private lemma HeavyPathSeg.endVert_mem_verts {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (s : HeavyPathSeg C H) : s.endVert ∈ s.verts :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))

private lemma HeavyPathSeg.endVert_ne_startVert {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (s : HeavyPathSeg C H) : s.endVert ≠ s.startVert := fun h ↦
  (List.nodup_cons.mp s.nodup).1 (h ▸ List.mem_append_right _ (List.mem_singleton_self _))

private lemma HeavyPathSeg.verts_getLast? {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (s : HeavyPathSeg C H) : s.verts.getLast? = some s.endVert := by
  have heq : s.verts = (s.startVert :: s.mid) ++ [s.endVert] := by simp [verts]
  rw [heq, List.getLast?_concat]

private def HeavyPathSeg.append {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (hclH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → C.Adj x y)
    (s₁ s₂ : HeavyPathSeg C H) (hdisj : List.Disjoint s₁.verts s₂.verts) :
    { s : HeavyPathSeg C H // s.verts = s₁.verts ++ s₂.verts } := by
  let mid' : List V := s₁.mid ++ (s₁.endVert :: s₂.startVert :: s₂.mid)
  have heq : s₁.startVert :: (mid' ++ [s₂.endVert]) = s₁.verts ++ s₂.verts := by
    simp [verts, mid', List.append_assoc]
  refine ⟨⟨s₁.startVert, s₂.endVert, mid', s₁.start_mem, s₂.end_mem, ?_, ?_⟩, heq⟩
  · rw [heq]
    exact List.nodup_append'.mpr ⟨s₁.nodup, s₂.nodup, hdisj⟩
  · rw [heq]
    refine s₁.chain.append s₂.chain fun x hx y hy ↦ ?_
    change x ∈ s₁.verts.getLast? at hx
    rw [s₁.verts_getLast?, Option.mem_some_iff] at hx; subst hx
    change y ∈ s₂.verts.head? at hy
    rw [verts, List.head?_cons, Option.mem_some_iff] at hy; subst hy
    exact hclH _ s₁.end_mem _ s₂.start_mem fun h ↦
      hdisj s₁.endVert_mem_verts (h ▸ s₂.startVert_mem_verts)

private def HeavyPathSeg.concatList {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (hclH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → C.Adj x y) :
    ∀ (s : HeavyPathSeg C H) (ss : List (HeavyPathSeg C H)),
      (ss.Pairwise fun a b ↦ List.Disjoint a.verts b.verts) →
      (∀ t ∈ ss, List.Disjoint s.verts t.verts) →
      { s' : HeavyPathSeg C H // s'.verts = s.verts ++ (ss.map HeavyPathSeg.verts).flatten }
  | s, [], _, _ => ⟨s, by simp⟩
  | s, t :: ts, hpw, hdisj => by
    have ⟨hpw_t, hpw_ts⟩ := List.pairwise_cons.mp hpw
    let ⟨s₁, hs₁⟩ := s.append hclH t (hdisj t List.mem_cons_self)
    have hdisj₁ : ∀ u ∈ ts, List.Disjoint s₁.verts u.verts := fun u hu x hx₁ hxu ↦ by
      rw [hs₁, List.mem_append] at hx₁
      exact hx₁.elim (fun hxs ↦ hdisj u (List.mem_cons_of_mem t hu) hxs hxu)
        (fun hxt ↦ hpw_t u hu hxt hxu)
    let ⟨s', hs'⟩ := concatList hclH s₁ ts hpw_ts hdisj₁
    refine ⟨s', ?_⟩
    rw [hs', hs₁, List.map_cons, List.flatten_cons, List.append_assoc]

private def HeavyPathSeg.snoc {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (hclH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → C.Adj x y)
    (s : HeavyPathSeg C H) (w : V) (hwH : w ∈ H) (hw_not : w ∉ s.verts) :
    { s' : HeavyPathSeg C H // s'.verts = s.verts ++ [w] } := by
  let mid' : List V := s.mid ++ [s.endVert]
  have heq : s.startVert :: (mid' ++ [w]) = s.verts ++ [w] := by
    simp [verts, mid', List.append_assoc]
  refine ⟨⟨s.startVert, w, mid', s.start_mem, hwH, ?_, ?_⟩, heq⟩
  · rw [heq]
    exact List.nodup_append'.mpr
      ⟨s.nodup, List.nodup_singleton w, List.disjoint_singleton.mpr hw_not⟩
  · rw [heq]
    refine s.chain.append (.singleton w) fun x hx y hy ↦ ?_
    change x ∈ s.verts.getLast? at hx
    rw [s.verts_getLast?, Option.mem_some_iff] at hx; subst hx
    rw [List.head?_cons, Option.mem_some_iff] at hy; subst hy
    exact hclH _ s.end_mem _ hwH fun h ↦ hw_not (h ▸ s.endVert_mem_verts)

private def HeavyPathSeg.appendHeavyList {V : Type*} {C : SimpleGraph V} {H : Finset V}
    (hclH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → C.Adj x y) :
    ∀ (s : HeavyPathSeg C H) (rem : List V),
      rem.Nodup → (∀ w ∈ rem, w ∈ H) → List.Disjoint s.verts rem →
      { s' : HeavyPathSeg C H // s'.verts = s.verts ++ rem }
  | s, [], _, _, _ => ⟨s, (List.append_nil _).symm⟩
  | s, w :: ws, hnd, hH, hdisj => by
    have ⟨hw_ws, hws_nd⟩ := List.nodup_cons.mp hnd
    have hw_not : w ∉ s.verts := fun hws ↦ hdisj hws List.mem_cons_self
    let ⟨s₁, hs₁⟩ := s.snoc hclH w (hH w List.mem_cons_self) hw_not
    have hdisj₁ : List.Disjoint s₁.verts ws := fun x hx₁ hxws ↦ by
      rw [hs₁, List.mem_append, List.mem_singleton] at hx₁
      exact hx₁.elim (fun hxs ↦ hdisj hxs (List.mem_cons_of_mem w hxws))
        (fun hxw ↦ hw_ws (hxw ▸ hxws))
    let ⟨s', hs'⟩ := appendHeavyList hclH s₁ ws hws_nd
      (fun u hu ↦ hH u (List.mem_cons_of_mem w hu)) hdisj₁
    refine ⟨s', ?_⟩
    rw [hs', hs₁, List.append_assoc, List.singleton_append]

/-! ### Two-Connectivity Separator and Minimum-Degree Lemmas -/

private lemma walk_crosses_one_sep {V : Type*} {G : SimpleGraph V} {A : Finset V}
    {z : V} (hsep : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = z ∨ y = z) {u v : V} (p : G.Walk u v)
    (hu : u ∈ A) (hv : v ∉ A) (hp : ∀ w ∈ p.support, w ≠ z) : False := by
  induction p with
  | nil => exact hv hu
  | @cons x y _ hadj q ih =>
    have hx_ne : x ≠ z := hp x (SimpleGraph.Walk.cons hadj q).start_mem_support
    have hq_ne : ∀ r ∈ q.support, r ≠ z := fun r hr ↦
      hp r ((SimpleGraph.Walk.support_cons hadj q).symm ▸ List.mem_cons_of_mem x hr)
    have hy_ne : y ≠ z := hq_ne y q.start_mem_support
    by_cases hyA : y ∈ A
    · exact ih hyA hv hq_ne
    · exact (hsep x hu y hyA hadj).elim hx_ne hy_ne

private lemma not_one_sep_of_isVertexConnected_two {V : Type*} {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) {A : Finset V} {z a b : V}
    (ha : a ∈ A) (haz : a ≠ z) (hb : b ∉ A) (hbz : b ≠ z)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = z ∨ y = z) : False := by
  obtain ⟨p, hp⟩ := SimpleGraph.isVertexReachable_iff_exists_walk.mp (hconn.isVertexReachable a b)
    (s := {z}) (by simp) (by simpa) (by simpa)
  exact walk_crosses_one_sep hsep p ha hb fun w hw ↦ by simpa using hp w hw

private lemma two_le_degree_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hconn : G.IsVertexConnected 2) (v : V) : 2 ≤ G.degree v := by
  classical
  by_contra! hlt
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hlt
  obtain ⟨z, hvz, hsub⟩ : ∃ z : V, v ≠ z ∧ ∀ w, G.Adj v w → w = z := by
    rcases (G.neighborFinset v).eq_empty_or_nonempty with hemp | ⟨z, hz⟩
    · have hc : 1 ≤ #(univ.erase v) := by
        rw [card_erase_of_mem (mem_univ v), card_univ]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hc
      exact ⟨z, (mem_erase.mp hz).1.symm, fun w hw ↦ by
        have := (SimpleGraph.mem_neighborFinset G v w).mpr hw; simp [hemp] at this⟩
    · exact ⟨z, G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v z).mp hz), fun w hw ↦
        Finset.card_le_one.mp (Nat.le_of_lt_succ hlt) w
          ((SimpleGraph.mem_neighborFinset G v w).mpr hw) z hz⟩
  have hrem_pos : 0 < #((univ.erase v).erase z) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hvz.symm, mem_univ z⟩),
      card_erase_of_mem (mem_univ v), card_univ]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hrem_pos
  rw [mem_erase, mem_erase] at hb
  exact not_one_sep_of_isVertexConnected_two hconn (A := {v}) (z := z)
    (mem_singleton_self v) hvz (by simp [hb.2.1]) hb.1
    fun x hx y _ hxy ↦ .inr (hsub y (mem_singleton.mp hx ▸ hxy))

/-! ### Light/Heavy Partition and Light-Clique Structure under Fan's Condition -/

section FanStructure

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
private noncomputable def fanHeavySet : Finset V := by
  classical exact univ.filter fun v ↦ Fintype.card V ≤ 2 * G.degree v

variable (G) in
private noncomputable def fanLightSet : Finset V := by
  classical exact univ.filter fun v ↦ 2 * G.degree v < Fintype.card V

@[simp]
private lemma mem_fanHeavySet {v : V} :
    v ∈ fanHeavySet G ↔ Fintype.card V ≤ 2 * G.degree v := by
  classical simp [fanHeavySet]

@[simp]
private lemma mem_fanLightSet {v : V} :
    v ∈ fanLightSet G ↔ 2 * G.degree v < Fintype.card V := by
  classical simp [fanLightSet]

private lemma mem_fanHeavySet_or_fanLightSet (v : V) :
    v ∈ fanHeavySet G ∨ v ∈ fanLightSet G := by
  simp only [mem_fanHeavySet, mem_fanLightSet]
  exact le_or_gt (Fintype.card V) (2 * G.degree v)

private lemma disjoint_fanHeavySet_fanLightSet : Disjoint (fanHeavySet G) (fanLightSet G) := by
  rw [Finset.disjoint_left]
  intro v hvH hvL
  rw [mem_fanHeavySet] at hvH
  rw [mem_fanLightSet] at hvL
  omega

private lemma adj_or_eq_of_common_neighbor_light
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u v w : V} (hu : u ∈ fanLightSet G) (hv : v ∈ fanLightSet G)
    (huw : G.Adj u w) (hwv : G.Adj w v) : u = v ∨ G.Adj u v := by
  by_contra! h
  have hed : G.edist u v = 2 :=
    G.edist_eq_two_iff.mpr ⟨h.1, h.2, ⟨w, G.mem_commonNeighbors.mpr ⟨huw, hwv.symm⟩⟩⟩
  have hdeg := hfan hed
  rw [mem_fanLightSet] at hu hv
  rcases le_total (G.degree u) (G.degree v) with hle | hle
  · rw [max_eq_right hle] at hdeg; omega
  · rw [max_eq_left hle] at hdeg; omega

variable (G) in
private noncomputable def lightClique (u : V) : Finset V := by
  classical exact (fanLightSet G).filter fun v ↦ v = u ∨ G.Adj u v

@[simp]
private lemma mem_lightClique {u v : V} :
    v ∈ lightClique G u ↔ v ∈ fanLightSet G ∧ (v = u ∨ G.Adj u v) := by
  classical simp only [lightClique, mem_filter]

private lemma self_mem_lightClique {u : V} (hu : u ∈ fanLightSet G) : u ∈ lightClique G u :=
  mem_lightClique.mpr ⟨hu, .inl rfl⟩

private lemma lightClique_subset {u : V} : lightClique G u ⊆ fanLightSet G :=
  fun _ hv ↦ (mem_lightClique.mp hv).1

private lemma isClique_lightClique
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u : V} {x y : V}
    (hx : x ∈ lightClique G u) (hy : y ∈ lightClique G u) (hne : x ≠ y) : G.Adj x y := by
  rw [mem_lightClique] at hx hy
  rcases hx.2 with rfl | hux
  · exact hy.2.elim (fun h ↦ (hne h.symm).elim) id
  · rcases hy.2 with rfl | huy
    · exact hux.symm
    · exact (adj_or_eq_of_common_neighbor_light hfan hx.1 hy.1 hux.symm huy).resolve_left hne

private lemma mem_lightClique_of_adj_light
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u x y : V} (hu : u ∈ fanLightSet G) (hx : x ∈ lightClique G u)
    (hyL : y ∈ fanLightSet G) (hxy : G.Adj x y) : y ∈ lightClique G u := by
  rw [mem_lightClique] at hx ⊢
  refine ⟨hyL, ?_⟩
  rcases hx.2 with rfl | hux
  · exact .inr hxy
  · exact (adj_or_eq_of_common_neighbor_light hfan hu hyL hux hxy).imp Eq.symm id

private lemma mem_lightClique_or_heavy_of_adj
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u x y : V} (hu : u ∈ fanLightSet G) (hx : x ∈ lightClique G u) (hxy : G.Adj x y) :
    y ∈ lightClique G u ∨ y ∈ fanHeavySet G :=
  (mem_fanHeavySet_or_fanLightSet y).symm.imp
    (fun hyL ↦ mem_lightClique_of_adj_light hfan hu hx hyL hxy) id

private lemma lightClique_eq_of_mem
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u x : V} (hu : u ∈ fanLightSet G) (hx : x ∈ lightClique G u) :
    lightClique G x = lightClique G u := by
  have hxL : x ∈ fanLightSet G := lightClique_subset hx
  have hux : u ∈ lightClique G x :=
    mem_lightClique.mpr ⟨hu, (mem_lightClique.mp hx).2.imp Eq.symm SimpleGraph.Adj.symm⟩
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases (mem_lightClique.mp hz).2 with rfl | hxz
    · exact hx
    · exact mem_lightClique_of_adj_light hfan hu hx (lightClique_subset hz) hxz
  · rcases (mem_lightClique.mp hz).2 with rfl | huz
    · exact hux
    · exact mem_lightClique_of_adj_light hfan hxL hux (lightClique_subset hz) huz

private lemma disjoint_lightClique_of_ne
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u v : V} (hu : u ∈ fanLightSet G) (hv : v ∈ fanLightSet G)
    (hne : lightClique G u ≠ lightClique G v) :
    Disjoint (lightClique G u) (lightClique G v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  exact hne ((lightClique_eq_of_mem hfan hu hxu).symm.trans (lightClique_eq_of_mem hfan hv hxv))

variable (G) in
private noncomputable def heavyNbrs (K : Finset V) : Finset V := by
  classical exact (fanHeavySet G).filter fun h ↦ ∃ x ∈ K, G.Adj x h

@[simp]
private lemma mem_heavyNbrs {K : Finset V} {h : V} :
    h ∈ heavyNbrs G K ↔ h ∈ fanHeavySet G ∧ ∃ x ∈ K, G.Adj x h := by
  classical simp only [heavyNbrs, mem_filter]

private lemma disjoint_heavyNbrs_of_ne
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u v : V} (hu : u ∈ fanLightSet G) (hv : v ∈ fanLightSet G)
    (hne : lightClique G u ≠ lightClique G v) :
    Disjoint (heavyNbrs G (lightClique G u)) (heavyNbrs G (lightClique G v)) := by
  have hdisj := disjoint_lightClique_of_ne hfan hu hv hne
  rw [Finset.disjoint_left]
  intro h hh₁ hh₂
  obtain ⟨_, x₁, hx₁, hadj₁⟩ := mem_heavyNbrs.mp hh₁
  obtain ⟨_, x₂, hx₂, hadj₂⟩ := mem_heavyNbrs.mp hh₂
  rcases adj_or_eq_of_common_neighbor_light hfan
    (lightClique_subset hx₁) (lightClique_subset hx₂) hadj₁ hadj₂.symm with rfl | hx₁x₂
  · exact Finset.disjoint_left.mp hdisj hx₁ hx₂
  · exact Finset.disjoint_left.mp hdisj
      (mem_lightClique_of_adj_light hfan hu hx₁ (lightClique_subset hx₂) hx₁x₂) hx₂

private lemma two_le_card_fanHeavySet (hcard : 3 ≤ Fintype.card V)
    (hconn : G.IsVertexConnected 2)
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    (hL : (fanLightSet G).Nonempty) : 2 ≤ #(fanHeavySet G) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hL
  have hdeg_u₀ : 2 ≤ G.degree u₀ := two_le_degree_of_isVertexConnected_two hcard hconn u₀
  have hu₀_lt : 2 * G.degree u₀ < Fintype.card V := mem_fanLightSet.mp hu₀
  have hn5 : 5 ≤ Fintype.card V := by omega
  by_contra! hlt_H
  obtain ⟨z₀, hu₀z₀, hsubH₀⟩ : ∃ z₀ : V, u₀ ≠ z₀ ∧ ∀ h ∈ fanHeavySet G, h = z₀ := by
    rcases (fanHeavySet G).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
    · have hc : 1 ≤ #(univ.erase u₀) := by
        rw [card_erase_of_mem (mem_univ u₀), card_univ]; omega
      obtain ⟨w, hw'⟩ := Finset.card_pos.mp hc
      exact ⟨w, (mem_erase.mp hw').1.symm, fun h hh ↦ by simp [hemp] at hh⟩
    · have hu₀w : u₀ ≠ w := fun heq ↦
        Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet hw (heq ▸ hu₀)
      exact ⟨w, hu₀w, fun h hh ↦ Finset.card_le_one.mp (Nat.le_of_lt_succ hlt_H) h hh w hw⟩
  have hQ_all : univ.erase z₀ ⊆ lightClique G u₀ := fun b hb ↦ by
    rw [mem_erase] at hb
    by_contra hbQ
    exact not_one_sep_of_isVertexConnected_two hconn (A := lightClique G u₀) (z := z₀)
      (self_mem_lightClique hu₀) hu₀z₀ hbQ hb.1 fun x hx y hy hxy ↦
        .inr (hsubH₀ y ((mem_lightClique_or_heavy_of_adj hfan hu₀ hx hxy).resolve_left hy))
  have hsub_nbr : (univ.erase z₀).erase u₀ ⊆ G.neighborFinset u₀ := fun y hy ↦ by
    rw [mem_erase] at hy
    rw [SimpleGraph.mem_neighborFinset]
    exact isClique_lightClique hfan (self_mem_lightClique hu₀) (hQ_all hy.2) hy.1.symm
  have hcard_le := (card_le_card hsub_nbr).trans_eq (SimpleGraph.card_neighborFinset_eq_degree G u₀)
  rw [card_erase_of_mem (mem_erase.mpr ⟨hu₀z₀, mem_univ u₀⟩),
    card_erase_of_mem (mem_univ z₀), card_univ] at hcard_le
  omega

private lemma two_le_card_heavyNbrs (hcard : 3 ≤ Fintype.card V)
    (hconn : G.IsVertexConnected 2)
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u : V} (hu : u ∈ fanLightSet G) : 2 ≤ #(heavyNbrs G (lightClique G u)) := by
  classical
  have hH2 : 2 ≤ #(fanHeavySet G) := two_le_card_fanHeavySet hcard hconn hfan ⟨u, hu⟩
  by_contra! hlt
  obtain ⟨z, hzH, hsub⟩ : ∃ z ∈ fanHeavySet G,
      ∀ h ∈ heavyNbrs G (lightClique G u), h = z := by
    rcases (heavyNbrs G (lightClique G u)).eq_empty_or_nonempty with hemp | ⟨z, hz⟩
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < #(fanHeavySet G))
      exact ⟨z, hz, fun h hh ↦ by simp [hemp] at hh⟩
    · exact ⟨z, (mem_heavyNbrs.mp hz).1, fun h hh ↦
        Finset.card_le_one.mp (Nat.le_of_lt_succ hlt) h hh z hz⟩
  have hrem : 0 < #((fanHeavySet G).erase z) := by rw [card_erase_of_mem hzH]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hrem
  rw [mem_erase] at hb
  have huz : u ≠ z := fun heq ↦
    Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet hzH (heq ▸ hu)
  have hbQ : b ∉ lightClique G u := fun hbK ↦
    Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet hb.2 (lightClique_subset hbK)
  exact not_one_sep_of_isVertexConnected_two hconn (A := lightClique G u) (z := z)
    (self_mem_lightClique hu) huz hbQ hb.1 fun x hx y hy hxy ↦ by
      have hyH := (mem_lightClique_or_heavy_of_adj hfan hu hx hxy).resolve_left hy
      exact .inr (hsub y (mem_heavyNbrs.mpr ⟨hyH, x, hx, hxy⟩))

private lemma exists_heavy_matching_of_two_le_lightClique (hcard : 3 ≤ Fintype.card V)
    (hconn : G.IsVertexConnected 2)
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {u : V} (hu : u ∈ fanLightSet G) (hK2 : 2 ≤ #(lightClique G u)) :
    ∃ x₁ ∈ lightClique G u, ∃ x₂ ∈ lightClique G u,
      ∃ h₁ ∈ heavyNbrs G (lightClique G u), ∃ h₂ ∈ heavyNbrs G (lightClique G u),
        x₁ ≠ x₂ ∧ h₁ ≠ h₂ ∧ G.Adj h₁ x₁ ∧ G.Adj x₂ h₂ := by
  classical
  let K := lightClique G u
  change 2 ≤ #K at hK2
  let KH := K.filter fun x ↦ ∃ h ∈ fanHeavySet G, G.Adj x h
  have hH2 : 2 ≤ #(fanHeavySet G) := two_le_card_fanHeavySet hcard hconn hfan ⟨u, hu⟩
  have hNH2 : 2 ≤ #(heavyNbrs G K) := two_le_card_heavyNbrs hcard hconn hfan hu
  have hKH2 : 2 ≤ #KH := by
    by_contra! hlt
    obtain ⟨z, hzK, hsub⟩ : ∃ z ∈ K, ∀ x ∈ KH, x = z := by
      rcases KH.eq_empty_or_nonempty with hemp | ⟨z, hz⟩
      · exact ⟨u, self_mem_lightClique hu, fun x hx ↦ by simp [hemp] at hx⟩
      · exact ⟨z, (mem_filter.mp hz).1, fun x hx ↦
          Finset.card_le_one.mp (Nat.le_of_lt_succ hlt) x hx z hz⟩
    have ha_pos : 0 < #(K.erase z) := by rw [card_erase_of_mem hzK]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp ha_pos
    rw [mem_erase] at ha
    obtain ⟨b, hbH⟩ := Finset.card_pos.mp (by omega : 0 < #(fanHeavySet G))
    have hbK : b ∉ K := fun hb' ↦
      Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet hbH (lightClique_subset hb')
    have hbz : b ≠ z := fun heq ↦ hbK (heq ▸ hzK)
    exact not_one_sep_of_isVertexConnected_two hconn (A := K) (z := z) ha.2 ha.1 hbK hbz
      fun x hx y hy hxy ↦ by
        have hyH := (mem_lightClique_or_heavy_of_adj hfan hu hx hxy).resolve_left hy
        exact .inl (hsub x (mem_filter.mpr ⟨hx, y, hyH, hxy⟩))
  obtain ⟨x₁, hx₁KH⟩ := Finset.card_pos.mp (by omega : 0 < #KH)
  have hx₂_pos : 0 < #(KH.erase x₁) := by rw [card_erase_of_mem hx₁KH]; omega
  obtain ⟨x₂, hx₂_er⟩ := Finset.card_pos.mp hx₂_pos
  obtain ⟨hx₂_ne, hx₂KH⟩ := mem_erase.mp hx₂_er
  obtain ⟨hx₁K, h₁, hh₁H, hadj₁⟩ := mem_filter.mp hx₁KH
  obtain ⟨hx₂K, h₂', hh₂'H, hadj₂'⟩ := mem_filter.mp hx₂KH
  have hh₁NH : h₁ ∈ heavyNbrs G K := mem_heavyNbrs.mpr ⟨hh₁H, x₁, hx₁K, hadj₁⟩
  have hh₂'NH : h₂' ∈ heavyNbrs G K := mem_heavyNbrs.mpr ⟨hh₂'H, x₂, hx₂K, hadj₂'⟩
  by_cases hh_ne : h₁ ≠ h₂'
  · exact ⟨x₁, hx₁K, x₂, hx₂K, h₁, hh₁NH, h₂', hh₂'NH, hx₂_ne.symm, hh_ne, hadj₁.symm, hadj₂'⟩
  · push Not at hh_ne; subst hh_ne
    have hrem : 0 < #((heavyNbrs G K).erase h₁) := by rw [card_erase_of_mem hh₁NH]; omega
    obtain ⟨h₂, hh₂_er⟩ := Finset.card_pos.mp hrem
    obtain ⟨hh₂_ne, hh₂NH⟩ := mem_erase.mp hh₂_er
    obtain ⟨_, x₃, hx₃K, hadj₃⟩ := mem_heavyNbrs.mp hh₂NH
    by_cases hx₃_ne : x₃ ≠ x₁
    · exact ⟨x₁, hx₁K, x₃, hx₃K, h₁, hh₁NH, h₂, hh₂NH, hx₃_ne.symm, hh₂_ne.symm,
        hadj₁.symm, hadj₃⟩
    · push Not at hx₃_ne; subst hx₃_ne
      exact ⟨x₃, hx₁K, x₂, hx₂K, h₂, hh₂NH, h₁, hh₁NH, hx₂_ne.symm, hh₂_ne, hadj₃.symm, hadj₂'⟩

private lemma exists_heavyPathSeg_for_lightClique (hcard : 3 ≤ Fintype.card V)
    (hconn : G.IsVertexConnected 2)
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 → Fintype.card V ≤ 2 * max (G.degree u) (G.degree v))
    {C : SimpleGraph V} (hGC : G ≤ C) {u : V} (hu : u ∈ fanLightSet G) :
    ∃ s : HeavyPathSeg C (fanHeavySet G),
      s.startVert ∈ heavyNbrs G (lightClique G u) ∧
      s.endVert ∈ heavyNbrs G (lightClique G u) ∧
      (∀ z, z ∈ s.mid ↔ z ∈ lightClique G u) := by
  classical
  let K := lightClique G u
  have hpos : 1 ≤ #K := Finset.card_pos.mpr ⟨u, self_mem_lightClique hu⟩
  rcases Nat.lt_or_ge #K 2 with hK1 | hK2
  · have hcard1 : #K = 1 := by omega
    have huK : u ∈ K := self_mem_lightClique hu
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard1
    have hux₀ : u = x₀ := mem_singleton.mp (hx₀ ▸ huK)
    have hK_eq : K = {u} := hux₀ ▸ hx₀
    have hNH2 : 2 ≤ #(heavyNbrs G K) := two_le_card_heavyNbrs hcard hconn hfan hu
    obtain ⟨h₁, hh₁⟩ := Finset.card_pos.mp (by omega : 0 < #(heavyNbrs G K))
    have hrem : 0 < #((heavyNbrs G K).erase h₁) := by rw [card_erase_of_mem hh₁]; omega
    obtain ⟨h₂, hh₂_er⟩ := Finset.card_pos.mp hrem
    obtain ⟨hh₂_ne, hh₂⟩ := mem_erase.mp hh₂_er
    obtain ⟨hh₁H, y₁, hy₁K, hadj₁⟩ := mem_heavyNbrs.mp hh₁
    obtain ⟨hh₂H, y₂, hy₂K, hadj₂⟩ := mem_heavyNbrs.mp hh₂
    rw [hK_eq, mem_singleton] at hy₁K hy₂K
    rw [hy₁K] at hadj₁
    rw [hy₂K] at hadj₂
    have hu_ne_h₁ : u ≠ h₁ := fun heq ↦
      Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet hh₁H (heq ▸ hu)
    have hu_ne_h₂ : u ≠ h₂ := fun heq ↦
      Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet hh₂H (heq ▸ hu)
    have hnd : ([h₁, u, h₂] : List V).Nodup := by
      simp [hh₂_ne.symm, hu_ne_h₁.symm, hu_ne_h₂]
    have hch : List.IsChain C.Adj [h₁, u, h₂] :=
      List.isChain_cons_cons.mpr ⟨hGC hadj₁.symm, List.isChain_pair.mpr (hGC hadj₂)⟩
    refine ⟨⟨h₁, h₂, [u], hh₁H, hh₂H, hnd, hch⟩, hh₁, hh₂, fun z ↦ ?_⟩
    change z ∈ [u] ↔ z ∈ K
    simp [hK_eq]
  · obtain ⟨x₁, hx₁K, x₂, hx₂K, h₁, hh₁NH, h₂, hh₂NH, hx_ne, hh_ne, hadj₁, hadj₂⟩ :=
      exists_heavy_matching_of_two_le_lightClique hcard hconn hfan hu hK2
    have hh₁H : h₁ ∈ fanHeavySet G := (mem_heavyNbrs.mp hh₁NH).1
    have hh₂H : h₂ ∈ fanHeavySet G := (mem_heavyNbrs.mp hh₂NH).1
    let rest : List V := ((K.erase x₁).erase x₂).toList
    let klist : List V := x₁ :: (rest ++ [x₂])
    have hmem_klist : ∀ z, z ∈ klist ↔ z ∈ K := fun z ↦ by
      simp only [klist, rest, List.mem_cons, List.mem_append, Finset.mem_toList,
        mem_erase, List.not_mem_nil, or_false]
      refine ⟨?_, fun hzK ↦ ?_⟩
      · rintro (rfl | ⟨_, _, hzK⟩ | rfl) <;> assumption
      · by_cases hz₁ : z = x₁
        · exact .inl hz₁
        · by_cases hz₂ : z = x₂
          · exact .inr (.inr hz₂)
          · exact .inr (.inl ⟨hz₂, hz₁, hzK⟩)
    have hklist_nd : klist.Nodup := by
      have hrest_nd : rest.Nodup := Finset.nodup_toList _
      have hx₁_not : x₁ ∉ rest := by simp [rest]
      have hx₂_not : x₂ ∉ rest := by simp [rest]
      rw [List.nodup_cons]
      refine ⟨by simp [hx₁_not, hx_ne], ?_⟩
      exact List.nodup_append'.mpr ⟨hrest_nd, List.nodup_singleton x₂,
        List.disjoint_singleton.mpr hx₂_not⟩
    have hnot_H_klist : ∀ w ∈ fanHeavySet G, w ∉ klist := fun w hwH hw_kl ↦
      Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet hwH
        (lightClique_subset ((hmem_klist w).mp hw_kl))
    have hseg_nd : (h₁ :: (klist ++ [h₂])).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, List.nodup_append'.mpr ⟨hklist_nd, List.nodup_singleton h₂,
        List.disjoint_singleton.mpr (hnot_H_klist h₂ hh₂H)⟩⟩
      simp [hnot_H_klist h₁ hh₁H, hh_ne]
    have hklist_ch : List.IsChain C.Adj klist :=
      isChain_of_nodup_clique hklist_nd fun a ha b hb hab ↦
        hGC (isClique_lightClique hfan ((hmem_klist a).mp ha) ((hmem_klist b).mp hb) hab)
    have hseg_ch : List.IsChain C.Adj (h₁ :: (klist ++ [h₂])) := by
      have tail_ch : List.IsChain C.Adj (klist ++ [h₂]) := by
        refine hklist_ch.append (.singleton h₂) fun a ha b hb ↦ ?_
        have hlast : klist.getLast? = some x₂ := by
          have heq : klist = (x₁ :: rest) ++ [x₂] := by simp [klist]
          rw [heq, List.getLast?_concat]
        rw [hlast, Option.mem_some_iff] at ha; subst ha
        rw [List.head?_cons, Option.mem_some_iff] at hb; subst hb
        exact hGC hadj₂
      exact List.isChain_cons.mpr ⟨fun y hy ↦ by
        simp only [klist, List.cons_append, List.head?_cons, Option.mem_some_iff] at hy
        subst hy; exact hGC hadj₁, tail_ch⟩
    exact ⟨⟨h₁, h₂, klist, hh₁H, hh₂H, hseg_nd, hseg_ch⟩, hh₁NH, hh₂NH, hmem_klist⟩

end FanStructure

/-! ### Main Theorems: Fan's Condition Implies Hamiltonicity -/

/-- **Fan's Hamiltonian cycle theorem** (`ℕ`-arithmetic formulation): let `G` be a
`2`-vertex-connected simple graph on a finite vertex type `V` with `3 ≤ Fintype.card V`. If
`Fintype.card V ≤ 2 * max (G.degree u) (G.degree v)` for every pair of vertices `u, v` at graph
distance `G.edist u v = 2`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_fan_nat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) (hconn : G.IsVertexConnected 2)
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 →
      Fintype.card V ≤ 2 * max (G.degree u) (G.degree v)) :
    G.IsHamiltonian := by
  rcases (fanLightSet G).eq_empty_or_nonempty with hL_empty | hL_ne
  · refine SimpleGraph.isHamiltonian_of_dirac hcard fun v ↦ ?_
    rcases mem_fanHeavySet_or_fanLightSet (G := G) v with hvH | hvL
    · exact mem_fanHeavySet.mp hvH
    · simp [hL_empty] at hvL
  · rw [← SimpleGraph.isHamiltonian_bondyChvatalClosure_iff hcard]
    let C := SimpleGraph.bondyChvatalClosure G
    have hGC : G ≤ C := SimpleGraph.le_bondyChvatalClosure G
    have hclH : ∀ x ∈ fanHeavySet G, ∀ y ∈ fanHeavySet G, x ≠ y → C.Adj x y :=
      fun x hx y hy hne ↦ by
        have hx_deg := mem_fanHeavySet.mp hx
        have hy_deg := mem_fanHeavySet.mp hy
        apply SimpleGraph.bondyChvatalStep_le_bondyChvatalClosure G
        rw [SimpleGraph.bondyChvatalStep_adj_iff_degree]
        exact ⟨hne, .inr (by omega)⟩
    let Qs : Finset (Finset V) := (fanLightSet G).image (lightClique G)
    have hQs_ne : Qs.Nonempty := hL_ne.image _
    have hQs_rep : ∀ K ∈ Qs, ∃ u ∈ fanLightSet G, lightClique G u = K :=
      fun K hK ↦ Finset.mem_image.mp hK
    let chooseU (K : Finset V) (hK : K ∈ Qs) : V := (hQs_rep K hK).choose
    have hchooseU_mem (K : Finset V) (hK : K ∈ Qs) : chooseU K hK ∈ fanLightSet G :=
      (hQs_rep K hK).choose_spec.1
    have hchooseU_eq (K : Finset V) (hK : K ∈ Qs) : lightClique G (chooseU K hK) = K :=
      (hQs_rep K hK).choose_spec.2
    have hseg_ex (K : Finset V) (hK : K ∈ Qs) :
        ∃ s : HeavyPathSeg C (fanHeavySet G),
          s.startVert ∈ heavyNbrs G K ∧ s.endVert ∈ heavyNbrs G K ∧
          (∀ z, z ∈ s.mid ↔ z ∈ K) := by
      simpa only [hchooseU_eq K hK] using
        exists_heavyPathSeg_for_lightClique hcard hconn hfan hGC (hchooseU_mem K hK)
    let segOf (K : Finset V) (hK : K ∈ Qs) : HeavyPathSeg C (fanHeavySet G) :=
      (hseg_ex K hK).choose
    have hseg_spec (K : Finset V) (hK : K ∈ Qs) := (hseg_ex K hK).choose_spec
    have hmem_seg (K : Finset V) (hK : K ∈ Qs) {x : V} (hx : x ∈ (segOf K hK).verts) :
        x ∈ heavyNbrs G K ∨ x ∈ K := by
      have ⟨hsK, heK, hmK⟩ := hseg_spec K hK
      simp only [HeavyPathSeg.verts, segOf, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, hmK] at hx
      rcases hx with rfl | hxK | rfl
      exacts [.inl hsK, .inr hxK, .inl heK]
    have hseg_disj : ∀ K₁ (hK₁ : K₁ ∈ Qs) K₂ (hK₂ : K₂ ∈ Qs), K₁ ≠ K₂ →
        List.Disjoint (segOf K₁ hK₁).verts (segOf K₂ hK₂).verts := by
      intro K₁ hK₁ K₂ hK₂ hne x hx₁ hx₂
      have hu₁ := hchooseU_mem K₁ hK₁; have heq₁ := hchooseU_eq K₁ hK₁
      have hu₂ := hchooseU_mem K₂ hK₂; have heq₂ := hchooseU_eq K₂ hK₂
      have hne_cl : lightClique G (chooseU K₁ hK₁) ≠ lightClique G (chooseU K₂ hK₂) := by
        rwa [heq₁, heq₂]
      have hdisjK : Disjoint K₁ K₂ := heq₁ ▸ heq₂ ▸ disjoint_lightClique_of_ne hfan hu₁ hu₂ hne_cl
      have hdisjNH : Disjoint (heavyNbrs G K₁) (heavyNbrs G K₂) :=
        heq₁ ▸ heq₂ ▸ disjoint_heavyNbrs_of_ne hfan hu₁ hu₂ hne_cl
      rcases hmem_seg K₁ hK₁ hx₁ with hxNH₁ | hxK₁ <;>
        rcases hmem_seg K₂ hK₂ hx₂ with hxNH₂ | hxK₂
      · exact Finset.disjoint_left.mp hdisjNH hxNH₁ hxNH₂
      · exact Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet
          (mem_heavyNbrs.mp (heq₁ ▸ hxNH₁)).1 (lightClique_subset (heq₂.symm ▸ hxK₂))
      · exact Finset.disjoint_left.mp disjoint_fanHeavySet_fanLightSet
          (mem_heavyNbrs.mp (heq₂ ▸ hxNH₂)).1 (lightClique_subset (heq₁.symm ▸ hxK₁))
      · exact Finset.disjoint_left.mp hdisjK hxK₁ hxK₂
    let Ks_sub : List { K // K ∈ Qs } := Qs.attach.toList
    have hKs_nd : Ks_sub.Nodup := Finset.nodup_toList _
    have hKs_ne : Ks_sub ≠ [] := by
      obtain ⟨K₀, hK₀⟩ := hQs_ne
      exact List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_attach Qs ⟨K₀, hK₀⟩))
    rcases hKs_eq : Ks_sub with _ | ⟨k₀, ks_tail⟩
    · exact (hKs_ne hKs_eq).elim
    · rw [hKs_eq, List.nodup_cons] at hKs_nd
      let s₀ := segOf k₀.1 k₀.2
      let ss_tail : List (HeavyPathSeg C (fanHeavySet G)) :=
        ks_tail.map fun k ↦ segOf k.1 k.2
      have hpw_tail : ss_tail.Pairwise fun a b ↦ List.Disjoint a.verts b.verts := by
        rw [List.pairwise_map]
        exact hKs_nd.2.imp_of_mem fun {a b} _ _ hab ↦
          hseg_disj a.1 a.2 b.1 b.2 fun h ↦ hab (Subtype.ext h)
      have hdisj_s₀ : ∀ t ∈ ss_tail, List.Disjoint s₀.verts t.verts := by
        intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
        exact hseg_disj k₀.1 k₀.2 k.1 k.2 fun h ↦ hKs_nd.1 (Subtype.ext h ▸ hk)
      let ⟨s_light, hs_light⟩ := s₀.concatList hclH ss_tail hpw_tail hdisj_s₀
      have hL_covered : ∀ x ∈ fanLightSet G, x ∈ s_light.verts := fun x hxL ↦ by
        let Kx := lightClique G x
        have hKx : Kx ∈ Qs := Finset.mem_image_of_mem _ hxL
        have hxKx : x ∈ Kx := self_mem_lightClique hxL
        have hmem_sub : (⟨Kx, hKx⟩ : { K // K ∈ Qs }) ∈ k₀ :: ks_tail := by
          rw [← hKs_eq]; exact Finset.mem_toList.mpr (Finset.mem_attach Qs _)
        have hx_seg : x ∈ (segOf Kx hKx).verts :=
          List.mem_cons_of_mem _ (List.mem_append_left _ ((hseg_spec Kx hKx).2.2 x |>.mpr hxKx))
        rw [hs_light, List.mem_append]
        rcases List.mem_cons.mp hmem_sub with heq | htail
        · subst heq; exact .inl hx_seg
        · refine .inr (List.mem_flatten.mpr ⟨(segOf Kx hKx).verts, ?_, hx_seg⟩)
          exact List.mem_map_of_mem (List.mem_map.mpr ⟨⟨Kx, hKx⟩, htail, rfl⟩)
      let remFin : Finset V := univ \ s_light.verts.toFinset
      let rem : List V := remFin.toList
      have hrem_nd : rem.Nodup := Finset.nodup_toList _
      have hrem_H : ∀ w ∈ rem, w ∈ fanHeavySet G := fun w hw ↦ by
        rw [Finset.mem_toList, mem_sdiff, List.mem_toFinset] at hw
        exact (mem_fanHeavySet_or_fanLightSet w).resolve_right fun hwL ↦ hw.2 (hL_covered w hwL)
      have hrem_disj : List.Disjoint s_light.verts rem := fun w hws hwr ↦ by
        rw [Finset.mem_toList, mem_sdiff, List.mem_toFinset] at hwr
        exact hwr.2 hws
      let ⟨s_all, hs_all⟩ := s_light.appendHeavyList hclH rem hrem_nd hrem_H hrem_disj
      have hall_mem : ∀ w : V, w ∈ s_all.verts := fun w ↦ by
        rw [hs_all, List.mem_append]
        by_cases hw : w ∈ s_light.verts
        · exact .inl hw
        · exact .inr (Finset.mem_toList.mpr (mem_sdiff.mpr ⟨mem_univ w,
            fun h ↦ hw (List.mem_toFinset.mp h)⟩))
      let p : C.Walk s_all.startVert s_all.endVert :=
        walkOfChain s_all.startVert s_all.endVert s_all.mid s_all.chain
      have hp_supp : p.support = s_all.verts :=
        support_walkOfChain s_all.startVert s_all.endVert s_all.mid s_all.chain
      have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' (hp_supp ▸ s_all.nodup)
      have hp_ham : p.IsHamiltonian :=
        hp_path.isHamiltonian_of_mem fun w ↦ hp_supp ▸ hall_mem w
      have hadj_close : C.Adj s_all.endVert s_all.startVert :=
        hclH _ s_all.end_mem _ s_all.start_mem s_all.endVert_ne_startVert
      exact isHamiltonian_of_hamiltonian_walk_adj hcard p hp_ham hadj_close

/-- **Fan's Hamiltonian cycle theorem**: let `G` be a `2`-vertex-connected simple graph on a finite
vertex type `V` of order `3 ≤ Fintype.card V`. If
`(Fintype.card V : ℝ) / 2 ≤ (max (G.degree u) (G.degree v) : ℝ)` for every pair of vertices `u` and
`v` at graph distance `G.edist u v = 2`, then `G` has a Hamiltonian cycle. -/
theorem isHamiltonian_of_fan {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) (hconn : G.IsVertexConnected 2)
    (hfan : ∀ ⦃u v : V⦄, G.edist u v = 2 →
      (Fintype.card V : ℝ) / 2 ≤ (max (G.degree u) (G.degree v) : ℝ)) :
    G.IsHamiltonian := by
  refine isHamiltonian_of_fan_nat G hcard hconn fun u v hd ↦ ?_
  have h1 := hfan hd
  have h2 : (Fintype.card V : ℝ) ≤ ((2 * max (G.degree u) (G.degree v) : ℕ) : ℝ) := by
    push_cast at h1 ⊢
    linarith
  exact Nat.cast_le.mp h2

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Six-vertex graph obtained from the `6`-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` by adding chords
`{0, 2}` and `{3, 5}`. Vertices `1` and `4` have degree `2 < 6 / 2` and lie at distance `3`, while
every distance-`2` pair meets `{0, 2, 3, 5}` (degree `3`), witnessing Fan's condition strictly
outside the Dirac and Ore regimes. -/
def fanSixWitnessGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0), s(0, 2), s(3, 5)}

/-- Definitional unfolding of `fanSixWitnessGraph`. -/
theorem fanSixWitnessGraph_def : fanSixWitnessGraph = SimpleGraph.fromEdgeSet
    ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0), s(0, 2), s(3, 5)} :
      Set (Sym2 (Fin 6))) := rfl

/-- Adjacency characterization of `fanSixWitnessGraph`. -/
@[simp, grind =]
theorem fanSixWitnessGraph_adj (u v : Fin 6) : fanSixWitnessGraph.Adj u v ↔
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 0) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(3, 5)) ∧
    u ≠ v := by
  simp [fanSixWitnessGraph]

/-- Decidable adjacency instance for `fanSixWitnessGraph`. -/
instance instDecidableRelFanSixWitnessGraph : DecidableRel fanSixWitnessGraph.Adj := fun u v ↦
  decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 0) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(3, 5)) ∧
      u ≠ v)
    (fanSixWitnessGraph_adj u v).symm

private def fanSixAvoidWalk (z : Fin 6) : fanSixWitnessGraph.Walk (z + 1) (z + 5) :=
  .cons (by revert z; decide : fanSixWitnessGraph.Adj (z + 1) (z + 2))
    (.cons (by revert z; decide : fanSixWitnessGraph.Adj (z + 2) (z + 3))
      (.cons (by revert z; decide : fanSixWitnessGraph.Adj (z + 3) (z + 4))
        (.cons (by revert z; decide : fanSixWitnessGraph.Adj (z + 4) (z + 5)) .nil)))

private lemma mem_support_fanSixAvoidWalk_iff (z x : Fin 6) :
    x ∈ (fanSixAvoidWalk z).support ↔ x ≠ z := by
  simp only [fanSixAvoidWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
  revert z x; decide

/-- `fanSixWitnessGraph` is `2`-vertex-connected. -/
theorem isVertexConnected_fanSixWitnessGraph : fanSixWitnessGraph.IsVertexConnected 2 := by
  refine SimpleGraph.isVertexConnected_def.mpr
    ⟨by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide,
      fun u v ↦ ?_⟩
  rw [SimpleGraph.isVertexReachable_iff_exists_walk]
  intro s hs hu hv
  have hs1 : s.encard ≤ 1 := ENat.lt_two_iff.mp hs
  obtain ⟨z, uz, vz, hsub⟩ : ∃ z : Fin 6, u ≠ z ∧ v ≠ z ∧ ∀ x ∈ s, x = z := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · have hc : 0 < #((univ.erase u).erase v) := by revert u v; decide
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hc
      rw [mem_erase, mem_erase] at hz
      exact ⟨z, hz.2.1.symm, hz.1.symm, fun _ hx ↦ hx.elim⟩
    · exact ⟨z, fun h ↦ hu (h ▸ hz), fun h ↦ hv (h ▸ hz),
        fun x hx ↦ Set.encard_le_one_iff.mp hs1 x z hx hz⟩
  have hu_mem := (mem_support_fanSixAvoidWalk_iff z u).mpr uz
  have hv_mem := (mem_support_fanSixAvoidWalk_iff z v).mpr vz
  let q₁ := (fanSixAvoidWalk z).takeUntil u hu_mem
  let q₂ := (fanSixAvoidWalk z).takeUntil v hv_mem
  refine ⟨q₁.reverse.append q₂, fun x hx hxs ↦ ?_⟩
  have hxz : x = z := hsub x hxs
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hx
  have hx_av : x ∈ (fanSixAvoidWalk z).support :=
    hx.elim (fun h ↦ SimpleGraph.Walk.support_takeUntil_subset_support _ _ h)
      (fun h ↦ SimpleGraph.Walk.support_takeUntil_subset_support _ _ h)
  exact (mem_support_fanSixAvoidWalk_iff z x).mp hx_av hxz

/-- `fanSixWitnessGraph` satisfies Fan's distance-`2` degree hypothesis. -/
theorem fan_condition_fanSixWitnessGraph :
    ∀ ⦃u v : Fin 6⦄, fanSixWitnessGraph.edist u v = 2 →
      (Fintype.card (Fin 6) : ℝ) / 2 ≤
        (max (fanSixWitnessGraph.degree u) (fanSixWitnessGraph.degree v) : ℝ) := by
  intro u v hd
  rw [SimpleGraph.edist_eq_two_iff] at hd
  obtain ⟨huv, hnotadj, w, hw⟩ := hd
  rw [SimpleGraph.mem_commonNeighbors] at hw
  have hdeg : 3 ≤ max (fanSixWitnessGraph.degree u) (fanSixWitnessGraph.degree v) := by
    revert u v w huv hnotadj hw; decide
  have hdeg_r : (3 : ℝ) ≤ (max (fanSixWitnessGraph.degree u) (fanSixWitnessGraph.degree v) : ℝ) :=
    by exact_mod_cast hdeg
  rw [Fintype.card_fin]
  linarith

/-- `fanSixWitnessGraph` is Hamiltonian via `isHamiltonian_of_fan`. -/
theorem isHamiltonian_fanSixWitnessGraph : fanSixWitnessGraph.IsHamiltonian :=
  isHamiltonian_of_fan fanSixWitnessGraph (by decide) isVertexConnected_fanSixWitnessGraph
    fan_condition_fanSixWitnessGraph

/-- `fanSixWitnessGraph` violates Ore's non-adjacent degree-sum condition (and hence Dirac's
minimum-degree condition), since non-adjacent vertices `1` and `4` each have degree `2`. -/
theorem not_ore_fanSixWitnessGraph :
    ¬ ∀ ⦃u v : Fin 6⦄, u ≠ v → ¬ fanSixWitnessGraph.Adj u v →
      Fintype.card (Fin 6) ≤ fanSixWitnessGraph.degree u + fanSixWitnessGraph.degree v := by
  intro hore
  have h := hore (by decide : (1 : Fin 6) ≠ 4) (by decide)
  have hd : fanSixWitnessGraph.degree 1 + fanSixWitnessGraph.degree 4 = 4 := by decide
  have hc : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  omega

/-- Six-vertex graph formed by gluing a complete graph `K_4` on `{0, 1, 2, 3}` and a triangle `K_3`
on `{3, 4, 5}` at the single cut vertex `3`. Every distance-`2` pair has one endpoint in
`{0, 1, 2}` (degree `3 = 6 / 2`) and the other in `{4, 5}` (degree `2`), witnessing that
`2`-vertex-connectivity cannot be relaxed to `1`-connectivity in `isHamiltonian_of_fan`. -/
def fanCutSharpnessGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩) (fun ⟨a, b⟩ ↦ ⟨b, a⟩)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `fanCutSharpnessGraph`. -/
theorem fanCutSharpnessGraph_def : fanCutSharpnessGraph = SimpleGraph.mk
    (fun u v : Fin 6 ↦ u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)))
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩) (fun ⟨a, b⟩ ↦ ⟨b, a⟩)⟩⟩
    ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Adjacency characterization of `fanCutSharpnessGraph`. -/
@[simp, grind =]
theorem fanCutSharpnessGraph_adj (u v : Fin 6) : fanCutSharpnessGraph.Adj u v ↔
    u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) := Iff.rfl

/-- Decidable adjacency instance for `fanCutSharpnessGraph`. -/
instance instDecidableRelFanCutSharpnessGraph : DecidableRel fanCutSharpnessGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))))

/-- `fanCutSharpnessGraph` is connected and satisfies Fan's distance-`2` degree inequality, yet
fails to be Hamiltonian because vertex `3` is a cut vertex. -/
theorem not_isHamiltonian_fanCutSharpnessGraph :
    fanCutSharpnessGraph.Connected ∧
    (∀ ⦃u v : Fin 6⦄, fanCutSharpnessGraph.edist u v = 2 →
      (Fintype.card (Fin 6) : ℝ) / 2 ≤
        (max (fanCutSharpnessGraph.degree u) (fanCutSharpnessGraph.degree v) : ℝ)) ∧
    ¬ fanCutSharpnessGraph.IsHamiltonian := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    by_cases hu3 : u = 3
    · subst hu3
      by_cases hv3 : v = 3
      · subst hv3; exact .rfl
      · have hadj : fanCutSharpnessGraph.Adj 3 v := by revert v hv3; decide
        exact hadj.reachable
    · by_cases hv3 : v = 3
      · subst hv3
        have hadj : fanCutSharpnessGraph.Adj u 3 := by revert u hu3; decide
        exact hadj.reachable
      · have hadj₁ : fanCutSharpnessGraph.Adj u 3 := by revert u hu3; decide
        have hadj₂ : fanCutSharpnessGraph.Adj 3 v := by revert v hv3; decide
        exact hadj₁.reachable.trans hadj₂.reachable
  · intro u v hd
    rw [SimpleGraph.edist_eq_two_iff] at hd
    obtain ⟨huv, hnotadj, w, hw⟩ := hd
    rw [SimpleGraph.mem_commonNeighbors] at hw
    have hdeg : 3 ≤ max (fanCutSharpnessGraph.degree u) (fanCutSharpnessGraph.degree v) := by
      revert u v w huv hnotadj hw; decide
    have hdeg_r : (3 : ℝ) ≤
        (max (fanCutSharpnessGraph.degree u) (fanCutSharpnessGraph.degree v) : ℝ) :=
      by exact_mod_cast hdeg
    rw [Fintype.card_fin]
    linarith
  · intro hH
    obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle 3
    have htail_not_nil : ¬ c.tail.Nil := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length, hc.isHamiltonian_tail.length_eq, Fintype.card_fin]
      decide
    let r := c.tail.dropLast
    have hnd := hc.isCycle.isPath_tail.support_nodup
    rw [← c.tail.support_dropLast_concat htail_not_nil, List.nodup_append'] at hnd
    have h3_not_r : (3 : Fin 6) ∉ r.support := fun h3 ↦ hnd.2.2 h3 (List.mem_singleton_self 3)
    have hmem_r {v : Fin 6} (hv3 : v ≠ 3) : v ∈ r.support := by
      have hv := hc.isHamiltonian_tail.mem_support v
      rw [← c.tail.support_dropLast_concat htail_not_nil, List.mem_append,
        List.mem_singleton] at hv
      exact hv.resolve_right hv3
    let q : fanCutSharpnessGraph.Walk 0 4 :=
      (r.takeUntil 0 (hmem_r (by decide))).reverse.append (r.takeUntil 4 (hmem_r (by decide)))
    have hq_no3 : ∀ w ∈ q.support, w ≠ 3 := fun w hw h3 ↦ by
      subst h3
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hw
      have hwr : (3 : Fin 6) ∈ r.support :=
        hw.elim (fun h ↦ SimpleGraph.Walk.support_takeUntil_subset_support _ _ h)
          (fun h ↦ SimpleGraph.Walk.support_takeUntil_subset_support _ _ h)
      exact h3_not_r hwr
    let A : Finset (Fin 6) := {0, 1, 2, 3}
    exact walk_crosses_one_sep (A := A) (z := 3)
      (fun x hx y hy hxy ↦ by revert x y hx hy hxy; decide)
      q (by decide) (by decide) hq_no3

end Papers.arxiv_2502_11522
