module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarTriangulation
public import Papers.arxiv_2509_11322.TreeCentroid

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ConnectedEuler
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CycleSpace
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lipton–Tarjan Fundamental Cycle Lemma

This module proves the fundamental-cycle separator lemma for connected planar graphs equipped with
a radius-`R` spanning tree, via genus-zero triangulation, spanning-cotree duality, and tree
centroids.

## Main results

* `exists_mem_separator_of_walk`: any walk between separated sets `A` and `B` meets `C`.
* `fundamental_cycle_separator`: Lipton–Tarjan fundamental-cycle separator of size `≤ 2 R + 1`
  (with `≤ 2 R` non-root vertices) for a connected planar graph with a radius-`R` spanning tree.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open Finset

/-! ### 1. Walk Separation and Boolean Parity Helpers -/

/-- If `(A, B, C)` partitions `V` and no edge joins `A` to `B`, then every walk from `a ∈ A` to
`b ∈ B` contains a vertex in `C`. -/
theorem exists_mem_separator_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hAB : Disjoint A B) (hcov : A ∪ B ∪ C = Finset.univ)
    (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (p : G.Walk a b) : ∃ c ∈ C, c ∈ p.support := by
  induction p with
  | nil => exact absurd hb (Finset.disjoint_left.mp hAB ha)
  | @cons u v w huv q ih =>
    have hv_mem : v ∈ A ∪ B ∪ C := by rw [hcov]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv_mem with hABv | hC
    · rcases Finset.mem_union.mp hABv with hA | hB
      · obtain ⟨c, hcC, hc_supp⟩ := ih hA hb
        exact ⟨c, hcC, List.mem_cons_of_mem _ hc_supp⟩
      · exact absurd huv (hno u ha v hB)
    · exact ⟨v, hC, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)⟩

private lemma bool_zero_eq_false : (0 : Bool) = false := rfl

private lemma bool_add_eq_xor (a b : Bool) : a + b = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private lemma bool_add_self (a : Bool) : a + a = false := by
  cases a <;> rfl

private lemma bool_eq_of_xor_false {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private lemma bool_sum_const_true {α : Type*} (s : Finset α) :
    (∑ _ ∈ s, (true : Bool)) = decide (s.card % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]
    rcases Nat.mod_two_eq_zero_or_one s.card with h0 | h1
    · have h1' : (s.card + 1) % 2 = 1 := by omega
      simp [h0, h1', bool_add_eq_xor]
    · have h0' : (s.card + 1) % 2 = 0 := by omega
      simp [h0', h1, bool_add_eq_xor]

private lemma vertexParity_xor (H : Graph) (x y : Fin H.edges.length → Bool) (v : ℕ) :
    H.vertexParity (fun i => x i ^^ y i) v = (H.vertexParity x v ^^ H.vertexParity y v) := by
  classical
  simp only [Graph.vertexParity, ← bool_add_eq_xor, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

private lemma vertexParity_eq_sum_edges (H : Graph) (x : Fin H.edges.length → Bool) (v : ℕ) :
    H.vertexParity x v = ∑ i : Fin H.edges.length,
      if x i = true then
        (if Dart.vertex (G := H) (i, false) = v then true else (0 : Bool)) +
        (if Dart.vertex (G := H) (i, true) = v then true else (0 : Bool))
      else (0 : Bool) := by
  classical
  simp only [Graph.vertexParity]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases hx : x i
  · change (if Dart.vertex (G := H) (i, true) = v then false else false) +
      (if Dart.vertex (G := H) (i, false) = v then false else false) = false
    simp [bool_add_eq_xor]
  · change (if Dart.vertex (G := H) (i, true) = v then true else false) +
      (if Dart.vertex (G := H) (i, false) = v then true else false) =
      (if Dart.vertex (G := H) (i, false) = v then true else false) +
      (if Dart.vertex (G := H) (i, true) = v then true else false)
    exact add_comm _ _

/-- An acyclic graph `T` admits no nonzero `VertexEven` edge indicator supported on its edges. -/
private lemma not_vertexEven_supported_on_acyclic {n : ℕ} (T : SimpleGraph (Fin n))
    [Fintype T.edgeSet] (hT : T.IsAcyclic) (H : Graph) (eT : T.edgeFinset ↪ Fin H.edges.length)
    (heT_end : ∀ e : T.edgeFinset, ∀ u v : Fin n, e.val = s(u, v) →
      (Dart.vertex (G := H) (eT e, false) = u.val ∧
        Dart.vertex (G := H) (eT e, true) = v.val) ∨
      (Dart.vertex (G := H) (eT e, false) = v.val ∧
        Dart.vertex (G := H) (eT e, true) = u.val))
    (x : Fin H.edges.length → Bool) (hEven : H.VertexEven x)
    (hsupp : ∀ i, x i = true → ∃ e : T.edgeFinset, eT e = i) :
    ∀ i, x i = false := by
  classical
  let K : SimpleGraph (Fin n) :=
    { Adj := fun u v => ∃ h : s(u, v) ∈ T.edgeFinset, x (eT ⟨s(u, v), h⟩) = true
      symm := ⟨fun u v ⟨h, hx⟩ => ⟨Sym2.eq_swap ▸ h, by
        have hswap : (⟨s(v, u), Sym2.eq_swap ▸ h⟩ : T.edgeFinset) = ⟨s(u, v), h⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hswap]; exact hx⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ => T.loopless.irrefl v (SimpleGraph.mem_edgeFinset.mp h)⟩ }
  have hK_le : K ≤ T := fun _ _ ⟨h, _⟩ => SimpleGraph.mem_edgeFinset.mp h
  have hK_acyc : K.IsAcyclic := fun _ p hp =>
    hT (p.mapLe hK_le) (hp.map (f := SimpleGraph.Hom.ofLE hK_le) fun _ _ h => h)
  have hdeg_even : ∀ v : Fin n, K.degree v % 2 = 0 := by
    intro v
    let Dv : Finset (Dart H) :=
      Finset.univ.filter fun d => d.vertex = v.val ∧ x d.1 = true
    have hpar : H.vertexParity x v.val = decide (Dv.card % 2 = 1) := by
      rw [← bool_sum_const_true Dv]
      simp only [Graph.vertexParity, Dv, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hv : d.vertex = v.val <;> cases hx : x d.1 <;> simp [hv, bool_zero_eq_false]
    have hDv_even : Dv.card % 2 = 0 := by
      have h0 : H.vertexParity x v.val = false := hEven v.val
      rw [hpar] at h0
      have hne : Dv.card % 2 ≠ 1 := by simpa using h0
      omega
    have hcard_eq : (K.neighborFinset v).card = Dv.card := by
      refine Finset.card_bij
        (fun w hw =>
          have hadj : K.Adj v w := (SimpleGraph.mem_neighborFinset K v w).mp hw
          let e : T.edgeFinset := ⟨s(v, w), hadj.1⟩
          if Dart.vertex (G := H) (eT e, false) = v.val then (eT e, false) else (eT e, true))
        ?_ ?_ ?_
      · intro w hw
        have hadj : K.Adj v w := (SimpleGraph.mem_neighborFinset K v w).mp hw
        let e : T.edgeFinset := ⟨s(v, w), hadj.1⟩
        have hx : x (eT e) = true := hadj.2
        have hend := heT_end e v w rfl
        rw [Finset.mem_filter]
        dsimp only
        split_ifs with h1
        · exact ⟨Finset.mem_univ _, h1, hx⟩
        · rcases hend with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact absurd h1' h1
          · exact ⟨Finset.mem_univ _, h2', hx⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 : K.Adj v w₁ := (SimpleGraph.mem_neighborFinset K v w₁).mp hw₁
        have h2 : K.Adj v w₂ := (SimpleGraph.mem_neighborFinset K v w₂).mp hw₂
        have hf : (if Dart.vertex (G := H) (eT ⟨s(v, w₁), h1.1⟩, false) = v.val
            then (eT ⟨s(v, w₁), h1.1⟩, false) else (eT ⟨s(v, w₁), h1.1⟩, true)).1 =
            (if Dart.vertex (G := H) (eT ⟨s(v, w₂), h2.1⟩, false) = v.val
            then (eT ⟨s(v, w₂), h2.1⟩, false) else (eT ⟨s(v, w₂), h2.1⟩, true)).1 :=
          congrArg Prod.fst heq
        have heT_eq : eT ⟨s(v, w₁), h1.1⟩ = eT ⟨s(v, w₂), h2.1⟩ := by
          split_ifs at hf <;> exact hf
        have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val (eT.injective heT_eq)
        rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (K.ne_of_adj h2)
      · intro d hd
        obtain ⟨_, hdv, hdx⟩ := Finset.mem_filter.mp hd
        obtain ⟨e, he⟩ := hsupp d.1 hdx
        obtain ⟨⟨a, b⟩, hab'⟩ := Quot.exists_rep e.val
        have hab : e.val = s(a, b) := hab'.symm
        have hadjT : T.Adj a b := SimpleGraph.mem_edgeFinset.mp (hab ▸ e.property)
        have hne_ab : a ≠ b := T.ne_of_adj hadjT
        have hend := heT_end e a b hab
        have hpair : (a = v ∨ b = v) := by
          rcases d with ⟨i, side⟩
          dsimp at he hdv
          subst he
          rcases side <;> rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Fin.ext (h1.symm.trans hdv))
          · exact Or.inr (Fin.ext (h1.symm.trans hdv))
          · exact Or.inr (Fin.ext (h2.symm.trans hdv))
          · exact Or.inl (Fin.ext (h2.symm.trans hdv))
        have hw_ex : ∃ w : Fin n, s(v, w) = e.val := by
          rcases hpair with rfl | rfl
          · exact ⟨b, hab.symm⟩
          · exact ⟨a, Sym2.eq_swap.trans hab.symm⟩
        obtain ⟨w, hw_eq⟩ := hw_ex
        have hvw : K.Adj v w :=
          ⟨hw_eq ▸ e.property, by convert hdx using 2; exact he ▸ congrArg eT (Subtype.ext hw_eq)⟩
        refine ⟨w, (SimpleGraph.mem_neighborFinset K v w).mpr hvw, ?_⟩
        have he_sub : (⟨s(v, w), hvw.1⟩ : T.edgeFinset) = e := Subtype.ext hw_eq
        have hend' := heT_end ⟨s(v, w), hvw.1⟩ v w rfl
        have hne_vw : v.val ≠ w.val := Fin.val_ne_of_ne (K.ne_of_adj hvw)
        rcases d with ⟨i, side⟩
        dsimp at he hdv ⊢
        have hi_eq : eT ⟨s(v, w), hvw.1⟩ = i := by rw [he_sub, he]
        split_ifs with h0
        · refine Prod.ext hi_eq ?_
          cases side
          · rfl
          · exfalso
            rcases hend' with ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [hi_eq] at h2; exact hne_vw (hdv.symm.trans h2)
            · exact hne_vw (h0.symm.trans h1)
        · refine Prod.ext hi_eq ?_
          cases side
          · exfalso
            rw [hi_eq] at h0; exact h0 hdv
          · rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard_eq]
    exact hDv_even
  intro i
  by_contra hi
  have hxt : x i = true := by cases h : x i <;> simp_all
  obtain ⟨e, he⟩ := hsupp i hxt
  obtain ⟨⟨u, v⟩, huv'⟩ := Quot.exists_rep e.val
  have huv : e.val = s(u, v) := huv'.symm
  have hKuv : K.Adj u v :=
    ⟨huv ▸ e.property, by convert hxt using 2; exact he ▸ congrArg eT (Subtype.ext huv.symm)⟩
  let c := K.connectedComponentMk u
  have htree : c.toSimpleGraph.IsTree := hK_acyc.isTree_connectedComponent c
  have hu_mem : u ∈ c.supp := rfl
  have hv_mem : v ∈ c.supp := (SimpleGraph.ConnectedComponent.sound hKuv.reachable).symm
  have : Nontrivial c.supp := ⟨⟨⟨u, hu_mem⟩, ⟨v, hv_mem⟩,
    fun h => K.ne_of_adj hKuv (congrArg Subtype.val h)⟩⟩
  have hmin : c.toSimpleGraph.minDegree = 1 := htree.minDegree_eq_one_of_nontrivial
  obtain ⟨z, hz⟩ := c.toSimpleGraph.exists_minimal_degree_vertex
  rw [hmin] at hz
  have hdeg_eq : c.toSimpleGraph.degree z = K.degree z.val := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      exact (SimpleGraph.mem_neighborFinset K z.val y.val).mpr
        ((SimpleGraph.mem_neighborFinset c.toSimpleGraph z y).mp hy)
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro w hw
      have hzw : K.Adj z.val w := (SimpleGraph.mem_neighborFinset K z.val w).mp hw
      have hwc : w ∈ c.supp :=
        (SimpleGraph.ConnectedComponent.sound hzw.reachable).symm.trans z.property
      exact ⟨⟨w, hwc⟩, (SimpleGraph.mem_neighborFinset c.toSimpleGraph z ⟨w, hwc⟩).mpr hzw, rfl⟩
  have hev := hdeg_even z.val
  rw [← hdeg_eq, ← hz] at hev
  omega

/-- Edge-incidence parity along a simple path (nodup edge list) cancels at internal vertices and
leaves only the two endpoints. -/
private lemma walk_edge_parity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (hnd : q.edges.Nodup) (w : V) :
    (∑ e ∈ q.edges.toFinset, (if w ∈ e then true else (0 : Bool))) =
      (if a = w then true else (0 : Bool)) + (if b = w then true else (0 : Bool)) := by
  induction q with
  | nil =>
    simp [bool_add_self, bool_zero_eq_false]
  | @cons u v z huv q' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    have hnot : s(u, v) ∉ q'.edges.toFinset := by
      simpa [List.mem_toFinset] using hnd.1
    have hto : (s(u, v) :: q'.edges).toFinset = insert s(u, v) q'.edges.toFinset := by
      ext e; simp
    rw [SimpleGraph.Walk.edges_cons, hto, Finset.sum_insert hnot, ih hnd.2]
    have hne : u ≠ v := G.ne_of_adj huv
    have hpair : (if w ∈ s(u, v) then true else (0 : Bool)) =
        (if u = w then true else (0 : Bool)) + (if v = w then true else (0 : Bool)) := by
      by_cases hwu : u = w <;> by_cases hwv : v = w
      · exact absurd (hwu.trans hwv.symm) hne
      · subst hwu; simp [hwv]
      · subst hwv; simp [hwu]
      · have hnotmem : w ∉ s(u, v) := by
          simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm hwu, Ne.symm hwv⟩
        simp [hwu, hwv, hnotmem]
    rw [hpair, add_assoc, ← add_assoc (if v = w then true else (0 : Bool)),
      bool_add_self, ← bool_zero_eq_false, zero_add]

/-- Every fundamental cycle (a non-tree edge plus the unique tree path between its endpoints) is
`VertexEven`, including when the non-tree edge is a loop or parallel to a tree edge. -/
private lemma fundCycle_vertexEven {n : ℕ} (T : SimpleGraph (Fin n)) [Fintype T.edgeSet] (H : Graph)
    (hH_lt : ∀ d : Dart H, d.vertex < n)
    (eT : T.edgeFinset ↪ Fin H.edges.length)
    (heT_end : ∀ e : T.edgeFinset, ∀ u v : Fin n, e.val = s(u, v) →
      (Dart.vertex (G := H) (eT e, false) = u.val ∧
        Dart.vertex (G := H) (eT e, true) = v.val) ∨
      (Dart.vertex (G := H) (eT e, false) = v.val ∧
        Dart.vertex (G := H) (eT e, true) = u.val))
    (i : Fin H.edges.length) (hi : ∀ e : T.edgeFinset, eT e ≠ i)
    (p : T.Path ⟨Dart.vertex (G := H) (i, false), hH_lt (i, false)⟩
      ⟨Dart.vertex (G := H) (i, true), hH_lt (i, true)⟩) :
    H.VertexEven (fun j =>
      decide (j = i ∨ ∃ e : T.edgeFinset, eT e = j ∧ e.val ∈ p.1.edges)) := by
  classical
  intro w
  let x : Fin H.edges.length → Bool := fun j =>
    decide (j = i ∨ ∃ e : T.edgeFinset, eT e = j ∧ e.val ∈ p.1.edges)
  rw [vertexParity_eq_sum_edges]
  by_cases hw : w < n
  · let wF : Fin n := ⟨w, hw⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hxi : x i = true := by simp [x]
    have hterm_i : (if x i = true then
        (if Dart.vertex (G := H) (i, false) = w then true else (0 : Bool)) +
        (if Dart.vertex (G := H) (i, true) = w then true else (0 : Bool)) else 0) =
        (if (⟨Dart.vertex (G := H) (i, false), hH_lt (i, false)⟩ : Fin n) = wF
          then true else (0 : Bool)) +
        (if (⟨Dart.vertex (G := H) (i, true), hH_lt (i, true)⟩ : Fin n) = wF
          then true else (0 : Bool)) := by
      simp [hxi, wF, Fin.ext_iff]
    rw [hterm_i]
    have hrest : (∑ j ∈ Finset.univ.erase i,
        if x j = true then
          (if Dart.vertex (G := H) (j, false) = w then true else (0 : Bool)) +
          (if Dart.vertex (G := H) (j, true) = w then true else (0 : Bool))
        else (0 : Bool)) =
        ∑ e ∈ p.1.edges.toFinset, (if wF ∈ e then true else (0 : Bool)) := by
      let S : Finset (Fin H.edges.length) :=
        (Finset.univ.erase i).filter fun j => x j = true
      have h1 : (∑ j ∈ Finset.univ.erase i,
          if x j = true then
            (if Dart.vertex (G := H) (j, false) = w then true else (0 : Bool)) +
            (if Dart.vertex (G := H) (j, true) = w then true else (0 : Bool))
          else (0 : Bool)) =
          ∑ j ∈ S,
            ((if Dart.vertex (G := H) (j, false) = w then true else (0 : Bool)) +
             (if Dart.vertex (G := H) (j, true) = w then true else (0 : Bool))) := by
        rw [Finset.sum_filter]
      rw [h1]
      have hex_S : ∀ j ∈ S, ∃ e : T.edgeFinset, eT e = j ∧ e.val ∈ p.1.edges := by
        intro j hj
        obtain ⟨hj_ne, hj_x⟩ := Finset.mem_filter.mp hj
        have hne : j ≠ i := Finset.ne_of_mem_erase hj_ne
        have hcond : j = i ∨ ∃ e : T.edgeFinset, eT e = j ∧ e.val ∈ p.1.edges := by
          simpa only [x, decide_eq_true_eq] using hj_x
        exact hcond.resolve_left hne
      refine Finset.sum_bij (fun j hj => (hex_S j hj).choose.val) ?_ ?_ ?_ ?_
      · intro j hj
        exact List.mem_toFinset.mpr (hex_S j hj).choose_spec.2
      · intro j₁ hj₁ j₂ hj₂ heq
        have hs1 := (hex_S j₁ hj₁).choose_spec
        have hs2 := (hex_S j₂ hj₂).choose_spec
        rw [← hs1.1, ← hs2.1, Subtype.ext heq]
      · intro e he
        have he_mem : e ∈ p.1.edges := List.mem_toFinset.mp he
        have heT : e ∈ T.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.Walk.edges_subset_edgeSet p.1 he_mem)
        let e' : T.edgeFinset := ⟨e, heT⟩
        have hj_S : eT e' ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi e', Finset.mem_univ _⟩, ?_⟩
          simp only [x, decide_eq_true_eq]
          exact Or.inr ⟨e', rfl, he_mem⟩
        refine ⟨eT e', hj_S, ?_⟩
        exact congrArg Subtype.val (eT.injective (hex_S (eT e') hj_S).choose_spec.1)
      · intro j hj
        let e' : T.edgeFinset := (hex_S j hj).choose
        have hs : eT e' = j ∧ e'.val ∈ p.1.edges := (hex_S j hj).choose_spec
        obtain ⟨⟨a, b⟩, hab'⟩ := Quot.exists_rep e'.val
        have hab : e'.val = s(a, b) := hab'.symm
        have hne_ab : a ≠ b := T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hab ▸ e'.property))
        have hend := heT_end e' a b hab
        rw [hs.1] at hend
        have hpair : (if Dart.vertex (G := H) (j, false) = w then true else (0 : Bool)) +
            (if Dart.vertex (G := H) (j, true) = w then true else (0 : Bool)) =
            (if a = wF then true else (0 : Bool)) + (if b = wF then true else (0 : Bool)) := by
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; simp [wF, Fin.ext_iff]
          · rw [h1, h2]; simp [wF, Fin.ext_iff, add_comm]
        rw [hpair, hab]
        by_cases ha : a = wF <;> by_cases hb : b = wF
        · exact absurd (ha.trans hb.symm) hne_ab
        · subst ha; simp [hb]
        · subst hb; simp [ha]
        · have hnm : wF ∉ s(a, b) := by
            simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm ha, Ne.symm hb⟩
          simp [ha, hb, hnm]
    rw [hrest, walk_edge_parity p.1 p.2.edges_nodup wF, bool_add_self]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : Dart.vertex (G := H) (j, false) ≠ w := fun h => hw (h ▸ hH_lt (j, false))
    have h2 : Dart.vertex (G := H) (j, true) ≠ w := fun h => hw (h ▸ hH_lt (j, true))
    split_ifs <;> simp_all

/-! ### 2. Connectedness of Face Coloring and the Fundamental Cycle Lemma -/

private lemma face_eq_rotate_reverse {H : Graph} (r : RotationSystem H) (d : Dart H) :
    (Quotient.mk _ (r.rotate d).reverse : r.Face) = Quotient.mk _ d := by
  have hnext : r.faceNext (r.rotate d).reverse = d := by
    simp [RotationSystem.faceNext, Dart.reversal]
  have h := r.face_eq_next (r.rotate d).reverse
  rw [hnext] at h
  exact h.symm

/-- On a connected listed graph `H` with declared endpoints, any face coloring whose face boundary
vanishes on every edge is constant. -/
private lemma face_constant_of_faceBoundary_false {H : Graph} (r : RotationSystem H)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hconn : ∀ u ∈ H.vertices, ∀ v ∈ H.vertices, RotationCertificate.SameComponent H u v)
    (q : r.Face → Bool) (hq : ∀ i, r.faceBoundary q i = false) :
    ∀ f₁ f₂ : r.Face, q f₁ = q f₂ := by
  classical
  have hrev : ∀ d : Dart H, q (Quotient.mk _ d.reverse) = q (Quotient.mk _ d) := by
    intro d
    have hb := r.faceBoundary_dart q d
    rw [hq d.1] at hb
    exact (bool_eq_of_xor_false hb.symm).symm
  have hrot : ∀ d : Dart H, q (Quotient.mk _ (r.rotate d)) = q (Quotient.mk _ d) := by
    intro d
    rw [← hrev (r.rotate d), face_eq_rotate_reverse]
  have hsame_v : ∀ d e : Dart H, d.vertex = e.vertex →
      q (Quotient.mk _ d) = q (Quotient.mk _ e) := by
    intro d e hde
    have hsc : r.rotate.SameCycle d e := (r.sameCycle_iff d e).mpr hde
    obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq
    clear hsc hde
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hrot]
      exact ih
  let spin : ℕ → Bool := fun v =>
    if h : ∃ d : Dart H, d.vertex = v then q (Quotient.mk _ h.choose) else false
  have hspin_dart : ∀ d : Dart H, spin d.vertex = q (Quotient.mk _ d) := by
    intro d
    have hex : ∃ e : Dart H, e.vertex = d.vertex := ⟨d, rfl⟩
    simp only [spin, dite_eq_left hex]
    exact hsame_v _ d hex.choose_spec
  have hspin_adj : ∀ u v : {x // x ∈ H.vertices}, H.induced.Adj u v → spin u.val = spin v.val := by
    intro u v huv
    rcases huv.2 with hmem | hmem
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      have h0 : Dart.vertex (G := H) (⟨k, hk⟩, false) = u.val := by
        rw [dart_vertex_false]; exact congrArg Prod.fst hget
      have h1 : Dart.vertex (G := H) (⟨k, hk⟩, true) = v.val := by
        rw [dart_vertex_true]; exact congrArg Prod.snd hget
      rw [← h0, ← h1, hspin_dart, hspin_dart]
      exact (hrev (⟨k, hk⟩, false)).symm
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      have h0 : Dart.vertex (G := H) (⟨k, hk⟩, false) = v.val := by
        rw [dart_vertex_false]; exact congrArg Prod.fst hget
      have h1 : Dart.vertex (G := H) (⟨k, hk⟩, true) = u.val := by
        rw [dart_vertex_true]; exact congrArg Prod.snd hget
      rw [← h0, ← h1, hspin_dart, hspin_dart]
      exact hrev (⟨k, hk⟩, false)
  have hspin_reach : ∀ u v : {x // x ∈ H.vertices},
      H.induced.Reachable u v → spin u.val = spin v.val := by
    rintro u v ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hspin_adj _ _ hadj).trans ih
  intro f₁ f₂
  induction f₁ using Quotient.inductionOn with
  | _ d₁ =>
    induction f₂ using Quotient.inductionOn with
    | _ d₂ =>
      rw [← hspin_dart d₁, ← hspin_dart d₂]
      exact hspin_reach ⟨d₁.vertex, RotationSystem.vertex_mem hH d₁⟩
        ⟨d₂.vertex, RotationSystem.vertex_mem hH d₂⟩
        (hconn _ (RotationSystem.vertex_mem hH d₁) _ (RotationSystem.vertex_mem hH d₂)).2.2

/-- **Lipton–Tarjan Fundamental Cycle Lemma**: a connected planar graph on `n ≥ 3` vertices with
a spanning tree `T` of radius `R` from `r₀` and vertex weights `< 1 / 3` summing to `≤ 1` has a
`(2/3, 2/3)` separator `C` of size `≤ 2 R + 1` with `|C \ {r₀}| ≤ 2 R`. -/
theorem fundamental_cycle_separator {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hG : IsPlanarGraph G) (hconn : G.Connected)
    (T : SimpleGraph (Fin n)) (hTG : T ≤ G) (hT : T.IsTree) (r₀ : Fin n) (R : ℕ)
    (hR : ∀ v : Fin n, T.dist r₀ v ≤ R)
    (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) (hW : ∑ v, w v ≤ 1) (hmax : ∀ v, w v < 1 / 3) :
    ∃ A B C : Finset (Fin n),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
      (∑ v ∈ A, w v) ≤ 2 / 3 ∧ (∑ v ∈ B, w v) ≤ 2 / 3 ∧
      C.card ≤ 2 * R + 1 ∧ (C.erase r₀).card ≤ 2 * R ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  obtain ⟨rG, hrG⟩ := (isPlanarGraph_iff_exists_rotationSystem G).mp hG
  obtain ⟨H, r, hHv, ⟨extra, hHe⟩, hHdecl, hr, hface_le⟩ :=
    exists_triangulation_of_connected rG (toListedGraph_endpoints_declared G) hrG
  let LG := toListedGraph G
  have hH_lt : ∀ d : Dart H, d.vertex < n := by
    intro d
    have hmem : d.vertex ∈ H.vertices := RotationSystem.vertex_mem hHdecl d
    rw [hHv] at hmem
    exact (mem_toListedGraph_vertices G d.vertex).mp hmem
  have hH_conn : ∀ u ∈ H.vertices, ∀ v ∈ H.vertices, RotationCertificate.SameComponent H u v := by
    intro u hu v hv
    have hu' : u < n := (mem_toListedGraph_vertices G u).mp (hHv ▸ hu)
    have hv' : v < n := (mem_toListedGraph_vertices G v).mp (hHv ▸ hv)
    have hLG_sc : RotationCertificate.SameComponent LG u v :=
      (sameComponent_toListedGraph_iff G ⟨u, hu'⟩ ⟨v, hv'⟩).mpr (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)
    refine ⟨hu, hv, ?_⟩
    obtain ⟨p⟩ := hLG_sc.2.2
    let f_ind : LG.induced →g H.induced :=
      { toFun := fun x => ⟨x.val, by rw [hHv]; exact x.property⟩
        map_rel' := fun {a b} hab => by
          refine ⟨hab.1, ?_⟩
          rcases hab.2 with h1 | h2
          · exact Or.inl (hHe ▸ List.mem_append_left extra h1)
          · exact Or.inr (hHe ▸ List.mem_append_left extra h2) }
    exact ⟨p.map f_ind⟩
  -- Embed each edge of `T` into `Fin H.edges.length`.
  have hex_edge : ∀ e : T.edgeFinset, ∃ i : Fin H.edges.length,
      s((⟨Dart.vertex (G := H) (i, false), hH_lt (i, false)⟩ : Fin n),
        ⟨Dart.vertex (G := H) (i, true), hH_lt (i, true)⟩) = e.val := by
    intro e
    obtain ⟨⟨a, b⟩, hab'⟩ := Quot.exists_rep e.val
    have hab : e.val = s(a, b) := hab'.symm
    have hTab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp (hab ▸ e.property)
    have hGab : G.Adj a b := hTG hTab
    have hne : a.val ≠ b.val := Fin.val_ne_of_ne (T.ne_of_adj hTab)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (a.val, b.val) ∈ H.edges :=
        hHe ▸ List.mem_append_left extra
          ((mem_toListedGraph_edges G (a.val, b.val)).mpr ⟨a.isLt, b.isLt, hlt, hGab⟩)
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, hk⟩, ?_⟩
      have h0 : Dart.vertex (G := H) (⟨k, hk⟩, false) = a.val := by
        rw [dart_vertex_false]; exact congrArg Prod.fst hget
      have h1 : Dart.vertex (G := H) (⟨k, hk⟩, true) = b.val := by
        rw [dart_vertex_true]; exact congrArg Prod.snd hget
      rw [hab]; congr 1 <;> exact Fin.ext (by assumption)
    · have hmem : (b.val, a.val) ∈ H.edges :=
        hHe ▸ List.mem_append_left extra
          ((mem_toListedGraph_edges G (b.val, a.val)).mpr ⟨b.isLt, a.isLt, hgt, hGab.symm⟩)
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, hk⟩, ?_⟩
      have h0 : Dart.vertex (G := H) (⟨k, hk⟩, false) = b.val := by
        rw [dart_vertex_false]; exact congrArg Prod.fst hget
      have h1 : Dart.vertex (G := H) (⟨k, hk⟩, true) = a.val := by
        rw [dart_vertex_true]; exact congrArg Prod.snd hget
      rw [hab, Sym2.eq_swap]; congr 1 <;> exact Fin.ext (by assumption)
  let eTFun : T.edgeFinset → Fin H.edges.length := fun e => (hex_edge e).choose
  let eT : T.edgeFinset ↪ Fin H.edges.length :=
    ⟨eTFun, fun e₁ e₂ h => by
      have h1 : s((⟨Dart.vertex (G := H) (eTFun e₁, false), hH_lt (eTFun e₁, false)⟩ : Fin n),
          ⟨Dart.vertex (G := H) (eTFun e₁, true), hH_lt (eTFun e₁, true)⟩) = e₁.val :=
        (hex_edge e₁).choose_spec
      have h2 : s((⟨Dart.vertex (G := H) (eTFun e₂, false), hH_lt (eTFun e₂, false)⟩ : Fin n),
          ⟨Dart.vertex (G := H) (eTFun e₂, true), hH_lt (eTFun e₂, true)⟩) = e₂.val :=
        (hex_edge e₂).choose_spec
      rw [h] at h1
      exact Subtype.ext (h1.symm.trans h2)⟩
  have heT_end : ∀ e : T.edgeFinset, ∀ u v : Fin n, e.val = s(u, v) →
      (Dart.vertex (G := H) (eT e, false) = u.val ∧
        Dart.vertex (G := H) (eT e, true) = v.val) ∨
      (Dart.vertex (G := H) (eT e, false) = v.val ∧
        Dart.vertex (G := H) (eT e, true) = u.val) := by
    intro e u v huv
    have hspec : s((⟨Dart.vertex (G := H) (eT e, false), hH_lt (eT e, false)⟩ : Fin n),
        ⟨Dart.vertex (G := H) (eT e, true), hH_lt (eT e, true)⟩) = s(u, v) :=
      (hex_edge e).choose_spec.trans huv
    rcases Sym2.eq_iff.mp hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
  have hT_edges : T.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hH_edges_ge : n - 1 ≤ H.edges.length := by
    have := Fintype.card_le_of_injective eT eT.injective
    simp only [Fintype.card_coe, Fintype.card_fin] at this
    omega
  have hH_pos : 0 < H.edges.length := by omega
  let d₀ : Dart H := (⟨0, hH_pos⟩, false)
  let _ : Fintype r.Face := Fintype.ofFinite r.Face
  have : Nonempty r.Face := ⟨Quotient.mk _ d₀⟩
  have heuler : n + Fintype.card r.Face = H.edges.length + 2 := by
    have h := (r.numericalGenusZero_iff_connected_euler hHdecl hH_conn d₀).mp hr
    have hv_set : H.vertices.toFinset = Finset.range n := by
      ext x
      rw [List.mem_toFinset, hHv, mem_toListedGraph_vertices G, Finset.mem_range]
    have hv_card : H.vertices.toFinset.card = n := by rw [hv_set, Finset.card_range]
    rw [hv_card, Nat.card_eq_fintype_card] at h
    exact h
  let E_NT : Finset (Fin H.edges.length) :=
    Finset.univ.filter fun i => ∀ e : T.edgeFinset, eT e ≠ i
  have hE_NT_card : E_NT.card + 1 = Fintype.card r.Face := by
    let E_T : Finset (Fin H.edges.length) := Finset.univ.image eT
    have hE_T_card : E_T.card = T.edgeFinset.card := by
      rw [Finset.card_image_of_injective _ eT.injective, Finset.card_univ, Fintype.card_coe]
    have hcomp : E_NT = Finset.univ \ E_T := by
      ext i
      simp only [E_NT, E_T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_image, not_exists]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hE_T_card]
    omega
  -- Define the cotree `Tstar` on `r.Face` using non-tree edges `E_NT`.
  let faceOf : Dart H → r.Face := fun d => Quotient.mk _ d
  let Tstar : SimpleGraph r.Face :=
    { Adj := fun f₁ f₂ => f₁ ≠ f₂ ∧ ∃ i ∈ E_NT,
        (faceOf (i, false) = f₁ ∧ faceOf (i, true) = f₂) ∨
        (faceOf (i, false) = f₂ ∧ faceOf (i, true) = f₁)
      symm := ⟨fun f₁ f₂ ⟨hne, i, hi, h⟩ => ⟨hne.symm, i, hi, h.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hTstar_conn : Tstar.Connected := by
    refine SimpleGraph.Connected.mk fun f₁ f₂ => ?_
    by_contra hnr
    let q : r.Face → Bool := fun f => decide (Tstar.Reachable f₁ f)
    have hbd_NT : ∀ i ∈ E_NT, r.faceBoundary q i = false := by
      intro i hi
      have hsame : Tstar.Reachable f₁ (faceOf (i, false)) ↔
          Tstar.Reachable f₁ (faceOf (i, true)) := by
        by_cases heq : faceOf (i, false) = faceOf (i, true)
        · rw [heq]
        · have hadj : Tstar.Adj (faceOf (i, false)) (faceOf (i, true)) :=
            ⟨heq, i, hi, Or.inl ⟨rfl, rfl⟩⟩
          exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      simp only [RotationSystem.faceBoundary, q, faceOf] at hsame ⊢
      by_cases h : Tstar.Reachable f₁ (Quotient.mk _ (i, false))
      · simp [h, hsame.mp h]
      · simp [h, mt hsame.mpr h]
    have hbd_zero : ∀ i, r.faceBoundary q i = false := by
      refine not_vertexEven_supported_on_acyclic T hT.isAcyclic H eT heT_end (r.faceBoundary q)
        (r.vertexEven_faceBoundary q) ?_
      intro i hi
      by_contra hnot
      push Not at hnot
      have hi_NT : i ∈ E_NT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      exact absurd (hbd_NT i hi_NT) (by rw [hi]; decide)
    have hconst := face_constant_of_faceBoundary_false r hHdecl hH_conn q hbd_zero f₁ f₂
    have hq1 : q f₁ = true := by simp [q]
    have hq2 : q f₂ = false := by simp [q, hnr]
    rw [hq1, hq2] at hconst
    exact Bool.noConfusion hconst
  -- Show `|E(Tstar)| ≤ |E_NT| = |F| - 1`, hence `Tstar.IsTree` and each `i ∈ E_NT` gives a unique
  -- edge of `Tstar`!
  let edgeOf : Fin H.edges.length → Sym2 r.Face := fun i => s(faceOf (i, false), faceOf (i, true))
  have hTstar_sub : Tstar.edgeFinset ⊆ E_NT.image edgeOf := by
    intro e he
    obtain ⟨⟨f₁, f₂⟩, heq⟩ := Quot.exists_rep e
    change s(f₁, f₂) = e at heq
    subst heq
    obtain ⟨_, i, hi, h⟩ := SimpleGraph.mem_edgeFinset.mp he
    refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [edgeOf, h1, h2]
    · simp [edgeOf, h1, h2, Sym2.eq_swap]
  have hTstar_le : Tstar.edgeFinset.card ≤ E_NT.card :=
    (Finset.card_le_card hTstar_sub).trans Finset.card_image_le
  have hTstar_ge : Fintype.card r.Face ≤ Tstar.edgeFinset.card + 1 := by
    have h := hTstar_conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h
    exact h
  have hTstar_card : Tstar.edgeFinset.card = E_NT.card := by omega
  have hTstar_tree : Tstar.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact ⟨hTstar_conn, by omega⟩
  have hTstar_eq_img : Tstar.edgeFinset = E_NT.image edgeOf :=
    Finset.eq_of_subset_of_card_le hTstar_sub (Finset.card_image_le.trans (by omega))
  have hedgeOf_inj : Set.InjOn edgeOf E_NT := by
    have hcard_img : (E_NT.image edgeOf).card = E_NT.card := by rw [← hTstar_eq_img, hTstar_card]
    exact Finset.injOn_of_card_image_eq hcard_img
  have hNT_adj : ∀ i ∈ E_NT, Tstar.Adj (faceOf (i, false)) (faceOf (i, true)) := by
    intro i hi
    have hmem : edgeOf i ∈ Tstar.edgeFinset := hTstar_eq_img ▸ Finset.mem_image_of_mem edgeOf hi
    exact SimpleGraph.mem_edgeFinset.mp hmem
  -- Check `Fintype.card r.Face ≥ 2` (so centroid `f₀` has `≥ 1` neighbor in `Tstar`).
  have hFace_ge2 : 2 ≤ Fintype.card r.Face := by
    have hsum_orb : ∑ f : r.Face, faceOrbitSize r f = 2 * H.edges.length := by
      have hpart : (Finset.univ : Finset (Dart H)).card =
          ∑ f : r.Face, (Finset.univ.filter fun d : Dart H => faceOf d = f).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext d; simp
        · intro a _ b _ hab
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (h1.symm.trans h2)
      have hcard_dart : (Finset.univ : Finset (Dart H)).card = 2 * H.edges.length := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring
      have hsum_eq : ∑ f : r.Face, (Finset.univ.filter fun d : Dart H => faceOf d = f).card =
          ∑ f : r.Face, faceOrbitSize r f :=
        Finset.sum_congr rfl fun f _ => card_filter_face_eq_faceOrbitSize r f
      omega
    have hle3 : ∑ f : r.Face, faceOrbitSize r f ≤ 3 * Fintype.card r.Face := by
      calc ∑ f : r.Face, faceOrbitSize r f ≤ ∑ _f : r.Face, 3 :=
            Finset.sum_le_sum fun f _ => hface_le f
        _ = 3 * Fintype.card r.Face := by simp [mul_comm]
    omega
  -- Pick one incident dart `homeDart v` for each `v : Fin n` and define face weights `W`.
  have hex_home : ∀ v : Fin n, ∃ d : Dart H, d.vertex = v.val := by
    intro v
    have hother : ∃ u : Fin n, u ≠ v := by
      by_cases hv0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => hv0 (congrArg Fin.val h.symm)⟩
    obtain ⟨u, huv⟩ := hother
    obtain ⟨p⟩ := hconn v u
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ z _ hvz _ =>
      have hne : v.val ≠ z.val := Fin.val_ne_of_ne (G.ne_of_adj hvz)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (v.val, z.val) ∈ H.edges :=
          hHe ▸ List.mem_append_left extra
            ((mem_toListedGraph_edges G (v.val, z.val)).mpr ⟨v.isLt, z.isLt, hlt, hvz⟩)
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨(⟨k, hk⟩, false), by rw [dart_vertex_false]; exact congrArg Prod.fst hget⟩
      · have hmem : (z.val, v.val) ∈ H.edges :=
          hHe ▸ List.mem_append_left extra
            ((mem_toListedGraph_edges G (z.val, v.val)).mpr ⟨z.isLt, v.isLt, hgt, hvz.symm⟩)
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨(⟨k, hk⟩, true), by rw [dart_vertex_true]; exact congrArg Prod.snd hget⟩
  let homeDart : Fin n → Dart H := fun v => (hex_home v).choose
  have hhome_v : ∀ v : Fin n, (homeDart v).vertex = v.val := fun v => (hex_home v).choose_spec
  let homeFace : Fin n → r.Face := fun v => faceOf (homeDart v)
  let W : r.Face → ℝ := fun f => ∑ v ∈ Finset.univ.filter (fun v => homeFace v = f), w v
  have hW_nn : ∀ f, 0 ≤ W f := fun f => Finset.sum_nonneg fun v _ => hw v
  have hW_sum : ∑ f : r.Face, W f = ∑ v : Fin n, w v := by
    simp only [W]
    rw [← Finset.sum_biUnion]
    · congr 1; ext v; simp
    · intro a _ b _ hab
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (h1.symm.trans h2)
  -- Find a centroid face `f₀` of the cotree `Tstar`.
  obtain ⟨f₀, hf₀_cen⟩ := exists_tree_centroid Tstar hTstar_tree W hW_nn 1 (hW_sum ▸ hW)
  -- For each neighbor `f' ∈ Tstar.neighborFinset f₀`, find its unique dart `d` in `f₀` with
  -- `d.1 ∈ E_NT` and `faceOf d.reverse = f'`.
  let N : Finset r.Face := Tstar.neighborFinset f₀
  have hN_ex : ∀ f' ∈ N, ∃ d : Dart H, d.1 ∈ E_NT ∧ faceOf d = f₀ ∧ faceOf d.reverse = f' := by
    intro f' hf'
    obtain ⟨_, i, hi, h⟩ := (SimpleGraph.mem_neighborFinset Tstar f₀ f').mp hf'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(i, false), hi, h1, h2⟩
    · exact ⟨(i, true), hi, h2, h1⟩
  choose dartOf hdart_NT hdart_f0 hdart_rev using hN_ex
  -- Show `N.card ≤ 3` (since `f' ↦ dartOf f'` injects into the face orbit of `f₀`, of size `≤ 3`).
  have hN_card_le : N.card ≤ 3 := by
    let orb0 : Finset (Dart H) := Finset.univ.filter fun d => faceOf d = f₀
    have hcard_le : N.card ≤ orb0.card := by
      refine Finset.card_le_card_of_injOn (fun f' => if h : f' ∈ N then dartOf f' h else d₀)
        ?_ ?_
      · intro f' hf'
        have hf'N : f' ∈ N := Finset.mem_coe.mp hf'
        rw [Finset.mem_coe, Finset.mem_filter]
        simp only [dite_eq_left hf'N, Finset.mem_univ, true_and]
        exact hdart_f0 f' hf'N
      · intro a ha b hb heq
        have haN : a ∈ N := Finset.mem_coe.mp ha
        have hbN : b ∈ N := Finset.mem_coe.mp hb
        simp only [dite_eq_left haN, dite_eq_left hbN] at heq
        rw [← hdart_rev a haN, ← hdart_rev b hbN, heq]
    exact (hcard_le.trans_eq (card_filter_face_eq_faceOrbitSize r f₀)).trans (hface_le f₀)
  have hN_pos : 1 ≤ N.card := by
    have hex_ne : ∃ f' : r.Face, f' ≠ f₀ := by
      by_contra h
      push Not at h
      have hcard1 : Fintype.card r.Face ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b; rw [h a, h b]
      omega
    obtain ⟨f', hf'⟩ := hex_ne
    obtain ⟨p⟩ := hTstar_conn f₀ f'
    cases p with
    | nil => exact absurd rfl hf'
    | @cons _ z _ hfz _ =>
      exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset Tstar f₀ z).mpr hfz⟩
  have hpart_f0 : insert f₀ (N.biUnion fun g => treeBranch Tstar f₀ g) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hx : x = f₀
    · exact Or.inl hx
    · right
      let px := (hTstar_conn f₀ x).some.toPath
      cases hp : px.1 with
      | nil => exact absurd rfl hx
      | @cons _ g _ hfg q =>
        refine ⟨g, (SimpleGraph.mem_neighborFinset Tstar f₀ g).mpr hfg,
          (mem_treeBranch_iff Tstar f₀ g x).mpr ?_⟩
        have hno : s(f₀, g) ∉ q.edges := by
          have hnd := px.2.edges_nodup
          rw [hp, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        exact ⟨q.transfer _ fun e he => by
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨SimpleGraph.Walk.edges_subset_edgeSet q he, fun h => hno (h ▸ he)⟩⟩
  -- For any `f' ∈ N`, construct the separator `(A_f', B_f', C_f')` from the fundamental cycle of
  -- edge `i = (dartOf f' hf').1` and face coloring `q_f' := (· ∈ treeBranch Tstar f₀ f')`.
  have hbuild : ∀ (f' : r.Face) (hf' : f' ∈ N),
      ∃ A B C : Finset (Fin n),
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
        (∑ v ∈ A, w v) ≤ (∑ g ∈ treeBranch Tstar f₀ f', W g) ∧
        (∑ v ∈ B, w v) ≤
          (∑ v ∈ Finset.univ.filter (fun v => homeDart v = r.faceNext (r.faceNext (dartOf f' hf'))),
            w v) +
          ∑ g ∈ N.erase f', ∑ f ∈ treeBranch Tstar f₀ g, W f ∧
        C.card ≤ 2 * R + 1 ∧ (C.erase r₀).card ≤ 2 * R ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro f' hf'
    let d := dartOf f' hf'
    let i := d.1
    have hi_NT : i ∈ E_NT := hdart_NT f' hf'
    have hi_notT : ∀ e : T.edgeFinset, eT e ≠ i := (Finset.mem_filter.mp hi_NT).2
    let u_i : Fin n := ⟨Dart.vertex (G := H) (i, false), hH_lt (i, false)⟩
    let v_i : Fin n := ⟨Dart.vertex (G := H) (i, true), hH_lt (i, true)⟩
    let p_uv : T.Path u_i v_i := (hT.connected u_i v_i).some.toPath
    let C : Finset (Fin n) := p_uv.1.support.toFinset
    -- Bound `C.card ≤ 2 * R + 1` and `(C.erase r₀).card ≤ 2 * R`.
    obtain ⟨pu, hpu_len⟩ := hT.connected.exists_walk_length_eq_dist r₀ u_i
    obtain ⟨pv, hpv_len⟩ := hT.connected.exists_walk_length_eq_dist r₀ v_i
    have hC_sub : C ⊆ pu.support.toFinset ∪ pv.support.toFinset := by
      have hp_eq : p_uv = (pu.reverse.append pv).toPath :=
        (hT.isAcyclic.subsingleton_path u_i v_i).elim _ _
      intro x hx
      have hx1 : x ∈ (pu.reverse.append pv).toPath.1.support := by
        rw [← hp_eq]; exact List.mem_toFinset.mp hx
      have hx2 := SimpleGraph.Walk.support_toPath_subset_support _ hx1
      rw [SimpleGraph.Walk.support_append] at hx2
      rcases List.mem_append.mp hx2 with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr h1)
      · exact Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_of_mem_tail h2))
    have herase_le : ∀ {z : Fin n} (p : T.Walk r₀ z), p.length ≤ R →
        (p.support.toFinset.erase r₀).card ≤ R := by
      intro z p hp
      have hr0_mem : r₀ ∈ p.support.toFinset :=
        List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)
      have hcard_p : p.support.toFinset.card ≤ p.length + 1 := by
        calc p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
          _ = p.length + 1 := SimpleGraph.Walk.length_support p
      rw [Finset.card_erase_of_mem hr0_mem]
      omega
    have hC_erase : (C.erase r₀).card ≤ 2 * R := by
      have hsub' : C.erase r₀ ⊆
          (pu.support.toFinset.erase r₀) ∪ (pv.support.toFinset.erase r₀) := by
        intro x hx
        obtain ⟨hxne, hxC⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_union.mp (hC_sub hxC) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxne, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxne, h2⟩)
      calc (C.erase r₀).card
          ≤ (pu.support.toFinset.erase r₀).card + (pv.support.toFinset.erase r₀).card :=
            (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
        _ ≤ R + R := Nat.add_le_add (herase_le pu (hpu_len ▸ hR u_i))
            (herase_le pv (hpv_len ▸ hR v_i))
        _ = 2 * R := by ring
    have hC_card : C.card ≤ 2 * R + 1 := by
      by_cases hr0 : r₀ ∈ C
      · have := Finset.card_erase_add_one hr0; omega
      · rw [Finset.erase_eq_of_notMem hr0] at hC_erase; omega
    -- Define `q : r.Face → Bool` from `treeBranch Tstar f₀ f'` and show `r.faceBoundary q = fc`.
    let q : r.Face → Bool := fun f => decide (f ∈ treeBranch Tstar f₀ f')
    let fc : Fin H.edges.length → Bool := fun j =>
      decide (j = i ∨ ∃ e : T.edgeFinset, eT e = j ∧ e.val ∈ p_uv.1.edges)
    have hbd_eq : r.faceBoundary q = fc := by
      funext j
      apply bool_eq_of_xor_false
      refine not_vertexEven_supported_on_acyclic T hT.isAcyclic H eT heT_end
        (fun k => r.faceBoundary q k ^^ fc k) ?_ ?_ j
      · intro v
        rw [vertexParity_xor, r.vertexEven_faceBoundary q v,
          fundCycle_vertexEven T H hH_lt eT heT_end i hi_notT p_uv v]
        rfl
      · intro k hk
        by_contra hnot
        push Not at hnot
        have hk_NT : k ∈ E_NT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hhadj : Tstar.Adj f₀ f' := (SimpleGraph.mem_neighborFinset Tstar f₀ f').mp hf'
        by_cases hki : k = i
        · have hfck : fc k = true := by simp [fc, hki]
          have hq_d : q (faceOf d) = false := by
            have hd0 : faceOf d = f₀ := hdart_f0 f' hf'
            rw [hd0]
            simp only [q, decide_eq_false_iff_not]
            intro hm
            exact (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTstar_tree.isAcyclic hhadj)
              ((mem_treeBranch_iff Tstar f₀ f' f₀).mp hm).symm
          have hq_dr : q (faceOf d.reverse) = true := by
            have hdr : faceOf d.reverse = f' := hdart_rev f' hf'
            rw [hdr]
            simp only [q, decide_eq_true_eq]
            exact treeBranch_self Tstar f₀ f'
          have hbd_k : r.faceBoundary q k = true := by
            have := r.faceBoundary_dart q d
            change r.faceBoundary q i = (q (faceOf d) ^^ q (faceOf d.reverse)) at this
            rw [hki, this, hq_d, hq_dr]; rfl
          rw [hbd_k, hfck] at hk; exact Bool.noConfusion hk
        · have hfck : fc k = false := by
            simp only [fc, decide_eq_false_iff_not, not_or, not_exists, not_and]
            exact ⟨hki, fun e he _ => hnot e he⟩
          have hedge_ne : edgeOf k ≠ s(f₀, f') := by
            have hedge_i : edgeOf i = s(f₀, f') := by
              have h0 : faceOf d = f₀ := hdart_f0 f' hf'
              have h1 : faceOf d.reverse = f' := hdart_rev f' hf'
              rcases hd : d with ⟨i', side⟩
              have hi' : i' = i := congrArg Prod.fst hd.symm
              subst hi'
              rw [hd] at h0 h1
              cases side
              · have hfr : faceOf (i, true) = f' := by simpa [Dart.reverse] using h1
                simp only [edgeOf, h0, hfr]
              · have hfr : faceOf (i, false) = f' := by simpa [Dart.reverse] using h1
                simp only [edgeOf, h0, hfr, Sym2.eq_swap]
            intro h
            exact hki (hedgeOf_inj hk_NT hi_NT (h.trans hedge_i.symm))
          have hreach_del : (Tstar.deleteEdges {s(f₀, f')}).Adj
              (faceOf (k, false)) (faceOf (k, true)) := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hNT_adj k hk_NT, hedge_ne⟩
          have hiff : faceOf (k, false) ∈ treeBranch Tstar f₀ f' ↔
              faceOf (k, true) ∈ treeBranch Tstar f₀ f' := by
            rw [mem_treeBranch_iff, mem_treeBranch_iff]
            exact ⟨fun h => h.trans hreach_del.reachable,
              fun h => h.trans hreach_del.symm.reachable⟩
          have hbd_k : r.faceBoundary q k = false := by
            simp only [RotationSystem.faceBoundary, q, faceOf] at hiff ⊢
            by_cases h : (Quotient.mk _ (k, false) : r.Face) ∈ treeBranch Tstar f₀ f'
            · simp [h, hiff.mp h]
            · simp [h, mt hiff.mpr h]
          rw [hbd_k, hfck] at hk; exact Bool.noConfusion hk
    -- Every edge incident to `v ∉ C` has `fc = false`, so `q` is constant around `v` and across
    -- all edges of `G` outside `C`.
    have hfc_false_of_notC : ∀ (e : Dart H) (v : Fin n), v ∉ C → e.vertex = v.val →
        fc e.1 = false := by
      intro e v hv hev
      by_contra h
      have hct : fc e.1 = true := by cases h' : fc e.1 <;> simp_all
      simp only [fc, decide_eq_true_eq] at hct
      rcases hct with h_eq | ⟨te, hte, hmem_p⟩
      · have hvu : v = u_i ∨ v = v_i := by
          rcases e with ⟨j, side⟩
          dsimp at h_eq hev
          subst h_eq
          cases side
          · exact Or.inl (Fin.ext hev.symm)
          · exact Or.inr (Fin.ext hev.symm)
        rcases hvu with rfl | rfl
        · exact hv (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p_uv.1))
        · exact hv (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support p_uv.1))
      · obtain ⟨⟨a, b⟩, hab'⟩ := Quot.exists_rep te.val
        have hab : te.val = s(a, b) := hab'.symm
        have hend := heT_end te a b hab
        rw [hte] at hend
        have hvab : v = a ∨ v = b := by
          rcases e with ⟨j, side⟩
          cases side <;> rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Fin.ext (hev.symm.trans h1))
          · exact Or.inr (Fin.ext (hev.symm.trans h1))
          · exact Or.inr (Fin.ext (hev.symm.trans h2))
          · exact Or.inl (Fin.ext (hev.symm.trans h2))
        have hab_mem : s(a, b) ∈ p_uv.1.edges := hab ▸ hmem_p
        rcases hvab with rfl | rfl
        · exact hv (List.mem_toFinset.mpr
            (SimpleGraph.Walk.fst_mem_support_of_mem_edges p_uv.1 hab_mem))
        · exact hv (List.mem_toFinset.mpr
            (SimpleGraph.Walk.snd_mem_support_of_mem_edges p_uv.1 hab_mem))
    have hq_const_v : ∀ (v : Fin n), v ∉ C → ∀ e₁ e₂ : Dart H,
        e₁.vertex = v.val → e₂.vertex = v.val → q (faceOf e₁) = q (faceOf e₂) := by
      intro v hv e₁ e₂ h1 h2
      have hsc : r.rotate.SameCycle e₁ e₂ := (r.sameCycle_iff e₁ e₂).mpr (h1.trans h2.symm)
      obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq
      clear hsc h2
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hvm : ((r.rotate ^ m) e₁).vertex = v.val := by
          have : r.rotate.SameCycle e₁ ((r.rotate ^ m) e₁) := ⟨m, rfl⟩
          exact ((r.sameCycle_iff _ _).mp this).symm.trans h1
        have hvr : (r.rotate ((r.rotate ^ m) e₁)).vertex = v.val :=
          (r.vertex_rotate _).trans hvm
        have hfc_r : fc (r.rotate ((r.rotate ^ m) e₁)).1 = false :=
          hfc_false_of_notC _ v hv hvr
        have hbd_r := r.faceBoundary_dart q (r.rotate ((r.rotate ^ m) e₁))
        rw [hbd_eq, hfc_r] at hbd_r
        have hrev_eq : q (faceOf (r.rotate ((r.rotate ^ m) e₁))) =
            q (faceOf (r.rotate ((r.rotate ^ m) e₁)).reverse) :=
          bool_eq_of_xor_false hbd_r.symm
        rw [hrev_eq]
        change q (faceOf e₁) = q (Quotient.mk _ (r.rotate ((r.rotate ^ m) e₁)).reverse)
        rw [face_eq_rotate_reverse]
        exact ih
    let A : Finset (Fin n) := (Finset.univ \ C).filter fun v => q (homeFace v) = true
    let B : Finset (Fin n) := (Finset.univ \ C).filter fun v => q (homeFace v) = false
    refine ⟨A, B, C, ?_, ?_, ?_, ?_, ?_, ?_, hC_card, hC_erase, ?_⟩
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
    · exact Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    · exact Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    · ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_filter,
        Finset.mem_sdiff, true_and]
      by_cases hv : v ∈ C
      · exact Or.inr hv
      · cases hqv : q (homeFace v)
        · exact Or.inl (Or.inr ⟨hv, rfl⟩)
        · exact Or.inl (Or.inl ⟨hv, rfl⟩)
    · -- Bound `w(A) ≤ ∑_{g ∈ treeBranch Tstar f₀ f'} W g`.
      have hsub : A ⊆ (treeBranch Tstar f₀ f').biUnion
          (fun g => Finset.univ.filter fun v => homeFace v = g) := by
        intro v hv
        have hqv : q (homeFace v) = true := (Finset.mem_filter.mp hv).2
        have hmem_tb : homeFace v ∈ treeBranch Tstar f₀ f' := by simpa [q] using hqv
        exact Finset.mem_biUnion.mpr ⟨homeFace v, hmem_tb,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      calc ∑ v ∈ A, w v
          ≤ ∑ v ∈ (treeBranch Tstar f₀ f').biUnion
              (fun g => Finset.univ.filter fun v => homeFace v = g), w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v
        _ = ∑ g ∈ treeBranch Tstar f₀ f', W g := by
            rw [Finset.sum_biUnion]
            intro a _ b _ hab
            exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (h1.symm.trans h2)
    · -- Bound `w(B) ≤ w({homeDart v = faceNext² d}) + ∑_{g ∈ N.erase f'} ∑_{treeBranch f₀ g} W`.
      let S0 : Finset (Fin n) :=
        Finset.univ.filter fun v => homeDart v = r.faceNext (r.faceNext d)
      let Srest : Finset (Fin n) :=
        (N.erase f').biUnion fun g =>
          (treeBranch Tstar f₀ g).biUnion fun f =>
            Finset.univ.filter fun v => homeFace v = f
      have hB_sub : B ⊆ S0 ∪ Srest := by
        intro v hv
        obtain ⟨hvC, hqv⟩ := Finset.mem_filter.mp hv
        have hv_notC : v ∉ C := (Finset.mem_sdiff.mp hvC).2
        have hv_not_tb : homeFace v ∉ treeBranch Tstar f₀ f' := by simpa [q] using hqv
        have hmem_p : homeFace v ∈ insert f₀ (N.biUnion fun g => treeBranch Tstar f₀ g) := by
          rw [hpart_f0]; exact Finset.mem_univ _
        rw [Finset.mem_union]
        rcases Finset.mem_insert.mp hmem_p with hf0_eq | hbi
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          -- `homeDart v` is in the face orbit of `f₀` (size `≤ 3`), which contains `d`!
          have hsc : r.faceNext.SameCycle d (homeDart v) :=
            Quotient.exact ((hdart_f0 f' hf').trans hf0_eq.symm)
          have hfin_ord : IsOfFinOrder r.faceNext := isOfFinOrder_of_finite r.faceNext
          have hper_le : Function.minimalPeriod r.faceNext d ≤ 3 := by
            have hcard_le : Function.minimalPeriod r.faceNext d ≤ faceOrbitSize r f₀ := by
              have hfin : ∃ p > 0, Function.IsPeriodicPt r.faceNext p d := by
                obtain ⟨p, hp, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_ord
                exact ⟨p, hp, by rw [Function.IsPeriodicPt, Function.IsFixedPt,
                  Equiv.Perm.iterate_eq_pow, hpow]; rfl⟩
              have hinj : ∀ j < Function.minimalPeriod r.faceNext d,
                  ∀ k < Function.minimalPeriod r.faceNext d,
                  (r.faceNext ^ j) d = (r.faceNext ^ k) d → j = k := by
                intro j hj k hk hjk
                by_contra hne
                have hcontra : ∀ a b, a < b → b < Function.minimalPeriod r.faceNext d →
                    (r.faceNext ^ a) d = (r.faceNext ^ b) d → False := by
                  intro a b hab hb heq
                  have hper_pt : Function.IsPeriodicPt r.faceNext (b - a) d := by
                    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
                    apply (r.faceNext ^ a).injective
                    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
                    exact heq.symm
                  have hle := hper_pt.minimalPeriod_le (Nat.sub_pos_of_lt hab)
                  omega
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · exact hcontra j k hlt hk hjk
                · exact hcontra k j hgt hj hjk.symm
              calc Function.minimalPeriod r.faceNext d
                  = (Finset.range (Function.minimalPeriod r.faceNext d)).card :=
                    (Finset.card_range _).symm
                _ ≤ (Finset.univ.filter fun e : Dart H => faceOf e = f₀).card := by
                    refine Finset.card_le_card_of_injOn (fun m => (r.faceNext ^ m) d) ?_ ?_
                    · intro m _
                      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                      rw [← hdart_f0 f' hf']
                      exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨m, rfl⟩)
                    · intro a ha b hb hab
                      exact hinj a (Finset.mem_range.mp (Finset.mem_coe.mp ha))
                        b (Finset.mem_range.mp (Finset.mem_coe.mp hb)) hab
                _ = faceOrbitSize r f₀ := card_filter_face_eq_faceOrbitSize r f₀
            exact hcard_le.trans (hface_le f₀)
          obtain ⟨m, hm_eq⟩ := hsc.exists_nat_pow_eq
          let r_mod := m % Function.minimalPeriod r.faceNext d
          have hrm_eq : (r.faceNext ^ r_mod) d = homeDart v := by
            rw [← hm_eq, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
            exact Function.iterate_mod_minimalPeriod_eq
          have hr_lt : r_mod < 3 := (Nat.mod_lt m (Function.minimalPeriod_pos_of_mem_periodicPts
            (by
              obtain ⟨p, hp, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_ord
              exact ⟨p, hp, by rw [Function.IsPeriodicPt, Function.IsFixedPt,
                Equiv.Perm.iterate_eq_pow, hpow]; rfl⟩))).trans_le hper_le
          have hdv_inC : d.vertex ∈ (C.image Fin.val) := by
            have : (⟨d.vertex, hH_lt d⟩ : Fin n) ∈ C := by
              rcases hd : d with ⟨j, side⟩
              have hj : j = i := congrArg Prod.fst hd.symm; subst hj
              cases side
              · exact List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p_uv.1)
              · exact List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support p_uv.1)
            exact Finset.mem_image.mpr ⟨_, this, rfl⟩
          have hdrv_inC : d.reverse.vertex ∈ (C.image Fin.val) := by
            have : (⟨d.reverse.vertex, hH_lt d.reverse⟩ : Fin n) ∈ C := by
              rcases hd : d with ⟨j, side⟩
              have hj : j = i := congrArg Prod.fst hd.symm; subst hj
              cases side
              · exact List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support p_uv.1)
              · exact List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p_uv.1)
            exact Finset.mem_image.mpr ⟨_, this, rfl⟩
          have hv_not_img : v.val ∉ C.image Fin.val := fun h => by
            obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp h
            exact hv_notC (Fin.ext hzv ▸ hz)
          interval_cases r_mod
          · simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hrm_eq
            rw [← hhome_v v, ← hrm_eq] at hv_not_img
            exact absurd hdv_inC hv_not_img
          · simp only [pow_one] at hrm_eq
            have hfn_v : (r.faceNext d).vertex = d.reverse.vertex := by
              simpa only [RotationSystem.faceNext, Equiv.trans_apply, Dart.reversal,
                Equiv.coe_fn_mk, Equiv.apply_symm_apply] using
                (r.vertex_rotate (r.rotate.symm d.reverse)).symm
            rw [← hhome_v v, ← hrm_eq, hfn_v] at hv_not_img
            exact absurd hdrv_inC hv_not_img
          · simpa [pow_two, Equiv.Perm.mul_apply] using hrm_eq.symm
        · right
          obtain ⟨g, hgN, hgv⟩ := Finset.mem_biUnion.mp hbi
          have hne : g ≠ f' := fun h => hv_not_tb (h ▸ hgv)
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hne, hgN⟩,
            Finset.mem_biUnion.mpr ⟨homeFace v, hgv,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      have hSrest_sum : ∑ v ∈ Srest, w v =
          ∑ g ∈ N.erase f', ∑ f ∈ treeBranch Tstar f₀ g, W f := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_biUnion]
          intro a _ b _ hab
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (h1.symm.trans h2)
        · intro g₁ hg₁ g₂ hg₂ hne
          refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
          obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv1
          obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv2
          have hab : a = b := (Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2
          subst hab
          have hadj1 : Tstar.Adj f₀ g₁ :=
            (SimpleGraph.mem_neighborFinset Tstar f₀ g₁).mp (Finset.mem_of_mem_erase hg₁)
          have hadj2 : Tstar.Adj f₀ g₂ :=
            (SimpleGraph.mem_neighborFinset Tstar f₀ g₂).mp (Finset.mem_of_mem_erase hg₂)
          exact Finset.disjoint_left.mp
            (treeBranch_disjoint_of_ne hTstar_tree hadj1 hadj2 hne) ha hb
      calc ∑ v ∈ B, w v
          ≤ ∑ v ∈ S0 ∪ Srest, w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun v _ _ => hw v
        _ = (∑ v ∈ S0, w v) + ∑ v ∈ Srest \ S0, w v := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
        _ ≤ (∑ v ∈ S0, w v) + ∑ v ∈ Srest, w v :=
            add_le_add le_rfl
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => hw v)
        _ = (∑ v ∈ S0, w v) + ∑ g ∈ N.erase f', ∑ f ∈ treeBranch Tstar f₀ g, W f := by
            rw [hSrest_sum]
    · -- No edge of `G` joins `A` and `B`.
      intro a ha b hb hab
      have haC : a ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2
      have hbC : b ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
      have hqa : q (homeFace a) = true := (Finset.mem_filter.mp ha).2
      have hqb : q (homeFace b) = false := (Finset.mem_filter.mp hb).2
      have hne : a.val ≠ b.val := Fin.val_ne_of_ne (G.ne_of_adj hab)
      have hex_d : ∃ e : Dart H, e.vertex = a.val ∧ e.reverse.vertex = b.val := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : (a.val, b.val) ∈ H.edges :=
            hHe ▸ List.mem_append_left extra
              ((mem_toListedGraph_edges G (a.val, b.val)).mpr ⟨a.isLt, b.isLt, hlt, hab⟩)
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
          refine ⟨(⟨k, hk⟩, false), ?_, ?_⟩
          · rw [dart_vertex_false]; exact congrArg Prod.fst hget
          · change Dart.vertex (G := H) (⟨k, hk⟩, true) = b.val
            rw [dart_vertex_true]; exact congrArg Prod.snd hget
        · have hmem : (b.val, a.val) ∈ H.edges :=
            hHe ▸ List.mem_append_left extra
              ((mem_toListedGraph_edges G (b.val, a.val)).mpr ⟨b.isLt, a.isLt, hgt, hab.symm⟩)
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
          refine ⟨(⟨k, hk⟩, true), ?_, ?_⟩
          · rw [dart_vertex_true]; exact congrArg Prod.snd hget
          · change Dart.vertex (G := H) (⟨k, hk⟩, false) = b.val
            rw [dart_vertex_false]; exact congrArg Prod.fst hget
      obtain ⟨e, hea, heb⟩ := hex_d
      have hfc_e : fc e.1 = false := hfc_false_of_notC e a haC hea
      have hbd_e := r.faceBoundary_dart q e
      rw [hbd_eq, hfc_e] at hbd_e
      have hq_e : q (faceOf e) = true := (hq_const_v a haC e (homeDart a) hea (hhome_v a)).trans hqa
      have hq_er : q (faceOf e.reverse) = false :=
        (hq_const_v b hbC e.reverse (homeDart b) heb (hhome_v b)).trans hqb
      change false = (q (faceOf e) ^^ q (faceOf e.reverse)) at hbd_e
      rw [hq_e, hq_er] at hbd_e
      exact Bool.noConfusion hbd_e
  -- Choose the best neighbor `f' ∈ N` by averaging `w(B_f')` over `N` (`1 ≤ N.card ≤ 3`).
  let s0 (f' : r.Face) (hf' : f' ∈ N) : Finset (Fin n) :=
    Finset.univ.filter fun v => homeDart v = r.faceNext (r.faceNext (dartOf f' hf'))
  let sw (f' : r.Face) : ℝ := if h : f' ∈ N then ∑ v ∈ s0 f' h, w v else 0
  let bw (f' : r.Face) : ℝ := ∑ f ∈ treeBranch Tstar f₀ f', W f
  have hbw_le : ∀ f' ∈ N, bw f' ≤ 2 / 3 := by
    intro f' hf'
    have hcen := hf₀_cen f' ((SimpleGraph.mem_neighborFinset Tstar f₀ f').mp hf')
    linarith
  have hbw_sum : W f₀ + ∑ g ∈ N, bw g ≤ 1 := by
    have hnot : f₀ ∉ N.biUnion fun g => treeBranch Tstar f₀ g := by
      intro hm
      obtain ⟨g, hg, hfg⟩ := Finset.mem_biUnion.mp hm
      have hhadj := (SimpleGraph.mem_neighborFinset Tstar f₀ g).mp hg
      exact (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTstar_tree.isAcyclic hhadj)
        ((mem_treeBranch_iff Tstar f₀ g f₀).mp hfg).symm
    have hsum_all : W f₀ + ∑ g ∈ N, bw g = ∑ f : r.Face, W f := by
      rw [← Finset.sum_biUnion, ← Finset.sum_insert hnot, hpart_f0]
      intro a ha b hb hab
      exact treeBranch_disjoint_of_ne hTstar_tree
        ((SimpleGraph.mem_neighborFinset Tstar f₀ a).mp ha)
        ((SimpleGraph.mem_neighborFinset Tstar f₀ b).mp hb) hab
    rw [hsum_all, hW_sum]
    exact hW
  have hsw_sum : ∑ f' ∈ N, sw f' ≤ W f₀ := by
    have hbi : ∑ f' ∈ N, sw f' =
        ∑ f' ∈ N.attach, ∑ v ∈ s0 f'.val f'.property, w v := by
      rw [← Finset.sum_attach N sw]
      refine Finset.sum_congr rfl fun p _ => by simp [sw, p.property]
    rw [hbi, ← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hw v
      intro v hv
      obtain ⟨p, _, hvp⟩ := Finset.mem_biUnion.mp hv
      have hdv : homeDart v = r.faceNext (r.faceNext (dartOf p.val p.property)) :=
        (Finset.mem_filter.mp hvp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (Quotient.mk _ (homeDart v) : r.Face) = f₀
      rw [hdv, r.face_eq_next, r.face_eq_next]
      exact hdart_f0 p.val p.property
    · intro p _ q _ hpq
      refine Finset.disjoint_filter.mpr fun v _ h1 h2 => hpq (Subtype.ext ?_)
      have hd_eq : dartOf p.val p.property = dartOf q.val q.property :=
        r.faceNext.injective (r.faceNext.injective (h1.symm.trans h2))
      rw [← hdart_rev p.val p.property, ← hdart_rev q.val q.property, hd_eq]
  have hsw_lt : ∀ f' ∈ N, sw f' < 1 / 3 := by
    intro f' hf'
    simp only [sw, dite_eq_left hf']
    by_cases hemp : (s0 f' hf').Nonempty
    · obtain ⟨v, hv⟩ := hemp
      have hsub : s0 f' hf' ⊆ {v} := by
        intro u hu
        have hu1 := (Finset.mem_filter.mp hu).2
        have hv1 := (Finset.mem_filter.mp hv).2
        have hveq : u.val = v.val := by
          rw [← hhome_v u, ← hhome_v v, hu1, hv1]
        exact Finset.mem_singleton.mpr (Fin.ext hveq)
      calc ∑ u ∈ s0 f' hf', w u ≤ ∑ u ∈ ({v} : Finset (Fin n)), w u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw u
        _ = w v := Finset.sum_singleton _ _
        _ < 1 / 3 := hmax v
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
      norm_num
  have hex_good : ∃ f' ∈ N, sw f' + ∑ g ∈ N.erase f', bw g ≤ 2 / 3 := by
    by_contra hall
    push Not at hall
    have hsum_gt : (N.card : ℝ) * (2 / 3) < ∑ f' ∈ N, (sw f' + ∑ g ∈ N.erase f', bw g) := by
      calc (N.card : ℝ) * (2 / 3) = ∑ _f' ∈ N, (2 / 3 : ℝ) := by simp
        _ < ∑ f' ∈ N, (sw f' + ∑ g ∈ N.erase f', bw g) :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hN_pos) hall
    have hsum_eq : ∑ f' ∈ N, (sw f' + ∑ g ∈ N.erase f', bw g) =
        (∑ f' ∈ N, sw f') + ((N.card : ℝ) - 1) * (∑ g ∈ N, bw g) := by
      rw [Finset.sum_add_distrib]
      congr 1
      have h1 : ∀ f' ∈ N, ∑ g ∈ N.erase f', bw g = (∑ g ∈ N, bw g) - bw f' := fun f' hf' => by
        rw [← Finset.add_sum_erase N bw hf']; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    have hWf0_nn : 0 ≤ W f₀ := hW_nn f₀
    have hbw_nn : 0 ≤ ∑ g ∈ N, bw g :=
      Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun f _ => hW_nn f
    rw [hsum_eq] at hsum_gt
    have hN_cases : N.card = 1 ∨ N.card = 2 ∨ N.card = 3 := by omega
    rcases hN_cases with h1 | h2 | h3
    · obtain ⟨f1, hf1⟩ := Finset.card_eq_one.mp h1
      have hlt := hsw_lt f1 (by rw [hf1]; exact Finset.mem_singleton_self _)
      rw [h1] at hsum_gt
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero, one_mul, hf1,
        Finset.sum_singleton] at hsum_gt
      linarith
    · rw [h2] at hsum_gt
      norm_num at hsum_gt
      linarith
    · rw [h3] at hsum_gt
      norm_num at hsum_gt
      linarith
  obtain ⟨f', hf', hgood⟩ := hex_good
  obtain ⟨A, B, C, hAB, hAC, hBC, hcov, hA_le, hB_le, hC_card, hC_erase, hno⟩ := hbuild f' hf'
  have hB_final : ∑ v ∈ B, w v ≤ 2 / 3 := by
    have : sw f' = ∑ v ∈ s0 f' hf', w v := by simp [sw, hf']
    linarith
  exact ⟨A, B, C, hAB, hAC, hBC, hcov, hA_le.trans (hbw_le f' hf'), hB_final,
    hC_card, hC_erase, hno⟩


end Papers.arxiv_2509_11322
