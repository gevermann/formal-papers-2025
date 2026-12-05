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

public import Papers.arxiv_2509_11322.Defs

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentEuler
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Declarations
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.ContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Planar Graph Operations and Supergraph Extraction

Reusable structural closure properties of finite planar graphs (`IsPlanarGraph`) built on
`Cslib.Complexity.Graph.RotationSystem`:

## Main results

* `dart_vertex_false`, `dart_vertex_true`: endpoint projections for listed-graph darts.
* `isPlanarGraph_of_listed_supergraph`: universal extraction of `IsPlanarGraph` from any
  genus-zero listed multigraph containing the edges of `G` under an injective vertex labeling.
* `isPlanarGraph_of_emb`, `isPlanarGraph_mono`: subgraph and isomorphism closure.
* `isPlanarGraph_disjointUnion`, `isPlanarGraph_addEdge_of_not_reachable`,
  `isPlanarGraph_of_isAcyclic`, `isPlanarGraph_addPendant`, `isPlanarGraph_contractEdge`:
  closure of planarity under disjoint union, bridge addition, forests, pendant attachment, and
  edge contraction.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open Finset

/-! ### 1. Basic `toListedGraph` Edge Properties -/

lemma dart_vertex_false {H : Graph} (i : Fin H.edges.length) :
    Dart.vertex (G := H) (i, false) = H.edges[i.val].1 := by
  simp only [Dart.vertex, Graph.edgeEndpoint, Bool.false_eq_true, ↓reduceIte,
    List.getD_eq_getElem _ _ i.isLt]

lemma dart_vertex_true {H : Graph} (i : Fin H.edges.length) :
    Dart.vertex (G := H) (i, true) = H.edges[i.val].2 := by
  simp only [Dart.vertex, Graph.edgeEndpoint, ↓reduceIte, List.getD_eq_getElem _ _ i.isLt]

private lemma mem_eraseIdx_of_getElem_ne {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hji : j ≠ i) :
    l[j] ∈ l.eraseIdx i := by
  rw [List.mem_iff_getElem]
  have hlen : (l.eraseIdx i).length = l.length - 1 := List.length_eraseIdx_of_lt hi
  rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
  · refine ⟨j, by omega, ?_⟩
    rw [List.getElem_eraseIdx, dite_eq_left hlt]
  · refine ⟨j - 1, by omega, ?_⟩
    rw [List.getElem_eraseIdx, dite_eq_right (by omega)]
    congr 1; omega

lemma toListedGraph_edges_length {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (toListedGraph G).edges.length = G.edgeFinset.card := by
  classical
  cases n with
  | zero =>
    have hemp : (toListedGraph G).edges = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨hu, _, _, _⟩ := (mem_toListedGraph_edges G p).mp hp
      omega
    have hE : G.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a
    simp [hemp, hE]
  | succ m =>
    have hnodup := toListedGraph_edges_nodup G
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun p _ =>
      if h : p.1 < m + 1 ∧ p.2 < m + 1 then s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
      else s(⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩)) ?_ ?_ ?_
    · intro p hp
      have hmem := (mem_toListedGraph_edges G p).mp (List.mem_toFinset.mp hp)
      obtain ⟨hu, hv, _, hadj⟩ := hmem
      simp only [hu, hv, and_self, ↓reduceDIte, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      exact hadj
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hu₁, hv₁, hlt₁, _⟩ := (mem_toListedGraph_edges G p₁).mp (List.mem_toFinset.mp hp₁)
      obtain ⟨hu₂, hv₂, hlt₂, _⟩ := (mem_toListedGraph_edges G p₂).mp (List.mem_toFinset.mp hp₂)
      simp only [hu₁, hv₁, hu₂, hv₂, and_self, ↓reduceDIte] at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
      · have h1 : p₁.1 = p₂.2 := congrArg Fin.val ha
        have h2 : p₁.2 = p₂.1 := congrArg Fin.val hb
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hne : a.val ≠ b.val := fun h => G.ne_of_adj he (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(a.val, b.val), List.mem_toFinset.mpr
            ((mem_toListedGraph_edges G (a.val, b.val)).mpr ⟨a.isLt, b.isLt, hlt, he⟩), ?_⟩
          simp [a.isLt, b.isLt]
        · refine ⟨(b.val, a.val), List.mem_toFinset.mpr
            ((mem_toListedGraph_edges G (b.val, a.val)).mpr ⟨b.isLt, a.isLt, hgt, he.symm⟩), ?_⟩
          simp [a.isLt, b.isLt, Sym2.eq_swap]

/-! ### 2. Arbitrary Edge Deletion & Universal Supergraph Extraction -/

/-- Deleting an arbitrary indexed edge from a genus-zero rotation system preserves numerical genus
zero and all vertex declarations. -/
lemma exists_rotationSystem_eraseIdx {H : Graph} (r : RotationSystem H)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices) (hr : r.NumericalGenusZero)
    (i : Fin H.edges.length) :
    ∃ r' : RotationSystem ⟨H.vertices, H.edges.eraseIdx i.val⟩, r'.NumericalGenusZero := by
  obtain ⟨K, u, v, e, hKv, hKe, _, hve, _, _, _, _⟩ := Graph.exists_lastEdge_reindex H i
  let de : Dart H ≃ Dart (lastEdgeGraph K u v) := e.prodCongr (Equiv.refl Bool)
  have hdv : ∀ a b : Dart H, (de a).vertex = (de b).vertex ↔ a.vertex = b.vertex := by
    rintro ⟨ia, ba⟩ ⟨ib, bb⟩
    change Dart.vertex (e ia, ba) = Dart.vertex (e ib, bb) ↔
      Dart.vertex (ia, ba) = Dart.vertex (ib, bb)
    rw [hve, hve]
  have hdrev : ∀ a : Dart H, de a.reverse = (de a).reverse := fun _ => rfl
  have hL : ∀ w ∈ (lastEdgeGraph K u v).incidenceVertices, w ∈ (lastEdgeGraph K u v).vertices :=
    Graph.endpoints_declared_edge_reindex e hve (fun w => by simp [lastEdgeGraph, hKv]) hH
  have hrL : (r.transport de hdv).NumericalGenusZero :=
    r.numericalGenusZero_transport de hdv hdrev hH hL hr
  have hrK : (r.transport de hdv).deleteLastEdge.NumericalGenusZero :=
    (r.transport de hdv).numericalGenusZero_deleteLastEdge hL hrL
  have hKeq : K = ⟨H.vertices, H.edges.eraseIdx i.val⟩ := by
    cases K; dsimp at hKv hKe; subst hKv; subst hKe; rfl
  exact ⟨hKeq ▸ (r.transport de hdv).deleteLastEdge, by subst hKeq; exact hrK⟩

/-- Every edgeless listed graph with any declared vertex list admits a genus-zero rotation
system. -/
lemma exists_rotationSystem_nil_edges (vs : List ℕ) :
    ∃ r : RotationSystem ⟨vs, []⟩, r.NumericalGenusZero := by
  let r : RotationSystem ⟨vs, []⟩ :=
    { rotate := Equiv.refl _
      sameCycle_iff := fun d => Fin.elim0 d.1 }
  refine ⟨r, (r.numericalGenusZero_iff_component_cards (by simp [Graph.incidenceVertices])).mpr ?_⟩
  intro d
  exact Fin.elim0 d.1

/-- Every edgeless simple graph on `Fin n` is planar. -/
theorem isPlanarGraph_bot (n : ℕ) : IsPlanarGraph (⊥ : SimpleGraph (Fin n)) := by
  rw [isPlanarGraph_iff_exists_rotationSystem]
  have hemp : (toListedGraph (⊥ : SimpleGraph (Fin n))).edges = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨_, _, _, hadj⟩ := (mem_toListedGraph_edges _ p).mp hp
    exact hadj
  have hG : toListedGraph (⊥ : SimpleGraph (Fin n)) = ⟨List.range n, []⟩ := by
    cases h : toListedGraph (⊥ : SimpleGraph (Fin n)) with
    | mk vs es =>
      have hv : vs = List.range n := by
        have := congrArg Graph.vertices h
        rw [toListedGraph_vertices] at this
        exact this.symm
      have he : es = [] := by
        have := congrArg Graph.edges h; simpa [hemp] using this.symm
      subst hv; subst he; rfl
  rw [hG]
  exact exists_rotationSystem_nil_edges (List.range n)

private lemma exists_rotationSystem_of_listed_supergraph_aux {n : ℕ} (G : SimpleGraph (Fin n))
    (φ : Fin n ↪ ℕ) :
    ∀ (m : ℕ) (H : Graph), H.edges.length = m →
      (∀ v ∈ H.incidenceVertices, v ∈ H.vertices) →
      (∃ r : RotationSystem H, r.NumericalGenusZero) →
      (∀ u v : Fin n, G.Adj u v → (φ u, φ v) ∈ H.edges ∨ (φ v, φ u) ∈ H.edges) →
      IsPlanarGraph G := by
  classical
  intro m
  induction m with
  | zero =>
    intro H hlen _ _ hcov
    have hemp : H.edges = [] := List.eq_nil_of_length_eq_zero hlen
    have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      rcases hcov u v hadj with h | h <;> simp [hemp] at h
    subst hbot
    exact isPlanarGraph_bot n
  | succ m ih =>
    intro H hlen hH ⟨r, hr⟩ hcov
    -- Helper: unordered pair predicate for an edge matching a `G`-edge under `φ`.
    let matchesEdge (e : ℕ × ℕ) (u v : Fin n) : Prop :=
      (e.1 = φ u ∧ e.2 = φ v) ∨ (e.1 = φ v ∧ e.2 = φ u)
    -- Case 1: there is an edge `i` in `H` whose removal still covers all edges of `G`.
    by_cases hex : ∃ i : Fin H.edges.length,
        ∀ u v : Fin n, G.Adj u v →
          (φ u, φ v) ∈ H.edges.eraseIdx i.val ∨ (φ v, φ u) ∈ H.edges.eraseIdx i.val
    · obtain ⟨i, hcov'⟩ := hex
      obtain ⟨r', hr'⟩ := exists_rotationSystem_eraseIdx r hH hr i
      have hH' : ∀ w ∈ (⟨H.vertices, H.edges.eraseIdx i.val⟩ : Graph).incidenceVertices,
          w ∈ H.vertices := by
        intro w hw
        obtain ⟨e, he, hwe⟩ := List.mem_flatMap.mp hw
        exact hH w (List.mem_flatMap.mpr ⟨e, List.mem_of_mem_eraseIdx he, hwe⟩)
      have hlen' : (H.edges.eraseIdx i.val).length = m := by
        rw [List.length_eraseIdx_of_lt i.isLt, hlen]; omega
      exact ih ⟨H.vertices, H.edges.eraseIdx i.val⟩ hlen' hH' ⟨r', hr'⟩ hcov'
    · -- Case 2: every edge of `H` is essential, so `H.edges` matches `toListedGraph G`.
      push Not at hex
      -- Every edge index `i` uniquely realizes some ordered `G`-edge `(a, b)` with `a < b`.
      have hmem_at : ∀ (i : Fin H.edges.length) (x : ℕ × ℕ),
          x ∈ H.edges → x ∉ H.edges.eraseIdx i.val → H.edges[i.val] = x := by
        intro i x hx hnx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        by_contra hne
        have hji : j ≠ i.val := fun h => hne (by subst h; rfl)
        exact hnx (mem_eraseIdx_of_getElem_ne H.edges i.isLt hj hji)
      have huniq : ∀ i : Fin H.edges.length,
          ∃ u v : Fin n, u < v ∧ G.Adj u v ∧
            (H.edges[i.val] = (φ u, φ v) ∨ H.edges[i.val] = (φ v, φ u)) := by
        intro i
        obtain ⟨u, v, hadj, hnuv, hnvu⟩ := hex i
        have hmem_orig : (φ u, φ v) ∈ H.edges ∨ (φ v, φ u) ∈ H.edges := hcov u v hadj
        have heq : H.edges[i.val] = (φ u, φ v) ∨ H.edges[i.val] = (φ v, φ u) := by
          rcases hmem_orig with h1 | h2
          · exact Or.inl (hmem_at i _ h1 hnuv)
          · exact Or.inr (hmem_at i _ h2 hnvu)
        have hne : u ≠ v := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨u, v, hlt, hadj, heq⟩
        · exact ⟨v, u, hgt, hadj.symm, heq.symm⟩
      -- Also no two distinct indices `i ≠ j` can realize the same unordered `G`-edge.
      have hno_dup : ∀ i j : Fin H.edges.length, i ≠ j →
          ∀ u v : Fin n,
            (H.edges[i.val] = (φ u, φ v) ∨ H.edges[i.val] = (φ v, φ u)) →
            (H.edges[j.val] = (φ u, φ v) ∨ H.edges[j.val] = (φ v, φ u)) → False := by
        intro i j hij u v hi hj
        obtain ⟨u', v', hadj', hnu', hnv'⟩ := hex i
        have hi' : H.edges[i.val] = (φ u', φ v') ∨ H.edges[i.val] = (φ v', φ u') := by
          rcases hcov u' v' hadj' with h1 | h2
          · exact Or.inl (hmem_at i _ h1 hnu')
          · exact Or.inr (hmem_at i _ h2 hnv')
        have hj_mem : H.edges[j.val] ∈ H.edges.eraseIdx i.val :=
          mem_eraseIdx_of_getElem_ne H.edges i.isLt j.isLt (Fin.val_ne_of_ne hij.symm)
        rcases hi with h1 | h1 <;> rcases hi' with h2 | h2
        · have hpair := h1.symm.trans h2
          have hu : u = u' := φ.injective (Prod.mk.inj hpair).1
          have hv : v = v' := φ.injective (Prod.mk.inj hpair).2
          subst hu; subst hv
          rcases hj with hj1 | hj1
          · exact hnu' (hj1 ▸ hj_mem)
          · exact hnv' (hj1 ▸ hj_mem)
        · have hpair := h1.symm.trans h2
          have hu : u = v' := φ.injective (Prod.mk.inj hpair).1
          have hv : v = u' := φ.injective (Prod.mk.inj hpair).2
          subst hu; subst hv
          rcases hj with hj1 | hj1
          · exact hnv' (hj1 ▸ hj_mem)
          · exact hnu' (hj1 ▸ hj_mem)
        · have hpair := h1.symm.trans h2
          have hv : v = u' := φ.injective (Prod.mk.inj hpair).1
          have hu : u = v' := φ.injective (Prod.mk.inj hpair).2
          subst hu; subst hv
          rcases hj with hj1 | hj1
          · exact hnv' (hj1 ▸ hj_mem)
          · exact hnu' (hj1 ▸ hj_mem)
        · have hpair := h1.symm.trans h2
          have hv : v = v' := φ.injective (Prod.mk.inj hpair).1
          have hu : u = u' := φ.injective (Prod.mk.inj hpair).2
          subst hu; subst hv
          rcases hj with hj1 | hj1
          · exact hnu' (hj1 ▸ hj_mem)
          · exact hnv' (hj1 ▸ hj_mem)
      -- Now build the reversal-preserving dart bijection `Dart H ≃ Dart (toListedGraph G)`.
      choose ufn vfn hltfn hadjfn hpairfn using huniq
      let LG := toListedGraph G
      have hex_idx : ∀ i : Fin H.edges.length,
          ∃ k : Fin LG.edges.length, LG.edges[k.val] = ((ufn i).val, (vfn i).val) := by
        intro i
        have hmem : ((ufn i).val, (vfn i).val) ∈ LG.edges :=
          (mem_toListedGraph_edges G _).mpr ⟨(ufn i).isLt, (vfn i).isLt, hltfn i, hadjfn i⟩
        obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨k, hk⟩, heq⟩
      choose kfn hkfn using hex_idx
      let flip (i : Fin H.edges.length) : Bool :=
        decide (H.edges[i.val] ≠ (φ (ufn i), φ (vfn i)))
      have hk_inj : Function.Injective kfn := by
        intro i j hij
        by_contra hne
        have heq : ((ufn i).val, (vfn i).val) = ((ufn j).val, (vfn j).val) := by
          rw [← hkfn i, ← hkfn j, hij]
        have hu : ufn i = ufn j := Fin.ext (Prod.mk.inj heq).1
        have hv : vfn i = vfn j := Fin.ext (Prod.mk.inj heq).2
        exact hno_dup i j hne (ufn i) (vfn i) (hpairfn i) (hu ▸ hv ▸ hpairfn j)
      have hk_surj : Function.Surjective kfn := by
        intro k
        obtain ⟨hu, hv, hlt, hadj⟩ :=
          (mem_toListedGraph_edges G LG.edges[k.val]).mp (List.getElem_mem k.isLt)
        let a : Fin n := ⟨LG.edges[k.val].1, hu⟩
        let b : Fin n := ⟨LG.edges[k.val].2, hv⟩
        have hmemH : (φ a, φ b) ∈ H.edges ∨ (φ b, φ a) ∈ H.edges := hcov a b hadj
        obtain ⟨i, hi_eq⟩ : ∃ i : Fin H.edges.length,
            H.edges[i.val] = (φ a, φ b) ∨ H.edges[i.val] = (φ b, φ a) := by
          rcases hmemH with h1 | h2
          · obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp h1
            exact ⟨⟨idx, hidx⟩, Or.inl heq⟩
          · obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp h2
            exact ⟨⟨idx, hidx⟩, Or.inr heq⟩
        refine ⟨i, ?_⟩
        have huv_eq : ufn i = a ∧ vfn i = b := by
          rcases hpairfn i with h1 | h1 <;> rcases hi_eq with h2 | h2
          · have hp := h1.symm.trans h2
            exact ⟨φ.injective (Prod.mk.inj hp).1, φ.injective (Prod.mk.inj hp).2⟩
          · have hp := h1.symm.trans h2
            have h1' := φ.injective (Prod.mk.inj hp).1
            have h2' := φ.injective (Prod.mk.inj hp).2
            have := hltfn i; rw [h1', h2'] at this
            exact absurd this (not_lt.mpr (le_of_lt (show a < b from hlt)))
          · have hp := h1.symm.trans h2
            have h1' := φ.injective (Prod.mk.inj hp).1
            have h2' := φ.injective (Prod.mk.inj hp).2
            have := hltfn i; rw [h1', h2'] at this
            exact absurd this (not_lt.mpr (le_of_lt (show a < b from hlt)))
          · have hp := h1.symm.trans h2
            exact ⟨φ.injective (Prod.mk.inj hp).2, φ.injective (Prod.mk.inj hp).1⟩
        have hedge_eq : LG.edges[(kfn i).val] = LG.edges[k.val] := by
          rw [hkfn i, huv_eq.1, huv_eq.2]
        have hnd := toListedGraph_edges_nodup G
        exact List.nodup_iff_injective_getElem.mp hnd hedge_eq
      let eEdge : Fin H.edges.length ≃ Fin LG.edges.length :=
        Equiv.ofBijective kfn ⟨hk_inj, hk_surj⟩
      let eDart : Dart H ≃ Dart LG :=
        { toFun := fun d => (eEdge d.1, Bool.xor d.2 (flip d.1))
          invFun := fun d => (eEdge.symm d.1, Bool.xor d.2 (flip (eEdge.symm d.1)))
          left_inv := fun ⟨i, b⟩ => by simp
          right_inv := fun ⟨k, b⟩ => by simp }
      have heDart_v : ∀ d : Dart H, ∃ w : Fin n, (eDart d).vertex = w.val ∧ φ w = d.vertex := by
        rintro ⟨i, b⟩
        have hLG_i : LG.edges[(eEdge i).val] = ((ufn i).val, (vfn i).val) := hkfn i
        by_cases hfl : H.edges[i.val] = (φ (ufn i), φ (vfn i))
        · have hf : flip i = false := by simp [flip, hfl]
          cases b
          · refine ⟨ufn i, ?_, ?_⟩
            · change Dart.vertex (G := LG) (eEdge i, false ^^ flip i) = (ufn i).val
              rw [hf, Bool.false_xor, dart_vertex_false, hLG_i]
            · rw [dart_vertex_false, hfl]
          · refine ⟨vfn i, ?_, ?_⟩
            · change Dart.vertex (G := LG) (eEdge i, true ^^ flip i) = (vfn i).val
              rw [hf, Bool.true_xor, Bool.not_false, dart_vertex_true, hLG_i]
            · rw [dart_vertex_true, hfl]
        · have hf : flip i = true := by simp [flip, hfl]
          have hfl' : H.edges[i.val] = (φ (vfn i), φ (ufn i)) := (hpairfn i).resolve_left hfl
          cases b
          · refine ⟨vfn i, ?_, ?_⟩
            · change Dart.vertex (G := LG) (eEdge i, false ^^ flip i) = (vfn i).val
              rw [hf, Bool.false_xor, dart_vertex_true, hLG_i]
            · rw [dart_vertex_false, hfl']
          · refine ⟨ufn i, ?_, ?_⟩
            · change Dart.vertex (G := LG) (eEdge i, true ^^ flip i) = (ufn i).val
              rw [hf, Bool.true_xor, Bool.not_true, dart_vertex_false, hLG_i]
            · rw [dart_vertex_true, hfl']
      have hdv : ∀ a b : Dart H, (eDart a).vertex = (eDart b).vertex ↔ a.vertex = b.vertex := by
        intro a b
        obtain ⟨wa, hwa1, hwa2⟩ := heDart_v a
        obtain ⟨wb, hwb1, hwb2⟩ := heDart_v b
        rw [hwa1, hwb1, ← hwa2, ← hwb2]
        constructor
        · intro h; exact congrArg φ (Fin.ext h)
        · intro h; exact congrArg Fin.val (φ.injective h)
      have hdrev : ∀ d : Dart H, eDart d.reverse = (eDart d).reverse := by
        rintro ⟨i, b⟩
        cases b <;> cases hfl : flip i <;> simp [eDart, Dart.reverse, hfl]
      rw [isPlanarGraph_iff_exists_rotationSystem]
      exact ⟨r.transport eDart hdv,
        r.numericalGenusZero_transport eDart hdv hdrev hH (toListedGraph_endpoints_declared G) hr⟩

/-- **Universal supergraph extraction**: if a finite simple graph `G` embeds into a genus-zero
listed multigraph `H` via an injective vertex labeling `φ : Fin n ↪ ℕ`, then `G` is planar. -/
theorem isPlanarGraph_of_listed_supergraph {n : ℕ} (G : SimpleGraph (Fin n))
    (H : Graph) (φ : Fin n ↪ ℕ)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hr : ∃ r : RotationSystem H, r.NumericalGenusZero)
    (hcov : ∀ u v : Fin n, G.Adj u v → (φ u, φ v) ∈ H.edges ∨ (φ v, φ u) ∈ H.edges) :
    IsPlanarGraph G :=
  exists_rotationSystem_of_listed_supergraph_aux G φ H.edges.length H rfl hH hr hcov

/-! ### 3. Closure of `IsPlanarGraph` Under Standard Graph Operations -/

/-- Any graph admitting an edge-preserving vertex injection into a planar graph is planar.
This simultaneously gives subgraph monotonicity, induced subgraph closure, and isomorphism
invariance. -/
theorem isPlanarGraph_of_emb {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : Fin m ↪ Fin n) (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (hG : IsPlanarGraph G) : IsPlanarGraph H := by
  let φ : Fin m ↪ ℕ := ⟨fun u => (f u).val, fun a b h => f.injective (Fin.ext h)⟩
  refine isPlanarGraph_of_listed_supergraph H (toListedGraph G) φ
    (toListedGraph_endpoints_declared G) ((isPlanarGraph_iff_exists_rotationSystem G).mp hG) ?_
  intro u v huv
  have hadj := hf u v huv
  have hne : (f u).val ≠ (f v).val := fun h => G.ne_of_adj hadj (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ((mem_toListedGraph_edges G _).mpr ⟨(f u).isLt, (f v).isLt, hlt, hadj⟩)
  · exact Or.inr ((mem_toListedGraph_edges G _).mpr ⟨(f v).isLt, (f u).isLt, hgt, hadj.symm⟩)

/-- Subgraph monotonicity for planar graphs. -/
theorem isPlanarGraph_mono {n : ℕ} {H G : SimpleGraph (Fin n)} (hle : H ≤ G)
    (hG : IsPlanarGraph G) : IsPlanarGraph H :=
  isPlanarGraph_of_emb (Function.Embedding.refl (Fin n)) (fun _ _ h => hle h) hG

/-- Disjoint union of two planar graphs (on `Fin m` and `Fin k`, combined via any equivalence
`Fin m ⊕ Fin k ≃ Fin N`) is planar. -/
theorem isPlanarGraph_disjointUnion {m k N : ℕ}
    (G₁ : SimpleGraph (Fin m)) (G₂ : SimpleGraph (Fin k))
    (e : Fin m ⊕ Fin k ≃ Fin N) (H : SimpleGraph (Fin N))
    (hH : ∀ u v : Fin N, H.Adj u v →
      (∃ a b, e (Sum.inl a) = u ∧ e (Sum.inl b) = v ∧ G₁.Adj a b) ∨
      (∃ a b, e (Sum.inr a) = u ∧ e (Sum.inr b) = v ∧ G₂.Adj a b))
    (h₁ : IsPlanarGraph G₁) (h₂ : IsPlanarGraph G₂) : IsPlanarGraph H := by
  obtain ⟨r₁, hr₁⟩ := (isPlanarGraph_iff_exists_rotationSystem G₁).mp h₁
  obtain ⟨r₂, hr₂⟩ := (isPlanarGraph_iff_exists_rotationSystem G₂).mp h₂
  let U := (toListedGraph G₁).disjointUnion (toListedGraph G₂)
  have hU := endpoints_declared_disjointUnion _ _
    (toListedGraph_endpoints_declared G₁) (toListedGraph_endpoints_declared G₂)
  have hrU : (r₁.disjointUnion r₂).NumericalGenusZero :=
    r₁.numericalGenusZero_disjointUnion r₂
      (toListedGraph_endpoints_declared G₁) (toListedGraph_endpoints_declared G₂) hr₁ hr₂
  let f : Fin N → ℕ :=
    fun x => match e.symm x with | .inl a => 2 * a.val | .inr b => 2 * b.val + 1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply e.symm.injective
    dsimp only [f] at hxy
    cases hx : e.symm x <;> cases hy : e.symm y <;> simp only [hx, hy] at hxy
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let φ : Fin N ↪ ℕ := ⟨f, hf_inj⟩
  have hφ : ∀ x, φ x = f x := fun _ => rfl
  refine isPlanarGraph_of_listed_supergraph H U φ hU ⟨r₁.disjointUnion r₂, hrU⟩ ?_
  intro u v huv
  rcases hH u v huv with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
  · have hne : a.val ≠ b.val := fun h => G₁.ne_of_adj hab (Fin.ext h)
    have hφa : φ (e (Sum.inl a)) = 2 * a.val := by rw [hφ]; simp [f]
    have hφb : φ (e (Sum.inl b)) = 2 * b.val := by rw [hφ]; simp [f]
    rw [hφa, hφb]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(a.val, b.val),
        (mem_toListedGraph_edges G₁ _).mpr ⟨a.isLt, b.isLt, hlt, hab⟩, rfl⟩)
    · right
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(b.val, a.val),
        (mem_toListedGraph_edges G₁ _).mpr ⟨b.isLt, a.isLt, hgt, hab.symm⟩, rfl⟩)
  · have hne : a.val ≠ b.val := fun h => G₂.ne_of_adj hab (Fin.ext h)
    have hφa : φ (e (Sum.inr a)) = 2 * a.val + 1 := by rw [hφ]; simp [f]
    have hφb : φ (e (Sum.inr b)) = 2 * b.val + 1 := by rw [hφ]; simp [f]
    rw [hφa, hφb]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(a.val, b.val),
        (mem_toListedGraph_edges G₂ _).mpr ⟨a.isLt, b.isLt, hlt, hab⟩, rfl⟩)
    · right
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(b.val, a.val),
        (mem_toListedGraph_edges G₂ _).mpr ⟨b.isLt, a.isLt, hgt, hab.symm⟩, rfl⟩)

/-- Helper: `SameComponent` in `toListedGraph G` corresponds to `G.Reachable`. -/
lemma sameComponent_toListedGraph_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    RotationCertificate.SameComponent (toListedGraph G) u.val v.val ↔ G.Reachable u v := by
  have hmem (x : Fin n) : x.val ∈ (toListedGraph G).vertices :=
    (mem_toListedGraph_vertices G x.val).mpr x.isLt
  constructor
  · rintro ⟨hu, hv, ⟨w⟩⟩
    have hwalk : ∀ (a b : {x // x ∈ (toListedGraph G).vertices}),
        (toListedGraph G).induced.Walk a b →
        G.Reachable ⟨a.val, (mem_toListedGraph_vertices G a.val).mp a.property⟩
          ⟨b.val, (mem_toListedGraph_vertices G b.val).mp b.property⟩ := by
      intro a b w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        obtain ⟨_, _, hadj⟩ := (toListedGraph_toSimpleGraph_adj G).mp hxy
        exact (SimpleGraph.Adj.reachable hadj).trans ih
    exact hwalk ⟨u.val, hu⟩ ⟨v.val, hv⟩ w
  · rintro ⟨w⟩
    refine ⟨hmem u, hmem v, ?_⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have hadj : (toListedGraph G).induced.Adj ⟨a.val, hmem a⟩ ⟨b.val, hmem b⟩ :=
        (toListedGraph_toSimpleGraph_adj G).mpr ⟨a.isLt, b.isLt, hab⟩
      exact (SimpleGraph.Adj.reachable hadj).trans ih

/-- Adding a bridge edge between two vertices in different connected components of a planar graph
preserves planarity. -/
theorem isPlanarGraph_addEdge_of_not_reachable {n : ℕ} (G : SimpleGraph (Fin n))
    (u v : Fin n) (huv : ¬ G.Reachable u v) (hG : IsPlanarGraph G) :
    IsPlanarGraph (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  classical
  have hne : u ≠ v := fun h => huv (h ▸ SimpleGraph.Reachable.refl u)
  obtain ⟨rG, hrG⟩ := (isPlanarGraph_iff_exists_rotationSystem G).mp hG
  -- Form disjoint union of `toListedGraph G` with a single edge `starGraph 1` (vertices `0, 1`).
  let LG := toListedGraph G
  let E1 := starGraph 1
  let U := LG.disjointUnion E1
  let rU : RotationSystem U := rG.disjointUnion (starRotation 1)
  have hLG := toListedGraph_endpoints_declared G
  have hE1 := starGraph_endpoints_declared 1
  have hU := endpoints_declared_disjointUnion LG E1 hLG hE1
  have hrU : rU.NumericalGenusZero :=
    rG.numericalGenusZero_disjointUnion (starRotation 1) hLG hE1 hrG
      (numericalGenusZero_starRotation 1)
  -- The two darts of the single edge `(0, 1)` in `starGraph 1`, embedded into `U`:
  -- vertex `2*0+1 = 1` (for `u`) and vertex `2*1+1 = 3` (for `v`).
  let e0 : Dart U := disjointDartEquiv LG E1 (Sum.inr (starDartEquiv 1 (⟨0, by decide⟩, false)))
  let e1 : Dart U := disjointDartEquiv LG E1 (Sum.inr (starDartEquiv 1 (⟨0, by decide⟩, true)))
  have he0v : e0.vertex = 1 := by
    simp [e0, vertex_disjointDartEquiv_inr, vertex_starDartEquiv]
  have he1v : e1.vertex = 3 := by
    simp [e1, vertex_disjointDartEquiv_inr, vertex_starDartEquiv]
  -- Helper: attach one end `eEnd` of the bridge to vertex `2 * w.val` (if `w` has an incident dart
  -- in `LG`, merge via `mergeVertices`; otherwise simply point `φ w` at `eEnd.vertex`!).
  -- Even simpler: do a case split on whether `u` and `v` have incident darts in `LG`!
  have hNotSame_even_odd : ∀ (d : Dart LG) (b : Bool),
      ¬ RotationCertificate.SameComponent U
        (disjointDartEquiv LG E1 (Sum.inl d)).vertex
        (disjointDartEquiv LG E1 (Sum.inr (starDartEquiv 1 (⟨0, by decide⟩, b)))).vertex := by
    intro d b hc
    have := (sameComponent_disjointUnion_iff hLG hE1
      (Sum.inl d) (Sum.inr (starDartEquiv 1 (⟨0, by decide⟩, b)))).mp hc
    exact this
  have hEdge01 : (1, 3) ∈ U.edges := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(0, 1), by simp [E1, starGraph], rfl⟩
  have hEdgeLG : ∀ a b : Fin n, G.Adj a b →
      (2 * a.val, 2 * b.val) ∈ U.edges ∨ (2 * b.val, 2 * a.val) ∈ U.edges := by
    intro a b hab
    have hnab : a.val ≠ b.val := fun h => G.ne_of_adj hab (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hnab with hlt | hgt
    · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr
        ⟨(a.val, b.val), (mem_toListedGraph_edges G _).mpr ⟨a.isLt, b.isLt, hlt, hab⟩, rfl⟩))
    · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr
        ⟨(b.val, a.val), (mem_toListedGraph_edges G _).mpr ⟨b.isLt, a.isLt, hgt, hab.symm⟩, rfl⟩))
  -- Check whether `u` has an incident dart in `LG`, and whether `v` has an incident dart in `LG`.
  by_cases hu : ∃ du : Dart LG, du.vertex = u.val
  · obtain ⟨du, hdu⟩ := hu
    let duU : Dart U := disjointDartEquiv LG E1 (Sum.inl du)
    have hduUv : duU.vertex = 2 * u.val := by
      simp [duU, vertex_disjointDartEquiv_inl, hdu]
    have hsep1 : ¬ RotationCertificate.SameComponent U duU.vertex e0.vertex :=
      hNotSame_even_odd du false
    have hne1 : duU.vertex ≠ e0.vertex := by omega
    let U1 := mergeGraph duU e0
    let r1 : RotationSystem U1 := rU.mergeVertices duU e0 hne1
    have hU1 := mergeGraph_endpoints_declared duU e0 hU
    have hr1 : r1.NumericalGenusZero :=
      rU.numericalGenusZero_mergeVertices_of_not_sameComponent hU hrU duU e0 hne1 hsep1
    have hEdgeU1_01 : (2 * u.val, 3) ∈ U1.edges := by
      have : Prod.map (Function.update id e0.vertex duU.vertex)
          (Function.update id e0.vertex duU.vertex) (1, 3) ∈ U1.edges :=
        List.mem_map.mpr ⟨(1, 3), hEdge01, rfl⟩
      simpa [he0v, hduUv] using this
    have hEdgeU1_LG : ∀ a b : Fin n, G.Adj a b →
        (2 * a.val, 2 * b.val) ∈ U1.edges ∨ (2 * b.val, 2 * a.val) ∈ U1.edges := by
      intro a b hab
      rcases hEdgeLG a b hab with h1 | h2
      · left
        have hmem : Prod.map (Function.update id e0.vertex duU.vertex)
            (Function.update id e0.vertex duU.vertex) (2 * a.val, 2 * b.val) ∈ U1.edges :=
          List.mem_map.mpr ⟨(2 * a.val, 2 * b.val), h1, rfl⟩
        have ha1 : 2 * a.val ≠ e0.vertex := by omega
        have hb1 : 2 * b.val ≠ e0.vertex := by omega
        simpa [Function.update_of_ne ha1, Function.update_of_ne hb1] using hmem
      · right
        have hmem : Prod.map (Function.update id e0.vertex duU.vertex)
            (Function.update id e0.vertex duU.vertex) (2 * b.val, 2 * a.val) ∈ U1.edges :=
          List.mem_map.mpr ⟨(2 * b.val, 2 * a.val), h2, rfl⟩
        have ha1 : 2 * a.val ≠ e0.vertex := by omega
        have hb1 : 2 * b.val ≠ e0.vertex := by omega
        simpa [Function.update_of_ne ha1, Function.update_of_ne hb1] using hmem
    by_cases hv : ∃ dv : Dart LG, dv.vertex = v.val
    · obtain ⟨dv, hdv⟩ := hv
      let dvU : Dart U := disjointDartEquiv LG E1 (Sum.inl dv)
      let dv1 : Dart U1 := mergeDartEquiv duU e0 dvU
      let e11 : Dart U1 := mergeDartEquiv duU e0 e1
      have hdv1v : dv1.vertex = 2 * v.val := by
        simp only [dv1, vertex_mergeDartEquiv, dvU, vertex_disjointDartEquiv_inl, hdv, he0v]
        rw [Function.update_of_ne (by omega)]; rfl
      have he11v : e11.vertex = 3 := by
        simp only [e11, vertex_mergeDartEquiv, he1v, he0v]
        rw [Function.update_of_ne (by omega)]; rfl
      -- In `U1`, `dv1` is still not in the same component as `e11`!
      have hsep2 : ¬ RotationCertificate.SameComponent U1 dv1.vertex e11.vertex := by
        intro hc
        have hjoin := (sameComponent_mergeGraph_iff_join duU e0 hU dvU e1).mp hc
        rcases hjoin with hde | ⟨hd_du, _⟩ | ⟨hd_e0, _⟩
        · exact hNotSame_even_odd dv true hde
        · have hsc : RotationCertificate.SameComponent LG dv.vertex du.vertex :=
            (sameComponent_disjointUnion_iff hLG hE1 (Sum.inl dv) (Sum.inl du)).mp hd_du
          rw [hdv, hdu] at hsc
          exact huv ((sameComponent_toListedGraph_iff G v u).mp hsc).symm
        · exact hNotSame_even_odd dv false hd_e0
      have hne2 : dv1.vertex ≠ e11.vertex := by omega
      let U2 := mergeGraph dv1 e11
      let r2 : RotationSystem U2 := r1.mergeVertices dv1 e11 hne2
      have hU2 := mergeGraph_endpoints_declared dv1 e11 hU1
      have hr2 : r2.NumericalGenusZero :=
        r1.numericalGenusZero_mergeVertices_of_not_sameComponent hU1 hr1 dv1 e11 hne2 hsep2
      let f2 : Fin n → ℕ := fun x => 2 * x.val
      let φ : Fin n ↪ ℕ := ⟨f2, fun a b h => Fin.ext (by dsimp only [f2] at h; omega)⟩
      have hφ : ∀ x, φ x = 2 * x.val := fun _ => rfl
      refine isPlanarGraph_of_listed_supergraph _ U2 φ hU2 ⟨r2, hr2⟩ ?_
      intro a b hab
      rw [hφ, hφ]
      rcases hab with habG | habE
      · rcases hEdgeU1_LG a b habG with h1 | h2
        · left
          have hmem : Prod.map (Function.update id e11.vertex dv1.vertex)
              (Function.update id e11.vertex dv1.vertex) (2 * a.val, 2 * b.val) ∈ U2.edges :=
            List.mem_map.mpr ⟨(2 * a.val, 2 * b.val), h1, rfl⟩
          have ha3 : 2 * a.val ≠ e11.vertex := by omega
          have hb3 : 2 * b.val ≠ e11.vertex := by omega
          simpa [Function.update_of_ne ha3, Function.update_of_ne hb3] using hmem
        · right
          have hmem : Prod.map (Function.update id e11.vertex dv1.vertex)
              (Function.update id e11.vertex dv1.vertex) (2 * b.val, 2 * a.val) ∈ U2.edges :=
            List.mem_map.mpr ⟨(2 * b.val, 2 * a.val), h2, rfl⟩
          have ha3 : 2 * a.val ≠ e11.vertex := by omega
          have hb3 : 2 * b.val ≠ e11.vertex := by omega
          simpa [Function.update_of_ne ha3, Function.update_of_ne hb3] using hmem
      · rw [SimpleGraph.fromEdgeSet_adj] at habE
        have hpair : (a = u ∧ b = v) ∨ (a = v ∧ b = u) :=
          Sym2.eq_iff.mp (Set.mem_singleton_iff.mp habE.1)
        have huv2 : (2 * u.val, 2 * v.val) ∈ U2.edges := by
          have hmem : Prod.map (Function.update id e11.vertex dv1.vertex)
              (Function.update id e11.vertex dv1.vertex) (2 * u.val, 3) ∈ U2.edges :=
            List.mem_map.mpr ⟨(2 * u.val, 3), hEdgeU1_01, rfl⟩
          have hu3 : 2 * u.val ≠ e11.vertex := by omega
          rw [Prod.map_apply, Function.update_of_ne hu3, id_eq, he11v, Function.update_self,
            hdv1v] at hmem
          exact hmem
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl huv2
        · exact Or.inr huv2
    · -- `v` is isolated in `LG`! Map `v ↦ 3` and every other `x ↦ 2 * x.val` in `U1`!
      push Not at hv
      have hv_no_adj : ∀ w : Fin n, ¬ G.Adj v w := by
        intro w hvw
        have hnw : v.val ≠ w.val := fun h => G.ne_of_adj hvw (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hnw with hlt | hgt
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
            ((mem_toListedGraph_edges G (v.val, w.val)).mpr ⟨v.isLt, w.isLt, hlt, hvw⟩)
          have hdv : Dart.vertex (G := LG) (⟨k, hk⟩, false) = v.val := by
            rw [dart_vertex_false]; exact congrArg Prod.fst hget
          exact hv _ hdv
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
            ((mem_toListedGraph_edges G (w.val, v.val)).mpr ⟨w.isLt, v.isLt, hgt, hvw.symm⟩)
          have hdv : Dart.vertex (G := LG) (⟨k, hk⟩, true) = v.val := by
            rw [dart_vertex_true]; exact congrArg Prod.snd hget
          exact hv _ hdv
      let fv : Fin n → ℕ := fun x => if x = v then 3 else 2 * x.val
      have hfv_inj : Function.Injective fv := by
        intro a b hab
        dsimp only [fv] at hab
        by_cases ha : a = v <;> by_cases hb : b = v <;> simp only [ha, hb, ↓reduceIte] at hab
        · exact ha.trans hb.symm
        · omega
        · omega
        · exact Fin.ext (by omega)
      let φ : Fin n ↪ ℕ := ⟨fv, hfv_inj⟩
      have hφ : ∀ x, φ x = fv x := fun _ => rfl
      refine isPlanarGraph_of_listed_supergraph _ U1 φ hU1 ⟨r1, hr1⟩ ?_
      intro a b hab
      rw [hφ, hφ]
      rcases hab with habG | habE
      · have ha : a ≠ v := fun h => hv_no_adj b (h ▸ habG)
        have hb : b ≠ v := fun h => hv_no_adj a (h ▸ habG.symm)
        simp only [fv, ha, hb, ↓reduceIte]
        exact hEdgeU1_LG a b habG
      · rw [SimpleGraph.fromEdgeSet_adj] at habE
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp habE.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by simpa [fv, hne] using hEdgeU1_01)
        · exact Or.inr (by simpa [fv, hne] using hEdgeU1_01)
  · -- `u` is isolated in `LG`!
    push Not at hu
    have hu_no_adj : ∀ w : Fin n, ¬ G.Adj u w := by
      intro w huw
      have hnw : u.val ≠ w.val := fun h => G.ne_of_adj huw (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hnw with hlt | hgt
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
          ((mem_toListedGraph_edges G (u.val, w.val)).mpr ⟨u.isLt, w.isLt, hlt, huw⟩)
        have hdu : Dart.vertex (G := LG) (⟨k, hk⟩, false) = u.val := by
          rw [dart_vertex_false]; exact congrArg Prod.fst hget
        exact hu _ hdu
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
          ((mem_toListedGraph_edges G (w.val, u.val)).mpr ⟨w.isLt, u.isLt, hgt, huw.symm⟩)
        have hdu : Dart.vertex (G := LG) (⟨k, hk⟩, true) = u.val := by
          rw [dart_vertex_true]; exact congrArg Prod.snd hget
        exact hu _ hdu
    by_cases hv : ∃ dv : Dart LG, dv.vertex = v.val
    · obtain ⟨dv, hdv⟩ := hv
      let dvU : Dart U := disjointDartEquiv LG E1 (Sum.inl dv)
      have hdvUv : dvU.vertex = 2 * v.val := by
        simp [dvU, vertex_disjointDartEquiv_inl, hdv]
      have hsep1 : ¬ RotationCertificate.SameComponent U dvU.vertex e1.vertex :=
        hNotSame_even_odd dv true
      have hne1 : dvU.vertex ≠ e1.vertex := by omega
      let U1 := mergeGraph dvU e1
      let r1 : RotationSystem U1 := rU.mergeVertices dvU e1 hne1
      have hU1 := mergeGraph_endpoints_declared dvU e1 hU
      have hr1 : r1.NumericalGenusZero :=
        rU.numericalGenusZero_mergeVertices_of_not_sameComponent hU hrU dvU e1 hne1 hsep1
      have hEdgeU1_01 : (1, 2 * v.val) ∈ U1.edges := by
        have hmem : Prod.map (Function.update id e1.vertex dvU.vertex)
            (Function.update id e1.vertex dvU.vertex) (1, 3) ∈ U1.edges :=
          List.mem_map.mpr ⟨(1, 3), hEdge01, rfl⟩
        simpa [he1v, hdvUv] using hmem
      let fu : Fin n → ℕ := fun x => if x = u then 1 else 2 * x.val
      have hfu_inj : Function.Injective fu := by
        intro a b hab
        dsimp only [fu] at hab
        by_cases ha : a = u <;> by_cases hb : b = u <;> simp only [ha, hb, ↓reduceIte] at hab
        · exact ha.trans hb.symm
        · omega
        · omega
        · exact Fin.ext (by omega)
      let φ : Fin n ↪ ℕ := ⟨fu, hfu_inj⟩
      have hφ : ∀ x, φ x = fu x := fun _ => rfl
      refine isPlanarGraph_of_listed_supergraph _ U1 φ hU1 ⟨r1, hr1⟩ ?_
      intro a b hab
      rw [hφ, hφ]
      rcases hab with habG | habE
      · have ha : a ≠ u := fun h => hu_no_adj b (h ▸ habG)
        have hb : b ≠ u := fun h => hu_no_adj a (h ▸ habG.symm)
        simp only [fu, ha, hb, ↓reduceIte]
        rcases hEdgeLG a b habG with h1 | h2
        · left
          have hmem : Prod.map (Function.update id e1.vertex dvU.vertex)
              (Function.update id e1.vertex dvU.vertex) (2 * a.val, 2 * b.val) ∈ U1.edges :=
            List.mem_map.mpr ⟨(2 * a.val, 2 * b.val), h1, rfl⟩
          have ha3 : 2 * a.val ≠ e1.vertex := by omega
          have hb3 : 2 * b.val ≠ e1.vertex := by omega
          simpa [Function.update_of_ne ha3, Function.update_of_ne hb3] using hmem
        · right
          have hmem : Prod.map (Function.update id e1.vertex dvU.vertex)
              (Function.update id e1.vertex dvU.vertex) (2 * b.val, 2 * a.val) ∈ U1.edges :=
            List.mem_map.mpr ⟨(2 * b.val, 2 * a.val), h2, rfl⟩
          have ha3 : 2 * a.val ≠ e1.vertex := by omega
          have hb3 : 2 * b.val ≠ e1.vertex := by omega
          simpa [Function.update_of_ne ha3, Function.update_of_ne hb3] using hmem
      · rw [SimpleGraph.fromEdgeSet_adj] at habE
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp habE.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by simpa [fu, hne.symm] using hEdgeU1_01)
        · exact Or.inr (by simpa [fu, hne.symm] using hEdgeU1_01)
    · -- Both `u` and `v` are isolated in `LG`! Map `u ↦ 1`, `v ↦ 3`, others `x ↦ 2 * x.val` in `U`!
      push Not at hv
      have hv_no_adj : ∀ w : Fin n, ¬ G.Adj v w := by
        intro w hvw
        have hnw : v.val ≠ w.val := fun h => G.ne_of_adj hvw (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hnw with hlt | hgt
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
            ((mem_toListedGraph_edges G (v.val, w.val)).mpr ⟨v.isLt, w.isLt, hlt, hvw⟩)
          have hdv : Dart.vertex (G := LG) (⟨k, hk⟩, false) = v.val := by
            rw [dart_vertex_false]; exact congrArg Prod.fst hget
          exact hv _ hdv
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
            ((mem_toListedGraph_edges G (w.val, v.val)).mpr ⟨w.isLt, v.isLt, hgt, hvw.symm⟩)
          have hdv : Dart.vertex (G := LG) (⟨k, hk⟩, true) = v.val := by
            rw [dart_vertex_true]; exact congrArg Prod.snd hget
          exact hv _ hdv
      let fuv : Fin n → ℕ := fun x => if x = u then 1 else if x = v then 3 else 2 * x.val
      have hfuv_inj : Function.Injective fuv := by
        intro a b hab
        dsimp only [fuv] at hab
        by_cases ha : a = u <;> by_cases hb : b = u
        · exact ha.trans hb.symm
        · simp only [ha, hb, ↓reduceIte] at hab; split_ifs at hab <;> omega
        · simp only [ha, hb, ↓reduceIte] at hab; split_ifs at hab <;> omega
        · simp only [ha, hb, ↓reduceIte] at hab
          by_cases hav : a = v <;> by_cases hbv : b = v
          · exact hav.trans hbv.symm
          · simp only [hav, hbv, ↓reduceIte] at hab; omega
          · simp only [hav, hbv, ↓reduceIte] at hab; omega
          · simp only [hav, hbv, ↓reduceIte] at hab; exact Fin.ext (by omega)
      let φ : Fin n ↪ ℕ := ⟨fuv, hfuv_inj⟩
      have hφ : ∀ x, φ x = fuv x := fun _ => rfl
      refine isPlanarGraph_of_listed_supergraph _ U φ hU ⟨rU, hrU⟩ ?_
      intro a b hab
      rw [hφ, hφ]
      rcases hab with habG | habE
      · have hau : a ≠ u := fun h => hu_no_adj b (h ▸ habG)
        have hbu : b ≠ u := fun h => hu_no_adj a (h ▸ habG.symm)
        have hav : a ≠ v := fun h => hv_no_adj b (h ▸ habG)
        have hbv : b ≠ v := fun h => hv_no_adj a (h ▸ habG.symm)
        simp only [fuv, hau, hbu, hav, hbv, ↓reduceIte]
        exact hEdgeLG a b habG
      · rw [SimpleGraph.fromEdgeSet_adj] at habE
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp habE.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by simpa [fuv, hne.symm] using hEdge01)
        · exact Or.inr (by simpa [fuv, hne.symm] using hEdge01)

/-- Every finite forest (acyclic simple graph) is planar (`intro.tex:59`). -/
theorem isPlanarGraph_of_isAcyclic {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic) :
    IsPlanarGraph G := by
  classical
  suffices ∀ (m : ℕ) (H : SimpleGraph (Fin n)), H.IsAcyclic → H.edgeFinset.card = m →
      IsPlanarGraph H from this G.edgeFinset.card G hG rfl
  intro m
  induction m with
  | zero =>
    intro H _ hcard
    have hbot : H = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hmem : s(u, v) ∈ H.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]; exact hadj
      have := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    subst hbot
    exact isPlanarGraph_bot n
  | succ m ih =>
    intro H hH hcard
    have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      let H' := H.deleteEdges {s(u, v)}
      have hH'le : H' ≤ H := SimpleGraph.deleteEdges_le _
      have hH'ac : H'.IsAcyclic := fun w p hp => hH (p.mapLe hH'le) (hp.mapLe hH'le)
      have hH'card : H'.edgeFinset.card = m := by
        have hsub : H'.edgeFinset = H.edgeFinset.erase s(u, v) := by
          ext x
          simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
        rw [hsub, Finset.card_erase_of_mem he, hcard]; omega
      have hH'pl : IsPlanarGraph H' := ih H' hH'ac (by convert hH'card)
      have hnotreach : ¬ H'.Reachable u v := by
        rintro ⟨w⟩
        let p := w.toPath
        have hp_no_uv : s(u, v) ∉ p.1.edges := by
          intro hmem
          have hsub := SimpleGraph.Walk.edges_toPath_subset_edges w hmem
          have := SimpleGraph.Walk.edges_subset_edgeSet w hsub
          rw [SimpleGraph.edgeSet_deleteEdges] at this
          exact this.2 rfl
        have hp1 : (p.1.mapLe hH'le).IsPath := p.2.mapLe hH'le
        have hp2 : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
          SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
            simp [H.ne_of_adj hadj])
        have heq := (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hH u v).elim ⟨_, hp1⟩ ⟨_, hp2⟩
        have hmap_edges : ∀ {a b} (q : H'.Walk a b), (q.mapLe hH'le).edges = q.edges := by
          intro a b q
          induction q with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        have heq' : p.1.mapLe hH'le = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
          congrArg Subtype.val heq
        have hmem : s(u, v) ∈ (p.1.mapLe hH'le).edges := by
          rw [heq']
          simp
        rw [hmap_edges] at hmem
        exact hp_no_uv hmem
      have hHeq : H = H' ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
        ext a b
        simp only [H', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, SimpleGraph.fromEdgeSet_adj]
        constructor
        · intro h
          by_cases heq : s(a, b) = s(u, v)
          · exact Or.inr ⟨heq, H.ne_of_adj h⟩
          · exact Or.inl ⟨h, heq⟩
        · rintro (⟨h, _⟩ | ⟨heq, _⟩)
          · exact h
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj
            · exact hadj.symm
      rw [hHeq]
      exact isPlanarGraph_addEdge_of_not_reachable H' u v hnotreach hH'pl

/-- Every formula's underlying graph is planar (`intro.tex:59`). -/
theorem ArithCircuit.IsFormula.isPlanar {F ι : Type*} {Φ : ArithCircuit F ι}
    (h : Φ.IsFormula) : Φ.IsPlanar :=
  (ArithCircuit.isPlanar_iff Φ).mpr
    (isPlanarGraph_of_isAcyclic Φ.underlyingGraph ((ArithCircuit.isFormula_iff Φ).mp h))

/-- Contracting an edge `{u, v}` of a planar graph (identifying `u` with `v` and keeping all other
edges as a simple graph) preserves planarity. -/
theorem isPlanarGraph_contractEdge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hadj : G.Adj u v) (hG : IsPlanarGraph G) :
    IsPlanarGraph (SimpleGraph.fromRel fun a b : Fin n =>
      a ≠ u ∧ b ≠ u ∧
      (G.Adj a b ∨ (a = v ∧ G.Adj u b) ∨ (b = v ∧ G.Adj a u))) := by
  classical
  have huv : u ≠ v := G.ne_of_adj hadj
  obtain ⟨rG, hrG⟩ := (isPlanarGraph_iff_exists_rotationSystem G).mp hG
  let LG := toListedGraph G
  have hLG := toListedGraph_endpoints_declared G
  have hex : ∃ i : Fin LG.edges.length,
      (Dart.vertex (G := LG) (i, false) = u.val ∧ Dart.vertex (G := LG) (i, true) = v.val) ∨
      (Dart.vertex (G := LG) (i, false) = v.val ∧ Dart.vertex (G := LG) (i, true) = u.val) := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
        ((mem_toListedGraph_edges G (u.val, v.val)).mpr ⟨u.isLt, v.isLt, hlt, hadj⟩)
      refine ⟨⟨k, hk⟩, Or.inl ?_⟩
      rw [dart_vertex_false, dart_vertex_true]
      exact ⟨congrArg Prod.fst hget, congrArg Prod.snd hget⟩
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
        ((mem_toListedGraph_edges G (v.val, u.val)).mpr ⟨v.isLt, u.isLt, hgt, hadj.symm⟩)
      refine ⟨⟨k, hk⟩, Or.inr ?_⟩
      rw [dart_vertex_false, dart_vertex_true]
      exact ⟨congrArg Prod.fst hget, congrArg Prod.snd hget⟩
  obtain ⟨i, hi⟩ := hex
  obtain ⟨K, a, b, e, hKv, hKe, _, hve, _, _, ha, hb⟩ := Graph.exists_lastEdge_reindex LG i
  -- Move edge `i` to the end and orient so its first endpoint is `u.val` and second is `v.val`.
  let de : Dart LG ≃ Dart (lastEdgeGraph K a b) := e.prodCongr (Equiv.refl Bool)
  have hdv : ∀ x y : Dart LG, (de x).vertex = (de y).vertex ↔ x.vertex = y.vertex := by
    rintro ⟨ix, bx⟩ ⟨iy, by_⟩
    change Dart.vertex (e ix, bx) = Dart.vertex (e iy, by_) ↔
      Dart.vertex (ix, bx) = Dart.vertex (iy, by_)
    rw [hve, hve]
  have hL : ∀ w ∈ (lastEdgeGraph K a b).incidenceVertices, w ∈ (lastEdgeGraph K a b).vertices :=
    Graph.endpoints_declared_edge_reindex e hve (fun w => by simp [lastEdgeGraph, hKv]) hLG
  have hrL : (rG.transport de hdv).NumericalGenusZero :=
    rG.numericalGenusZero_transport de hdv (fun _ => rfl) hLG hL hrG
  have hab_ne : a ≠ b := by
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [ha, hb, h1, h2]
    · exact Fin.val_ne_of_ne huv
    · exact Fin.val_ne_of_ne huv.symm
  let C := contractLastEdgeGraph K a b
  let rC := (rG.transport de hdv).contractLastEdge hab_ne
  have hC := endpoints_declared_contractLastEdge hL
  have hrC : rC.NumericalGenusZero :=
    (rG.transport de hdv).numericalGenusZero_contractLastEdge hab_ne hL hrL
  -- Note `a, b` are either `(u.val, v.val)` (so `u ↦ v`) or `(v.val, u.val)` (so `v ↦ u`)!
  -- Define `φ : Fin n ↪ ℕ` sending `v` to `b` and `u` to `n + 1` (unused), others to `x.val`!
  let φ : Fin n ↪ ℕ := ⟨fun x => if x = u then n + 1 else if x = v then b else x.val, by
    intro x y hxy
    have hbuv : b = v.val ∨ b = u.val := by
      rcases hi with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inl (hb.trans h2); exact Or.inr (hb.trans h2)]
    have hblt : b < n := by rcases hbuv with h | h <;> rw [h] <;> exact Fin.isLt _
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact hxu.trans hyu.symm
    · simp only [hxu, hyu, ↓reduceIte] at hxy; split_ifs at hxy <;> omega
    · simp only [hxu, hyu, ↓reduceIte] at hxy; split_ifs at hxy <;> omega
    · simp only [hxu, hyu, ↓reduceIte] at hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact hxv.trans hyv.symm
      · simp only [hxv, hyv, ↓reduceIte] at hxy
        rcases hbuv with hb' | hb'
        · exact absurd (Fin.ext (hb'.symm.trans hxy)).symm hyv
        · exact absurd (Fin.ext (hb'.symm.trans hxy)).symm hyu
      · simp only [hxv, hyv, ↓reduceIte] at hxy
        rcases hbuv with hb' | hb'
        · exact absurd (Fin.ext (hxy.trans hb')) hxv
        · exact absurd (Fin.ext (hxy.trans hb')) hxu
      · simp only [hxv, hyv, ↓reduceIte] at hxy; exact Fin.ext hxy⟩
  refine isPlanarGraph_of_listed_supergraph _ C φ hC ⟨rC, hrC⟩ ?_
  intro x y hxy
  rw [SimpleGraph.fromRel_adj] at hxy
  have hxy_ne : x ≠ y := hxy.1
  -- Helper: any edge `G.Adj p q` with `{p, q} ≠ {u, v}` survives in `K.edges`, hence its image
  -- under `Function.update id a b` survives in `C.edges`!
  have hupd_eq : ∀ w : Fin n, w ≠ u → Function.update id a b w.val = φ w := by
    intro w hwu
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha' : a = u.val := ha.trans h1
      have hb' : b = v.val := hb.trans h2
      have hwa : w.val ≠ a := by rw [ha']; exact Fin.val_ne_of_ne hwu
      rw [Function.update_of_ne hwa]
      by_cases hwv : w = v
      · subst hwv; change w.val = if w = u then n + 1 else if w = w then b else w.val
        simp [hwu, hb']
      · change w.val = if w = u then n + 1 else if w = v then b else w.val
        simp [hwu, hwv]
    · have ha' : a = v.val := ha.trans h1
      have hb' : b = u.val := hb.trans h2
      by_cases hwv : w = v
      · subst hwv
        rw [← ha', Function.update_self]
        change b = if w = u then n + 1 else if w = w then b else w.val
        simp [hwu]
      · have hwa : w.val ≠ a := by rw [ha']; exact Fin.val_ne_of_ne hwv
        rw [Function.update_of_ne hwa]
        change w.val = if w = u then n + 1 else if w = v then b else w.val
        simp [hwu, hwv]
  have hupd_u : Function.update id a b u.val = φ v := by
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha' : a = u.val := ha.trans h1
      rw [← ha', Function.update_self]
      change b = if v = u then n + 1 else if v = v then b else v.val
      simp [huv.symm]
    · have ha' : a = v.val := ha.trans h1
      have hb' : b = u.val := hb.trans h2
      have hua : u.val ≠ a := by rw [ha']; exact Fin.val_ne_of_ne huv
      rw [Function.update_of_ne hua]
      change u.val = if v = u then n + 1 else if v = v then b else v.val
      simp [huv.symm, hb']
  have hmemC : ∀ p q : Fin n, G.Adj p q → ¬ (p = u ∧ q = v) → ¬ (p = v ∧ q = u) →
      (Function.update id a b p.val, Function.update id a b q.val) ∈ C.edges ∨
      (Function.update id a b q.val, Function.update id a b p.val) ∈ C.edges := by
    intro p q hpq h1 h2
    have hpq_ne : p.val ≠ q.val := Fin.val_ne_of_ne (G.ne_of_adj hpq)
    have hmem_erase : ∀ r : ℕ × ℕ, r ∈ LG.edges → r ≠ LG.edges[i.val] → r ∈ K.edges := by
      intro r hr hne
      rw [hKe]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have hji : j ≠ i.val := fun h => hne (by subst h; rfl)
      exact mem_eraseIdx_of_getElem_ne LG.edges i.isLt hj hji
    have hLGi : LG.edges[i.val] = (u.val, v.val) ∨ LG.edges[i.val] = (v.val, u.val) := by
      have hed : LG.edges[i.val] =
          (Dart.vertex (G := LG) (i, false), Dart.vertex (G := LG) (i, true)) :=
        Dart.edge_eq_vertices i
      rw [hed]
      rcases hi with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> [exact Or.inl (Prod.ext h1' h2');
        exact Or.inr (Prod.ext h1' h2')]
    rcases Nat.lt_or_gt_of_ne hpq_ne with hlt | hgt
    · have hmem := (mem_toListedGraph_edges G (p.val, q.val)).mpr ⟨p.isLt, q.isLt, hlt, hpq⟩
      have hne : (p.val, q.val) ≠ LG.edges[i.val] := by
        intro heq
        rcases hLGi with h' | h' <;> rw [h'] at heq
        · exact h1 ⟨Fin.ext (Prod.mk.inj heq).1, Fin.ext (Prod.mk.inj heq).2⟩
        · exact h2 ⟨Fin.ext (Prod.mk.inj heq).1, Fin.ext (Prod.mk.inj heq).2⟩
      exact Or.inl (List.mem_map.mpr ⟨(p.val, q.val), hmem_erase _ hmem hne, rfl⟩)
    · have hmem := (mem_toListedGraph_edges G (q.val, p.val)).mpr ⟨q.isLt, p.isLt, hgt, hpq.symm⟩
      have hne : (q.val, p.val) ≠ LG.edges[i.val] := by
        intro heq
        rcases hLGi with h' | h' <;> rw [h'] at heq
        · exact h2 ⟨Fin.ext (Prod.mk.inj heq).2, Fin.ext (Prod.mk.inj heq).1⟩
        · exact h1 ⟨Fin.ext (Prod.mk.inj heq).2, Fin.ext (Prod.mk.inj heq).1⟩
      exact Or.inr (List.mem_map.mpr ⟨(q.val, p.val), hmem_erase _ hmem hne, rfl⟩)
  -- Unpack the disjunction `hxy.2`.
  have hrel : ∀ x y : Fin n, x ≠ y → x ≠ u → y ≠ u →
      (G.Adj x y ∨ (x = v ∧ G.Adj u y) ∨ (y = v ∧ G.Adj x u)) →
      (φ x, φ y) ∈ C.edges ∨ (φ y, φ x) ∈ C.edges := by
    intro a' b' hab' hau hbu hdisj
    rcases hdisj with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
    · rw [← hupd_eq a' hau, ← hupd_eq b' hbu]
      exact hmemC a' b' h1 (fun h => hau h.1) (fun h => hbu h.2)
    · rw [← hupd_u, ← hupd_eq b' hbu]
      exact hmemC u b' h2 (fun h => hab' h.2.symm) (fun h => huv h.1)
    · rw [← hupd_eq a' hau, ← hupd_u]
      exact hmemC a' u h3 (fun h => hau h.1) (fun h => hab' h.1)
  rcases hxy.2 with ⟨hxu, hyu, h⟩ | ⟨hyu, hxu, h⟩
  · exact hrel x y hxy_ne hxu hyu h
  · exact (hrel y x hxy_ne.symm hyu hxu h).symm

/-- Adding a new pendant vertex `Fin.last n` attached to a single existing vertex `u` preserves
planarity. -/
theorem isPlanarGraph_addPendant {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (hG : IsPlanarGraph G) :
    IsPlanarGraph (SimpleGraph.fromRel fun a b : Fin (n + 1) =>
      (∃ (ha : a.val < n) (hb : b.val < n), G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩) ∨
      (a = Fin.last n ∧ b = u.castSucc)) := by
  classical
  let Gext : SimpleGraph (Fin (n + 1)) := SimpleGraph.fromRel fun a b =>
    ∃ (ha : a.val < n) (hb : b.val < n), G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
  have hGext_pl : IsPlanarGraph Gext := by
    let LG := toListedGraph G
    obtain ⟨rG, hrG⟩ := (isPlanarGraph_iff_exists_rotationSystem G).mp hG
    let φ : Fin (n + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    refine isPlanarGraph_of_listed_supergraph Gext LG φ (toListedGraph_endpoints_declared G)
      ⟨rG, hrG⟩ ?_
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab
    have hinner : ∀ x y : Fin (n + 1),
        (∃ (hx : x.val < n) (hy : y.val < n), G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩) →
        (x.val, y.val) ∈ LG.edges ∨ (y.val, x.val) ∈ LG.edges := by
      rintro x y ⟨hx, hy, hadj⟩
      have hne : x.val ≠ y.val := fun h => G.ne_of_adj hadj (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ((mem_toListedGraph_edges G _).mpr ⟨hx, hy, hlt, hadj⟩)
      · exact Or.inr ((mem_toListedGraph_edges G _).mpr ⟨hy, hx, hgt, hadj.symm⟩)
    rcases hab.2 with h1 | h2
    · exact hinner a b h1
    · exact (hinner b a h2).symm
  have hnotreach : ¬ Gext.Reachable (Fin.last n) u.castSucc := by
    rintro ⟨w⟩
    have hne : Fin.last n ≠ u.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hwalk : ∀ a b : Fin (n + 1), Gext.Walk a b → a = Fin.last n → b = Fin.last n := by
      intro a b w' ha
      cases w' with
      | nil => exact ha
      | cons hab _ =>
        subst ha
        rw [SimpleGraph.fromRel_adj] at hab
        rcases hab.2 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
        · simp at h1
        · simp at h2
    exact hne (hwalk _ _ w rfl).symm
  have hpl := isPlanarGraph_addEdge_of_not_reachable Gext (Fin.last n) u.castSucc hnotreach hGext_pl
  refine isPlanarGraph_mono ?_ hpl
  intro a b hab
  rw [SimpleGraph.fromRel_adj] at hab
  rcases hab.2 with (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)
  · exact Or.inl ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab.1, Or.inl h⟩)
  · exact Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨rfl, hab.1⟩)
  · exact Or.inl ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab.1, Or.inr h⟩)
  · exact Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨Sym2.eq_swap, hab.1⟩)


end Papers.arxiv_2509_11322
