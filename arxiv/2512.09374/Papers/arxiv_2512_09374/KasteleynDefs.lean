module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.Pfaffian
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CycleSpace
import TauCeti.GroupTheory.Perm.SwapFactors
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/-!
# Kasteleyn Orientations, Sign-Coherence Theorem, and Dual Spanning Forest Construction

Formalizes Kasteleyn's Pfaffian orientation theorem on simple planar graphs equipped with a
numerically genus-zero rotation system (`Cslib.Complexity.Graph.RotationSystem.NumericalGenusZero`):

1. **Kasteleyn Sign-Coherence Theorem**: for any Kasteleyn orientation `ori` (every face has an odd
   number of forward darts), all perfect matchings of the graph contribute with the same sign
   `ε ∈ {+1, -1}` to `pfaffian (kasteleynMatrix P ori w)`. The proof uses finite-map cycle-space
   duality (`vertexEven_iff_exists_faceColors`) and the combinatorial Euler inequality
   (`Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le`) on the two halves split by an
   alternating cycle, with no topological Jordan curve theorem needed.
2. **Dual Spanning Forest Construction**: given any rooted spanning forest of the dual graph,
   setting each tree edge's orientation flip to the subtree parity of even-oriented faces produces
   a Kasteleyn orientation whenever every connected component has an even number of vertices.

## Main definitions

* `Papers.arxiv_2512_09374.SimplePlanarGraph`: simple listed graph on `Fin (2 * m)` with a
  numerically genus-zero rotation system.
* `Papers.arxiv_2512_09374.IsKasteleynOrientation`: odd forward-dart parity on every face.
* `Papers.arxiv_2512_09374.kasteleynMatrix`: skew-symmetric signed weighted adjacency matrix.
* `Papers.arxiv_2512_09374.DualSpanningForest` & `kasteleynOriOfForest`: constructive Kasteleyn
  orientation from any dual spanning forest.

## Main results

* `Papers.arxiv_2512_09374.pfaffian_kasteleynMatrix`: Kasteleyn's Pfaffian matching theorem.
* `Papers.arxiv_2512_09374.isKasteleynOrientation_of_dualSpanningForest`: soundness of the dual
  spanning forest construction.
* `Papers.arxiv_2512_09374.exists_dualSpanningForest`: every `SimplePlanarGraph` admits a dual
  spanning forest.
-/

public section

namespace Papers.arxiv_2512_09374

open Equiv Equiv.Perm TauCeti Cslib Cslib.Complexity Cslib.Complexity.Graph

/-! ### 1. Simple Planar Graphs, Orientations, and Kasteleyn Matrices -/

section KasteleynDefs

theorem kasteleyn_perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

theorem kasteleyn_perm_mem_periodicPts {α : Type*} [Finite α] (σ : Perm α) (x : α) :
    x ∈ Function.periodicPts σ := by
  obtain ⟨k, hk0, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
  refine ⟨k, hk0, ?_⟩
  simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow] using
    congrArg (fun f : Perm α => f x) hk

/-- A simple graph on vertices `0, ..., 2 * m - 1` equipped with a numerically genus-zero
combinatorial rotation system. -/
structure SimplePlanarGraph (m : ℕ) where
  /-- Underlying finite graph of the planar embedding. -/
  graph : Graph
  /-- Combinatorial rotation system witnessing the planar embedding. -/
  rot : RotationSystem graph
  genusZero : rot.NumericalGenusZero
  vertices_eq : graph.vertices = List.range (2 * m)
  endpoints_lt : ∀ i : Fin graph.edges.length,
    (graph.edges[i]).1 < 2 * m ∧ (graph.edges[i]).2 < 2 * m
  no_loops : ∀ i : Fin graph.edges.length, (graph.edges[i]).1 ≠ (graph.edges[i]).2
  no_parallel : ∀ i j : Fin graph.edges.length,
    ({(graph.edges[i]).1, (graph.edges[i]).2} : Finset ℕ) =
      {(graph.edges[j]).1, (graph.edges[j]).2} → i = j

theorem SimplePlanarGraph.dart_vertex_lt {m : ℕ} (P : SimplePlanarGraph m) (d : Dart P.graph) :
    d.vertex < 2 * m := by
  rcases d with ⟨i, b⟩
  have h := Dart.edge_eq_vertices (G := P.graph) i
  have hlt := P.endpoints_lt i
  rw [h] at hlt
  cases b <;> [exact hlt.1; exact hlt.2]

theorem SimplePlanarGraph.endpoints_declared {m : ℕ} (P : SimplePlanarGraph m) :
    ∀ v ∈ P.graph.incidenceVertices, v ∈ P.graph.vertices := by
  intro v hv
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  let j : Fin (2 * P.graph.edges.length) :=
    ⟨i.val, i.isLt.trans_eq (Graph.incidenceVertices_length _)⟩
  let d : Dart P.graph := (Dart.indexEquiv P.graph).symm j
  have hdv : d.vertex = v := by
    have hj : d.index = i.val := congrArg Fin.val ((Dart.indexEquiv P.graph).apply_symm_apply j)
    rw [← Dart.vertex_index, hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
      Option.getD_some, ← List.get_eq_getElem]
    exact hi
  rw [P.vertices_eq, List.mem_range, ← hdv]
  exact P.dart_vertex_lt d

theorem SimplePlanarGraph.dart_vertex_ne_reverse {m : ℕ} (P : SimplePlanarGraph m)
    (d : Dart P.graph) : d.vertex ≠ d.reverse.vertex := by
  rcases d with ⟨i, b⟩
  have h := Dart.edge_eq_vertices (G := P.graph) i
  have hne := P.no_loops i
  rw [h] at hne
  cases b
  · exact hne
  · exact hne.symm

theorem SimplePlanarGraph.dart_unique {m : ℕ} (P : SimplePlanarGraph m) {d₁ d₂ : Dart P.graph}
    (h₁ : d₁.vertex = d₂.vertex) (h₂ : d₁.reverse.vertex = d₂.reverse.vertex) : d₁ = d₂ := by
  rcases d₁ with ⟨i₁, b₁⟩
  rcases d₂ with ⟨i₂, b₂⟩
  have he₁ := Dart.edge_eq_vertices (G := P.graph) i₁
  have he₂ := Dart.edge_eq_vertices (G := P.graph) i₂
  have hset : ({(P.graph.edges[i₁]).1, (P.graph.edges[i₁]).2} : Finset ℕ) =
      {(P.graph.edges[i₂]).1, (P.graph.edges[i₂]).2} := by
    rw [he₁, he₂]
    cases b₁ <;> cases b₂
    · simp only [Dart.reverse, Bool.not_false] at h₂; rw [h₁, h₂]
    · simp only [Dart.reverse, Bool.not_false, Bool.not_true] at h₂
      rw [h₁, h₂, Finset.pair_comm]
    · simp only [Dart.reverse, Bool.not_false, Bool.not_true] at h₂
      rw [h₁, h₂, Finset.pair_comm]
    · simp only [Dart.reverse, Bool.not_true] at h₂; rw [h₁, h₂]
  have hi : i₁ = i₂ := P.no_parallel i₁ i₂ hset
  subst hi
  have hne := P.no_loops i₁
  rw [he₁] at hne
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd h₁ hne
  · exact absurd h₁.symm hne
  · rfl

/-- Whether edge orientation `ori` directs dart `d` forward (`d.vertex → d.reverse.vertex`). -/
@[expose] def dartFwd {G : Graph} (ori : Fin G.edges.length → Bool) (d : Dart G) : Bool :=
  xor (ori d.1) d.2

theorem dartFwd_eq {G : Graph} (ori : Fin G.edges.length → Bool) (d : Dart G) :
    dartFwd ori d = xor (ori d.1) d.2 := rfl

theorem dartFwd_reverse {G : Graph} (ori : Fin G.edges.length → Bool) (d : Dart G) :
    dartFwd ori d.reverse = !(dartFwd ori d) := by
  rcases d with ⟨i, b⟩
  unfold dartFwd Dart.reverse
  cases ori i <;> cases b <;> rfl

/-- Parity of the number of forward-oriented darts around a face `f` of `r`. -/
@[expose] noncomputable def faceOrientParity {G : Graph} (r : RotationSystem G)
    (ori : Fin G.edges.length → Bool) (f : r.Face) : Bool :=
  let _ := Classical.propDecidable
  parityOn (Finset.univ.filter fun d : Dart G => (Quotient.mk _ d : r.Face) = f) (dartFwd ori)

theorem faceOrientParity_eq {G : Graph} (r : RotationSystem G)
    (ori : Fin G.edges.length → Bool) (f : r.Face) :
    faceOrientParity r ori f =
      let _ := Classical.propDecidable
      parityOn (Finset.univ.filter fun d : Dart G => (Quotient.mk _ d : r.Face) = f)
        (dartFwd ori) := rfl

/-- A Kasteleyn orientation on a rotation system `r` has an odd number of forward darts around
every face `f : r.Face`. -/
@[expose] def IsKasteleynOrientation {G : Graph} (r : RotationSystem G)
    (ori : Fin G.edges.length → Bool) : Prop :=
  ∀ f : r.Face, faceOrientParity r ori f = true

/-- Skew-symmetric Kasteleyn weighted adjacency matrix of `P` under edge orientation `ori` and
edge weights `w`. -/
noncomputable def kasteleynMatrix {m : ℕ} {R : Type*} [CommRing R] (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (w : Fin P.graph.edges.length → R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  fun u v =>
    @dite _ (∃ d : Dart P.graph, d.vertex = u.val ∧ d.reverse.vertex = v.val)
      (Classical.propDecidable _)
      (fun h =>
        (if dartFwd ori (Classical.choose h) then (1 : ℤ) else -1) • w (Classical.choose h).1)
      (fun _ => 0)

theorem kasteleynMatrix_apply_of_dart {m : ℕ} {R : Type*} [CommRing R] (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (w : Fin P.graph.edges.length → R)
    {u v : Fin (2 * m)} {d : Dart P.graph} (hu : d.vertex = u.val) (hv : d.reverse.vertex = v.val) :
    kasteleynMatrix P ori w u v = (if dartFwd ori d then (1 : ℤ) else -1) • w d.1 := by
  classical
  have hex : ∃ e : Dart P.graph, e.vertex = u.val ∧ e.reverse.vertex = v.val := ⟨d, hu, hv⟩
  unfold kasteleynMatrix
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = d :=
    P.dart_unique (hspec.1.trans hu.symm) (hspec.2.trans hv.symm)
  rw [heq]

theorem kasteleynMatrix_apply_of_not_dart {m : ℕ} {R : Type*} [CommRing R] (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (w : Fin P.graph.edges.length → R)
    {u v : Fin (2 * m)} (h : ¬ ∃ d : Dart P.graph, d.vertex = u.val ∧ d.reverse.vertex = v.val) :
    kasteleynMatrix P ori w u v = 0 := by
  classical
  unfold kasteleynMatrix
  exact dite_eq_right h

theorem kasteleynMatrix_isSkewSymm {m : ℕ} {R : Type*} [CommRing R] (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (w : Fin P.graph.edges.length → R) :
    IsSkewSymm (kasteleynMatrix P ori w) := by
  classical
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · unfold kasteleynMatrix
    refine dite_eq_right fun ⟨d, h1, h2⟩ => P.dart_vertex_ne_reverse d (h1.trans h2.symm)
  · by_cases h : ∃ d : Dart P.graph, d.vertex = u.val ∧ d.reverse.vertex = v.val
    · obtain ⟨d, hu, hv⟩ := h
      have hrev : d.reverse.vertex = v.val ∧ d.reverse.reverse.vertex = u.val := by
        simpa using And.intro hv hu
      rw [kasteleynMatrix_apply_of_dart P ori w hu hv,
        kasteleynMatrix_apply_of_dart P ori w hrev.1 hrev.2, dartFwd_reverse]
      change (if !dartFwd ori d then (1 : ℤ) else -1) • w d.1 = _
      cases dartFwd ori d <;> simp
    · have h' : ¬ ∃ d : Dart P.graph, d.vertex = v.val ∧ d.reverse.vertex = u.val := by
        rintro ⟨d, hv, hu⟩
        exact h ⟨d.reverse, by simpa using hu, by simpa using hv⟩
      unfold kasteleynMatrix
      rw [dite_eq_right h, dite_eq_right h', neg_zero]

/-- A perfect matching `M` of `Fin (2 * m)` is supported on the edges of `P`. -/
@[expose] def IsGraphMatching {m : ℕ} (P : SimplePlanarGraph m)
    (M : PerfectMatching (Fin (2 * m))) : Prop :=
  ∀ u : Fin (2 * m), ∃ d : Dart P.graph, d.vertex = u.val ∧ d.reverse.vertex = (M.val u).val

/-- The finset of edge indices of `P` used by a perfect matching `M`. -/
def matchingEdgeSet {m : ℕ} (P : SimplePlanarGraph m)
    (M : PerfectMatching (Fin (2 * m))) : Finset (Fin P.graph.edges.length) :=
  Finset.univ.filter fun i =>
    ∃ u : Fin (2 * m),
      (Dart.vertex (G := P.graph) (i, false) = u.val ∧
        Dart.vertex (G := P.graph) (i, true) = (M.val u).val) ∨
      (Dart.vertex (G := P.graph) (i, true) = u.val ∧
        Dart.vertex (G := P.graph) (i, false) = (M.val u).val)

/-- The `±1` Kasteleyn sign of a perfect matching `M` under orientation `ori`. -/
noncomputable def kasteleynSign {m : ℕ} (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (M : PerfectMatching (Fin (2 * m))) : ℤ :=
  pfaffianTerm (kasteleynMatrix P ori (fun _ => (1 : ℤ))) M

theorem kasteleynSign_eq_pfaffianTerm {m : ℕ} (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (M : PerfectMatching (Fin (2 * m))) :
    kasteleynSign P ori M = pfaffianTerm (kasteleynMatrix P ori (fun _ => (1 : ℤ))) M := by rfl

theorem pfaffianTerm_kasteleynMatrix_of_not_mem {m : ℕ} {R : Type*} [CommRing R]
    (P : SimplePlanarGraph m) (ori : Fin P.graph.edges.length → Bool)
    (w : Fin P.graph.edges.length → R) {M : PerfectMatching (Fin (2 * m))}
    (hM : ¬ IsGraphMatching P M) :
    pfaffianTerm (kasteleynMatrix P ori w) M = 0 := by
  classical
  unfold IsGraphMatching at hM; push Not at hM
  obtain ⟨u, hu⟩ := hM
  obtain ⟨π, hπ⟩ := matchingOfPerm_surjective M
  rw [pfaffianTerm_eq_dirTerm (kasteleynMatrix_isSkewSymm P ori w) hπ]
  dsimp only [dirTerm_eq]
  obtain ⟨i, hi⟩ := π.surjective u
  let r : Fin m := ⟨i.val / 2, by omega⟩
  have hzero : kasteleynMatrix P ori w (π ⟨2 * r.val, by omega⟩) (π ⟨2 * r.val + 1, by omega⟩) =
      0 := by
    by_cases hev : i.val % 2 = 0
    · have hi0 : i = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
      have h0 : π ⟨2 * r.val, by omega⟩ = u := hi0 ▸ hi
      have h1 : π ⟨2 * r.val + 1, by omega⟩ = M.val u := by
        rw [← hπ, ← h0, matchingOfPerm_apply_even]
      rw [h0, h1]; unfold kasteleynMatrix
      exact dite_eq_right fun ⟨d, hd1, hd2⟩ => hu d hd1 hd2
    · have hi1 : i = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
      have h1 : π ⟨2 * r.val + 1, by omega⟩ = u := hi1 ▸ hi
      have h0 : π ⟨2 * r.val, by omega⟩ = M.val u := by
        rw [← hπ, ← h1, matchingOfPerm_apply_odd]
      rw [h0, h1]; unfold kasteleynMatrix
      refine dite_eq_right fun ⟨d, hd1, hd2⟩ => hu d.reverse ?_ ?_
      · simpa using hd2
      · simpa using hd1
  rw [Finset.prod_eq_zero (Finset.mem_univ r) hzero, smul_zero]

theorem pfaffianTerm_kasteleynMatrix_of_mem {m : ℕ} {R : Type*} [CommRing R]
    (P : SimplePlanarGraph m) (ori : Fin P.graph.edges.length → Bool)
    (w : Fin P.graph.edges.length → R) {M : PerfectMatching (Fin (2 * m))}
    (hM : IsGraphMatching P M) :
    pfaffianTerm (kasteleynMatrix P ori w) M =
      kasteleynSign P ori M • ∏ i ∈ matchingEdgeSet P M, w i ∧
    (kasteleynSign P ori M = 1 ∨ kasteleynSign P ori M = -1) := by
  classical
  obtain ⟨π, hπ⟩ := matchingOfPerm_surjective M
  rw [pfaffianTerm_eq_dirTerm (kasteleynMatrix_isSkewSymm P ori w) hπ]
  unfold kasteleynSign
  rw [pfaffianTerm_eq_dirTerm (kasteleynMatrix_isSkewSymm P ori (fun _ => (1 : ℤ))) hπ]
  dsimp only [dirTerm_eq]
  have hdart : ∀ r : Fin m, ∃ d : Dart P.graph,
      d.vertex = (π ⟨2 * r.val, by omega⟩).val ∧
      d.reverse.vertex = (π ⟨2 * r.val + 1, by omega⟩).val := by
    intro r
    have h1 := hM (π ⟨2 * r.val, by omega⟩)
    rw [← hπ, matchingOfPerm_apply_even] at h1
    exact h1
  let dr (r : Fin m) : Dart P.graph := Classical.choose (hdart r)
  have hdr (r : Fin m) : (dr r).vertex = (π ⟨2 * r.val, by omega⟩).val ∧
      (dr r).reverse.vertex = (π ⟨2 * r.val + 1, by omega⟩).val :=
    Classical.choose_spec (hdart r)
  have htermR : ∀ r : Fin m,
      kasteleynMatrix P ori w (π ⟨2 * r.val, by omega⟩) (π ⟨2 * r.val + 1, by omega⟩) =
      (if dartFwd ori (dr r) then (1 : ℤ) else -1) • w (dr r).1 := fun r =>
    kasteleynMatrix_apply_of_dart P ori w (hdr r).1 (hdr r).2
  have htermZ : ∀ r : Fin m,
      kasteleynMatrix P ori (fun _ => (1 : ℤ))
        (π ⟨2 * r.val, by omega⟩) (π ⟨2 * r.val + 1, by omega⟩) =
      if dartFwd ori (dr r) then (1 : ℤ) else -1 := fun r => by
    simpa using kasteleynMatrix_apply_of_dart P ori (fun _ => (1 : ℤ)) (hdr r).1 (hdr r).2
  have hprodEdge : (∏ r : Fin m, w (dr r).1) = ∏ i ∈ matchingEdgeSet P M, w i := by
    refine Finset.prod_bij (fun r _ => (dr r).1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, π ⟨2 * r.val, by omega⟩, ?_⟩
      have h1 := (hdr r).1
      have h2 := (hdr r).2
      rw [← matchingOfPerm_apply_even π r, hπ] at h2
      rcases h : dr r with ⟨i, b⟩
      rw [h] at h1 h2
      cases b
      · exact Or.inl ⟨h1, by simpa [Dart.reverse] using h2⟩
      · exact Or.inr ⟨h1, by simpa [Dart.reverse] using h2⟩
    · intro r₁ _ r₂ _ heq
      have hset : ({(dr r₁).vertex, (dr r₁).reverse.vertex} : Finset ℕ) =
          {(dr r₂).vertex, (dr r₂).reverse.vertex} := by
        rcases h1 : dr r₁ with ⟨i₁, b₁⟩
        rcases h2 : dr r₂ with ⟨i₂, b₂⟩
        have hi : i₁ = i₂ := by simpa [h1, h2] using heq
        subst hi
        cases b₁ <;> cases b₂ <;> simp [Dart.reverse, Finset.pair_comm]
      have hmem : (dr r₁).vertex ∈ ({(dr r₂).vertex, (dr r₂).reverse.vertex} : Finset ℕ) :=
        hset ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, (hdr r₁).1, (hdr r₂).1, (hdr r₂).2]
        at hmem
      rcases hmem with hv | hv
      · have hval := congrArg Fin.val (π.injective (Fin.ext hv))
        dsimp only at hval
        exact Fin.ext (by omega)
      · have hval := congrArg Fin.val (π.injective (Fin.ext hv))
        dsimp only at hval
        omega
    · intro i hi
      obtain ⟨u, hor⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨k, hk⟩ := π.surjective u
      let r : Fin m := ⟨k.val / 2, by omega⟩
      refine ⟨r, Finset.mem_univ _, ?_⟩
      have hpair : ({(dr r).vertex, (dr r).reverse.vertex} : Finset ℕ) =
          {u.val, (M.val u).val} := by
        rw [(hdr r).1, (hdr r).2]
        by_cases hev : k.val % 2 = 0
        · have hk0 : k = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
          have hu0 : π ⟨2 * r.val, by omega⟩ = u := hk0 ▸ hk
          have hu1 : π ⟨2 * r.val + 1, by omega⟩ = M.val u := by
            rw [← hπ, ← hu0, matchingOfPerm_apply_even]
          rw [hu0, hu1]
        · have hk1 : k = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
          have hu1 : π ⟨2 * r.val + 1, by omega⟩ = u := hk1 ▸ hk
          have hu0 : π ⟨2 * r.val, by omega⟩ = M.val u := by
            rw [← hπ, ← hu1, matchingOfPerm_apply_odd]
          rw [hu0, hu1, Finset.pair_comm]
      have hset_i : ({(P.graph.edges[(dr r).1]).1, (P.graph.edges[(dr r).1]).2} : Finset ℕ) =
          {(P.graph.edges[i]).1, (P.graph.edges[i]).2} := by
        rw [Dart.edge_eq_vertices (dr r).1, Dart.edge_eq_vertices i]
        have h1 : ({Dart.vertex (G := P.graph) ((dr r).1, false),
            Dart.vertex (G := P.graph) ((dr r).1, true)} : Finset ℕ) =
            {(dr r).vertex, (dr r).reverse.vertex} := by
          rcases dr r with ⟨j, b⟩; cases b <;> simp [Dart.reverse, Finset.pair_comm]
        rw [h1, hpair]
        rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
        · rw [ha, hb, Finset.pair_comm]
      exact P.no_parallel (dr r).1 i hset_i
  simp_rw [htermR, htermZ, zsmul_eq_mul, Finset.prod_mul_distrib]
  refine ⟨?_, ?_⟩
  · rw [← Int.cast_prod, hprodEdge]; push_cast; ring
  · have hpm : ∀ x : Fin m → ℤ, (∀ r, x r = 1 ∨ x r = -1) →
        (∏ r : Fin m, x r) = 1 ∨ (∏ r : Fin m, x r) = -1 := by
      intro x hx
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => exact Or.inl rfl
      | cons a s _ ih =>
        rw [Finset.prod_cons]
        rcases hx a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;>
      rcases hpm (fun r => if dartFwd ori (dr r) then (1 : ℤ) else -1)
        (fun r => by cases dartFwd ori (dr r) <;> simp) with hp | hp <;>
      simp [hs, hp]

end KasteleynDefs

/-! ### 2. Induced First-Return Permutation on a Finite Subset -/

section InducedPerm

private theorem exists_pos_pow_mem_of_mem {α : Type*} [Finite α] (σ : Perm α) (S : Finset α)
    (x : S) : ∃ k : ℕ, 0 < k ∧ (σ ^ k) x.val ∈ S := by
  refine ⟨Function.minimalPeriod σ x.val,
    Function.minimalPeriod_pos_of_mem_periodicPts (kasteleyn_perm_mem_periodicPts σ x.val), ?_⟩
  rw [Perm.coe_pow, Function.iterate_minimalPeriod]
  exact x.2

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Least positive iterate of `σ` returning `x ∈ S` to `S`. -/
private def returnTime (σ : Perm α) (S : Finset α) (x : S) : ℕ :=
  Nat.find (exists_pos_pow_mem_of_mem σ S x)

private theorem returnTime_pos (σ : Perm α) (S : Finset α) (x : S) :
    0 < returnTime σ S x :=
  (Nat.find_spec (exists_pos_pow_mem_of_mem σ S x)).1

private theorem pow_returnTime_mem (σ : Perm α) (S : Finset α) (x : S) :
    (σ ^ returnTime σ S x) x.val ∈ S :=
  (Nat.find_spec (exists_pos_pow_mem_of_mem σ S x)).2

private theorem not_mem_of_lt_returnTime (σ : Perm α) (S : Finset α) (x : S) {k : ℕ}
    (hk0 : 0 < k) (hkl : k < returnTime σ S x) : (σ ^ k) x.val ∉ S := fun hm =>
  Nat.find_min (exists_pos_pow_mem_of_mem σ S x) hkl ⟨hk0, hm⟩

private def firstReturnFun (σ : Perm α) (S : Finset α) (x : S) : S :=
  ⟨(σ ^ returnTime σ S x) x.val, pow_returnTime_mem σ S x⟩

private theorem firstReturnFun_inv (σ : Perm α) (S : Finset α) (x : S) :
    firstReturnFun σ⁻¹ S (firstReturnFun σ S x) = x := by
  let y := firstReturnFun σ S x
  let k := returnTime σ S x
  have hk0 : 0 < k := returnTime_pos σ S x
  have hret : ((σ⁻¹) ^ k) y.val = x.val := by
    simp [y, firstReturnFun, k, inv_pow, ← Perm.mul_apply]
  have hle : returnTime σ⁻¹ S y ≤ k := Nat.find_min' _ ⟨hk0, hret ▸ x.2⟩
  let j := returnTime σ⁻¹ S y
  have hj0 : 0 < j := returnTime_pos σ⁻¹ S y
  have heq : j = k := by
    by_contra hne
    have hjlt : j < k := lt_of_le_of_ne hle hne
    have hmem : (σ ^ (k - j)) x.val ∈ S := by
      have h1 : (σ ^ (k - j)) x.val = ((σ⁻¹) ^ j) y.val := by
        have hkj : returnTime σ S x = j + (k - j) := by omega
        dsimp only [y, firstReturnFun]
        rw [inv_pow, ← Perm.mul_apply, hkj, pow_add, inv_mul_cancel_left]
      rw [h1]; exact pow_returnTime_mem σ⁻¹ S y
    exact not_mem_of_lt_returnTime σ S x (by omega) (by omega) hmem
  exact Subtype.ext (by
    change (σ⁻¹ ^ returnTime σ⁻¹ S y) y.val = x.val
    rw [show returnTime σ⁻¹ S y = k from heq, hret])

/-- The first-return permutation of `σ` induced on a finite subset `S`. -/
private def inducedPerm (σ : Perm α) (S : Finset α) : Perm S where
  toFun := firstReturnFun σ S
  invFun := firstReturnFun σ⁻¹ S
  left_inv := firstReturnFun_inv σ S
  right_inv x := by simpa using firstReturnFun_inv σ⁻¹ S x

private theorem inducedPerm_inv (σ : Perm α) (S : Finset α) :
    (inducedPerm σ S)⁻¹ = inducedPerm σ⁻¹ S := by
  ext x; rfl

private theorem inducedPerm_apply_of_mem (σ : Perm α) (S : Finset α) (x : S)
    (hx : σ x.val ∈ S) : (inducedPerm σ S x).val = σ x.val := by
  have hle : returnTime σ S x ≤ 1 := Nat.find_min' _ ⟨Nat.zero_lt_one, by simpa using hx⟩
  have hpos := returnTime_pos σ S x
  have h1 : returnTime σ S x = 1 := by omega
  change (σ ^ returnTime σ S x) x.val = σ x.val
  rw [h1, pow_one]

private theorem inducedPerm_sameCycle_iff (σ : Perm α) (S : Finset α) (x y : S) :
    (inducedPerm σ S).SameCycle x y ↔ σ.SameCycle x.val y.val := by
  constructor
  · rintro ⟨k, rfl⟩
    have hstep : ∀ z : S, σ.SameCycle z.val (inducedPerm σ S z).val := fun z =>
      ⟨(returnTime σ S z : ℤ), by simp [inducedPerm, firstReturnFun]⟩
    induction k using Int.induction_on with
    | zero => exact .rfl
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one]; exact ih.trans (hstep _)
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
      have hback := hstep ((inducedPerm σ S)⁻¹ (((inducedPerm σ S) ^ (-(n : ℤ))) x))
      rw [kasteleyn_perm_apply_inv] at hback
      exact ih.trans hback.symm
  · intro hxy
    -- Pick a nonnegative exponent `n` with `(σ ^ n) x.val = y.val` and induct strongly on `n`.
    obtain ⟨z, hz⟩ := hxy
    let p := Function.minimalPeriod σ x.val
    have hp : 0 < p :=
      Function.minimalPeriod_pos_of_mem_periodicPts (kasteleyn_perm_mem_periodicPts σ _)
    let n : ℕ := (z % (p : ℤ)).toNat
    have hn : (σ ^ n) x.val = y.val := by
      have hmod : (n : ℤ) = z % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hp).ne')
      have hdiv : z = (n : ℤ) + (p : ℤ) * (z / (p : ℤ)) := by
        rw [hmod, add_comm]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
      have hpfix : ∀ t : ℤ, (σ ^ ((p : ℤ) * t)) x.val = x.val := by
        intro t
        have hp1 : (σ ^ (p : ℤ)) x.val = x.val := by
          rw [zpow_natCast, Perm.coe_pow, Function.iterate_minimalPeriod]
        rw [zpow_mul]
        induction t using Int.induction_on with
        | zero => simp
        | succ m ih => rw [zpow_add_one, Perm.mul_apply, hp1, ih]
        | pred m ih =>
          rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
          have hp1_inv : ((σ ^ (p : ℤ))⁻¹) x.val = x.val :=
            (σ ^ (p : ℤ)).symm_apply_eq.mpr hp1.symm
          rw [hp1_inv, ih]
      rw [← hz]
      conv_rhs => rw [hdiv]
      rw [zpow_add, Perm.mul_apply, zpow_natCast, hpfix]
    suffices ∀ m (x y : S), (σ ^ m) x.val = y.val → (inducedPerm σ S).SameCycle x y from
      this n x y hn
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x y hm
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hxy' : x = y := Subtype.ext (by simpa using hm)
        rw [hxy']
      · have hle : returnTime σ S x ≤ m := Nat.find_min' _ ⟨hmpos, hm ▸ y.2⟩
        let x' := inducedPerm σ S x
        have hx' : (σ ^ (m - returnTime σ S x)) x'.val = y.val := by
          change (σ ^ (m - returnTime σ S x)) ((σ ^ returnTime σ S x) x.val) = y.val
          rw [← Perm.mul_apply, ← pow_add,
            show m - returnTime σ S x + returnTime σ S x = m by omega, hm]
        have hlt : m - returnTime σ S x < m := by have := returnTime_pos σ S x; omega
        have hstep1 : (inducedPerm σ S).SameCycle x x' := ⟨1, rfl⟩
        exact hstep1.trans (ih _ hlt x' y hx')

private theorem orbitCount_inducedPerm (σ : Perm α) (S : Finset α) :
    orbitCount (inducedPerm σ S) =
      Nat.card {q : Quotient (SameCycle.setoid σ) // ∃ x : S, Quotient.mk _ x.val = q} := by
  rw [orbitCount_def]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x : S => ⟨Quotient.mk _ x.val, ⟨x, rfl⟩⟩) fun x y h =>
      Subtype.ext (Quotient.sound ((inducedPerm_sameCycle_iff σ S x y).mp h)))
    ⟨?_, ?_⟩)
  · intro a b hab
    induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
        exact Quotient.sound ((inducedPerm_sameCycle_iff σ S x y).mpr
          (Quotient.exact (congrArg Subtype.val hab)))
  · rintro ⟨q, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩

end InducedPerm

/-! ### 3. Alternating-Cycle Parity and Kasteleyn Sign-Coherence Theorem -/

section SignCoherence

private theorem face_rotate_reverse {G : Graph} (r : RotationSystem G) (d : Dart G) :
    (Quotient.mk _ (r.rotate d).reverse : r.Face) = Quotient.mk _ d := by
  have h : r.faceNext (r.rotate d).reverse = d := by
    change r.rotate.symm (r.rotate d).reverse.reverse = d
    simp
  simpa [h] using (r.face_eq_next (r.rotate d).reverse).symm

theorem face_color_rotate {G : Graph} (r : RotationSystem G) (q : r.Face → Bool)
    (d : Dart G) :
    q (Quotient.mk _ (r.rotate d)) =
      xor (q (Quotient.mk _ d)) (r.faceBoundary q (r.rotate d).1) := by
  rw [r.faceBoundary_dart q (r.rotate d), face_rotate_reverse]
  cases q (Quotient.mk _ (r.rotate d)) <;> cases q (Quotient.mk _ d) <;> rfl

/-- An even simple cycle of length `2 * k` (`k ≥ 2`) in `P` represented by its `2 * k` vertices
and forward darts. -/
structure EvenSimpleCycle {m : ℕ} (P : SimplePlanarGraph m) (k : ℕ) where
  hk : 2 ≤ k
  /-- Injective cyclic sequence of `2 * k` vertices along the cycle. -/
  verts : Fin (2 * k) ↪ Fin (2 * m)
  /-- Directed darts realizing the consecutive edges of the cycle. -/
  darts : Fin (2 * k) → Dart P.graph
  dart_src : ∀ j : Fin (2 * k), (darts j).vertex = (verts j).val
  dart_dst : ∀ j : Fin (2 * k),
    (darts j).reverse.vertex = (verts ⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩).val

/-- Canonical starting index `0 : Fin (2 * k)` along a nonempty even cycle. -/
@[expose] def EvenSimpleCycle.zeroIdx {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) : Fin (2 * k) :=
  ⟨0, by have := C.hk; omega⟩

theorem EvenSimpleCycle.zeroIdx_eq {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) :
    C.zeroIdx = ⟨0, by have := C.hk; omega⟩ := rfl

/-- Cyclic successor index along a `2 * k`-vertex cycle. -/
@[expose] def EvenSimpleCycle.nextIdx {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) (j : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by have := C.hk; omega)⟩

theorem EvenSimpleCycle.nextIdx_eq {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) (j : Fin (2 * k)) :
    C.nextIdx j = ⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by have := C.hk; omega)⟩ := rfl

/-- Cyclic predecessor index along a `2 * k`-vertex cycle. -/
@[expose] def EvenSimpleCycle.prevIdx {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) (j : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(j.val + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by have := C.hk; omega)⟩

theorem EvenSimpleCycle.prevIdx_eq {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) (j : Fin (2 * k)) :
    C.prevIdx j = ⟨(j.val + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by have := C.hk; omega)⟩ := rfl

theorem EvenSimpleCycle.next_prev {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) (j : Fin (2 * k)) : C.nextIdx (C.prevIdx j) = j := by
  ext; dsimp only [EvenSimpleCycle.nextIdx, EvenSimpleCycle.prevIdx]
  have hk := C.hk; have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [h0, Nat.zero_add]
    have hlt : 2 * k - 1 < 2 * k := by omega
    rw [Nat.mod_eq_of_lt hlt, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
  · have h1 : (j.val + 2 * k - 1) % (2 * k) = j.val - 1 := by
      rw [show j.val + 2 * k - 1 = (j.val - 1) + 2 * k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

theorem EvenSimpleCycle.prev_next {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) (j : Fin (2 * k)) : C.prevIdx (C.nextIdx j) = j := by
  ext; dsimp only [EvenSimpleCycle.nextIdx, EvenSimpleCycle.prevIdx]
  have hk := C.hk; have hj := j.isLt
  by_cases hlast : j.val + 1 = 2 * k
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt : j.val + 1 < 2 * k := by omega
    rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + 2 * k - 1 = j.val + 2 * k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem EvenSimpleCycle.edge_inj {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) : Function.Injective (fun j => (C.darts j).1) := by
  intro j₁ j₂ heq
  have hset : ({(C.darts j₁).vertex, (C.darts j₁).reverse.vertex} : Finset ℕ) =
      {(C.darts j₂).vertex, (C.darts j₂).reverse.vertex} := by
    rcases h1 : C.darts j₁ with ⟨i₁, b₁⟩
    rcases h2 : C.darts j₂ with ⟨i₂, b₂⟩
    have hi : i₁ = i₂ := by simpa [h1, h2] using heq
    subst hi; cases b₁ <;> cases b₂ <;> simp [Dart.reverse, Finset.pair_comm]
  have hpair : ({(C.verts j₁).val, (C.verts (C.nextIdx j₁)).val} : Finset ℕ) =
      {(C.verts j₂).val, (C.verts (C.nextIdx j₂)).val} := by
    simpa only [C.dart_src, C.dart_dst, EvenSimpleCycle.nextIdx] using hset
  have hm1 : (C.verts j₁).val ∈ ({(C.verts j₂).val, (C.verts (C.nextIdx j₂)).val} : Finset ℕ) :=
    hpair ▸ Finset.mem_insert_self _ _
  have hm2 : (C.verts (C.nextIdx j₁)).val ∈
      ({(C.verts j₂).val, (C.verts (C.nextIdx j₂)).val} : Finset ℕ) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1 | h1
  · exact C.verts.injective (Fin.ext h1)
  · have hj1 : j₁ = C.nextIdx j₂ := C.verts.injective (Fin.ext h1)
    rcases hm2 with h2 | h2
    · have hj2 : C.nextIdx j₁ = j₂ := C.verts.injective (Fin.ext h2)
      exfalso
      have h1v := congrArg Fin.val hj1
      have h2v := congrArg Fin.val hj2
      dsimp only [EvenSimpleCycle.nextIdx] at h1v h2v
      have hk := C.hk; have hlt1 := j₁.isLt; have hlt2 := j₂.isLt
      by_cases ha : j₁.val + 1 < 2 * k <;> by_cases hb : j₂.val + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt hb] at h1v; rw [Nat.mod_eq_of_lt ha] at h2v; omega
      · rw [show j₂.val + 1 = 2 * k by omega, Nat.mod_self] at h1v
        rw [Nat.mod_eq_of_lt ha] at h2v; omega
      · rw [Nat.mod_eq_of_lt hb] at h1v
        rw [show j₁.val + 1 = 2 * k by omega, Nat.mod_self] at h2v; omega
      · rw [show j₂.val + 1 = 2 * k by omega, Nat.mod_self] at h1v; omega
    · have hj2 : C.nextIdx j₁ = C.nextIdx j₂ := C.verts.injective (Fin.ext h2)
      have hprev := congrArg C.prevIdx hj2
      rwa [C.prev_next, C.prev_next] at hprev

/-- The reversed cycle of `C`, traversing the same edges in the opposite direction. -/
@[expose] def EvenSimpleCycle.reverse {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) : EvenSimpleCycle P k where
  hk := C.hk
  verts :=
    { toFun := fun j => C.verts ⟨(2 * k - j.val) % (2 * k), Nat.mod_lt _ (by have := C.hk; omega)⟩
      inj' := by
        intro a b h
        have hv := congrArg Fin.val (C.verts.injective h)
        dsimp only at hv
        have hk := C.hk; have ha := a.isLt; have hb := b.isLt
        ext; by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · omega
        · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega }
  darts j := (C.darts ⟨2 * k - 1 - j.val, by have := C.hk; omega⟩).reverse
  dart_src j := by
    rw [C.dart_dst]
    change (C.verts ⟨(2 * k - 1 - j.val + 1) % (2 * k), _⟩).val =
      (C.verts ⟨(2 * k - j.val) % (2 * k), _⟩).val
    congr 1; congr 1; ext; dsimp only
    have hk := C.hk; have hj := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hj0, Nat.sub_zero, Nat.sub_zero, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
    · rw [show 2 * k - 1 - j.val + 1 = 2 * k - j.val by omega]
  dart_dst j := by
    simp only [Dart.reverse_reverse, C.dart_src]
    change (C.verts ⟨2 * k - 1 - j.val, _⟩).val =
      (C.verts ⟨(2 * k - (j.val + 1) % (2 * k)) % (2 * k), _⟩).val
    congr 1; congr 1; ext; dsimp only
    have hk := C.hk; have hj := j.isLt
    by_cases hlast : j.val + 1 = 2 * k
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
    · have hlt1 : j.val + 1 < 2 * k := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]; omega

theorem EvenSimpleCycle.reverse_verts {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) (j : Fin (2 * k)) :
    C.reverse.verts j =
      C.verts ⟨(2 * k - j.val) % (2 * k), Nat.mod_lt _ (by have := C.hk; omega)⟩ := rfl

theorem EvenSimpleCycle.reverse_darts {m k : ℕ} {P : SimplePlanarGraph m}
    (C : EvenSimpleCycle P k) (j : Fin (2 * k)) :
    C.reverse.darts j = (C.darts ⟨2 * k - 1 - j.val, by have := C.hk; omega⟩).reverse := rfl

/-- Half-plane Euler bound for the `q = true` side of an even simple cycle `C` in component `K`. -/
theorem half_euler_le {m k : ℕ} (P : SimplePlanarGraph m) (C : EvenSimpleCycle P k)
    (q : P.rot.Face → Bool)
    (hxC : P.rot.faceBoundary q = fun i => decide (∃ j : Fin (2 * k), (C.darts j).1 = i))
    (hqC : ∀ j : Fin (2 * k), q (Quotient.mk _ (C.darts j)) = true) :
    let root := (C.verts C.zeroIdx).val
    let xC : Fin P.graph.edges.length → Bool :=
      fun i => decide (∃ j : Fin (2 * k), (C.darts j).1 = i)
    let Vin := (P.graph.componentVertexSet root).filter fun v =>
      (∀ j, (C.verts j).val ≠ v) ∧ ∀ a : Dart P.graph, a.vertex = v → q (Quotient.mk _ a) = true
    let Ein := (P.graph.componentEdgeSet root).filter fun i =>
      xC i = false ∧ q (Quotient.mk _ (i, false)) = true
    let Fin_ := (P.rot.componentFaceIndices root).filter fun idx =>
      q (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) = true
    Vin.card + Fin_.card ≤ Ein.card + 1 := by
  classical
  intro root xC Vin Ein Fin_
  have hG := P.endpoints_declared
  have hC_comp : ∀ j : Fin (2 * k),
      RotationCertificate.SameComponent P.graph root (C.verts j).val := by
    intro j
    suffices ∀ n (hn : n < 2 * k),
        RotationCertificate.SameComponent P.graph root (C.verts ⟨n, hn⟩).val from this j.val j.isLt
    intro n; induction n with
    | zero =>
      intro _
      exact RotationCertificate.SameComponent.refl (by
        have := RotationSystem.vertex_mem hG (C.darts C.zeroIdx); rwa [C.dart_src] at this)
    | succ n ih =>
      intro hn
      have hn' : n < 2 * k := by omega
      have hstep := RotationSystem.sameComponent_reverse hG (C.darts ⟨n, hn'⟩)
      rw [C.dart_src, C.dart_dst] at hstep
      have hmod : (n + 1) % (2 * k) = n + 1 := Nat.mod_eq_of_lt hn
      simp only [hmod] at hstep
      exact (ih hn').trans hstep
  have hqC_rev : ∀ j : Fin (2 * k), q (Quotient.mk _ (C.darts j).reverse) = false := by
    intro j
    have hb := P.rot.faceBoundary_dart q (C.darts j)
    rw [hxC] at hb
    dsimp only at hb
    have htrue : decide (∃ j' : Fin (2 * k), (C.darts j').1 = (C.darts j).1) = true :=
      decide_eq_true ⟨j, rfl⟩
    rw [htrue, hqC j] at hb
    cases h : q (Quotient.mk _ (C.darts j).reverse)
    · rfl
    · rw [h] at hb; cases hb
  have hC_dart_at : ∀ a : Dart P.graph, xC a.1 = true →
      ∃ j : Fin (2 * k), a = C.darts j ∨ a = (C.darts j).reverse := by
    intro a ha
    obtain ⟨j, hj⟩ := of_decide_eq_true ha
    rcases a with ⟨ia, ba⟩
    rcases hd : C.darts j with ⟨ij, bj⟩
    have hi : ij = ia := by simpa [hd] using hj
    subst hi
    cases ba <;> cases bj
    · exact ⟨j, Or.inl hd.symm⟩
    · exact ⟨j, Or.inr (by rw [hd]; rfl)⟩
    · exact ⟨j, Or.inr (by rw [hd]; rfl)⟩
    · exact ⟨j, Or.inl hd.symm⟩
  have hC_darts_at_v : ∀ (j : Fin (2 * k)) (a : Dart P.graph),
      a.vertex = (C.verts j).val → xC a.1 = true →
      a = C.darts j ∨ a = (C.darts (C.prevIdx j)).reverse := by
    intro j a hav hxa
    obtain ⟨j', hj' | hj'⟩ := hC_dart_at a hxa
    · subst hj'; rw [C.dart_src] at hav
      left; congr 1; exact C.verts.injective (Fin.ext hav)
    · subst hj'; rw [C.dart_dst] at hav
      have hnext : C.nextIdx j' = j := C.verts.injective (Fin.ext hav)
      right; rw [← hnext, C.prev_next]
  have hC_not_at : ∀ a : Dart P.graph, (∀ j, (C.verts j).val ≠ a.vertex) → xC a.1 = false := by
    intro a hnot
    by_contra hne
    have htr : xC a.1 = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨j, rfl | rfl⟩ := hC_dart_at a htr
    · exact hnot j (C.dart_src j).symm
    · exact hnot (C.nextIdx j) (C.dart_dst j).symm
  -- All darts in component `K` lying in `E_in ∪ C`.
  let Kdarts : Finset (Dart P.graph) :=
    Finset.univ.filter fun a => RotationCertificate.SameComponent P.graph root a.vertex
  let Din : Finset (Dart P.graph) :=
    Kdarts.filter fun a => q (Quotient.mk _ a) = true ∨ xC a.1 = true
  have hq_rev_eq : ∀ a : Dart P.graph, xC a.1 = false →
      q (Quotient.mk _ a.reverse) = q (Quotient.mk _ a) := by
    intro a hxf
    have hb := P.rot.faceBoundary_dart q a
    rw [hxC] at hb; change xC a.1 = _ at hb; rw [hxf] at hb
    cases h1 : q (Quotient.mk _ a) <;> cases h2 : q (Quotient.mk _ a.reverse)
    · rfl
    · rw [h1, h2] at hb; cases hb
    · rw [h1, h2] at hb; cases hb
    · rfl
  have hDin_rev : ∀ a : Dart P.graph, a ∈ Din ↔ a.reverse ∈ Din := by
    have himp : ∀ a : Dart P.graph, a ∈ Din → a.reverse ∈ Din := by
      intro a ha
      simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      refine ⟨ha.1.trans (RotationSystem.sameComponent_reverse hG a), ?_⟩
      by_cases hx : xC a.1 = true
      · right; simpa [Dart.reverse] using hx
      · left
        have hxf : xC a.1 = false := Bool.eq_false_iff.mpr hx
        rw [hq_rev_eq a hxf]
        rcases ha.2 with h | h
        · exact h
        · exact absurd h hx
    exact fun a => ⟨himp a, fun h => by simpa using himp a.reverse h⟩
  let αin : Perm Din := (Dart.reversal P.graph).subtypePerm fun a => (hDin_rev a).symm
  let σin : Perm Din := inducedPerm P.rot.rotate Din
  -- 1. `Din.card = 2 * (Ein.card + 2 * k)` and `orbitCount αin = Ein.card + 2 * k`.
  let edgesIn : Finset (Fin P.graph.edges.length) :=
    Finset.univ.filter fun i => (i, false) ∈ Din
  have hedgesIn_eq : edgesIn = Ein ∪ Finset.univ.image (fun j : Fin (2 * k) => (C.darts j).1) := by
    ext i
    simp only [edgesIn, Ein, Din, Kdarts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_image, true_and]
    constructor
    · rintro ⟨hcomp, hq | hx⟩
      · by_cases hxc : xC i = true
        · right; obtain ⟨j, hj⟩ := of_decide_eq_true hxc; exact ⟨j, hj⟩
        · left
          refine ⟨(Graph.mem_componentEdgeSet_iff root hG i false).mpr
            ((Graph.mem_componentVertexSet_dart root hG (i, false)).mpr hcomp),
            Bool.eq_false_iff.mpr hxc, hq⟩
      · right; obtain ⟨j, hj⟩ := of_decide_eq_true hx; exact ⟨j, hj⟩
    · rintro (⟨he, hxf, hq⟩ | ⟨j, rfl⟩)
      · exact ⟨(Graph.mem_componentVertexSet_dart root hG (i, false)).mp
          ((Graph.mem_componentEdgeSet_iff root hG i false).mp he), Or.inl hq⟩
      · have hcomp : RotationCertificate.SameComponent P.graph root
            (Dart.vertex (G := P.graph) ((C.darts j).1, false)) := by
          rcases hd : C.darts j with ⟨ij, bj⟩
          cases bj
          · have h1 := hC_comp j
            rw [← C.dart_src j, hd] at h1
            exact h1
          · have h1 := hC_comp j
            rw [← C.dart_src j, hd] at h1
            exact h1.trans (by
              simpa [Dart.reverse] using RotationSystem.sameComponent_reverse hG (ij, true))
        exact ⟨hcomp, Or.inr (decide_eq_true ⟨j, rfl⟩)⟩
  have hdisj_E : Disjoint Ein (Finset.univ.image (fun j : Fin (2 * k) => (C.darts j).1)) := by
    refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi2
    have hxf := (Finset.mem_filter.mp hi1).2.1
    have hxt : xC (C.darts j).1 = true := decide_eq_true ⟨j, rfl⟩
    rw [hxt] at hxf; cases hxf
  have hedgesIn_card : edgesIn.card = Ein.card + 2 * k := by
    rw [hedgesIn_eq, Finset.card_union_of_disjoint hdisj_E,
      Finset.card_image_of_injective _ C.edge_inj, Finset.card_univ, Fintype.card_fin]
  have hDin_card : Din.card = 2 * (Ein.card + 2 * k) := by
    rw [← hedgesIn_card]
    have hbij : (edgesIn ×ˢ (Finset.univ : Finset Bool)).card = Din.card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨i, b⟩ hp
        have hi : (i, false) ∈ Din := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        cases b
        · exact hi
        · exact (hDin_rev (i, false)).mp hi
      · rintro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ h; exact h
      · rintro ⟨i, b⟩ hb
        refine ⟨(i, b), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_univ _⟩, rfl⟩
        cases b
        · exact hb
        · exact (hDin_rev (i, true)).mp hb
    rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hα_pm : IsPerfectMatching αin :=
    isPerfectMatching_iff.mpr
      ⟨fun a => Subtype.ext (Dart.reverse_reverse a.val),
        fun a h => Dart.reverse_ne a.val (congrArg Subtype.val h)⟩
  have hα_orbits : orbitCount αin = Ein.card + 2 * k := by
    have h2 := hα_pm.two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hDin_card] at h2
    omega
  -- 2. `orbitCount σin = Vin.card + 2 * k`.
  have hq_const_off : ∀ {v : ℕ} (hv : ∀ j, (C.verts j).val ≠ v) {a b : Dart P.graph},
      a.vertex = v → b.vertex = v → q (Quotient.mk _ a) = q (Quotient.mk _ b) := by
    intro v hv a b ha hb
    obtain ⟨z, rfl⟩ := (P.rot.sameCycle_iff a b).mpr (ha.trans hb.symm)
    have hstep : ∀ e : Dart P.graph, e.vertex = v →
        q (Quotient.mk _ (P.rot.rotate e)) = q (Quotient.mk _ e) := by
      intro e he
      rw [face_color_rotate P.rot q e, hxC]
      have hv' : (P.rot.rotate e).vertex = v := (P.rot.vertex_rotate e).trans he
      have hxf : xC (P.rot.rotate e).1 = false := hC_not_at _ fun j => hv' ▸ hv j
      change xor _ (xC (P.rot.rotate e).1) = _
      rw [hxf]; simp
    have hvpow : ∀ t : ℤ, ((P.rot.rotate ^ t) a).vertex = v := by
      intro t
      exact ((P.rot.sameCycle_iff a _).mp ⟨t, rfl⟩).symm.trans ha
    clear hb
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one, hstep _ (hvpow _), ih]
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
      have h1 := hstep (P.rot.rotate⁻¹ ((P.rot.rotate ^ (-(n : ℤ))) a)) (by
        have := hvpow (-(n : ℤ) - 1); simpa [sub_eq_neg_add, zpow_add] using this)
      rw [kasteleyn_perm_apply_inv] at h1
      rw [← h1, ih]
  have hσ_orbits : orbitCount σin = Vin.card + 2 * k := by
    rw [orbitCount_inducedPerm]
    let Vset : Finset ℕ := Vin ∪ Finset.univ.image (fun j : Fin (2 * k) => (C.verts j).val)
    have hdisj_V : Disjoint Vin (Finset.univ.image (fun j : Fin (2 * k) => (C.verts j).val)) := by
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv2
      exact (Finset.mem_filter.mp hv1).2.1 j rfl
    have hVcard : Vset.card = Vin.card + 2 * k := by
      rw [Finset.card_union_of_disjoint hdisj_V,
        Finset.card_image_of_injective _ (fun a b h => C.verts.injective (Fin.ext h)),
        Finset.card_univ, Fintype.card_fin]
    rw [← hVcard, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective
      (fun ⟨p, hp⟩ => ⟨Quotient.lift (fun a : Dart P.graph => a.vertex)
          (fun a b h => (P.rot.sameCycle_iff a b).mp h) p, ?_⟩)
      ⟨?_, ?_⟩)
    · obtain ⟨⟨a, ha⟩, rfl⟩ := hp
      simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      change a.vertex ∈ Vset
      by_cases hon : ∃ j, (C.verts j).val = a.vertex
      · obtain ⟨j, hj⟩ := hon
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      · push Not at hon
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨(Graph.mem_componentVertexSet_dart root hG a).mpr ha.1, hon, fun b hb => ?_⟩)
        rw [hq_const_off hon hb rfl]
        rcases ha.2 with hq | hx
        · exact hq
        · exact absurd hx (by rw [hC_not_at a hon]; decide)
    · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
      induction p₁ using Quotient.inductionOn with | _ a =>
        induction p₂ using Quotient.inductionOn with | _ b =>
          exact Subtype.ext (Quotient.sound ((P.rot.sameCycle_iff a b).mpr
            (congrArg Subtype.val heq)))
    · rintro ⟨v, hv⟩
      rcases Finset.mem_union.mp hv with hvin | hvc
      · have hcomp := (Finset.mem_filter.mp hvin).1
        have hvcomp : RotationCertificate.SameComponent P.graph root v :=
          (Finset.mem_filter.mp hcomp).2
        have hda : ∃ a : Dart P.graph, a.vertex = v := by
          obtain ⟨a, ha⟩ := Dart.exists_of_sameComponent (C.darts C.zeroIdx) v
            (by simpa [C.dart_src] using hvcomp)
          exact ⟨a, ha⟩
        obtain ⟨a, ha⟩ := hda
        have haDin : a ∈ Din := by
          simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and, ha]
          exact ⟨hvcomp, Or.inl ((Finset.mem_filter.mp hvin).2.2 a ha)⟩
        exact ⟨⟨Quotient.mk _ a, ⟨⟨a, haDin⟩, rfl⟩⟩, Subtype.ext ha⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvc
        have hdDin : C.darts j ∈ Din := by
          simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and, C.dart_src]
          exact ⟨hC_comp j, Or.inl (hqC j)⟩
        exact ⟨⟨Quotient.mk _ (C.darts j), ⟨⟨C.darts j, hdDin⟩, rfl⟩⟩, Subtype.ext (C.dart_src j)⟩
  -- 3. `orbitCount (σin⁻¹ * αin) = Fin_.card + 1`.
  let φin : Perm Din := σin⁻¹ * αin
  have hφ_true : ∀ a : Din, q (Quotient.mk _ a.val) = true →
      (φin a).val = P.rot.faceNext a.val := by
    intro a hqa
    have hfn_mem : P.rot.faceNext a.val ∈ Din := by
      have haK : RotationCertificate.SameComponent P.graph root a.val.vertex :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2
      have hsc : RotationCertificate.SameComponent P.graph a.val.vertex
          (P.rot.faceNext a.val).vertex :=
        P.rot.sameComponent_of_sameFace hG (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
      simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨haK.trans hsc, Or.inl (by rw [P.rot.face_eq_next]; exact hqa)⟩
    change ((inducedPerm P.rot.rotate Din)⁻¹ (αin a)).val = P.rot.rotate⁻¹ a.val.reverse
    rw [inducedPerm_inv]
    exact inducedPerm_apply_of_mem P.rot.rotate⁻¹ Din (αin a) hfn_mem
  have hφ_rev : ∀ j : Fin (2 * k),
      (C.darts j).reverse ∈ Din ∧
      (φin ⟨(C.darts j).reverse, by
        simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hC_comp j).trans (by
            simpa [C.dart_src] using RotationSystem.sameComponent_reverse hG (C.darts j)),
          Or.inr (by simp [Dart.reverse, xC])⟩⟩).val =
        (C.darts (C.prevIdx j)).reverse := by
    intro j
    have hd_mem : C.darts j ∈ Din := by
      simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and, C.dart_src]
      exact ⟨hC_comp j, Or.inl (hqC j)⟩
    have hrev_mem : (C.darts j).reverse ∈ Din := (hDin_rev _).mp hd_mem
    refine ⟨hrev_mem, ?_⟩
    have hprev_mem : (C.darts (C.prevIdx j)).reverse ∈ Din :=
      (hDin_rev _).mp (by
        simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and, C.dart_src]
        exact ⟨hC_comp _, Or.inl (hqC _)⟩)
    -- Walk backwards by `P.rot.rotate⁻¹` from `C.darts j` until hitting `(C.darts (C.prevIdx
    -- j)).reverse`.
    have hsc_at : P.rot.rotate⁻¹.SameCycle (C.darts j) (C.darts (C.prevIdx j)).reverse := by
      rw [Perm.sameCycle_inv, P.rot.sameCycle_iff, C.dart_src, C.dart_dst]
      change (C.verts j).val = (C.verts (C.nextIdx (C.prevIdx j))).val
      rw [C.next_prev]
    have hne_prev : (C.darts (C.prevIdx j)).reverse ≠ C.darts j := by
      intro heq
      have h1 := congrArg (fun d : Dart P.graph => q (Quotient.mk _ d)) heq
      rw [hqC_rev, hqC] at h1; cases h1
    -- Least positive `t` with `(P.rot.rotate⁻¹ ^ t) (C.darts j) = (C.darts (C.prevIdx j)).reverse`.
    have hex_t : ∃ t : ℕ, 0 < t ∧
        (P.rot.rotate⁻¹ ^ t) (C.darts j) = (C.darts (C.prevIdx j)).reverse := by
      obtain ⟨z, hz⟩ := hsc_at
      let p := Function.minimalPeriod (P.rot.rotate⁻¹ : Perm (Dart P.graph)) (C.darts j)
      have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
        (kasteleyn_perm_mem_periodicPts _ _)
      let r : ℕ := (z % (p : ℤ)).toNat
      have hr : (P.rot.rotate⁻¹ ^ r) (C.darts j) = (C.darts (C.prevIdx j)).reverse := by
        have hmod : (r : ℤ) = z % (p : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hp).ne')
        have hdiv : z = (r : ℤ) + (p : ℤ) * (z / (p : ℤ)) := by
          rw [hmod, add_comm]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
        have hpfix : ∀ s : ℤ, (P.rot.rotate⁻¹ ^ ((p : ℤ) * s)) (C.darts j) = C.darts j := by
          intro s
          have hp1 : (P.rot.rotate⁻¹ ^ (p : ℤ)) (C.darts j) = C.darts j := by
            rw [zpow_natCast, Perm.coe_pow, Function.iterate_minimalPeriod]
          rw [zpow_mul]
          induction s using Int.induction_on with
          | zero => simp
          | succ n ih => rw [zpow_add_one, Perm.mul_apply, hp1, ih]
          | pred n ih =>
            rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
            have hp1_inv : ((P.rot.rotate⁻¹ ^ (p : ℤ))⁻¹) (C.darts j) = C.darts j :=
              (P.rot.rotate⁻¹ ^ (p : ℤ)).symm_apply_eq.mpr hp1.symm
            rw [hp1_inv, ih]
        rw [← hz]
        conv_rhs => rw [hdiv]
        rw [zpow_add, Perm.mul_apply, zpow_natCast, hpfix]
      have hrpos : 0 < r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0] at hr; simp at hr; exact hne_prev hr.symm
      exact ⟨r, hrpos, hr⟩
    let t := Nat.find hex_t
    have ht_pos : 0 < t := (Nat.find_spec hex_t).1
    have ht_eq : (P.rot.rotate⁻¹ ^ t) (C.darts j) = (C.darts (C.prevIdx j)).reverse :=
      (Nat.find_spec hex_t).2
    have hnot_in : ∀ s, 0 < s → s < t → (P.rot.rotate⁻¹ ^ s) (C.darts j) ∉ Din := by
      intro s hs0 hst
      -- Show by induction on `s` (`1 ≤ s < t`) that `xC = false` and `q = false`.
      have hprop : ∀ r, 1 ≤ r → r < t →
          xC ((P.rot.rotate⁻¹ ^ r) (C.darts j)).1 = false ∧
          q (Quotient.mk _ ((P.rot.rotate⁻¹ ^ r) (C.darts j))) = false := by
        intro r; induction r with
        | zero => intro h1; omega
        | succ r ihr =>
          intro _ hrlt
          let a := (P.rot.rotate⁻¹ ^ (r + 1)) (C.darts j)
          have hav : a.vertex = (C.verts j).val := by
            have hsc_inv : P.rot.rotate⁻¹.SameCycle (C.darts j) a :=
              ⟨((r + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
            exact ((P.rot.sameCycle_iff (C.darts j) a).mp
              (Perm.sameCycle_inv.mp hsc_inv)).symm.trans (C.dart_src j)
          have hne_prev_a : a ≠ (C.darts (C.prevIdx j)).reverse := fun h =>
            Nat.find_min hex_t hrlt ⟨Nat.succ_pos r, h⟩
          have hne_dj : a ≠ C.darts j := by
            intro h
            have ht' : (P.rot.rotate⁻¹ ^ (t - (r + 1))) (C.darts j) =
                (C.darts (C.prevIdx j)).reverse := by
              rw [← h, ← Perm.mul_apply, ← pow_add, show t - (r + 1) + (r + 1) = t by omega, ht_eq]
            exact Nat.find_min hex_t (by omega) ⟨by omega, ht'⟩
          have hxa : xC a.1 = false := by
            by_contra hne
            rcases hC_darts_at_v j a hav (Bool.eq_true_of_not_eq_false hne) with h1 | h1
            · exact hne_dj h1
            · exact hne_prev_a h1
          have hrot_a : P.rot.rotate a = (P.rot.rotate⁻¹ ^ r) (C.darts j) := by
            dsimp only [a]; rw [pow_succ', Perm.mul_apply, kasteleyn_perm_apply_inv]
          have hfc := face_color_rotate P.rot q a
          rw [hrot_a, hxC] at hfc
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · simp only [pow_zero, Perm.coe_one, id_eq] at hfc
            have htr : decide (∃ j' : Fin (2 * k), (C.darts j').1 = (C.darts j).1) = true :=
              decide_eq_true ⟨j, rfl⟩
            rw [hqC j, htr] at hfc
            refine ⟨hxa, ?_⟩
            cases hq : q (Quotient.mk _ a)
            · rfl
            · rw [hq] at hfc; cases hfc
          · obtain ⟨hxr, hqr⟩ := ihr hrpos (by omega)
            change q (Quotient.mk _ ((P.rot.rotate⁻¹ ^ r) (C.darts j))) =
              xor (q (Quotient.mk _ a)) (xC ((P.rot.rotate⁻¹ ^ r) (C.darts j)).1) at hfc
            rw [hqr, hxr] at hfc
            refine ⟨hxa, ?_⟩
            cases hq : q (Quotient.mk _ a)
            · rfl
            · rw [hq] at hfc; cases hfc
      obtain ⟨hxs, hqs⟩ := hprop s hs0 hst
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with hq | hx
      · rw [hqs] at hq; cases hq
      · rw [hxs] at hx; cases hx
    have hrt : returnTime P.rot.rotate⁻¹ Din ⟨C.darts j, hd_mem⟩ = t := by
      apply le_antisymm
      · exact Nat.find_min' _ ⟨ht_pos, ht_eq ▸ hprev_mem⟩
      · by_contra hlt
        exact hnot_in _ (returnTime_pos _ _ _) (not_le.mp hlt) (pow_returnTime_mem _ _ _)
    change ((inducedPerm P.rot.rotate Din)⁻¹ (αin ⟨(C.darts j).reverse, hrev_mem⟩)).val = _
    rw [inducedPerm_inv]
    have hαeq : αin ⟨(C.darts j).reverse, hrev_mem⟩ = ⟨C.darts j, hd_mem⟩ :=
      Subtype.ext (Dart.reverse_reverse _)
    rw [hαeq]
    change (P.rot.rotate⁻¹ ^ returnTime P.rot.rotate⁻¹ Din ⟨C.darts j, hd_mem⟩) (C.darts j) = _
    rw [hrt, ht_eq]
  have hφ_orbits : orbitCount φin = Fin_.card + 1 := by
    rw [orbitCount_def]
    let Q := Quotient (SameCycle.setoid φin)
    -- Map each orbit of `φin` to `Option Fin_` (`some idx` for `q = true` faces, `none` for the
    -- cycle face).
    have hφ_sc_true : ∀ a b : Din, q (Quotient.mk _ a.val) = true →
        (φin.SameCycle a b ↔ P.rot.faceNext.SameCycle a.val b.val) := by
      intro a b hqa
      have hpow : ∀ n : ℕ, ((φin ^ n) a).val = (P.rot.faceNext ^ n) a.val := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          have hqn : q (Quotient.mk _ ((φin ^ n) a).val) = true := by
            rw [ih]
            have hsc : P.rot.faceNext.SameCycle a.val ((P.rot.faceNext ^ n) a.val) :=
              ⟨(n : ℤ), by rw [zpow_natCast]⟩
            rw [Quotient.sound hsc.symm]; exact hqa
          rw [pow_succ', Perm.mul_apply, hφ_true _ hqn, ih, pow_succ', Perm.mul_apply]
      constructor
      · rintro ⟨z, hz⟩
        let p := Function.minimalPeriod φin a
        have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
          (kasteleyn_perm_mem_periodicPts _ _)
        let n : ℕ := (z % (p : ℤ)).toNat
        have hn : (φin ^ n) a = b := by
          have hmod : (n : ℤ) = z % (p : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hp).ne')
          have hdiv : z = (n : ℤ) + (p : ℤ) * (z / (p : ℤ)) := by
            rw [hmod, add_comm]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
          have hpfix : ∀ s : ℤ, (φin ^ ((p : ℤ) * s)) a = a := by
            intro s
            have hp1 : (φin ^ (p : ℤ)) a = a := by
              rw [zpow_natCast, Perm.coe_pow, Function.iterate_minimalPeriod]
            rw [zpow_mul]
            induction s using Int.induction_on with
            | zero => simp
            | succ r ih => rw [zpow_add_one, Perm.mul_apply, hp1, ih]
            | pred r ih =>
              rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
              have hp1_inv : ((φin ^ (p : ℤ))⁻¹) a = a :=
                (φin ^ (p : ℤ)).symm_apply_eq.mpr hp1.symm
              rw [hp1_inv, ih]
          rw [← hz]
          conv_rhs => rw [hdiv]
          rw [zpow_add, Perm.mul_apply, zpow_natCast, hpfix]
        refine ⟨(n : ℤ), ?_⟩
        rw [zpow_natCast, ← hpow n, hn]
      · rintro ⟨z, hz⟩
        let p := Function.minimalPeriod P.rot.faceNext a.val
        have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
          (kasteleyn_perm_mem_periodicPts _ _)
        let n : ℕ := (z % (p : ℤ)).toNat
        have hn : (P.rot.faceNext ^ n) a.val = b.val := by
          have hmod : (n : ℤ) = z % (p : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hp).ne')
          have hdiv : z = (n : ℤ) + (p : ℤ) * (z / (p : ℤ)) := by
            rw [hmod, add_comm]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
          have hpfix : ∀ s : ℤ, (P.rot.faceNext ^ ((p : ℤ) * s)) a.val = a.val := by
            intro s
            have hp1 : (P.rot.faceNext ^ (p : ℤ)) a.val = a.val := by
              rw [zpow_natCast, Perm.coe_pow, Function.iterate_minimalPeriod]
            rw [zpow_mul]
            induction s using Int.induction_on with
            | zero => simp
            | succ r ih => rw [zpow_add_one, Perm.mul_apply, hp1, ih]
            | pred r ih =>
              rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
              have hp1_inv : ((P.rot.faceNext ^ (p : ℤ))⁻¹) a.val = a.val :=
                (P.rot.faceNext ^ (p : ℤ)).symm_apply_eq.mpr hp1.symm
              rw [hp1_inv, ih]
          rw [← hz]
          conv_rhs => rw [hdiv]
          rw [zpow_add, Perm.mul_apply, zpow_natCast, hpfix]
        exact ⟨(n : ℤ), by rw [zpow_natCast]; exact Subtype.ext ((hpow n).trans hn)⟩
    have hφ_sc_false : ∀ a b : Din, q (Quotient.mk _ a.val) = false →
        q (Quotient.mk _ b.val) = false → φin.SameCycle a b := by
      have hrev_in : ∀ j : Fin (2 * k), (C.darts j).reverse ∈ Din := fun j => (hφ_rev j).1
      have hrev_step : ∀ j : Fin (2 * k),
          φin.SameCycle ⟨(C.darts j).reverse, hrev_in j⟩
            ⟨(C.darts (C.prevIdx j)).reverse, hrev_in (C.prevIdx j)⟩ := fun j =>
        ⟨1, by rw [zpow_one]; exact Subtype.ext (hφ_rev j).2⟩
      have hrev_all : ∀ j : Fin (2 * k),
          φin.SameCycle ⟨(C.darts C.zeroIdx).reverse, hrev_in C.zeroIdx⟩
            ⟨(C.darts j).reverse, hrev_in j⟩ := by
        intro j
        suffices ∀ n (hn : n < 2 * k),
            φin.SameCycle ⟨(C.darts C.zeroIdx).reverse, hrev_in C.zeroIdx⟩
              ⟨(C.darts ⟨n, hn⟩).reverse, hrev_in ⟨n, hn⟩⟩ from this j.val j.isLt
        intro n; induction n with
        | zero => intro _; exact .rfl
        | succ n ih =>
          intro hn
          have h1 := ih (by omega)
          have h2 := hrev_step ⟨n + 1, hn⟩
          have hprev : C.prevIdx ⟨n + 1, hn⟩ = ⟨n, by omega⟩ := by
            ext; dsimp only [EvenSimpleCycle.prevIdx]
            have hk := C.hk
            rw [show n + 1 + 2 * k - 1 = n + 2 * k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          exact h1.trans (hprev ▸ h2).symm
      intro a b hqa hqb
      have hfind : ∀ x : Din, q (Quotient.mk _ x.val) = false →
          ∃ j : Fin (2 * k), x = ⟨(C.darts j).reverse, hrev_in j⟩ := by
        intro x hqx
        have hxx : xC x.val.1 = true := by
          rcases (Finset.mem_filter.mp x.2).2 with h | h
          · rw [hqx] at h; cases h
          · exact h
        obtain ⟨j, hj | hj⟩ := hC_dart_at x.val hxx
        · rw [hj, hqC j] at hqx; cases hqx
        · exact ⟨j, Subtype.ext hj⟩
      obtain ⟨j₁, rfl⟩ := hfind a hqa
      obtain ⟨j₂, rfl⟩ := hfind b hqb
      exact (hrev_all j₁).symm.trans (hrev_all j₂)
    have hcardOpt : Nat.card (Option Fin_) = Fin_.card + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    rw [← hcardOpt]
    let toOpt (a : Din) : Option Fin_ :=
      if hq : q (Quotient.mk _ a.val) = true then
        some ⟨⟨P.rot.faceId a.val, P.rot.faceId_lt a.val⟩, by
          obtain ⟨e, he_idx, hsc, hrep⟩ := P.rot.faceId_spec a.val
          have haK := (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2
          have heq_e : (Dart.indexEquiv P.graph).symm ⟨P.rot.faceId a.val, P.rot.faceId_lt a.val⟩ =
              e := by
            apply (Dart.indexEquiv P.graph).injective
            rw [Equiv.apply_symm_apply]; exact Fin.ext he_idx.symm
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [heq_e]; exact haK.trans (P.rot.sameComponent_of_sameFace hG hsc)
          · rw [heq_e]; exact hrep
          · rw [heq_e, Quotient.sound hsc.symm]; exact hq⟩
      else none
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.lift toOpt fun a b hab => by
        dsimp only [toOpt]
        by_cases ha : q (Quotient.mk _ a.val) = true
        · have hsc := (hφ_sc_true a b ha).mp hab
          have hb : q (Quotient.mk _ b.val) = true := by
            rw [Quotient.sound hsc.symm]; exact ha
          simp only [ha, hb, ↓reduceDIte]
          congr 1; exact Subtype.ext (Fin.ext ((P.rot.faceId_eq_iff a.val b.val).mpr hsc))
        · have hb : ¬ q (Quotient.mk _ b.val) = true := by
            intro hbt
            have hsc := (hφ_sc_true b a hbt).mp hab.symm
            exact ha (by rw [Quotient.sound hsc.symm]; exact hbt)
          rw [dite_eq_right ha, dite_eq_right hb])
      ⟨?_, ?_⟩)
    · intro x y hxy
      induction x using Quotient.inductionOn with | _ a =>
        induction y using Quotient.inductionOn with | _ b =>
          change toOpt a = toOpt b at hxy
          dsimp only [toOpt] at hxy
          by_cases ha : q (Quotient.mk _ a.val) = true <;>
            by_cases hb : q (Quotient.mk _ b.val) = true
          · rw [dite_eq_left ha, dite_eq_left hb] at hxy
            have hxy' := congrArg Fin.val (congrArg Subtype.val (Option.some.inj hxy))
            exact Quotient.sound ((hφ_sc_true a b ha).mpr
              ((P.rot.faceId_eq_iff a.val b.val).mp hxy'))
          · rw [dite_eq_left ha, dite_eq_right hb] at hxy; cases hxy
          · rw [dite_eq_right ha, dite_eq_left hb] at hxy; cases hxy
          · exact Quotient.sound (hφ_sc_false a b (Bool.eq_false_iff.mpr ha)
              (Bool.eq_false_iff.mpr hb))
    · rintro (_ | ⟨idx, hidx⟩)
      · refine ⟨Quotient.mk _ ⟨(C.darts C.zeroIdx).reverse, (hφ_rev C.zeroIdx).1⟩, ?_⟩
        change toOpt ⟨(C.darts C.zeroIdx).reverse, (hφ_rev C.zeroIdx).1⟩ = none
        dsimp only [toOpt]
        exact dite_eq_right (by rw [hqC_rev C.zeroIdx]; decide)
      · let e : Dart P.graph := (Dart.indexEquiv P.graph).symm idx
        have hcomp := (Finset.mem_filter.mp (Finset.mem_filter.mp hidx).1).2.1
        have hrep := (Finset.mem_filter.mp (Finset.mem_filter.mp hidx).1).2.2
        have hqe : q (Quotient.mk _ e) = true := (Finset.mem_filter.mp hidx).2
        have heDin : e ∈ Din := by
          simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hcomp, Or.inl hqe⟩
        refine ⟨Quotient.mk _ ⟨e, heDin⟩, ?_⟩
        change toOpt ⟨e, heDin⟩ = some ⟨idx, hidx⟩
        dsimp only [toOpt]
        rw [dite_eq_left hqe]
        congr 1; apply Subtype.ext; apply Fin.ext; dsimp only
        rw [(P.rot.faceId_eq_index_iff e).mpr hrep]
        exact congrArg Fin.val ((Dart.indexEquiv P.graph).apply_symm_apply idx)
  -- 4. `Din` is connected under `Subgroup.closure {σin⁻¹, αin}`.
  have hconn : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({σin⁻¹, αin} : Set (Perm Din))) Din) = 1 := by
    let H := Subgroup.closure ({σin⁻¹, αin} : Set (Perm Din))
    have hσH : σin ∈ H := by
      have : σin⁻¹ ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
      simpa using inv_mem this
    have hαH : αin ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hrel_v : ∀ (a b : Din), a.val.vertex = b.val.vertex →
        (MulAction.orbitRel H Din) a b := by
      intro a b hab
      obtain ⟨z, hz⟩ := (inducedPerm_sameCycle_iff P.rot.rotate Din a b).mpr
        ((P.rot.sameCycle_iff a.val b.val).mpr hab)
      exact ⟨⟨σin ^ (-z), zpow_mem hσH (-z)⟩, by
        change (σin ^ (-z)) b = a
        rw [← hz, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.coe_one, id_eq]⟩
    have hrel_rev : ∀ a : Din, (MulAction.orbitRel H Din) a (αin a) := fun a =>
      ⟨⟨αin, hαH⟩, by change αin (αin a) = a; exact Subtype.ext (Dart.reverse_reverse a.val)⟩
    let d0 : Din := ⟨C.darts C.zeroIdx, by
      simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and, C.dart_src]
      exact ⟨hC_comp C.zeroIdx, Or.inl (hqC C.zeroIdx)⟩⟩
    have hC_rel : ∀ j : Fin (2 * k), (MulAction.orbitRel H Din) d0 ⟨C.darts j, by
        simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and, C.dart_src]
        exact ⟨hC_comp j, Or.inl (hqC j)⟩⟩ := by
      intro j
      suffices ∀ n (hn : n < 2 * k), (MulAction.orbitRel H Din) d0 ⟨C.darts ⟨n, hn⟩, by
          simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and, C.dart_src]
          exact ⟨hC_comp ⟨n, hn⟩, Or.inl (hqC ⟨n, hn⟩)⟩⟩ from this j.val j.isLt
      intro n; induction n with
      | zero => intro _; exact (MulAction.orbitRel H Din).refl _
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hrev := hrel_rev ⟨C.darts ⟨n, by omega⟩, by
          simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and, C.dart_src]
          exact ⟨hC_comp ⟨n, by omega⟩, Or.inl (hqC ⟨n, by omega⟩)⟩⟩
        have hv : (C.darts ⟨n, by omega⟩).reverse.vertex = (C.darts ⟨n + 1, hn⟩).vertex := by
          rw [C.dart_dst, C.dart_src]
          congr 1; congr 1; ext; exact Nat.mod_eq_of_lt hn
        exact (MulAction.orbitRel H Din).trans hprev
          ((MulAction.orbitRel H Din).trans hrev (hrel_v _ _ hv))
    have hall : ∀ a : Din, (MulAction.orbitRel H Din) d0 a := by
      intro a
      have haK := (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2
      obtain ⟨w⟩ := haK.2.2
      -- Induct on length of the walk `w` from `root` to `a.val.vertex` backwards from `a` to `C`.
      suffices hwalk : ∀ (u v₀ : {v // v ∈ P.graph.vertices}) (p : P.graph.induced.Walk u v₀),
          v₀.val = root → ∀ (x : Din), x.val.vertex = u.val → (MulAction.orbitRel H Din) d0 x by
        exact hwalk ⟨a.val.vertex, RotationSystem.vertex_mem hG a.val⟩
          ⟨root, RotationSystem.vertex_mem hG (C.darts C.zeroIdx) |> fun hm => by
            rwa [C.dart_src] at hm⟩
          w.reverse rfl a rfl
      intro u v₀ p
      induction p with
      | nil =>
        intro hv0 x hx
        exact hrel_v d0 x (by rw [C.dart_src]; exact hv0.symm.trans hx.symm)
      | @cons u v _ hadj p ih =>
        intro hv0 x hx
        by_cases hon : ∃ j, (C.verts j).val = u.val
        · obtain ⟨j, hj⟩ := hon
          exact (MulAction.orbitRel H Din).trans (hC_rel j)
            (hrel_v _ x (by rw [C.dart_src, hj, hx]))
        · push Not at hon
          -- Edge `u - v` in `G.induced` comes from a dart `e` with `e.vertex = u` and
          -- `e.reverse.vertex = v`.
          have hedg : ∃ e : Dart P.graph, e.vertex = u.val ∧ e.reverse.vertex = v.val := by
            rcases hadj.2 with h1 | h1
            · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h1
              refine ⟨(i, false), ?_, ?_⟩
              · have := Dart.edge_eq_vertices (G := P.graph) i
                rw [show P.graph.edges[i] = (u.val, v.val) from by simpa using hi] at this
                exact (Prod.mk.inj this).1.symm
              · have := Dart.edge_eq_vertices (G := P.graph) i
                rw [show P.graph.edges[i] = (u.val, v.val) from by simpa using hi] at this
                simpa [Dart.reverse] using (Prod.mk.inj this).2.symm
            · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h1
              refine ⟨(i, true), ?_, ?_⟩
              · have := Dart.edge_eq_vertices (G := P.graph) i
                rw [show P.graph.edges[i] = (v.val, u.val) from by simpa using hi] at this
                exact (Prod.mk.inj this).2.symm
              · have := Dart.edge_eq_vertices (G := P.graph) i
                rw [show P.graph.edges[i] = (v.val, u.val) from by simpa using hi] at this
                simpa [Dart.reverse] using (Prod.mk.inj this).1.symm
          obtain ⟨e, heu, hev⟩ := hedg
          have hqx : q (Quotient.mk _ x.val) = true := by
            rcases (Finset.mem_filter.mp x.2).2 with hq | hxx
            · exact hq
            · exact absurd hxx (by rw [hC_not_at x.val (fun j => hx ▸ hon j)]; decide)
          have hqe : q (Quotient.mk _ e) = true := by
            rw [hq_const_off hon heu hx, hqx]
          have heDin : e ∈ Din := by
            simp only [Din, Kdarts, Finset.mem_filter, Finset.mem_univ, true_and]
            have hxK := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
            exact ⟨by rw [heu, ← hx]; exact hxK, Or.inl hqe⟩
          let eD : Din := ⟨e, heDin⟩
          have hih := ih hv0 (αin eD) hev
          exact (MulAction.orbitRel H Din).trans hih
            ((MulAction.orbitRel H Din).trans ((MulAction.orbitRel H Din).symm (hrel_rev eD))
              (hrel_v eD x (heu.trans hx.symm)))
    have hsub : Subsingleton (MulAction.orbitRel.Quotient H Din) := ⟨fun a b => by
      induction a using Quotient.inductionOn with | _ x =>
        induction b using Quotient.inductionOn with | _ y =>
          exact Quotient.sound ((MulAction.orbitRel H Din).trans
            ((MulAction.orbitRel H Din).symm (hall x)) (hall y))⟩
    have hne : Nonempty (MulAction.orbitRel.Quotient H Din) := ⟨Quotient.mk _ d0⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩
  -- 5. Apply the combinatorial Euler inequality!
  have heuler := Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le σin⁻¹ αin
  rw [Equiv.Perm.orbitCount_inv, orbitCount_mul_comm αin σin⁻¹, hσ_orbits, hα_orbits, hφ_orbits,
    Nat.card_eq_fintype_card, Fintype.card_coe, hDin_card, hconn] at heuler
  omega

end SignCoherence

end Papers.arxiv_2512_09374
