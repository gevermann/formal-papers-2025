module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.RankThreeNonCut
public import Papers.arxiv_2503_21672.StrategicPrinciples

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Reduced Hypergraph Invariance, Elementary Rank-3 Outcomes, and the Odd Rank-3 Case

Outcome and structural invariance under leaf-edge reduction (`reducedHypergraph`),
component-induction closure laws, Proposition `\ref{prop:outcome_rank3}` (outcomes of nunchakus,
cycles, and the prism), Proposition `\ref{prop:3unif_A_odd}` (odd connected linear rank-3
hypergraphs containing a `2`-edge), and Corollary `\ref{coro:3unif_A_odd}` (odd connected linear
`3`-uniform hypergraphs) for Section 4 of `arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.reducedHypergraph_outcome_eq`,
  `Papers.arxiv_2503_21672.reducedHypergraph_isBounded`,
  `Papers.arxiv_2503_21672.reducedHypergraph_isUniform`,
  `Papers.arxiv_2503_21672.reducedHypergraph_isLinear`,
  `Papers.arxiv_2503_21672.reducedHypergraph_isOdd_iff`,
  `Papers.arxiv_2503_21672.reducedHypergraph_isEven_iff`,
  `Papers.arxiv_2503_21672.reducedHypergraph_isConnected`,
  `Papers.arxiv_2503_21672.reducedHypergraph_not_empty_mem`
- `Papers.arxiv_2503_21672.incEdges_induce_of_mem_components`,
  `Papers.arxiv_2503_21672.degree_induce_of_mem_components`,
  `Papers.arxiv_2503_21672.isReduced_induce_of_mem_components`,
  `Papers.arxiv_2503_21672.isLinear_induce`,
  `Papers.arxiv_2503_21672.isConnected_induce_of_mem_components`
- `Papers.arxiv_2503_21672.outcome_isHypergraphCycle`,
  `Papers.arxiv_2503_21672.outcome_isPrism`,
  `Papers.arxiv_2503_21672.outcome_isNunchaku`,
  `Papers.arxiv_2503_21672.prop_outcome_rank3`
- `Papers.arxiv_2503_21672.prop_3unif_A_odd`
- `Papers.arxiv_2503_21672.coro_3unif_A_odd_reduced`,
  `Papers.arxiv_2503_21672.coro_3unif_A_odd`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 624–639, 679–702,
  732–738, 824–830): leaf-edge reduction outcome invariance, Proposition
  `\ref{prop:outcome_rank3}`, Proposition `\ref{prop:3unif_A_odd}`, and Corollary
  `\ref{coro:3unif_A_odd}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section ReducedHypergraphInvarianceAndComponents

variable {V : Type*}

private lemma ncard_sdiff_add_ncard_inter {s t : Set V} (hs : s.Finite) :
    (s \ t).ncard + (s ∩ t).ncard = s.ncard := by
  have h : s \ t = s \ (s ∩ t) := by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [h]; exact Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_left hs

private lemma incEdges_eq_singleton_of_deg_one {H : Hypergraph V} {e : Set V} {v : V}
    (he : e ∈ E(H)) (hv : v ∈ e) (hd : H.degree v = 1) : H.incEdges v = {e} := by
  obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp (Hypergraph.degree_def H v ▸ hd)
  exact (Set.mem_singleton_iff.mp (hf ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩)) ▸ hf

private lemma degree_one_not_mem_vertices_of_walk {H : Hypergraph V} {e : Set V} {w : V}
    (hinc : H.incEdges w = {e}) :
    ∀ {a b : V} (q : H.Walk a b), q.edges.Nodup → w ≠ a → w ≠ b → w ∉ q.vertices
  | _, _, .nil _, _, hwa, _ => by simp [hwa]
  | _, b, .cons (v := c) e₁ he₁ _ hc₁ _ r, hnd, hwa, hwb => by
    rw [Hypergraph.Walk.edges_cons, List.nodup_cons] at hnd
    rw [Hypergraph.Walk.vertices_cons, List.mem_cons]
    rintro (rfl | hwr)
    · exact hwa rfl
    · by_cases hwc : w = c
      · subst hwc
        cases r with
        | nil _ => exact hwb rfl
        | cons e₂ he₂ hw₂ _ _ r' =>
          have h1 : e₁ = e := Set.mem_singleton_iff.mp
            (hinc ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he₁, hc₁⟩)
          have h2 : e₂ = e := Set.mem_singleton_iff.mp
            (hinc ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he₂, hw₂⟩)
          exact hnd.1 (h1 ▸ h2 ▸ List.mem_cons_self)
      · exact degree_one_not_mem_vertices_of_walk hinc r hnd.2 hwc hwb hwr

private lemma lift_walk_deleteEdge {A B : Hypergraph V} {e : Set V} (hE : E(B) = E(A) \ {e}) :
    ∀ {a b : V} (q : A.Walk a b), a ∈ V(B) → e ∉ q.edges → Nonempty (B.Walk a b)
  | _, _, .nil _, haB, _ => ⟨.nil haB⟩
  | _, _, .cons e₁ he₁ ha₁ hc₁ hne r, _, hne_e => by
    rw [Hypergraph.Walk.edges_cons, List.mem_cons, not_or] at hne_e
    have he₁B : e₁ ∈ E(B) := hE ▸ ⟨he₁, fun h ↦ hne_e.1 h.symm⟩
    obtain ⟨rB⟩ := lift_walk_deleteEdge hE r (B.mem_vertexSet_of_mem_edgeSet he₁B hc₁) hne_e.2
    exact ⟨.cons e₁ he₁B ha₁ hc₁ hne rB⟩

/-- Along a single `ReduceStep A B`, `V(B)` is finite if and only if `V(A)` is finite. -/
theorem reduceStep_finite_vertexSet_iff {A B : Hypergraph V} (hs : ReduceStep A B) :
    V(B).Finite ↔ V(A).Finite := by
  rcases (reduceStep_def A B).mp hs with ⟨e, b, c, hleaf, _, _, hb, hc, hbc, hdb, hdc, rfl⟩
  have hsets := reduceStep_vertexSet_and_edgeSet hleaf.mem hb hc hbc hdb hdc
  rw [hsets.1]
  refine ⟨fun hB ↦ ?_, fun hA ↦ hA.sdiff⟩
  refine (hB.union ((Set.finite_singleton c).insert b)).subset fun v hv ↦ ?_
  by_cases hbc_v : v ∈ ({b, c} : Set V)
  · exact Or.inr hbc_v
  · exact Or.inl ⟨hv, hbc_v⟩

/-- A single `ReduceStep` preserves `k`-boundedness. -/
theorem reduceStep_isBounded {A B : Hypergraph V} {k : ℕ} (hb : A.IsBounded k)
    (hs : ReduceStep A B) : B.IsBounded k := by
  rcases (reduceStep_def A B).mp hs with ⟨e, b, c, hleaf, _, _, hbe, hce, hbc, hdb, hdc, rfl⟩
  have hsets := reduceStep_vertexSet_and_edgeSet hleaf.mem hbe hce hbc hdb hdc
  intro f hf
  exact hb f (hsets.2 ▸ hf).1

/-- A single `ReduceStep` preserves `r`-uniformity. -/
theorem reduceStep_isUniform {A B : Hypergraph V} {r : ℕ} (hu : A.IsUniform r)
    (hs : ReduceStep A B) : B.IsUniform r := by
  rcases (reduceStep_def A B).mp hs with ⟨e, b, c, hleaf, _, _, hbe, hce, hbc, hdb, hdc, rfl⟩
  have hsets := reduceStep_vertexSet_and_edgeSet hleaf.mem hbe hce hbc hdb hdc
  intro f hf
  exact hu f (hsets.2 ▸ hf).1

/-- A single `ReduceStep` preserves linearity. -/
theorem reduceStep_isLinear {A B : Hypergraph V} (hlin : A.IsLinear) (hs : ReduceStep A B) :
    B.IsLinear := by
  rcases (reduceStep_def A B).mp hs with ⟨e, b, c, hleaf, _, _, hbe, hce, hbc, hdb, hdc, rfl⟩
  have hsets := reduceStep_vertexSet_and_edgeSet hleaf.mem hbe hce hbc hdb hdc
  rw [Hypergraph.isLinear_def]
  intro f₁ hf₁ f₂ hf₂ hne
  exact hlin.inter_subsingleton (hsets.2 ▸ hf₁).1 (hsets.2 ▸ hf₂).1 hne

/-- A single `ReduceStep` preserves absence of the empty hyperedge. -/
theorem reduceStep_not_empty_mem {A B : Hypergraph V} (h0 : ∅ ∉ E(A)) (hs : ReduceStep A B) :
    ∅ ∉ E(B) := by
  rcases (reduceStep_def A B).mp hs with ⟨e, b, c, hleaf, _, _, hbe, hce, hbc, hdb, hdc, rfl⟩
  have hsets := reduceStep_vertexSet_and_edgeSet hleaf.mem hbe hce hbc hdb hdc
  intro hemp
  exact h0 (hsets.2 ▸ hemp).1

private lemma reduceStep_order_add_two {A B : Hypergraph V} (hs : ReduceStep A B)
    (hVA : V(A).Finite) : B.order + 2 = A.order := by
  rcases (reduceStep_def A B).mp hs with ⟨e, b, c, hleaf, _, _, hb, hc, hbc, hdb, hdc, rfl⟩
  have hsets := reduceStep_vertexSet_and_edgeSet hleaf.mem hb hc hbc hdb hdc
  have hsub : ({b, c} : Set V) ⊆ V(A) := Set.insert_subset
    (A.mem_vertexSet_of_mem_edgeSet hleaf.mem hb)
    (Set.singleton_subset_iff.mpr (A.mem_vertexSet_of_mem_edgeSet hleaf.mem hc))
  rw [Hypergraph.order_def, Hypergraph.order_def, hsets.1,
    ← Set.ncard_sdiff_add_ncard_of_subset hsub hVA, Set.ncard_pair hbc]

/-- A single `ReduceStep` preserves oddness in both directions. -/
theorem reduceStep_isOdd_iff {A B : Hypergraph V} (hs : ReduceStep A B) :
    IsOdd B ↔ IsOdd A := by
  have hfin := reduceStep_finite_vertexSet_iff hs
  constructor <;> intro ho
  · have hVA : V(A).Finite := hfin.mp ho.finite
    have hord := reduceStep_order_add_two hs hVA
    refine (isOdd_def A).mpr ⟨hVA, ?_⟩
    rw [← hord]; exact ho.odd.add_even ⟨1, rfl⟩
  · have hord := reduceStep_order_add_two hs ho.finite
    refine (isOdd_def B).mpr ⟨hfin.mpr ho.finite, ?_⟩
    have hodd := ho.odd
    rw [← hord, Nat.odd_add] at hodd
    exact hodd.mpr ⟨1, rfl⟩

/-- A single `ReduceStep` preserves evenness in both directions. -/
theorem reduceStep_isEven_iff {A B : Hypergraph V} (hs : ReduceStep A B) :
    IsEven B ↔ IsEven A := by
  have hfin := reduceStep_finite_vertexSet_iff hs
  constructor <;> intro he
  · have hVA : V(A).Finite := hfin.mp he.finite
    have hord := reduceStep_order_add_two hs hVA
    refine (isEven_def A).mpr ⟨hVA, ?_⟩
    rw [← hord]; exact he.even.add ⟨1, rfl⟩
  · have hord := reduceStep_order_add_two hs he.finite
    refine (isEven_def B).mpr ⟨hfin.mpr he.finite, ?_⟩
    have hev := he.even
    rw [← hord, Nat.even_add] at hev
    exact hev.mpr ⟨1, rfl⟩

/-- A single `ReduceStep` preserves connectedness. -/
theorem reduceStep_isConnected {A B : Hypergraph V} (hc : A.IsConnected) (hs : ReduceStep A B) :
    B.IsConnected := by
  rcases (reduceStep_def A B).mp hs with ⟨e, b, c, hleaf, hef, he3, hb, hce, hbc, hdb, hdc, rfl⟩
  have he := hleaf.mem
  have hsets := reduceStep_vertexSet_and_edgeSet he hb hce hbc hdb hdc
  have hinc_b := incEdges_eq_singleton_of_deg_one he hb hdb
  have hinc_c := incEdges_eq_singleton_of_deg_one he hce hdc
  have hdiff1 : (e \ {b, c}).ncard = 1 := by
    have hsub : ({b, c} : Set V) ⊆ e := Set.insert_subset hb (Set.singleton_subset_iff.mpr hce)
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hef
    rw [he3, Set.ncard_pair hbc] at hadd; omega
  obtain ⟨z, hz⟩ := (Set.ncard_pos hef.sdiff).mp (by omega : 0 < (e \ {b, c}).ncard)
  have hne : V(deleteVertex (contractVertex A b) c).Nonempty :=
    ⟨z, hsets.1 ▸ ⟨A.mem_vertexSet_of_mem_edgeSet he hz.1, hz.2⟩⟩
  refine (Hypergraph.isConnected_def _).mpr ⟨hne, fun u hu v hv ↦ ?_⟩
  obtain ⟨huA, hubc⟩ := hsets.1 ▸ hu
  obtain ⟨hvA, hvbc⟩ := hsets.1 ▸ hv
  obtain ⟨p, hp⟩ := (Hypergraph.isConnected_iff_exists_isPath.mp hc).2 huA hvA
  have hbu : b ≠ u := fun h ↦ hubc (Or.inl h.symm)
  have hbv : b ≠ v := fun h ↦ hvbc (Or.inl h.symm)
  have hcu : c ≠ u := fun h ↦ hubc (Or.inr h.symm)
  have hcv : c ≠ v := fun h ↦ hvbc (Or.inr h.symm)
  have hb_not := degree_one_not_mem_vertices_of_walk hinc_b p hp.2 hbu hbv
  have hc_not := degree_one_not_mem_vertices_of_walk hinc_c p hp.2 hcu hcv
  have he_not : e ∉ p.edges := fun hep ↦ by
    obtain ⟨x, hx, y, hy, hxy, hxe, hye⟩ := p.exists_mem_vertices_of_mem_edges hep
    have hsub : ({x, y} : Set V) ⊆ e \ {b, c} := Set.insert_subset
      ⟨hxe, fun h ↦ h.elim (fun hxb ↦ hb_not (hxb ▸ hx))
        (fun hxc ↦ hc_not ((Set.mem_singleton_iff.mp hxc) ▸ hx))⟩
      (Set.singleton_subset_iff.mpr ⟨hye, fun h ↦ h.elim (fun hyb ↦ hb_not (hyb ▸ hy))
        (fun hyc ↦ hc_not ((Set.mem_singleton_iff.mp hyc) ▸ hy))⟩)
    have hle := (Set.ncard_pair hxy).symm.trans_le (Set.ncard_le_ncard hsub hef.sdiff)
    omega
  obtain ⟨q⟩ := lift_walk_deleteEdge hsets.2 p hu he_not
  exact Hypergraph.vertReachable_iff_exists_walk.mpr ⟨q⟩

/-- A single `ReduceStep` preserves the game outcome on finite hypergraphs. -/
theorem reduceStep_outcome_eq {A B : Hypergraph V} (hV : V(A).Finite) (hs : ReduceStep A B) :
    outcome B = outcome A := by
  rcases (reduceStep_def A B).mp hs with ⟨e, b, c, hleaf, _, _, hb, hc, hbc, hdb, hdc, rfl⟩
  exact (prop_reduced hV (areIndistinguishable_of_degree_one hleaf.mem hb hc hbc hdb hdc)).symm

/-- `reducedHypergraph H` has finite vertex set whenever `V(H)` is finite. -/
theorem reducedHypergraph_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    V(reducedHypergraph H).Finite := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      V(A).Finite → V(B).Finite := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hs _ ih => exact fun hVA ↦ ih ((reduceStep_finite_vertexSet_iff hs).mpr hVA)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV) hV

/-- Outcome invariance under leaf-edge reduction: `o(reducedHypergraph H) = o(H)`. -/
theorem reducedHypergraph_outcome_eq {H : Hypergraph V} (hV : V(H).Finite) :
    outcome (reducedHypergraph H) = outcome H := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      V(A).Finite → outcome B = outcome A := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ ↦ rfl
    | head hs _ ih =>
      exact fun hVA ↦ (ih ((reduceStep_finite_vertexSet_iff hs).mpr hVA)).trans
        (reduceStep_outcome_eq hVA hs)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV) hV

/-- Iterated leaf-edge reduction preserves `k`-boundedness. -/
theorem reducedHypergraph_isBounded {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ}
    (hb : H.IsBounded k) : (reducedHypergraph H).IsBounded k := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      A.IsBounded k → B.IsBounded k := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hs _ ih => exact fun hA ↦ ih (reduceStep_isBounded hA hs)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV) hb

/-- Iterated leaf-edge reduction preserves `r`-uniformity. -/
theorem reducedHypergraph_isUniform {H : Hypergraph V} (hV : V(H).Finite) {r : ℕ}
    (hu : H.IsUniform r) : (reducedHypergraph H).IsUniform r := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      A.IsUniform r → B.IsUniform r := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hs _ ih => exact fun hA ↦ ih (reduceStep_isUniform hA hs)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV) hu

/-- Iterated leaf-edge reduction preserves linearity. -/
theorem reducedHypergraph_isLinear {H : Hypergraph V} (hV : V(H).Finite) (hlin : H.IsLinear) :
    (reducedHypergraph H).IsLinear := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      A.IsLinear → B.IsLinear := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hs _ ih => exact fun hA ↦ ih (reduceStep_isLinear hA hs)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV) hlin

/-- Iterated leaf-edge reduction preserves oddness in both directions. -/
theorem reducedHypergraph_isOdd_iff {H : Hypergraph V} (hV : V(H).Finite) :
    IsOdd (reducedHypergraph H) ↔ IsOdd H := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      (IsOdd B ↔ IsOdd A) := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact Iff.rfl
    | head hs _ ih => exact ih.trans (reduceStep_isOdd_iff hs)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV)

/-- Iterated leaf-edge reduction preserves oddness. -/
theorem reducedHypergraph_isOdd {H : Hypergraph V} (ho : IsOdd H) :
    IsOdd (reducedHypergraph H) :=
  (reducedHypergraph_isOdd_iff ho.finite).mpr ho

/-- Iterated leaf-edge reduction preserves evenness in both directions. -/
theorem reducedHypergraph_isEven_iff {H : Hypergraph V} (hV : V(H).Finite) :
    IsEven (reducedHypergraph H) ↔ IsEven H := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      (IsEven B ↔ IsEven A) := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact Iff.rfl
    | head hs _ ih => exact ih.trans (reduceStep_isEven_iff hs)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV)

/-- Iterated leaf-edge reduction preserves evenness. -/
theorem reducedHypergraph_isEven {H : Hypergraph V} (he : IsEven H) :
    IsEven (reducedHypergraph H) :=
  (reducedHypergraph_isEven_iff he.finite).mpr he

/-- Iterated leaf-edge reduction preserves connectedness. -/
theorem reducedHypergraph_isConnected {H : Hypergraph V} (hV : V(H).Finite)
    (hc : H.IsConnected) : (reducedHypergraph H).IsConnected := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      A.IsConnected → B.IsConnected := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hs _ ih => exact fun hA ↦ ih (reduceStep_isConnected hA hs)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV) hc

/-- Iterated leaf-edge reduction preserves absence of the empty hyperedge. -/
theorem reducedHypergraph_not_empty_mem {H : Hypergraph V} (hV : V(H).Finite)
    (h0 : ∅ ∉ E(H)) : ∅ ∉ E(reducedHypergraph H) := by
  have key : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B →
      ∅ ∉ E(A) → ∅ ∉ E(B) := fun hrel ↦ by
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hs _ ih => exact fun hA ↦ ih (reduceStep_not_empty_mem hA hs)
  exact key (reducedHypergraph_reflTransGen_reduceStep hV) h0

/-- For a connected component `C ∈ H.components`, `V(H.induce C) = C`. -/
theorem induce_vertexSet_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) : V(H.induce C) = C := by
  rw [Hypergraph.induce_vertexSet,
    Set.inter_eq_right.mpr (H.subset_vertexSet_of_mem_components hC)]

/-- For a connected component `C ∈ H.components` and `v ∈ C`,
`(H.induce C).incEdges v = H.incEdges v`. -/
theorem incEdges_induce_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) {v : V} (hv : v ∈ C) :
    (H.induce C).incEdges v = H.incEdges v := by
  ext e; simp only [Hypergraph.mem_incEdges_iff, Hypergraph.mem_induce_edgeSet_iff]
  refine ⟨fun ⟨⟨he, _⟩, hve⟩ ↦ ⟨he, hve⟩, fun ⟨he, hve⟩ ↦ ⟨⟨he, ?_⟩, hve⟩⟩
  rw [← H.componentOf_eq_of_mem_components hC hv]
  exact H.subset_componentOf_of_mem_edgeSet he hve

/-- For a connected component `C ∈ H.components` and `v ∈ C`,
`(H.induce C).degree v = H.degree v`. -/
theorem degree_induce_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) {v : V} (hv : v ∈ C) :
    (H.induce C).degree v = H.degree v := by
  rw [Hypergraph.degree_def, incEdges_induce_of_mem_components hC hv, Hypergraph.degree_def]

/-- Induced subhypergraphs on connected components preserve reducedness. -/
theorem isReduced_induce_of_mem_components {H : Hypergraph V} (hred : IsReduced H)
    {C : Set V} (hC : C ∈ H.components) : IsReduced (H.induce C) := by
  rw [isReduced_iff]; intro e hleaf he3
  have heC := Hypergraph.mem_induce_edgeSet_iff.mp hleaf.mem
  have hsub_deg : {v ∈ e | 1 < H.degree v} = {v ∈ e | 1 < (H.induce C).degree v} := by
    ext v; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hve ↦ ?_
    rw [degree_induce_of_mem_components hC (heC.2 hve)]
  exact isReduced_iff.mp hred e
    (isLeafEdge_iff.mpr ⟨heC.1, hsub_deg ▸ hleaf.sub⟩) he3

/-- Induced subhypergraphs preserve linearity. -/
theorem isLinear_induce {H : Hypergraph V} (hlin : H.IsLinear) (X : Set V) :
    (H.induce X).IsLinear := by
  rw [Hypergraph.isLinear_def]
  intro e₁ he₁ e₂ he₂ hne
  exact hlin.inter_subsingleton (Hypergraph.mem_induce_edgeSet_iff.mp he₁).1
    (Hypergraph.mem_induce_edgeSet_iff.mp he₂).1 hne

/-- Induced subhypergraphs preserve uniformity. -/
theorem isUniform_induce {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (X : Set V) :
    (H.induce X).IsUniform r :=
  fun e he ↦ hu e (Hypergraph.mem_induce_edgeSet_iff.mp he).1

private lemma lift_walk_induce_component {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components) :
    ∀ {a b : V}, H.Walk a b → a ∈ C → Nonempty ((H.induce C).Walk a b)
  | a, _, .nil ha, haC => ⟨.nil ⟨ha, haC⟩⟩
  | a, _, .cons e he ha hb hne p, haC => by
    have heC : e ⊆ C := by
      rw [← H.componentOf_eq_of_mem_components hC haC]
      exact H.subset_componentOf_of_mem_edgeSet he ha
    obtain ⟨p'⟩ := lift_walk_induce_component hC p (heC hb)
    exact ⟨.cons e ⟨he, heC⟩ ha hb hne p'⟩

/-- Every connected component induces a connected subhypergraph `H.induce C`. -/
theorem isConnected_induce_of_mem_components {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) : (H.induce C).IsConnected := by
  obtain ⟨u₀, hu₀⟩ := H.nonempty_of_mem_components hC
  have hCsub := H.subset_vertexSet_of_mem_components hC
  refine (Hypergraph.isConnected_def _).mpr ⟨⟨u₀, ⟨hCsub hu₀, hu₀⟩⟩, fun u hu v hv ↦ ?_⟩
  have hreach : H.VertReachable u v := Hypergraph.mem_componentOf_iff.mp
    ((H.componentOf_eq_of_mem_components hC hu.2).symm ▸ hv.2)
  obtain ⟨w⟩ := Hypergraph.vertReachable_iff_exists_walk.mp hreach
  obtain ⟨w'⟩ := lift_walk_induce_component hC w hu.2
  exact Hypergraph.vertReachable_iff_exists_walk.mpr ⟨w'⟩

end ReducedHypergraphInvarianceAndComponents

section ElementaryRankThreeOutcomes

variable {V : Type*}

private lemma es_odd_iff' {H : Hypergraph V} (ho : IsOdd H) :
    EnforcerWinsSecondLast H ↔ EnforcerWins false H := by
  rw [enforcerWinsSecondLast_def]
  exact ⟨fun h ↦ h.elim (fun ⟨he, _⟩ ↦ (not_isEven_and_isOdd ⟨he, ho⟩).elim) And.right,
    fun hf ↦ Or.inr ⟨ho, hf⟩⟩

private lemma es_even_iff' {H : Hypergraph V} (he : IsEven H) :
    EnforcerWinsSecondLast H ↔ EnforcerWins true H := by
  rw [enforcerWinsSecondLast_def]
  exact ⟨fun h ↦ h.elim And.right fun ⟨ho, _⟩ ↦ (not_isEven_and_isOdd ⟨he, ho⟩).elim,
    fun ht ↦ Or.inl ⟨he, ht⟩⟩

/-- Every hypergraph cycle has outcome `.avoider` (`\mathcal{A}`). -/
theorem outcome_isHypergraphCycle {C : Hypergraph V} (hC : IsHypergraphCycle C) :
    outcome C = .avoider := by
  obtain ⟨P, h1, h2, h3⟩ := hC.exists_pairing_sets
  exact prop_pairing hC.isEven.finite ((isPairing_def C P).mpr ⟨h1, h2, h3⟩)

/-- The prism has outcome `.avoider` (`\mathcal{A}`). -/
theorem outcome_isPrism {H : Hypergraph V} (hP : IsPrism H) : outcome H = .avoider := by
  have he := hP.isEven
  rw [outcome_eq_avoider_iff, avoiderWinsLast_def]
  refine Or.inl ⟨he, .enfStep hP.isConnected.1 fun y hy ↦ ?_⟩
  obtain ⟨x, hxN⟩ := hP.exists_neighbor hy
  have hxy : x ≠ y := (Hypergraph.mem_neighborSet_iff.mp hxN).1
  have hx_del : x ∈ V(deleteVertex H y) :=
    deleteVertex_vertexSet H y ▸ ⟨H.neighborSet_subset_vertexSet y hxN, hxy⟩
  refine .avoStep x hx_del ?_
  let K := contractVertex (deleteVertex H y) x
  obtain ⟨hKV, hKord, e₀, he₀, he₀2, hrest3⟩ := hP.contractVertex_deleteVertex_props hy hxN
  have he₀V : e₀ ⊆ V(K) := K.subset_vertexSet_of_mem_edgeSet he₀
  have hVK_card : V(K).ncard = 4 := (Hypergraph.order_def K).symm.trans hKord
  have hcomp_card : (V(K) \ e₀).ncard = 2 := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset he₀V hKV
    omega
  have hK_pair : IsPairing K {e₀, V(K) \ e₀} := by
    refine (isPairing_def K _).mpr ⟨?_, ?_, ?_⟩
    · rintro π (rfl | hcomp)
      · exact ⟨he₀V, he₀2⟩
      · rw [Set.mem_singleton_iff.mp hcomp]; exact ⟨Set.sdiff_subset, hcomp_card⟩
    · rintro π₁ h₁ π₂ h₂ hne
      rcases h₁ with rfl | h1 <;> rcases h₂ with rfl | h2
      · exact (hne rfl).elim
      · rw [Set.mem_singleton_iff.mp h2]; exact disjoint_sdiff_self_right
      · rw [Set.mem_singleton_iff.mp h1]; exact disjoint_sdiff_self_left
      · exact (hne ((Set.mem_singleton_iff.mp h1).trans
          (Set.mem_singleton_iff.mp h2).symm)).elim
    · intro f hf
      by_cases hfe : f = e₀
      · exact ⟨e₀, Set.mem_insert _ _, hfe ▸ Subset.rfl⟩
      · have hf3 : f.ncard = 3 := hrest3 f hf hfe
        obtain ⟨g₀, hg₀_del, hg₀_eq⟩ := mem_contractVertex_edgeSet_iff.mp he₀
        obtain ⟨hg₀E, hyg₀⟩ := mem_deleteVertex_edgeSet_iff.mp hg₀_del
        obtain ⟨g, hg_del, hg_eq⟩ := mem_contractVertex_edgeSet_iff.mp hf
        obtain ⟨hgE, hyg⟩ := mem_deleteVertex_edgeSet_iff.mp hg_del
        have hxg₀ : x ∈ g₀ := by
          by_contra hnx
          rw [Set.sdiff_singleton_eq_self hnx] at hg₀_eq
          have := hP.isUniform_three.ncard_eq hg₀E
          rw [hg₀_eq, he₀2] at this; omega
        have hxg : x ∉ g := fun hxg ↦ by
          have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxg)
            (hP.isUniform_three.finite_of_mem hgE)
          rw [hg_eq, hf3, Set.ncard_singleton, hP.isUniform_three.ncard_eq hgE] at hadd; omega
        have hne_g : g ≠ g₀ := fun heq ↦ hxg (heq ▸ hxg₀)
        have hsub_int : (f ∩ e₀).Subsingleton :=
          (hP.isLinear.inter_subsingleton hgE hg₀E hne_g).anti
            (Set.inter_subset_inter (hg_eq ▸ Set.sdiff_subset) (hg₀_eq ▸ Set.sdiff_subset))
        have hint_le : (f ∩ e₀).ncard ≤ 1 := by
          rcases hsub_int.eq_empty_or_singleton with h0 | ⟨_, hw⟩
          · simp [h0]
          · simp [hw]
        have hf_fin : f.Finite := hKV.subset (K.subset_vertexSet_of_mem_edgeSet hf)
        have hf_sdiff_ge : 2 ≤ (f \ e₀).ncard := by
          have hadd := ncard_sdiff_add_ncard_inter (t := e₀) hf_fin; omega
        have hf_sdiff_eq : f \ e₀ = V(K) \ e₀ := Set.eq_of_subset_of_ncard_le
          (Set.sdiff_subset_sdiff_left (K.subset_vertexSet_of_mem_edgeSet hf))
          (by rw [hcomp_card]; exact hf_sdiff_ge) hKV.sdiff
        exact ⟨V(K) \ e₀, Set.mem_insert_of_mem _ (Set.mem_singleton _),
          hf_sdiff_eq ▸ Set.sdiff_subset⟩
  have hK_avo : outcome K = .avoider := prop_pairing hKV hK_pair
  have hK_even : IsEven K := (isEven_def K).mpr ⟨hKV, hKord ▸ ⟨2, rfl⟩⟩
  rcases (avoiderWinsLast_def K).mp (outcome_eq_avoider_iff.mp hK_avo) with ⟨_, hf⟩ | ⟨ho', _⟩
  · exact hf
  · exact (not_isEven_and_isOdd ⟨hK_even, ho'⟩).elim

private lemma walkHypergraph_last_sdiff_props {es : List (Set V)} {N : Hypergraph V}
    (h2 : 2 ≤ es.length) (hw : FormsLinearSimpleWalk N es) (hc0 : es[0].ncard = 2)
    (hcl : es[es.length - 1].ncard = 2) :
    (∃ a ∈ es[0], ∀ j (hj : j < es.length), 0 < j → a ∉ es[j]) ∧
      (∃ b ∈ es[es.length - 1], ∀ j (hj : j < es.length), j < es.length - 1 → b ∉ es[j]) := by
  have hfin0 : es[0].Finite := (hw.finite_nonempty _ (List.getElem_mem (by omega))).1
  have hfinl : es[es.length - 1].Finite :=
    (hw.finite_nonempty _ (List.getElem_mem (by omega))).1
  have hsub0 := ncard_sdiff_add_ncard_inter (t := es[1]) hfin0
  rw [hw.inter_ncard_eq_one 0 (by omega), hc0] at hsub0
  obtain ⟨a, ha0, ha1⟩ := (Set.ncard_pos hfin0.sdiff).mp
    (by omega : 0 < (es[0] \ es[1]).ncard)
  have hsubl := ncard_sdiff_add_ncard_inter (t := es[es.length - 2]) hfinl
  have hadjl : (es[es.length - 2] ∩ es[es.length - 1]).ncard = 1 := by
    have h := hw.inter_ncard_eq_one (es.length - 2) (by omega)
    simpa [show es.length - 2 + 1 = es.length - 1 by omega] using h
  rw [Set.inter_comm, hadjl, hcl] at hsubl
  obtain ⟨b, hbl, hbl2⟩ := (Set.ncard_pos hfinl.sdiff).mp
    (by omega : 0 < (es[es.length - 1] \ es[es.length - 2]).ncard)
  refine ⟨⟨a, ha0, fun j hj hj0 haj ↦ ?_⟩, ⟨b, hbl, fun j hj hjl hbj ↦ ?_⟩⟩
  · by_cases hj1 : j = 1
    · subst hj1; exact ha1 haj
    · exact Set.disjoint_left.mp (hw.disjoint_of_add_two_le 0 j (by omega) hj (by omega)) ha0 haj
  · by_cases hj2 : j = es.length - 2
    · subst hj2; exact hbl2 hbj
    · exact Set.disjoint_left.mp
        (hw.disjoint_of_add_two_le j (es.length - 1) hj (by omega) (by omega)) hbj hbl

private lemma enforcerWinsSecondLast_of_isNunchaku_aux : ∀ ℓ : ℕ, ∀ {N : Hypergraph V},
    (∃ (es : List (Set V)) (_ : es.length = ℓ) (_ : 2 ≤ es.length),
      FormsLinearSimpleWalk N es ∧ es[0].ncard = 2 ∧ es[es.length - 1].ncard = 2 ∧
      ∀ i (hi : i < es.length), 0 < i → i < es.length - 1 → es[i].ncard = 3) →
    EnforcerWinsSecondLast N := by
  classical
  intro ℓ; induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    rintro N ⟨es, rfl, h2, hw, hc0, hcl, hmid⟩
    have hN : IsNunchaku N := (isNunchaku_def N).mpr ⟨es, h2, hw, hc0, hcl, hmid⟩
    have hoN := hN.isOdd
    rw [es_odd_iff' hoN]
    refine .avoStep hoN.nonempty_vertexSet fun x hx ↦ ?_
    have hcon_even := (isEven_contractVertex_iff hoN.finite hx).mpr hoN
    rw [← es_even_iff' hcon_even]
    have he_mem : ∀ i (hi : i < es.length), es[i] ∈ E(N) := fun i hi ↦ by
      rw [hw.edgeSet_eq]; exact List.getElem_mem hi
    have one_edge_win : ∀ (e : Set V), e ∈ E(N) → x ∈ e → e.Finite → e.ncard = 2 →
        EnforcerWinsSecondLast (contractVertex N x) := fun e he hxe hef he2 ↦ by
      have hdiff1 : (e \ {x}).ncard = 1 := by
        have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxe) hef
        rw [Set.ncard_singleton, he2] at hadd; omega
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdiff1
      exact prop_one_edge_enforcerWinsSecondLast (finite_vertexSet_contractVertex hoN.finite x)
        (mem_contractVertex_edgeSet_iff.mpr ⟨e, he, hz⟩)
    by_cases hx0 : x ∈ es[0]
    · exact one_edge_win es[0] (he_mem 0 (by omega)) hx0
        (hw.finite_nonempty _ (List.getElem_mem (by omega))).1 hc0
    by_cases hxl : x ∈ es[es.length - 1]
    · exact one_edge_win es[es.length - 1] (he_mem (es.length - 1) (by omega)) hxl
        (hw.finite_nonempty _ (List.getElem_mem (by omega))).1 hcl
    have hex_i : ∃ k, ∃ _ : k < es.length, x ∈ es[k] := by
      obtain ⟨e, he, hxe⟩ := Set.mem_sUnion.mp (hw.vertexSet_eq ▸ hx)
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from he)
      exact ⟨k, hk, hxe⟩
    let i₁ := Nat.find hex_i
    have hi₁ : i₁ < es.length := (Nat.find_spec hex_i).1
    have hxi₁ : x ∈ es[i₁] := (Nat.find_spec hex_i).2
    have hmin_i : ∀ j (hj : j < i₁), x ∉ es[j]'(Nat.lt_trans hj hi₁) := fun j hj hxj ↦ by
      have hle : i₁ ≤ j := Nat.find_min' hex_i ⟨Nat.lt_trans hj hi₁, hxj⟩
      omega
    have hi₁_pos : 0 < i₁ := Nat.pos_of_ne_zero fun h0 ↦
      hx0 (by simp only [h0] at hxi₁; exact hxi₁)
    have hi₁_lt : i₁ < es.length - 1 := by
      by_contra hge; have heq : i₁ = es.length - 1 := by omega
      exact hxl (by simp only [heq] at hxi₁; exact hxi₁)
    have hi₁_fin : es[i₁].Finite := (hw.finite_nonempty _ (List.getElem_mem hi₁)).1
    have hi₁_card : es[i₁].ncard = 3 := hmid i₁ hi₁ hi₁_pos hi₁_lt
    have hi₁_sdiff2 : (es[i₁] \ {x}).ncard = 2 := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxi₁) hi₁_fin
      rw [Set.ncard_singleton, hi₁_card] at hadd; omega
    obtain ⟨_, b, hbl, hb_only⟩ := walkHypergraph_last_sdiff_props h2 hw hc0 hcl
    have hbi₁ : b ∉ es[i₁] := hb_only i₁ hi₁ hi₁_lt
    have hbx : b ≠ x := fun h ↦ hbi₁ (h ▸ hxi₁)
    have hbV : b ∈ V(N) := N.mem_vertexSet_of_mem_edgeSet (he_mem (es.length - 1) (by omega)) hbl
    have hb_con : b ∈ V(contractVertex N x) := contractVertex_vertexSet N x ▸ ⟨hbV, hbx⟩
    let K := deleteVertex (contractVertex N x) b
    have hK_odd : IsOdd K := (isOdd_deleteVertex_iff
      (finite_vertexSet_contractVertex hoN.finite x) hb_con).mpr hcon_even
    rw [es_even_iff' hcon_even]
    refine .enfStep b hb_con ?_
    rw [← es_odd_iff' hK_odd]
    let es_left := es.take i₁
    let es₁ := es_left ++ [es[i₁] \ {x}]
    let N₁ := walkHypergraph es₁
    have hleft_len : es_left.length = i₁ := List.length_take_of_le (by omega)
    have hes₁_len : es₁.length = i₁ + 1 := by simp [es₁, hleft_len]
    have hleft_walk := formsLinearSimpleWalk_take hw hi₁_pos (by omega : i₁ ≤ es.length)
    have hright_walk : FormsLinearSimpleWalk (walkHypergraph [es[i₁] \ {x}]) [es[i₁] \ {x}] := by
      refine formsLinearSimpleWalk_mk (by simp) (by simp) (fun f hf ↦ ?_)
        (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _)
        (fun _ hi ↦ by simp at hi) (fun _ _ _ hj hij ↦ by simp at hj; omega)
      rw [List.mem_singleton.mp hf]
      exact ⟨hi₁_fin.sdiff, (Set.ncard_pos hi₁_fin.sdiff).mp (by omega)⟩
    have hN₁_walk : FormsLinearSimpleWalk N₁ es₁ := by
      have hlast_eq : es_left[es_left.length - 1]'(by omega) = es[i₁ - 1] := by
        rw [List.getElem_take]; congr 1; omega
      have hx_prev : x ∉ es[i₁ - 1] := hmin_i (i₁ - 1) (by omega)
      have hint_eq : es[i₁ - 1] ∩ (es[i₁] \ {x}) = es[i₁ - 1] ∩ es[i₁] := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun hzx ↦ hx_prev (hzx ▸ h1)⟩⟩
      have hadj_prev : (es[i₁ - 1] ∩ es[i₁]).ncard = 1 := by
        have h := hw.inter_ncard_eq_one (i₁ - 1) (by omega)
        simpa [show i₁ - 1 + 1 = i₁ by omega] using h
      refine formsLinearSimpleWalk_append hleft_walk hright_walk
        (walkHypergraph_vertexSet es₁) (walkHypergraph_edgeSet es₁) ?_ ?_ ?_
      · rw [hlast_eq, List.getElem_singleton]
        intro heq
        have hsub : es[i₁ - 1] ∩ es[i₁] = es[i₁] \ {x} := by rw [← hint_eq, heq, Set.inter_self]
        rw [hsub, hi₁_sdiff2] at hadj_prev; omega
      · rw [hlast_eq, List.getElem_singleton, hint_eq]; exact hadj_prev
      · intro p q hp hq hpq
        simp only [List.length_singleton] at hq
        obtain rfl : q = 0 := by omega
        rw [List.getElem_take, List.getElem_singleton]
        have hp_lt : p < i₁ - 1 := by omega
        exact (hw.disjoint_of_add_two_le p i₁ (by omega) hi₁ (by omega)).mono_right
          Set.sdiff_subset
    have hN₁_nun : EnforcerWinsSecondLast N₁ := by
      refine ih es₁.length (by omega) ⟨es₁, rfl, by omega, hN₁_walk, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega), List.getElem_take]; exact hc0
      · rw [List.getElem_append_right (by omega)]
        simp only [hes₁_len, hleft_len, Nat.add_sub_cancel, Nat.sub_self, List.getElem_singleton]
        exact hi₁_sdiff2
      · intro j hj hj0 hjl
        rw [List.getElem_append_left (by omega), List.getElem_take]
        exact hmid j (by omega) hj0 (by omega)
    have hN₁_sub : N₁.IsSubhypergraph K := by
      have hEsub : E(N₁) ⊆ E(K) := by
        intro f hf
        rw [walkHypergraph_edgeSet] at hf
        rcases List.mem_append.mp hf with hf_l | hf_r
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf_l
          rw [List.getElem_take]
          have hj_lt : j < i₁ := hleft_len ▸ hj
          have hxj : x ∉ es[j]'(by omega) := hmin_i j hj_lt
          have hbj : b ∉ es[j]'(by omega) := hb_only j (by omega) (by omega)
          exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
            ⟨es[j], he_mem j (by omega), by
              ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, fun hzx ↦ hxj (hzx ▸ h1)⟩⟩⟩, hbj⟩
        · rw [List.mem_singleton.mp hf_r]
          exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
            ⟨es[i₁], he_mem i₁ hi₁, rfl⟩, fun h ↦ hbi₁ h.1⟩
      refine ⟨fun v hv ↦ ?_, hEsub⟩
      rw [walkHypergraph_vertexSet] at hv
      obtain ⟨f, hf, hvf⟩ := Set.mem_sUnion.mp hv
      exact K.mem_vertexSet_of_mem_edgeSet (hEsub (by rw [walkHypergraph_edgeSet]; exact hf)) hvf
    exact prop_monotonicity_enforcerWinsSecondLast hN₁_sub hK_odd.finite hN₁_nun

/-- On any nunchaku, Enforcer wins as second-to-last player. -/
theorem enforcerWinsSecondLast_of_isNunchaku {N : Hypergraph V} (hN : IsNunchaku N) :
    EnforcerWinsSecondLast N := by
  rcases (isNunchaku_def N).mp hN with ⟨es, h2, hw, hc0, hcl, hmid⟩
  exact enforcerWinsSecondLast_of_isNunchaku_aux es.length ⟨es, rfl, h2, hw, hc0, hcl, hmid⟩

/-- On any nunchaku, Avoider wins as second-to-last player. -/
theorem avoiderWinsSecondLast_of_isNunchaku {N : Hypergraph V} (hN : IsNunchaku N) :
    AvoiderWinsSecondLast N := by
  rcases (isNunchaku_def N).mp hN with ⟨es, h2, hw, hc0, hcl, hmid⟩
  obtain ⟨⟨y, hy0, hy_only⟩, _⟩ := walkHypergraph_last_sdiff_props h2 hw hc0 hcl
  have he_mem : ∀ i (hi : i < es.length), es[i] ∈ E(N) := fun i hi ↦ by
    rw [hw.edgeSet_eq]; exact List.getElem_mem hi
  have hyN : y ∈ V(N) := N.mem_vertexSet_of_mem_edgeSet (he_mem 0 (by omega)) hy0
  let N' := deleteVertex N y
  let m := es.length - 1
  let π : Fin m → Set V := fun k ↦
    let j := k.1 + 1
    if h : j + 1 < es.length then es[j] \ es[j + 1] else es[j]
  have hN'_pair : IsPairing N' (Set.range π) := by
    refine (isPairing_def N' (Set.range π)).mpr ⟨?_, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      dsimp only [π]
      have hj_pos : 0 < k.1 + 1 := by omega
      have hj_lt : k.1 + 1 < es.length := by omega
      have hejN' : es[k.1 + 1] ∈ E(N') := mem_deleteVertex_edgeSet_iff.mpr
        ⟨he_mem (k.1 + 1) hj_lt, hy_only (k.1 + 1) hj_lt hj_pos⟩
      have hfin_j : es[k.1 + 1].Finite := (hw.finite_nonempty _ (List.getElem_mem hj_lt)).1
      split_ifs with hlt
      · have h3 : es[k.1 + 1].ncard = 3 := hmid (k.1 + 1) hj_lt hj_pos (by omega)
        have hadd := ncard_sdiff_add_ncard_inter (t := es[k.1 + 1 + 1]) hfin_j
        rw [hw.inter_ncard_eq_one (k.1 + 1) hlt, h3] at hadd
        exact ⟨Set.sdiff_subset.trans (N'.subset_vertexSet_of_mem_edgeSet hejN'), by omega⟩
      · have hjl : k.1 + 1 = es.length - 1 := by omega
        exact ⟨N'.subset_vertexSet_of_mem_edgeSet hejN', by simp only [hjl]; exact hcl⟩
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg π h)
      have disj_lt : ∀ a b : Fin m, a.1 < b.1 → Disjoint (π a) (π b) := fun a b hab ↦ by
        have hb_sub : π b ⊆ es[b.1 + 1] := by
          dsimp only [π]; split_ifs <;> [exact Set.sdiff_subset; exact Subset.rfl]
        by_cases h1 : b.1 = a.1 + 1
        · have ha_lt : (a.1 + 1) + 1 < es.length := by omega
          have ha_eq : π a = es[a.1 + 1] \ es[a.1 + 1 + 1] := by
            dsimp only [π]; simp only [ha_lt, ↓reduceDIte]
          have hb_eq : es[b.1 + 1] = es[a.1 + 1 + 1] := by congr 1; omega
          rw [ha_eq]
          exact disjoint_sdiff_self_left.mono_right (hb_eq ▸ hb_sub)
        · have ha_sub : π a ⊆ es[a.1 + 1] := by
            dsimp only [π]; split_ifs <;> [exact Set.sdiff_subset; exact Subset.rfl]
          exact (hw.disjoint_of_add_two_le (a.1 + 1) (b.1 + 1)
            (by omega) (by omega) (by omega)).mono ha_sub hb_sub
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne) with hlt | hgt
      · exact disj_lt k₁ k₂ hlt
      · exact (disj_lt k₂ k₁ hgt).symm
    · intro e he
      obtain ⟨heN, hye⟩ := mem_deleteVertex_edgeSet_iff.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
        (show e ∈ es from by rw [hw.edgeSet_eq] at heN; exact heN)
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hye (h0 ▸ hy0)
      let k : Fin m := ⟨j - 1, by omega⟩
      have hk_sub : π k ⊆ es[j] := by
        have hjk : k.1 + 1 = j := by dsimp only [k]; omega
        dsimp only [π]; simp only [hjk]; split_ifs <;> [exact Set.sdiff_subset; exact Subset.rfl]
      exact ⟨π k, ⟨k, rfl⟩, hk_sub⟩
  have hN'_win : AvoiderWinsLast N' := outcome_eq_avoider_iff.mp
    (prop_pairing (finite_vertexSet_deleteVertex hN.isOdd.finite y) hN'_pair)
  exact prop_lastmove_avoider ⟨y, hyN, hN'_win⟩

/-- Every nunchaku has outcome `.secondLast` (`\mathcal{SL}`). -/
theorem outcome_isNunchaku {N : Hypergraph V} (hN : IsNunchaku N) : outcome N = .secondLast :=
  (outcome_eq_secondLast_iff hN.isOdd.finite).mpr
    ⟨avoiderWinsSecondLast_of_isNunchaku hN, enforcerWinsSecondLast_of_isNunchaku hN⟩

/-- Proposition `\ref{prop:outcome_rank3}`: nunchakus have outcome `\mathcal{SL}`, whereas
hypergraph cycles and the prism have outcome `\mathcal{A}`. -/
theorem prop_outcome_rank3 (H : Hypergraph V) :
    (IsNunchaku H → outcome H = .secondLast) ∧
      (IsHypergraphCycle H → outcome H = .avoider) ∧
      (IsPrism H → outcome H = .avoider) :=
  ⟨outcome_isNunchaku, outcome_isHypergraphCycle, outcome_isPrism⟩

end ElementaryRankThreeOutcomes

section OddCaseTwoEdge

variable {V : Type*}

private lemma walk_getVert_props' {H : Hypergraph V} {u v : V} (w : H.Walk u v) :
    w.getVert w.length = v ∧
      (∀ k (hk : k < w.length),
        w.getVert k ∈ w.edges[k]'(w.length_edges.symm ▸ hk) ∧
          w.getVert (k + 1) ∈ w.edges[k]'(w.length_edges.symm ▸ hk)) ∧
      (∀ k, k ≤ w.length →
        H.dist u (w.getVert k) ≤ k ∧ H.dist (w.getVert k) v ≤ w.length - k) := by
  induction w with
  | nil hu => simp [Hypergraph.dist_self]
  | @cons u x v e he hux hxe _ p ih =>
    refine ⟨by simpa using ih.1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · cases k with
      | zero => simp [hux, hxe]
      | succ k => simpa using ih.2.1 k (by simpa using hk)
    · cases k with
      | zero => exact ⟨by simp [Hypergraph.dist_self], Hypergraph.dist_le_walk_length _⟩
      | succ k =>
        have hk' : k ≤ p.length := by simpa using hk
        obtain ⟨hd1, hd2⟩ := ih.2.2 k hk'
        have hr_ux : H.VertReachable u x := Hypergraph.VertReachable.of_mem_edgeSet he hux hxe
        have hd_ux : H.dist u x ≤ 1 :=
          (Hypergraph.dist_le_walk_length (Hypergraph.Walk.single e he hux hxe ‹_›)).trans_eq
            (Hypergraph.Walk.length_single e he hux hxe ‹_›)
        have hr_xk := (p.take k hk').vertReachable
        have htri := (Hypergraph.dist_triangle_of_vertReachable hr_ux hr_xk).trans
          (Nat.add_le_add hd_ux hd1)
        refine ⟨?_, by simpa using hd2⟩
        simpa [Nat.add_comm] using htri

private lemma dist_le_one_of_mem_edge' {H : Hypergraph V} {e : Set V} (he : e ∈ E(H))
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) : H.VertReachable u v ∧ H.dist u v ≤ 1 := by
  refine ⟨Hypergraph.VertReachable.of_mem_edgeSet he hu hv, ?_⟩
  by_cases huv : u = v; · subst huv; simp [Hypergraph.dist_self]
  · exact (Hypergraph.dist_eq_one_iff.mpr ⟨huv, e, he, hu, hv⟩).le

/-- Proposition `\ref{prop:3unif_A_odd}`: Enforcer wins as second-to-last player on any odd
connected linear hypergraph of rank `3` containing a `2`-edge. -/
theorem prop_3unif_A_odd {H : Hypergraph V} (ho : IsOdd H) (hc : H.IsConnected)
    (hlin : H.IsLinear) (hb : H.IsBounded 3) (h2 : ∃ e ∈ E(H), e.ncard = 2) :
    EnforcerWinsSecondLast H := by
  classical
  rw [es_odd_iff' ho]
  refine .avoStep ho.nonempty_vertexSet fun x hx ↦ ?_
  have hVx := finite_vertexSet_contractVertex ho.finite x
  have hcon_even := (isEven_contractVertex_iff ho.finite hx).mpr ho
  by_cases h0 : ∅ ∈ E(H)
  · exact enforcerWins_of_empty_mem hVx
      (mem_contractVertex_edgeSet_iff.mpr ⟨∅, h0, Set.empty_sdiff _⟩) true
  by_cases h1 : ∃ z : V, {z} ∈ E(H)
  · obtain ⟨z, hz⟩ := h1
    by_cases hzx : z = x
    · subst hzx
      exact enforcerWins_of_empty_mem hVx
        (mem_contractVertex_edgeSet_iff.mpr ⟨{z}, hz, Set.sdiff_self⟩) true
    · have hz' : {z} ∈ E(contractVertex H x) := mem_contractVertex_edgeSet_iff.mpr
        ⟨{z}, hz, by
          ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, fun hwx ↦ hzx (h1 ▸ hwx)⟩⟩⟩
      exact (es_even_iff' hcon_even).mp (prop_one_edge_enforcerWinsSecondLast hVx hz')
  by_cases h2x : ∃ f ∈ E(H), f.ncard = 2 ∧ x ∈ f
  · obtain ⟨f, hf, hf2, hxf⟩ := h2x
    have hdiff1 : (f \ {x}).ncard = 1 := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxf)
        (hb.finite_of_mem hf)
      rw [Set.ncard_singleton, hf2] at hadd; omega
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hdiff1
    exact (es_even_iff' hcon_even).mp (prop_one_edge_enforcerWinsSecondLast hVx
      (mem_contractVertex_edgeSet_iff.mpr ⟨f, hf, hw⟩))
  have hcard_ge2 : ∀ e ∈ E(H), 2 ≤ e.ncard := fun e he ↦ by
    have hfin := hb.finite_of_mem he
    have hne0 : e.ncard ≠ 0 := fun hc0 ↦ h0 (((Set.ncard_eq_zero hfin).mp hc0) ▸ he)
    have hne1 : e.ncard ≠ 1 := fun hc1 ↦ by
      obtain ⟨z, rfl⟩ := Set.ncard_eq_one.mp hc1; exact h1 ⟨z, he⟩
    omega
  let S₂ : Set V := {w : V | ∃ f ∈ E(H), f.ncard = 2 ∧ w ∈ f}
  have hS₂_sub : S₂ ⊆ V(H) := fun _ ⟨_, hf, _, hwf⟩ ↦ H.mem_vertexSet_of_mem_edgeSet hf hwf
  have hS₂_fin : S₂.Finite := ho.finite.subset hS₂_sub
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨e₀, he₀, he₀2⟩ := h2
    obtain ⟨w, hw⟩ := (Set.ncard_pos (hb.finite_of_mem he₀)).mp (by omega : 0 < e₀.ncard)
    exact ⟨w, e₀, he₀, he₀2, hw⟩
  obtain ⟨z, hz_fin, hz_min⟩ := hS₂_fin.toFinset.exists_min_image (H.dist x)
    ⟨hS₂_ne.choose, hS₂_fin.mem_toFinset.mpr hS₂_ne.choose_spec⟩
  have hzS₂ : z ∈ S₂ := hS₂_fin.mem_toFinset.mp hz_fin
  have hzV : z ∈ V(H) := hS₂_sub hzS₂
  obtain ⟨f₀, hf₀, hf₀2, hzf₀⟩ := hzS₂
  have hxf₀ : x ∉ f₀ := fun hxf ↦ h2x ⟨f₀, hf₀, hf₀2, hxf⟩
  have hxz : x ≠ z := fun h ↦ hxf₀ (h ▸ hzf₀)
  obtain ⟨p, hp, hlen⟩ := hc.exists_isPath_length_eq_dist hx hzV
  obtain ⟨hend, hmem, hdist⟩ := walk_getVert_props' p
  let es := p.edges
  have hes_len : es.length = p.length := p.length_edges
  have hpos : 0 < es.length := hes_len ▸ p.length_pos_of_ne hxz
  have heH : ∀ e ∈ es, e ∈ E(H) := fun e he ↦ p.mem_edgeSet_of_mem_edges he
  have hmin_S₂ : ∀ w ∈ S₂, es.length ≤ H.dist x w := fun w hw ↦ by
    rw [hes_len, hlen]; exact hz_min w (hS₂_fin.mem_toFinset.mpr hw)
  have he3 : ∀ e ∈ es, e.ncard = 3 := fun e he ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have heE := heH _ (List.getElem_mem hk)
    have hle3 := hb.ncard_le heE
    have hge2 := hcard_ge2 _ heE
    by_contra hne3
    have hc2 : es[k].ncard = 2 := by omega
    have hk_S₂ : p.getVert k ∈ S₂ := ⟨es[k], heE, hc2, (hmem k (hes_len ▸ hk)).1⟩
    have h1 := hmin_S₂ (p.getVert k) hk_S₂
    have h2' := (hdist k (by omega)).1
    omega
  have hwalk_es : FormsLinearSimpleWalk (walkHypergraph es) es := by
    refine formsLinearSimpleWalk_mk (List.length_pos_iff.mp hpos) hp.2
      (fun e he ↦ ⟨hb.finite_of_mem (heH e he),
        (Set.ncard_pos (hb.finite_of_mem (heH e he))).mp (by rw [he3 e he]; decide)⟩)
      (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _)
      (fun i hi ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · have hi' : i + 1 < p.length := hes_len ▸ hi
      have hx_in : p.getVert (i + 1) ∈ es[i] ∩ es[i + 1] :=
        ⟨(hmem i (by omega)).2, (hmem (i + 1) hi').1⟩
      have hne_e : es[i] ≠ es[i + 1] := fun h ↦
        (by omega : i ≠ i + 1) ((List.Nodup.getElem_inj_iff hp.2).mp h)
      have heq : es[i] ∩ es[i + 1] = {p.getVert (i + 1)} := Set.eq_singleton_iff_unique_mem.mpr
        ⟨hx_in, fun y hy ↦ hlin.inter_subsingleton (heH _ (List.getElem_mem (by omega)))
          (heH _ (List.getElem_mem hi)) hne_e hy hx_in⟩
      rw [heq, Set.ncard_singleton]
    · rw [Set.disjoint_left]; intro w hwi hwj
      have hd1 := (dist_le_one_of_mem_edge' (heH _ (List.getElem_mem hi))
        (hmem i (hes_len ▸ hi)).1 hwi).2
      have hd2 := (dist_le_one_of_mem_edge' (heH _ (List.getElem_mem hj)) hwj
        (hmem j (hes_len ▸ hj)).2).2
      have hwV := H.mem_vertexSet_of_mem_edgeSet (heH _ (List.getElem_mem hi)) hwi
      have htri1 := hc.dist_triangle hx (p.getVert_mem_vertexSet i) hwV
      have htri2 := hc.dist_triangle hx hwV (p.getVert_mem_vertexSet (j + 1))
      have htri3 := hc.dist_triangle hx (p.getVert_mem_vertexSet (j + 1)) hzV
      have hdi := (hdist i (by omega)).1
      have hdj := (hdist (j + 1) (by omega)).2
      omega
  have hx0 : x ∈ es[0] := by simpa using (hmem 0 (hes_len ▸ hpos)).1
  have hx_only : ∀ i (hi : i < es.length), x ∈ es[i] → i = 0 := fun i hi hai ↦ by
    by_contra hi0
    have hd1 := (dist_le_one_of_mem_edge' (heH _ (List.getElem_mem hi)) hai
      (hmem i (hes_len ▸ hi)).2).2
    have htri := hc.dist_triangle hx (p.getVert_mem_vertexSet (i + 1)) hzV
    have hdi := (hdist (i + 1) (by omega)).2
    omega
  have hzl : z ∈ es[es.length - 1] := by
    have hz_in := (hmem (p.length - 1) (by omega)).2
    rw [Nat.sub_add_cancel (hes_len ▸ hpos), hend] at hz_in
    have heq : p.edges[p.length - 1]'(p.length_edges ▸ Nat.sub_lt (hes_len ▸ hpos) Nat.one_pos) =
        es[es.length - 1] := by congr 1; simp [es, hes_len]
    exact heq ▸ hz_in
  have hdisj_f₀ : ∀ k (hk : k < es.length), k < es.length - 1 → Disjoint es[k] f₀ :=
    fun k hk hkl ↦ by
      rw [Set.disjoint_left]; intro w hwk hwf
      have hwS₂ : w ∈ S₂ := ⟨f₀, hf₀, hf₀2, hwf⟩
      have hadj : H.Adj (p.getVert k) w :=
        ⟨es[k], heH _ (List.getElem_mem hk), (hmem k (hes_len ▸ hk)).1, hwk⟩
      have hr_k := (p.take k (by omega)).vertReachable
      have hdw := H.dist_le_add_one_of_adj hr_k hadj
      have hd_min := hmin_S₂ w hwS₂
      have hdk := (hdist k (by omega)).1
      omega
  have hl_inter_f₀ : (es[es.length - 1] ∩ f₀).ncard = 1 := by
    have hne_f : es[es.length - 1] ≠ f₀ := fun heq ↦ by
      have h1 := he3 _ (List.getElem_mem (Nat.sub_lt hpos Nat.one_pos))
      rw [heq, hf₀2] at h1; omega
    have hsub := hlin.inter_subsingleton
      (heH _ (List.getElem_mem (Nat.sub_lt hpos Nat.one_pos))) hf₀ hne_f
    have heq : es[es.length - 1] ∩ f₀ = {z} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hzl, hzf₀⟩, fun y hy ↦ hsub hy ⟨hzl, hzf₀⟩⟩
    rw [heq, Set.ncard_singleton]
  let es_mid := (es[0] \ {x}) :: es.tail
  have hmid_len : es_mid.length = es.length := by
    simp only [es_mid, List.length_cons, List.length_tail]; omega
  have hmid_get0 : es_mid[0]'(hmid_len ▸ hpos) = es[0] \ {x} := rfl
  have hmid_get_succ : ∀ k (hk : k + 1 < es.length),
      es_mid[k + 1]'(hmid_len ▸ hk) = es[k + 1] := fun k hk ↦ by
    simp only [es_mid, List.getElem_cons_succ, List.getElem_tail]
  have hmid_get_sub : ∀ k (hk : k < es_mid.length), es_mid[k] ⊆ es[k]'(hmid_len ▸ hk) := by
    intro k hk; cases k with
    | zero => exact Set.sdiff_subset
    | succ k => rw [hmid_get_succ k (hmid_len ▸ hk)]
  have h0_sdiff_fin : (es[0] \ {x}).Finite :=
    (hb.finite_of_mem (heH _ (List.getElem_mem hpos))).sdiff
  have h0_sdiff2 : (es[0] \ {x}).ncard = 2 := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx0)
      (hb.finite_of_mem (heH _ (List.getElem_mem hpos)))
    rw [Set.ncard_singleton, he3 _ (List.getElem_mem hpos)] at hadd; omega
  have hmid_walk : FormsLinearSimpleWalk (walkHypergraph es_mid) es_mid := by
    have hnd_mid : es_mid.Nodup := by
      refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, (List.Nodup.sublist (List.tail_sublist es) hp.2)⟩
      have h1 := he3 _ (List.mem_of_mem_tail hmem)
      rw [h0_sdiff2] at h1; omega
    refine formsLinearSimpleWalk_mk (by simp [es_mid]) hnd_mid (fun e he ↦ ?_)
      (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _)
      (fun i hi ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · rcases List.mem_cons.mp he with rfl | ht
      · exact ⟨h0_sdiff_fin, (Set.ncard_pos h0_sdiff_fin).mp (by omega)⟩
      · have he' := List.mem_of_mem_tail ht
        exact ⟨hb.finite_of_mem (heH e he'),
          (Set.ncard_pos (hb.finite_of_mem (heH e he'))).mp (by rw [he3 e he']; decide)⟩
    · have hi' : i + 1 < es.length := hmid_len ▸ hi
      rw [hmid_get_succ i hi']
      cases i with
      | zero =>
        rw [hmid_get0]
        have hx1 : x ∉ es[1] := fun h ↦ absurd (hx_only 1 hi' h) (by omega)
        have heq : (es[0] \ {x}) ∩ es[1] = es[0] ∩ es[1] := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hwx ↦ hx1 (hwx ▸ h2)⟩, h2⟩⟩
        rw [heq]; exact hwalk_es.inter_ncard_eq_one 0 hi'
      | succ i =>
        rw [hmid_get_succ i (by omega)]
        exact hwalk_es.inter_ncard_eq_one (i + 1) hi'
    · exact (hwalk_es.disjoint_of_add_two_le i j (hmid_len ▸ hi) (hmid_len ▸ hj) hij).mono
        (hmid_get_sub i hi) (hmid_get_sub j hj)
  have hf₀_walk : FormsLinearSimpleWalk (walkHypergraph [f₀]) [f₀] :=
    formsLinearSimpleWalk_mk (by simp) (by simp) (fun f hf ↦ List.mem_singleton.mp hf ▸
      ⟨hb.finite_of_mem hf₀, (Set.ncard_pos (hb.finite_of_mem hf₀)).mp (by rw [hf₀2]; decide)⟩)
      (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _)
      (fun _ hi ↦ by simp at hi) (fun _ _ _ hj hij ↦ by simp at hj; omega)
  let es' := es_mid ++ [f₀]
  let N := walkHypergraph es'
  have hN_walk : FormsLinearSimpleWalk N es' := by
    have hlast_card : es_mid[es_mid.length - 1]'(by omega) =
        if es.length = 1 then es[0] \ {x} else es[es.length - 1] := by
      by_cases h1l : es.length = 1
      · simp only [h1l, ↓reduceIte]; convert hmid_get0 using 2; omega
      · simp only [h1l, ↓reduceIte]
        have hlt : es.length - 1 - 1 + 1 < es.length := by omega
        convert hmid_get_succ (es.length - 2) (by omega) using 2 <;> omega
    have hne_last : es_mid[es_mid.length - 1]'(by omega) ≠ f₀ := fun heq ↦ by
      by_cases h1l : es.length = 1
      · simp only [h1l, ↓reduceIte] at hlast_card
        have hsub : f₀ ⊆ es[0] := by rw [← heq, hlast_card]; exact Set.sdiff_subset
        have hne_e : es[0] ≠ f₀ := fun h ↦ by
          have := he3 _ (List.getElem_mem hpos); rw [h, hf₀2] at this; omega
        have hsub_int := hlin.inter_subsingleton (heH _ (List.getElem_mem hpos)) hf₀ hne_e
        have heq_int : es[0] ∩ f₀ = f₀ := Set.inter_eq_right.mpr hsub
        rw [heq_int] at hsub_int
        rcases hsub_int.eq_empty_or_singleton with hemp | ⟨_, hw⟩
        · simp [hemp] at hf₀2
        · simp [hw] at hf₀2
      · simp only [h1l, ↓reduceIte] at hlast_card
        have h1' := he3 _ (List.getElem_mem (Nat.sub_lt hpos Nat.one_pos))
        rw [← hlast_card, heq, hf₀2] at h1'; omega
    have hadj_last : (es_mid[es_mid.length - 1]'(by omega) ∩ f₀).ncard = 1 := by
      by_cases h1l : es.length = 1
      · simp only [h1l, ↓reduceIte] at hlast_card
        rw [hlast_card]
        have heq : (es[0] \ {x}) ∩ f₀ = es[0] ∩ f₀ := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hwx ↦ hxf₀ (hwx ▸ h2)⟩, h2⟩⟩
        rw [heq]; convert hl_inter_f₀ using 2; simp [h1l]
      · simp only [h1l, ↓reduceIte] at hlast_card; rw [hlast_card]; exact hl_inter_f₀
    refine formsLinearSimpleWalk_append hmid_walk hf₀_walk
      (walkHypergraph_vertexSet es') (walkHypergraph_edgeSet es')
      (by simpa using hne_last) (by simpa using hadj_last) fun p q hp hq hpq ↦ ?_
    simp only [List.length_singleton] at hq
    obtain rfl : q = 0 := by omega
    rw [List.getElem_singleton]
    exact (hdisj_f₀ p (hmid_len ▸ hp) (by omega)).mono_left (hmid_get_sub p hp)
  have hes'_len : es'.length = es.length + 1 := by simp [es', hmid_len]
  have hN_nun : IsNunchaku N := by
    refine (isNunchaku_def N).mpr ⟨es', by omega, hN_walk, ?_, ?_, fun i hi hi0 hil ↦ ?_⟩
    · rw [List.getElem_append_left (by omega)]; exact h0_sdiff2
    · rw [List.getElem_append_right (by omega)]
      simp only [hes'_len, hmid_len, Nat.add_sub_cancel, Nat.sub_self, List.getElem_singleton]
      exact hf₀2
    · rw [List.getElem_append_left (by omega)]
      have hi' : i < es.length := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi0)
      rw [hmid_get_succ k hi']; exact he3 _ (List.getElem_mem hi')
  have hN_sub : N.IsSubhypergraph (contractVertex H x) := by
    have hEsub : E(N) ⊆ E(contractVertex H x) := by
      intro f hf
      rw [walkHypergraph_edgeSet] at hf
      rcases List.mem_append.mp hf with hf_m | hf_f
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf_m
        cases k with
        | zero =>
          exact mem_contractVertex_edgeSet_iff.mpr ⟨es[0], heH _ (List.getElem_mem hpos), rfl⟩
        | succ k =>
          have hk' : k + 1 < es.length := hmid_len ▸ hk
          rw [hmid_get_succ k hk']
          have hxk : x ∉ es[k + 1] := fun h ↦ absurd (hx_only (k + 1) hk' h) (by omega)
          exact mem_contractVertex_edgeSet_iff.mpr ⟨es[k + 1], heH _ (List.getElem_mem hk'), by
            ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, fun hwx ↦ hxk (hwx ▸ h1)⟩⟩⟩
      · rw [List.mem_singleton.mp hf_f]
        exact mem_contractVertex_edgeSet_iff.mpr ⟨f₀, hf₀, by
          ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, fun hwx ↦ hxf₀ (hwx ▸ h1)⟩⟩⟩
    refine ⟨fun w hw ↦ ?_, hEsub⟩
    rw [walkHypergraph_vertexSet] at hw
    obtain ⟨f, hf, hwf⟩ := Set.mem_sUnion.mp hw
    exact (contractVertex H x).mem_vertexSet_of_mem_edgeSet
      (hEsub (by rw [walkHypergraph_edgeSet]; exact hf)) hwf
  have hN_win : EnforcerWinsSecondLast N :=
    ((outcome_eq_secondLast_iff hN_nun.isOdd.finite).mp (outcome_isNunchaku hN_nun)).2
  exact (es_even_iff' hcon_even).mp (prop_monotonicity_enforcerWinsSecondLast hN_sub hVx hN_win)

/-- On any odd connected linear hypergraph of rank `3` containing a `2`-edge, Avoider loses as
last player. -/
theorem prop_3unif_A_odd_not_avoiderWinsLast {H : Hypergraph V} (ho : IsOdd H)
    (hc : H.IsConnected) (hlin : H.IsLinear) (hb : H.IsBounded 3)
    (h2 : ∃ e ∈ E(H), e.ncard = 2) : ¬ AvoiderWinsLast H :=
  fun hA ↦ (avoiderWinsLast_iff_not_enforcerWinsSecondLast ho.finite).mp hA
    (prop_3unif_A_odd ho hc hlin hb h2)

/-- On any odd connected linear hypergraph of rank `3` containing a `2`-edge,
`outcome H ≠ .avoider`. -/
theorem prop_3unif_A_odd_outcome_ne {H : Hypergraph V} (ho : IsOdd H) (hc : H.IsConnected)
    (hlin : H.IsLinear) (hb : H.IsBounded 3) (h2 : ∃ e ∈ E(H), e.ncard = 2) :
    outcome H ≠ .avoider := by
  rw [Ne, outcome_eq_avoider_iff]
  exact prop_3unif_A_odd_not_avoiderWinsLast ho hc hlin hb h2

end OddCaseTwoEdge

section OddCaseThreeUniform

variable {V : Type*}

/-- Corollary `\ref{coro:3unif_A_odd}` (reduced case): on an odd connected reduced linear
`3`-uniform hypergraph `H`, Avoider wins as last player if and only if `H` is an isolated
vertex. -/
theorem coro_3unif_A_odd_reduced {H : Hypergraph V} (ho : IsOdd H) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hu : H.IsUniform 3) :
    AvoiderWinsLast H ↔ IsIsolatedVertex H := by
  classical
  refine ⟨fun hA ↦ ?_, fun hiso ↦ ?_⟩
  · by_contra hni
    refine (avoiderWinsLast_iff_not_enforcerWinsSecondLast ho.finite).mp hA ?_
    rw [es_odd_iff' ho]
    refine .avoStep ho.nonempty_vertexSet fun x hx ↦ ?_
    obtain ⟨u, v, huv, huNC, hvNC⟩ := lem_NonCut1 ho.finite hc hred hlin hu hni
    obtain ⟨y, hyNC, hyx⟩ : ∃ y, IsNonCutVertex H y ∧ y ≠ x :=
      if hux : u = x then ⟨v, hvNC, fun h ↦ huv (hux.trans h.symm)⟩ else ⟨u, huNC, hux⟩
    obtain ⟨_, hyH, hc_y⟩ := (isNonCutVertex_def H y).mp hyNC
    have hy_con : y ∈ V(contractVertex H x) := contractVertex_vertexSet H x ▸ ⟨hyH, hyx⟩
    have hcon_even := (isEven_contractVertex_iff ho.finite hx).mpr ho
    have hdel_odd : IsOdd (deleteVertex (contractVertex H x) y) :=
      (isOdd_deleteVertex_iff (finite_vertexSet_contractVertex ho.finite x) hy_con).mpr hcon_even
    refine .enfStep y hy_con (.avoStep hdel_odd.nonempty_vertexSet fun z hz ↦ ?_)
    let H' := deleteVertex (contractVertex H x) y
    let K := contractVertex H' z
    have hKV := finite_vertexSet_contractVertex hdel_odd.finite z
    have hK_even : IsEven K := (isEven_contractVertex_iff hdel_odd.finite hz).mpr hdel_odd
    rw [← es_even_iff' hK_even]
    have hH'_eq : H' = contractVertex (deleteVertex H y) x :=
      contractVertex_deleteVertex_comm H hyx.symm
    have hz' : z ∈ V(contractVertex (deleteVertex H y) x) := hH'_eq ▸ hz
    rw [contractVertex_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff] at hz'
    obtain ⟨hz_del, hzx⟩ := hz'
    have hx_del : x ∈ V(deleteVertex H y) := deleteVertex_vertexSet H y ▸ ⟨hx, hyx.symm⟩
    obtain ⟨P, es, hPsub, hrep, -⟩ := exists_shortest_abChain hc_y
      (deleteVertex_isLinear hlin y) (deleteVertex_isUniform hu y) hx_del hz_del (Ne.symm hzx)
    rcases (representsABChain_def P x z es).mp hrep with
      ⟨hpos, _, hw, h3, hx0, hx_only, hzl, hz_only⟩
    have heH' : ∀ i (hi : i < es.length), es[i] ∈ E(deleteVertex H y) := fun i hi ↦
      hPsub.2 (by rw [hw.edgeSet_eq]; exact List.getElem_mem hi)
    have hfin_es : ∀ i (hi : i < es.length), es[i].Finite := fun i hi ↦
      (hw.finite_nonempty _ (List.getElem_mem hi)).1
    have hK_from_H' : ∀ {f : Set V}, f ∈ E(deleteVertex H y) → (f \ {x}) \ {z} ∈ E(K) :=
      fun {f} hf ↦ mem_contractVertex_edgeSet_iff.mpr ⟨f \ {x},
        hH'_eq ▸ mem_contractVertex_edgeSet_iff.mpr ⟨f, hf, rfl⟩, rfl⟩
    by_cases h1 : es.length = 1
    · have hx0' : x ∈ es[0] := hx0
      have hz0' : z ∈ es[0] := by convert hzl using 2; omega
      have hdiff_x : (es[0] \ {x}).ncard = 2 := by
        have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx0')
          (hfin_es 0 hpos)
        rw [Set.ncard_singleton, h3 _ (List.getElem_mem hpos)] at hadd; omega
      have hdiff1 : ((es[0] \ {x}) \ {z}).ncard = 1 := by
        have hz_mem : z ∈ es[0] \ {x} := ⟨hz0', hzx⟩
        have hadd := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr hz_mem) (hfin_es 0 hpos).sdiff
        rw [Set.ncard_singleton, hdiff_x] at hadd; omega
      obtain ⟨w, hw_s⟩ := Set.ncard_eq_one.mp hdiff1
      exact prop_one_edge_enforcerWinsSecondLast hKV
        (hw_s ▸ hK_from_H' (heH' 0 hpos))
    · have h2 : 2 ≤ es.length := by omega
      let f : Fin es.length → Set V := fun i ↦
        if i.1 = 0 then es[0] \ {x} else if i.1 = es.length - 1 then es[i.1] \ {z} else es[i.1]
      let es' := List.ofFn f
      have hes'_len : es'.length = es.length := List.length_ofFn
      have hget : ∀ i (hi : i < es.length), es'[i]'(hes'_len ▸ hi) = f ⟨i, hi⟩ :=
        fun i hi ↦ by simp [es']
      have hsub_es : ∀ i (hi : i < es.length), f ⟨i, hi⟩ ⊆ es[i] := fun i hi ↦ by
        dsimp only [f]
        split_ifs with h0
        · simp only [h0]; exact Set.sdiff_subset
        · exact Set.sdiff_subset
        · exact Subset.rfl
      have hf_card : (f ⟨0, hpos⟩).ncard = 2 ∧
          (f ⟨es.length - 1, by omega⟩).ncard = 2 ∧
          ∀ i (hi : i < es.length), 0 < i → i < es.length - 1 → (f ⟨i, hi⟩).ncard = 3 := by
        refine ⟨?_, ?_, fun i hi hi0 hil ↦ ?_⟩
        · have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx0)
            (hfin_es 0 hpos)
          rw [Set.ncard_singleton, h3 _ (List.getElem_mem hpos)] at hadd
          dsimp only [f]; simp only [↓reduceIte]; omega
        · have hne0 : es.length - 1 ≠ 0 := by omega
          have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hzl)
            (hfin_es (es.length - 1) (by omega))
          rw [Set.ncard_singleton, h3 _ (List.getElem_mem (by omega))] at hadd
          dsimp only [f]; simp only [hne0, ↓reduceIte]; omega
        · have hne0 : i ≠ 0 := by omega
          have hnel : i ≠ es.length - 1 := by omega
          dsimp only [f]; simp only [hne0, hnel, ↓reduceIte]
          exact h3 _ (List.getElem_mem hi)
      have hf_fin_ne : ∀ i (hi : i < es.length), (f ⟨i, hi⟩).Finite ∧ (f ⟨i, hi⟩).Nonempty :=
        fun i hi ↦ by
          have hfin_f : (f ⟨i, hi⟩).Finite := (hfin_es i hi).subset (hsub_es i hi)
          have hpos_f : 0 < (f ⟨i, hi⟩).ncard := by
            by_cases hi0 : i = 0
            · subst hi0; rw [hf_card.1]; decide
            · by_cases hil : i = es.length - 1
              · subst hil; rw [hf_card.2.1]; decide
              · rw [hf_card.2.2 i hi (by omega) (by omega)]; decide
          exact ⟨hfin_f, (Set.ncard_pos hfin_f).mp hpos_f⟩
      have hf_card_ge2 : ∀ i (hi : i < es.length), 2 ≤ (f ⟨i, hi⟩).ncard := fun i hi ↦ by
        by_cases hi0 : i = 0
        · subst hi0; rw [hf_card.1]
        · by_cases hil : i = es.length - 1
          · subst hil; rw [hf_card.2.1]
          · rw [hf_card.2.2 i hi (by omega) (by omega)]; omega
      have hnd_es' : es'.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b heq
        dsimp only at heq
        by_contra hne
        have aux : ∀ i j (hi : i < es.length) (hj : j < es.length), i < j →
            f ⟨i, hi⟩ ≠ f ⟨j, hj⟩ := fun i j hi hj hij heq' ↦ by
          by_cases h1j : j = i + 1
          · subst h1j
            have hle := Set.ncard_le_ncard (Set.inter_subset_inter (hsub_es i hi)
              (hsub_es (i + 1) hj)) ((hfin_es i hi).inter_of_left _)
            rw [heq', Set.inter_self, hw.inter_ncard_eq_one i hj] at hle
            have := hf_card_ge2 (i + 1) hj; omega
          · obtain ⟨w, hw_mem⟩ := (hf_fin_ne i hi).2
            exact Set.disjoint_left.mp (hw.disjoint_of_add_two_le i j hi hj (by omega))
              (hsub_es i hi hw_mem) (hsub_es j hj (heq' ▸ hw_mem))
        have hab : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
        rw [hget a.1 (hes'_len ▸ a.2), hget b.1 (hes'_len ▸ b.2)] at heq
        rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
        · exact aux a.1 b.1 (hes'_len ▸ a.2) (hes'_len ▸ b.2) hlt heq
        · exact aux b.1 a.1 (hes'_len ▸ b.2) (hes'_len ▸ a.2) hgt heq.symm
      let N := walkHypergraph es'
      have hN_walk : FormsLinearSimpleWalk N es' := by
        refine formsLinearSimpleWalk_mk (List.ne_nil_of_length_pos (by omega))
          hnd_es' (fun e he ↦ ?_) (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _)
          (fun i hi ↦ ?_) (fun i j hi hj hij ↦ ?_)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
          rw [hget k (hes'_len ▸ hk)]; exact hf_fin_ne k (hes'_len ▸ hk)
        · have hi' : i + 1 < es.length := hes'_len ▸ hi
          rw [hget i (by omega), hget (i + 1) hi']
          obtain ⟨w, hw_int⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one i hi')
          have hwm := (Set.mem_inter_iff _ _ _).mp (hw_int ▸ Set.mem_singleton w)
          have hwx : w ≠ x := fun h ↦ by have := hx_only (i + 1) hi' (h ▸ hwm.2); omega
          have hwz : w ≠ z := fun h ↦ by have := hz_only i (by omega) (h ▸ hwm.1); omega
          have hw_f1 : w ∈ f ⟨i, by omega⟩ := by
            dsimp only [f]; split_ifs with h0
            · exact ⟨by simp only [← h0]; exact hwm.1, hwx⟩
            · exact ⟨hwm.1, hwz⟩
            · exact hwm.1
          have hw_f2 : w ∈ f ⟨i + 1, hi'⟩ := by
            have hne0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
            dsimp only [f]; simp only [hne0, ↓reduceIte]; split_ifs
            · exact ⟨hwm.2, hwz⟩
            · exact hwm.2
          have hint_eq : f ⟨i, by omega⟩ ∩ f ⟨i + 1, hi'⟩ = {w} :=
            Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hw_f1, hw_f2⟩, fun y hy ↦ by
              have hy' : y ∈ es[i] ∩ es[i + 1] :=
                ⟨hsub_es i (by omega) hy.1, hsub_es (i + 1) hi' hy.2⟩
              exact Set.mem_singleton_iff.mp (hw_int ▸ hy')⟩
          rw [hint_eq, Set.ncard_singleton]
        · rw [hget i (hes'_len ▸ hi), hget j (hes'_len ▸ hj)]
          exact (hw.disjoint_of_add_two_le i j (hes'_len ▸ hi) (hes'_len ▸ hj) hij).mono
            (hsub_es i (hes'_len ▸ hi)) (hsub_es j (hes'_len ▸ hj))
      have hN_nun : IsNunchaku N := by
        refine (isNunchaku_def N).mpr ⟨es', hes'_len ▸ h2, hN_walk, ?_, ?_, fun i hi hi0 hil ↦ ?_⟩
        · rw [hget 0 (by omega)]; exact hf_card.1
        · rw [hget (es'.length - 1) (by omega)]
          convert hf_card.2.1 using 2; simp [hes'_len]
        · rw [hget i (hes'_len ▸ hi)]; exact hf_card.2.2 i (hes'_len ▸ hi) hi0 (hes'_len ▸ hil)
      have hN_sub : N.IsSubhypergraph K := by
        have hEsub : E(N) ⊆ E(K) := by
          intro g hg
          rw [walkHypergraph_edgeSet] at hg
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
          have hi' : i < es.length := hes'_len ▸ hi
          rw [hget i hi']
          have hmem := hK_from_H' (heH' i hi')
          have heq : (es[i] \ {x}) \ {z} = f ⟨i, hi'⟩ := by
            dsimp only [f]; split_ifs with h0 hl
            · have hz0' : z ∉ es[0] := fun hz_0 ↦ by
                have := hz_only 0 hpos hz_0; omega
              simp only [h0]
              ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, fun hwz ↦ hz0' (hwz ▸ h1)⟩⟩
            · have hxi : x ∉ es[i] := fun hx_i ↦ by
                have := hx_only i hi' hx_i; omega
              ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hwx ↦ hxi (hwx ▸ h1)⟩, h2⟩⟩
            · have hxi : x ∉ es[i] := fun hx_i ↦ h0 (hx_only i hi' hx_i)
              have hzi : z ∉ es[i] := fun hz_i ↦ hl (hz_only i hi' hz_i)
              ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨fun ⟨⟨h1, _⟩, _⟩ ↦ h1,
                fun h1 ↦ ⟨⟨h1, fun hwx ↦ hxi (hwx ▸ h1)⟩, fun hwz ↦ hzi (hwz ▸ h1)⟩⟩
          exact heq ▸ hmem
        refine ⟨fun w hw ↦ ?_, hEsub⟩
        rw [walkHypergraph_vertexSet] at hw
        obtain ⟨g, hg, hwg⟩ := Set.mem_sUnion.mp hw
        exact K.mem_vertexSet_of_mem_edgeSet
          (hEsub (by rw [walkHypergraph_edgeSet]; exact hg)) hwg
      have hN_win : EnforcerWinsSecondLast N :=
        ((outcome_eq_secondLast_iff hN_nun.isOdd.finite).mp (outcome_isNunchaku hN_nun)).2
      exact prop_monotonicity_enforcerWinsSecondLast hN_sub hKV hN_win
  · obtain ⟨v, rfl⟩ := hiso.eq_trivialOn
    exact outcome_eq_avoider_iff.mp (outcome_trivialOn (Set.finite_singleton v))

/-- Outcome form of Corollary `\ref{coro:3unif_A_odd}` (reduced case): on an odd connected
reduced linear `3`-uniform hypergraph `H`, `outcome H = .avoider` iff `H` is an isolated
vertex. -/
theorem coro_3unif_A_odd_reduced_outcome {H : Hypergraph V} (ho : IsOdd H) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hu : H.IsUniform 3) :
    outcome H = .avoider ↔ IsIsolatedVertex H :=
  outcome_eq_avoider_iff.trans (coro_3unif_A_odd_reduced ho hc hred hlin hu)

/-- Corollary `\ref{coro:3unif_A_odd}`: on an odd connected linear `3`-uniform hypergraph `H`,
Avoider wins as last player if and only if `H` is a linear tree. -/
theorem coro_3unif_A_odd {H : Hypergraph V} (ho : IsOdd H) (hc : H.IsConnected)
    (hlin : H.IsLinear) (hu : H.IsUniform 3) :
    AvoiderWinsLast H ↔ IsLinearTree H := by
  have hR_win := coro_3unif_A_odd_reduced (reducedHypergraph_isOdd ho)
    (reducedHypergraph_isConnected ho.finite hc) (reducedHypergraph_isReduced ho.finite)
    (reducedHypergraph_isLinear ho.finite hlin) (reducedHypergraph_isUniform ho.finite hu)
  have h_eq : AvoiderWinsLast H ↔ AvoiderWinsLast (reducedHypergraph H) := by
    rw [← outcome_eq_avoider_iff, ← outcome_eq_avoider_iff,
      reducedHypergraph_outcome_eq ho.finite]
  exact h_eq.trans (hR_win.trans (obs_hypreduced ho.finite hu))

/-- Outcome form of Corollary `\ref{coro:3unif_A_odd}`: on an odd connected linear `3`-uniform
hypergraph `H`, `outcome H = .avoider` iff `H` is a linear tree. -/
theorem coro_3unif_A_odd_outcome {H : Hypergraph V} (ho : IsOdd H) (hc : H.IsConnected)
    (hlin : H.IsLinear) (hu : H.IsUniform 3) :
    outcome H = .avoider ↔ IsLinearTree H :=
  outcome_eq_avoider_iff.trans (coro_3unif_A_odd ho hc hlin hu)

end OddCaseThreeUniform

end Papers.arxiv_2503_21672
