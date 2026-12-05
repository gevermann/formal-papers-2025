module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S,
   "Erd\H{o}s Conjecture and AR-Labeling", arXiv:2502.19182 (v1), https://arxiv.org/abs/2502.19182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19182.Defs
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# General $AR$-Index Bounds, Stars, Induced Embeddings, and Degree-3 Criterion

Formalizes Section 3 bounds and structural results of Arun J Manattu and Aparna Lakshmanan S,
*Erdős Conjecture and $AR$-Labeling* (`arXiv:2502.19182v1`):

* `exists_isKBoundedARLabeling_of_subset`, `exists_isKBoundedARLabeling_esSeq`, `arIndex_spec`,
  `card_edgeFinset_le_arIndex`, `arIndex_le_esSeq_card_edgeFinset`, `isARGraph_iff_arIndex_eq`,
  `arIndex_bot`, `isARGraph_bot`, `isARGraph_of_card_edgeFinset_le_two`: general $AR$-index API
  and small-edge criterion.
* `esSeq_maxDegree_le_arIndex`, `arIndex_bounds`: $ES(\Delta(G)) \le ARI(G) \le ES(m(G))$.
* `arIndex_completeBipartite_star`, `isARGraph_completeBipartite_star_iff`,
  `not_isARGraph_completeBipartite_star`, `arIndex_starGraph`, `not_isARGraph_starGraph`:
  $ARI(K_{1,n}) = ES(n)$ and non-$AR$-graph characterization for $n > 2$.
* `exists_isARGraph_induced_subgraph`: every finite graph `G` embeds as an induced subgraph of
  some $AR$-graph `H`.
* `not_vertexHereditary_isARGraph`, `not_exists_forbidden_induced_subgraph_isARGraph`: being an
  $AR$-graph is not vertex hereditary and admits no forbidden induced subgraph characterization.
* `isARVertex_triple_iff`, `isARVertex_triple_of_lt`: the degree-3 vertex criterion.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-level errata).
-/

public section

namespace Papers.arxiv_2502_19182

open SimpleGraph Finset

section GeneralBounds

variable {V : Type*}

/-- Labeling the edges of any finite graph `G` with a subset of `G.edgeFinset.card` numbers
having distinct subset sums yields a `k`-bounded $AR$-labeling of `G`. -/
theorem exists_isKBoundedARLabeling_of_subset {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 k) (hcard : A.card = G.edgeFinset.card)
    (hsd : A.HasDistinctSubsetSums) :
    ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G k f := by
  classical
  let eG : G.edgeSet ≃ A :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard, G.edgeFinset_card])
  let f : G.EdgeLabeling ℕ := fun e ↦ (eG e).1
  have hinj : Function.Injective f := fun e₁ e₂ h ↦ eG.injective (Subtype.ext h)
  refine ⟨f, ⟨hinj, fun v ↦ ?_⟩, fun e ↦ ?_⟩
  · refine isARVertex_of_injOn_of_hasDistinctSubsetSums hinj.injOn ?_
    refine hsd.subset fun x hx ↦ ?_
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
    exact (eG e).2
  · exact Finset.mem_Icc.1 (hsub (eG e).2)

/-- Every finite graph `G` admits an $ES(m(G))$-bounded $AR$-labeling. -/
theorem exists_isKBoundedARLabeling_esSeq (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G (Nat.esSeq G.edgeFinset.card) f := by
  obtain ⟨A, hsub, hcard, hsd⟩ := Nat.exists_hasDistinctSubsetSums_esSeq G.edgeFinset.card
  exact exists_isKBoundedARLabeling_of_subset hsub hcard hsd

/-- Specification of `arIndex G`: there exists an `arIndex G`-bounded $AR$-labeling of `G`. -/
theorem arIndex_spec (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G (arIndex G) f := by
  have hmem : arIndex G ∈ {k : ℕ | ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G k f} :=
    Nat.sInf_mem ⟨Nat.esSeq G.edgeFinset.card, exists_isKBoundedARLabeling_esSeq G⟩
  simpa using hmem

/-- Lower bound `m(G) ≤ arIndex G`. -/
theorem card_edgeFinset_le_arIndex (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card ≤ arIndex G := by
  obtain ⟨_, hf⟩ := arIndex_spec G
  exact hf.card_edgeFinset_le

/-- Upper bound `arIndex G ≤ ES(m(G))`. -/
theorem arIndex_le_esSeq_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    arIndex G ≤ Nat.esSeq G.edgeFinset.card :=
  Nat.sInf_le (exists_isKBoundedARLabeling_esSeq G)

/-- Lower bound `ES(Δ(G)) ≤ arIndex G`. -/
theorem esSeq_maxDegree_le_arIndex [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    Nat.esSeq G.maxDegree ≤ arIndex G := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    simp [Nat.esSeq_zero]
  | inr _ =>
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨f, hf, hbound⟩ := arIndex_spec G
    have hsd := (hf.2 v).hasDistinctSubsetSums_image
    have hcard : ((incidentEdges G v).image (fun e ↦ f e)).card = G.maxDegree := by
      rw [Finset.card_image_of_injOn (hf.1.injOn), card_incidentEdges_eq_degree, ← hv]
    have hsub : (incidentEdges G v).image (fun e ↦ f e) ⊆ Finset.Icc 1 (arIndex G) := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Icc.2 (hbound e)
    exact Nat.esSeq_le_of_exists ⟨_, hsub, hcard, hsd⟩

/-- General bounds `ES(Δ(G)) ≤ ARI(G) ≤ ES(m(G))` for any finite graph `G`. -/
theorem arIndex_bounds [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    Nat.esSeq G.maxDegree ≤ arIndex G ∧ arIndex G ≤ Nat.esSeq G.edgeFinset.card :=
  ⟨esSeq_maxDegree_le_arIndex G, arIndex_le_esSeq_card_edgeFinset G⟩

/-- Characterization `IsARGraph G ↔ arIndex G = m(G)`. -/
theorem isARGraph_iff_arIndex_eq (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsARGraph G ↔ arIndex G = G.edgeFinset.card := by
  constructor
  · rintro ⟨f, hf⟩
    exact le_antisymm (arIndex_le hf) (card_edgeFinset_le_arIndex G)
  · intro h
    obtain ⟨f, hf⟩ := arIndex_spec G
    exact ⟨f, h ▸ hf⟩

/-- Any empty graph `⊥` is an $AR$-graph with $ARI(⊥) = 0$. -/
@[simp]
theorem arIndex_bot [Fintype (⊥ : SimpleGraph V).edgeSet] : arIndex (⊥ : SimpleGraph V) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have h := arIndex_le_esSeq_card_edgeFinset (⊥ : SimpleGraph V)
  have hcard : (⊥ : SimpleGraph V).edgeFinset.card = 0 := by
    rw [SimpleGraph.edgeFinset_card]
    exact @Fintype.card_eq_zero _ _ ⟨fun e ↦ by rcases e with ⟨⟨a, b⟩, hbot⟩; exact hbot⟩
  rwa [hcard, Nat.esSeq_zero] at h

/-- Every empty graph `⊥` is an $AR$-graph. -/
theorem isARGraph_bot [Fintype (⊥ : SimpleGraph V).edgeSet] :
    IsARGraph (⊥ : SimpleGraph V) := by
  rw [isARGraph_iff_arIndex_eq, arIndex_bot, SimpleGraph.edgeFinset_card]
  exact (@Fintype.card_eq_zero _ _ ⟨fun e ↦ by rcases e with ⟨⟨a, b⟩, hbot⟩; exact hbot⟩).symm

/-- Every finite graph with at most `2` edges is an $AR$-graph. -/
theorem isARGraph_of_card_edgeFinset_le_two (G : SimpleGraph V) [Fintype G.edgeSet]
    (hm : G.edgeFinset.card ≤ 2) : IsARGraph G := by
  rw [isARGraph_iff_arIndex_eq]
  refine le_antisymm ?_ (card_edgeFinset_le_arIndex G)
  have hle := arIndex_le_esSeq_card_edgeFinset G
  interval_cases hcard : G.edgeFinset.card
  · simpa [hcard, Nat.esSeq_zero] using hle
  · simpa [hcard, Nat.esSeq_one] using hle
  · simpa [hcard, Nat.esSeq_two] using hle

/-- Graphs with `m(G) < ES(Δ(G))` are not $AR$-graphs. -/
theorem not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (hlt : G.edgeFinset.card < Nat.esSeq G.maxDegree) :
    ¬ IsARGraph G := by
  intro h
  rw [isARGraph_iff_arIndex_eq] at h
  have hlow := esSeq_maxDegree_le_arIndex G
  omega

end GeneralBounds

section Stars

/-- Explicit equivalence between `Fin n` and `(completeBipartiteGraph Unit (Fin n)).edgeSet`. -/
private noncomputable def finEquivCompleteBipartiteStarEdge (n : ℕ) :
    Fin n ≃ (completeBipartiteGraph Unit (Fin n)).edgeSet :=
  Equiv.ofBijective
    (fun j ↦ ⟨s(.inl (), .inr j), Or.inl ⟨rfl, rfl⟩⟩)
    ⟨by
      intro j₁ j₂ h
      have hval : s((Sum.inl () : Unit ⊕ Fin n), Sum.inr j₁) = s(.inl (), .inr j₂) :=
        congrArg Subtype.val h
      have hmem : (Sum.inr j₁ : Unit ⊕ Fin n) ∈ s(Sum.inl (), Sum.inr j₂) :=
        hval ▸ Sym2.mem_mk_right _ _
      simp only [Sym2.mem_iff] at hmem
      rcases hmem with hmem | hmem
      · cases hmem
      · exact Sum.inr.inj hmem,
     by
      rintro ⟨⟨a, b⟩, hs⟩
      rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
      · exact absurd hs (by simp)
      · exact ⟨j, rfl⟩
      · exact ⟨i, Subtype.ext Sym2.eq_swap⟩
      · exact absurd hs (by simp)⟩

/-- Number of edges of the star `completeBipartiteGraph Unit (Fin n)` is `n`. -/
theorem card_edgeFinset_completeBipartite_star (n : ℕ)
    [Fintype (completeBipartiteGraph Unit (Fin n)).edgeSet] :
    (completeBipartiteGraph Unit (Fin n)).edgeFinset.card = n := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (finEquivCompleteBipartiteStarEdge n),
    Fintype.card_fin]

/-- Maximum degree of `completeBipartiteGraph Unit (Fin n)` is `n`. -/
theorem maxDegree_completeBipartite_star (n : ℕ)
    [DecidableRel (completeBipartiteGraph Unit (Fin n)).Adj] :
    (completeBipartiteGraph Unit (Fin n)).maxDegree = n := by
  classical
  have hdeg0 : (completeBipartiteGraph Unit (Fin n)).degree (.inl ()) = n := by
    have hmem : (completeBipartiteGraph Unit (Fin n)).neighborFinset (.inl ()) =
        Finset.univ.image Sum.inr := by
      ext v
      cases v with
      | inl _ => simp
      | inr j => simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hmem,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  apply le_antisymm
  · refine (completeBipartiteGraph Unit (Fin n)).maxDegree_le_of_forall_degree_le n fun v ↦ ?_
    cases v with
    | inl _ => exact hdeg0.le
    | inr j =>
      have hmem : (completeBipartiteGraph Unit (Fin n)).neighborFinset (.inr j) = {.inl ()} := by
        ext w
        cases w <;> simp
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hmem, Finset.card_singleton]
      exact Nat.succ_le_of_lt j.pos
  · have hle := (completeBipartiteGraph Unit (Fin n)).degree_le_maxDegree (.inl ())
    rw [hdeg0] at hle
    exact hle

/-- The $AR$-index of the star $K_{1,n}$ (`completeBipartiteGraph Unit (Fin n)`) equals
`ES(n)`. -/
@[simp]
theorem arIndex_completeBipartite_star (n : ℕ)
    [Fintype (completeBipartiteGraph Unit (Fin n)).edgeSet] :
    arIndex (completeBipartiteGraph Unit (Fin n)) = Nat.esSeq n := by
  classical
  have h := arIndex_bounds (completeBipartiteGraph Unit (Fin n))
  rw [maxDegree_completeBipartite_star, card_edgeFinset_completeBipartite_star] at h
  omega

/-- A star $K_{1,n}$ is an $AR$-graph if and only if `n ≤ 2`. -/
theorem isARGraph_completeBipartite_star_iff (n : ℕ)
    [Fintype (completeBipartiteGraph Unit (Fin n)).edgeSet] :
    IsARGraph (completeBipartiteGraph Unit (Fin n)) ↔ n ≤ 2 := by
  rw [isARGraph_iff_arIndex_eq, arIndex_completeBipartite_star,
    card_edgeFinset_completeBipartite_star]
  constructor
  · intro h
    by_contra! hgt
    have hlt := Nat.lt_esSeq_of_three_le hgt
    omega
  · intro hn
    interval_cases n <;> simp [Nat.esSeq_zero, Nat.esSeq_one, Nat.esSeq_two]

/-- A star $K_{1,n}$ is not an $AR$-graph for `n > 2`. -/
theorem not_isARGraph_completeBipartite_star {n : ℕ}
    [Fintype (completeBipartiteGraph Unit (Fin n)).edgeSet] (hn : 2 < n) :
    ¬ IsARGraph (completeBipartiteGraph Unit (Fin n)) :=
  mt (isARGraph_completeBipartite_star_iff n).1 (by omega)

/-- Same star corollary formulated directly for `SimpleGraph.starGraph (.inl ())` on
`Unit ⊕ Fin n`. -/
@[simp]
theorem arIndex_starGraph (n : ℕ)
    [Fintype (SimpleGraph.starGraph (V := Unit ⊕ Fin n) (.inl ())).edgeSet] :
    arIndex (SimpleGraph.starGraph (V := Unit ⊕ Fin n) (.inl ())) = Nat.esSeq n := by
  classical
  have h := SimpleGraph.starGraph_inl_unitMk (V := Fin n)
  let φ : SimpleGraph.starGraph (V := Unit ⊕ Fin n) (.inl ()) ≃g
      completeBipartiteGraph Unit (Fin n) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by rw [h]; rfl }
  rw [Iso.arIndex_eq φ, arIndex_completeBipartite_star]

/-- `SimpleGraph.starGraph (.inl ())` on `Unit ⊕ Fin n` is not an $AR$-graph for `n > 2`. -/
theorem not_isARGraph_starGraph {n : ℕ}
    [Fintype (SimpleGraph.starGraph (V := Unit ⊕ Fin n) (.inl ())).edgeSet] (hn : 2 < n) :
    ¬ IsARGraph (SimpleGraph.starGraph (V := Unit ⊕ Fin n) (.inl ())) := by
  classical
  have h := SimpleGraph.starGraph_inl_unitMk (V := Fin n)
  let φ : SimpleGraph.starGraph (V := Unit ⊕ Fin n) (.inl ()) ≃g
      completeBipartiteGraph Unit (Fin n) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by rw [h]; rfl }
  rw [Iso.isARGraph_iff φ]
  exact not_isARGraph_completeBipartite_star hn

end Stars

section InducedSubgraph

/-- Graph `attachPath G v₀ l` on `V ⊕ Fin (l + 1)` obtained by attaching a pendant vertex
`inr 0` to `v₀` (forming `G'`) and then a path of `l` new edges `inr 0 — inr 1 — ... — inr l`. -/
private def attachPath {V : Type*} (G : SimpleGraph V) (v₀ : V) (l : ℕ) :
    SimpleGraph (V ⊕ Fin (l + 1)) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i => x = v₀ ∧ i.1 = 0
    | .inr i, .inl x => x = v₀ ∧ i.1 = 0
    | .inr i, .inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun u v h ↦ by
    rcases u with x | i <;> rcases v with y | j
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | i
    · exact G.irrefl h
    · omega⟩

private instance instDecidableRelAttachPathAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (l : ℕ) :
    DecidableRel (attachPath G v₀ l).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (G.Adj x y))
  | .inl x, .inr i => inferInstanceAs (Decidable (x = v₀ ∧ i.1 = 0))
  | .inr i, .inl x => inferInstanceAs (Decidable (x = v₀ ∧ i.1 = 0))
  | .inr i, .inr j => inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- Canonical induced subgraph embedding `G ↪g attachPath G v₀ l`. -/
private def attachPathEmbedding {V : Type*} (G : SimpleGraph V) (v₀ : V) (l : ℕ) :
    G ↪g attachPath G v₀ l where
  toFun := .inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Canonical induced subgraph embedding `G' = attachPath G v₀ 0 ↪g attachPath G v₀ l`. -/
private def attachPathZeroToPath {V : Type*} (G : SimpleGraph V) (v₀ : V) (l : ℕ) :
    attachPath G v₀ 0 ↪g attachPath G v₀ l where
  toFun
    | .inl x => .inl x
    | .inr _ => .inr 0
  inj' u v h := by
    rcases u with x | i <;> rcases v with y | j
    · cases h; rfl
    · cases h
    · cases h
    · cases Fin.eq_zero i; cases Fin.eq_zero j; rfl
  map_rel_iff' {u v} := by
    rcases u with x | i <;> rcases v with y | j
    · rfl
    · change (x = v₀ ∧ (0 : Fin (l + 1)).1 = 0) ↔ x = v₀ ∧ j.1 = 0
      cases Fin.eq_zero j
      rfl
    · change (y = v₀ ∧ (0 : Fin (l + 1)).1 = 0) ↔ y = v₀ ∧ i.1 = 0
      cases Fin.eq_zero i
      rfl
    · change ((0 : Fin (l + 1)).1 + 1 = (0 : Fin (l + 1)).1 ∨
          (0 : Fin (l + 1)).1 + 1 = (0 : Fin (l + 1)).1) ↔
          i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      cases Fin.eq_zero i; cases Fin.eq_zero j
      simp

private def attachPathEdgeToFun {V : Type*} (G : SimpleGraph V) (v₀ : V) (l : ℕ) :
    G.edgeSet ⊕ Fin (l + 1) → (attachPath G v₀ l).edgeSet
  | .inl ⟨e, he⟩ => ⟨Sym2.map .inl e, by rcases e with ⟨x, y⟩; exact he⟩
  | .inr ⟨0, _⟩ => ⟨s(.inl v₀, .inr 0), ⟨rfl, rfl⟩⟩
  | .inr ⟨k + 1, hk⟩ => ⟨s(.inr ⟨k, Nat.lt_of_succ_lt hk⟩, .inr ⟨k + 1, hk⟩), Or.inl rfl⟩

/-- Equivalence between `G.edgeSet ⊕ Fin (l + 1)` and `(attachPath G v₀ l).edgeSet`. -/
private noncomputable def attachPathEdgeEquiv' {V : Type*} (G : SimpleGraph V) (v₀ : V) (l : ℕ) :
    G.edgeSet ⊕ Fin (l + 1) ≃ (attachPath G v₀ l).edgeSet :=
  Equiv.ofBijective (attachPathEdgeToFun G v₀ l)
    ⟨by
      intro s₁ s₂ h
      rcases s₁ with ⟨⟨u₁, v₁⟩, h1⟩ | ⟨k₁, hk₁⟩ <;> rcases s₂ with ⟨⟨u₂, v₂⟩, h2⟩ | ⟨k₂, hk₂⟩
      · have hval : s((.inl u₁ : V ⊕ Fin (l + 1)), .inl v₁) = s(.inl u₂, .inl v₂) :=
          congrArg Subtype.val h
        rw [Sym2.eq_iff] at hval
        have h' : s(u₁, v₁) = s(u₂, v₂) := by
          rw [Sym2.eq_iff]
          rcases hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨Sum.inl.inj ha, Sum.inl.inj hb⟩
          · exact Or.inr ⟨Sum.inl.inj ha, Sum.inl.inj hb⟩
        exact congrArg Sum.inl (Subtype.ext h')
      · cases k₂ with
        | zero =>
          have hval : s((.inl u₁ : V ⊕ Fin (l + 1)), .inl v₁) = s(.inl v₀, .inr 0) :=
            congrArg Subtype.val h
          have hmem : (Sum.inr 0 : V ⊕ Fin (l + 1)) ∈ s(.inl u₁, .inl v₁) := by
            rw [hval]
            exact Sym2.mem_mk_right _ _
          simp at hmem
        | succ k =>
          have hval : s((.inl u₁ : V ⊕ Fin (l + 1)), .inl v₁) =
              s(.inr ⟨k, Nat.lt_of_succ_lt hk₂⟩, .inr ⟨k + 1, hk₂⟩) :=
            congrArg Subtype.val h
          have hmem : (Sum.inr ⟨k, Nat.lt_of_succ_lt hk₂⟩ : V ⊕ Fin (l + 1)) ∈
              s(.inl u₁, .inl v₁) := by
            rw [hval]
            exact Sym2.mem_mk_left _ _
          simp at hmem
      · cases k₁ with
        | zero =>
          have hval : s((.inl v₀ : V ⊕ Fin (l + 1)), .inr 0) = s(.inl u₂, .inl v₂) :=
            congrArg Subtype.val h
          have hmem : (Sum.inr 0 : V ⊕ Fin (l + 1)) ∈ s(.inl u₂, .inl v₂) := by
            rw [← hval]
            exact Sym2.mem_mk_right _ _
          simp at hmem
        | succ k =>
          have hval : s((.inr ⟨k, Nat.lt_of_succ_lt hk₁⟩ : V ⊕ Fin (l + 1)), .inr ⟨k + 1, hk₁⟩) =
              s(.inl u₂, .inl v₂) :=
            congrArg Subtype.val h
          have hmem : (Sum.inr ⟨k, Nat.lt_of_succ_lt hk₁⟩ : V ⊕ Fin (l + 1)) ∈
              s(.inl u₂, .inl v₂) := by
            rw [← hval]
            exact Sym2.mem_mk_left _ _
          simp at hmem
      · cases k₁ with
        | zero =>
          cases k₂ with
          | zero => rfl
          | succ k =>
            have hval : s((.inl v₀ : V ⊕ Fin (l + 1)), .inr 0) =
                s(.inr ⟨k, Nat.lt_of_succ_lt hk₂⟩, .inr ⟨k + 1, hk₂⟩) :=
              congrArg Subtype.val h
            have hmem : (Sum.inr ⟨k + 1, hk₂⟩ : V ⊕ Fin (l + 1)) ∈
                s(.inl v₀, .inr (0 : Fin (l + 1))) := by
              rw [hval]
              exact Sym2.mem_mk_right _ _
            rw [Sym2.mem_iff] at hmem
            rcases hmem with hmem | hmem
            · cases hmem
            · have hv := congrArg Fin.val (Sum.inr.inj hmem)
              change k + 1 = (0 : Fin (l + 1)).1 at hv
              simp only [Fin.val_zero] at hv
              omega
        | succ m₁ =>
          cases k₂ with
          | zero =>
            have hval : s((.inr ⟨m₁, Nat.lt_of_succ_lt hk₁⟩ : V ⊕ Fin (l + 1)),
                  .inr ⟨m₁ + 1, hk₁⟩) = s(.inl v₀, .inr 0) :=
              congrArg Subtype.val h
            have hmem : (Sum.inr ⟨m₁ + 1, hk₁⟩ : V ⊕ Fin (l + 1)) ∈
                s(.inl v₀, .inr (0 : Fin (l + 1))) := by
              rw [← hval]
              exact Sym2.mem_mk_right _ _
            rw [Sym2.mem_iff] at hmem
            rcases hmem with hmem | hmem
            · cases hmem
            · have hv := congrArg Fin.val (Sum.inr.inj hmem)
              change m₁ + 1 = (0 : Fin (l + 1)).1 at hv
              simp only [Fin.val_zero] at hv
              omega
          | succ m₂ =>
            have hval : s((.inr ⟨m₁, Nat.lt_of_succ_lt hk₁⟩ : V ⊕ Fin (l + 1)),
                  .inr ⟨m₁ + 1, hk₁⟩) =
                s(.inr ⟨m₂, Nat.lt_of_succ_lt hk₂⟩, .inr ⟨m₂ + 1, hk₂⟩) :=
              congrArg Subtype.val h
            rw [Sym2.eq_iff] at hval
            rcases hval with ⟨hA, _⟩ | ⟨hA, hB⟩
            · have hm : m₁ = m₂ := congrArg Fin.val (Sum.inr.inj hA)
              subst hm; rfl
            · have hA' : m₁ = m₂ + 1 := congrArg Fin.val (Sum.inr.inj hA)
              have hB' : m₁ + 1 = m₂ := congrArg Fin.val (Sum.inr.inj hB)
              omega,
      by
      rintro ⟨⟨u, v⟩, huv⟩
      rcases u with x | i <;> rcases v with y | j
      · exact ⟨.inl ⟨s(x, y), huv⟩, rfl⟩
      · rcases huv with ⟨rfl, hj⟩
        have hj' : j = 0 := Fin.ext hj
        subst hj'
        exact ⟨.inr 0, rfl⟩
      · rcases huv with ⟨rfl, hi⟩
        have hi' : i = 0 := Fin.ext hi
        subst hi'
        exact ⟨.inr 0, Subtype.ext Sym2.eq_swap⟩
      · rcases huv with hij | hij
        · obtain ⟨jval, hjval⟩ := j
          obtain ⟨ival, hival⟩ := i
          cases jval with
          | zero =>
            change ival + 1 = 0 at hij
            omega
          | succ m =>
            refine ⟨.inr ⟨m + 1, hjval⟩, Subtype.ext ?_⟩
            simp only [attachPathEdgeToFun]
            have him : ival = m := by
              change ival + 1 = m + 1 at hij
              omega
            subst him
            exact Sym2.eq_iff.2 (Or.inl ⟨rfl, rfl⟩)
        · obtain ⟨ival, hival⟩ := i
          obtain ⟨jval, hjval⟩ := j
          cases ival with
          | zero =>
            change jval + 1 = 0 at hij
            omega
          | succ m =>
            refine ⟨.inr ⟨m + 1, hival⟩, Subtype.ext ?_⟩
            simp only [attachPathEdgeToFun]
            have hjm : jval = m := by
              change jval + 1 = m + 1 at hij
              omega
            subst hjm
            exact Sym2.eq_iff.2 (Or.inr ⟨rfl, rfl⟩)⟩

private lemma card_edgeFinset_attachPath {V : Type*}
    (G : SimpleGraph V) (v₀ : V) (l : ℕ)
    [Fintype (attachPath G v₀ l).edgeSet] [Fintype G.edgeSet] :
    (attachPath G v₀ l).edgeFinset.card = G.edgeFinset.card + l + 1 := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (attachPathEdgeEquiv' G v₀ l),
    Fintype.card_sum, G.card_edgeSet, Fintype.card_fin]
  omega

/-- Edge equivalence `(attachPath G v₀ 0).edgeSet ⊕ Fin l ≃ (attachPath G v₀ l).edgeSet`. -/
private noncomputable def attachPathSplitEquiv {V : Type*} (G : SimpleGraph V) (v₀ : V) (l : ℕ) :
    (attachPath G v₀ 0).edgeSet ⊕ Fin l ≃ (attachPath G v₀ l).edgeSet :=
  ((attachPathEdgeEquiv' G v₀ 0).symm.sumCongr (Equiv.refl (Fin l))).trans
    (((Equiv.sumAssoc G.edgeSet (Fin 1) (Fin l)).trans
      ((Equiv.refl G.edgeSet).sumCongr
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 l))))).trans
      (attachPathEdgeEquiv' G v₀ l))

private lemma attachPathSplitEquiv_inl {V : Type*} (G : SimpleGraph V) (v₀ : V) (l : ℕ)
    (e : (attachPath G v₀ 0).edgeSet) :
    attachPathSplitEquiv G v₀ l (.inl e) = (attachPathZeroToPath G v₀ l).toHom.mapEdgeSet e := by
  obtain ⟨s, rfl⟩ := (attachPathEdgeEquiv' G v₀ 0).surjective e
  dsimp only [attachPathSplitEquiv]
  rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply,
    Equiv.trans_apply, Equiv.trans_apply]
  rcases s with ⟨⟨u, v⟩, huv⟩ | ⟨k, hk⟩
  · apply Subtype.ext
    rw [Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
    change (attachPathEdgeToFun G v₀ l (.inl ⟨s(u, v), huv⟩)).1 =
      ((attachPathZeroToPath G v₀ l).toHom.mapEdgeSet
        (attachPathEdgeToFun G v₀ 0 (.inl ⟨s(u, v), huv⟩))).1
    simp only [attachPathEdgeToFun, SimpleGraph.Hom.mapEdgeSet_coe, Sym2.map_map]
    rfl
  · obtain rfl : k = 0 := by omega
    apply Subtype.ext
    rw [Equiv.sumAssoc_apply_inl_inr, Equiv.sumCongr_apply, Sum.map_inr]
    have hidx : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 l))) (.inl ⟨0, hk⟩) =
        ⟨0, Nat.zero_lt_succ l⟩ := Fin.ext (by simp)
    rw [hidx]
    change (attachPathEdgeToFun G v₀ l (.inr ⟨0, Nat.zero_lt_succ l⟩)).1 =
      ((attachPathZeroToPath G v₀ l).toHom.mapEdgeSet
        (attachPathEdgeToFun G v₀ 0 (.inr ⟨0, hk⟩))).1
    rfl

/-- Any vertex `.inl x` in `attachPath G v₀ l` has exactly the incident edges corresponding to
its incident edges in `attachPath G v₀ 0`. -/
private lemma incidentEdges_attachPath_inl {V : Type*} (G : SimpleGraph V) (v₀ : V) (l : ℕ)
    [instL : Fintype (attachPath G v₀ l).edgeSet] [inst0 : Fintype (attachPath G v₀ 0).edgeSet]
    (x : V) :
    incidentEdges (attachPath G v₀ l) (.inl x) =
      (incidentEdges (attachPath G v₀ 0) (.inl x)).map
        ⟨(attachPathZeroToPath G v₀ l).toHom.mapEdgeSet,
          fun _ _ h ↦ (attachPathZeroToPath G v₀ l).mapEdgeSet.injective h⟩ := by
  have hmem0 : ∀ e' : (attachPath G v₀ 0).edgeSet,
      e' ∈ incidentEdges (attachPath G v₀ 0) (.inl x) ↔ (Sum.inl x : V ⊕ Fin 1) ∈ e'.1 :=
    fun _ ↦ mem_incidentEdges
  ext ⟨e, he⟩
  rw [mem_incidentEdges, Finset.mem_map]
  rcases e with ⟨u, v⟩
  rcases u with a | i <;> rcases v with b | j
  · constructor
    · intro hx
      have he0 : s((Sum.inl a : V ⊕ Fin 1), Sum.inl b) ∈ (attachPath G v₀ 0).edgeSet := he
      refine ⟨⟨s(Sum.inl a, Sum.inl b), he0⟩, (hmem0 _).2 ?_, Subtype.ext rfl⟩
      simpa using hx
    · rintro ⟨⟨e', he'⟩, hxe', heq⟩
      have hxe'' : (Sum.inl x : V ⊕ Fin 1) ∈ e' := (hmem0 ⟨e', he'⟩).1 hxe'
      have hseq : ((attachPathZeroToPath G v₀ l).toHom.mapEdgeSet ⟨e', he'⟩).1 =
          s(Sum.inl a, Sum.inl b) := congrArg Subtype.val heq
      rcases e' with ⟨u', v'⟩
      rcases u' with a' | i' <;> rcases v' with b' | j'
      · change s(Sum.inl a', Sum.inl b') = s(Sum.inl a, Sum.inl b) at hseq
        rw [Sym2.eq_iff] at hseq
        rcases hseq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · rcases Sum.inl.inj ha' with rfl; rcases Sum.inl.inj hb' with rfl
          simpa using hxe''
        · rcases Sum.inl.inj ha' with rfl; rcases Sum.inl.inj hb' with rfl
          simpa [Sym2.eq_swap] using hxe''
      · simp [attachPathZeroToPath] at hseq
      · simp [attachPathZeroToPath] at hseq
      · simp [attachPathZeroToPath] at hseq
  · rcases he with ⟨rfl, hj0⟩
    have hj : j = 0 := Fin.ext hj0
    subst hj
    constructor
    · intro hx
      have he0 : s((Sum.inl a : V ⊕ Fin 1), Sum.inr 0) ∈ (attachPath G a 0).edgeSet := ⟨rfl, rfl⟩
      refine ⟨⟨s(Sum.inl a, Sum.inr 0), he0⟩, (hmem0 _).2 ?_, Subtype.ext rfl⟩
      change Sum.inl x ∈ s((Sum.inl a : V ⊕ Fin 1), Sum.inr 0)
      simpa using hx
    · rintro ⟨⟨e', he'⟩, hxe', heq⟩
      have hxe'' : (Sum.inl x : V ⊕ Fin 1) ∈ e' := (hmem0 ⟨e', he'⟩).1 hxe'
      have hseq : ((attachPathZeroToPath G a l).toHom.mapEdgeSet ⟨e', he'⟩).1 =
          s(Sum.inl a, Sum.inr 0) := congrArg Subtype.val heq
      rcases e' with ⟨u', v'⟩
      rcases u' with a' | i' <;> rcases v' with b' | j'
      · change s(Sum.inl a', Sum.inl b') = s(Sum.inl a, Sum.inr 0) at hseq
        have hmem : (Sum.inr 0 : V ⊕ Fin (l + 1)) ∈ s(Sum.inl a', Sum.inl b') := by
          rw [hseq]; exact Sym2.mem_mk_right _ _
        simp at hmem
      · rcases he' with ⟨rfl, hj'⟩
        have : j' = 0 := Fin.ext hj'; subst this; simpa using hxe''
      · rcases he' with ⟨rfl, hi'⟩
        have : i' = 0 := Fin.ext hi'; subst this
        simpa [Sym2.eq_swap] using hxe''
      · simp [attachPath] at he'
  · rcases he with ⟨rfl, hi0⟩
    have hi : i = 0 := Fin.ext hi0
    subst hi
    constructor
    · intro hx
      have he0 : s((Sum.inl b : V ⊕ Fin 1), Sum.inr 0) ∈ (attachPath G b 0).edgeSet := ⟨rfl, rfl⟩
      refine ⟨⟨s(Sum.inl b, Sum.inr 0), he0⟩, (hmem0 _).2 ?_, Subtype.ext Sym2.eq_swap⟩
      change Sum.inl x ∈ s((Sum.inl b : V ⊕ Fin 1), Sum.inr 0)
      simpa [Sym2.eq_swap] using hx
    · rintro ⟨⟨e', he'⟩, hxe', heq⟩
      have hxe'' : (Sum.inl x : V ⊕ Fin 1) ∈ e' := (hmem0 ⟨e', he'⟩).1 hxe'
      have hseq : ((attachPathZeroToPath G b l).toHom.mapEdgeSet ⟨e', he'⟩).1 =
          s(Sum.inr 0, Sum.inl b) := congrArg Subtype.val heq
      rcases e' with ⟨u', v'⟩
      rcases u' with a' | i' <;> rcases v' with b' | j'
      · change s(Sum.inl a', Sum.inl b') = s(Sum.inr 0, Sum.inl b) at hseq
        have hmem : (Sum.inr 0 : V ⊕ Fin (l + 1)) ∈ s(Sum.inl a', Sum.inl b') := by
          rw [hseq]; exact Sym2.mem_mk_left _ _
        simp at hmem
      · rcases he' with ⟨rfl, hj'⟩
        have : j' = 0 := Fin.ext hj'; subst this
        simpa [Sym2.eq_swap] using hxe''
      · rcases he' with ⟨rfl, hi'⟩
        have : i' = 0 := Fin.ext hi'; subst this; simpa using hxe''
      · simp [attachPath] at he'
  · constructor
    · intro hx; simp at hx
    · rintro ⟨⟨e', he'⟩, hxe', heq⟩
      have hseq : ((attachPathZeroToPath G v₀ l).toHom.mapEdgeSet ⟨e', he'⟩).1 =
          s(Sum.inr i, Sum.inr j) := congrArg Subtype.val heq
      rcases e' with ⟨u', v'⟩
      rcases u' with a' | i' <;> rcases v' with b' | j'
      · change s(Sum.inl a', Sum.inl b') = s(Sum.inr i, Sum.inr j) at hseq
        have hmem : (Sum.inl a' : V ⊕ Fin (l + 1)) ∈ s(Sum.inr i, Sum.inr j) := by
          rw [← hseq]; exact Sym2.mem_mk_left _ _
        simp at hmem
      · change s(Sum.inl a', Sum.inr 0) = s(Sum.inr i, Sum.inr j) at hseq
        have hmem : (Sum.inl a' : V ⊕ Fin (l + 1)) ∈ s(Sum.inr i, Sum.inr j) := by
          rw [← hseq]; exact Sym2.mem_mk_left _ _
        simp at hmem
      · change s(Sum.inr 0, Sum.inl b') = s(Sum.inr i, Sum.inr j) at hseq
        have hmem : (Sum.inl b' : V ⊕ Fin (l + 1)) ∈ s(Sum.inr i, Sum.inr j) := by
          rw [← hseq]; exact Sym2.mem_mk_right _ _
        simp at hmem
      · simp [attachPath] at he'

/-- Every finite graph `G` can be identified as an induced subgraph of some finite $AR$-graph
`H`. -/
theorem exists_isARGraph_induced_subgraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : Fintype H.edgeSet),
      IsARGraph H ∧ Nonempty (G ↪g H) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  by_cases hG : IsARGraph G
  · let e := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let φ : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := fun {a b} ↦ by simp [G'] }
    have hG' : IsARGraph G' := (Iso.isARGraph_iff φ).1 hG
    exact ⟨Fin (Fintype.card V), inferInstance, G', inferInstance, hG', ⟨φ.toEmbedding⟩⟩
  · have hne : Nonempty V := by
      by_contra hmt
      have hmt' : IsEmpty V := not_nonempty_iff.1 hmt
      have hbotAR : IsARGraph G := isARGraph_of_card_edgeFinset_le_two G (by
        rw [G.edgeFinset_card, Fintype.card_eq_zero_iff.2 ⟨fun e ↦ by
          rcases e with ⟨⟨a, _⟩, _⟩; exact hmt'.false a⟩]
        exact Nat.zero_le 2)
      exact hG hbotAR
    obtain ⟨v₀⟩ := hne
    let G₁ : SimpleGraph (V ⊕ Fin 1) := attachPath G v₀ 0
    let k := arIndex G₁
    let m₁ := G₁.edgeFinset.card
    let l := k - m₁
    have hm₁_le : m₁ ≤ k := card_edgeFinset_le_arIndex G₁
    let H0 := attachPath G v₀ l
    let eH := Fintype.equivFin (V ⊕ Fin (l + 1))
    let H : SimpleGraph (Fin (Fintype.card (V ⊕ Fin (l + 1)))) := H0.comap eH.symm
    let φH : H0 ≃g H :=
      { toEquiv := eH
        map_rel_iff' := fun {a b} ↦ by simp [H] }
    have hH : IsARGraph H0 := by
      obtain ⟨f₁, hf₁, hbound₁⟩ := arIndex_spec G₁
      let used : Finset ℕ := (Finset.univ : Finset G₁.edgeSet).image (fun e ↦ f₁ e)
      let avail : Finset ℕ := Finset.Icc 1 k \ used
      have hused_sub : used ⊆ Finset.Icc 1 k := by
        intro x hx
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_Icc.2 (hbound₁ e)
      have hused_card : used.card = m₁ := by
        rw [Finset.card_image_of_injOn hf₁.1.injOn, Finset.card_univ, G₁.card_edgeSet]
      have havail_card : avail.card = l := by
        rw [Finset.card_sdiff_of_subset hused_sub, Nat.card_Icc, hused_card]
        omega
      let eAvail : Fin l ≃ avail :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, havail_card, Fintype.card_fin])
      let splitEq := (attachPathSplitEquiv G v₀ l).symm
      let fH : H0.EdgeLabeling ℕ := fun e ↦
        match splitEq e with
        | .inl e' => f₁ e'
        | .inr j => (eAvail j).1
      have hfH_mem_bound : ∀ e : H0.edgeSet, 1 ≤ fH e ∧ fH e ≤ k := by
        intro e
        dsimp only [fH]
        cases splitEq e with
        | inl e' => exact hbound₁ e'
        | inr j => exact Finset.mem_Icc.1 (Finset.sdiff_subset (eAvail j).2)
      have hfH_inj : Function.Injective fH := by
        intro e₁ e₂ heq
        dsimp only [fH] at heq
        cases h1 : splitEq e₁ with
        | inl e₁' =>
          cases h2 : splitEq e₂ with
          | inl e₂' =>
            rw [h1, h2] at heq
            have : e₁' = e₂' := hf₁.1 heq
            exact splitEq.injective (h1.trans (this ▸ h2.symm))
          | inr j₂ =>
            rw [h1, h2] at heq
            dsimp only at heq
            have hmem1 : f₁ e₁' ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have hmem2 : (eAvail j₂).1 ∈ avail := (eAvail j₂).2
            rw [← heq] at hmem2
            exact False.elim ((Finset.mem_sdiff.1 hmem2).2 hmem1)
        | inr j₁ =>
          cases h2 : splitEq e₂ with
          | inl e₂' =>
            rw [h1, h2] at heq
            dsimp only at heq
            have hmem2 : f₁ e₂' ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have hmem1 : (eAvail j₁).1 ∈ avail := (eAvail j₁).2
            rw [heq] at hmem1
            exact False.elim ((Finset.mem_sdiff.1 hmem1).2 hmem2)
          | inr j₂ =>
            rw [h1, h2] at heq
            dsimp only at heq
            have : j₁ = j₂ := eAvail.injective (Subtype.ext heq)
            exact splitEq.injective (h1.trans (this ▸ h2.symm))
      have hmH : H0.edgeFinset.card = k := by
        rw [card_edgeFinset_attachPath]
        have hm₁_def : m₁ = G.edgeFinset.card + 1 := by
          simpa [m₁, G₁] using card_edgeFinset_attachPath G v₀ 0
        omega
      refine ⟨fH, ⟨hfH_inj, fun u ↦ ?_⟩, fun e ↦ hmH.symm ▸ hfH_mem_bound e⟩
      refine isARVertex_of_injOn_of_hasDistinctSubsetSums hfH_inj.injOn ?_
      rcases u with x | i
      · have hinc := incidentEdges_attachPath_inl G v₀ l x
        have himap : ∀ e' : G₁.edgeSet,
            fH ((attachPathZeroToPath G v₀ l).toHom.mapEdgeSet e') = f₁ e' := fun e' ↦ by
          have hsymm : splitEq ((attachPathZeroToPath G v₀ l).toHom.mapEdgeSet e') = .inl e' := by
            dsimp only [splitEq]
            rw [← attachPathSplitEquiv_inl G v₀ l e']
            exact Equiv.symm_apply_apply _ _
          dsimp only [fH]
          rw [hsymm]
        have himg : (incidentEdges H0 (.inl x)).image (fun e ↦ fH e) =
            (incidentEdges G₁ (.inl x)).image (fun e ↦ f₁ e) := by
          ext w
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨e, he, rfl⟩
            rw [hinc, Finset.mem_map] at he
            obtain ⟨e', he', rfl⟩ := he
            exact ⟨e', he', (himap e').symm⟩
          · rintro ⟨e', he', rfl⟩
            refine ⟨(attachPathZeroToPath G v₀ l).toHom.mapEdgeSet e', ?_, himap e'⟩
            rw [hinc, Finset.mem_map]
            exact ⟨e', he', rfl⟩
        rw [himg]
        exact (hf₁.2 (.inl x)).hasDistinctSubsetSums_image
      · have hdeg_le : (incidentEdges H0 (.inr i)).card ≤ 2 := by
          have hincl : (incidentEdges H0 (.inr i)).card = H0.degree (Sum.inr i) :=
            card_incidentEdges_eq_degree (Sum.inr i)
          rw [hincl, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub_nb : H0.neighborFinset (.inr i) ⊆
              if h0 : i.1 = 0 ∧ 1 < l + 1 then
                ({Sum.inl v₀, Sum.inr ⟨i.1 + 1, by omega⟩} : Finset (V ⊕ Fin (l + 1)))
              else if h0' : i.1 = 0 then
                ({Sum.inl v₀} : Finset (V ⊕ Fin (l + 1)))
              else if hlt : i.1 + 1 < l + 1 then
                ({Sum.inr ⟨i.1 - 1, by omega⟩, Sum.inr ⟨i.1 + 1, hlt⟩} : Finset (V ⊕ Fin (l + 1)))
              else
                ({Sum.inr ⟨i.1 - 1, by omega⟩} : Finset (V ⊕ Fin (l + 1))) := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            split_ifs with h0 h0' hlt
            · rcases w with x | j
              · rcases hw with ⟨rfl, _⟩; exact Finset.mem_insert_self _ _
              · simp only [Finset.mem_insert, Finset.mem_singleton]
                right
                apply congrArg Sum.inr
                apply Fin.ext
                simp only [H0, attachPath] at hw
                change j.1 = i.1 + 1
                rcases hw with hi | hj <;> omega
            · rcases w with x | j
              · rcases hw with ⟨rfl, _⟩; exact Finset.mem_singleton_self _
              · simp only [H0, attachPath] at hw
                omega
            · rcases w with x | j
              · simp only [H0, attachPath] at hw; omega
              · simp only [Finset.mem_insert, Finset.mem_singleton]
                simp only [H0, attachPath] at hw
                rcases hw with hj | hj
                · right; exact congrArg Sum.inr (Fin.ext (by change j.1 = i.1 + 1; omega))
                · left; exact congrArg Sum.inr (Fin.ext (by change j.1 = i.1 - 1; omega))
            · rcases w with x | j
              · simp only [H0, attachPath] at hw; omega
              · simp only [Finset.mem_singleton]
                simp only [H0, attachPath] at hw
                rcases hw with hj | hj <;>
                  exact congrArg Sum.inr (Fin.ext (by change j.1 = i.1 - 1; omega))
          split_ifs at hsub_nb
          · exact (Finset.card_le_card hsub_nb).trans (Finset.card_le_two)
          · exact (Finset.card_le_card hsub_nb).trans (by simp)
          · exact (Finset.card_le_card hsub_nb).trans (Finset.card_le_two)
          · exact (Finset.card_le_card hsub_nb).trans (by simp)
        have hpos : ∀ x ∈ (incidentEdges H0 (.inr i)).image (fun e ↦ fH e), 0 < x := by
          intro x hx
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hfH_mem_bound e).1
        have hcard_img : ((incidentEdges H0 (.inr i)).image (fun e ↦ fH e)).card ≤ 2 :=
          (Finset.card_image_le).trans hdeg_le
        interval_cases hci : ((incidentEdges H0 (.inr i)).image (fun e ↦ fH e)).card
        · rw [Finset.card_eq_zero.1 hci]; exact Finset.hasDistinctSubsetSums_empty
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hci
          rw [ha]
          exact Finset.hasDistinctSubsetSums_singleton.2
            (hpos a (ha ▸ Finset.mem_singleton_self a)).ne'
        · obtain ⟨a, b, hab, habeq⟩ := Finset.card_eq_two.1 hci
          rw [habeq]
          exact Finset.hasDistinctSubsetSums_pair_of_pos
            (hpos a (habeq ▸ Finset.mem_insert_self a _))
            (hpos b (habeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hab
    exact ⟨Fin (Fintype.card (V ⊕ Fin (l + 1))), inferInstance, H, inferInstance,
      (Iso.isARGraph_iff φH).1 hH, ⟨φH.toEmbedding.comp (attachPathEmbedding G v₀ l)⟩⟩

/-- The property of being an $AR$-graph is not hereditary under induced subgraphs. -/
theorem not_vertexHereditary_isARGraph :
    ¬ (∀ ⦃V W : Type⦄ [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      [Fintype G.edgeSet] [Fintype H.edgeSet], (G ↪g H) → IsARGraph H → IsARGraph G) := by
  intro hher
  classical
  obtain ⟨W, _, H, _, hH, ⟨emb⟩⟩ :=
    exists_isARGraph_induced_subgraph (completeBipartiteGraph Unit (Fin 3))
  exact not_isARGraph_completeBipartite_star (n := 3) (by decide) (hher _ H emb hH)

/-- Because `IsARGraph` is not vertex-hereditary, the class of finite $AR$-graphs does not admit a
forbidden induced subgraph characterization. -/
theorem not_exists_forbidden_induced_subgraph_isARGraph :
    ¬ ∃ (Forb : ∀ ⦃W : Type⦄, SimpleGraph W → Prop),
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
        IsARGraph G ↔ ∀ ⦃W : Type⦄ (F : SimpleGraph W), Forb F → IsEmpty (F ↪g G) := by
  rintro ⟨Forb, hchar⟩
  apply not_vertexHereditary_isARGraph
  intro V W _ _ G H _ _ emb hH
  rw [hchar G]
  intro U F hF
  exact ⟨fun e ↦ ((hchar H).1 hH F hF).false (emb.comp e)⟩

end InducedSubgraph

section DegreeThreeCriterion

private lemma image_triple_eq {α : Type*} [DecidableEq α] (S : Finset α) {e₁ e₂ e₃ : α}
    (hS : S = {e₁, e₂, e₃}) (f : α → ℕ) :
    S.image f = {f e₁, f e₂, f e₃} := by
  rw [hS]
  ext a
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, rfl | rfl | rfl, rfl⟩ <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact ⟨e₁, Or.inl rfl, rfl⟩
    · exact ⟨e₂, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨e₃, Or.inr (Or.inr rfl), rfl⟩

/-- Given distinct positive labels `x, y, z : ℕ` on three edges incident to `v`, `v` is an
$AR$-vertex if and only if `x + y ≠ z` and `|(x : ℤ) - y| ≠ z`. -/
theorem isARVertex_triple_iff {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] {f : G.EdgeLabeling ℕ} {v : V} {e₁ e₂ e₃ : G.edgeSet}
    (hinc : incidentEdges G v = {e₁, e₂, e₃})
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hinj : (incidentEdges G v : Set G.edgeSet).InjOn f)
    (hx : 0 < f e₁) (hy : 0 < f e₂) (hz : 0 < f e₃) :
    IsARVertex G f v ↔
      f e₁ + f e₂ ≠ f e₃ ∧ Int.natAbs ((f e₁ : ℤ) - (f e₂ : ℤ)) ≠ f e₃ := by
  have he1 : e₁ ∈ incidentEdges G v := hinc ▸ Finset.mem_insert_self _ _
  have he2 : e₂ ∈ incidentEdges G v := hinc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have he3 : e₃ ∈ incidentEdges G v :=
    hinc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hf12 : f e₁ ≠ f e₂ := fun h ↦ h12 (hinj he1 he2 h)
  have hf23 : f e₂ ≠ f e₃ := fun h ↦ h23 (hinj he2 he3 h)
  have hf13 : f e₁ ≠ f e₃ := fun h ↦ h13 (hinj he1 he3 h)
  have himg : (incidentEdges G v).image (fun e ↦ f e) = {f e₁, f e₂, f e₃} :=
    image_triple_eq (incidentEdges G v) hinc (fun e ↦ f e)
  constructor
  · intro hv
    have hsd := hv.hasDistinctSubsetSums_image
    rw [himg, Finset.hasDistinctSubsetSums_triple_iff_of_pos hx hy hz hf12 hf23 hf13] at hsd
    refine ⟨hsd.1, fun habs ↦ ?_⟩
    omega
  · intro ⟨hadd, habs⟩
    refine isARVertex_of_injOn_of_hasDistinctSubsetSums hinj ?_
    rw [himg, Finset.hasDistinctSubsetSums_triple_iff_of_pos hx hy hz hf12 hf23 hf13]
    refine ⟨hadd, fun h1 ↦ habs (by omega), fun h2 ↦ habs (by omega)⟩

/-- If a vertex `v` of degree `3` has incident edge labels `x < y < z` (with `0 < x`) and
`x + y ≠ z`, then `v` is an $AR$-vertex. -/
theorem isARVertex_triple_of_lt {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] {f : G.EdgeLabeling ℕ} {v : V} {e₁ e₂ e₃ : G.edgeSet}
    (hinc : incidentEdges G v = {e₁, e₂, e₃})
    (hx : 0 < f e₁) (hxy : f e₁ < f e₂) (hyz : f e₂ < f e₃) (hne : f e₁ + f e₂ ≠ f e₃) :
    IsARVertex G f v := by
  have hinj : (incidentEdges G v : Set G.edgeSet).InjOn f := by
    intro a ha b hb heq
    rw [Finset.mem_coe, hinc] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rfl
    · exact False.elim (hxy.ne heq)
    · exact False.elim ((hxy.trans hyz).ne heq)
    · exact False.elim (hxy.ne heq.symm)
    · rfl
    · exact False.elim (hyz.ne heq)
    · exact False.elim ((hxy.trans hyz).ne heq.symm)
    · exact False.elim (hyz.ne heq.symm)
    · rfl
  refine isARVertex_of_injOn_of_hasDistinctSubsetSums hinj ?_
  rw [image_triple_eq (incidentEdges G v) hinc (fun e ↦ f e)]
  exact Finset.hasDistinctSubsetSums_triple_of_lt hx hxy hyz hne

end DegreeThreeCriterion

end Papers.arxiv_2502_19182
