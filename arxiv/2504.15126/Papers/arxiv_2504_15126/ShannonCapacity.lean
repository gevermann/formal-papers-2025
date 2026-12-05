module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Topological persistence of
   configuration spaces and independence complexes for digraphs", arXiv:2504.15126,
   https://arxiv.org/abs/2504.15126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2504_15126.StrongProducts
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

import Mathlib.Analysis.Subadditive

/-!
# Double-Persistent Independence Numbers and Shannon Capacities of Digraphs

Formalization of Section 5.2 (`\label{s-5}`, Propositions 5.8–5.10) of Shiquan Ren, *Topological
persistence of configuration spaces and independence complexes for digraphs* (`arXiv:2504.15126`),
under standard Lean axioms on canonical `Digraph`, `SimpleGraph`, and `AbstractSimplicialComplex`
carriers.

## Main declarations

- **Double-persistent independence numbers and Shannon capacities (Section 5.2)**:
  - `Papers.«arxiv-2504.15126».simplicialMaxCard`,
    `Papers.«arxiv-2504.15126».simplicialMaxCard_eq_dimension_add_one`,
    `Papers.«arxiv-2504.15126».digraphConstraintIndepNum`,
    `Papers.«arxiv-2504.15126».graphConstraintIndepNum`,
    `Papers.«arxiv-2504.15126».graphConstraintIndepNum_one_top`,
    `Papers.«arxiv-2504.15126».graphPersistentShannonCapacity`,
    `Papers.«arxiv-2504.15126».digraphPersistentShannonCapacity`,
    `Papers.«arxiv-2504.15126».graphPersistentShannonCapacity_one_top`,
    `Papers.«arxiv-2504.15126».tendsto_graphConstraintIndepNum_strongPow_rpow`,
    `Papers.«arxiv-2504.15126».tendsto_digraphConstraintIndepNum_strongPow_rpow`
  - `Papers.«arxiv-2504.15126».strongPow_underlying_indep_persistence_top`,
    `Papers.«arxiv-2504.15126».strongPow_underlying_indep_one_positive`,
    `Papers.«arxiv-2504.15126».strongPow_underlying_indep_one_counterexamples`,
    `Papers.«arxiv-2504.15126».persistentShannonCapacity_top_bounds`,
    `Papers.«arxiv-2504.15126».persistentShannonCapacity_eq_of_isSymmetric`,
    `Papers.«arxiv-2504.15126».cyclicDigraph_three_shannonCapacity_counterexample`,
    `Papers.«arxiv-2504.15126».graphPersistentShannonCapacity_le_of_immersion`,
    `Papers.«arxiv-2504.15126».graphPersistentShannonCapacity_le_of_embedding`,
    `Papers.«arxiv-2504.15126».digraphPersistentShannonCapacity_le_of_directedImmersion`,
    `Papers.«arxiv-2504.15126».digraphPersistentShannonCapacity_le_of_directedEmbedding`,
    `Papers.«arxiv-2504.15126».cyclicDigraphThreeToTop_shannonCapacity_counterexample`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`, Section 5.2):
  - `\label{eq-000x1}`, `\label{eq-100x1}`: double-persistent independence numbers and Shannon
    capacities for simple graphs and digraphs, together with their Fekete limit theorems at `m = ⊤`.
  - `\label{pr-25-apr-12-sha1}`, `\label{pr-25-apr-12-sha5}`, `\label{pr-25-apr-shan-98}`:
    underlying-graph bounds, symmetric-digraph equalities, and geodesic monotonicity.
-/

public section

namespace Papers.arxiv_2504_15126

open Function Filter
open scoped SimpleGraph Topology
open PreAbstractSimplicialComplex (SimplicialMap SimplicialEquiv)

/-! ### 1. Double-Persistent Independence Numbers and Shannon Capacities (Section 5.2) -/

section PersistentIndepNumAndCapacity
variable {V V' W : Type*}

private lemma graph_edist_anti {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (u v : V) :
    G₂.edist u v ≤ G₁.edist u v := by
  rw [← edist_toDigraph, ← edist_toDigraph]
  exact Digraph.edist_anti (fun _ _ hadj ↦ h hadj) u v

private lemma graph_iso_edist_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (u v : V) : G₂.edist (e u) (e v) = G₁.edist u v := by
  rw [← edist_toDigraph, ← edist_toDigraph]
  let eD : G₁.toDigraph.Iso G₂.toDigraph :=
    { toEquiv := e.toEquiv, map_rel_iff' := e.map_rel_iff' }
  exact eD.edist_eq u v

private def digraphIsoToSimpleGraphIso {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) :
    D₁.toSimpleGraphInclusive ≃g D₂.toSimpleGraphInclusive where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg e heq),
        h.imp e.map_rel_iff.mp e.map_rel_iff.mp⟩,
      fun ⟨hne, h⟩ ↦ ⟨e.injective.ne hne, h.imp e.map_rel_iff.mpr e.map_rel_iff.mpr⟩⟩

private def strongPowMulEquiv (V : Type*) (p q : ℕ) :
    (Fin (p * q) → V) ≃ (Fin p → Fin q → V) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl V)).trans
    (Equiv.curry (Fin p) (Fin q) V)

private def digraphIsoStrongPowMul (D : Digraph V) (p q : ℕ) :
    (D.strongPow (p * q)).Iso ((D.strongPow q).strongPow p) where
  toEquiv := strongPowMulEquiv V p q
  map_rel_iff' {f g} := by
    let e := strongPowMulEquiv V p q
    change ((D.strongPow q).strongPow p).Adj (e f) (e g) ↔ (D.strongPow (p * q)).Adj f g
    simp only [Digraph.strongPow_adj, ne_eq, e.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ ?_
    have hrow : ∀ i : Fin p,
        (e f i = e g i ∨ e f i ≠ e g i ∧ ∀ j : Fin q,
            e f i j = e g i j ∨ D.Adj (e f i j) (e g i j)) ↔
          ∀ j : Fin q,
            f (finProdFinEquiv (i, j)) = g (finProdFinEquiv (i, j)) ∨
              D.Adj (f (finProdFinEquiv (i, j))) (g (finProdFinEquiv (i, j))) := fun i ↦
      ⟨fun h j ↦ h.elim (fun heq ↦ .inl (congrFun heq j)) (fun ⟨_, hj⟩ ↦ hj j),
        fun h ↦ by
          by_cases heq : e f i = e g i
          · exact .inl heq
          · exact .inr ⟨heq, h⟩⟩
    simp_rw [hrow]
    refine ⟨fun h k ↦ ?_, fun hk i j ↦ hk _⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact h i j

private def graphIsoStrongPowMul (G : SimpleGraph V) (p q : ℕ) :
    G.strongPow (p * q) ≃g (G.strongPow q).strongPow p where
  toEquiv := strongPowMulEquiv V p q
  map_rel_iff' {f g} := by
    have h := (digraphIsoStrongPowMul G.toDigraph p q).map_rel_iff (a := f) (b := g)
    change ((G.toDigraph.strongPow q).strongPow p).Adj
        (strongPowMulEquiv V p q f) (strongPowMulEquiv V p q g) ↔
        (G.toDigraph.strongPow (p * q)).Adj f g at h
    rw [Digraph.toDigraph_strongPow, Digraph.toDigraph_strongPow,
      Digraph.toDigraph_strongPow] at h
    exact h

/-- Maximum vertex cardinality of a face in an abstract simplicial complex `K` (`0` when `V` is
empty or unbounded, and equal to `K.dimension + 1` when `V` is finite and nonempty). -/
noncomputable def simplicialMaxCard (K : AbstractSimplicialComplex V) : ℕ :=
  sSup {k : ℕ | ∃ σ ∈ K, σ.card = k}

theorem simplicialMaxCard_def (K : AbstractSimplicialComplex V) :
    simplicialMaxCard K = sSup {k : ℕ | ∃ σ ∈ K, σ.card = k} := by rfl

private lemma bddAbove_simplicialMaxCard_set [Finite V] (K : AbstractSimplicialComplex V) :
    BddAbove {k : ℕ | ∃ σ ∈ K, σ.card = k} := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨σ, -, rfl⟩
  exact σ.card_le_univ

/-- Every face of `K` has cardinality at most `simplicialMaxCard K`. -/
theorem card_le_simplicialMaxCard [Finite V] {K : AbstractSimplicialComplex V} {σ : Finset V}
    (hσ : σ ∈ K) : σ.card ≤ simplicialMaxCard K :=
  le_csSup (bddAbove_simplicialMaxCard_set K) ⟨σ, hσ, rfl⟩

/-- Upper-bound characterization of `simplicialMaxCard K`. -/
theorem simplicialMaxCard_le_iff [Finite V] {K : AbstractSimplicialComplex V} {k : ℕ} :
    simplicialMaxCard K ≤ k ↔ ∀ σ ∈ K, σ.card ≤ k := by
  refine ⟨fun h σ hσ ↦ (card_le_simplicialMaxCard hσ).trans h, fun h ↦ ?_⟩
  by_cases hne : ({m : ℕ | ∃ σ ∈ K, σ.card = m}).Nonempty
  · exact csSup_le hne fun m ⟨σ, hσ, hm⟩ ↦ hm ▸ h σ hσ
  · rw [simplicialMaxCard_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le k

/-- On a nonempty finite vertex type, `simplicialMaxCard K` is attained by some face of `K`. -/
theorem exists_face_card_eq_simplicialMaxCard [Finite V] [Nonempty V]
    (K : AbstractSimplicialComplex V) :
    ∃ σ ∈ K, σ.card = simplicialMaxCard K := by
  have hne : ({k : ℕ | ∃ σ ∈ K, σ.card = k}).Nonempty :=
    ⟨1, {Classical.arbitrary V}, K.singleton_mem _, Finset.card_singleton _⟩
  exact Nat.sSup_mem hne (bddAbove_simplicialMaxCard_set K)

/-- `simplicialMaxCard K` is bounded above by `Nat.card V`. -/
theorem simplicialMaxCard_le_card [Finite V] (K : AbstractSimplicialComplex V) :
    simplicialMaxCard K ≤ Nat.card V := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, simplicialMaxCard_le_iff]
  exact fun σ _ ↦ σ.card_le_univ

/-- On a nonempty finite vertex type, every abstract simplicial complex has `simplicialMaxCard ≥ 1`.
-/
theorem one_le_simplicialMaxCard [Finite V] [Nonempty V] (K : AbstractSimplicialComplex V) :
    1 ≤ simplicialMaxCard K := by
  have h1 := card_le_simplicialMaxCard (K.singleton_mem (Classical.arbitrary V))
  simpa using h1

/-- On an empty vertex type, `simplicialMaxCard K = 0`. -/
@[simp] theorem simplicialMaxCard_of_isEmpty [IsEmpty V] (K : AbstractSimplicialComplex V) :
    simplicialMaxCard K = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using simplicialMaxCard_le_card K)

/-- On a nonempty finite vertex type, `simplicialMaxCard K` equals `K.dimension + 1` in
`WithBot ℕ∞`. -/
theorem simplicialMaxCard_eq_dimension_add_one [Finite V] [Nonempty V]
    (K : AbstractSimplicialComplex V) :
    ((simplicialMaxCard K : ℕ) : WithBot ℕ∞) = K.dimension + 1 := by
  have h1 : 1 ≤ simplicialMaxCard K := one_le_simplicialMaxCard K
  have hdim : K.dimension = ((simplicialMaxCard K - 1 : ℕ) : WithBot ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rw [AbstractSimplicialComplex.dimension_le_iff]
      intro σ hσ
      exact_mod_cast Nat.sub_le_sub_right (card_le_simplicialMaxCard hσ) 1
    · obtain ⟨σ, hσ, hcard⟩ := exists_face_card_eq_simplicialMaxCard K
      simpa [hcard] using AbstractSimplicialComplex.le_dimension hσ
  rw [hdim]
  norm_cast
  omega

/-- `simplicialMaxCard` is monotone under subcomplex inclusion. -/
theorem simplicialMaxCard_mono [Finite V] {K L : AbstractSimplicialComplex V} (h : K ≤ L) :
    simplicialMaxCard K ≤ simplicialMaxCard L :=
  simplicialMaxCard_le_iff.mpr fun _ hσ ↦ card_le_simplicialMaxCard (h hσ)

/-- A simplicial map that is injective on every face cannot decrease `simplicialMaxCard`. -/
theorem simplicialMaxCard_le_of_injOn [Finite V] [Finite V'] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex V'}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ σ ∈ K, Set.InjOn f (σ : Set V)) :
    simplicialMaxCard K ≤ simplicialMaxCard L := by
  rw [simplicialMaxCard_le_iff]
  intro σ hσ
  have hmem : σ.image f ∈ L :=
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp
      (f.map_face (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hσ))
  rw [← Finset.card_image_of_injOn (hf σ hσ)]
  exact card_le_simplicialMaxCard hmem

/-- Simplicial equivalences preserve `simplicialMaxCard`. -/
theorem SimplicialEquiv.simplicialMaxCard_eq [Finite V] [Finite V']
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex V'}
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    simplicialMaxCard K = simplicialMaxCard L := by
  classical
  exact le_antisymm
    (simplicialMaxCard_le_of_injOn e.toSimplicialMap fun _ _ ↦ (EquivLike.injective e).injOn)
    (simplicialMaxCard_le_of_injOn e.symm.toSimplicialMap
      fun _ _ ↦ (EquivLike.injective e.symm).injOn)

/-- Double-persistent independence number `\alpha(\vec G, n/2, m/2)` of a digraph `D`. -/
noncomputable def digraphConstraintIndepNum (D : Digraph V) (n : ℕ) (m : ℕ∞) : ℕ :=
  simplicialMaxCard (digraphConstraintIndepComplex D n m)

theorem digraphConstraintIndepNum_def (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    digraphConstraintIndepNum D n m =
      simplicialMaxCard (digraphConstraintIndepComplex D n m) := by rfl

/-- Double-persistent independence number `\alpha(G, n/2, m/2)` of a simple graph `G`. -/
noncomputable def graphConstraintIndepNum (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) : ℕ :=
  simplicialMaxCard (graphConstraintIndepComplex G n m)

theorem graphConstraintIndepNum_def (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    graphConstraintIndepNum G n m =
      simplicialMaxCard (graphConstraintIndepComplex G n m) := by rfl

@[simp] theorem digraphConstraintIndepNum_toDigraph (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    digraphConstraintIndepNum G.toDigraph n m = graphConstraintIndepNum G n m := by
  rw [digraphConstraintIndepNum_def, graphConstraintIndepNum_def,
    digraphConstraintIndepComplex_toDigraph]

@[simp] theorem digraphConstraintIndepNum_of_isEmpty (D : Digraph V) [IsEmpty V]
    (n : ℕ) (m : ℕ∞) : digraphConstraintIndepNum D n m = 0 :=
  simplicialMaxCard_of_isEmpty _

@[simp] theorem graphConstraintIndepNum_of_isEmpty (G : SimpleGraph V) [IsEmpty V]
    (n : ℕ) (m : ℕ∞) : graphConstraintIndepNum G n m = 0 :=
  simplicialMaxCard_of_isEmpty _

theorem digraphConstraintIndepNum_le_card (D : Digraph V) [Finite V] (n : ℕ) (m : ℕ∞) :
    digraphConstraintIndepNum D n m ≤ Nat.card V :=
  simplicialMaxCard_le_card _

theorem graphConstraintIndepNum_le_card (G : SimpleGraph V) [Finite V] (n : ℕ) (m : ℕ∞) :
    graphConstraintIndepNum G n m ≤ Nat.card V :=
  simplicialMaxCard_le_card _

theorem one_le_digraphConstraintIndepNum (D : Digraph V) [Finite V] [Nonempty V]
    (n : ℕ) (m : ℕ∞) : 1 ≤ digraphConstraintIndepNum D n m :=
  one_le_simplicialMaxCard _

theorem one_le_graphConstraintIndepNum (G : SimpleGraph V) [Finite V] [Nonempty V]
    (n : ℕ) (m : ℕ∞) : 1 ≤ graphConstraintIndepNum G n m :=
  one_le_simplicialMaxCard _

theorem digraphConstraintIndepNum_eq_dimension_add_one (D : Digraph V) [Finite V] [Nonempty V]
    (n : ℕ) (m : ℕ∞) :
    ((digraphConstraintIndepNum D n m : ℕ) : WithBot ℕ∞) =
      (digraphConstraintIndepComplex D n m).dimension + 1 :=
  simplicialMaxCard_eq_dimension_add_one _

theorem graphConstraintIndepNum_eq_dimension_add_one (G : SimpleGraph V) [Finite V] [Nonempty V]
    (n : ℕ) (m : ℕ∞) :
    ((graphConstraintIndepNum G n m : ℕ) : WithBot ℕ∞) =
      (graphConstraintIndepComplex G n m).dimension + 1 :=
  simplicialMaxCard_eq_dimension_add_one _

/-- At `(n, m) = (1, ⊤)`, `graphConstraintIndepNum G 1 ⊤` coincides with `G.indepNum`. -/
@[simp] theorem graphConstraintIndepNum_one_top (G : SimpleGraph V) [Finite V] :
    graphConstraintIndepNum G 1 ⊤ = G.indepNum := by
  rw [graphConstraintIndepNum_def, graphConstraintIndepComplex_one_top]
  refine le_antisymm ?_ ?_
  · rw [simplicialMaxCard_le_iff]
    intro σ hσ
    exact (SimpleGraph.mem_indepComplex_iff.mp hσ).2.card_le_indepNum
  · by_cases hne : Nonempty V
    · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
      have hpos : 0 < s.card := by
        rw [hs.card_eq]
        exact G.one_le_indepNum
      have hmem : s ∈ G.indepComplex :=
        SimpleGraph.mem_indepComplex_iff.mpr ⟨Finset.card_pos.mp hpos, hs.isIndepSet⟩
      exact hs.card_eq ▸ card_le_simplicialMaxCard hmem
    · have : IsEmpty V := not_nonempty_iff.mp hne
      rw [G.indepNum_of_isEmpty]
      exact Nat.zero_le _

private def digraphIsoToIndepEquiv {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂)
    (n : ℕ) (m : ℕ∞) :
    SimplicialEquiv (digraphConstraintIndepComplex D₁ n m).toPreAbstractSimplicialComplex
      (digraphConstraintIndepComplex D₂ n m).toPreAbstractSimplicialComplex where
  toEquiv := e.toEquiv
  map_mem_iff' σ := by
    change σ.map e.toEquiv.toEmbedding ∈ digraphConstraintIndepComplex D₂ n m ↔
      σ ∈ digraphConstraintIndepComplex D₁ n m
    have hed : ∀ u v : V, symmEdist D₂ (e u) (e v) = symmEdist D₁ u v := fun u v ↦ by
      rw [symmEdist_def, symmEdist_def, e.edist_eq u v, e.edist_eq v u]
    simp only [mem_digraphConstraintIndepComplex_iff, Finset.map_nonempty, Finset.mem_map]
    refine and_congr_right fun _ ↦ ⟨fun h u hu v hv huv ↦ ?_, fun h u' ⟨u, hu, hu'⟩ v'
        ⟨v, hv, hv'⟩ huv' ↦ ?_⟩
    · simpa [hed] using h (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩ (e.injective.ne huv)
    · subst hu' hv'
      simpa [hed] using h u hu v hv fun eq ↦ huv' (congrArg e eq)

private def graphIsoToIndepEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (n : ℕ) (m : ℕ∞) :
    SimplicialEquiv (graphConstraintIndepComplex G₁ n m).toPreAbstractSimplicialComplex
      (graphConstraintIndepComplex G₂ n m).toPreAbstractSimplicialComplex where
  toEquiv := e.toEquiv
  map_mem_iff' σ := by
    change σ.map e.toEquiv.toEmbedding ∈ graphConstraintIndepComplex G₂ n m ↔
      σ ∈ graphConstraintIndepComplex G₁ n m
    simp only [mem_graphConstraintIndepComplex_iff, Finset.map_nonempty, Finset.mem_map]
    refine and_congr_right fun _ ↦ ⟨fun h u hu v hv huv ↦ ?_, fun h u' ⟨u, hu, hu'⟩ v'
        ⟨v, hv, hv'⟩ huv' ↦ ?_⟩
    · simpa [graph_iso_edist_eq e] using
        h (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩ (e.injective.ne huv)
    · subst hu' hv'
      simpa [graph_iso_edist_eq e] using h u hu v hv fun eq ↦ huv' (congrArg e eq)

theorem digraphConstraintIndepNum_eq_of_iso [Finite V] [Finite W] {D₁ : Digraph V} {D₂ : Digraph W}
    (e : D₁.Iso D₂) (n : ℕ) (m : ℕ∞) :
    digraphConstraintIndepNum D₁ n m = digraphConstraintIndepNum D₂ n m :=
  SimplicialEquiv.simplicialMaxCard_eq (digraphIsoToIndepEquiv e n m)

theorem graphConstraintIndepNum_eq_of_iso [Finite V] [Finite W] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (n : ℕ) (m : ℕ∞) :
    graphConstraintIndepNum G₁ n m = graphConstraintIndepNum G₂ n m :=
  SimplicialEquiv.simplicialMaxCard_eq (graphIsoToIndepEquiv e n m)

private lemma graphConstraintIndepNum_strongPow_mono [Finite V] (G : SimpleGraph V)
    (n : ℕ) (m : ℕ∞) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hle : p₁ ≤ p₂) :
    graphConstraintIndepNum (G.strongPow p₁) n m ≤
      graphConstraintIndepNum (G.strongPow p₂) n m := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let emb : (Fin p₁ → V) → (Fin p₂ → V) := fun f i ↦
      if hi : i.1 < p₁ then f ⟨i.1, hi⟩ else v₀
    have hemb_inj : Injective emb := fun f g hfg ↦ funext fun j ↦ by
      have hj := congrFun hfg ⟨j.1, lt_of_lt_of_le j.2 hle⟩
      simpa [emb, j.2] using hj
    have hemb_dist : ∀ f g : Fin p₁ → V,
        (G.strongPow p₂).edist (emb f) (emb g) = (G.strongPow p₁).edist f g := fun f g ↦ by
      rw [edist_graphStrongPow, edist_graphStrongPow]
      refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun j ↦ ?_)
      · by_cases hi : i.1 < p₁
        · simp only [emb, hi, ↓reduceDIte]
          exact le_iSup (fun j : Fin p₁ ↦ G.edist (f j) (g j)) ⟨i.1, hi⟩
        · simp only [emb, hi, ↓reduceDIte, SimpleGraph.edist_self]
          exact bot_le
      · have hjeq : G.edist (emb f ⟨j.1, lt_of_lt_of_le j.2 hle⟩)
            (emb g ⟨j.1, lt_of_lt_of_le j.2 hle⟩) = G.edist (f j) (g j) := by
          simp [emb, j.2]
        exact hjeq.symm.trans_le
          (le_iSup (fun i : Fin p₂ ↦ G.edist (emb f i) (emb g i)) ⟨j.1, lt_of_lt_of_le j.2 hle⟩)
    let smap : SimplicialMap
        (graphConstraintIndepComplex (G.strongPow p₁) n m).toPreAbstractSimplicialComplex
        (graphConstraintIndepComplex (G.strongPow p₂) n m).toPreAbstractSimplicialComplex :=
      { toFun := emb
        map_face' := fun σ hσ ↦ by
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            mem_graphConstraintIndepComplex_iff] at hσ ⊢
          refine ⟨hσ.1.image emb, fun u' hu' v' hv' huv' ↦ ?_⟩
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
          rw [hemb_dist]
          exact hσ.2 u hu v hv fun h ↦ huv' (congrArg emb h) }
    exact simplicialMaxCard_le_of_injOn smap fun _ _ ↦ hemb_inj.injOn
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (Fin p₁ → V) := ⟨fun f ↦ IsEmpty.false (f ⟨0, hp₁⟩)⟩
    rw [graphConstraintIndepNum_of_isEmpty (G.strongPow p₁)]
    exact Nat.zero_le _

/-- Double-persistent Shannon capacity `c(G, n/2, m/2)` of a simple graph `G`
(`\label{eq-000x1}`). -/
noncomputable def graphPersistentShannonCapacity (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) : ℝ :=
  Filter.limsup
    (fun p : ℕ ↦ (graphConstraintIndepNum (G.strongPow p) n m : ℝ) ^ (1 / (p : ℝ)))
    Filter.atTop

theorem graphPersistentShannonCapacity_def (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    graphPersistentShannonCapacity G n m =
      Filter.limsup
        (fun p : ℕ ↦ (graphConstraintIndepNum (G.strongPow p) n m : ℝ) ^ (1 / (p : ℝ)))
        Filter.atTop := by rfl

/-- Double-persistent Shannon capacity `c(\vec G, n/2, m/2)` of a digraph `D`
(`\label{eq-100x1}`). -/
noncomputable def digraphPersistentShannonCapacity (D : Digraph V) (n : ℕ) (m : ℕ∞) : ℝ :=
  Filter.limsup
    (fun p : ℕ ↦ (digraphConstraintIndepNum (D.strongPow p) n m : ℝ) ^ (1 / (p : ℝ)))
    Filter.atTop

theorem digraphPersistentShannonCapacity_def (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    digraphPersistentShannonCapacity D n m =
      Filter.limsup
        (fun p : ℕ ↦ (digraphConstraintIndepNum (D.strongPow p) n m : ℝ) ^ (1 / (p : ℝ)))
        Filter.atTop := by rfl

@[simp] theorem digraphPersistentShannonCapacity_toDigraph (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    digraphPersistentShannonCapacity G.toDigraph n m = graphPersistentShannonCapacity G n m := by
  simp only [digraphPersistentShannonCapacity_def, graphPersistentShannonCapacity_def,
    Digraph.toDigraph_strongPow, digraphConstraintIndepNum_toDigraph]

private lemma rpow_inv_le_of_le_pow {a C p : ℕ} (hp : 1 ≤ p) (h : a ≤ C ^ p) :
    (a : ℝ) ^ (1 / (p : ℝ)) ≤ (C : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcast : (a : ℝ) ≤ (C : ℝ) ^ p := by exact_mod_cast h
  calc (a : ℝ) ^ (1 / (p : ℝ))
      ≤ ((C : ℝ) ^ p) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg a) hcast (by positivity)
    _ = (C : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg C),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma isBoundedUnder_seq_of_le_pow {a : ℕ → ℕ} {C : ℕ} (h : ∀ p, 1 ≤ p → a p ≤ C ^ p) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun p : ℕ ↦ (a p : ℝ) ^ (1 / (p : ℝ))) :=
  ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ rpow_inv_le_of_le_pow hp (h p hp)⟩⟩

private lemma isCoboundedUnder_seq_nonneg (a : ℕ → ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun p : ℕ ↦ (a p : ℝ) ^ (1 / (p : ℝ))) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg (a p)) _

theorem isBoundedUnder_graphPersistentShannonCapacity (G : SimpleGraph V) [Finite V]
    (n : ℕ) (m : ℕ∞) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ (graphConstraintIndepNum (G.strongPow p) n m : ℝ) ^ (1 / (p : ℝ))) :=
  isBoundedUnder_seq_of_le_pow (C := Nat.card V) fun p _ ↦ by
    have := Fintype.ofFinite V
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      graphConstraintIndepNum_le_card (G.strongPow p) n m

theorem isCoboundedUnder_graphPersistentShannonCapacity (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ (graphConstraintIndepNum (G.strongPow p) n m : ℝ) ^ (1 / (p : ℝ))) :=
  isCoboundedUnder_seq_nonneg _

theorem isBoundedUnder_digraphPersistentShannonCapacity (D : Digraph V) [Finite V]
    (n : ℕ) (m : ℕ∞) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ (digraphConstraintIndepNum (D.strongPow p) n m : ℝ) ^ (1 / (p : ℝ))) :=
  isBoundedUnder_seq_of_le_pow (C := Nat.card V) fun p _ ↦ by
    have := Fintype.ofFinite V
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      digraphConstraintIndepNum_le_card (D.strongPow p) n m

theorem isCoboundedUnder_digraphPersistentShannonCapacity (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ (digraphConstraintIndepNum (D.strongPow p) n m : ℝ) ^ (1 / (p : ℝ))) :=
  isCoboundedUnder_seq_nonneg _

theorem graphPersistentShannonCapacity_nonneg (G : SimpleGraph V) [Finite V] (n : ℕ) (m : ℕ∞) :
    0 ≤ graphPersistentShannonCapacity G n m :=
  Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).frequently
    (isBoundedUnder_graphPersistentShannonCapacity G n m)

theorem digraphPersistentShannonCapacity_nonneg (D : Digraph V) [Finite V] (n : ℕ) (m : ℕ∞) :
    0 ≤ digraphPersistentShannonCapacity D n m :=
  Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).frequently
    (isBoundedUnder_digraphPersistentShannonCapacity D n m)

theorem graphPersistentShannonCapacity_le_card (G : SimpleGraph V) [Finite V] (n : ℕ) (m : ℕ∞) :
    graphPersistentShannonCapacity G n m ≤ Nat.card V := by
  refine Filter.limsup_le_of_le (isCoboundedUnder_graphPersistentShannonCapacity G n m)
    (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ rpow_inv_le_of_le_pow hp ?_⟩)
  have := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    graphConstraintIndepNum_le_card (G.strongPow p) n m

theorem digraphPersistentShannonCapacity_le_card (D : Digraph V) [Finite V] (n : ℕ) (m : ℕ∞) :
    digraphPersistentShannonCapacity D n m ≤ Nat.card V := by
  refine Filter.limsup_le_of_le (isCoboundedUnder_digraphPersistentShannonCapacity D n m)
    (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ rpow_inv_le_of_le_pow hp ?_⟩)
  have := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    digraphConstraintIndepNum_le_card (D.strongPow p) n m

theorem one_le_graphPersistentShannonCapacity (G : SimpleGraph V) [Finite V] [Nonempty V]
    (n : ℕ) (m : ℕ∞) : 1 ≤ graphPersistentShannonCapacity G n m := by
  refine Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall fun p ↦ ?_).frequently
    (isBoundedUnder_graphPersistentShannonCapacity G n m)
  have : Nonempty (Fin p → V) := ⟨fun _ ↦ Classical.arbitrary V⟩
  have h1 : (1 : ℝ) ≤ (graphConstraintIndepNum (G.strongPow p) n m : ℝ) := by
    exact_mod_cast one_le_graphConstraintIndepNum (G.strongPow p) n m
  exact Real.one_le_rpow h1 (by positivity)

theorem one_le_digraphPersistentShannonCapacity (D : Digraph V) [Finite V] [Nonempty V]
    (n : ℕ) (m : ℕ∞) : 1 ≤ digraphPersistentShannonCapacity D n m := by
  refine Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall fun p ↦ ?_).frequently
    (isBoundedUnder_digraphPersistentShannonCapacity D n m)
  have : Nonempty (Fin p → V) := ⟨fun _ ↦ Classical.arbitrary V⟩
  have h1 : (1 : ℝ) ≤ (digraphConstraintIndepNum (D.strongPow p) n m : ℝ) := by
    exact_mod_cast one_le_digraphConstraintIndepNum (D.strongPow p) n m
  exact Real.one_le_rpow h1 (by positivity)

@[simp] theorem graphPersistentShannonCapacity_of_isEmpty (G : SimpleGraph V) [IsEmpty V]
    (n : ℕ) (m : ℕ∞) : graphPersistentShannonCapacity G n m = 0 :=
  le_antisymm (by simpa using graphPersistentShannonCapacity_le_card G n m)
    (graphPersistentShannonCapacity_nonneg G n m)

@[simp] theorem digraphPersistentShannonCapacity_of_isEmpty (D : Digraph V) [IsEmpty V]
    (n : ℕ) (m : ℕ∞) : digraphPersistentShannonCapacity D n m = 0 :=
  le_antisymm (by simpa using digraphPersistentShannonCapacity_le_card D n m)
    (digraphPersistentShannonCapacity_nonneg D n m)

/-- At `(n, m) = (1, ⊤)`, `graphPersistentShannonCapacity G 1 ⊤` coincides with the classical
Shannon zero-error capacity `G.shannonCapacity`. -/
@[simp] theorem graphPersistentShannonCapacity_one_top (G : SimpleGraph V) [Finite V] :
    graphPersistentShannonCapacity G 1 ⊤ = G.shannonCapacity := by
  rw [graphPersistentShannonCapacity_def]
  simp only [graphConstraintIndepNum_one_top]
  exact G.tendsto_indepNum_strongPow_rpow_shannonCapacity.limsup_eq

/-- Supermultiplicativity of `graphConstraintIndepNum` across strong powers at `m = ⊤`. -/
theorem graphConstraintIndepNum_strongPow_mul_le (G : SimpleGraph V) [Finite V]
    (n p₁ p₂ : ℕ) :
    graphConstraintIndepNum (G.strongPow p₁) n ⊤ * graphConstraintIndepNum (G.strongPow p₂) n ⊤ ≤
      graphConstraintIndepNum (G.strongPow (p₁ + p₂)) n ⊤ := by
  classical
  rw [graphConstraintIndepNum_eq_of_iso (SimpleGraph.Iso.strongPowAdd G p₁ p₂)]
  by_cases h1 : Nonempty (Fin p₁ → V)
  · by_cases h2 : Nonempty (Fin p₂ → V)
    · obtain ⟨σ₁, hσ₁, hc₁⟩ :=
        exists_face_card_eq_simplicialMaxCard (graphConstraintIndepComplex (G.strongPow p₁) n ⊤)
      obtain ⟨σ₂, hσ₂, hc₂⟩ :=
        exists_face_card_eq_simplicialMaxCard (graphConstraintIndepComplex (G.strongPow p₂) n ⊤)
      have hprod : σ₁ ×ˢ σ₂ ∈
          graphConstraintIndepComplex (G.strongPow p₁ ⊠ G.strongPow p₂) n ⊤ := by
        rw [mem_graphConstraintIndepComplex_iff] at hσ₁ hσ₂ ⊢
        refine ⟨hσ₁.1.product hσ₂.1, fun u hu v hv huv ↦ ⟨?_, le_top⟩⟩
        rw [Finset.mem_product] at hu hv
        rw [edist_graphStrongProd]
        by_cases hfst : u.1 = v.1
        · have hsnd : u.2 ≠ v.2 := fun hs ↦ huv (Prod.ext hfst hs)
          exact (hσ₂.2 u.2 hu.2 v.2 hv.2 hsnd).1.trans_le (le_max_right _ _)
        · exact (hσ₁.2 u.1 hu.1 v.1 hv.1 hfst).1.trans_le (le_max_left _ _)
      have hcard := card_le_simplicialMaxCard hprod
      simpa [graphConstraintIndepNum_def, Finset.card_product, hc₁, hc₂] using hcard
    · have : IsEmpty (Fin p₂ → V) := not_nonempty_iff.mp h2
      rw [graphConstraintIndepNum_of_isEmpty (G.strongPow p₂), mul_zero]
      exact Nat.zero_le _
  · have : IsEmpty (Fin p₁ → V) := not_nonempty_iff.mp h1
    rw [graphConstraintIndepNum_of_isEmpty (G.strongPow p₁), zero_mul]
    exact Nat.zero_le _

/-- Supermultiplicativity of `digraphConstraintIndepNum` across strong powers at `m = ⊤`. -/
theorem digraphConstraintIndepNum_strongPow_mul_le (D : Digraph V) [Finite V]
    (n p₁ p₂ : ℕ) :
    digraphConstraintIndepNum (D.strongPow p₁) n ⊤ *
        digraphConstraintIndepNum (D.strongPow p₂) n ⊤ ≤
      digraphConstraintIndepNum (D.strongPow (p₁ + p₂)) n ⊤ := by
  classical
  rw [digraphConstraintIndepNum_eq_of_iso (Digraph.Iso.strongPowAdd D p₁ p₂)]
  by_cases h1 : Nonempty (Fin p₁ → V)
  · by_cases h2 : Nonempty (Fin p₂ → V)
    · obtain ⟨σ₁, hσ₁, hc₁⟩ :=
        exists_face_card_eq_simplicialMaxCard (digraphConstraintIndepComplex (D.strongPow p₁) n ⊤)
      obtain ⟨σ₂, hσ₂, hc₂⟩ :=
        exists_face_card_eq_simplicialMaxCard (digraphConstraintIndepComplex (D.strongPow p₂) n ⊤)
      have hprod : σ₁ ×ˢ σ₂ ∈
          digraphConstraintIndepComplex ((D.strongPow p₁).strongProd (D.strongPow p₂)) n ⊤ := by
        rw [mem_digraphConstraintIndepComplex_iff] at hσ₁ hσ₂ ⊢
        refine ⟨hσ₁.1.product hσ₂.1, fun u hu v hv huv ↦ ⟨?_, le_top⟩⟩
        rw [Finset.mem_product] at hu hv
        refine lt_of_lt_of_le ?_
          (max_symmEdist_le_symmEdist_strongProd (D.strongPow p₁) (D.strongPow p₂) u v)
        by_cases hfst : u.1 = v.1
        · have hsnd : u.2 ≠ v.2 := fun hs ↦ huv (Prod.ext hfst hs)
          exact (hσ₂.2 u.2 hu.2 v.2 hv.2 hsnd).1.trans_le (le_max_right _ _)
        · exact (hσ₁.2 u.1 hu.1 v.1 hv.1 hfst).1.trans_le (le_max_left _ _)
      have hcard := card_le_simplicialMaxCard hprod
      simpa [digraphConstraintIndepNum_def, Finset.card_product, hc₁, hc₂] using hcard
    · have : IsEmpty (Fin p₂ → V) := not_nonempty_iff.mp h2
      rw [digraphConstraintIndepNum_of_isEmpty (D.strongPow p₂), mul_zero]
      exact Nat.zero_le _
  · have : IsEmpty (Fin p₁ → V) := not_nonempty_iff.mp h1
    rw [digraphConstraintIndepNum_of_isEmpty (D.strongPow p₁), zero_mul]
    exact Nat.zero_le _

private lemma tendsto_supermult_rpow_limsup {a : ℕ → ℕ} {C : ℕ}
    (hC : 1 ≤ C) (hge : ∀ p : ℕ, 1 ≤ a p) (hle : ∀ p : ℕ, a p ≤ C ^ p)
    (hmul : ∀ p₁ p₂ : ℕ, a p₁ * a p₂ ≤ a (p₁ + p₂)) :
    Filter.Tendsto (fun p : ℕ ↦ (a p : ℝ) ^ (1 / (p : ℝ))) Filter.atTop
      (𝓝 (Filter.limsup (fun p : ℕ ↦ (a p : ℝ) ^ (1 / (p : ℝ))) Filter.atTop)) := by
  let ar : ℕ → ℝ := fun p ↦ (a p : ℝ)
  have ha_pos : ∀ p : ℕ, 0 < ar p := fun p ↦ by
    dsimp only [ar]; exact Nat.cast_pos.mpr (hge p)
  let u : ℕ → ℝ := fun p ↦ (ar p)⁻¹
  have hu_nonneg : ∀ p : ℕ, 0 ≤ u p := fun p ↦ inv_nonneg.mpr (ha_pos p).le
  have hu_sub : Submultiplicative u := fun p₁ p₂ ↦ by
    have hmul' : ar p₁ * ar p₂ ≤ ar (p₁ + p₂) := by
      dsimp only [ar]; exact_mod_cast hmul p₁ p₂
    dsimp only [u]; rw [← mul_inv]
    exact inv_anti₀ (mul_pos (ha_pos p₁) (ha_pos p₂)) hmul'
  have hlim := hu_sub.tendsto_lim hu_nonneg
  have hlim_pos : 0 < hu_sub.lim := by
    have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
    have hle_lim : (C : ℝ)⁻¹ ≤ hu_sub.lim := by
      refine le_csInf ⟨u 1 ^ ((1 : ℕ) : ℝ)⁻¹, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨k, hk, rfl⟩
      have hrpow_le : ar k ^ (k : ℝ)⁻¹ ≤ (C : ℝ) := by
        simpa [one_div, ar] using rpow_inv_le_of_le_pow hk (hle k)
      have harpow_pos : 0 < ar k ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos (ha_pos k) _
      dsimp only [u]; rw [Real.inv_rpow (ha_pos k).le]
      exact inv_anti₀ harpow_pos hrpow_le
    exact (inv_pos.mpr hC_pos).trans_le hle_lim
  have hlim_inv : Filter.Tendsto (fun p : ℕ ↦ (u p ^ (p : ℝ)⁻¹)⁻¹) Filter.atTop
      (𝓝 hu_sub.lim⁻¹) := hlim.inv₀ hlim_pos.ne'
  have hseq_eq : (fun p : ℕ ↦ (u p ^ (p : ℝ)⁻¹)⁻¹) = fun p : ℕ ↦ (a p : ℝ) ^ (1 / (p : ℝ)) := by
    ext p
    simp only [u, ar, Real.inv_rpow (Nat.cast_nonneg (a p)), inv_inv, one_div]
  rw [hseq_eq] at hlim_inv
  rwa [hlim_inv.limsup_eq]

/-- Fekete limit theorem for `graphPersistentShannonCapacity` at `m = ⊤`: the `p`-th roots
`((graphConstraintIndepNum (G.strongPow p) n ⊤ : ℝ) ^ (1 / p))` converge to
`graphPersistentShannonCapacity G n ⊤`. -/
theorem tendsto_graphConstraintIndepNum_strongPow_rpow (G : SimpleGraph V) [Finite V] (n : ℕ) :
    Filter.Tendsto
      (fun p : ℕ ↦ (graphConstraintIndepNum (G.strongPow p) n ⊤ : ℝ) ^ (1 / (p : ℝ)))
      Filter.atTop (𝓝 (graphPersistentShannonCapacity G n ⊤)) := by
  by_cases hV : Nonempty V
  · have := Fintype.ofFinite V
    rw [graphPersistentShannonCapacity_def]
    exact tendsto_supermult_rpow_limsup (C := Fintype.card V) Fintype.card_pos
      (fun p ↦ by
        have : Nonempty (Fin p → V) := ⟨fun _ ↦ Classical.choice hV⟩
        exact one_le_graphConstraintIndepNum (G.strongPow p) n ⊤)
      (fun p ↦ by
        simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
          graphConstraintIndepNum_le_card (G.strongPow p) n ⊤)
      (graphConstraintIndepNum_strongPow_mul_le G n)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [graphPersistentShannonCapacity_of_isEmpty]
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
    have : IsEmpty (Fin p → V) := ⟨fun f ↦ IsEmpty.false (f ⟨0, hp⟩)⟩
    have hp_ne : (1 / (p : ℝ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp))
    dsimp only
    rw [graphConstraintIndepNum_of_isEmpty, Nat.cast_zero, Real.zero_rpow hp_ne]

/-- Fekete limit theorem for `digraphPersistentShannonCapacity` at `m = ⊤`: the `p`-th roots
`((digraphConstraintIndepNum (D.strongPow p) n ⊤ : ℝ) ^ (1 / p))` converge to
`digraphPersistentShannonCapacity D n ⊤`. -/
theorem tendsto_digraphConstraintIndepNum_strongPow_rpow (D : Digraph V) [Finite V] (n : ℕ) :
    Filter.Tendsto
      (fun p : ℕ ↦ (digraphConstraintIndepNum (D.strongPow p) n ⊤ : ℝ) ^ (1 / (p : ℝ)))
      Filter.atTop (𝓝 (digraphPersistentShannonCapacity D n ⊤)) := by
  by_cases hV : Nonempty V
  · have := Fintype.ofFinite V
    rw [digraphPersistentShannonCapacity_def]
    exact tendsto_supermult_rpow_limsup (C := Fintype.card V) Fintype.card_pos
      (fun p ↦ by
        have : Nonempty (Fin p → V) := ⟨fun _ ↦ Classical.choice hV⟩
        exact one_le_digraphConstraintIndepNum (D.strongPow p) n ⊤)
      (fun p ↦ by
        simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
          digraphConstraintIndepNum_le_card (D.strongPow p) n ⊤)
      (digraphConstraintIndepNum_strongPow_mul_le D n)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [digraphPersistentShannonCapacity_of_isEmpty]
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
    have : IsEmpty (Fin p → V) := ⟨fun f ↦ IsEmpty.false (f ⟨0, hp⟩)⟩
    have hp_ne : (1 / (p : ℝ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp))
    dsimp only
    rw [digraphConstraintIndepNum_of_isEmpty, Nat.cast_zero, Real.zero_rpow hp_ne]

end PersistentIndepNumAndCapacity

/-! ### 2. Underlying-Graph Bounds and Geodesic Monotonicity (Propositions 5.8–5.10) -/

section PropositionsFiveEightToTen
variable {V V' : Type*}

/-! #### Proposition 5.8 -/

theorem graphConstraintIndepComplex_strongPow_le_underlying (D : Digraph V) (p n : ℕ) :
    graphConstraintIndepComplex (D.toSimpleGraphInclusive.strongPow p) n ⊤ ≤
      graphConstraintIndepComplex (D.strongPow p).toSimpleGraphInclusive n ⊤ := fun _ hσ ↦
  mem_graphConstraintIndepComplex_iff.mpr
    ⟨(mem_graphConstraintIndepComplex_iff.mp hσ).1, fun u hu v hv huv ↦
      ⟨((mem_graphConstraintIndepComplex_iff.mp hσ).2 u hu v hv huv).1.trans_le
        (graph_edist_anti (toSimpleGraphInclusive_strongPow_le D p) u v), le_top⟩⟩

/-- Persistent simplicial embedding `Ind(G^{⊠p}, n/2, ∞) → Ind(π(D^{⊠p}), n/2, ∞)` from
Proposition 5.8(1) (`\label{pr-25-apr-12-sha1}`). -/
noncomputable def graphStrongPowToUnderlyingIndepMap [DecidableEq V] (D : Digraph V) (p n : ℕ) :
    SimplicialMap
      (graphConstraintIndepComplex
        (D.toSimpleGraphInclusive.strongPow p) n ⊤).toPreAbstractSimplicialComplex
      (graphConstraintIndepComplex
        (D.strongPow p).toSimpleGraphInclusive n ⊤).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (graphConstraintIndepComplex_strongPow_le_underlying D p n)

@[simp] theorem graphStrongPowToUnderlyingIndepMap_apply [DecidableEq V] (D : Digraph V) (p n : ℕ)
    (f : Fin p → V) : graphStrongPowToUnderlyingIndepMap D p n f = f := by
  rw [graphStrongPowToUnderlyingIndepMap, SimplicialMap.inclusion_apply]

/-- Proposition 5.8(1) (`\label{pr-25-apr-12-sha1}`, eq. 5.15): unconditional persistent simplicial
embeddings `Ind(G^{⊠p}, n/2, ∞) ↪ Ind(π(D^{⊠p}), n/2, ∞) ↪ Ind(D^{⊠p}, n/2, ∞)` commuting with
the lower-threshold inclusions `IndepInclLeft`. -/
theorem strongPow_underlying_indep_persistence_top [DecidableEq V] (D : Digraph V) (p : ℕ) :
    (∀ n, Injective (graphStrongPowToUnderlyingIndepMap D p n) ∧
      Injective (graphToDigraphIndepComplexMap (D.strongPow p) n)) ∧
    (∀ {n₁ n₂} (hn : n₁ ≤ n₂),
      (graphIndepInclLeft hn).comp (graphStrongPowToUnderlyingIndepMap D p n₂) =
        (graphStrongPowToUnderlyingIndepMap D p n₁).comp (graphIndepInclLeft hn)) ∧
    (∀ {n₁ n₂} (hn : n₁ ≤ n₂),
      (digraphIndepInclLeft hn).comp (graphToDigraphIndepComplexMap (D.strongPow p) n₂) =
        (graphToDigraphIndepComplexMap (D.strongPow p) n₁).comp (graphIndepInclLeft hn)) :=
  ⟨fun _ ↦ ⟨fun _ _ h ↦ by simpa using h, fun _ _ h ↦ by simpa using h⟩,
    fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp,
    fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp⟩

/-- Proposition 5.8(2) (`\label{pr-25-apr-12-sha1}`, first map and symmetric / `p = 1` cases):
the first embedding `Ind(D^{⊠p}, 1/2, m/2) ↪ Ind(π(D^{⊠p}), 1/2, m/2)` holds unconditionally,
all three complexes coincide for all `(n, m)` whenever `D` is symmetric, and
`Ind(π(D^{⊠1}), n/2, m/2) = Ind(G^{⊠1}, n/2, m/2)` holds unconditionally at `p = 1`. -/
theorem strongPow_underlying_indep_one_positive [DecidableEq V] (D : Digraph V) (p : ℕ) :
    (∀ m, Injective (digraphToGraphIndepComplexMap (D.strongPow p) m)) ∧
    (∀ {m₁ m₂} (hm : m₁ ≤ m₂),
      (graphIndepInclRight hm).comp (digraphToGraphIndepComplexMap (D.strongPow p) m₁) =
        (digraphToGraphIndepComplexMap (D.strongPow p) m₂).comp (digraphIndepInclRight hm)) ∧
    (D.IsSymmetric → ∀ n m,
      digraphConstraintIndepComplex (D.strongPow p) n m =
        graphConstraintIndepComplex (D.strongPow p).toSimpleGraphInclusive n m ∧
      graphConstraintIndepComplex (D.strongPow p).toSimpleGraphInclusive n m =
        graphConstraintIndepComplex (D.toSimpleGraphInclusive.strongPow p) n m) ∧
    (∀ n m,
      graphConstraintIndepComplex (D.strongPow 1).toSimpleGraphInclusive n m =
        graphConstraintIndepComplex (D.toSimpleGraphInclusive.strongPow 1) n m) := by
  refine ⟨fun _ _ _ h ↦ by simpa using h,
    fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp,
    fun hD n m ↦ ⟨SetLike.ext fun _ ↦ ?_,
      by rw [toSimpleGraphInclusive_strongPow_of_isSymmetric hD]⟩,
    fun n m ↦ by rw [toSimpleGraphInclusive_strongPow_one]⟩
  simp only [mem_digraphConstraintIndepComplex_iff, mem_graphConstraintIndepComplex_iff,
    symmEdist_eq_edist_toSimpleGraphInclusive_of_isSymmetric (hD.strongPow p)]

/-- Erratum counterexamples refuting the unconditional second embedding of Proposition 5.8(2)
(eq. 5.16):
(a) on `segmentDigraph` at `p = 2, m = 2`, `{![0, 1], ![1, 0]}` lies in
`Ind(π(segmentDigraph^{⊠2}), 1/2, 2/2)` but not in `Ind(π(segmentDigraph)^{⊠2}, 1/2, 2/2)`;
(b) on `cyclicDigraph 3` at `p = 2` and every `2 ≤ m ≤ ⊤`, `{![0, 0], ![1, 2], ![2, 1]}` lies in
`Ind((cyclicDigraph 3)^{⊠2}, 1/2, m/2)` but not in `Ind((cyclicGraph 3)^{⊠2}, 1/2, m/2)`. -/
theorem strongPow_underlying_indep_one_counterexamples :
    (({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ∈
        graphConstraintIndepComplex (segmentDigraph.strongPow 2).toSimpleGraphInclusive 1 2 ∧
      ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ∉
        graphConstraintIndepComplex (segmentDigraph.toSimpleGraphInclusive.strongPow 2) 1 2) ∧
    (∀ {m : ℕ∞}, 2 ≤ m →
      ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ZMod 3)) ∈
          digraphConstraintIndepComplex ((cyclicDigraph 3).strongPow 2) 1 m ∧
        ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ZMod 3)) ∉
          graphConstraintIndepComplex ((cyclicGraph 3).strongPow 2) 1 m) := by
  have hseg_ne : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := fun h ↦
    absurd (congrFun h 0) (by decide)
  have hseg_edist :
      (segmentDigraph.strongPow 2).toSimpleGraphInclusive.edist ![0, 1] ![1, 0] = 2 := by
    have hnotadj : ¬ (segmentDigraph.strongPow 2).toSimpleGraphInclusive.Adj ![0, 1] ![1, 0] := by
      intro hadj
      rcases hadj.2 with ⟨_, h01⟩ | ⟨_, h10⟩
      · have h1 := h01 1; simp [segmentDigraph_adj] at h1
      · have h0 := h10 0; simp [segmentDigraph_adj] at h0
    have hgt1 : (1 : ℕ∞) <
        (segmentDigraph.strongPow 2).toSimpleGraphInclusive.edist ![0, 1] ![1, 0] :=
      lt_of_le_of_ne (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne hseg_ne))
        fun heq ↦ hnotadj (SimpleGraph.edist_eq_one_iff_adj.mp heq.symm)
    have hadj01 : (segmentDigraph.strongPow 2).toSimpleGraphInclusive.Adj ![0, 1] ![0, 0] :=
      ⟨fun h ↦ absurd (congrFun h 1) (by decide), .inr ⟨fun h ↦ absurd (congrFun h 1) (by decide),
        fun i ↦ by fin_cases i <;> simp [segmentDigraph_adj]⟩⟩
    have hadj02 : (segmentDigraph.strongPow 2).toSimpleGraphInclusive.Adj ![0, 0] ![1, 0] :=
      ⟨fun h ↦ absurd (congrFun h 0) (by decide), .inl ⟨fun h ↦ absurd (congrFun h 0) (by decide),
        fun i ↦ by fin_cases i <;> simp [segmentDigraph_adj]⟩⟩
    have hle2 : (segmentDigraph.strongPow 2).toSimpleGraphInclusive.edist ![0, 1] ![1, 0] ≤ 2 :=
      SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj01 (SimpleGraph.Walk.cons hadj02 .nil))
    exact le_antisymm hle2 (Order.add_one_le_of_lt hgt1)
  have hseg_in : ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ∈
      graphConstraintIndepComplex (segmentDigraph.strongPow 2).toSimpleGraphInclusive 1 2 := by
    rw [mem_graphConstraintIndepComplex_iff]
    refine ⟨⟨![0, 1], by simp⟩, fun u hu v hv huv ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rw [hseg_edist]; exact ⟨by decide, le_rfl⟩
    · rw [SimpleGraph.edist_comm, hseg_edist]; exact ⟨by decide, le_rfl⟩
    · exact absurd rfl huv
  have hseg_out : ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ∉
      graphConstraintIndepComplex (segmentDigraph.toSimpleGraphInclusive.strongPow 2) 1 2 := by
    intro hmem
    have hgt := ((mem_graphConstraintIndepComplex_iff.mp hmem).2 ![0, 1] (by simp) ![1, 0]
      (by simp) hseg_ne).1
    have hed1 : (segmentDigraph.toSimpleGraphInclusive.strongPow 2).edist ![0, 1] ![1, 0] = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr
        ⟨hseg_ne, fun i ↦ by fin_cases i <;> simp [toSimpleGraphInclusive_segmentDigraph]⟩
    rw [hed1] at hgt
    exact lt_irrefl _ hgt
  refine ⟨⟨hseg_in, hseg_out⟩, fun {m} hm ↦
    ⟨(cyclicDigraph_three_strongPow_two_indep_counterexample hm).1, fun hmem ↦ ?_⟩⟩
  have hne : (![0, 0] : Fin 2 → ZMod 3) ≠ ![1, 2] := fun h ↦ absurd (congrFun h 0) (by decide)
  have hgt := ((mem_graphConstraintIndepComplex_iff.mp hmem).2 ![0, 0] (by simp) ![1, 2]
    (by simp) hne).1
  have hed1 : ((cyclicGraph 3).strongPow 2).edist ![0, 0] ![1, 2] = 1 := by
    rw [SimpleGraph.edist_eq_one_iff_adj, SimpleGraph.strongPow_adj]
    exact ⟨hne, fun _ ↦ by rw [cyclicGraph_three_eq_top, SimpleGraph.top_adj]; exact em _⟩
  rw [hed1] at hgt
  exact lt_irrefl _ hgt

/-! #### Proposition 5.9 -/

/-- Corrected four-term simplicial-embedding chain in the proof of Proposition 5.9(1) (eq. 5.21):
`Ind(G^{⊠(p*q)}, n/2, ∞) ↪ Ind(π(D^{⊠q})^{⊠p}, n/2, ∞) ↪ Ind(π(D^{⊠(p*q)}), n/2, ∞) ↪`
`Ind(D^{⊠(p*q)}, n/2, ∞)` via the canonical strong-power multiplication equivalence. -/
theorem strongPowMul_indep_chain_top [DecidableEq V] (D : Digraph V) (p q n : ℕ) :
    let e : (Fin (p * q) → V) ≃ (Fin p → Fin q → V) :=
      (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl V)).trans
        (Equiv.curry (Fin p) (Fin q) V)
    (∀ σ ∈ graphConstraintIndepComplex (D.toSimpleGraphInclusive.strongPow (p * q)) n ⊤,
      σ.image e ∈ graphConstraintIndepComplex
        ((D.strongPow q).toSimpleGraphInclusive.strongPow p) n ⊤) ∧
    (∀ τ ∈ graphConstraintIndepComplex
        ((D.strongPow q).toSimpleGraphInclusive.strongPow p) n ⊤,
      τ.image e.symm ∈ graphConstraintIndepComplex
        (D.strongPow (p * q)).toSimpleGraphInclusive n ⊤) ∧
    (graphConstraintIndepComplex (D.strongPow (p * q)).toSimpleGraphInclusive n ⊤ ≤
      digraphConstraintIndepComplex (D.strongPow (p * q)) n ⊤) := by
  intro e
  have hle1 : (D.strongPow q).toSimpleGraphInclusive.strongPow p ≤
      (D.toSimpleGraphInclusive.strongPow q).strongPow p :=
    SimpleGraph.strongPow_mono (toSimpleGraphInclusive_strongPow_le D q) p
  let hiso1 : D.toSimpleGraphInclusive.strongPow (p * q) ≃g
      (D.toSimpleGraphInclusive.strongPow q).strongPow p :=
    graphIsoStrongPowMul D.toSimpleGraphInclusive p q
  let hiso2 : (D.strongPow (p * q)).toSimpleGraphInclusive ≃g
      ((D.strongPow q).strongPow p).toSimpleGraphInclusive :=
    digraphIsoToSimpleGraphIso (digraphIsoStrongPowMul D p q)
  refine ⟨fun σ hσ ↦ ?_, fun τ hτ ↦ ?_, graphConstraintIndepComplex_top_le (D.strongPow (p * q)) n⟩
  · rw [mem_graphConstraintIndepComplex_iff] at hσ ⊢
    refine ⟨hσ.1.image e, fun u' hu' v' hv' huv' ↦ ⟨?_, le_top⟩⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    have hlt := (hσ.2 u hu v hv fun h ↦ huv' (congrArg e h)).1
    have heq : ((D.toSimpleGraphInclusive.strongPow q).strongPow p).edist (e u) (e v) =
        (D.toSimpleGraphInclusive.strongPow (p * q)).edist u v := graph_iso_edist_eq hiso1 u v
    exact (heq ▸ hlt).trans_le (graph_edist_anti hle1 (e u) (e v))
  · rw [mem_graphConstraintIndepComplex_iff] at hτ ⊢
    refine ⟨hτ.1.image e.symm, fun u' hu' v' hv' huv' ↦ ⟨?_, le_top⟩⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    have hlt := (hτ.2 u hu v hv fun h ↦ huv' (congrArg e.symm h)).1
    have hle2 : ((D.strongPow q).strongPow p).toSimpleGraphInclusive ≤
        (D.strongPow q).toSimpleGraphInclusive.strongPow p :=
      toSimpleGraphInclusive_strongPow_le (D.strongPow q) p
    have heq : (D.strongPow (p * q)).toSimpleGraphInclusive.edist (e.symm u) (e.symm v) =
        ((D.strongPow q).strongPow p).toSimpleGraphInclusive.edist u v := by
      have h := graph_iso_edist_eq hiso2 (e.symm u) (e.symm v)
      have h1 : hiso2 (e.symm u) = u := e.apply_symm_apply u
      have h2 : hiso2 (e.symm v) = v := e.apply_symm_apply v
      rw [h1, h2] at h
      exact h.symm
    exact heq ▸ hlt.trans_le (graph_edist_anti hle2 u v)

/-- Proposition 5.9(1) (`\label{pr-25-apr-12-sha5}`, eq. 5.17): unconditional inequalities
`c(G, n/2, ∞) ≤ c(π(D^{⊠q}), n/2, ∞)^{1/q} ≤ c(D, n/2, ∞)` for every finite digraph `D`,
`1 ≤ q`, and `n : ℕ`. -/
theorem persistentShannonCapacity_top_bounds [Finite V] (D : Digraph V) {q : ℕ} (hq : 1 ≤ q)
    (n : ℕ) :
    graphPersistentShannonCapacity D.toSimpleGraphInclusive n ⊤ ≤
        (graphPersistentShannonCapacity (D.strongPow q).toSimpleGraphInclusive n ⊤) ^
          (1 / (q : ℝ)) ∧
      (graphPersistentShannonCapacity (D.strongPow q).toSimpleGraphInclusive n ⊤) ^
          (1 / (q : ℝ)) ≤
        digraphPersistentShannonCapacity D n ⊤ := by
  classical
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmul_atTop : Filter.Tendsto (fun p : ℕ ↦ p * q) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun p hp ↦
      hp.trans (Nat.le_mul_of_pos_right p hq)⟩
  have hlim_G := (tendsto_graphConstraintIndepNum_strongPow_rpow D.toSimpleGraphInclusive n).comp
    hmul_atTop
  have hlim_D := (tendsto_digraphConstraintIndepNum_strongPow_rpow D n).comp hmul_atTop
  have hlim_mid : Filter.Tendsto
      (fun p : ℕ ↦
        ((graphConstraintIndepNum (((D.strongPow q).toSimpleGraphInclusive).strongPow p) n ⊤ : ℝ) ^
          (1 / (p : ℝ))) ^ (1 / (q : ℝ)))
      Filter.atTop
      (𝓝 ((graphPersistentShannonCapacity (D.strongPow q).toSimpleGraphInclusive n ⊤) ^
        (1 / (q : ℝ)))) :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))).continuousAt.tendsto.comp
      (tendsto_graphConstraintIndepNum_strongPow_rpow (D.strongPow q).toSimpleGraphInclusive n)
  have hstep : ∀ p : ℕ, 1 ≤ p →
      graphConstraintIndepNum (D.toSimpleGraphInclusive.strongPow (p * q)) n ⊤ ≤
        graphConstraintIndepNum (((D.strongPow q).toSimpleGraphInclusive).strongPow p) n ⊤ ∧
      graphConstraintIndepNum (((D.strongPow q).toSimpleGraphInclusive).strongPow p) n ⊤ ≤
        digraphConstraintIndepNum (D.strongPow (p * q)) n ⊤ := fun p _ ↦ by
    obtain ⟨h1, h2, h3⟩ := strongPowMul_indep_chain_top D p q n
    let e := strongPowMulEquiv V p q
    refine ⟨?_, ?_⟩
    · let f₁ : SimplicialMap
          (graphConstraintIndepComplex
            (D.toSimpleGraphInclusive.strongPow (p * q)) n ⊤).toPreAbstractSimplicialComplex
          (graphConstraintIndepComplex
            ((D.strongPow q).toSimpleGraphInclusive.strongPow p) n
            ⊤).toPreAbstractSimplicialComplex :=
        { toFun := e
          map_face' := fun σ hσ ↦
            AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr
              (h1 σ (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp hσ)) }
      exact simplicialMaxCard_le_of_injOn f₁ fun _ _ ↦ e.injective.injOn
    · let f₂ : SimplicialMap
          (graphConstraintIndepComplex
            ((D.strongPow q).toSimpleGraphInclusive.strongPow p) n
            ⊤).toPreAbstractSimplicialComplex
          (digraphConstraintIndepComplex
            (D.strongPow (p * q)) n ⊤).toPreAbstractSimplicialComplex :=
        { toFun := e.symm
          map_face' := fun τ hτ ↦
            AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr
              (h3 (h2 τ (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp hτ))) }
      exact simplicialMaxCard_le_of_injOn f₂ fun _ _ ↦ e.symm.injective.injOn
  have hrpow_eq : ∀ (x : ℝ) (p : ℕ), 0 ≤ x →
      (x ^ (1 / (p : ℝ))) ^ (1 / (q : ℝ)) = x ^ (1 / ((p * q : ℕ) : ℝ)) := fun x p hx ↦ by
    rw [← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  refine ⟨le_of_tendsto_of_tendsto hlim_G hlim_mid (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩),
    le_of_tendsto_of_tendsto hlim_mid hlim_D (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)⟩
  · dsimp only [Function.comp_apply]
    rw [hrpow_eq _ p (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hstep p hp).1) (by positivity)
  · dsimp only [Function.comp_apply]
    rw [hrpow_eq _ p (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hstep p hp).2) (by positivity)

private lemma limsup_rpow_eq {f : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : ∀ p, 0 ≤ f p)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f) :
    Filter.limsup (fun p ↦ (f p) ^ r) Filter.atTop = (Filter.limsup f Filter.atTop) ^ r := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hf0
  have hL0 : 0 ≤ Filter.limsup f Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall hf0).frequently hbdd
  have hbdd' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun p ↦ (f p) ^ r) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨(max B 0) ^ r, Filter.eventually_map.mpr <|
      (Filter.eventually_map.mp hB).mono fun p hp ↦
        Real.rpow_le_rpow (hf0 p) (hp.trans (le_max_left B 0)) hr.le⟩
  have hcob' : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun p ↦ (f p) ^ r) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun p ↦ Real.rpow_nonneg (hf0 p) r
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hc_pos : 0 < c := (Real.rpow_nonneg hL0 r).trans_lt hc
    have hlt : Filter.limsup f Filter.atTop < c ^ r⁻¹ := by
      rw [← Real.rpow_rpow_inv hL0 hr.ne']
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hL0 r) hc (inv_pos.mpr hr)
    refine Filter.limsup_le_of_le hcob'
      ((Filter.eventually_lt_of_limsup_lt hlt hbdd).mono fun p hp ↦ ?_)
    have h1 : (f p) ^ r ≤ (c ^ r⁻¹) ^ r := Real.rpow_le_rpow (hf0 p) hp.le hr.le
    rwa [Real.rpow_inv_rpow hc_pos.le hr.ne'] at h1
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    by_cases hc0 : c ≤ 0
    · exact hc0.trans (Filter.le_limsup_of_frequently_le
        (Filter.Eventually.of_forall fun p ↦ Real.rpow_nonneg (hf0 p) r).frequently hbdd')
    · push Not at hc0
      have hlt : c ^ r⁻¹ < Filter.limsup f Filter.atTop := by
        rw [← Real.rpow_rpow_inv hL0 hr.ne']
        exact Real.rpow_lt_rpow hc0.le hc (inv_pos.mpr hr)
      refine Filter.le_limsup_of_frequently_le ?_ hbdd'
      exact (Filter.frequently_lt_of_lt_limsup hcob hlt).mono fun p hp ↦ by
        have h1 : (c ^ r⁻¹) ^ r ≤ (f p) ^ r :=
          Real.rpow_le_rpow (Real.rpow_nonneg hc0.le _) hp.le hr.le
        rwa [Real.rpow_inv_rpow hc0.le hr.ne'] at h1

private lemma limsup_mul_rpow_eq_of_monotone {a : ℕ → ℕ} {C q : ℕ} (hq : 1 ≤ q)
    (hge : ∀ p, 1 ≤ p → 1 ≤ a p)
    (hmono : ∀ {p₁ p₂}, 1 ≤ p₁ → p₁ ≤ p₂ → a p₁ ≤ a p₂)
    (hbound : ∀ p, 1 ≤ p → a p ≤ C ^ p) :
    Filter.limsup (fun p : ℕ ↦ (a (p * q) : ℝ) ^ (1 / ((p * q : ℕ) : ℝ))) Filter.atTop =
      Filter.limsup (fun k : ℕ ↦ (a k : ℝ) ^ (1 / (k : ℝ))) Filter.atTop := by
  let f : ℕ → ℝ := fun k ↦ (a k : ℝ) ^ (1 / (k : ℝ))
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := isBoundedUnder_seq_of_le_pow hbound
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f := isCoboundedUnder_seq_nonneg a
  have hmul_atTop : Filter.Tendsto (fun p : ℕ ↦ p * q) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun p hp ↦ hp.trans (Nat.le_mul_of_pos_right p hq)⟩
  have hbdd_q : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun p ↦ f (p * q)) :=
    ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨1, fun p hp ↦
      rpow_inv_le_of_le_pow (Nat.mul_pos hp hq) (hbound (p * q) (Nat.mul_pos hp hq))⟩⟩
  have hcob_q : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun p ↦ f (p * q)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun p ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun M hM ↦ ?_
    refine Filter.limsup_le_of_le hcob_q ?_
    exact (hmul_atTop.eventually (Filter.eventually_lt_of_limsup_lt hM hbdd)).mono fun _ h ↦ h.le
  · have hLq_ge : 1 ≤ Filter.limsup (fun p ↦ f (p * q)) Filter.atTop :=
      Filter.le_limsup_of_frequently_le
        (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ by
          have h1 : (1 : ℝ) ≤ (a (p * q) : ℝ) := by
            exact_mod_cast hge (p * q) (Nat.mul_pos hp hq)
          exact Real.one_le_rpow h1 (by positivity)⟩).frequently hbdd_q
    refine le_of_forall_gt_imp_ge_of_dense fun M hM ↦ ?_
    let M' : ℝ := (Filter.limsup (fun p ↦ f (p * q)) Filter.atTop + M) / 2
    have hM'_gt : Filter.limsup (fun p ↦ f (p * q)) Filter.atTop < M' := by dsimp [M']; linarith
    have hM'_lt : M' < M := by dsimp [M']; linarith
    have hM'_pos : 0 < M' := by linarith
    obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hM'_gt hbdd_q)
    have hratio : Filter.Tendsto (fun p : ℕ ↦ (((p + 1 : ℕ) : ℝ) / (p : ℝ)))
        Filter.atTop (𝓝 1) := by
      have hinv : Filter.Tendsto (fun p : ℕ ↦ (1 : ℝ) + 1 / (p : ℝ)) Filter.atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat)
      rw [add_zero] at hinv
      refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hp0]
    have hpow_lim : Filter.Tendsto (fun p : ℕ ↦ M' ^ (((p + 1 : ℕ) : ℝ) / (p : ℝ)))
        Filter.atTop (𝓝 M') := by
      have hc : Filter.Tendsto (fun x : ℝ ↦ M' ^ x) (𝓝 1) (𝓝 (M' ^ (1 : ℝ))) :=
        (Real.continuousAt_const_rpow (a := M') (b := 1) hM'_pos.ne').tendsto
      simpa [Function.comp_def, Real.rpow_one] using hc.comp hratio
    obtain ⟨P₂, hP₂⟩ := Filter.eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds hM'_lt))
    refine Filter.limsup_le_of_le hcob (Filter.eventually_atTop.mpr
      ⟨(max (max P₁ P₂) 1) * q, fun k hk ↦ ?_⟩)
    let p : ℕ := k / q
    have hp_ge : max (max P₁ P₂) 1 ≤ p := (Nat.le_div_iff_mul_le hq).mpr hk
    have hp1 : 1 ≤ p := (le_max_right _ _).trans hp_ge
    have hpP1 : P₁ ≤ p + 1 := ((le_max_left P₁ P₂).trans (le_max_left _ _)).trans
      (hp_ge.trans (Nat.le_succ p))
    have hpP2 : P₂ ≤ p := ((le_max_right P₁ P₂).trans (le_max_left _ _)).trans hp_ge
    have hpq_le : p * q ≤ k := Nat.div_mul_le_self k q
    have hk_le : k ≤ (p + 1) * q := le_of_lt (Nat.lt_mul_div_succ k hq |>.trans_eq (by ring))
    have hpq_pos : 1 ≤ p * q := Nat.mul_pos hp1 hq
    have hk_pos : 1 ≤ k := hpq_pos.trans hpq_le
    have ha_le : (a k : ℝ) ≤ (a ((p + 1) * q) : ℝ) := by
      exact_mod_cast hmono hk_pos hk_le
    have ha_ge1 : (1 : ℝ) ≤ (a ((p + 1) * q) : ℝ) := by
      exact_mod_cast hge ((p + 1) * q) (Nat.mul_pos (Nat.succ_pos p) hq)
    have hexp_le : (1 / (k : ℝ)) ≤ 1 / ((p * q : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hpq_pos) (Nat.cast_le.mpr hpq_le)
    have hrpow_id :
        (a ((p + 1) * q) : ℝ) ^ (1 / ((p * q : ℕ) : ℝ)) =
          (f ((p + 1) * q)) ^ (((p + 1 : ℕ) : ℝ) / (p : ℝ)) := by
      dsimp only [f]
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp10 : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
      push_cast at hp10 ⊢
      field_simp [hp0, hq0, hp10]
    have hf_lt : f ((p + 1) * q) < M' := hP₁ (p + 1) hpP1
    calc f k
        = (a k : ℝ) ^ (1 / (k : ℝ)) := rfl
      _ ≤ (a ((p + 1) * q) : ℝ) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) ha_le (by positivity)
      _ ≤ (a ((p + 1) * q) : ℝ) ^ (1 / ((p * q : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le ha_ge1 hexp_le
      _ = (f ((p + 1) * q)) ^ (((p + 1 : ℕ) : ℝ) / (p : ℝ)) := hrpow_id
      _ ≤ M' ^ (((p + 1 : ℕ) : ℝ) / (p : ℝ)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hf_lt.le (by positivity)
      _ ≤ M := (hP₂ p hpP2).le

private lemma graphPersistentShannonCapacity_strongPow_rpow [Finite V] (G : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (m : ℕ∞) :
    (graphPersistentShannonCapacity (G.strongPow q) n m) ^ (1 / (q : ℝ)) =
      graphPersistentShannonCapacity G n m := by
  by_cases hV : Nonempty V
  · have := Fintype.ofFinite V
    rw [graphPersistentShannonCapacity_def (G.strongPow q), graphPersistentShannonCapacity_def G]
    have hr : (0 : ℝ) < 1 / (q : ℝ) := by positivity
    rw [← limsup_rpow_eq hr (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (isBoundedUnder_graphPersistentShannonCapacity (G.strongPow q) n m)]
    have hfun : (fun p : ℕ ↦
        ((graphConstraintIndepNum ((G.strongPow q).strongPow p) n m : ℝ) ^ (1 / (p : ℝ))) ^
          (1 / (q : ℝ))) =
        fun p : ℕ ↦ (graphConstraintIndepNum (G.strongPow (p * q)) n m : ℝ) ^
          (1 / ((p * q : ℕ) : ℝ)) := by
      ext p
      rw [← graphConstraintIndepNum_eq_of_iso (graphIsoStrongPowMul G p q),
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; push_cast; ring
    rw [hfun]
    exact limsup_mul_rpow_eq_of_monotone
      (a := fun k ↦ graphConstraintIndepNum (G.strongPow k) n m)
      (C := Fintype.card V) hq
      (fun p _ ↦ by
        have : Nonempty (Fin p → V) := ⟨fun _ ↦ Classical.choice hV⟩
        exact one_le_graphConstraintIndepNum (G.strongPow p) n m)
      (fun hp₁ hle ↦ graphConstraintIndepNum_strongPow_mono G n m hp₁ hle)
      (fun p _ ↦ by
        simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
          graphConstraintIndepNum_le_card (G.strongPow p) n m)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (Fin q → V) := ⟨fun f ↦ IsEmpty.false (f ⟨0, hq⟩)⟩
    rw [graphPersistentShannonCapacity_of_isEmpty (G.strongPow q),
      graphPersistentShannonCapacity_of_isEmpty G,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

/-- Sharp positive result for Proposition 5.9(2) (`\label{pr-25-apr-12-sha5}`, eq. 5.18): for any
finite symmetric digraph `D`, every window `(n, m)`, and every `1 ≤ q`, all three double-persistent
Shannon capacities coincide. -/
theorem persistentShannonCapacity_eq_of_isSymmetric [Finite V] {D : Digraph V}
    (hD : D.IsSymmetric) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (m : ℕ∞) :
    digraphPersistentShannonCapacity D n m =
        (graphPersistentShannonCapacity (D.strongPow q).toSimpleGraphInclusive n m) ^
          (1 / (q : ℝ)) ∧
      (graphPersistentShannonCapacity (D.strongPow q).toSimpleGraphInclusive n m) ^
          (1 / (q : ℝ)) =
        graphPersistentShannonCapacity D.toSimpleGraphInclusive n m := by
  have hDG : digraphPersistentShannonCapacity D n m =
      graphPersistentShannonCapacity D.toSimpleGraphInclusive n m := by
    simp only [digraphPersistentShannonCapacity_def, graphPersistentShannonCapacity_def]
    congr 1; ext p
    congr 2
    rw [digraphConstraintIndepNum_def, graphConstraintIndepNum_def]
    congr 1
    rw [← toSimpleGraphInclusive_strongPow_of_isSymmetric hD p]
    exact SetLike.ext fun _ ↦ by
      simp only [mem_digraphConstraintIndepComplex_iff, mem_graphConstraintIndepComplex_iff,
        symmEdist_eq_edist_toSimpleGraphInclusive_of_isSymmetric (hD.strongPow p)]
  have hGq : (graphPersistentShannonCapacity (D.strongPow q).toSimpleGraphInclusive n m) ^
      (1 / (q : ℝ)) = graphPersistentShannonCapacity D.toSimpleGraphInclusive n m := by
    rw [toSimpleGraphInclusive_strongPow_of_isSymmetric hD q]
    exact graphPersistentShannonCapacity_strongPow_rpow D.toSimpleGraphInclusive hq n m
  exact ⟨hDG.trans hGq.symm, hGq⟩

/-- For any nonempty finite vertex type `V`, the double-persistent Shannon capacity of the complete
graph `(⊤ : SimpleGraph V)` at `n = 1` equals `1` for every upper bound `m : ℕ∞`. -/
theorem graphPersistentShannonCapacity_top_one [Finite V] [Nonempty V] (m : ℕ∞) :
    graphPersistentShannonCapacity (⊤ : SimpleGraph V) 1 m = 1 := by
  have hnum : ∀ p : ℕ, graphConstraintIndepNum ((⊤ : SimpleGraph V).strongPow p) 1 m = 1 := by
    intro p
    have : Nonempty (Fin p → V) := ⟨fun _ ↦ Classical.arbitrary V⟩
    refine le_antisymm ?_ (one_le_graphConstraintIndepNum _ 1 m)
    rw [graphConstraintIndepNum_def, simplicialMaxCard_le_iff]
    intro σ hσ
    rw [mem_graphConstraintIndepComplex_iff] at hσ
    obtain ⟨u, hu⟩ := hσ.1
    have hsub : σ ⊆ {u} := fun v hv ↦ by
      rw [Finset.mem_singleton]
      by_contra hvu
      have hgt := (hσ.2 v hv u hu hvu).1
      have hed1 : ((⊤ : SimpleGraph V).strongPow p).edist v u = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr ⟨hvu, fun i ↦ by by_cases h : v i = u i <;> simp [h]⟩
      rw [hed1] at hgt
      exact lt_irrefl _ hgt
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton u)
  rw [graphPersistentShannonCapacity_def]
  simp only [hnum, Nat.cast_one, Real.one_rpow]
  exact tendsto_const_nhds.limsup_eq

private def antidiagPair3 : Fin 3 → Fin 2 → ZMod 3
  | 0 => ![0, 0]
  | 1 => ![1, 2]
  | 2 => ![2, 1]

private def antidiagEncode (k : ℕ) (c : Fin k → Fin 3) : Fin (2 * k) → ZMod 3 := fun idx ↦
  antidiagPair3 (c ⟨idx.1 / 2, by omega⟩) ⟨idx.1 % 2, Nat.mod_lt _ (by decide)⟩

private lemma antidiagPair3_zero_val (x : Fin 3) : (antidiagPair3 x 0).val = x.1 := by
  fin_cases x <;> rfl

private lemma antidiagEncode_injective (k : ℕ) : Injective (antidiagEncode k) := by
  intro c₁ c₂ h
  funext j
  have h0 := congrFun h ⟨2 * j.1, by omega⟩
  simp only [antidiagEncode] at h0
  have hdiv : (⟨2 * j.1 / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  have hmod : (⟨2 * j.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
  rw [hdiv, hmod] at h0
  exact Fin.ext (by rw [← antidiagPair3_zero_val (c₁ j), ← antidiagPair3_zero_val (c₂ j), h0])

private lemma antidiagEncode_edist_two {k : ℕ} {c₁ c₂ : Fin k → Fin 3} (hne : c₁ ≠ c₂) :
    ((cyclicDigraph 3).strongPow (2 * k)).edist (antidiagEncode k c₁)
      (antidiagEncode k c₂) = 2 := by
  have hed : ∀ x y : ZMod 3, (cyclicDigraph 3).edist x y = ((y - x).val : ℕ∞) :=
    edist_cyclicDigraph (by decide)
  rw [Digraph.edist_strongPow]
  refine le_antisymm (iSup_le fun idx ↦ ?_) ?_
  · rw [hed]
    have hlt : (antidiagEncode k c₂ idx - antidiagEncode k c₁ idx).val < 3 := ZMod.val_lt _
    exact_mod_cast (by omega : (antidiagEncode k c₂ idx - antidiagEncode k c₁ idx).val ≤ 2)
  · obtain ⟨j, hj⟩ : ∃ j : Fin k, c₁ j ≠ c₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hpair : ∀ a b : Fin 3, a ≠ b →
        ∃ r : Fin 2, (cyclicDigraph 3).edist (antidiagPair3 a r) (antidiagPair3 b r) = 2 := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨1, by rw [hed]; decide⟩
      · exact ⟨0, by rw [hed]; decide⟩
      · exact ⟨0, by rw [hed]; decide⟩
      · exact absurd rfl hab
      · exact ⟨1, by rw [hed]; decide⟩
      · exact ⟨1, by rw [hed]; decide⟩
      · exact ⟨0, by rw [hed]; decide⟩
      · exact absurd rfl hab
    obtain ⟨r, hr⟩ := hpair (c₁ j) (c₂ j) hj
    let idx : Fin (2 * k) := ⟨2 * j.1 + r.1, by omega⟩
    have hdiv : (⟨idx.1 / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp [idx]; omega)
    have hmod : (⟨idx.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = r :=
      Fin.ext (by dsimp [idx]; omega)
    have heval :
        (cyclicDigraph 3).edist (antidiagEncode k c₁ idx) (antidiagEncode k c₂ idx) = 2 := by
      simp only [antidiagEncode, hdiv, hmod]; exact hr
    exact heval.symm.trans_le
      (le_iSup (fun i : Fin (2 * k) ↦
        (cyclicDigraph 3).edist (antidiagEncode k c₁ i) (antidiagEncode k c₂ i)) idx)

/-- Lower bound `Real.sqrt 3 ≤ digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m` for every
`2 ≤ m ≤ ⊤`, constructed from the `3 ^ k`-element anti-diagonal block code on `Fin (2 * k)`. -/
theorem sqrt_three_le_digraphPersistentShannonCapacity_cyclicDigraph_three {m : ℕ∞} (hm : 2 ≤ m) :
    Real.sqrt 3 ≤ digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m := by
  have hcode : ∀ k : ℕ, 1 ≤ k →
      3 ^ k ≤ digraphConstraintIndepNum ((cyclicDigraph 3).strongPow (2 * k)) 1 m := by
    intro k _
    let S : Finset (Fin (2 * k) → ZMod 3) := Finset.univ.image (antidiagEncode k)
    have hScard : S.card = 3 ^ k := by
      rw [Finset.card_image_of_injective _ (antidiagEncode_injective k), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hSmem : S ∈ digraphConstraintIndepComplex ((cyclicDigraph 3).strongPow (2 * k)) 1 m := by
      rw [mem_digraphConstraintIndepComplex_iff]
      refine ⟨⟨antidiagEncode k (fun _ ↦ 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        fun u hu v hv huv ↦ ?_⟩
      obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp hv
      have hc : c₁ ≠ c₂ := fun h ↦ huv (congrArg (antidiagEncode k) h)
      have hsymm : symmEdist ((cyclicDigraph 3).strongPow (2 * k))
          (antidiagEncode k c₁) (antidiagEncode k c₂) = 2 := by
        rw [symmEdist_def, antidiagEncode_edist_two hc, antidiagEncode_edist_two hc.symm, min_self]
      rw [hsymm]
      exact ⟨by decide, hm⟩
    exact hScard ▸ card_le_simplicialMaxCard hSmem
  rw [digraphPersistentShannonCapacity_def]
  refine Filter.le_limsup_of_frequently_le ?_
    (isBoundedUnder_digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m)
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨2 * (N + 1), by omega, ?_⟩
  have h3 : ((3 ^ (N + 1) : ℕ) : ℝ) ≤
      (digraphConstraintIndepNum ((cyclicDigraph 3).strongPow (2 * (N + 1))) 1 m : ℝ) := by
    exact_mod_cast hcode (N + 1) (Nat.succ_pos N)
  have hsqrt : Real.sqrt 3 = ((3 ^ (N + 1) : ℕ) : ℝ) ^ (1 / ((2 * (N + 1) : ℕ) : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3)]
    congr 1
    have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    push_cast at hN0 ⊢
    field_simp [hN0]
  rw [hsqrt]
  exact Real.rpow_le_rpow (by positivity) h3 (by positivity)

/-- Erratum counterexample refuting Proposition 5.9(2) (eq. 5.18) for asymmetric digraphs: on
`cyclicDigraph 3`, for every `2 ≤ m ≤ ⊤`,
`graphPersistentShannonCapacity (cyclicGraph 3) 1 m = 1 < Real.sqrt 3 ≤`
`digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m`. -/
theorem cyclicDigraph_three_shannonCapacity_counterexample {m : ℕ∞} (hm : 2 ≤ m) :
    graphPersistentShannonCapacity (cyclicGraph 3) 1 m = 1 ∧
      Real.sqrt 3 ≤ digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m ∧
      graphPersistentShannonCapacity (cyclicGraph 3) 1 m <
        digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m := by
  have hG : graphPersistentShannonCapacity (cyclicGraph 3) 1 m = 1 := by
    rw [cyclicGraph_three_eq_top]
    exact graphPersistentShannonCapacity_top_one m
  have hD := sqrt_three_le_digraphPersistentShannonCapacity_cyclicDigraph_three hm
  have h1lt : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨hG, hD, hG.symm ▸ h1lt.trans_le hD⟩

/-! #### Proposition 5.10 -/

/-- Proposition 5.10(2) (`\label{pr-25-apr-shan-98}`, immersion form): a strong totally geodesic
immersion of graphs of radius `m₀ / 2` induces `c(G, n/2, m/2) ≤ c(G', n/2, m/2)` for all `m ≤ m₀`.
-/
theorem graphPersistentShannonCapacity_le_of_immersion [Finite V] [Finite V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} {ψ : GraphMorphism G G'} {m₀ : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (n : ℕ) {m : ℕ∞} (hm : m ≤ m₀) :
    graphPersistentShannonCapacity G n m ≤ graphPersistentShannonCapacity G' n m := by
  classical
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun p ↦ ?_)
    (isCoboundedUnder_graphPersistentShannonCapacity G n m)
    (isBoundedUnder_graphPersistentShannonCapacity G' n m)
  have hp := hψ.strongPow p
  have hle : graphConstraintIndepNum (G.strongPow p) n m ≤
      graphConstraintIndepNum (G'.strongPow p) n m :=
    simplicialMaxCard_le_of_injOn ((ψ.strongPow p).indepMapImmersion hp n hm) fun σ hσ ↦
      ((mainIntro2_graph (ψ.strongPow p) 0).1 hp le_rfl le_rfl hm).2.2.2.2.2.2.2.2 hσ |>.1
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by positivity)

/-- Proposition 5.10(2) (`\label{pr-25-apr-shan-98}`, embedding form): a strong totally geodesic
embedding of graphs induces `c(G, n/2, m/2) ≤ c(G', n/2, m/2)` for all `(n, m)`. -/
theorem graphPersistentShannonCapacity_le_of_embedding [Finite V] [Finite V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (n : ℕ) (m : ℕ∞) :
    graphPersistentShannonCapacity G n m ≤ graphPersistentShannonCapacity G' n m := by
  classical
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun p ↦ ?_)
    (isCoboundedUnder_graphPersistentShannonCapacity G n m)
    (isBoundedUnder_graphPersistentShannonCapacity G' n m)
  have hp := hψ.strongPow p
  have hle : graphConstraintIndepNum (G.strongPow p) n m ≤
      graphConstraintIndepNum (G'.strongPow p) n m :=
    simplicialMaxCard_le_of_injOn ((ψ.strongPow p).indepMapEmbedding hp n m) fun _ _ ↦
      (((mainIntro2_graph (ψ.strongPow p) 0).2 hp le_rfl le_rfl).2.2.1).injOn
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by positivity)

/-- Sharp repair of Proposition 5.10(1) (`\label{pr-25-apr-shan-98}`, directed immersion form): a
directed geodesic immersion of digraphs of radius `m₀ / 2` induces
`c(D, n/2, m/2) ≤ c(D', n/2, m/2)` for all `m ≤ m₀`. -/
theorem digraphPersistentShannonCapacity_le_of_directedImmersion [Finite V] [Finite V']
    {D : Digraph V} {D' : Digraph V'} {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsDirectedGeodesicImmersion m₀) (n : ℕ) {m : ℕ∞} (hm : m ≤ m₀) :
    digraphPersistentShannonCapacity D n m ≤ digraphPersistentShannonCapacity D' n m := by
  classical
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun p ↦ ?_)
    (isCoboundedUnder_digraphPersistentShannonCapacity D n m)
    (isBoundedUnder_digraphPersistentShannonCapacity D' n m)
  have hp := hφ.isStrongTotallyGeodesicImmersion_strongPow p
  have hle : digraphConstraintIndepNum (D.strongPow p) n m ≤
      digraphConstraintIndepNum (D'.strongPow p) n m :=
    simplicialMaxCard_le_of_injOn ((φ.strongPow p).indepMapImmersion hp n hm) fun σ hσ ↦
      ((mainIntro2 (φ.strongPow p) 0).1 hp le_rfl le_rfl hm).2.2.2.2.2.2.2.2 hσ |>.1
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by positivity)

/-- Sharp repair of Proposition 5.10(1) (`\label{pr-25-apr-shan-98}`, directed embedding form): a
directed totally geodesic embedding of digraphs induces `c(D, n/2, m/2) ≤ c(D', n/2, m/2)` for all
`(n, m)`. -/
theorem digraphPersistentShannonCapacity_le_of_directedEmbedding [Finite V] [Finite V']
    {D : Digraph V} {D' : Digraph V'} {φ : DigraphMorphism D D'}
    (hφ : φ.IsDirectedTotallyGeodesicEmbedding) (n : ℕ) (m : ℕ∞) :
    digraphPersistentShannonCapacity D n m ≤ digraphPersistentShannonCapacity D' n m := by
  classical
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun p ↦ ?_)
    (isCoboundedUnder_digraphPersistentShannonCapacity D n m)
    (isBoundedUnder_digraphPersistentShannonCapacity D' n m)
  have hp := hφ.isStrongTotallyGeodesicEmbedding_strongPow p
  have hle : digraphConstraintIndepNum (D.strongPow p) n m ≤
      digraphConstraintIndepNum (D'.strongPow p) n m :=
    simplicialMaxCard_le_of_injOn ((φ.strongPow p).indepMapEmbedding hp n m) fun _ _ ↦
      (((mainIntro2 (φ.strongPow p) 0).2 hp le_rfl le_rfl).2.2.1).injOn
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (by positivity)

/-- Proposition 5.10(1) for a symmetric domain digraph `D` (immersion form). -/
theorem digraphPersistentShannonCapacity_le_of_immersion_of_isSymmetric [Finite V] [Finite V']
    {D : Digraph V} {D' : Digraph V'} (hD : D.IsSymmetric) {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (n : ℕ) {m : ℕ∞} (hm : m ≤ m₀) :
    digraphPersistentShannonCapacity D n m ≤ digraphPersistentShannonCapacity D' n m :=
  digraphPersistentShannonCapacity_le_of_directedImmersion
    ((DigraphMorphism.isDirectedGeodesicImmersion_iff_of_isSymmetric hD φ m₀).mpr hφ) n hm

/-- Proposition 5.10(1) for a symmetric domain digraph `D` (embedding form). -/
theorem digraphPersistentShannonCapacity_le_of_embedding_of_isSymmetric [Finite V] [Finite V']
    {D : Digraph V} {D' : Digraph V'} (hD : D.IsSymmetric) {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (n : ℕ) (m : ℕ∞) :
    digraphPersistentShannonCapacity D n m ≤ digraphPersistentShannonCapacity D' n m :=
  digraphPersistentShannonCapacity_le_of_directedEmbedding
    ((DigraphMorphism.isDirectedTotallyGeodesicEmbedding_iff_of_isSymmetric hD φ).mpr hφ) n m

/-- Erratum counterexample refuting Proposition 5.10(1) for asymmetric domains under symmetric
embeddings: `cyclicDigraphThreeToTop : cyclicDigraph 3 → (⊤ : SimpleGraph (ZMod 3)).toDigraph` is a
strong totally geodesic embedding, yet for every `2 ≤ m ≤ ⊤`,
`digraphPersistentShannonCapacity (⊤ : SimpleGraph (ZMod 3)).toDigraph 1 m = 1 < Real.sqrt 3 ≤`
`digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m`. -/
theorem cyclicDigraphThreeToTop_shannonCapacity_counterexample {m : ℕ∞} (hm : 2 ≤ m) :
    cyclicDigraphThreeToTop.IsStrongTotallyGeodesicEmbedding ∧
      digraphPersistentShannonCapacity (⊤ : SimpleGraph (ZMod 3)).toDigraph 1 m = 1 ∧
      Real.sqrt 3 ≤ digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m ∧
      digraphPersistentShannonCapacity (⊤ : SimpleGraph (ZMod 3)).toDigraph 1 m <
        digraphPersistentShannonCapacity (cyclicDigraph 3) 1 m := by
  have hcod : digraphPersistentShannonCapacity (⊤ : SimpleGraph (ZMod 3)).toDigraph 1 m = 1 := by
    rw [digraphPersistentShannonCapacity_toDigraph]
    exact graphPersistentShannonCapacity_top_one m
  have hdom := sqrt_three_le_digraphPersistentShannonCapacity_cyclicDigraph_three hm
  have h1lt : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨isStrongTotallyGeodesicEmbedding_cyclicDigraphThreeToTop, hcod, hdom,
    hcod.symm ▸ h1lt.trans_le hdom⟩

end PropositionsFiveEightToTen

end Papers.arxiv_2504_15126
