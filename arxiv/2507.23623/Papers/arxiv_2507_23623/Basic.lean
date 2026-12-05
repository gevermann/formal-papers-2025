module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Simona Boyadzhiyska, Matías
   Pavez-Signé, "Ramsey numbers for 1-degenerate 3-graphs", arXiv:2507.23623,
   https://arxiv.org/abs/2507.23623. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

/-!
# Ramsey Numbers for Uniform Hypergraphs and Generalised Hedgehogs

This module formalizes the foundational definitions and basic structural properties from Section 1
of Allen, Boyadzhiyska, and Pavez-Signé (`arXiv:2507.23623`):

1. **Two-colour uniform hypergraph Ramsey numbers**: `edgeColorSubhypergraph`,
   `IsTwoColorRamsey`, `ramseyNumber`, and `diagRamseyNumber` on `TauCeti.UniformHypergraph`,
   with finiteness via the Erdős–Rado hypergraph Ramsey theorem
   (`Finset.exists_isHypergraphRamsey₂`) and threshold characterizations.
2. **Generalised and standard hedgehogs**: `IsGeneralisedHedgehogWith`,
   `IsGeneralisedHedgehog`, `IsStandardHedgehogWith`, and `IsStandardHedgehog`.
3. **1-degeneracy and concrete witnesses**: proof that every generalised hedgehog is
   `1`-degenerate (`IsGeneralisedHedgehog.isDegenerate_one`), spike-count formula for standard
   hedgehogs (`IsStandardHedgehogWith.card_spikes`), and concrete witnesses including the
   6-body, 9-spike generalised hedgehog (`figOneHedgehog`) separating generalised from standard
   hedgehogs.

## Main declarations

- `Papers.arxiv_2507_23623.edgeColorSubhypergraph`: monochromatic subhypergraph of the complete
  `r`-uniform hypergraph on `Fin N`.
- `Papers.arxiv_2507_23623.IsTwoColorRamsey`, `ramseyNumber`, `diagRamseyNumber`: two-colour
  uniform hypergraph Ramsey predicate and numbers `R(G, H)` and `R(G)`.
- `Papers.arxiv_2507_23623.exists_isTwoColorRamsey`, `ramseyNumber_le_iff`,
  `lt_ramseyNumber_of_not_isTwoColorRamsey`: finiteness and threshold characterizations of
  `ramseyNumber`.
- `Papers.arxiv_2507_23623.IsGeneralisedHedgehogWith`, `IsGeneralisedHedgehog`,
  `IsStandardHedgehogWith`, `IsStandardHedgehog`: predicates for generalised and standard
  `3`-uniform hedgehogs.
- `Papers.arxiv_2507_23623.IsGeneralisedHedgehog.isDegenerate_one`: every `3`-uniform
  generalised hedgehog is `1`-degenerate.
- `Papers.arxiv_2507_23623.standardHedgehogThree`, `figOneHedgehog`,
  `exists_generalisedHedgehog_not_standard`: non-vacuity and separation witnesses.

## Source correspondence

- `main.tex`, Section 1:
  - Line 219: `IsTwoColorRamsey`, `ramseyNumber`, `diagRamseyNumber`.
  - Line 222: `TauCeti.UniformHypergraph.IsDegenerate`,
    `TauCeti.UniformHypergraph.IsSubhypergraphDegenerate`.
  - Lines 227–275: `figOneHedgehog`,
    `exists_generalisedHedgehog_not_standard`.
  - Lines 276–278: `IsGeneralisedHedgehogWith`, `IsGeneralisedHedgehog`,
    `IsStandardHedgehogWith`, `IsStandardHedgehog`, `IsStandardHedgehogWith.card_spikes`,
    `IsGeneralisedHedgehog.isDegenerate_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_23623

open Finset TauCeti

/-! ### 1. Two-colour uniform hypergraph Ramsey numbers -/

section Ramsey

/-- The `col`-monochromatic subhypergraph of the complete `r`-uniform hypergraph on `Fin N`
under a `2`-colouring `c : Finset (Fin N) → Fin 2` (conventionally `0` is blue and `1` is red). -/
def edgeColorSubhypergraph (r N : ℕ) (c : Finset (Fin N) → Fin 2) (col : Fin 2) :
    UniformHypergraph r (Fin N) where
  edges := (UniformHypergraph.complete r (Fin N)).edges.filter (fun e ↦ c e = col)
  edge_card e he :=
    (UniformHypergraph.complete r (Fin N)).edge_card e (Finset.mem_filter.mp he).1

/-- Definitional unfolding of `edgeColorSubhypergraph`. -/
lemma edgeColorSubhypergraph_def (r N : ℕ) (c : Finset (Fin N) → Fin 2) (col : Fin 2) :
    edgeColorSubhypergraph r N c col =
      ⟨(UniformHypergraph.complete r (Fin N)).edges.filter (fun e ↦ c e = col),
        fun e he ↦
          (UniformHypergraph.complete r (Fin N)).edge_card e (Finset.mem_filter.mp he).1⟩ := rfl

/-- Membership in the edge set of `edgeColorSubhypergraph r N c col`. -/
@[simp, grind =]
lemma mem_edgeColorSubhypergraph_edges_iff {r N : ℕ} {c : Finset (Fin N) → Fin 2}
    {col : Fin 2} {e : Finset (Fin N)} :
    e ∈ (edgeColorSubhypergraph r N c col).edges ↔ e.card = r ∧ c e = col := by
  simp [edgeColorSubhypergraph_def]

/-- `IsTwoColorRamsey G H N` holds if every `2`-colouring of the `r`-subsets of `Fin N`
admits either a blue (`0`) embedding of `G` or a red (`1`) embedding of `H`. -/
def IsTwoColorRamsey {r : ℕ} {U W : Type*} (G : UniformHypergraph r U)
    (H : UniformHypergraph r W) (N : ℕ) : Prop :=
  ∀ c : Finset (Fin N) → Fin 2,
    G.Embeds (edgeColorSubhypergraph r N c 0) ∨ H.Embeds (edgeColorSubhypergraph r N c 1)

/-- Definitional unfolding of `IsTwoColorRamsey`. -/
lemma isTwoColorRamsey_def {r : ℕ} {U W : Type*} (G : UniformHypergraph r U)
    (H : UniformHypergraph r W) (N : ℕ) :
    IsTwoColorRamsey G H N =
      (∀ c : Finset (Fin N) → Fin 2,
        G.Embeds (edgeColorSubhypergraph r N c 0) ∨
          H.Embeds (edgeColorSubhypergraph r N c 1)) := rfl

private lemma embeds_edgeColorSubhypergraph_of_le {r N M : ℕ} {X : Type*}
    {F : UniformHypergraph r X} {c : Finset (Fin M) → Fin 2} {col : Fin 2} (hNM : N ≤ M)
    (h : F.Embeds (edgeColorSubhypergraph r N
      (fun e ↦ c (e.map (Fin.castLEEmb hNM))) col)) :
    F.Embeds (edgeColorSubhypergraph r M c col) := by
  rw [UniformHypergraph.embeds_iff] at h ⊢
  rcases h with ⟨f, hf⟩
  rw [UniformHypergraph.isEmbed_iff, UniformHypergraph.isHom_iff] at hf
  rcases hf with ⟨hfinj, hfhom⟩
  let emb : Fin N ↪ Fin M := Fin.castLEEmb hNM
  refine ⟨emb ∘ f, UniformHypergraph.isEmbed_iff.mpr
    ⟨emb.injective.comp hfinj, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have hmem := hfhom e he
  rw [mem_edgeColorSubhypergraph_edges_iff] at hmem ⊢
  have himg : e.image (emb ∘ f) = (e.image f).map emb := by
    ext y
    simp
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injective _ (emb.injective.comp hfinj)]
    exact F.edge_card e he
  · rw [himg]
    exact hmem.2

/-- Monotonicity of `IsTwoColorRamsey` in the host vertex count `N`. -/
theorem IsTwoColorRamsey.mono_right {r : ℕ} {U W : Type*} {G : UniformHypergraph r U}
    {H : UniformHypergraph r W} {N M : ℕ} (hNM : N ≤ M) (h : IsTwoColorRamsey G H N) :
    IsTwoColorRamsey G H M := by
  intro c
  rcases h (fun e ↦ c (e.map (Fin.castLEEmb hNM))) with hG | hH
  · exact Or.inl (embeds_edgeColorSubhypergraph_of_le hNM hG)
  · exact Or.inr (embeds_edgeColorSubhypergraph_of_le hNM hH)

private lemma embeds_edgeColorSubhypergraph_of_isUniformMono {r N : ℕ} {X : Type*} [Fintype X]
    {F : UniformHypergraph r X} {c : Finset (Fin N) → Fin 2} {col : Fin 2}
    {S : Finset (Fin N)} (hcard : S.card = Fintype.card X)
    (hmono : Finset.IsUniformMono r (fun e : {e : Finset (Fin N) // e.card = r} ↦ c e.1) col S) :
    F.Embeds (edgeColorSubhypergraph r N c col) := by
  let eqv : X ≃ S := Fintype.equivOfCardEq (by simp [hcard])
  let f : X → Fin N := fun x ↦ (eqv x).1
  have hfinj : Function.Injective f := Subtype.val_injective.comp eqv.injective
  rw [UniformHypergraph.embeds_iff]
  refine ⟨f, UniformHypergraph.isEmbed_iff.mpr
    ⟨hfinj, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have hecard : (e.image f).card = r := by
    rw [card_image_of_injective _ hfinj]
    exact F.edge_card e he
  have hesub : e.image f ⊆ S := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, _, rfl⟩
    exact (eqv x).2
  rw [mem_edgeColorSubhypergraph_edges_iff]
  exact ⟨hecard, Finset.isUniformMono_iff.mp hmono (e.image f) hecard hesub⟩

/-- Finiteness of the two-colour `r`-uniform hypergraph Ramsey threshold via the Erdős–Rado
hypergraph Ramsey theorem. -/
theorem exists_isTwoColorRamsey {r : ℕ} {U W : Type*} [Finite U] [Finite W]
    (G : UniformHypergraph r U) (H : UniformHypergraph r W) :
    ∃ N : ℕ, IsTwoColorRamsey G H N := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey₂ r (Fintype.card U) (Fintype.card W)
  rw [Finset.isHypergraphRamsey₂_iff] at hN
  refine ⟨N, fun c ↦ ?_⟩
  rcases hN (fun e ↦ c e.1) with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · exact Or.inl (embeds_edgeColorSubhypergraph_of_isUniformMono hScard hSmono)
  · exact Or.inr (embeds_edgeColorSubhypergraph_of_isUniformMono hTcard hTmono)

/-- The **two-colour Ramsey number** `R(G, H)` of two `r`-uniform hypergraphs `G` and `H`:
the least `N : ℕ` such that every `2`-colouring of the `r`-subsets of `Fin N` contains a blue
(`0`) copy of `G` or a red (`1`) copy of `H`. -/
noncomputable def ramseyNumber {r : ℕ} {U W : Type*} (G : UniformHypergraph r U)
    (H : UniformHypergraph r W) : ℕ :=
  sInf {N : ℕ | IsTwoColorRamsey G H N}

/-- Definitional unfolding of `ramseyNumber`. -/
lemma ramseyNumber_def {r : ℕ} {U W : Type*} (G : UniformHypergraph r U)
    (H : UniformHypergraph r W) :
    ramseyNumber G H = sInf {N : ℕ | IsTwoColorRamsey G H N} := rfl

/-- The **diagonal two-colour Ramsey number** `R(G) = R(G, G)` of an `r`-uniform hypergraph `G`. -/
noncomputable def diagRamseyNumber {r : ℕ} {U : Type*} (G : UniformHypergraph r U) : ℕ :=
  ramseyNumber G G

/-- Definitional unfolding of `diagRamseyNumber`. -/
lemma diagRamseyNumber_def {r : ℕ} {U : Type*} (G : UniformHypergraph r U) :
    diagRamseyNumber G = ramseyNumber G G := rfl

/-- If `IsTwoColorRamsey G H N` holds, then `ramseyNumber G H ≤ N`. -/
theorem ramseyNumber_le_of_isTwoColorRamsey {r : ℕ} {U W : Type*} {G : UniformHypergraph r U}
    {H : UniformHypergraph r W} {N : ℕ} (h : IsTwoColorRamsey G H N) :
    ramseyNumber G H ≤ N :=
  Nat.sInf_le h

/-- Threshold characterization of `ramseyNumber G H ≤ N` on finite vertex types. -/
theorem ramseyNumber_le_iff {r : ℕ} {U W : Type*} [Finite U] [Finite W]
    {G : UniformHypergraph r U} {H : UniformHypergraph r W} {N : ℕ} :
    ramseyNumber G H ≤ N ↔ IsTwoColorRamsey G H N := by
  refine ⟨fun hle ↦ ?_, ramseyNumber_le_of_isTwoColorRamsey⟩
  have hmem : ramseyNumber G H ∈ {M : ℕ | IsTwoColorRamsey G H M} :=
    Nat.sInf_mem (exists_isTwoColorRamsey G H)
  exact hmem.mono_right hle

/-- Strict lower bound `N < ramseyNumber G H` from a `2`-colouring of `Fin N` avoiding both a blue
copy of `G` and a red copy of `H`. -/
theorem lt_ramseyNumber_of_not_isTwoColorRamsey {r : ℕ} {U W : Type*} [Finite U] [Finite W]
    {G : UniformHypergraph r U} {H : UniformHypergraph r W} {N : ℕ}
    (h : ¬ IsTwoColorRamsey G H N) :
    N < ramseyNumber G H := by
  by_contra hle
  push Not at hle
  exact h (ramseyNumber_le_iff.mp hle)

end Ramsey

/-! ### 2. Generalised and standard 3-uniform hedgehogs -/

section Hedgehogs

/-- A `3`-uniform hypergraph `H` on a finite vertex type `V` is a **generalised hedgehog** with
body `B` and spikes `S` if `V = B ⊔ S` and every spike `s ∈ S` forms a hyperedge with a unique
pair of vertices in `B`, with no other hyperedges in `H`. -/
def IsGeneralisedHedgehogWith {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (B S : Finset V) : Prop :=
  Disjoint B S ∧ B ∪ S = Finset.univ ∧
    (∀ s ∈ S, ∃! p ∈ B.powersetCard 2, insert s p ∈ H.edges) ∧
    (∀ e ∈ H.edges, ∃ s ∈ S, ∃ p ∈ B.powersetCard 2, e = insert s p)

/-- A `3`-uniform hypergraph `H` on a finite vertex type `V` is a **generalised hedgehog** if
there exists a partition `V = B ⊔ S` witnessing `IsGeneralisedHedgehogWith H B S`. -/
def IsGeneralisedHedgehog {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : Prop :=
  ∃ B S : Finset V, IsGeneralisedHedgehogWith H B S

/-- Definitional unfolding of `IsGeneralisedHedgehog`. -/
lemma isGeneralisedHedgehog_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    IsGeneralisedHedgehog H = ∃ B S : Finset V, IsGeneralisedHedgehogWith H B S := rfl

/-- A `3`-uniform hypergraph `H` on a finite vertex type `V` is a **standard hedgehog** with
body `B` and spikes `S` if it is a generalised hedgehog with body `B` and spikes `S` in which
every pair of vertices in `B` forms a hyperedge with a unique spike in `S`. -/
def IsStandardHedgehogWith {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (B S : Finset V) : Prop :=
  IsGeneralisedHedgehogWith H B S ∧
    ∀ p ∈ B.powersetCard 2, ∃! s ∈ S, insert s p ∈ H.edges

/-- A `3`-uniform hypergraph `H` on a finite vertex type `V` is a **standard hedgehog** if there
exists a partition `V = B ⊔ S` witnessing `IsStandardHedgehogWith H B S`. -/
def IsStandardHedgehog {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : Prop :=
  ∃ B S : Finset V, IsStandardHedgehogWith H B S

/-- Every standard hedgehog is a generalised hedgehog. -/
theorem IsStandardHedgehog.isGeneralisedHedgehog {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (h : IsStandardHedgehog H) : IsGeneralisedHedgehog H :=
  let ⟨B, S, hBS, _⟩ := h
  ⟨B, S, hBS⟩

/-- In a generalised hedgehog with body `B` and spikes `S`, each spike `s ∈ S` has degree `1`. -/
theorem IsGeneralisedHedgehogWith.degree_spike_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {B S : Finset V} (h : IsGeneralisedHedgehogWith H B S)
    {s : V} (hs : s ∈ S) :
    H.degree s = 1 := by
  rcases h with ⟨hdisj, _, hspike, hedges⟩
  obtain ⟨p, ⟨hpB, hpEdge⟩, hpUniq⟩ := hspike s hs
  have hinc : H.incEdges s = {insert s p} := by
    ext e
    simp only [UniformHypergraph.mem_incEdges_iff, Finset.mem_singleton]
    refine ⟨fun ⟨heH, hse⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨hpEdge, Finset.mem_insert_self s p⟩⟩
    obtain ⟨s', hs', p', hp'B, rfl⟩ := hedges e heH
    have hss' : s = s' := by
      rcases Finset.mem_insert.mp hse with h1 | h2
      · exact h1
      · exfalso
        have hp'sub : p' ⊆ B := (Finset.mem_powersetCard.mp hp'B).1
        exact Finset.disjoint_left.mp hdisj (hp'sub h2) hs
    subst hss'
    have hpp' : p' = p := hpUniq p' ⟨hp'B, heH⟩
    rw [hpp']
  rw [UniformHypergraph.degree_def, hinc, Finset.card_singleton]

/-- Every `3`-uniform generalised hedgehog is `1`-degenerate (Section 1). -/
theorem IsGeneralisedHedgehog.isDegenerate_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (h : IsGeneralisedHedgehog H) :
    H.IsDegenerate 1 := by
  rw [UniformHypergraph.isDegenerate_iff_isSubhypergraphDegenerate,
    UniformHypergraph.isSubhypergraphDegenerate_iff]
  rcases h with ⟨B, S, hBS⟩
  rcases hBS with ⟨hdisj, hunion, hspike, hedges⟩
  intro U hU
  by_cases hUS : (U ∩ S).Nonempty
  · obtain ⟨s, hs⟩ := hUS
    obtain ⟨hsU, hsS⟩ := Finset.mem_inter.mp hs
    refine ⟨s, hsU, ?_⟩
    have hle : (H.induce U).degree s ≤ H.degree s :=
      UniformHypergraph.degree_mono_edges
        (fun e he ↦ (UniformHypergraph.mem_induce_edges_iff.mp he).1) s
    exact hle.trans_eq (IsGeneralisedHedgehogWith.degree_spike_eq_one
      ⟨hdisj, hunion, hspike, hedges⟩ hsS)
  · rw [Finset.not_nonempty_iff_eq_empty] at hUS
    obtain ⟨v, hvU⟩ := hU
    refine ⟨v, hvU, ?_⟩
    have hnoedge : (H.induce U).edges = ∅ := by
      ext e
      simp only [UniformHypergraph.mem_induce_edges_iff, Finset.notMem_empty, iff_false, not_and]
      intro heH heU
      obtain ⟨s, hsS, p, _, rfl⟩ := hedges e heH
      have hsU : s ∈ U := heU (Finset.mem_insert_self s p)
      have hmem : s ∈ U ∩ S := Finset.mem_inter.mpr ⟨hsU, hsS⟩
      rw [hUS] at hmem
      exact Finset.notMem_empty s hmem
    simp [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, hnoedge]

/-- In a standard hedgehog with body `B` and spikes `S`, `#S = (#B).choose 2`. -/
theorem IsStandardHedgehogWith.card_spikes {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {B S : Finset V} (h : IsStandardHedgehogWith H B S) :
    S.card = B.card.choose 2 := by
  rcases h with ⟨⟨hdisj, _, hspike, _⟩, hpair⟩
  have hbij : S.card = (B.powersetCard 2).card := by
    refine Finset.card_bij (fun s hs ↦ Classical.choose (hspike s hs)) ?_ ?_ ?_
    · intro s hs
      exact (Classical.choose_spec (hspike s hs)).1.1
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := (Classical.choose_spec (hspike s₁ hs₁)).1
      have h2 := (Classical.choose_spec (hspike s₂ hs₂)).1
      have h1' : insert s₁ (Classical.choose (hspike s₂ hs₂)) ∈ H.edges := heq ▸ h1.2
      obtain ⟨_, _, huniq⟩ := hpair _ h2.1
      exact (huniq s₁ ⟨hs₁, h1'⟩).trans (huniq s₂ ⟨hs₂, h2.2⟩).symm
    · intro p hp
      obtain ⟨s, ⟨hsS, hsEdge⟩, huniq⟩ := hpair p hp
      refine ⟨s, hsS, ?_⟩
      exact ((Classical.choose_spec (hspike s hsS)).2 p ⟨hp, hsEdge⟩).symm
  rw [hbij, Finset.card_powersetCard]

/-- Total vertex count of a standard hedgehog with body `B` and spikes `S`:
`Fintype.card V = #B + (#B).choose 2`. -/
theorem IsStandardHedgehogWith.card_univ {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {B S : Finset V} (h : IsStandardHedgehogWith H B S) :
    Fintype.card V = B.card + B.card.choose 2 := by
  have huniv : Fintype.card V = (B ∪ S).card := by rw [h.1.2.1, Finset.card_univ]
  rw [huniv, Finset.card_union_of_disjoint h.1.1, h.card_spikes]

end Hedgehogs

/-! ### 3. Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- Standard hedgehog on `Fin 3 ⊕ Fin 3` with `3`-vertex body and `3` spikes. -/
def standardHedgehogThree : UniformHypergraph 3 (Fin 3 ⊕ Fin 3) where
  edges :=
    { {Sum.inl 0, Sum.inl 1, Sum.inr 0},
      {Sum.inl 0, Sum.inl 2, Sum.inr 1},
      {Sum.inl 1, Sum.inl 2, Sum.inr 2} }
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide

private lemma mem_powersetCard_two_image_inl {m k : ℕ} {p : Finset (Fin m ⊕ Fin k)}
    (hp : p ∈ ((Finset.univ : Finset (Fin m)).image Sum.inl).powersetCard 2) :
    ∃ a b : Fin m, a < b ∧ p = {Sum.inl a, Sum.inl b} := by
  rw [Finset.mem_powersetCard] at hp
  rcases Finset.card_eq_two.mp hp.2 with ⟨x, y, hxy, rfl⟩
  have hx := Finset.mem_image.mp (hp.1 (Finset.mem_insert_self x {y}))
  have hy := Finset.mem_image.mp
    (hp.1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y))))
  rcases hx with ⟨a, _, rfl⟩
  rcases hy with ⟨b, _, rfl⟩
  have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, rfl⟩
  · exact ⟨b, a, hgt, Finset.pair_comm _ _⟩

/-- `standardHedgehogThree` is a standard hedgehog (and hence `1`-degenerate). -/
theorem isStandardHedgehog_standardHedgehogThree :
    IsStandardHedgehog standardHedgehogThree := by
  let B : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inl
  let S : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inr
  refine ⟨B, S, ⟨by decide, by decide, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    fin_cases s
    · refine ⟨{Sum.inl 0, Sum.inl 1}, ⟨by decide, by decide⟩, fun p hp ↦ ?_⟩
      rcases mem_powersetCard_two_image_inl hp.1 with ⟨a, b, hab, rfl⟩
      have hpE := hp.2
      fin_cases a <;> fin_cases b <;> revert hab hpE <;> decide
    · refine ⟨{Sum.inl 0, Sum.inl 2}, ⟨by decide, by decide⟩, fun p hp ↦ ?_⟩
      rcases mem_powersetCard_two_image_inl hp.1 with ⟨a, b, hab, rfl⟩
      have hpE := hp.2
      fin_cases a <;> fin_cases b <;> revert hab hpE <;> decide
    · refine ⟨{Sum.inl 1, Sum.inl 2}, ⟨by decide, by decide⟩, fun p hp ↦ ?_⟩
      rcases mem_powersetCard_two_image_inl hp.1 with ⟨a, b, hab, rfl⟩
      have hpE := hp.2
      fin_cases a <;> fin_cases b <;> revert hab hpE <;> decide
  · intro e he
    simp only [standardHedgehogThree, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨Sum.inr 0, by decide, {Sum.inl 0, Sum.inl 1}, by decide, by decide⟩
    · exact ⟨Sum.inr 1, by decide, {Sum.inl 0, Sum.inl 2}, by decide, by decide⟩
    · exact ⟨Sum.inr 2, by decide, {Sum.inl 1, Sum.inl 2}, by decide, by decide⟩
  · intro p hp
    rcases mem_powersetCard_two_image_inl hp with ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | (refine ⟨Sum.inr 0, ⟨by decide, by decide⟩, fun s hs ↦ ?_⟩
         have hsE := hs.2; fin_cases s <;> revert hsE <;> decide)
      | (refine ⟨Sum.inr 1, ⟨by decide, by decide⟩, fun s hs ↦ ?_⟩
         have hsE := hs.2; fin_cases s <;> revert hsE <;> decide)
      | (refine ⟨Sum.inr 2, ⟨by decide, by decide⟩, fun s hs ↦ ?_⟩
         have hsE := hs.2; fin_cases s <;> revert hsE <;> decide)

/-- The `6`-body, `9`-spike generalised hedgehog from Figure 1 (`fig:hedgehog`) on
`Fin 6 ⊕ Fin 9`, in which body pair `{0, 1}` carries two spikes (`1` and `2`). -/
def figOneHedgehog : UniformHypergraph 3 (Fin 6 ⊕ Fin 9) where
  edges :=
    { {Sum.inl 5, Sum.inl 0, Sum.inr 0},
      {Sum.inl 0, Sum.inl 1, Sum.inr 1},
      {Sum.inl 0, Sum.inl 1, Sum.inr 2},
      {Sum.inl 1, Sum.inl 2, Sum.inr 3},
      {Sum.inl 2, Sum.inl 3, Sum.inr 4},
      {Sum.inl 3, Sum.inl 4, Sum.inr 5},
      {Sum.inl 4, Sum.inl 5, Sum.inr 6},
      {Sum.inl 1, Sum.inl 4, Sum.inr 7},
      {Sum.inl 1, Sum.inl 3, Sum.inr 8} }
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma figOneHedgehog_spike_mem_of_edge (s : Fin 9)
    {p : Finset (Fin 6 ⊕ Fin 9)}
    (hp : p ∈ ((Finset.univ : Finset (Fin 6)).image Sum.inl).powersetCard 2)
    (hpE : insert (Sum.inr s) p ∈ figOneHedgehog.edges) :
    p = match s with
      | 0 => {Sum.inl 5, Sum.inl 0}
      | 1 => {Sum.inl 0, Sum.inl 1}
      | 2 => {Sum.inl 0, Sum.inl 1}
      | 3 => {Sum.inl 1, Sum.inl 2}
      | 4 => {Sum.inl 2, Sum.inl 3}
      | 5 => {Sum.inl 3, Sum.inl 4}
      | 6 => {Sum.inl 4, Sum.inl 5}
      | 7 => {Sum.inl 1, Sum.inl 4}
      | 8 => {Sum.inl 1, Sum.inl 3} := by
  rcases mem_powersetCard_two_image_inl hp with ⟨a, b, hab, rfl⟩
  fin_cases s <;> fin_cases a <;> fin_cases b <;> revert hab hpE <;> decide

/-- `figOneHedgehog` is a generalised hedgehog but not a standard hedgehog (body pair `{0, 1}`
carries two distinct spikes). -/
theorem exists_generalisedHedgehog_not_standard :
    IsGeneralisedHedgehog figOneHedgehog ∧ ¬ IsStandardHedgehog figOneHedgehog := by
  let B : Finset (Fin 6 ⊕ Fin 9) := Finset.univ.image Sum.inl
  let S : Finset (Fin 6 ⊕ Fin 9) := Finset.univ.image Sum.inr
  refine ⟨⟨B, S, by decide, by decide, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    fin_cases s
    · exact ⟨{Sum.inl 5, Sum.inl 0}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 0 hp.1 hp.2⟩
    · exact ⟨{Sum.inl 0, Sum.inl 1}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 1 hp.1 hp.2⟩
    · exact ⟨{Sum.inl 0, Sum.inl 1}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 2 hp.1 hp.2⟩
    · exact ⟨{Sum.inl 1, Sum.inl 2}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 3 hp.1 hp.2⟩
    · exact ⟨{Sum.inl 2, Sum.inl 3}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 4 hp.1 hp.2⟩
    · exact ⟨{Sum.inl 3, Sum.inl 4}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 5 hp.1 hp.2⟩
    · exact ⟨{Sum.inl 4, Sum.inl 5}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 6 hp.1 hp.2⟩
    · exact ⟨{Sum.inl 1, Sum.inl 4}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 7 hp.1 hp.2⟩
    · exact ⟨{Sum.inl 1, Sum.inl 3}, ⟨by decide, by decide⟩,
        fun p hp ↦ figOneHedgehog_spike_mem_of_edge 8 hp.1 hp.2⟩
  · intro e he
    simp only [figOneHedgehog, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Sum.inr 0, by decide, {Sum.inl 5, Sum.inl 0}, by decide, by decide⟩
    · exact ⟨Sum.inr 1, by decide, {Sum.inl 0, Sum.inl 1}, by decide, by decide⟩
    · exact ⟨Sum.inr 2, by decide, {Sum.inl 0, Sum.inl 1}, by decide, by decide⟩
    · exact ⟨Sum.inr 3, by decide, {Sum.inl 1, Sum.inl 2}, by decide, by decide⟩
    · exact ⟨Sum.inr 4, by decide, {Sum.inl 2, Sum.inl 3}, by decide, by decide⟩
    · exact ⟨Sum.inr 5, by decide, {Sum.inl 3, Sum.inl 4}, by decide, by decide⟩
    · exact ⟨Sum.inr 6, by decide, {Sum.inl 4, Sum.inl 5}, by decide, by decide⟩
    · exact ⟨Sum.inr 7, by decide, {Sum.inl 1, Sum.inl 4}, by decide, by decide⟩
    · exact ⟨Sum.inr 8, by decide, {Sum.inl 1, Sum.inl 3}, by decide, by decide⟩
  · rintro ⟨B', S', hgen, hpair⟩
    have h0_not_S' : Sum.inl 0 ∉ S' := by
      intro h0S
      have hdeg := hgen.degree_spike_eq_one h0S
      rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def] at hdeg
      exact (by decide :
        #(figOneHedgehog.edges.filter ((Sum.inl 0 : Fin 6 ⊕ Fin 9) ∈ ·)) ≠ 1) hdeg
    have h1_not_S' : Sum.inl 1 ∉ S' := by
      intro h1S
      have hdeg := hgen.degree_spike_eq_one h1S
      rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def] at hdeg
      exact (by decide :
        #(figOneHedgehog.edges.filter ((Sum.inl 1 : Fin 6 ⊕ Fin 9) ∈ ·)) ≠ 1) hdeg
    have h0_B' : Sum.inl 0 ∈ B' := by
      have hu : Sum.inl 0 ∈ B' ∪ S' := hgen.2.1 ▸ Finset.mem_univ _
      exact (Finset.mem_union.mp hu).resolve_right h0_not_S'
    have h1_B' : Sum.inl 1 ∈ B' := by
      have hu : Sum.inl 1 ∈ B' ∪ S' := hgen.2.1 ▸ Finset.mem_univ _
      exact (Finset.mem_union.mp hu).resolve_right h1_not_S'
    have hpair01 : ({Sum.inl 0, Sum.inl 1} : Finset (Fin 6 ⊕ Fin 9)) ∈ B'.powersetCard 2 :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset h0_B' (Finset.singleton_subset_iff.mpr h1_B'), by decide⟩
    have h_not_B' : ∀ s : Fin 9, insert (Sum.inr s) ({Sum.inl 0, Sum.inl 1} :
        Finset (Fin 6 ⊕ Fin 9)) ∈ figOneHedgehog.edges → Sum.inr s ∈ S' := by
      intro s he
      have hsB : Sum.inr s ∉ B' := by
        intro hsB
        obtain ⟨s', hs'S, p', _, heq⟩ := hgen.2.2.2 _ he
        have hs'_mem :
            s' ∈ insert (Sum.inr s) ({Sum.inl 0, Sum.inl 1} : Finset (Fin 6 ⊕ Fin 9)) :=
          heq ▸ Finset.mem_insert_self s' p'
        rcases Finset.mem_insert.mp hs'_mem with rfl | h01
        · exact Finset.disjoint_left.mp hgen.1 hsB hs'S
        · rcases Finset.mem_insert.mp h01 with rfl | h1
          · exact h0_not_S' hs'S
          · rw [Finset.mem_singleton] at h1
            subst h1
            exact h1_not_S' hs'S
      have hu : Sum.inr s ∈ B' ∪ S' := hgen.2.1 ▸ Finset.mem_univ _
      exact (Finset.mem_union.mp hu).resolve_left hsB
    obtain ⟨_, _, huniq⟩ := hpair {Sum.inl 0, Sum.inl 1} hpair01
    have hs1 : Sum.inr 1 ∈ S' := h_not_B' 1 (by decide)
    have hs2 : Sum.inr 2 ∈ S' := h_not_B' 2 (by decide)
    have heq12 : (Sum.inr 1 : Fin 6 ⊕ Fin 9) = Sum.inr 2 :=
      (huniq (Sum.inr 1) ⟨hs1, by decide⟩).trans (huniq (Sum.inr 2) ⟨hs2, by decide⟩).symm
    exact (by decide : (Sum.inr 1 : Fin 6 ⊕ Fin 9) ≠ Sum.inr 2) heq12

end Witnesses

end Papers.arxiv_2507_23623
