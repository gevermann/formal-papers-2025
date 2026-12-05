module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu He, Jiaxi Nie, "Generalized
   Erdős-Rogers problems for hypergraphs", arXiv:2504.03138, https://arxiv.org/abs/2504.03138v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import PaperLib.Combinatorics.Hypergraph.TightTree
public import Papers.arxiv_2504_03138.Defs

/-!
# Tight Connectivity, $k$-Shadows, Shadow Homomorphisms, and Exponents

This module defines the shadow-based concepts of He and Nie (`arXiv:2504.03138` /
`arXiv:2504.03138v1`, *Generalized Erdős–Rogers problems for hypergraphs*):

1. **$k$-tight connectivity (`IsTightlyConnected`)**: edge-ordering formulation and equivalence with
   intersection cardinality, plus the bridge from tight `r`-trees (`IsTightTree`).
2. **$k$-shadow (`shadowK`) and $2$-shadow simple graph (`shadowGraph`)**: bridge to
   `TauCeti.UniformHypergraph.shadow` (for `k = r - 1`) and `SimpleGraph.toUniformHypergraph`.
3. **Exponents `alphaExp` ($\alpha_F$) and `betaExp` ($\beta_F$)**: maximum edge-to-vertex
   ratios over nonempty-edge subgraphs of $\partial_2 F$, attainment, and strict comparison.
4. **$k$-shadow homomorphisms (`ShadowHomomorphism`, `IsShadowHomomorphic`)**: definition,
   equivalence with `IsHom` when `k = 1`, and monotonicity in `k` for `1 ≤ k₂ ≤ k₁`.

## Main declarations

- `Papers.arxiv_2504_03138.IsTightlyConnected`, `Papers.arxiv_2504_03138.isTightlyConnected_iff`
- `Papers.arxiv_2504_03138.shadowK`, `Papers.arxiv_2504_03138.shadowGraph`
- `Papers.arxiv_2504_03138.alphaExp`, `Papers.arxiv_2504_03138.betaExp`,
  `Papers.arxiv_2504_03138.betaExp_lt_alphaExp`
- `Papers.arxiv_2504_03138.ShadowHomomorphism`, `Papers.arxiv_2504_03138.IsShadowHomomorphic`,
  `Papers.arxiv_2504_03138.isShadowHomomorphic_one_iff_exists_isHom`,
  `Papers.arxiv_2504_03138.isShadowHomomorphic_mono`

## Source correspondence

- `main.tex`:
  - $k$-tight connectivity & $k$-shadow (L123, L132): `IsTightlyConnected`, `shadowK`,
    `shadowGraph`, `alphaExp`.
  - Definition 2 & basic properties (L164–L168): `ShadowHomomorphism`, `IsShadowHomomorphic`,
    `isShadowHomomorphic_one_iff_exists_isHom`, `isShadowHomomorphic_mono`.
  - Concluding Remarks exponent (L385): `betaExp`, `betaExp_lt_alphaExp`.

## Formalization Notes

- For monotonicity of $k$-shadow-homomorphisms (`main.tex:168`, $k_1 > k_2$), the statement
  requires $1 \le k_2$ (at $k_2 = 0$, $0$-shadow homomorphisms place no vertex-consistency
  constraints across distinct edges sharing a vertex).
-/

public section

namespace Papers.arxiv_2504_03138

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. $k$-tight connectivity -/

section TightConnectivity

/-- An `r`-uniform hypergraph `H` is **$k$-tightly connected** if its edges can be ordered as
$e_0, e_1, \dots, e_{t-1}$ such that each $e_i$ (`0 < i`) shares a $k$-element subset with some
earlier edge $e_j$ (`j < i`). -/
def IsTightlyConnected {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (k : ℕ) : Prop :=
  ∃ (t : ℕ) (e : Fin t → Finset V),
    Function.Injective e ∧ Set.range e = (H.edges : Set (Finset V)) ∧
      ∀ i : Fin t, 0 < i.1 →
        ∃ j : Fin t, j < i ∧ ∃ S : Finset V, #S = k ∧ S ⊆ e i ∧ S ⊆ e j

/-- Definitional expansion of `IsTightlyConnected`. -/
theorem isTightlyConnected_def {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (k : ℕ) :
    IsTightlyConnected H k =
      ∃ (t : ℕ) (e : Fin t → Finset V),
        Function.Injective e ∧ Set.range e = (H.edges : Set (Finset V)) ∧
          ∀ i : Fin t, 0 < i.1 →
            ∃ j : Fin t, j < i ∧ ∃ S : Finset V, #S = k ∧ S ⊆ e i ∧ S ⊆ e j := by rfl

/-- Intersection-cardinality characterization of `IsTightlyConnected`. -/
theorem isTightlyConnected_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {k : ℕ} :
    IsTightlyConnected H k ↔
      ∃ (t : ℕ) (e : Fin t → Finset V),
        Function.Injective e ∧ Finset.univ.image e = H.edges ∧
          ∀ i : Fin t, 0 < i.1 → ∃ j : Fin t, j < i ∧ k ≤ #(e i ∩ e j) := by
  rw [isTightlyConnected_def]
  constructor
  · rintro ⟨t, e, hinj, hrange, hconn⟩
    refine ⟨t, e, hinj, ?_, fun i hi ↦ ?_⟩
    · ext f
      have hf : f ∈ Set.range e ↔ f ∈ (H.edges : Set (Finset V)) := by rw [hrange]
      simpa using hf
    · obtain ⟨j, hji, S, hSk, hSi, hSj⟩ := hconn i hi
      exact ⟨j, hji, hSk ▸ Finset.card_le_card (Finset.subset_inter hSi hSj)⟩
  · rintro ⟨t, e, hinj, himg, hconn⟩
    refine ⟨t, e, hinj, ?_, fun i hi ↦ ?_⟩
    · ext f
      have hf : f ∈ Finset.univ.image e ↔ f ∈ H.edges := by rw [himg]
      simpa using hf
    · obtain ⟨j, hji, hcard⟩ := hconn i hi
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨j, hji, S, hScard, hSsub.trans Finset.inter_subset_left,
        hSsub.trans Finset.inter_subset_right⟩

/-- Every tight `r`-tree is `(r - 1)`-tightly connected. -/
theorem isTightlyConnected_of_isTightTree {r : ℕ} {V : Type*} [DecidableEq V]
    {T : UniformHypergraph r V} (hT : T.IsTightTree) :
    IsTightlyConnected T (r - 1) := by
  rw [isTightlyConnected_iff]
  rcases hT with ⟨t, e, hord⟩
  refine ⟨t, e, hord.injective, hord.2.1, fun i hi ↦ ?_⟩
  obtain ⟨z, p, hpi, hzi, _, hsub⟩ := hord.2.2 i hi
  refine ⟨p, hpi, ?_⟩
  have hsub_inter : (e i).erase z ⊆ e i ∩ e p :=
    Finset.subset_inter (Finset.erase_subset z (e i)) hsub
  have hcard : #((e i).erase z) = r - 1 := by
    rw [Finset.card_erase_of_mem hzi, T.edge_card (e i) (hord.mem_edges i)]
  exact hcard ▸ Finset.card_le_card hsub_inter

end TightConnectivity

/-! ### 2. $k$-shadow and $2$-shadow simple graph -/

section ShadowK

/-- The **$k$-shadow** $\partial_k H$ of an `r`-uniform hypergraph `H`: the `k`-uniform hypergraph
whose edges are all `k`-element subsets of edges of `H`. -/
noncomputable def shadowK {r : ℕ} {V : Type*} (k : ℕ) (H : UniformHypergraph r V) :
    UniformHypergraph k V where
  edges := by
    classical
    exact H.edges.biUnion (·.powersetCard k)
  edge_card S hS := by
    classical
    rcases Finset.mem_biUnion.mp hS with ⟨e, _, hSe⟩
    exact (Finset.mem_powersetCard.mp hSe).2

/-- Definitional unfolding of `shadowK`. -/
theorem shadowK_def {r : ℕ} {V : Type*} (k : ℕ) (H : UniformHypergraph r V) :
    shadowK k H = ⟨by classical exact H.edges.biUnion (·.powersetCard k), fun S hS ↦ by
      classical
      rcases Finset.mem_biUnion.mp hS with ⟨e, _, hSe⟩
      exact (Finset.mem_powersetCard.mp hSe).2⟩ := by rfl

private lemma mem_shadowK_edges_aux {r : ℕ} {V : Type*} {k : ℕ}
    {H : UniformHypergraph r V} {S : Finset V} :
    S ∈ (shadowK k H).edges ↔ #S = k ∧ ∃ e ∈ H.edges, S ⊆ e := by
  classical
  have h1 : S ∈ (shadowK k H).edges ↔ S ∈ H.edges.biUnion (·.powersetCard k) := Iff.rfl
  rw [h1]
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
  exact ⟨fun ⟨e, he, hSe, hSk⟩ ↦ ⟨hSk, e, he, hSe⟩, fun ⟨hSk, e, he, hSe⟩ ↦ ⟨e, he, hSe, hSk⟩⟩

/-- Membership characterization for `(shadowK k H).edges`. -/
@[simp]
theorem mem_shadowK_edges_iff {r : ℕ} {V : Type*} {k : ℕ}
    {H : UniformHypergraph r V} {S : Finset V} :
    S ∈ (shadowK k H).edges ↔ #S = k ∧ ∃ e ∈ H.edges, S ⊆ e :=
  mem_shadowK_edges_aux

/-- For `1 ≤ r`, the `(r - 1)`-shadow hypergraph `(shadowK (r - 1) H).edges` agrees with
`TauCeti.UniformHypergraph.shadow`. -/
theorem edges_shadowK_pred_eq_shadow {r : ℕ} {V : Type*} [DecidableEq V] (hr : 1 ≤ r)
    (H : UniformHypergraph r V) :
    (shadowK (r - 1) H).edges = H.shadow := by
  ext S
  rw [mem_shadowK_edges_iff, mem_shadow_iff hr]

/-- The $2$-shadow of `F` as a `SimpleGraph`: two distinct vertices are adjacent iff they lie in a
common edge of `F`. -/
def shadowGraph {r : ℕ} {U : Type*} (F : UniformHypergraph r U) : SimpleGraph U where
  Adj u v := u ≠ v ∧ ∃ e ∈ F.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ ⟨hne, e, he, hu, hv⟩ ↦ ⟨hne.symm, e, he, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `shadowGraph`. -/
theorem shadowGraph_def {r : ℕ} {U : Type*} (F : UniformHypergraph r U) :
    shadowGraph F =
      ⟨fun u v ↦ u ≠ v ∧ ∃ e ∈ F.edges, u ∈ e ∧ v ∈ e,
        ⟨fun _ _ ⟨hne, e, he, hu, hv⟩ ↦ ⟨hne.symm, e, he, hv, hu⟩⟩,
        ⟨fun _ h ↦ h.1 rfl⟩⟩ := by rfl

/-- Adjacency characterization for `shadowGraph F`. -/
@[simp]
theorem shadowGraph_adj_iff {r : ℕ} {U : Type*} {F : UniformHypergraph r U} {u v : U} :
    (shadowGraph F).Adj u v ↔ u ≠ v ∧ ∃ e ∈ F.edges, u ∈ e ∧ v ∈ e := by rfl

/-- An unordered pair `{u, v}` is an edge of `shadowK 2 F` iff `u` and `v` are adjacent in
`shadowGraph F`. -/
theorem pair_mem_shadowK_two_iff {r : ℕ} {U : Type*} [DecidableEq U]
    {F : UniformHypergraph r U} {u v : U} :
    ({u, v} : Finset U) ∈ (shadowK 2 F).edges ↔ (shadowGraph F).Adj u v := by
  rw [mem_shadowK_edges_iff, shadowGraph_adj_iff]
  constructor
  · rintro ⟨hcard, e, he, hsub⟩
    have hne : u ≠ v := fun h ↦ by subst h; simp at hcard
    exact ⟨hne, e, he, hsub (Finset.mem_insert_self _ _),
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · rintro ⟨hne, e, he, hu, hv⟩
    exact ⟨Finset.card_pair hne, e, he, Finset.insert_subset_iff.mpr
      ⟨hu, Finset.singleton_subset_iff.mpr hv⟩⟩

/-- On a finite vertex type, `(shadowGraph F).toUniformHypergraph` equals `shadowK 2 F`. -/
theorem shadowGraph_toUniformHypergraph {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) [DecidableRel (shadowGraph F).Adj] :
    (shadowGraph F).toUniformHypergraph = shadowK 2 F := by
  ext e
  constructor
  · intro he
    rw [SimpleGraph.mem_toUniformHypergraph_edges] at he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he.card_eq
    have hadj : (shadowGraph F).Adj u v := he.1 (by simp) (by simp) huv
    exact pair_mem_shadowK_two_iff.mpr hadj
  · intro he
    rw [mem_shadowK_edges_iff] at he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he.1
    rw [SimpleGraph.insert_mem_toUniformHypergraph_edges]
    exact pair_mem_shadowK_two_iff.mp (mem_shadowK_edges_iff.mpr he)

/-- For `2 ≤ r`, `shadowGraph F` has an edge if and only if `F` has an edge. -/
theorem shadowGraph_edgeSet_nonempty_iff {r : ℕ} {U : Type*} (hr : 2 ≤ r)
    {F : UniformHypergraph r U} :
    (shadowGraph F).edgeSet.Nonempty ↔ F.edges.Nonempty := by
  classical
  constructor
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, shadowGraph_adj_iff] at he
    exact ⟨_, he.2.choose_spec.1⟩
  · rintro ⟨e, he⟩
    have h2 : 2 ≤ #e := (F.edge_card e he).symm ▸ hr
    obtain ⟨S, hSe, hS2⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS2
    refine ⟨s(u, v), ?_⟩
    rw [SimpleGraph.mem_edgeSet, shadowGraph_adj_iff]
    exact ⟨huv, e, he, hSe (Finset.mem_insert_self _ _),
      hSe (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

end ShadowK

/-! ### 3. Shadow density exponents $\alpha_F$ and $\beta_F$ -/

section Exponents

/-- The exponent
$\alpha_F = \max_{\emptyset \neq F' \subseteq \partial_2 F} \frac{e(F') + 1}{v(F') - 1}$,
taking the value `0` when $\partial_2 F$ has no edges (`sSup ∅ = 0`). -/
noncomputable def alphaExp {r : ℕ} {U_F : Type*} (F : UniformHypergraph r U_F) : ℝ :=
  sSup ((fun H : (shadowGraph F).Subgraph ↦
      ((H.edgeSet.ncard : ℝ) + 1) / ((H.verts.ncard : ℝ) - 1)) ''
    {H : (shadowGraph F).Subgraph | H.edgeSet.Nonempty})

/-- Definitional unfolding of `alphaExp`. -/
theorem alphaExp_def {r : ℕ} {U_F : Type*} (F : UniformHypergraph r U_F) :
    alphaExp F =
      sSup ((fun H : (shadowGraph F).Subgraph ↦
          ((H.edgeSet.ncard : ℝ) + 1) / ((H.verts.ncard : ℝ) - 1)) ''
        {H : (shadowGraph F).Subgraph | H.edgeSet.Nonempty}) := by rfl

/-- The exponent
$\beta_F = \max_{\emptyset \neq F' \subseteq \partial_2 F} \frac{e(F')}{v(F') - 1}$,
taking the value `0` when $\partial_2 F$ has no edges (`sSup ∅ = 0`). -/
noncomputable def betaExp {r : ℕ} {U_F : Type*} (F : UniformHypergraph r U_F) : ℝ :=
  sSup ((fun H : (shadowGraph F).Subgraph ↦
      (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1)) ''
    {H : (shadowGraph F).Subgraph | H.edgeSet.Nonempty})

/-- Definitional unfolding of `betaExp`. -/
theorem betaExp_def {r : ℕ} {U_F : Type*} (F : UniformHypergraph r U_F) :
    betaExp F =
      sSup ((fun H : (shadowGraph F).Subgraph ↦
          (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1)) ''
        {H : (shadowGraph F).Subgraph | H.edgeSet.Nonempty}) := by rfl

private lemma subgraph_two_le_verts_ncard {U : Type*} [Finite U] {G : SimpleGraph U}
    {H : G.Subgraph} (hH : H.edgeSet.Nonempty) : 2 ≤ H.verts.ncard := by
  obtain ⟨e, he⟩ := hH
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he
  have hne : u ≠ v := he.ne
  have hsub : ({u, v} : Set U) ⊆ H.verts := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact H.edge_vert he
    · exact H.edge_vert he.symm
  have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_pair hne] at hnc

private lemma alphaExp_set_nonneg {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) :
    ∀ x ∈ (fun H : (shadowGraph F).Subgraph ↦
        ((H.edgeSet.ncard : ℝ) + 1) / ((H.verts.ncard : ℝ) - 1)) ''
      {H : (shadowGraph F).Subgraph | H.edgeSet.Nonempty}, 0 ≤ x := by
  rintro x ⟨H, hH, rfl⟩
  have hv2 : (2 : ℝ) ≤ (H.verts.ncard : ℝ) := by
    exact_mod_cast subgraph_two_le_verts_ncard hH
  have hden : (0 : ℝ) < (H.verts.ncard : ℝ) - 1 := by linarith
  positivity

private lemma betaExp_set_nonneg {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) :
    ∀ x ∈ (fun H : (shadowGraph F).Subgraph ↦
        (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1)) ''
      {H : (shadowGraph F).Subgraph | H.edgeSet.Nonempty}, 0 ≤ x := by
  rintro x ⟨H, hH, rfl⟩
  have hv2 : (2 : ℝ) ≤ (H.verts.ncard : ℝ) := by
    exact_mod_cast subgraph_two_le_verts_ncard hH
  have hden : (0 : ℝ) < (H.verts.ncard : ℝ) - 1 := by linarith
  positivity

/-- `alphaExp F` is always nonnegative. -/
theorem alphaExp_nonneg {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) : 0 ≤ alphaExp F := by
  rw [alphaExp_def]
  exact Real.sSup_nonneg (alphaExp_set_nonneg F)

/-- `betaExp F` is always nonnegative. -/
theorem betaExp_nonneg {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) : 0 ≤ betaExp F := by
  rw [betaExp_def]
  exact Real.sSup_nonneg (betaExp_set_nonneg F)

/-- When `shadowGraph F` has no edges, `alphaExp F = 0`. -/
theorem alphaExp_eq_zero_of_not_nonempty {r : ℕ} {U_F : Type*} (F : UniformHypergraph r U_F)
    (hF : ¬ (shadowGraph F).edgeSet.Nonempty) : alphaExp F = 0 := by
  have hempty : {H : (shadowGraph F).Subgraph | H.edgeSet.Nonempty} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hH ↦ hF (hH.mono H.edgeSet_subset)
  rw [alphaExp_def, hempty, Set.image_empty, Real.sSup_empty]

/-- When `shadowGraph F` has no edges, `betaExp F = 0`. -/
theorem betaExp_eq_zero_of_not_nonempty {r : ℕ} {U_F : Type*} (F : UniformHypergraph r U_F)
    (hF : ¬ (shadowGraph F).edgeSet.Nonempty) : betaExp F = 0 := by
  have hempty : {H : (shadowGraph F).Subgraph | H.edgeSet.Nonempty} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hH ↦ hF (hH.mono H.edgeSet_subset)
  rw [betaExp_def, hempty, Set.image_empty, Real.sSup_empty]

/-- Every nonempty-edge subgraph `H` of `shadowGraph F` gives a lower bound on `alphaExp F`. -/
theorem le_alphaExp_of_subgraph {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) {H : (shadowGraph F).Subgraph} (hH : H.edgeSet.Nonempty) :
    ((H.edgeSet.ncard : ℝ) + 1) / ((H.verts.ncard : ℝ) - 1) ≤ alphaExp F := by
  rw [alphaExp_def]
  have hfin : ((fun K : (shadowGraph F).Subgraph ↦
        ((K.edgeSet.ncard : ℝ) + 1) / ((K.verts.ncard : ℝ) - 1)) ''
      {K : (shadowGraph F).Subgraph | K.edgeSet.Nonempty}).Finite :=
    (Set.toFinite _).image _
  exact le_csSup hfin.bddAbove ⟨H, hH, rfl⟩

/-- Every nonempty-edge subgraph `H` of `shadowGraph F` gives a lower bound on `betaExp F`. -/
theorem le_betaExp_of_subgraph {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) {H : (shadowGraph F).Subgraph} (hH : H.edgeSet.Nonempty) :
    (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤ betaExp F := by
  rw [betaExp_def]
  have hfin : ((fun K : (shadowGraph F).Subgraph ↦
        (K.edgeSet.ncard : ℝ) / ((K.verts.ncard : ℝ) - 1)) ''
      {K : (shadowGraph F).Subgraph | K.edgeSet.Nonempty}).Finite :=
    (Set.toFinite _).image _
  exact le_csSup hfin.bddAbove ⟨H, hH, rfl⟩

/-- Whenever `shadowGraph F` has at least one edge, `betaExp F` is attained by some nonempty-edge
subgraph `H` of `shadowGraph F`. -/
theorem exists_subgraph_eq_betaExp {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) (hF : (shadowGraph F).edgeSet.Nonempty) :
    ∃ H : (shadowGraph F).Subgraph, H.edgeSet.Nonempty ∧
      betaExp F = (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) := by
  let S : Set ℝ := (fun K : (shadowGraph F).Subgraph ↦
      (K.edgeSet.ncard : ℝ) / ((K.verts.ncard : ℝ) - 1)) ''
    {K : (shadowGraph F).Subgraph | K.edgeSet.Nonempty}
  have hfin : S.Finite := (Set.toFinite {K : (shadowGraph F).Subgraph | K.edgeSet.Nonempty}).image _
  have hne : S.Nonempty := ⟨_, ⊤, by simpa using hF, rfl⟩
  rcases hfin.isCompact.sSup_mem hne with ⟨H, hH, hEq⟩
  exact ⟨H, hH, by rw [betaExp_def]; exact hEq.symm⟩

/-- Strictly stronger exponent comparison: whenever `shadowGraph F` has at least one edge,
`betaExp F < alphaExp F`. -/
theorem betaExp_lt_alphaExp {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) (hF : (shadowGraph F).edgeSet.Nonempty) :
    betaExp F < alphaExp F := by
  obtain ⟨H, hH, hEq⟩ := exists_subgraph_eq_betaExp F hF
  have hv2 : (2 : ℝ) ≤ (H.verts.ncard : ℝ) := by
    exact_mod_cast subgraph_two_le_verts_ncard hH
  have hden : (0 : ℝ) < (H.verts.ncard : ℝ) - 1 := by linarith
  have hlt : (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) <
      ((H.edgeSet.ncard : ℝ) + 1) / ((H.verts.ncard : ℝ) - 1) :=
    div_lt_div_of_pos_right (lt_add_one _) hden
  exact (hEq ▸ hlt).trans_le (le_alphaExp_of_subgraph F hH)

end Exponents

/-! ### 4. $k$-shadow homomorphisms -/

section ShadowHomomorphism

/-- A **$k$-shadow homomorphism** from `F` to `G`: for every $S \in \partial_k F$, an image set
`target S ∈ ∂_k G` and a bijection `bij S : S ≃ target S`, such that along every edge
`e ∈ F.edges` there exists `e' ∈ G.edges` and a bijection `g : e ≃ e'` extending `bij` on every
`k`-subset `S ⊆ e`. -/
@[ext]
structure ShadowHomomorphism {r : ℕ} {U_F U_G : Type*} (k : ℕ)
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) where
  /-- Image `k`-set in $\partial_k G$ for each `k`-set $S \in \partial_k F$. -/
  target : ↥(shadowK k F).edges → Finset U_G
  /-- Every target `k`-set lies in $\partial_k G$. -/
  target_mem : ∀ S : ↥(shadowK k F).edges, target S ∈ (shadowK k G).edges
  /-- Choice of bijection $g_S : S \simeq f(S)$ for each $S \in \partial_k F$. -/
  bij : ∀ S : ↥(shadowK k F).edges, ↥S.1 ≃ ↥(target S)
  /-- Along every edge $e \in E(F)$, the bijections $\{g_S\}_{S \in \binom{e}{k}}$ glue to a
  bijection $g : e \simeq e'$ onto an edge $e' \in E(G)$. -/
  glues : ∀ e ∈ F.edges, ∃ e' ∈ G.edges, ∃ g : ↥e ≃ ↥e',
    ∀ (S : Finset U_F) (hSe : S ⊆ e) (hS : S ∈ (shadowK k F).edges) (x : ↥S),
      (g ⟨x.1, hSe x.2⟩).1 = (bij ⟨S, hS⟩ x).1

/-- `F` is **$k$-shadow-homomorphic** to `G` (`IsShadowHomomorphic k F G`) if there exists a
`ShadowHomomorphism k F G`. -/
def IsShadowHomomorphic {r : ℕ} {U_F U_G : Type*} (k : ℕ)
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) : Prop :=
  Nonempty (ShadowHomomorphism k F G)

/-- Definitional unfolding of `IsShadowHomomorphic`. -/
theorem isShadowHomomorphic_def {r : ℕ} {U_F U_G : Type*} (k : ℕ)
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) :
    IsShadowHomomorphic k F G = Nonempty (ShadowHomomorphism k F G) := by rfl

/-- Characterization of `IsShadowHomomorphic`. -/
@[simp]
theorem isShadowHomomorphic_iff {r : ℕ} {U_F U_G : Type*} {k : ℕ}
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G} :
    IsShadowHomomorphic k F G ↔ Nonempty (ShadowHomomorphism k F G) := by rfl

private noncomputable def finsetImageEquiv {α β : Type*} [DecidableEq β]
    (f : α → β) (s : Finset α) (hinj : Set.InjOn f s) : ↥s ≃ ↥(s.image f) :=
  ⟨fun x ↦ ⟨f x.1, Finset.mem_image_of_mem f x.2⟩,
   fun y ↦ ⟨Classical.choose (Finset.mem_image.mp y.2),
     (Classical.choose_spec (Finset.mem_image.mp y.2)).1⟩,
   fun x ↦ Subtype.ext (hinj
     (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem f x.2))).1 x.2
     (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem f x.2))).2),
   fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2⟩

/-- Every hypergraph homomorphism `φ : F.IsHom G` induces a `k`-shadow homomorphism for any
`k : ℕ`. -/
noncomputable def ShadowHomomorphism.ofIsHom {r : ℕ} {U_F U_G : Type*} [DecidableEq U_G]
    (k : ℕ) {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    {φ : U_F → U_G} (hφ : F.IsHom G φ) : ShadowHomomorphism k F G := by
  classical
  refine
    { target := fun S ↦ S.1.image φ
      target_mem := fun S ↦ by
        rcases mem_shadowK_edges_iff.mp S.2 with ⟨hSk, e, he, hSe⟩
        have hinj : Set.InjOn φ S.1 := (hφ.injOn he).mono hSe
        exact mem_shadowK_edges_iff.mpr
          ⟨by rw [Finset.card_image_of_injOn hinj, hSk], e.image φ, hφ.image_mem he,
            Finset.image_subset_image hSe⟩
      bij := fun S ↦
        let hinj : Set.InjOn φ S.1 := by
          rcases mem_shadowK_edges_iff.mp S.2 with ⟨_, e, he, hSe⟩
          exact (hφ.injOn he).mono hSe
        finsetImageEquiv φ S.1 hinj
      glues := fun e he ↦ by
        have hinj : Set.InjOn φ e := hφ.injOn he
        refine ⟨e.image φ, hφ.image_mem he, finsetImageEquiv φ e hinj, ?_⟩
        intro S _ _ x
        rfl }

/-- A `1`-shadow homomorphism into `G` (with `U_G` nonempty) yields a hypergraph homomorphism
`F → G`, so `IsShadowHomomorphic 1 F G ↔ ∃ φ, F.IsHom G φ`. -/
theorem isShadowHomomorphic_one_iff_exists_isHom {r : ℕ} {U_F U_G : Type*}
    [DecidableEq U_G] [Nonempty U_G]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G} :
    IsShadowHomomorphic 1 F G ↔ ∃ φ : U_F → U_G, F.IsHom G φ := by
  classical
  constructor
  · rintro ⟨ψ⟩
    let v₀ : U_G := Classical.arbitrary U_G
    let φ : U_F → U_G := fun u ↦
      if h : ({u} : Finset U_F) ∈ (shadowK 1 F).edges then
        (ψ.bij ⟨{u}, h⟩ ⟨u, Finset.mem_singleton_self u⟩).1
      else v₀
    refine ⟨φ, isHom_iff.mpr fun e he ↦ ?_⟩
    obtain ⟨e', he', g, hg⟩ := ψ.glues e he
    have he_eq : e.image φ = e' := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hsing : ({u} : Finset U_F) ∈ (shadowK 1 F).edges :=
          mem_shadowK_edges_iff.mpr ⟨Finset.card_singleton u, e, he,
            Finset.singleton_subset_iff.mpr hu⟩
        have hval : φ u = (g ⟨u, hu⟩).1 := by
          dsimp only [φ]
          rw [dite_eq_left hsing]
          exact (hg {u} (Finset.singleton_subset_iff.mpr hu) hsing
            ⟨u, Finset.mem_singleton_self u⟩).symm
        rw [hval]
        exact (g ⟨u, hu⟩).2
      · intro hy
        let x : ↥e := g.symm ⟨y, hy⟩
        have hx_mem : x.1 ∈ e := x.2
        have hsing : ({x.1} : Finset U_F) ∈ (shadowK 1 F).edges :=
          mem_shadowK_edges_iff.mpr ⟨Finset.card_singleton x.1, e, he,
            Finset.singleton_subset_iff.mpr hx_mem⟩
        have hval : φ x.1 = y := by
          dsimp only [φ]
          rw [dite_eq_left hsing]
          have h1 := (hg {x.1} (Finset.singleton_subset_iff.mpr hx_mem) hsing
            ⟨x.1, Finset.mem_singleton_self x.1⟩).symm
          have hx' : (⟨x.1, hx_mem⟩ : ↥e) = x := Subtype.ext rfl
          rw [h1, hx']
          simp [x]
        exact ⟨x.1, hx_mem, hval⟩
    rwa [he_eq]
  · rintro ⟨φ, hφ⟩
    exact ⟨ShadowHomomorphism.ofIsHom 1 hφ⟩

/-- Monotonicity of `IsShadowHomomorphic` in `k`: for `1 ≤ k₂ ≤ k₁`, if `F` is
`k₂`-shadow-homomorphic to `G`, then `F` is `k₁`-shadow-homomorphic to `G`. -/
theorem isShadowHomomorphic_mono {r : ℕ} {U_F U_G : Type*} {k₁ k₂ : ℕ}
    (hk₂ : 1 ≤ k₂) (hk : k₂ ≤ k₁)
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (h : IsShadowHomomorphic k₂ F G) : IsShadowHomomorphic k₁ F G := by
  classical
  rcases h with ⟨ψ⟩
  have hvertex_mem : ∀ (S : ↥(shadowK k₁ F).edges) (x : ↥S.1),
      ∃ T : Finset U_F, T ⊆ S.1 ∧ x.1 ∈ T ∧ T ∈ (shadowK k₂ F).edges := by
    intro S x
    rcases mem_shadowK_edges_iff.mp S.2 with ⟨hSk1, e, he, hSe⟩
    have hxS : x.1 ∈ S.1 := x.2
    have hcard_erase : k₂ - 1 ≤ #(S.1.erase x.1) := by
      rw [Finset.card_erase_of_mem hxS, hSk1]
      omega
    obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq hcard_erase
    let T : Finset U_F := insert x.1 T₀
    have hxT₀ : x.1 ∉ T₀ := fun hx ↦ Finset.notMem_erase x.1 S.1 (hT₀sub hx)
    have hTcard : #T = k₂ := by
      rw [Finset.card_insert_of_notMem hxT₀, hT₀card]
      omega
    have hTS : T ⊆ S.1 := Finset.insert_subset_iff.mpr
      ⟨hxS, hT₀sub.trans (Finset.erase_subset _ _)⟩
    exact ⟨T, hTS, Finset.mem_insert_self _ _,
      mem_shadowK_edges_iff.mpr ⟨hTcard, e, he, hTS.trans hSe⟩⟩
  let pickT : ∀ (S : ↥(shadowK k₁ F).edges), ↥S.1 → Finset U_F :=
    fun S x ↦ Classical.choose (hvertex_mem S x)
  have hpickT : ∀ (S : ↥(shadowK k₁ F).edges) (x : ↥S.1),
      pickT S x ⊆ S.1 ∧ x.1 ∈ pickT S x ∧ pickT S x ∈ (shadowK k₂ F).edges :=
    fun S x ↦ Classical.choose_spec (hvertex_mem S x)
  let fmap : ∀ (S : ↥(shadowK k₁ F).edges), ↥S.1 → U_G := fun S x ↦
    (ψ.bij ⟨pickT S x, (hpickT S x).2.2⟩ ⟨x.1, (hpickT S x).2.1⟩).1
  have hmap_glues : ∀ {e : Finset U_F} (he : e ∈ F.edges)
      {e' : Finset U_G} {g : ↥e ≃ ↥e'}
      (hg : ∀ (T : Finset U_F) (hTe : T ⊆ e) (hT : T ∈ (shadowK k₂ F).edges) (y : ↥T),
        (g ⟨y.1, hTe y.2⟩).1 = (ψ.bij ⟨T, hT⟩ y).1)
      (S : ↥(shadowK k₁ F).edges) (hSe : S.1 ⊆ e) (x : ↥S.1),
      fmap S x = (g ⟨x.1, hSe x.2⟩).1 := by
    intro e _ e' g hg S hSe x
    have hT := hpickT S x
    exact (hg (pickT S x) (hT.1.trans hSe) hT.2.2 ⟨x.1, hT.2.1⟩).symm
  have hinj_S : ∀ S : ↥(shadowK k₁ F).edges, Function.Injective (fmap S) := by
    intro S x₁ x₂ hEq
    rcases mem_shadowK_edges_iff.mp S.2 with ⟨_, e, he, hSe⟩
    obtain ⟨e', he', g, hg⟩ := ψ.glues e he
    rw [hmap_glues he hg S hSe x₁, hmap_glues he hg S hSe x₂] at hEq
    have hgEq : (⟨x₁.1, hSe x₁.2⟩ : ↥e) = ⟨x₂.1, hSe x₂.2⟩ := g.injective (Subtype.ext hEq)
    exact Subtype.ext (congrArg (fun z : ↥e ↦ z.1) hgEq)
  have htarget_mem : ∀ S : ↥(shadowK k₁ F).edges,
      Finset.univ.image (fmap S) ∈ (shadowK k₁ G).edges := by
    intro S
    rcases mem_shadowK_edges_iff.mp S.2 with ⟨hSk1, e, he, hSe⟩
    obtain ⟨e', he', g, hg⟩ := ψ.glues e he
    refine mem_shadowK_edges_iff.mpr ⟨?_, e', he', ?_⟩
    · rw [Finset.card_image_of_injective _ (hinj_S S), Finset.card_univ, Fintype.card_coe, hSk1]
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      rw [hmap_glues he hg S hSe x]
      exact (g ⟨x.1, hSe x.2⟩).2
  refine ⟨{
    target := fun S ↦ Finset.univ.image (fmap S)
    target_mem := htarget_mem
    bij := fun S ↦ Equiv.ofBijective
      (fun x ↦ ⟨fmap S x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      ⟨fun x₁ x₂ hEq ↦ hinj_S S (congrArg Subtype.val hEq), fun y ↦ by
        rcases Finset.mem_image.mp y.2 with ⟨x, _, hfx⟩
        exact ⟨x, Subtype.ext hfx⟩⟩
    glues := fun e he ↦ by
      obtain ⟨e', he', g, hg⟩ := ψ.glues e he
      refine ⟨e', he', g, fun S hSe hS x ↦ ?_⟩
      exact (hmap_glues he hg ⟨S, hS⟩ hSe x).symm }⟩

end ShadowHomomorphism

end Papers.arxiv_2504_03138
