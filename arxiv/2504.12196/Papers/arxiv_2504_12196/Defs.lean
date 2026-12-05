module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions: Random Ordered Hypergraphs and Ordered Loose Paths

Shared probabilistic, combinatorial, and asymptotic definitions for Dudek–Frieze–Pegden
(*Loose paths in random ordered hypergraphs*, `arXiv:2504.12196`, rev. 2026-04-02).

## Main declarations

- `Papers.arxiv_2504_12196.EdgeIndex`, `EdgeConfig`, `hypergraphMeasure`, `fromEdgeConfig`,
  `edgeConfigEquiv`, `hypergraphMeasure_real_edges_subset`: binomial random `r`-uniform
  hypergraph $H^{(r)}(V, p)$ on `TauCeti.UniformHypergraph r V`.
- `Papers.arxiv_2504_12196.IsOrderedLoosePath`, `vertexPathEdge`, `vertexPathEdges`,
  `IsVertexOrderedLoosePath`, `orderedLoosePathEquiv`: edge-sequence and vertex-set ordered
  loose paths and their bijection for `2 ≤ r` and `1 ≤ ℓ`.
- `Papers.arxiv_2504_12196.maxOrderedLoosePathLength`, `orderedLoosePathCount`,
  `integral_orderedLoosePathCount`, `hypergraphMeasure_real_le_maxOrderedLoosePathLength`:
  longest path length $\ell_{\max}$, path count $X$, first moment, and Markov upper bound.
- `Papers.arxiv_2504_12196.IsMuchLess`, `HoldsAAS`: `A ≪ B` and `a.a.s.` helpers.

## Source correspondence

- Abstract (`LongOrderedPaths_rev_4_1_2026.tex`, L202): `IsOrderedLoosePath`.
- Section 1 (`L210`), Section 5 (`L622`): `vertexPathEdge`, `vertexPathEdges`,
  `IsVertexOrderedLoosePath`, `orderedLoosePathEquiv`, `maxOrderedLoosePathLength`,
  `orderedLoosePathCount`.
- Section 1 (`L236`): `maxOrderedLoosePathLength_le_div_real`.
- Section 1 (`L244`): `IsMuchLess`, `HoldsAAS`.
- Section 5 (`L625`), Section 6.2 (`L787`): `integral_orderedLoosePathCount`,
  `hypergraphMeasure_real_le_maxOrderedLoosePathLength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12196

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Random `r`-uniform hypergraph model -/

section RandomHypergraph

/-- Index set of `r`-element vertex subsets on `V`. -/
abbrev EdgeIndex (r : ℕ) (V : Type*) : Type _ := {e : Finset V // #e = r}

/-- Boolean edge configuration space for `r`-uniform hypergraphs on `V`. -/
abbrev EdgeConfig (r : ℕ) (V : Type*) : Type _ := EdgeIndex r V → Bool

private lemma measurableSet_edgeConfig {r : ℕ} {V : Type*} [Finite V]
    (S : Set (EdgeConfig r V)) : MeasurableSet S := by
  rw [show (MeasurableSpace.pi : MeasurableSpace (EdgeConfig r V)) = ⊤ from
    measurableSpace_pi_bool_eq_top]
  trivial

/-- The binomial random `r`-uniform hypergraph probability measure on `EdgeConfig r V`. -/
noncomputable def hypergraphMeasure (r : ℕ) (V : Type*) (p : I) :
    Measure (EdgeConfig r V) :=
  bernoulliHomMeasure (EdgeIndex r V) p

/-- Definitional unfolding of `hypergraphMeasure`. -/
lemma hypergraphMeasure_def (r : ℕ) (V : Type*) (p : I) :
    hypergraphMeasure r V p = bernoulliHomMeasure (EdgeIndex r V) p := by rfl

/-- `hypergraphMeasure r V p` is a probability measure. -/
instance instIsProbabilityMeasureHypergraphMeasure (r : ℕ) (V : Type*) (p : I) :
    IsProbabilityMeasure (hypergraphMeasure r V p) := by
  rw [hypergraphMeasure_def]; infer_instance

/-- Convert a Boolean edge configuration `ω : EdgeConfig r V` into a
`TauCeti.UniformHypergraph r V`. -/
def fromEdgeConfig {r : ℕ} {V : Type*} [Fintype V] (ω : EdgeConfig r V) :
    TauCeti.UniformHypergraph r V where
  edges :=
    ((univ.powersetCard r).attach.filter
      (fun e ↦ ω ⟨e.1, (mem_powersetCard.mp e.2).2⟩ = true)).map
        ⟨Subtype.val, Subtype.val_injective⟩
  edge_card e he := by
    rcases mem_map.mp he with ⟨x, _, rfl⟩; exact (mem_powersetCard.mp x.2).2

/-- Definitional unfolding of `fromEdgeConfig`. -/
lemma fromEdgeConfig_def {r : ℕ} {V : Type*} [Fintype V] (ω : EdgeConfig r V) :
    fromEdgeConfig ω =
      ⟨((univ.powersetCard r).attach.filter
        (fun e ↦ ω ⟨e.1, (mem_powersetCard.mp e.2).2⟩ = true)).map
          ⟨Subtype.val, Subtype.val_injective⟩,
       fun _ he ↦ by
         rcases mem_map.mp he with ⟨x, _, rfl⟩
         exact (mem_powersetCard.mp x.2).2⟩ := by rfl

/-- Membership characterization for `(fromEdgeConfig ω).edges`. -/
@[simp]
lemma mem_edges_fromEdgeConfig_iff {r : ℕ} {V : Type*} [Fintype V]
    {ω : EdgeConfig r V} {e : Finset V} :
    e ∈ (fromEdgeConfig ω).edges ↔ ∃ he : #e = r, ω ⟨e, he⟩ = true := by
  rw [fromEdgeConfig_def]
  simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk,
    Subtype.exists, mem_powersetCard, subset_univ]
  exact ⟨fun ⟨_, hf, hω, h⟩ ↦ h ▸ ⟨hf, hω⟩, fun ⟨he, hω⟩ ↦ ⟨e, he, hω, rfl⟩⟩

/-- Membership characterization for `(fromEdgeConfig ω).edges` given `#e = r`. -/
lemma mem_edges_fromEdgeConfig_of_card {r : ℕ} {V : Type*} [Fintype V]
    {ω : EdgeConfig r V} {e : Finset V} (he : #e = r) :
    e ∈ (fromEdgeConfig ω).edges ↔ ω ⟨e, he⟩ = true := by
  rw [mem_edges_fromEdgeConfig_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩

/-- Canonical bijection between `EdgeConfig r V` and `TauCeti.UniformHypergraph r V`. -/
noncomputable def edgeConfigEquiv (r : ℕ) (V : Type*) [Fintype V] :
    EdgeConfig r V ≃ TauCeti.UniformHypergraph r V where
  toFun := fromEdgeConfig
  invFun H e := by classical exact decide (e.1 ∈ H.edges)
  left_inv ω := by
    ext e; classical simp [mem_edges_fromEdgeConfig_of_card e.2]
  right_inv H := by
    ext e; classical
    simp only [mem_edges_fromEdgeConfig_iff, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun he ↦ ⟨H.edge_card e he, he⟩⟩

/-- Forward application of `edgeConfigEquiv` is `fromEdgeConfig`. -/
@[simp]
lemma edgeConfigEquiv_apply (r : ℕ) (V : Type*) [Fintype V] (ω : EdgeConfig r V) :
    edgeConfigEquiv r V ω = fromEdgeConfig ω := by rfl

/-- Inverse evaluation of `edgeConfigEquiv` tests hyperedge membership. -/
@[simp]
lemma edgeConfigEquiv_symm_apply_eq_true (r : ℕ) (V : Type*) [Fintype V]
    (H : TauCeti.UniformHypergraph r V) (e : EdgeIndex r V) :
    (edgeConfigEquiv r V).symm H e = true ↔ e.1 ∈ H.edges := by
  classical
  change decide (e.1 ∈ H.edges) = true ↔ e.1 ∈ H.edges
  simp only [decide_eq_true_eq]

/-- The probability that every edge in `E` is present in `fromEdgeConfig ω` equals `p ^ #E`. -/
theorem hypergraphMeasure_real_edges_subset {r : ℕ} {V : Type*} [Fintype V] (p : I)
    {E : Finset (Finset V)} (hE : ∀ e ∈ E, #e = r) :
    (hypergraphMeasure r V p).real {ω | E ⊆ (fromEdgeConfig ω).edges} = (p : ℝ) ^ #E := by
  let g : E → EdgeIndex r V := fun e ↦ ⟨e.1, hE e.1 e.2⟩
  have hg_inj : Function.Injective g :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : EdgeIndex r V → Finset V) h)
  let S : Finset (EdgeIndex r V) := E.attach.map ⟨g, hg_inj⟩
  have hS_card : #S = #E := by simp [S]
  have hset : {ω : EdgeConfig r V | E ⊆ (fromEdgeConfig ω).edges} =
      ⋂ e ∈ S, {ω : EdgeConfig r V | ω e = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, S, g]
    refine ⟨?_, ?_⟩
    · rintro hsub _ ⟨e, he, rfl⟩
      exact (mem_edges_fromEdgeConfig_of_card (hE e he)).mp (hsub he)
    · intro h e he
      exact (mem_edges_fromEdgeConfig_of_card (hE e he)).mpr (h ⟨e, hE e he⟩ ⟨e, he, rfl⟩)
  have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : EdgeIndex r V ↦ p)).meas_biInter
    (S := S) (s := fun e ↦ {ω : EdgeConfig r V | ω e = true}) fun e _ ↦
      MeasurableSet.preimage (measurableSet_singleton true) (comap_measurable _)
  rw [hset, hypergraphMeasure_def, measureReal_def, bernoulliHomMeasure_def, hind,
    ENNReal.toReal_prod]
  have hterm : ∀ e ∈ S, (bernoulliProdMeasure (fun _ : EdgeIndex r V ↦ p)
      {ω : EdgeConfig r V | ω e = true}).toReal = (p : ℝ) := fun e _ ↦ by
    rw [← measureReal_def, bernoulliProdMeasure_real_eval_true]
  rw [prod_congr rfl hterm, prod_const, hS_card]

end RandomHypergraph

/-! ### Ordered loose paths: edge-sequence definition -/

section OrderedLoosePath

variable {r : ℕ} {V : Type*} [LinearOrder V]

/-- An **ordered loose path** in `H` (edge-sequence form): a list `es` of hyperedges of `H`
with `max(e₁) = min(e₂)` on consecutive edges. -/
def IsOrderedLoosePath (H : TauCeti.UniformHypergraph r V) (es : List (Finset V)) : Prop :=
  (∀ e ∈ es, e ∈ H.edges) ∧
    es.IsChain (fun e₁ e₂ ↦ ∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂)

/-- Definitional unfolding of `IsOrderedLoosePath`. -/
lemma isOrderedLoosePath_def (H : TauCeti.UniformHypergraph r V) (es : List (Finset V)) :
    IsOrderedLoosePath H es =
      ((∀ e ∈ es, e ∈ H.edges) ∧
        es.IsChain (fun e₁ e₂ ↦
          ∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂)) := by rfl

/-- Characterization of `IsOrderedLoosePath`. -/
lemma isOrderedLoosePath_iff (H : TauCeti.UniformHypergraph r V) (es : List (Finset V)) :
    IsOrderedLoosePath H es ↔
      (∀ e ∈ es, e ∈ H.edges) ∧
        es.IsChain (fun e₁ e₂ ↦
          ∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂) := by
  rw [isOrderedLoosePath_def]

/-- The empty edge list is an ordered loose path in every hypergraph. -/
@[simp]
lemma isOrderedLoosePath_nil (H : TauCeti.UniformHypergraph r V) :
    IsOrderedLoosePath H [] := by simp [isOrderedLoosePath_def]

/-- A singleton edge list `[e]` is an ordered loose path iff `e ∈ H.edges`. -/
@[simp]
lemma isOrderedLoosePath_singleton (H : TauCeti.UniformHypergraph r V) (e : Finset V) :
    IsOrderedLoosePath H [e] ↔ e ∈ H.edges := by simp [isOrderedLoosePath_def]

/-- Cons-cons unfolding of `IsOrderedLoosePath`. -/
lemma isOrderedLoosePath_cons_cons (H : TauCeti.UniformHypergraph r V)
    (e₁ e₂ : Finset V) (es : List (Finset V)) :
    IsOrderedLoosePath H (e₁ :: e₂ :: es) ↔
      e₁ ∈ H.edges ∧ (∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂) ∧
        IsOrderedLoosePath H (e₂ :: es) := by
  simp only [isOrderedLoosePath_def, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  tauto

/-- Concatenation characterization of `IsOrderedLoosePath`. -/
lemma IsOrderedLoosePath.append_iff {H : TauCeti.UniformHypergraph r V}
    {es₁ es₂ : List (Finset V)} :
    IsOrderedLoosePath H (es₁ ++ es₂) ↔
      IsOrderedLoosePath H es₁ ∧ IsOrderedLoosePath H es₂ ∧
        ∀ e₁ ∈ es₁.getLast?, ∀ e₂ ∈ es₂.head?,
          ∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂ := by
  simp only [isOrderedLoosePath_def, List.mem_append, List.isChain_append]
  exact ⟨fun ⟨hm, hc₁, hc₂, hl⟩ ↦ ⟨⟨fun e he ↦ hm e (.inl he), hc₁⟩,
      ⟨fun e he ↦ hm e (.inr he), hc₂⟩, hl⟩,
    fun ⟨⟨hm₁, hc₁⟩, ⟨hm₂, hc₂⟩, hl⟩ ↦ ⟨fun e he ↦ he.elim (hm₁ e) (hm₂ e), hc₁, hc₂, hl⟩⟩

/-- Every prefix `es.take n` of an ordered loose path is an ordered loose path. -/
lemma IsOrderedLoosePath.take {H : TauCeti.UniformHypergraph r V} {es : List (Finset V)}
    (h : IsOrderedLoosePath H es) (n : ℕ) : IsOrderedLoosePath H (es.take n) :=
  ⟨fun _ he ↦ h.1 _ (List.mem_of_mem_take he), h.2.take n⟩

/-- Every suffix `es.drop n` of an ordered loose path is an ordered loose path. -/
lemma IsOrderedLoosePath.drop {H : TauCeti.UniformHypergraph r V} {es : List (Finset V)}
    (h : IsOrderedLoosePath H es) (n : ℕ) : IsOrderedLoosePath H (es.drop n) :=
  ⟨fun _ he ↦ h.1 _ (List.mem_of_mem_drop he), h.2.drop n⟩

/-- Monotonicity of `IsOrderedLoosePath` under hyperedge inclusion. -/
lemma IsOrderedLoosePath.mono {H₁ H₂ : TauCeti.UniformHypergraph r V} {es : List (Finset V)}
    (h : IsOrderedLoosePath H₁ es) (hsub : H₁.edges ⊆ H₂.edges) :
    IsOrderedLoosePath H₂ es :=
  ⟨fun e he ↦ hsub (h.1 e he), h.2⟩

/-- Every edge in an ordered loose path is nonempty when `1 ≤ r`. -/
lemma IsOrderedLoosePath.nonempty_of_mem {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 1 ≤ r) {e : Finset V}
    (he : e ∈ es) : e.Nonempty :=
  card_pos.mp (by rw [H.edge_card e (h.1 e he)]; omega)

/-- Every edge in an ordered loose path satisfies `e.min' < e.max'` when `2 ≤ r`. -/
lemma IsOrderedLoosePath.min'_lt_max'_of_mem {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) {e : Finset V}
    (he : e ∈ es) (hne : e.Nonempty) : e.min' hne < e.max' hne :=
  min'_lt_max'_of_card (s := e) (by rw [H.edge_card e (h.1 e he)]; omega)

/-- Two nonempty finsets with `e₁.max' h₁ = e₂.min' h₂` intersect precisely in `{e₁.max' h₁}`. -/
lemma inter_eq_singleton_of_max'_eq_min' {e₁ e₂ : Finset V} {h₁ : e₁.Nonempty} {h₂ : e₂.Nonempty}
    (hm : e₁.max' h₁ = e₂.min' h₂) : e₁ ∩ e₂ = {e₁.max' h₁} := by
  ext x; simp only [mem_inter, mem_singleton]
  exact ⟨fun ⟨hx₁, hx₂⟩ ↦ le_antisymm (le_max' e₁ x hx₁) (hm ▸ min'_le e₂ x hx₂),
    fun h ↦ h ▸ ⟨max'_mem e₁ h₁, hm ▸ min'_mem e₂ h₂⟩⟩

/-- For `2 ≤ r` and `i < j < es.length` in an ordered loose path, `es[i].max' ≤ es[j].min'`. -/
theorem IsOrderedLoosePath.max'_le_min'_of_lt {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) {i j : ℕ}
    (hij : i < j) (hj : j < es.length)
    (hi : es[i].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem (by omega)))
    (hj' : es[j].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem hj)) :
    es[i].max' hi ≤ es[j].min' hj' := by
  have hchain := List.isChain_iff_getElem.mp h.2
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hik | rfl
    · have hk : k < es.length := Nat.lt_of_succ_lt hj
      have hk_ne : es[k].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem hk)
      obtain ⟨_, _, hm⟩ := hchain k hj
      exact (ih hik hk hi hk_ne).trans
        (le_of_lt ((h.min'_lt_max'_of_mem hr (List.getElem_mem hk) hk_ne).trans_eq hm))
    · obtain ⟨_, _, hm⟩ := hchain i hj; exact le_of_eq hm

/-- Consecutive edges `es[i]` and `es[i + 1]` in an ordered loose path intersect in
`{es[i].max' _}`. -/
theorem IsOrderedLoosePath.getElem_inter_succ {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) {i : ℕ}
    (hi : i + 1 < es.length)
    (hne : es[i].Nonempty :=
      h.nonempty_of_mem (by omega) (List.getElem_mem (Nat.lt_of_succ_lt hi))) :
    es[i] ∩ es[i + 1] = {es[i].max' hne} := by
  obtain ⟨_, _, hm⟩ := (List.isChain_iff_getElem.mp h.2) i hi
  exact inter_eq_singleton_of_max'_eq_min' hm

/-- For `2 ≤ r`, the `max'` vertices of an ordered loose path strictly increase with index. -/
theorem IsOrderedLoosePath.max'_lt_max'_of_lt {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) {i j : ℕ}
    (hij : i < j) (hj : j < es.length)
    (hi : es[i].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem (by omega)))
    (hj' : es[j].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem hj)) :
    es[i].max' hi < es[j].max' hj' :=
  (h.max'_le_min'_of_lt hr hij hj hi hj').trans_lt
    (h.min'_lt_max'_of_mem hr (List.getElem_mem hj) hj')

/-- For `2 ≤ r`, the `min'` vertices of an ordered loose path strictly increase with index. -/
theorem IsOrderedLoosePath.min'_lt_min'_of_lt {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) {i j : ℕ}
    (hij : i < j) (hj : j < es.length)
    (hi : es[i].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem (by omega)))
    (hj' : es[j].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem hj)) :
    es[i].min' hi < es[j].min' hj' :=
  (h.min'_lt_max'_of_mem hr (List.getElem_mem (by omega)) hi).trans_le
    (h.max'_le_min'_of_lt hr hij hj hi hj')

/-- For `2 ≤ r` and non-consecutive indices `i + 1 < j`, `es[i].max' < es[j].min'`. -/
theorem IsOrderedLoosePath.max'_lt_min'_of_succ_lt {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) {i j : ℕ}
    (hij : i + 1 < j) (hj : j < es.length)
    (hi : es[i].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem (by omega)))
    (hj' : es[j].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem hj)) :
    es[i].max' hi < es[j].min' hj' := by
  have hi1 : es[i + 1].Nonempty := h.nonempty_of_mem (by omega) (List.getElem_mem (by omega))
  exact (h.max'_lt_max'_of_lt hr (Nat.lt_succ_self i) (by omega) hi hi1).trans_le
    (h.max'_le_min'_of_lt hr hij hj hi1 hj')

/-- For `2 ≤ r`, non-consecutive edges `es[i]` and `es[j]` (`i + 1 < j`) are disjoint. -/
theorem IsOrderedLoosePath.disjoint_of_succ_lt {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) {i j : ℕ}
    (hij : i + 1 < j) (hj : j < es.length) : Disjoint es[i] es[j] := by
  refine disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hlt := h.max'_lt_min'_of_succ_lt hr hij hj ⟨x, hxi⟩ ⟨x, hxj⟩
  exact absurd ((le_max' _ x hxi).trans_lt (hlt.trans_le (min'_le _ x hxj))) (lt_irrefl x)

/-- For `2 ≤ r`, the edge list of an ordered loose path has no duplicates. -/
theorem IsOrderedLoosePath.nodup {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) : es.Nodup := by
  refine List.nodup_iff_injective_getElem.mpr fun i j hij ↦ Fin.ext ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := h.max'_lt_max'_of_lt hr hlt j.2
      (h.nonempty_of_mem (by omega) (List.getElem_mem i.2))
      (h.nonempty_of_mem (by omega) (List.getElem_mem j.2))
    simp only [hij, lt_self_iff_false] at h1
  · have h1 := h.max'_lt_max'_of_lt hr hgt i.2
      (h.nonempty_of_mem (by omega) (List.getElem_mem j.2))
      (h.nonempty_of_mem (by omega) (List.getElem_mem i.2))
    simp only [hij, lt_self_iff_false] at h1

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ e ∈ L, x ∈ e := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, mem_union, ih, List.mem_cons]
    exact ⟨fun hx ↦ hx.elim (fun h ↦ ⟨a, .inl rfl, h⟩) (fun ⟨e, he, h⟩ ↦ ⟨e, .inr he, h⟩),
      fun ⟨e, he, hx⟩ ↦ he.elim (fun h ↦ .inl (h ▸ hx)) (fun h ↦ .inr ⟨e, h, hx⟩)⟩

/-- For `2 ≤ r`, a nonempty ordered loose path of length `ℓ` spans `ℓ * (r - 1) + 1` vertices. -/
theorem IsOrderedLoosePath.card_foldr_union {H : TauCeti.UniformHypergraph r V}
    {es : List (Finset V)} (h : IsOrderedLoosePath H es) (hr : 2 ≤ r) (hne : es ≠ []) :
    #(es.foldr (· ∪ ·) ∅) = es.length * (r - 1) + 1 := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.foldr_cons, List.foldr_nil, union_empty, List.length_singleton, one_mul]
      rw [H.edge_card e₁ (h.1 e₁ List.mem_cons_self)]; omega
    | cons e₂ tail =>
      have hrest := (isOrderedLoosePath_cons_cons H e₁ e₂ tail).mp h |>.2.2
      have ih' := ih hrest (List.cons_ne_nil e₂ tail)
      obtain ⟨h₁, h₂, hm⟩ := (isOrderedLoosePath_cons_cons H e₁ e₂ tail).mp h |>.2.1
      have hinter : e₁ ∩ (e₂ :: tail).foldr (· ∪ ·) ∅ = {e₁.max' h₁} := by
        ext x; simp only [mem_inter, mem_foldr_union_iff, mem_singleton]
        refine ⟨fun ⟨hx₁, e, he, hxe⟩ ↦ le_antisymm (le_max' e₁ x hx₁) ?_,
          fun hx ↦ hx ▸ ⟨max'_mem e₁ h₁, e₂, List.mem_cons_self, hm ▸ min'_mem e₂ h₂⟩⟩
        rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩
        have hk' : k + 1 < (e₁ :: e₂ :: tail).length := by
          simp only [List.length_cons] at hk ⊢; omega
        have hne_k : ((e₁ :: e₂ :: tail)[k + 1]'hk').Nonempty :=
          h.nonempty_of_mem (by omega) (List.getElem_mem hk')
        exact (h.max'_le_min'_of_lt hr (Nat.succ_pos k) hk' h₁ hne_k).trans
          (min'_le _ x hxe)
      have hsum := card_union_add_card_inter e₁ ((e₂ :: tail).foldr (· ∪ ·) ∅)
      rw [hinter, card_singleton, H.edge_card e₁ (h.1 e₁ List.mem_cons_self), ih'] at hsum
      have hfold : (e₁ :: e₂ :: tail).foldr (· ∪ ·) ∅ = e₁ ∪ (e₂ :: tail).foldr (· ∪ ·) ∅ := rfl
      rw [hfold]
      simp only [List.length_cons] at hsum ⊢
      have hmul : (tail.length + 1 + 1) * (r - 1) = (tail.length + 1) * (r - 1) + (r - 1) := by
        ring
      omega

end OrderedLoosePath

/-! ### Ordered loose paths: vertex-set definition and bijection -/

section VertexPath

variable {r : ℕ} {V : Type*} [LinearOrder V]

/-- Index bound `k * (r - 1) + j < ℓ * (r - 1) + 1` for `k : Fin ℓ` and `j : Fin r`. -/
lemma path_index_lt {r ℓ : ℕ} (k : Fin ℓ) (j : Fin r) :
    k.1 * (r - 1) + j.1 < ℓ * (r - 1) + 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact j.elim0
  · have h1 : k.1 + 1 ≤ ℓ := k.2
    have h2 : j.1 ≤ r - 1 := Nat.le_pred_of_lt j.2
    have h3 : (k.1 + 1) * (r - 1) ≤ ℓ * (r - 1) := Nat.mul_le_mul_right (r - 1) h1
    have h4 : k.1 * (r - 1) + (r - 1) = (k.1 + 1) * (r - 1) := by ring
    omega

/-- The `k`-th slice hyperedge of size `r` along a vertex set `S` of size `ℓ * (r - 1) + 1`. -/
def vertexPathEdge (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1)
    (k : Fin ℓ) : Finset V :=
  (univ : Finset (Fin r)).map
    ⟨fun j ↦ S.orderEmbOfFin hS ⟨k.1 * (r - 1) + j.1, path_index_lt k j⟩,
      fun _ _ h ↦ Fin.ext (by
        have hv := congrArg Fin.val ((S.orderEmbOfFin hS).injective h)
        dsimp only at hv; omega)⟩

/-- Membership characterization for `vertexPathEdge`. -/
lemma mem_vertexPathEdge_iff (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1)
    (k : Fin ℓ) (x : V) :
    x ∈ vertexPathEdge r ℓ S hS k ↔
      ∃ j : Fin r, S.orderEmbOfFin hS ⟨k.1 * (r - 1) + j.1, path_index_lt k j⟩ = x := by
  simp only [vertexPathEdge, mem_map, mem_univ, true_and]; rfl

/-- Every `vertexPathEdge` has cardinality `r`. -/
@[simp]
lemma card_vertexPathEdge (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1) (k : Fin ℓ) :
    #(vertexPathEdge r ℓ S hS k) = r := by simp [vertexPathEdge]

/-- Every `vertexPathEdge` is contained in `S`. -/
lemma vertexPathEdge_subset (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1) (k : Fin ℓ) :
    vertexPathEdge r ℓ S hS k ⊆ S := fun _ hx ↦ by
  rcases (mem_vertexPathEdge_iff r ℓ S hS k _).mp hx with ⟨_, rfl⟩
  exact orderEmbOfFin_mem S hS _

/-- Every `vertexPathEdge` is nonempty when `1 ≤ r`. -/
lemma vertexPathEdge_nonempty (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1)
    (hr : 1 ≤ r) (k : Fin ℓ) : (vertexPathEdge r ℓ S hS k).Nonempty :=
  card_pos.mp (by rw [card_vertexPathEdge]; omega)

/-- The minimum vertex of `vertexPathEdge r ℓ S hS k` is the `k * (r - 1)`-th vertex of `S`. -/
lemma vertexPathEdge_min' (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1)
    (hr : 1 ≤ r) (k : Fin ℓ) :
    (vertexPathEdge r ℓ S hS k).min' (vertexPathEdge_nonempty r ℓ S hS hr k) =
      S.orderEmbOfFin hS ⟨k.1 * (r - 1), path_index_lt k ⟨0, hr⟩⟩ := by
  rw [min'_eq_iff]
  refine ⟨(mem_vertexPathEdge_iff r ℓ S hS k _).mpr ⟨⟨0, hr⟩, rfl⟩, fun x hx ↦ ?_⟩
  rcases (mem_vertexPathEdge_iff r ℓ S hS k x).mp hx with ⟨j, rfl⟩
  exact (S.orderEmbOfFin hS).monotone (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))

/-- The maximum vertex of `vertexPathEdge r ℓ S hS k` is the `(k + 1) * (r - 1)`-th vertex of
`S`. -/
lemma vertexPathEdge_max' (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1)
    (hr : 1 ≤ r) (k : Fin ℓ) :
    (vertexPathEdge r ℓ S hS k).max' (vertexPathEdge_nonempty r ℓ S hS hr k) =
      S.orderEmbOfFin hS ⟨(k.1 + 1) * (r - 1), by
        simpa [Nat.succ_mul] using path_index_lt k ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩⟩ := by
  rw [max'_eq_iff]
  refine ⟨(mem_vertexPathEdge_iff r ℓ S hS k _).mpr ⟨⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, ?_⟩,
    fun x hx ↦ ?_⟩
  · congr 1; ext; dsimp; ring
  · rcases (mem_vertexPathEdge_iff r ℓ S hS k x).mp hx with ⟨j, rfl⟩
    refine (S.orderEmbOfFin hS).monotone (Fin.mk_le_mk.mpr ?_)
    have hj : j.1 ≤ r - 1 := Nat.le_pred_of_lt j.2
    have hm : k.1 * (r - 1) + (r - 1) = (k.1 + 1) * (r - 1) := by ring
    omega

/-- Sequence of `ℓ` consecutive `r`-element slice edges along `S` when `#S = ℓ * (r - 1) + 1`
and `2 ≤ r` (and `[]` otherwise). -/
def vertexPathEdges (r ℓ : ℕ) (S : Finset V) : List (Finset V) :=
  if h : #S = ℓ * (r - 1) + 1 ∧ 2 ≤ r then
    (List.finRange ℓ).map (vertexPathEdge r ℓ S h.1)
  else []

/-- Definitional unfolding of `vertexPathEdges`. -/
lemma vertexPathEdges_def (r ℓ : ℕ) (S : Finset V) :
    vertexPathEdges r ℓ S =
      if h : #S = ℓ * (r - 1) + 1 ∧ 2 ≤ r then
        (List.finRange ℓ).map (vertexPathEdge r ℓ S h.1)
      else [] := by rfl

/-- Evaluation of `vertexPathEdges` when `#S = ℓ * (r - 1) + 1` and `2 ≤ r`. -/
lemma vertexPathEdges_of_pos {r ℓ : ℕ} {S : Finset V}
    (hS : #S = ℓ * (r - 1) + 1) (hr : 2 ≤ r) :
    vertexPathEdges r ℓ S = (List.finRange ℓ).map (vertexPathEdge r ℓ S hS) := by
  simp [vertexPathEdges_def, hS, hr]

/-- `vertexPathEdges` evaluates to `[]` outside `#S = ℓ * (r - 1) + 1 ∧ 2 ≤ r`. -/
lemma vertexPathEdges_of_not {r ℓ : ℕ} {S : Finset V}
    (h : ¬ (#S = ℓ * (r - 1) + 1 ∧ 2 ≤ r)) : vertexPathEdges r ℓ S = [] := by
  simp [vertexPathEdges_def, h]

/-- Length of `vertexPathEdges` when `#S = ℓ * (r - 1) + 1` and `2 ≤ r`. -/
lemma length_vertexPathEdges {r ℓ : ℕ} {S : Finset V}
    (hS : #S = ℓ * (r - 1) + 1) (hr : 2 ≤ r) :
    (vertexPathEdges r ℓ S).length = ℓ := by simp [vertexPathEdges_of_pos hS hr]

/-- `vertexPathEdges` is duplicate-free. -/
@[simp]
lemma nodup_vertexPathEdges (r ℓ : ℕ) (S : Finset V) : (vertexPathEdges r ℓ S).Nodup := by
  by_cases h : #S = ℓ * (r - 1) + 1 ∧ 2 ≤ r
  · rcases h with ⟨hS, hr⟩
    rw [vertexPathEdges_of_pos hS hr]
    refine (List.nodup_finRange ℓ).map fun k₁ k₂ heq ↦ ?_
    have hm := congrArg (fun s : Finset V ↦ if hn : s.Nonempty then some (s.min' hn) else none) heq
    simp only [vertexPathEdge_nonempty r ℓ S hS (by omega), ↓reduceDIte, Option.some.injEq,
      vertexPathEdge_min' r ℓ S hS (by omega)] at hm
    have hv := congrArg Fin.val ((S.orderEmbOfFin hS).injective hm)
    dsimp only at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hv)
  · simp [vertexPathEdges_of_not h]

/-- Every edge in `vertexPathEdges r ℓ S` has cardinality `r`. -/
lemma card_mem_vertexPathEdges {r ℓ : ℕ} {S e : Finset V} (he : e ∈ vertexPathEdges r ℓ S) :
    #e = r := by
  by_cases h : #S = ℓ * (r - 1) + 1 ∧ 2 ≤ r
  · rw [vertexPathEdges_of_pos h.1 h.2, List.mem_map] at he
    rcases he with ⟨k, _, rfl⟩; exact card_vertexPathEdge r ℓ S h.1 k
  · simp [vertexPathEdges_of_not h] at he

/-- `vertexPathEdges r ℓ S` always satisfies the loose-path chain link condition. -/
lemma vertexPathEdges_isChain (r ℓ : ℕ) (S : Finset V) :
    (vertexPathEdges r ℓ S).IsChain
      (fun e₁ e₂ ↦ ∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂) := by
  by_cases h : #S = ℓ * (r - 1) + 1 ∧ 2 ≤ r
  · rcases h with ⟨hS, hr⟩
    rw [vertexPathEdges_of_pos hS hr, List.isChain_iff_getElem]
    intro i hi; rw [List.length_map, List.length_finRange] at hi
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    refine ⟨vertexPathEdge_nonempty r ℓ S hS (by omega) _,
      vertexPathEdge_nonempty r ℓ S hS (by omega) _, ?_⟩
    rw [vertexPathEdge_max' r ℓ S hS (by omega), vertexPathEdge_min' r ℓ S hS (by omega)]
  · rw [vertexPathEdges_of_not h]; exact List.IsChain.nil

/-- For `2 ≤ r` and `1 ≤ ℓ`, taking the union of `vertexPathEdges r ℓ S` recovers `S`. -/
theorem foldr_union_vertexPathEdges {r ℓ : ℕ} {S : Finset V}
    (hS : #S = ℓ * (r - 1) + 1) (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) :
    (vertexPathEdges r ℓ S).foldr (· ∪ ·) ∅ = S := by
  ext x; rw [mem_foldr_union_iff, vertexPathEdges_of_pos hS hr]
  refine ⟨fun ⟨_, he, hxe⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases List.mem_map.mp he with ⟨k, _, rfl⟩; exact vertexPathEdge_subset r ℓ S hS k hxe
  · have hx' : x ∈ (univ : Finset (Fin (ℓ * (r - 1) + 1))).image (S.orderEmbOfFin hS) := by
      rwa [image_orderEmbOfFin_univ]
    rcases mem_image.mp hx' with ⟨i, _, rfl⟩
    by_cases hi : i.1 = ℓ * (r - 1)
    · have hr1 : r - 1 < r := Nat.sub_lt (by omega) Nat.one_pos
      refine ⟨vertexPathEdge r ℓ S hS ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩,
        List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩,
        (mem_vertexPathEdge_iff r ℓ S hS _ _).mpr ⟨⟨r - 1, hr1⟩, ?_⟩⟩
      congr 1; ext; dsimp
      have hsub : (ℓ - 1) * (r - 1) + (r - 1) = ℓ * (r - 1) := by
        calc (ℓ - 1) * (r - 1) + (r - 1) = (ℓ - 1 + 1) * (r - 1) := by ring
          _ = ℓ * (r - 1) := by rw [Nat.sub_add_cancel hℓ]
      omega
    · have hilt : i.1 < ℓ * (r - 1) := by have := i.2; omega
      have hdiv : i.1 / (r - 1) < ℓ := Nat.div_lt_of_lt_mul (mul_comm ℓ (r - 1) ▸ hilt)
      have hmod : i.1 % (r - 1) < r := (Nat.mod_lt _ (by omega)).trans (by omega)
      refine ⟨vertexPathEdge r ℓ S hS ⟨i.1 / (r - 1), hdiv⟩,
        List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩,
        (mem_vertexPathEdge_iff r ℓ S hS _ _).mpr ⟨⟨i.1 % (r - 1), hmod⟩, ?_⟩⟩
      congr 1; ext; dsimp; rw [mul_comm, Nat.div_add_mod]

/-- Vertex-set definition of an ordered loose path of length `ℓ` in `H`: `#S = ℓ * (r - 1) + 1`
and all `ℓ` consecutive slice edges along `S` lie in `H.edges`. -/
def IsVertexOrderedLoosePath (H : TauCeti.UniformHypergraph r V) (ℓ : ℕ) (S : Finset V) : Prop :=
  #S = ℓ * (r - 1) + 1 ∧ ∀ e ∈ vertexPathEdges r ℓ S, e ∈ H.edges

/-- Definitional unfolding of `IsVertexOrderedLoosePath`. -/
lemma isVertexOrderedLoosePath_def (H : TauCeti.UniformHypergraph r V) (ℓ : ℕ) (S : Finset V) :
    IsVertexOrderedLoosePath H ℓ S =
      (#S = ℓ * (r - 1) + 1 ∧ ∀ e ∈ vertexPathEdges r ℓ S, e ∈ H.edges) := by rfl

/-- Characterization of `IsVertexOrderedLoosePath`. -/
@[simp]
lemma isVertexOrderedLoosePath_iff (H : TauCeti.UniformHypergraph r V) (ℓ : ℕ) (S : Finset V) :
    IsVertexOrderedLoosePath H ℓ S ↔
      #S = ℓ * (r - 1) + 1 ∧ ∀ e ∈ vertexPathEdges r ℓ S, e ∈ H.edges := by
  rw [isVertexOrderedLoosePath_def]

/-- Monotonicity of `IsVertexOrderedLoosePath` under hyperedge inclusion. -/
lemma IsVertexOrderedLoosePath.mono {H₁ H₂ : TauCeti.UniformHypergraph r V} {ℓ : ℕ}
    {S : Finset V} (h : IsVertexOrderedLoosePath H₁ ℓ S) (hsub : H₁.edges ⊆ H₂.edges) :
    IsVertexOrderedLoosePath H₂ ℓ S := ⟨h.1, fun e he ↦ hsub (h.2 e he)⟩

/-- Every `IsVertexOrderedLoosePath` induces an `IsOrderedLoosePath` on `vertexPathEdges`. -/
lemma IsVertexOrderedLoosePath.isOrderedLoosePath {H : TauCeti.UniformHypergraph r V} {ℓ : ℕ}
    {S : Finset V} (h : IsVertexOrderedLoosePath H ℓ S) :
    IsOrderedLoosePath H (vertexPathEdges r ℓ S) := ⟨h.2, vertexPathEdges_isChain r ℓ S⟩

/-- Reconstructing `vertexPathEdges` from the vertex union `es.foldr (· ∪ ·) ∅` recovers `es`. -/
theorem vertexPathEdges_foldr_union {H : TauCeti.UniformHypergraph r V} {es : List (Finset V)}
    {ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) (hes : IsOrderedLoosePath H es) (hlen : es.length = ℓ) :
    vertexPathEdges r ℓ (es.foldr (· ∪ ·) ∅) = es := by
  have ⟨hes_mem, hes_chain⟩ := (isOrderedLoosePath_iff H es).mp hes
  let S := es.foldr (· ∪ ·) ∅
  have hS : #S = ℓ * (r - 1) + 1 := by
    rw [← hlen]; exact hes.card_foldr_union hr (List.ne_nil_of_length_pos (by omega))
  have hℓ1 : ℓ - 1 < es.length := by rw [hlen]; exact Nat.sub_lt hℓ Nat.one_pos
  let f : Fin (ℓ * (r - 1) + 1) → V := fun m ↦
    if hm : m.1 < ℓ * (r - 1) then
      have hk : m.1 / (r - 1) < es.length := by
        rw [hlen]; exact Nat.div_lt_of_lt_mul (mul_comm ℓ (r - 1) ▸ hm)
      (es[m.1 / (r - 1)]).orderEmbOfFin (H.edge_card _ (hes_mem _ (List.getElem_mem hk)))
        ⟨m.1 % (r - 1), (Nat.mod_lt _ (by omega)).trans (by omega)⟩
    else
      (es[ℓ - 1]'hℓ1).max' (hes.nonempty_of_mem (by omega) (List.getElem_mem hℓ1))
  have hf_eval : ∀ (k : Fin ℓ) (j : Fin r),
      f ⟨k.1 * (r - 1) + j.1, path_index_lt k j⟩ =
        (es[k.1]'(hlen ▸ k.2)).orderEmbOfFin
          (H.edge_card _ (hes_mem _ (List.getElem_mem (hlen ▸ k.2)))) j := by
    intro k j
    by_cases hj : j.1 < r - 1
    · have hm : k.1 * (r - 1) + j.1 < ℓ * (r - 1) := by
        have : (k.1 + 1) * (r - 1) ≤ ℓ * (r - 1) := Nat.mul_le_mul_right _ k.2
        nlinarith
      have hdiv : (k.1 * (r - 1) + j.1) / (r - 1) = k.1 := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
      have hmod : (k.1 * (r - 1) + j.1) % (r - 1) = j.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simp [f, hm, hdiv, hmod]
    · have hj_fin : j = ⟨r - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
        Fin.ext (by have := j.2; dsimp only; omega)
      have hm_eq : k.1 * (r - 1) + (r - 1) = (k.1 + 1) * (r - 1) := by ring
      rw [hj_fin]; dsimp only
      rw [orderEmbOfFin_last _ (by omega)]
      by_cases hk1 : k.1 + 1 < ℓ
      · have hm : k.1 * (r - 1) + (r - 1) < ℓ * (r - 1) := by
          rw [hm_eq]; exact Nat.mul_lt_mul_of_pos_right hk1 (by omega)
        have hdiv : (k.1 * (r - 1) + (r - 1)) / (r - 1) = k.1 + 1 := by
          rw [hm_eq, Nat.mul_div_cancel _ (by omega)]
        have hmod : (k.1 * (r - 1) + (r - 1)) % (r - 1) = 0 := by rw [hm_eq, Nat.mul_mod_left]
        simp only [f, hm, ↓reduceDIte, hdiv, hmod]
        rw [orderEmbOfFin_zero _ (by omega)]
        obtain ⟨_, _, hlink⟩ :=
          (List.isChain_iff_getElem.mp hes_chain) k.1 (by rw [hlen]; exact hk1)
        exact hlink.symm
      · have hk_last : k.1 = ℓ - 1 := by omega
        have hm_not : ¬ k.1 * (r - 1) + (r - 1) < ℓ * (r - 1) := by
          rw [hm_eq, hk_last, Nat.sub_add_cancel hℓ]; exact lt_irrefl _
        simp only [f, hm_not, ↓reduceDIte]
        simp only [hk_last]
  have hf_mem : ∀ m, f m ∈ S := fun m ↦ by
    dsimp only [f]; split_ifs
    · exact mem_foldr_union_iff.mpr ⟨_, List.getElem_mem _, orderEmbOfFin_mem _ _ _⟩
    · exact mem_foldr_union_iff.mpr ⟨_, List.getElem_mem _, max'_mem _ _⟩
  have hf_succ : ∀ m (hm : m + 1 < ℓ * (r - 1) + 1),
      f ⟨m, Nat.lt_of_succ_lt hm⟩ < f ⟨m + 1, hm⟩ := fun m hm ↦ by
    have hm_lt : m < ℓ * (r - 1) := by omega
    let k : Fin ℓ := ⟨m / (r - 1), Nat.div_lt_of_lt_mul (mul_comm ℓ (r - 1) ▸ hm_lt)⟩
    have hj_lt : m % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
    have hm_eq : k.1 * (r - 1) + m % (r - 1) = m := by
      rw [mul_comm]; exact Nat.div_add_mod m (r - 1)
    have h1 := hf_eval k ⟨m % (r - 1), hj_lt.trans (by omega)⟩
    have h2 := hf_eval k ⟨m % (r - 1) + 1, by omega⟩
    simp only [hm_eq] at h1
    have hm1_eq : k.1 * (r - 1) + (m % (r - 1) + 1) = m + 1 := by omega
    simp only [hm1_eq] at h2
    rw [h1, h2]
    exact (es[k.1].orderEmbOfFin _).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hf_mono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun i ↦ hf_succ i.1 (by omega)
  have hf_eq : f = S.orderEmbOfFin hS := orderEmbOfFin_unique hS hf_mem hf_mono
  rw [vertexPathEdges_of_pos hS hr]
  refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
  rw [List.length_map, List.length_finRange] at hk₁
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  have hcard_k := H.edge_card es[k] (hes_mem _ (List.getElem_mem hk₂))
  rw [← image_orderEmbOfFin_univ es[k] hcard_k]
  ext x
  simp only [mem_vertexPathEdge_iff, mem_image, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, by rw [← hf_eq]; exact (hf_eval ⟨k, hk₁⟩ j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, by rw [← hf_eq]; exact hf_eval ⟨k, hk₁⟩ j⟩

/-- Exact bijection between vertex-set ordered loose paths of length `ℓ ≥ 1` and edge-sequence
ordered loose paths of length `ℓ` when `2 ≤ r`. -/
noncomputable def orderedLoosePathEquiv {ℓ : ℕ} (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) :
    {S : Finset V // IsVertexOrderedLoosePath H ℓ S} ≃
      {es : List (Finset V) // IsOrderedLoosePath H es ∧ es.length = ℓ} where
  toFun S :=
    ⟨vertexPathEdges r ℓ S.1, S.2.isOrderedLoosePath, length_vertexPathEdges S.2.1 hr⟩
  invFun es :=
    ⟨es.1.foldr (· ∪ ·) ∅, by
      have hlen := es.2.2
      have hcard : #(es.1.foldr (· ∪ ·) ∅) = ℓ * (r - 1) + 1 :=
        (es.2.1.card_foldr_union hr (List.ne_nil_of_length_pos (hlen.symm ▸ hℓ))).trans
          (congrArg (· * (r - 1) + 1) hlen)
      refine ⟨hcard, fun e he ↦ ?_⟩
      rw [vertexPathEdges_foldr_union hr hℓ es.2.1 hlen] at he
      exact es.2.1.1 e he⟩
  left_inv S := Subtype.ext (foldr_union_vertexPathEdges S.2.1 hr hℓ)
  right_inv es := Subtype.ext (vertexPathEdges_foldr_union hr hℓ es.2.1 es.2.2)

/-- Forward evaluation of `orderedLoosePathEquiv`. -/
@[simp]
lemma orderedLoosePathEquiv_apply {ℓ : ℕ} (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) (S : {S : Finset V // IsVertexOrderedLoosePath H ℓ S}) :
    (orderedLoosePathEquiv H hr hℓ S).1 = vertexPathEdges r ℓ S.1 := by rfl

/-- Inverse evaluation of `orderedLoosePathEquiv`. -/
@[simp]
lemma orderedLoosePathEquiv_symm_apply {ℓ : ℕ} (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ)
    (es : {es : List (Finset V) // IsOrderedLoosePath H es ∧ es.length = ℓ}) :
    ((orderedLoosePathEquiv H hr hℓ).symm es).1 = es.1.foldr (· ∪ ·) ∅ := by rfl

end VertexPath

/-! ### Maximum path length, path count, and first-moment bounds -/

section MaxLengthAndCount

variable {r : ℕ} {V : Type*} [Fintype V] [LinearOrder V]

/-- For `2 ≤ r`, every nonempty ordered loose path in `H` uses `es.length * (r - 1) + 1 ≤ |V|`
vertices. -/
theorem IsOrderedLoosePath.length_mul_pred_add_one_le_card
    {H : TauCeti.UniformHypergraph r V} {es : List (Finset V)} (hr : 2 ≤ r)
    (h : IsOrderedLoosePath H es) (hne : es ≠ []) :
    es.length * (r - 1) + 1 ≤ Fintype.card V := by
  rw [← h.card_foldr_union hr hne, ← card_univ]; exact card_le_univ _

/-- Maximum length `ℓ_max` of an ordered loose path in `H`. -/
noncomputable def maxOrderedLoosePathLength (H : TauCeti.UniformHypergraph r V) : ℕ :=
  sSup {ℓ : ℕ | ℓ ≤ Fintype.card V ∧
    ∃ es : List (Finset V), IsOrderedLoosePath H es ∧ es.length = ℓ}

/-- Definitional unfolding of `maxOrderedLoosePathLength`. -/
lemma maxOrderedLoosePathLength_def (H : TauCeti.UniformHypergraph r V) :
    maxOrderedLoosePathLength H =
      sSup {ℓ : ℕ | ℓ ≤ Fintype.card V ∧
        ∃ es : List (Finset V), IsOrderedLoosePath H es ∧ es.length = ℓ} := by rfl

private lemma maxOrderedLoosePathLength_bddAbove (H : TauCeti.UniformHypergraph r V) :
    BddAbove {ℓ : ℕ | ℓ ≤ Fintype.card V ∧
      ∃ es : List (Finset V), IsOrderedLoosePath H es ∧ es.length = ℓ} :=
  ⟨Fintype.card V, fun _ h ↦ h.1⟩

private lemma zero_mem_orderedLoosePathLengthSet (H : TauCeti.UniformHypergraph r V) :
    0 ∈ {ℓ : ℕ | ℓ ≤ Fintype.card V ∧
      ∃ es : List (Finset V), IsOrderedLoosePath H es ∧ es.length = ℓ} :=
  ⟨Nat.zero_le _, [], isOrderedLoosePath_nil H, rfl⟩

private lemma exists_isOrderedLoosePath_length_eq_max (H : TauCeti.UniformHypergraph r V) :
    ∃ es : List (Finset V), IsOrderedLoosePath H es ∧ es.length = maxOrderedLoosePathLength H :=
  (Nat.sSup_mem ⟨0, zero_mem_orderedLoosePathLengthSet H⟩
    (maxOrderedLoosePathLength_bddAbove H)).2

/-- Characterization of `ℓ ≤ maxOrderedLoosePathLength H` for `2 ≤ r`. -/
theorem le_maxOrderedLoosePathLength_iff {H : TauCeti.UniformHypergraph r V} (hr : 2 ≤ r)
    {ℓ : ℕ} :
    ℓ ≤ maxOrderedLoosePathLength H ↔
      ∃ es : List (Finset V), IsOrderedLoosePath H es ∧ es.length = ℓ := by
  refine ⟨fun hle ↦ ?_, fun ⟨es, hes, hlen⟩ ↦ ?_⟩
  · rcases exists_isOrderedLoosePath_length_eq_max H with ⟨es, hes, hlen⟩
    exact ⟨es.take ℓ, hes.take ℓ, by simp [hlen, hle]⟩
  · subst hlen
    by_cases hne : es = []
    · simp [hne]
    · have h := hes.length_mul_pred_add_one_le_card hr hne
      have hle_card : es.length ≤ Fintype.card V := by
        nlinarith [Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hr)]
      rw [maxOrderedLoosePathLength_def]
      exact le_csSup (maxOrderedLoosePathLength_bddAbove H) ⟨hle_card, es, hes, rfl⟩

/-- Characterization of `maxOrderedLoosePathLength H ≤ m` for `2 ≤ r`. -/
theorem maxOrderedLoosePathLength_le_iff {H : TauCeti.UniformHypergraph r V} (hr : 2 ≤ r)
    {m : ℕ} :
    maxOrderedLoosePathLength H ≤ m ↔
      ∀ es : List (Finset V), IsOrderedLoosePath H es → es.length ≤ m := by
  refine ⟨fun hm es hes ↦ ((le_maxOrderedLoosePathLength_iff hr).mpr ⟨es, hes, rfl⟩).trans hm,
    fun h ↦ ?_⟩
  rcases exists_isOrderedLoosePath_length_eq_max H with ⟨es, hes, hlen⟩
  exact hlen ▸ h es hes

/-- Monotonicity of `maxOrderedLoosePathLength` under hyperedge inclusion. -/
theorem maxOrderedLoosePathLength_mono {H₁ H₂ : TauCeti.UniformHypergraph r V}
    (hsub : H₁.edges ⊆ H₂.edges) :
    maxOrderedLoosePathLength H₁ ≤ maxOrderedLoosePathLength H₂ :=
  csSup_le_csSup (maxOrderedLoosePathLength_bddAbove H₂)
    ⟨0, zero_mem_orderedLoosePathLengthSet H₁⟩
    fun _ ⟨hle, es, hes, hlen⟩ ↦ ⟨hle, es, hes.mono hsub, hlen⟩

/-- Natural-number trivial upper bound on `maxOrderedLoosePathLength` for `2 ≤ r`. -/
theorem maxOrderedLoosePathLength_le_div (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) :
    maxOrderedLoosePathLength H ≤ (Fintype.card V - 1) / (r - 1) := by
  refine (maxOrderedLoosePathLength_le_iff hr).mpr fun es hes ↦ ?_
  by_cases hne : es = []
  · simp [hne]
  · have h := hes.length_mul_pred_add_one_le_card hr hne
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- Deterministic real upper bound `ℓ_max ≤ (|V| - 1) / (r - 1)` when `2 ≤ r` and `1 ≤ |V|`. -/
theorem maxOrderedLoosePathLength_le_sub_div_real (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hV : 1 ≤ Fintype.card V) :
    (maxOrderedLoosePathLength H : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / ((r : ℝ) - 1) := by
  have hmul : maxOrderedLoosePathLength H * (r - 1) ≤ Fintype.card V - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).mp (maxOrderedLoosePathLength_le_div H hr)
  have hreal : (maxOrderedLoosePathLength H : ℝ) * ((r : ℝ) - 1) ≤ (Fintype.card V : ℝ) - 1 := by
    have : ((maxOrderedLoosePathLength H * (r - 1) : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
      by exact_mod_cast hmul
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hV, Nat.cast_one] at this
  have hrpos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  exact (le_div_iff₀ hrpos).mpr hreal

/-- Deterministic real upper bound `ℓ_max ≤ |V| / (r - 1)` for all finite `V` and `2 ≤ r`. -/
theorem maxOrderedLoosePathLength_le_div_real (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) :
    (maxOrderedLoosePathLength H : ℝ) ≤ (Fintype.card V : ℝ) / ((r : ℝ) - 1) := by
  by_cases hV : 1 ≤ Fintype.card V
  · have hrpos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    exact (maxOrderedLoosePathLength_le_sub_div_real H hr hV).trans
      (div_le_div_of_nonneg_right (by linarith) hrpos.le)
  · have hV0 : Fintype.card V = 0 := by omega
    have hle : maxOrderedLoosePathLength H ≤ Fintype.card V :=
      csSup_le ⟨0, zero_mem_orderedLoosePathLengthSet H⟩ fun _ h ↦ h.1
    have h0 : maxOrderedLoosePathLength H = 0 := by omega
    simp [h0, hV0]

/-- The empty `r`-uniform hypergraph has `maxOrderedLoosePathLength = 0`. -/
@[simp]
theorem maxOrderedLoosePathLength_empty :
    maxOrderedLoosePathLength (TauCeti.UniformHypergraph.empty r V) = 0 := by
  rcases exists_isOrderedLoosePath_length_eq_max (TauCeti.UniformHypergraph.empty r V) with
    ⟨es, hes, hlen⟩
  cases es with
  | nil => exact hlen.symm
  | cons e _ => exact absurd (hes.1 e List.mem_cons_self) (by simp)

/-- On `Fin n` with `1 ≤ n` and `2 ≤ r`, `complete r (Fin n)` has `ℓ_max = (n - 1) / (r - 1)`. -/
theorem maxOrderedLoosePathLength_complete {n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    maxOrderedLoosePathLength (TauCeti.UniformHypergraph.complete r (Fin n)) =
      (n - 1) / (r - 1) := by
  refine le_antisymm ?_ ?_
  · simpa using maxOrderedLoosePathLength_le_div (TauCeti.UniformHypergraph.complete r (Fin n)) hr
  · set ℓ := (n - 1) / (r - 1)
    have hmul : ℓ * (r - 1) ≤ n - 1 := Nat.div_mul_le_self _ _
    have hcard_le : ℓ * (r - 1) + 1 ≤ n := by omega
    let S : Finset (Fin n) := univ.image (Fin.castLE hcard_le)
    have hS : #S = ℓ * (r - 1) + 1 := by
      rw [card_image_of_injective _ (Fin.castLE_injective hcard_le), card_univ, Fintype.card_fin]
    have hpath : IsVertexOrderedLoosePath (TauCeti.UniformHypergraph.complete r (Fin n)) ℓ S :=
      ⟨hS, fun e he ↦ by
        rw [TauCeti.UniformHypergraph.mem_edges_complete]; exact card_mem_vertexPathEdges he⟩
    exact (le_maxOrderedLoosePathLength_iff hr).mpr
      ⟨vertexPathEdges r ℓ S, hpath.isOrderedLoosePath, length_vertexPathEdges hS hr⟩

/-- Number of ordered loose paths of length `ℓ` in `H`, counted via vertex sets of size
`ℓ * (r - 1) + 1`. -/
noncomputable def orderedLoosePathCount (ℓ : ℕ) (H : TauCeti.UniformHypergraph r V) : ℕ := by
  classical
  exact #((univ.powersetCard (ℓ * (r - 1) + 1)).filter (IsVertexOrderedLoosePath H ℓ))

/-- Definitional unfolding of `orderedLoosePathCount`. -/
lemma orderedLoosePathCount_def (ℓ : ℕ) (H : TauCeti.UniformHypergraph r V) :
    orderedLoosePathCount ℓ H =
      @Finset.card (Finset V)
        (@Finset.filter (Finset V) (IsVertexOrderedLoosePath H ℓ) (Classical.decPred _)
          (univ.powersetCard (ℓ * (r - 1) + 1))) := by
  classical rfl

/-- For `2 ≤ r` and `1 ≤ ℓ`, there is a path of length `ℓ` iff `0 < orderedLoosePathCount ℓ H`. -/
theorem orderedLoosePathCount_pos_iff {H : TauCeti.UniformHypergraph r V} (hr : 2 ≤ r)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < orderedLoosePathCount ℓ H ↔ ℓ ≤ maxOrderedLoosePathLength H := by
  classical
  rw [orderedLoosePathCount_def, card_pos, le_maxOrderedLoosePathLength_iff hr]
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨es, hes, hlen⟩ ↦ ?_⟩
  · rcases mem_filter.mp hS with ⟨_, hpath⟩
    exact ⟨vertexPathEdges r ℓ S, hpath.isOrderedLoosePath, length_vertexPathEdges hpath.1 hr⟩
  · let S := (orderedLoosePathEquiv H hr hℓ).symm ⟨es, hes, hlen⟩
    have hS : IsVertexOrderedLoosePath H ℓ S.1 := S.2
    exact ⟨S.1, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      ((isVertexOrderedLoosePath_iff H ℓ S.1).mp hS).1⟩, hS⟩⟩

/-- `maxOrderedLoosePathLength (fromEdgeConfig ω)` is measurable on `EdgeConfig r V`. -/
lemma measurable_maxOrderedLoosePathLength :
    Measurable (fun ω : EdgeConfig r V ↦ maxOrderedLoosePathLength (fromEdgeConfig ω)) := by
  rw [show (MeasurableSpace.pi : MeasurableSpace (EdgeConfig r V)) = ⊤ from
    measurableSpace_pi_bool_eq_top]
  exact measurable_from_top

/-- `orderedLoosePathCount ℓ (fromEdgeConfig ω)` is measurable on `EdgeConfig r V`. -/
lemma measurable_orderedLoosePathCount (ℓ : ℕ) :
    Measurable (fun ω : EdgeConfig r V ↦ orderedLoosePathCount ℓ (fromEdgeConfig ω)) := by
  rw [show (MeasurableSpace.pi : MeasurableSpace (EdgeConfig r V)) = ⊤ from
    measurableSpace_pi_bool_eq_top]
  exact measurable_from_top

/-- Exact first-moment formula for `orderedLoosePathCount ℓ` in `H^{(r)}(V, p)` (`2 ≤ r`). -/
theorem integral_orderedLoosePathCount (p : I) (hr : 2 ≤ r) (ℓ : ℕ) :
    ∫ ω, (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ) ∂hypergraphMeasure r V p =
      ((Fintype.card V).choose (ℓ * (r - 1) + 1) : ℝ) * (p : ℝ) ^ ℓ := by
  classical
  have hsum : ∀ ω : EdgeConfig r V,
      (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ) =
        ∑ S ∈ univ.powersetCard (ℓ * (r - 1) + 1),
          {ω' : EdgeConfig r V | IsVertexOrderedLoosePath (fromEdgeConfig ω') ℓ S}.indicator
            (1 : EdgeConfig r V → ℝ) ω := fun ω ↦ by
    rw [orderedLoosePathCount_def, card_eq_sum_ones, sum_filter]
    push_cast
    exact sum_congr rfl fun S _ ↦ by simp [Set.indicator_apply]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ S ∈ univ.powersetCard (ℓ * (r - 1) + 1),
      (∫ ω, {ω' : EdgeConfig r V | IsVertexOrderedLoosePath (fromEdgeConfig ω') ℓ S}.indicator
        (1 : EdgeConfig r V → ℝ) ω ∂hypergraphMeasure r V p) = (p : ℝ) ^ ℓ := fun S hS ↦ by
    have hScard : #S = ℓ * (r - 1) + 1 := (mem_powersetCard.mp hS).2
    rw [integral_indicator_one (measurableSet_edgeConfig _)]
    have hset : {ω' : EdgeConfig r V | IsVertexOrderedLoosePath (fromEdgeConfig ω') ℓ S} =
        {ω' : EdgeConfig r V | (vertexPathEdges r ℓ S).toFinset ⊆ (fromEdgeConfig ω').edges} := by
      ext ω'; simp [isVertexOrderedLoosePath_iff, hScard, Finset.subset_iff]
    rw [hset, hypergraphMeasure_real_edges_subset p (fun _ he ↦
        card_mem_vertexPathEdges (List.mem_toFinset.mp he)),
      List.toFinset_card_of_nodup (nodup_vertexPathEdges r ℓ S), length_vertexPathEdges hScard hr]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-- First-moment Markov upper bound for `ℓ ≤ ℓ_max` when `2 ≤ r` and `1 ≤ ℓ`. -/
theorem hypergraphMeasure_real_le_maxOrderedLoosePathLength (p : I) (hr : 2 ≤ r) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (hypergraphMeasure r V p).real {ω | ℓ ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)} ≤
      ((Fintype.card V).choose (ℓ * (r - 1) + 1) : ℝ) * (p : ℝ) ^ ℓ := by
  have hset : {ω : EdgeConfig r V | ℓ ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)} =
      {ω : EdgeConfig r V | (1 : ℝ) ≤ (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Nat.one_le_cast, Nat.succ_le_iff]
    exact (orderedLoosePathCount_pos_iff hr hℓ).symm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := hypergraphMeasure r V p)
    (f := fun ω ↦ (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ))
    (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _) Integrable.of_finite 1
  rw [one_mul, ← hset, integral_orderedLoosePathCount p hr ℓ] at hmarkov
  exact hmarkov

end MaxLengthAndCount

/-! ### Asymptotic notation helpers -/

section Asymptotics

/-- `A ≪ B` (`IsMuchLess A B`) means `A n / B n → 0` as `n → ∞`. -/
def IsMuchLess (A B : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun n ↦ A n / B n) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsMuchLess`. -/
lemma isMuchLess_def (A B : ℕ → ℝ) :
    IsMuchLess A B = Filter.Tendsto (fun n ↦ A n / B n) Filter.atTop (nhds 0) := by rfl

/-- Characterization of `IsMuchLess`. -/
@[simp]
lemma isMuchLess_iff (A B : ℕ → ℝ) :
    IsMuchLess A B ↔ Filter.Tendsto (fun n ↦ A n / B n) Filter.atTop (nhds 0) := by
  rw [isMuchLess_def]

/-- Equivalence between `IsMuchLess A B` and `A =o[atTop] B` when `B n = 0 → A n = 0` eventually. -/
theorem isMuchLess_iff_isLittleO {A B : ℕ → ℝ}
    (hBA : ∀ᶠ n in Filter.atTop, B n = 0 → A n = 0) :
    IsMuchLess A B ↔ A =o[Filter.atTop] B :=
  (Asymptotics.isLittleO_iff_tendsto' hBA).symm

/-- `A =o[atTop] B` unconditionally implies `IsMuchLess A B`. -/
theorem isMuchLess_of_isLittleO {A B : ℕ → ℝ} (h : A =o[Filter.atTop] B) : IsMuchLess A B :=
  (Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [h.bound zero_lt_one] with n hn hB; simpa [hB] using hn)).mp h

/-- A graph property `P n` holds **asymptotically almost surely** (`a.a.s.`) in `H^{(r)}(n, p n)`
if `ℙ(P n (H^{(r)}(n, p n))) → 1` as `n → ∞`. -/
def HoldsAAS {r : ℕ} (p : ℕ → I) (P : ∀ n, TauCeti.UniformHypergraph r (Fin n) → Prop) : Prop :=
  Filter.Tendsto (fun n ↦ (hypergraphMeasure r (Fin n) (p n)).real {ω | P n (fromEdgeConfig ω)})
    Filter.atTop (nhds 1)

/-- Definitional unfolding of `HoldsAAS`. -/
lemma holdsAAS_def {r : ℕ} (p : ℕ → I)
    (P : ∀ n, TauCeti.UniformHypergraph r (Fin n) → Prop) :
    HoldsAAS p P =
      Filter.Tendsto
        (fun n ↦ (hypergraphMeasure r (Fin n) (p n)).real {ω | P n (fromEdgeConfig ω)})
        Filter.atTop (nhds 1) := by rfl

/-- Characterization of `HoldsAAS`. -/
@[simp]
lemma holdsAAS_iff {r : ℕ} (p : ℕ → I)
    (P : ∀ n, TauCeti.UniformHypergraph r (Fin n) → Prop) :
    HoldsAAS p P ↔
      Filter.Tendsto
        (fun n ↦ (hypergraphMeasure r (Fin n) (p n)).real {ω | P n (fromEdgeConfig ω)})
        Filter.atTop (nhds 1) := by
  rw [holdsAAS_def]

/-- `HoldsAAS` is monotone under eventually-holding pointwise implication. -/
theorem HoldsAAS.mono_eventually {r : ℕ} {p : ℕ → I}
    {P Q : ∀ n, TauCeti.UniformHypergraph r (Fin n) → Prop} (hP : HoldsAAS p P)
    (hPQ : ∀ᶠ n in Filter.atTop, ∀ H : TauCeti.UniformHypergraph r (Fin n), P n H → Q n H) :
    HoldsAAS p Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds ?_ ?_
  · filter_upwards [hPQ] with n hn
    exact measureReal_mono fun ω hω ↦ hn (fromEdgeConfig ω) hω
  · exact Filter.Eventually.of_forall fun _ ↦ measureReal_le_one

/-- `HoldsAAS` is monotone under universal implication. -/
theorem HoldsAAS.mono {r : ℕ} {p : ℕ → I}
    {P Q : ∀ n, TauCeti.UniformHypergraph r (Fin n) → Prop} (hP : HoldsAAS p P)
    (hPQ : ∀ n (H : TauCeti.UniformHypergraph r (Fin n)), P n H → Q n H) :
    HoldsAAS p Q :=
  hP.mono_eventually (Filter.Eventually.of_forall hPQ)

/-- If the failure probability tends to `0`, the property holds a.a.s. -/
theorem holdsAAS_of_compl_tendsto_zero {r : ℕ} {p : ℕ → I}
    {P : ∀ n, TauCeti.UniformHypergraph r (Fin n) → Prop}
    (h : Filter.Tendsto
      (fun n ↦ (hypergraphMeasure r (Fin n) (p n)).real {ω | ¬ P n (fromEdgeConfig ω)})
      Filter.atTop (nhds 0)) :
    HoldsAAS p P := by
  have hsub : (fun n ↦ (hypergraphMeasure r (Fin n) (p n)).real {ω | P n (fromEdgeConfig ω)}) =
      (fun n ↦ 1 - (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ¬ P n (fromEdgeConfig ω)}) := by
    ext n
    have hc := probReal_compl_eq_one_sub (μ := hypergraphMeasure r (Fin n) (p n))
      (measurableSet_edgeConfig {ω | P n (fromEdgeConfig ω)})
    change (hypergraphMeasure r (Fin n) (p n)).real {ω | ¬ P n (fromEdgeConfig ω)} =
      1 - (hypergraphMeasure r (Fin n) (p n)).real {ω | P n (fromEdgeConfig ω)} at hc
    linarith
  rw [holdsAAS_iff, hsub]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- Conjunction of two a.a.s. properties holds a.a.s. -/
theorem HoldsAAS.and {r : ℕ} {p : ℕ → I}
    {P Q : ∀ n, TauCeti.UniformHypergraph r (Fin n) → Prop}
    (hP : HoldsAAS p P) (hQ : HoldsAAS p Q) :
    HoldsAAS p (fun n H ↦ P n H ∧ Q n H) := by
  have hcompl : ∀ (R : ∀ n, TauCeti.UniformHypergraph r (Fin n) → Prop), HoldsAAS p R →
      Filter.Tendsto
        (fun n ↦ (hypergraphMeasure r (Fin n) (p n)).real {ω | ¬ R n (fromEdgeConfig ω)})
        Filter.atTop (nhds 0) := fun R hR ↦ by
    have heq : (fun n ↦ (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ¬ R n (fromEdgeConfig ω)}) =
        fun n ↦ 1 - (hypergraphMeasure r (Fin n) (p n)).real {ω | R n (fromEdgeConfig ω)} := by
      ext n
      exact probReal_compl_eq_one_sub (μ := hypergraphMeasure r (Fin n) (p n))
        (measurableSet_edgeConfig {ω | R n (fromEdgeConfig ω)})
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hR
  refine holdsAAS_of_compl_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (hcompl P hP).add (hcompl Q hQ))
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_)
  have hsub : {ω : EdgeConfig r (Fin n) | ¬ (P n (fromEdgeConfig ω) ∧ Q n (fromEdgeConfig ω))} ⊆
      {ω | ¬ P n (fromEdgeConfig ω)} ∪ {ω | ¬ Q n (fromEdgeConfig ω)} := fun ω hω ↦ by
    by_cases hp : P n (fromEdgeConfig ω) <;> simp_all
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end Asymptotics

end Papers.arxiv_2504_12196
