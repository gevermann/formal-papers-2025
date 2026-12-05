module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Color-Biased Hamilton Cycles

This module formalizes the foundational graph-theoretic and combinatorial notions for studying
color-biased Hamilton cycles and their structural stability in Lean with standard axioms:

1. **Subgraphs, near-emptiness, and near-monochromaticity**: induced subgraphs `G[U]`, bipartite
   subgraphs `G[U, W]`, color-avoiding subgraphs `F \ χ⁻¹(k)`, `s`-nearly empty subgraphs
   (`IsNearlyEmpty`), `(s, k)`-nearly monochromatic subgraphs (`IsNearlyMonochromatic`), and
   matching-exclusion criteria from small vertex covers.
2. **Hamilton cycles and color-bias**: subgraph predicate `IsHamiltonCycle`, per-color edge counts
   `colorEdgeCount`, vertex-incidence edge bounds along Hamilton cycles, and the cycle discrepancy
   `colorBias`.
3. **Indexed vertex partitions and rounding helpers**: `IsIndexedPartition`, core-preserving
   partition adjustment (`exists_isIndexedPartition_of_disjoint_cores`), and integer target
   rounding near nonnegative reals (`exists_nat_targets_near_reals`).
4. **Bowties and bad bowties**: the five-vertex, six-edge configuration `Bowtie`, wing-swapping
   involution `Bowtie.swapWings`, edge-color indicator `colorInd`, signed color-counting function
   `Bowtie.colorCount`, and `k`-bad / bad bowtie predicates (`Bowtie.IsColorBad`, `Bowtie.IsBad`).
5. **Colored neighborhoods and local vertex types**: induced edge colorings `inducedColoring`,
   incident color sets `incidentColors`, color-restricted neighborhoods `colorNeighbors` and
   `nonColorNeighbors`, and the local structural classes `typeA`, `typeB`, and `typeC`.
6. **Structural stability predicates and local-resilience conjecture**: dominant-color stability
   (`HasDominantColorStability`), symmetric tripartite stability
   (`HasSymmetricTripartiteStability`), and the concluding local-resilience conjecture
   (`LocalResilienceStabilityConjecture`).

## Main declarations

- `Papers.arxiv_2507_17739.inducedSubgraph`, `Papers.arxiv_2507_17739.bipartiteSubgraph`,
  `Papers.arxiv_2507_17739.avoidingColorSubgraph`, `Papers.arxiv_2507_17739.IsNearlyEmpty`,
  `Papers.arxiv_2507_17739.IsNearlyMonochromatic`,
  `Papers.arxiv_2507_17739.isNearlyEmpty_of_vertexCover`,
  `Papers.arxiv_2507_17739.isNearlyMonochromatic_of_vertexCover`.
- `Papers.arxiv_2507_17739.IsHamiltonCycle`, `Papers.arxiv_2507_17739.colorEdgeCount`,
  `Papers.arxiv_2507_17739.colorBias`.
- `Papers.arxiv_2507_17739.IsIndexedPartition`,
  `Papers.arxiv_2507_17739.exists_isIndexedPartition_of_disjoint_cores`,
  `Papers.arxiv_2507_17739.exists_nat_targets_near_reals`.
- `Papers.arxiv_2507_17739.Bowtie`, `Papers.arxiv_2507_17739.colorInd`,
  `Papers.arxiv_2507_17739.Bowtie.colorCount`, `Papers.arxiv_2507_17739.Bowtie.IsColorBad`,
  `Papers.arxiv_2507_17739.Bowtie.IsBad`.
- `Papers.arxiv_2507_17739.inducedColoring`, `Papers.arxiv_2507_17739.incidentColors`,
  `Papers.arxiv_2507_17739.colorNeighbors`, `Papers.arxiv_2507_17739.nonColorNeighbors`,
  `Papers.arxiv_2507_17739.typeA`, `Papers.arxiv_2507_17739.typeB`,
  `Papers.arxiv_2507_17739.typeC`.
- `Papers.arxiv_2507_17739.HasDominantColorStability`,
  `Papers.arxiv_2507_17739.HasSymmetricTripartiteStability`,
  `Papers.arxiv_2507_17739.LocalResilienceStabilityConjecture`.

## Source correspondence

Corresponds to `arxiv_V2.tex`, Section 1 (notation and
Definitions on lines 172–177, stability structures in lines 233–266), Section 2.2 (Definition 2.1
and bad bowties, lines 314–335), Section 2.3 (local neighborhood notation and vertex types
`A(j, k, ℓ)`, `B(k, ℓ)`, `C(k)`, lines 408–448), Section 2.4 (partition rounding), and Section 3
(Conjecture 3.1, lines 709–713).

## Formalization Notes

None in the definitions formalized in this module; see `README.md#formalization-notes` for
discrepancies in downstream structural statements.
-/

@[expose] public section

namespace Papers.arxiv_2507_17739

open Function

/-! ### 1. Subgraphs, Near-Emptiness, and Near-Monochromaticity -/

section Subgraphs

variable {V K : Type*} {G : SimpleGraph V}

/-- The subgraph `G[U]` of `G` induced on a vertex subset `U ⊆ V`. -/
def inducedSubgraph (G : SimpleGraph V) (U : Set V) : G.Subgraph :=
  (⊤ : G.Subgraph).induce U

/-- Unfolding characterization of `inducedSubgraph`. -/
theorem inducedSubgraph_def (G : SimpleGraph V) (U : Set V) :
    inducedSubgraph G U = (⊤ : G.Subgraph).induce U :=
  rfl

@[simp, grind =]
theorem inducedSubgraph_verts (G : SimpleGraph V) (U : Set V) :
    (inducedSubgraph G U).verts = U :=
  rfl

@[simp, grind =]
theorem inducedSubgraph_adj {U : Set V} {u v : V} :
    (inducedSubgraph G U).Adj u v ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v :=
  Iff.rfl

/-- `inducedSubgraph G U` is monotone in the vertex set `U`. -/
theorem inducedSubgraph_mono {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    inducedSubgraph G U₁ ≤ inducedSubgraph G U₂ :=
  SimpleGraph.Subgraph.induce_mono_right h

/-- The bipartite subgraph `G[U, W]` of `G` with vertex set `U ∪ W` and edges with one endpoint in
`U` and the other endpoint in `W`. -/
def bipartiteSubgraph (G : SimpleGraph V) (U W : Set V) : G.Subgraph where
  verts := U ∪ W
  Adj u v := G.Adj u v ∧ ((u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U))
  adj_sub h := h.1
  edge_vert := by
    rintro u v ⟨-, ⟨hu, -⟩ | ⟨hu, -⟩⟩
    · exact Or.inl hu
    · exact Or.inr hu
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩

/-- Unfolding characterization of `bipartiteSubgraph`. -/
theorem bipartiteSubgraph_def (G : SimpleGraph V) (U W : Set V) :
    (bipartiteSubgraph G U W).verts = U ∪ W ∧
      ∀ u v : V, (bipartiteSubgraph G U W).Adj u v ↔
        G.Adj u v ∧ ((u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

@[simp, grind =]
theorem bipartiteSubgraph_verts (G : SimpleGraph V) (U W : Set V) :
    (bipartiteSubgraph G U W).verts = U ∪ W :=
  rfl

@[simp, grind =]
theorem bipartiteSubgraph_adj {U W : Set V} {u v : V} :
    (bipartiteSubgraph G U W).Adj u v ↔
      G.Adj u v ∧ ((u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) :=
  Iff.rfl

/-- Symmetry of the bipartite subgraph `G[U, W] = G[W, U]`. -/
theorem bipartiteSubgraph_comm (G : SimpleGraph V) (U W : Set V) :
    bipartiteSubgraph G U W = bipartiteSubgraph G W U :=
  SimpleGraph.Subgraph.ext (Set.union_comm U W) (by ext u v; simp [or_comm])

/-- The subgraph `F \ χ⁻¹(k)` obtained from `F` by deleting all edges colored `k` under `χ`. -/
def avoidingColorSubgraph (χ : G.EdgeLabeling K) (F : G.Subgraph) (k : K) : G.Subgraph :=
  F.deleteEdges (χ.labelGraph k).edgeSet

/-- Unfolding characterization of `avoidingColorSubgraph`. -/
theorem avoidingColorSubgraph_def (χ : G.EdgeLabeling K) (F : G.Subgraph) (k : K) :
    avoidingColorSubgraph χ F k = F.deleteEdges (χ.labelGraph k).edgeSet :=
  rfl

@[simp, grind =]
theorem avoidingColorSubgraph_verts (χ : G.EdgeLabeling K) (F : G.Subgraph) (k : K) :
    (avoidingColorSubgraph χ F k).verts = F.verts :=
  rfl

@[simp, grind =]
theorem avoidingColorSubgraph_adj {χ : G.EdgeLabeling K} {F : G.Subgraph} {k : K} {u v : V} :
    (avoidingColorSubgraph χ F k).Adj u v ↔
      F.Adj u v ∧ ∀ h : G.Adj u v, χ.get u v h ≠ k := by
  rw [avoidingColorSubgraph_def, SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.mem_edgeSet,
    SimpleGraph.EdgeLabeling.labelGraph_adj]
  refine and_congr_right fun hF ↦ ?_
  constructor
  · intro hn hG hget
    exact hn ⟨hG, hget⟩
  · rintro hall ⟨hG, hget⟩
    exact hall hG hget

/-- `avoidingColorSubgraph χ F k` is a subgraph of `F`. -/
theorem avoidingColorSubgraph_le (χ : G.EdgeLabeling K) (F : G.Subgraph) (k : K) :
    avoidingColorSubgraph χ F k ≤ F :=
  SimpleGraph.Subgraph.deleteEdges_le _

/-- `avoidingColorSubgraph` is monotone in the subgraph `F`. -/
theorem avoidingColorSubgraph_mono {χ : G.EdgeLabeling K} {F₁ F₂ : G.Subgraph} (h : F₁ ≤ F₂)
    (k : K) : avoidingColorSubgraph χ F₁ k ≤ avoidingColorSubgraph χ F₂ k :=
  ⟨h.1, fun _ _ hadj ↦ ⟨h.2 hadj.1, hadj.2⟩⟩

/-- A subgraph `F` of `G` is *`s`-nearly empty* if it contains no matching of size `s`. -/
def IsNearlyEmpty (F : G.Subgraph) (s : ℕ) : Prop :=
  ¬ F.coe.HasMatchingOfSize s

/-- Unfolding characterization of `IsNearlyEmpty`. -/
theorem isNearlyEmpty_def (F : G.Subgraph) (s : ℕ) :
    IsNearlyEmpty F s ↔ ¬ F.coe.HasMatchingOfSize s :=
  Iff.rfl

@[simp, grind =]
theorem isNearlyEmpty_iff {F : G.Subgraph} {s : ℕ} :
    IsNearlyEmpty F s ↔
      ¬ ∃ M : Finset (Sym2 F.verts), F.coe.IsMatchingSet (M : Set (Sym2 F.verts)) ∧ M.card = s :=
  not_congr SimpleGraph.hasMatchingOfSize_iff

/-- Monotonicity of `IsNearlyEmpty` in the threshold `s`. -/
theorem IsNearlyEmpty.mono_size {F : G.Subgraph} {s₁ s₂ : ℕ} (h : IsNearlyEmpty F s₁)
    (hs : s₁ ≤ s₂) : IsNearlyEmpty F s₂ :=
  fun hM ↦ h (hM.mono_size hs)

/-- Anti-monotonicity of `IsNearlyEmpty` in the subgraph `F`. -/
theorem IsNearlyEmpty.anti_subgraph {F₁ F₂ : G.Subgraph} {s : ℕ} (hle : F₁ ≤ F₂)
    (h : IsNearlyEmpty F₂ s) : IsNearlyEmpty F₁ s := by
  classical
  rw [isNearlyEmpty_iff] at h ⊢
  rintro ⟨M, hM, hcard⟩
  let f : F₁.verts ↪ F₂.verts :=
    { toFun := fun x ↦ ⟨x.1, hle.1 x.2⟩
      inj' := fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab) }
  refine h ⟨M.map f.sym2Map, ?_, by simp [hcard]⟩
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_coe.mp he |> Finset.mem_map.mp with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ a b =>
    exact hle.2 (hM.1 he')
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_coe.mp he₁ |> Finset.mem_map.mp with ⟨e₁', he₁', rfl⟩
    rcases Finset.mem_coe.mp he₂ |> Finset.mem_map.mp with ⟨e₂', he₂', rfl⟩
    have hne' : e₁' ≠ e₂' := fun heq ↦ hne (congrArg f.sym2Map heq)
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    induction e₁' using Sym2.ind with | _ a₁ b₁ =>
    induction e₂' using Sym2.ind with | _ a₂ b₂ =>
    have hv₁' : v ∈ ({f a₁, f b₁} : Set F₂.verts) := by
      simpa [Function.Embedding.sym2Map_apply] using hv₁
    have hv₂' : v ∈ ({f a₂, f b₂} : Set F₂.verts) := by
      simpa [Function.Embedding.sym2Map_apply] using hv₂
    rcases hv₁' with rfl | rfl <;> rcases hv₂' with h1 | h2
    · exact Set.disjoint_left.mp (hM.2 he₁' he₂' hne') (Sym2.mem_mk_left _ _)
        (f.injective h1 ▸ Sym2.mem_mk_left _ _)
    · exact Set.disjoint_left.mp (hM.2 he₁' he₂' hne') (Sym2.mem_mk_left _ _)
        (f.injective h2 ▸ Sym2.mem_mk_right _ _)
    · exact Set.disjoint_left.mp (hM.2 he₁' he₂' hne') (Sym2.mem_mk_right _ _)
        (f.injective h1 ▸ Sym2.mem_mk_left _ _)
    · exact Set.disjoint_left.mp (hM.2 he₁' he₂' hne') (Sym2.mem_mk_right _ _)
        (f.injective h2 ▸ Sym2.mem_mk_right _ _)

/-- If `F` has a finite vertex cover `W` of size strictly less than `s`, then `F` is `s`-nearly
empty. -/
theorem isNearlyEmpty_of_vertexCover {F : G.Subgraph} {W : Set V} {s : ℕ}
    (hW : W.Finite) (hcov : ∀ ⦃u v : V⦄, F.Adj u v → u ∈ W ∨ v ∈ W) (hcard : W.ncard < s) :
    IsNearlyEmpty F s := by
  classical
  rw [isNearlyEmpty_iff]
  rintro ⟨M, hM, rfl⟩
  have hex : ∀ e : M, ∃ w : V, w ∈ W ∧ ∃ x : F.verts, x ∈ e.1 ∧ (x : V) = w := by
    rintro ⟨e, he⟩
    have hadj := hM.1 he
    induction e using Sym2.ind with | _ a b =>
    rcases hcov hadj with ha | hb
    · exact ⟨a.1, ha, a, Sym2.mem_mk_left _ _, rfl⟩
    · exact ⟨b.1, hb, b, Sym2.mem_mk_right _ _, rfl⟩
  choose g hgW hgx using hex
  have hinj : Function.Injective g := by
    intro e₁ e₂ hgeq
    rcases hgx e₁ with ⟨x₁, hx₁, hx₁eq⟩
    rcases hgx e₂ with ⟨x₂, hx₂, hx₂eq⟩
    have hxeq : x₁ = x₂ := Subtype.ext (hx₁eq.trans (hgeq.trans hx₂eq.symm))
    exact Subtype.ext (hM.eq_of_mem e₁.2 e₂.2 hx₁ (hxeq ▸ hx₂))
  let Wfin := hW.toFinset
  have hsub : Finset.univ.image g ⊆ Wfin := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨e, -, rfl⟩
    exact hW.mem_toFinset.mpr (hgW e)
  have hle : M.card ≤ W.ncard := by
    calc
      M.card = Fintype.card M := (Fintype.card_coe M).symm
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Wfin.card := Finset.card_le_card hsub
      _ = W.ncard := (Set.ncard_eq_toFinset_card W hW).symm
  omega

/-- An edgeless induced subgraph on an independent set is `s`-nearly empty for every `s ≥ 1`. -/
theorem isNearlyEmpty_of_isIndepSet {U : Set V} (hU : G.IsIndepSet U) {s : ℕ} (hs : 1 ≤ s) :
    IsNearlyEmpty (inducedSubgraph G U) s := by
  refine isNearlyEmpty_of_vertexCover Set.finite_empty (fun u v hadj ↦ ?_) (by simp; omega)
  exact (hU hadj.1 hadj.2.1 hadj.2.2.ne hadj.2.2).elim

/-- A subgraph `F` of `G` is *`(s, k)`-nearly monochromatic* under `χ` if `F \ χ⁻¹(k)` contains
no matching of size `s`. -/
def IsNearlyMonochromatic (χ : G.EdgeLabeling K) (F : G.Subgraph) (s : ℕ) (k : K) : Prop :=
  IsNearlyEmpty (avoidingColorSubgraph χ F k) s

/-- Unfolding characterization of `IsNearlyMonochromatic`. -/
theorem isNearlyMonochromatic_def (χ : G.EdgeLabeling K) (F : G.Subgraph) (s : ℕ) (k : K) :
    IsNearlyMonochromatic χ F s k ↔ IsNearlyEmpty (avoidingColorSubgraph χ F k) s :=
  Iff.rfl

@[simp, grind =]
theorem isNearlyMonochromatic_iff {χ : G.EdgeLabeling K} {F : G.Subgraph} {s : ℕ} {k : K} :
    IsNearlyMonochromatic χ F s k ↔
      ¬ (avoidingColorSubgraph χ F k).coe.HasMatchingOfSize s :=
  Iff.rfl

/-- Monotonicity of `IsNearlyMonochromatic` in the threshold `s`. -/
theorem IsNearlyMonochromatic.mono_size {χ : G.EdgeLabeling K} {F : G.Subgraph} {s₁ s₂ : ℕ}
    {k : K} (h : IsNearlyMonochromatic χ F s₁ k) (hs : s₁ ≤ s₂) :
    IsNearlyMonochromatic χ F s₂ k :=
  IsNearlyEmpty.mono_size h hs

/-- Anti-monotonicity of `IsNearlyMonochromatic` in the subgraph `F`. -/
theorem IsNearlyMonochromatic.anti_subgraph {χ : G.EdgeLabeling K} {F₁ F₂ : G.Subgraph} {s : ℕ}
    {k : K} (hle : F₁ ≤ F₂) (h : IsNearlyMonochromatic χ F₂ s k) :
    IsNearlyMonochromatic χ F₁ s k :=
  IsNearlyEmpty.anti_subgraph (avoidingColorSubgraph_mono hle k) h

/-- If `W` is a finite vertex set of size `< s` covering every edge of `F` not colored `k`, then
`F` is `(s, k)`-nearly monochromatic. -/
theorem isNearlyMonochromatic_of_vertexCover {χ : G.EdgeLabeling K} {F : G.Subgraph} {W : Set V}
    {s : ℕ} {k : K} (hW : W.Finite)
    (hcov : ∀ ⦃u v : V⦄, F.Adj u v → (∀ h : G.Adj u v, χ.get u v h ≠ k) → u ∈ W ∨ v ∈ W)
    (hcard : W.ncard < s) : IsNearlyMonochromatic χ F s k :=
  isNearlyEmpty_of_vertexCover hW
    (fun _ _ hadj ↦ hcov (avoidingColorSubgraph_adj.mp hadj).1
      (avoidingColorSubgraph_adj.mp hadj).2)
    hcard

/-- Any subgraph whose edges all have color `k` is `(s, k)`-nearly monochromatic for every
`s ≥ 1`. -/
theorem isNearlyMonochromatic_of_monochromatic {χ : G.EdgeLabeling K} {F : G.Subgraph} {s : ℕ}
    {k : K} (hs : 1 ≤ s) (hmono : ∀ ⦃u v : V⦄ (hF : F.Adj u v), χ.get u v hF.adj_sub = k) :
    IsNearlyMonochromatic χ F s k :=
  isNearlyMonochromatic_of_vertexCover Set.finite_empty
    (fun _ _ hF hne ↦ (hne hF.adj_sub (hmono hF)).elim) (by simp; omega)

end Subgraphs

/-! ### 2. Hamilton Cycles and Color-Bias -/

section HamiltonCycles

variable {V K : Type*} {G : SimpleGraph V}

/-- A subgraph `H` of `G` is a *Hamilton cycle* if `H = p.toSubgraph` for some Hamiltonian cycle
walk `p` in `G`. -/
def IsHamiltonCycle [DecidableEq V] (G : SimpleGraph V) (H : G.Subgraph) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧ H = p.toSubgraph

/-- Unfolding characterization of `IsHamiltonCycle`. -/
theorem isHamiltonCycle_def [DecidableEq V] (G : SimpleGraph V) (H : G.Subgraph) :
    IsHamiltonCycle G H ↔ ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧ H = p.toSubgraph :=
  Iff.rfl

@[simp, grind =]
theorem isHamiltonCycle_iff [DecidableEq V] {H : G.Subgraph} :
    IsHamiltonCycle G H ↔ ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧ H = p.toSubgraph :=
  Iff.rfl

/-- The subgraph of any Hamiltonian cycle walk satisfies `IsHamiltonCycle`. -/
theorem IsHamiltonCycle.of_isHamiltonianCycle [DecidableEq V] {v : V} {p : G.Walk v v}
    (hp : p.IsHamiltonianCycle) : IsHamiltonCycle G p.toSubgraph :=
  ⟨v, p, hp, rfl⟩

/-- Every Hamilton cycle spans the entire vertex set `Set.univ`. -/
theorem IsHamiltonCycle.verts_eq_univ [DecidableEq V] {H : G.Subgraph}
    (hH : IsHamiltonCycle G H) : H.verts = Set.univ := by
  rcases hH with ⟨v, p, hp, rfl⟩
  ext w
  simp [hp.mem_support w]

/-- Every graph containing a Hamilton cycle on a finite vertex set has at least `3` vertices. -/
theorem IsHamiltonCycle.three_le_card [DecidableEq V] [Fintype V] {H : G.Subgraph}
    (hH : IsHamiltonCycle G H) : 3 ≤ Fintype.card V := by
  rcases hH with ⟨v, p, hp, -⟩
  simpa [hp.length_eq] using hp.isCycle.three_le_length

/-- Every Hamilton cycle on a finite vertex type `V` has `Fintype.card V` edges. -/
theorem IsHamiltonCycle.ncard_edgeSet [DecidableEq V] [Fintype V] {H : G.Subgraph}
    (hH : IsHamiltonCycle G H) : H.edgeSet.ncard = Fintype.card V := by
  rcases hH with ⟨v, p, hp, rfl⟩
  rw [SimpleGraph.Walk.edgeSet_toSubgraph]
  have heq : (p.edgeSet : Set (Sym2 V)) = (p.edges.toFinset : Set (Sym2 V)) := by
    ext e
    simp
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isCycle.edges_nodup,
    SimpleGraph.Walk.length_edges, hp.length_eq]

/-- Every vertex has degree `2` in a Hamilton cycle. -/
theorem IsHamiltonCycle.ncard_neighborSet_eq_two [DecidableEq V] {H : G.Subgraph}
    (hH : IsHamiltonCycle G H) (w : V) : (H.neighborSet w).ncard = 2 := by
  rcases hH with ⟨v, p, hp, rfl⟩
  exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support w)

/-- The number of edges of `H` having color `k` under `χ`. -/
noncomputable def colorEdgeCount (χ : G.EdgeLabeling K) (H : G.Subgraph) (k : K) : ℕ :=
  (H.edgeSet ∩ (χ.labelGraph k).edgeSet).ncard

/-- Unfolding characterization of `colorEdgeCount`. -/
theorem colorEdgeCount_def (χ : G.EdgeLabeling K) (H : G.Subgraph) (k : K) :
    colorEdgeCount χ H k = (H.edgeSet ∩ (χ.labelGraph k).edgeSet).ncard :=
  rfl

/-- Characterization of edges belonging to `H.edgeSet ∩ (χ.labelGraph k).edgeSet`. -/
@[grind =]
theorem mem_edgeSet_inter_labelGraph_iff {χ : G.EdgeLabeling K} {H : G.Subgraph} {k : K}
    {u v : V} :
    s(u, v) ∈ H.edgeSet ∩ (χ.labelGraph k).edgeSet ↔
      ∃ hH : H.Adj u v, χ.get u v hH.adj_sub = k := by
  simp only [Set.mem_inter_iff, SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
    SimpleGraph.EdgeLabeling.labelGraph_adj, SimpleGraph.EdgeLabeling.get_eq]
  exact ⟨fun ⟨hH, _, hget⟩ ↦ ⟨hH, hget⟩, fun ⟨hH, hget⟩ ↦ ⟨hH, hH.adj_sub, hget⟩⟩

/-- Summing `colorEdgeCount χ H k` over all colors `k` gives `H.edgeSet.ncard`. -/
theorem sum_colorEdgeCount_eq_ncard_edgeSet [Finite V] [Fintype K] (χ : G.EdgeLabeling K)
    (H : G.Subgraph) : ∑ k : K, colorEdgeCount χ H k = H.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E := H.edgeSet.toFinset
  have hpart : ∀ k : K, colorEdgeCount χ H k =
      (E.filter fun e ↦ e ∈ (χ.labelGraph k).edgeSet).card := by
    intro k
    rw [colorEdgeCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [E]
  simp_rw [hpart]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun k : K ↦
        E.filter fun e ↦ e ∈ (χ.labelGraph k).edgeSet) = E := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ?_⟩
      have heG : e ∈ G.edgeSet := H.edgeSet_subset (Set.mem_toFinset.mp he)
      induction e using Sym2.ind with | _ u v =>
      refine ⟨χ ⟨s(u, v), heG⟩, he, ?_⟩
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj]
      exact ⟨heG, rfl⟩
    rw [hunion, ← Set.ncard_coe_finset, Set.coe_toFinset]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h₁ := (Finset.mem_filter.mp he₁).2
    have h₂ := (Finset.mem_filter.mp he₂).2
    induction e using Sym2.ind with | _ u v =>
    exact (χ.pairwise_disjoint_labelGraph hne).le_bot ⟨h₁, h₂⟩

/-- In a Hamilton cycle `H`, each vertex `v` is incident to exactly `2` edges of `H`. -/
theorem IsHamiltonCycle.ncard_incidenceSet_eq_two [DecidableEq V] {H : G.Subgraph}
    (hH : IsHamiltonCycle G H) (v : V) :
    ({e ∈ H.edgeSet | v ∈ e}).ncard = 2 := by
  classical
  obtain ⟨v₀, p₀, hp₀, hHp₀⟩ := hH
  have : Fintype V := hp₀.isHamiltonian_tail.fintype
  have hH' : IsHamiltonCycle G H := ⟨v₀, p₀, hp₀, hHp₀⟩
  have himg : ({e ∈ H.edgeSet | v ∈ e}).toFinset =
      (H.neighborSet v).toFinset.image (fun w ↦ s(v, w)) := by
    ext e
    simp only [Set.mem_toFinset, Set.mem_sep_iff, Finset.mem_image,
      SimpleGraph.Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨he, hve⟩
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨b, he, rfl⟩
      · exact ⟨a, he.symm, Sym2.eq_swap⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, Sym2.mem_mk_left v w⟩
  have hinj : Function.Injective (fun w : V ↦ s(v, w)) := by
    intro w₁ w₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [Set.ncard_eq_toFinset_card' {e ∈ H.edgeSet | v ∈ e}, himg,
    Finset.card_image_of_injective _ hinj, ← Set.ncard_eq_toFinset_card',
    hH'.ncard_neighborSet_eq_two v]

/-- In a Hamilton cycle `H`, at most `2 * S.ncard` edges of `H` meet any subset `S`. -/
theorem IsHamiltonCycle.ncard_edgeSet_incident_le [DecidableEq V] {H : G.Subgraph}
    (hH : IsHamiltonCycle G H) (S : Set V) :
    (H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ S, v ∈ e}).ncard ≤ 2 * S.ncard := by
  classical
  obtain ⟨v₀, p₀, hp₀, hHp₀⟩ := hH
  have : Fintype V := hp₀.isHamiltonian_tail.fintype
  have hH' : IsHamiltonCycle G H := ⟨v₀, p₀, hp₀, hHp₀⟩
  let f : V → Finset (Sym2 V) := fun v ↦ ({e ∈ H.edgeSet | v ∈ e}).toFinset
  have hunion : (H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ S, v ∈ e}).toFinset =
      S.toFinset.biUnion f := by
    ext e; simp [f]; tauto
  rw [Set.ncard_eq_toFinset_card' (H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ S, v ∈ e}), hunion]
  calc
    (S.toFinset.biUnion f).card ≤ ∑ v ∈ S.toFinset, (f v).card := Finset.card_biUnion_le
    _ = ∑ _v ∈ S.toFinset, 2 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Set.ncard_eq_toFinset_card' {e ∈ H.edgeSet | v ∈ e}]
        exact hH'.ncard_incidenceSet_eq_two v
    _ = 2 * S.toFinset.card := by simp [mul_comm]
    _ = 2 * S.ncard := by rw [Set.ncard_eq_toFinset_card']

/-- If `S` is an independent set in `G`, then for any `V₀ : Set V` and any Hamilton cycle `H` of
`G`, the number of edges of `H` between `S` and `(S ∪ V₀)ᶜ` satisfies
`2 * S.ncard ≤ cross_edges + 2 * V₀.ncard`. -/
theorem IsHamiltonCycle.two_mul_ncard_le_cross_edges_add [DecidableEq V]
    {H : G.Subgraph} (hH : IsHamiltonCycle G H) {S : Set V}
    (hS : G.IsIndepSet S) (V₀ : Set V) :
    2 * S.ncard ≤
      (H.edgeSet ∩ (bipartiteSubgraph G S (S ∪ V₀)ᶜ).edgeSet).ncard + 2 * V₀.ncard := by
  classical
  obtain ⟨v₀, p₀, hp₀, hHp₀⟩ := hH
  have : Fintype V := hp₀.isHamiltonian_tail.fintype
  have hH' : IsHamiltonCycle G H := ⟨v₀, p₀, hp₀, hHp₀⟩
  let E_S := H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ S, v ∈ e}
  let E_cross := H.edgeSet ∩ (bipartiteSubgraph G S (S ∪ V₀)ᶜ).edgeSet
  let E_V0 := H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ V₀, v ∈ e}
  let f : V → Finset (Sym2 V) := fun v ↦ ({e ∈ H.edgeSet | v ∈ e}).toFinset
  have hES_eq : E_S.toFinset = S.toFinset.biUnion f := by
    ext e; simp [E_S, f]; tauto
  have hES_disj : ((S.toFinset : Finset V) : Set V).PairwiseDisjoint f := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (f v₁) (f v₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Set.mem_toFinset.mp he₁ with ⟨heH, hve₁⟩
    rcases Set.mem_toFinset.mp he₂ with ⟨-, hve₂⟩
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := heH.adj_sub
    rcases Sym2.mem_iff.mp hve₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hve₂ with rfl | rfl
    · exact hne rfl
    · exact hS (Set.mem_toFinset.mp hv₁) (Set.mem_toFinset.mp hv₂) hne hadj
    · exact hS (Set.mem_toFinset.mp hv₁) (Set.mem_toFinset.mp hv₂) hne hadj.symm
    · exact hne rfl
  have hES_card : E_S.ncard = 2 * S.ncard := by
    rw [Set.ncard_eq_toFinset_card' E_S, hES_eq, Finset.card_biUnion hES_disj]
    calc
      ∑ v ∈ S.toFinset, (f v).card = ∑ _v ∈ S.toFinset, 2 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Set.ncard_eq_toFinset_card' {e ∈ H.edgeSet | v ∈ e}]
        exact hH'.ncard_incidenceSet_eq_two v
      _ = 2 * S.toFinset.card := by simp [mul_comm]
      _ = 2 * S.ncard := by rw [Set.ncard_eq_toFinset_card']
  have hsub : E_S ⊆ E_cross ∪ E_V0 := by
    rintro e ⟨heH, v, hvS, hve⟩
    induction e using Sym2.ind with | _ a b =>
    have hadjH : H.Adj a b := heH
    have hadjG : G.Adj a b := hadjH.adj_sub
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · by_cases hbV0 : b ∈ V₀
      · exact Or.inr ⟨heH, b, hbV0, Sym2.mem_mk_right _ _⟩
      · have hbS : b ∉ S := fun hbS ↦ hS hvS hbS hadjG.ne hadjG
        exact Or.inl ⟨heH, hadjG, Or.inl ⟨hvS, fun hbu ↦ hbu.elim hbS hbV0⟩⟩
    · by_cases haV0 : a ∈ V₀
      · exact Or.inr ⟨heH, a, haV0, Sym2.mem_mk_left _ _⟩
      · have haS : a ∉ S := fun haS ↦ hS haS hvS hadjG.ne hadjG
        exact Or.inl ⟨heH, hadjG, Or.inr ⟨fun hau ↦ hau.elim haS haV0, hvS⟩⟩
  calc
    2 * S.ncard = E_S.ncard := hES_card.symm
    _ ≤ (E_cross ∪ E_V0).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ E_cross.ncard + E_V0.ncard := Set.ncard_union_le E_cross E_V0
    _ ≤ E_cross.ncard + 2 * V₀.ncard :=
        Nat.add_le_add_left (hH'.ncard_edgeSet_incident_le V₀) _

/-- Integer-cast form of `IsHamiltonCycle.two_mul_ncard_le_cross_edges_add`: for an independent set
`S` in `G`, at least `2 * |S| - 2 * |V₀|` edges of `H` cross between `S` and `(S ∪ V₀)ᶜ`. -/
theorem IsHamiltonCycle.sub_le_cross_edges_int [DecidableEq V]
    {H : G.Subgraph} (hH : IsHamiltonCycle G H) {S : Set V}
    (hS : G.IsIndepSet S) (V₀ : Set V) :
    2 * (S.ncard : ℤ) - 2 * (V₀.ncard : ℤ) ≤
      ((H.edgeSet ∩ (bipartiteSubgraph G S (S ∪ V₀)ᶜ).edgeSet).ncard : ℤ) := by
  have h := hH.two_mul_ncard_le_cross_edges_add hS V₀
  omega

/-- The *color-bias* (discrepancy) `d_χ(H)` of a subgraph `H` under an `r`-coloring `χ`, defined
as `max_{i ∈ [r]} | |χ⁻¹(i) ∩ E(H)| - |V| / r |`. -/
noncomputable def colorBias [Fintype V] {r : ℕ} [NeZero r] (χ : G.EdgeLabeling (Fin r))
    (H : G.Subgraph) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin r ↦
    |(colorEdgeCount χ H i : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)|

theorem colorBias_def [Fintype V] {r : ℕ} [NeZero r] (χ : G.EdgeLabeling (Fin r))
    (H : G.Subgraph) :
    colorBias χ H = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin r ↦
      |(colorEdgeCount χ H i : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)|) :=
  rfl

/-- Every per-color discrepancy is bounded by `colorBias χ H`. -/
theorem abs_sub_le_colorBias [Fintype V] {r : ℕ} [NeZero r] (χ : G.EdgeLabeling (Fin r))
    (H : G.Subgraph) (i : Fin r) :
    |(colorEdgeCount χ H i : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤ colorBias χ H :=
  Finset.le_sup' (fun j : Fin r ↦ |(colorEdgeCount χ H j : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)|)
    (Finset.mem_univ i)

/-- The color-bias `colorBias χ H` is always nonnegative. -/
theorem colorBias_nonneg [Fintype V] {r : ℕ} [NeZero r] (χ : G.EdgeLabeling (Fin r))
    (H : G.Subgraph) : 0 ≤ colorBias χ H :=
  (abs_nonneg _).trans (abs_sub_le_colorBias χ H ⟨0, NeZero.pos r⟩)

@[simp]
theorem colorBias_lt_iff [Fintype V] {r : ℕ} [NeZero r] {χ : G.EdgeLabeling (Fin r)}
    {H : G.Subgraph} {b : ℝ} :
    colorBias χ H < b ↔
      ∀ i : Fin r, |(colorEdgeCount χ H i : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| < b := by
  rw [colorBias_def, Finset.sup'_lt_iff]; simp

/-- Upper-bound characterization of `colorBias χ H ≤ b`. -/
theorem colorBias_le_iff [Fintype V] {r : ℕ} [NeZero r] {χ : G.EdgeLabeling (Fin r)}
    {H : G.Subgraph} {b : ℝ} :
    colorBias χ H ≤ b ↔
      ∀ i : Fin r, |(colorEdgeCount χ H i : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤ b := by
  rw [colorBias_def, Finset.sup'_le_iff]; simp

end HamiltonCycles

/-! ### 3. Indexed Partitions and Balanced Rounding Helpers -/

section Partitions

/-- An `ι`-indexed family `P : ι → Set V` is a vertex partition of `V` if its parts are pairwise
disjoint and their union is `Set.univ`. -/
def IsIndexedPartition {ι V : Type*} (P : ι → Set V) : Prop :=
  Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ

theorem isIndexedPartition_def {ι V : Type*} (P : ι → Set V) :
    IsIndexedPartition P ↔ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ :=
  Iff.rfl

@[simp, grind =]
theorem isIndexedPartition_iff {ι V : Type*} {P : ι → Set V} :
    IsIndexedPartition P ↔ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ :=
  Iff.rfl

/-- Every vertex belongs to a unique part of an indexed partition. -/
theorem IsIndexedPartition.existsUnique_mem {ι V : Type*} {P : ι → Set V}
    (hP : IsIndexedPartition P) (v : V) : ∃! i : ι, v ∈ P i := by
  have hv : v ∈ ⋃ i, P i := hP.2.symm ▸ Set.mem_univ v
  rcases Set.mem_iUnion.mp hv with ⟨i, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hP.1 (Ne.symm hne)) hi hj

/-- The part cardinalities of an `ι`-indexed partition of a finite type sum to `Fintype.card V`. -/
theorem IsIndexedPartition.sum_ncard_eq_card {ι V : Type*} [Fintype ι] [Fintype V]
    {P : ι → Set V} (hP : IsIndexedPartition P) :
    ∑ i : ι, (P i).ncard = Fintype.card V := by
  classical
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint fun i ↦ (P i).toFinset := by
    intro i _ j _ hne
    change Disjoint (P i).toFinset (P j).toFinset
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact Set.disjoint_left.mp (hP.1 hne) (Set.mem_toFinset.mp hvi) (Set.mem_toFinset.mp hvj)
  have hunion : Finset.univ.biUnion (fun i ↦ (P i).toFinset) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset, iff_true]
    exact Set.mem_iUnion.mp (hP.2.symm ▸ Set.mem_univ v)
  calc
    ∑ i : ι, (P i).ncard = ∑ i : ι, (P i).toFinset.card :=
      Finset.sum_congr rfl fun i _ ↦ Set.ncard_eq_toFinset_card' (P i)
    _ = (Finset.univ.biUnion fun i ↦ (P i).toFinset).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card V := by rw [hunion, Finset.card_univ]

private lemma exists_finset_partition_of_sum_card {V : Type*} [DecidableEq V] :
    ∀ (r : ℕ) (R : Finset V) (d : Fin r → ℕ), ∑ i, d i = R.card →
      ∃ B : Fin r → Finset V, Pairwise (Disjoint on B) ∧
        Finset.univ.biUnion B = R ∧ ∀ i, (B i).card = d i
  | 0, R, d, hsum => by
      have hR : R = ∅ := Finset.card_eq_zero.mp (by simpa using hsum.symm)
      subst hR
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i⟩
  | r + 1, R, d, hsum => by
      have hd0 : d 0 ≤ R.card := by
        rw [← hsum, Fin.sum_univ_succ]; exact Nat.le_add_right _ _
      obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hd0
      have hsum' : ∑ j : Fin r, d j.succ = (R \ B₀).card := by
        rw [Finset.card_sdiff_of_subset hB₀sub, ← hsum, Fin.sum_univ_succ, hB₀card,
          Nat.add_sub_cancel_left]
      obtain ⟨B', hB'disj, hB'union, hB'card⟩ :=
        exists_finset_partition_of_sum_card r (R \ B₀) (fun j ↦ d j.succ) hsum'
      refine ⟨Fin.cons B₀ B', ?_, ?_, fun i ↦ Fin.cases hB₀card hB'card i⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hne
        · exact (hne rfl).elim
        · change Disjoint B₀ (B' j')
          exact Finset.disjoint_left.mpr fun x hx₀ hxj ↦
            (Finset.mem_sdiff.mp (hB'union ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hxj⟩)).2
              hx₀
        · change Disjoint (B' i') B₀
          exact Finset.disjoint_left.mpr fun x hxi hx₀ ↦
            (Finset.mem_sdiff.mp (hB'union ▸ Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hxi⟩)).2
              hx₀
        · exact hB'disj (fun h ↦ hne (congrArg Fin.succ h))
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hx⟩
          refine Fin.cases (fun hx0 ↦ hB₀sub hx0) (fun j hxj ↦ ?_) i hx
          exact (Finset.mem_sdiff.mp
            (hB'union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩)).1
        · intro hxR
          by_cases hx₀ : x ∈ B₀
          · exact ⟨0, hx₀⟩
          · have hx' : x ∈ R \ B₀ := Finset.mem_sdiff.mpr ⟨hxR, hx₀⟩
            rw [← hB'union, Finset.mem_biUnion] at hx'
            rcases hx' with ⟨j, -, hxj⟩
            exact ⟨j.succ, hxj⟩

/-- **Core-preserving partition adjustment.** Given pairwise disjoint vertex subsets
`C : Fin r → Set V` and target sizes `t : Fin r → ℕ` summing to `Fintype.card V`, there exists a
partition `P : Fin r → Set V` with `(P i).ncard = t i` and
`(P i \ C i).ncard = t i - min (t i) (C i).ncard` for every `i`. -/
theorem exists_isIndexedPartition_of_disjoint_cores {V : Type*} [Fintype V] {r : ℕ}
    {C : Fin r → Set V} (hC : Pairwise (Disjoint on C))
    {t : Fin r → ℕ} (ht : ∑ i : Fin r, t i = Fintype.card V) :
    ∃ P : Fin r → Set V, IsIndexedPartition P ∧
      (∀ i : Fin r, (P i).ncard = t i) ∧
      (∀ i : Fin r, (P i \ C i).ncard = t i - min (t i) (C i).ncard) ∧
      (∀ i : Fin r, (C i \ P i).ncard = (C i).ncard - min (t i) (C i).ncard) := by
  classical
  have hexA : ∀ i : Fin r, ∃ A : Finset V, A ⊆ (C i).toFinset ∧
      A.card = min (t i) (C i).ncard := fun i ↦
    Finset.exists_subset_card_eq (by
      rw [← Set.ncard_eq_toFinset_card' (C i)]; exact min_le_right _ _)
  choose A hAsub hAcard using hexA
  have hAdisj : Pairwise (Disjoint on A) := fun i j hne ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦
    Set.disjoint_left.mp (hC hne)
      (Set.mem_toFinset.mp (hAsub i hxi)) (Set.mem_toFinset.mp (hAsub j hxj))
  let U := Finset.univ.biUnion A
  let R := Finset.univ \ U
  have hUcard : U.card = ∑ i : Fin r, (A i).card :=
    Finset.card_biUnion (fun i _ j _ hne ↦ hAdisj hne)
  have hAle : ∀ i : Fin r, (A i).card ≤ t i := fun i ↦ (hAcard i).trans_le (Nat.min_le_left _ _)
  have hsum_d : ∑ i : Fin r, (t i - (A i).card) = R.card := by
    have hRcard : R.card = Fintype.card V - U.card := by
      simp [R, Finset.card_sdiff_of_subset (Finset.subset_univ U)]
    have hadd : ∑ i : Fin r, (t i - (A i).card) + ∑ i : Fin r, (A i).card = ∑ i : Fin r, t i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hAle i)
    rw [hRcard, hUcard, ← ht]; omega
  obtain ⟨B, hBdisj, hBunion, hBcard⟩ :=
    exists_finset_partition_of_sum_card r R (fun i ↦ t i - (A i).card) hsum_d
  have hAB_disj : ∀ i j : Fin r, Disjoint (A i) (B j) := fun i j ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦
      (Finset.mem_sdiff.mp (hBunion ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩)).2
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxi⟩)
  let P : Fin r → Set V := fun i ↦ ((A i ∪ B i : Finset V) : Set V)
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hne
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases Finset.mem_union.mp hxi with hxAi | hxBi <;>
      rcases Finset.mem_union.mp hxj with hxAj | hxBj
    · exact Finset.disjoint_left.mp (hAdisj hne) hxAi hxAj
    · exact Finset.disjoint_left.mp (hAB_disj i j) hxAi hxBj
    · exact Finset.disjoint_left.mp (hAB_disj j i) hxAj hxBi
    · exact Finset.disjoint_left.mp (hBdisj hne) hxBi hxBj
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P, Finset.mem_coe, Finset.mem_union]
    by_cases hxU : x ∈ U
    · rcases Finset.mem_biUnion.mp hxU with ⟨i, -, hxi⟩; exact ⟨i, Or.inl hxi⟩
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩
      rw [← hBunion, Finset.mem_biUnion] at hxR
      rcases hxR with ⟨i, -, hxi⟩
      exact ⟨i, Or.inr hxi⟩
  · intro i
    dsimp only [P]
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint (hAB_disj i i), hBcard i]
    exact Nat.add_sub_of_le (hAle i)
  · intro i
    by_cases hle : t i ≤ (C i).ncard
    · have hBi_empty : B i = ∅ := Finset.card_eq_zero.mp <| by
        rw [hBcard i, hAcard i, Nat.min_eq_left hle, Nat.sub_self]
      have hdiff_empty : P i \ C i = ∅ := by
        ext x; simp only [P, hBi_empty, Finset.union_empty, Finset.mem_coe, Set.mem_sdiff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hxA ↦ Set.mem_toFinset.mp (hAsub i hxA)
      rw [hdiff_empty, Set.ncard_empty, Nat.min_eq_left hle, Nat.sub_self]
    · push Not at hle
      have hAi_eq : A i = (C i).toFinset := Finset.eq_of_subset_of_card_le (hAsub i) <| by
        rw [hAcard i, Nat.min_eq_right hle.le, Set.ncard_eq_toFinset_card' (C i)]
      have hdiff_eq : P i \ C i = (B i : Set V) := by
        ext x; simp only [P, Finset.mem_coe, Finset.mem_union, Set.mem_sdiff]
        exact ⟨fun ⟨h, hxC⟩ ↦ h.elim (fun hxA ↦ (hxC (Set.mem_toFinset.mp (hAsub i hxA))).elim) id,
          fun hxB ↦ ⟨Or.inr hxB, fun hxC ↦ Finset.disjoint_left.mp (hAB_disj i i)
            (hAi_eq.symm ▸ Set.mem_toFinset.mpr hxC) hxB⟩⟩
      rw [hdiff_eq, Set.ncard_coe_finset, hBcard i, hAcard i]
  · intro i
    by_cases hle : (C i).ncard ≤ t i
    · have hAi_eq : A i = (C i).toFinset := Finset.eq_of_subset_of_card_le (hAsub i) <| by
        rw [hAcard i, Nat.min_eq_right hle, Set.ncard_eq_toFinset_card' (C i)]
      have hdiff_empty : C i \ P i = ∅ := by
        ext x; simp only [P, Finset.mem_coe, Finset.mem_union, Set.mem_sdiff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hxC ↦ Or.inl (hAi_eq.symm ▸ Set.mem_toFinset.mpr hxC)
      rw [hdiff_empty, Set.ncard_empty, Nat.min_eq_right hle, Nat.sub_self]
    · push Not at hle
      have hBi_empty : B i = ∅ := Finset.card_eq_zero.mp <| by
        rw [hBcard i, hAcard i, Nat.min_eq_left hle.le, Nat.sub_self]
      have hdiff_eq : C i \ P i = (((C i).toFinset \ A i : Finset V) : Set V) := by
        ext x; simp [P, hBi_empty]
      rw [hdiff_eq, Set.ncard_coe_finset, Finset.card_sdiff_of_subset (hAsub i),
        ← Set.ncard_eq_toFinset_card' (C i), hAcard i]

/-- **Integer target rounding near nonnegative reals.** Given `x : Fin r → ℝ` with `0 ≤ x i` and
`∑ i, x i = n`, there exist natural targets `t : Fin r → ℕ` summing to `n` such that for every `i`,
`t i ∈ {⌊x i⌋₊, ⌈x i⌉₊}` and `|(t i : ℝ) - x i| < 1` (hence `t i = m` whenever `x i = (m : ℝ)`). -/
theorem exists_nat_targets_near_reals {r n : ℕ} {x : Fin r → ℝ}
    (hx_nonneg : ∀ i : Fin r, 0 ≤ x i) (hx_sum : ∑ i : Fin r, x i = (n : ℝ)) :
    ∃ t : Fin r → ℕ, (∑ i : Fin r, t i = n) ∧
      (∀ i : Fin r, t i = ⌊x i⌋₊ ∨ t i = ⌈x i⌉₊) ∧
      (∀ i : Fin r, |(t i : ℝ) - x i| < 1) ∧
      (∀ (i : Fin r) (m : ℕ), x i = (m : ℝ) → t i = m) := by
  classical
  let f : Fin r → ℕ := fun i ↦ ⌊x i⌋₊
  have hf_le : ∀ i : Fin r, (f i : ℝ) ≤ x i := fun i ↦ Nat.floor_le (hx_nonneg i)
  have hlt_f : ∀ i : Fin r, x i < (f i : ℝ) + 1 := fun i ↦ Nat.lt_floor_add_one (x i)
  let S : Finset (Fin r) := Finset.univ.filter fun i ↦ (f i : ℝ) < x i
  have hsum_f_le : ∑ i : Fin r, f i ≤ n := by
    have hR : ((∑ i : Fin r, f i : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_sum, ← hx_sum]
      exact Finset.sum_le_sum fun i _ ↦ hf_le i
    exact Nat.cast_le.mp hR
  have hn_le : n - ∑ i : Fin r, f i ≤ S.card := by
    have hR : (n : ℝ) ≤ ((∑ i : Fin r, f i : ℕ) : ℝ) + (S.card : ℝ) := by
      have hsplit : ∑ i : Fin r, x i ≤
          ∑ i : Fin r, ((f i : ℝ) + if i ∈ S then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]; exact (hlt_f i).le
        · simp only [hi, ↓reduceIte, add_zero]
          have hnotlt : ¬ (f i : ℝ) < x i := by simpa [S] using hi
          linarith [hf_le i]
      have hcardS : (∑ i : Fin r, if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by simp [S]
      rw [Finset.sum_add_distrib, hcardS] at hsplit
      rw [Nat.cast_sum, ← hx_sum]
      exact hsplit
    have hnat : n ≤ ∑ i : Fin r, f i + S.card := by exact_mod_cast hR
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hn_le
  let t : Fin r → ℕ := fun i ↦ f i + if i ∈ T then 1 else 0
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have hsum_t : ∑ i : Fin r, t i = ∑ i : Fin r, f i + T.card := by
      simp [t, Finset.sum_add_distrib]
    rw [hsum_t, hTcard, Nat.add_sub_of_le hsum_f_le]
  · intro i
    by_cases hiT : i ∈ T
    · right
      have hiS : (f i : ℝ) < x i := (Finset.mem_filter.mp (hTS hiT)).2
      have hceil_le : ⌈x i⌉₊ ≤ f i + 1 := Nat.ceil_le.mpr (by push_cast; exact (hlt_f i).le)
      have hlt_ceil : f i < ⌈x i⌉₊ := Nat.lt_ceil.mpr hiS
      have hceil_eq : ⌈x i⌉₊ = f i + 1 := by omega
      simp [t, hiT, hceil_eq]
    · left
      simp [t, hiT, f]
  · intro i
    by_cases hiT : i ∈ T
    · have hiS : (f i : ℝ) < x i := (Finset.mem_filter.mp (hTS hiT)).2
      have ht_eq : (t i : ℝ) = (f i : ℝ) + 1 := by simp [t, hiT]
      rw [ht_eq, abs_lt]; constructor <;> linarith [hlt_f i]
    · have ht_eq : (t i : ℝ) = (f i : ℝ) := by simp [t, hiT]
      rw [ht_eq, abs_lt]; constructor <;> linarith [hf_le i, hlt_f i]
  · intro i m hxm
    have hfm : f i = m := by simp [f, hxm]
    have hiT : i ∉ T := fun h ↦ (by simp [S, hfm, hxm] : i ∉ S) (hTS h)
    simp [t, hfm, hiT]

/-- For a nonnegative real `y ≥ 0` and `k : ℕ`, if `|(k : ℝ) - y| < 1` then `k = ⌊y⌋₊` or
`k = ⌈y⌉₊`; in particular, if `y = (m : ℝ)` then `k = m`. -/
theorem eq_floor_or_ceil_of_abs_sub_lt_one {k : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (h : |(k : ℝ) - y| < 1) : k = ⌊y⌋₊ ∨ k = ⌈y⌉₊ := by
  rcases le_or_gt (k : ℝ) y with hle | hgt
  · left
    have hlt : y < (k : ℝ) + 1 := by linarith [(abs_lt.mp h).1]
    exact le_antisymm (Nat.le_floor hle)
      (Nat.lt_succ_iff.mp (Nat.floor_lt hy |>.mpr (by exact_mod_cast hlt)))
  · right
    have hgt' : (k : ℝ) - 1 < y := by linarith [(abs_lt.mp h).2]
    have hk_pos : 1 ≤ k := by
      rcases k with _ | k'
      · simp at hgt; linarith
      · omega
    have hle_ceil : k ≤ ⌈y⌉₊ := by
      have hlt_ceil : k - 1 < ⌈y⌉₊ := by
        rw [Nat.lt_ceil]
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk_pos]
        rwa [hcast]
      omega
    exact le_antisymm hle_ceil (Nat.ceil_le.mpr hgt.le)

end Partitions

/-! ### 4. Bowties and Bad Bowties -/

section Bowties

variable {V K : Type*} {G : SimpleGraph V}

/-- A *bowtie* `B = v₁v₂v₃v₄v₅` in `G` consists of five pairwise distinct vertices
`v₁, v₂, v₃, v₄, v₅` with edges `v₁v₂, v₁v₃, v₁v₄, v₁v₅, v₂v₃, v₄v₅`. -/
@[ext]
structure Bowtie (G : SimpleGraph V) where
  /-- The central vertex shared by both triangles of the bowtie. -/
  v₁ : V
  /-- First vertex of the first wing. -/
  v₂ : V
  /-- Second vertex of the first wing. -/
  v₃ : V
  /-- First vertex of the second wing. -/
  v₄ : V
  /-- Second vertex of the second wing. -/
  v₅ : V
  /-- Pairwise distinctness of the five bowtie vertices. -/
  nodup : [v₁, v₂, v₃, v₄, v₅].Nodup := by decide
  /-- Adjacency `v₁ ~ v₂`. -/
  adj₁₂ : G.Adj v₁ v₂
  /-- Adjacency `v₁ ~ v₃`. -/
  adj₁₃ : G.Adj v₁ v₃
  /-- Adjacency `v₁ ~ v₄`. -/
  adj₁₄ : G.Adj v₁ v₄
  /-- Adjacency `v₁ ~ v₅`. -/
  adj₁₅ : G.Adj v₁ v₅
  /-- Wing edge `v₂ ~ v₃`. -/
  adj₂₃ : G.Adj v₂ v₃
  /-- Wing edge `v₄ ~ v₅`. -/
  adj₄₅ : G.Adj v₄ v₅

/-- The 5-element vertex set `{v₁, v₂, v₃, v₄, v₅}` of a bowtie `B`. -/
def Bowtie.vertexSet (B : Bowtie G) : Set V :=
  {B.v₁, B.v₂, B.v₃, B.v₄, B.v₅}

theorem Bowtie.vertexSet_def (B : Bowtie G) :
    B.vertexSet = {B.v₁, B.v₂, B.v₃, B.v₄, B.v₅} :=
  rfl

@[simp, grind =]
theorem Bowtie.mem_vertexSet_iff {B : Bowtie G} {x : V} :
    x ∈ B.vertexSet ↔ x = B.v₁ ∨ x = B.v₂ ∨ x = B.v₃ ∨ x = B.v₄ ∨ x = B.v₅ := by
  simp [Bowtie.vertexSet]

/-- The vertex set of any bowtie is finite. -/
theorem Bowtie.finite_vertexSet (B : Bowtie G) : B.vertexSet.Finite := by
  rw [Bowtie.vertexSet_def]
  exact (((Set.finite_singleton B.v₅).insert B.v₄).insert B.v₃).insert B.v₂ |>.insert B.v₁

/-- Every bowtie has exactly `5` vertices. -/
@[simp]
theorem Bowtie.ncard_vertexSet (B : Bowtie G) : B.vertexSet.ncard = 5 := by
  classical
  have heq : B.vertexSet = (([B.v₁, B.v₂, B.v₃, B.v₄, B.v₅].toFinset : Finset V) : Set V) := by
    ext x; simp [Bowtie.vertexSet]
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup B.nodup]; rfl

/-- Swapping the two wings `(v₂, v₃)` and `(v₄, v₅)` of a bowtie `B` yields `v₁v₄v₅v₂v₃`. -/
def Bowtie.swapWings (B : Bowtie G) : Bowtie G where
  v₁ := B.v₁
  v₂ := B.v₄
  v₃ := B.v₅
  v₄ := B.v₂
  v₅ := B.v₃
  nodup := by
    have h := B.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at h ⊢
    tauto
  adj₁₂ := B.adj₁₄
  adj₁₃ := B.adj₁₅
  adj₁₄ := B.adj₁₂
  adj₁₅ := B.adj₁₃
  adj₂₃ := B.adj₄₅
  adj₄₅ := B.adj₂₃

theorem Bowtie.swapWings_def (B : Bowtie G) :
    B.swapWings.v₁ = B.v₁ ∧ B.swapWings.v₂ = B.v₄ ∧ B.swapWings.v₃ = B.v₅ ∧
      B.swapWings.v₄ = B.v₂ ∧ B.swapWings.v₅ = B.v₃ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp]
theorem Bowtie.swapWings_swapWings (B : Bowtie G) : B.swapWings.swapWings = B := by
  ext <;> rfl

/-- Swapping wings preserves `Bowtie.vertexSet`. -/
@[simp]
theorem Bowtie.swapWings_vertexSet (B : Bowtie G) :
    B.swapWings.vertexSet = B.vertexSet := by
  ext x; simp [Bowtie.swapWings]; tauto

/-- Indicator `𝟏_k(uv) ∈ {0, 1}` of whether edge `uv` has color `k` under `χ`. -/
noncomputable def colorInd (χ : G.EdgeLabeling K) (k : K) (u v : V) (h : G.Adj u v) : ℤ := by
  classical
  exact if χ.get u v h = k then 1 else 0

theorem colorInd_def [DecidableEq K] (χ : G.EdgeLabeling K) (k : K) (u v : V) (h : G.Adj u v) :
    colorInd χ k u v h = if χ.get u v h = k then 1 else 0 := by
  unfold colorInd; congr

@[simp]
theorem colorInd_eq_one_of_eq {χ : G.EdgeLabeling K} {k : K} {u v : V} {h : G.Adj u v}
    (hk : χ.get u v h = k) : colorInd χ k u v h = 1 := by
  unfold colorInd; simp [hk]

@[simp]
theorem colorInd_eq_zero_of_ne {χ : G.EdgeLabeling K} {k : K} {u v : V} {h : G.Adj u v}
    (hk : χ.get u v h ≠ k) : colorInd χ k u v h = 0 := by
  unfold colorInd; simp [hk]

/-- Symmetry `𝟏_k(vu) = 𝟏_k(uv)`. -/
theorem colorInd_symm (χ : G.EdgeLabeling K) (k : K) (u v : V) (h : G.Adj u v) :
    colorInd χ k v u h.symm = colorInd χ k u v h := by
  unfold colorInd; rw [χ.get_comm]

/-- `colorInd` takes values in `[0, 1]`. -/
theorem colorInd_bounds (χ : G.EdgeLabeling K) (k : K) (u v : V) (h : G.Adj u v) :
    0 ≤ colorInd χ k u v h ∧ colorInd χ k u v h ≤ 1 := by
  unfold colorInd; split_ifs <;> omega

/-- The signed color-counting function
`f(B, k) = 𝟏_k(v₁v₂) + 𝟏_k(v₁v₃) + 𝟏_k(v₄v₅) - 𝟏_k(v₁v₄) - 𝟏_k(v₁v₅) - 𝟏_k(v₂v₃)`
associated to a bowtie `B = v₁v₂v₃v₄v₅` and color `k`. -/
noncomputable def Bowtie.colorCount (B : Bowtie G) (χ : G.EdgeLabeling K) (k : K) : ℤ :=
  colorInd χ k B.v₁ B.v₂ B.adj₁₂ + colorInd χ k B.v₁ B.v₃ B.adj₁₃ +
    colorInd χ k B.v₄ B.v₅ B.adj₄₅ -
    colorInd χ k B.v₁ B.v₄ B.adj₁₄ - colorInd χ k B.v₁ B.v₅ B.adj₁₅ -
    colorInd χ k B.v₂ B.v₃ B.adj₂₃

theorem Bowtie.colorCount_def (B : Bowtie G) (χ : G.EdgeLabeling K) (k : K) :
    B.colorCount χ k =
      colorInd χ k B.v₁ B.v₂ B.adj₁₂ + colorInd χ k B.v₁ B.v₃ B.adj₁₃ +
        colorInd χ k B.v₄ B.v₅ B.adj₄₅ -
        colorInd χ k B.v₁ B.v₄ B.adj₁₄ - colorInd χ k B.v₁ B.v₅ B.adj₁₅ -
        colorInd χ k B.v₂ B.v₃ B.adj₂₃ :=
  rfl

/-- Swapping the wings of `B` negates `B.colorCount χ k`. -/
@[simp]
theorem Bowtie.colorCount_swapWings (B : Bowtie G) (χ : G.EdgeLabeling K) (k : K) :
    B.swapWings.colorCount χ k = - B.colorCount χ k := by
  simp only [Bowtie.colorCount, Bowtie.swapWings]; ring

/-- A bowtie `B` is *`k`-bad* under `χ` if `f(B, k) ≠ 0`. -/
def Bowtie.IsColorBad (B : Bowtie G) (χ : G.EdgeLabeling K) (k : K) : Prop :=
  B.colorCount χ k ≠ 0

theorem Bowtie.isColorBad_def (B : Bowtie G) (χ : G.EdgeLabeling K) (k : K) :
    B.IsColorBad χ k ↔ B.colorCount χ k ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem Bowtie.isColorBad_iff {B : Bowtie G} {χ : G.EdgeLabeling K} {k : K} :
    B.IsColorBad χ k ↔ B.colorCount χ k ≠ 0 :=
  Iff.rfl

/-- Swapping wings preserves `k`-badness. -/
theorem Bowtie.isColorBad_swapWings_iff {B : Bowtie G} {χ : G.EdgeLabeling K} {k : K} :
    B.swapWings.IsColorBad χ k ↔ B.IsColorBad χ k := by
  simp [Bowtie.IsColorBad]

/-- Every `k`-bad bowtie has positive `colorCount` either directly or after `swapWings` while
preserving `vertexSet`. -/
theorem Bowtie.exists_pos_colorCount_of_isColorBad {B : Bowtie G} {χ : G.EdgeLabeling K} {k : K}
    (h : B.IsColorBad χ k) :
    ∃ B' : Bowtie G, B'.vertexSet = B.vertexSet ∧ 1 ≤ B'.colorCount χ k := by
  rcases lt_trichotomy (B.colorCount χ k) 0 with hlt | heq | hgt
  · exact ⟨B.swapWings, B.swapWings_vertexSet, by rw [B.colorCount_swapWings]; omega⟩
  · exact (h heq).elim
  · exact ⟨B, rfl, by omega⟩

/-- A bowtie `B` is *bad* under `χ` if it is `k`-bad for at least one color `k`. -/
def Bowtie.IsBad (B : Bowtie G) (χ : G.EdgeLabeling K) : Prop :=
  ∃ k : K, B.IsColorBad χ k

theorem Bowtie.isBad_def (B : Bowtie G) (χ : G.EdgeLabeling K) :
    B.IsBad χ ↔ ∃ k : K, B.IsColorBad χ k :=
  Iff.rfl

@[simp, grind =]
theorem Bowtie.isBad_iff {B : Bowtie G} {χ : G.EdgeLabeling K} :
    B.IsBad χ ↔ ∃ k : K, B.colorCount χ k ≠ 0 :=
  Iff.rfl

/-- Swapping wings preserves badness. -/
theorem Bowtie.isBad_swapWings_iff {B : Bowtie G} {χ : G.EdgeLabeling K} :
    B.swapWings.IsBad χ ↔ B.IsBad χ := by
  simp [Bowtie.IsBad]

end Bowties

/-! ### 5. Colored Neighborhoods and Local Vertex Structural Types -/

section LocalTypes

variable {V W K : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- Pullback of an edge coloring `χ` of `G` to the induced graph `G.induce U`. -/
def inducedColoring (χ : G.EdgeLabeling K) (U : Set V) : (G.induce U).EdgeLabeling K :=
  χ.pullback (SimpleGraph.Embedding.induce U).toHom

theorem inducedColoring_def (χ : G.EdgeLabeling K) (U : Set V) :
    inducedColoring χ U = χ.pullback (SimpleGraph.Embedding.induce U).toHom :=
  rfl

@[simp, grind =]
theorem inducedColoring_get (χ : G.EdgeLabeling K) (U : Set V) (u v : U)
    (h : (G.induce U).Adj u v) :
    (inducedColoring χ U).get u v h = χ.get u.1 v.1 h :=
  rfl

/-- The set `L(v)` of colors appearing on edges incident to `v` in `G'`. -/
def incidentColors (χ' : G'.EdgeLabeling K) (v : W) : Set K :=
  {k : K | ∃ (u : W) (h : G'.Adj v u), χ'.get v u h = k}

theorem incidentColors_def (χ' : G'.EdgeLabeling K) (v : W) :
    incidentColors χ' v = {k : K | ∃ (u : W) (h : G'.Adj v u), χ'.get v u h = k} :=
  rfl

@[simp, grind =]
theorem mem_incidentColors_iff {χ' : G'.EdgeLabeling K} {v : W} {k : K} :
    k ∈ incidentColors χ' v ↔ ∃ (u : W) (h : G'.Adj v u), χ'.get v u h = k :=
  Iff.rfl

/-- Symmetric incidence characterization of `L(v)` using `G'.Adj u v`. -/
theorem mem_incidentColors_iff_symm {χ' : G'.EdgeLabeling K} {v : W} {k : K} :
    k ∈ incidentColors χ' v ↔ ∃ (u : W) (h : G'.Adj u v), χ'.get u v h = k :=
  ⟨fun ⟨u, h, hk⟩ ↦ ⟨u, h.symm, (χ'.get_comm v u h.symm).trans hk⟩,
   fun ⟨u, h, hk⟩ ↦ ⟨u, h.symm, (χ'.get_comm u v h.symm).trans hk⟩⟩

/-- The `k`-colored neighborhood `N^k(v)` of `v` in `G'`. -/
def colorNeighbors (χ' : G'.EdgeLabeling K) (k : K) (v : W) : Set W :=
  {u : W | ∃ h : G'.Adj v u, χ'.get v u h = k}

theorem colorNeighbors_def (χ' : G'.EdgeLabeling K) (k : K) (v : W) :
    colorNeighbors χ' k v = {u : W | ∃ h : G'.Adj v u, χ'.get v u h = k} :=
  rfl

@[simp, grind =]
theorem mem_colorNeighbors_iff {χ' : G'.EdgeLabeling K} {k : K} {v u : W} :
    u ∈ colorNeighbors χ' k v ↔ ∃ h : G'.Adj v u, χ'.get v u h = k :=
  Iff.rfl

/-- Symmetric membership characterization of `N^k(v)` using `G'.Adj u v`. -/
theorem mem_colorNeighbors_iff_symm {χ' : G'.EdgeLabeling K} {k : K} {v u : W} :
    u ∈ colorNeighbors χ' k v ↔ ∃ h : G'.Adj u v, χ'.get u v h = k :=
  ⟨fun ⟨h, hk⟩ ↦ ⟨h.symm, (χ'.get_comm v u h.symm).trans hk⟩,
   fun ⟨h, hk⟩ ↦ ⟨h.symm, (χ'.get_comm u v h.symm).trans hk⟩⟩

/-- `N^k(v)` is non-empty if and only if `k ∈ L(v)`. -/
theorem nonempty_colorNeighbors_iff {χ' : G'.EdgeLabeling K} {k : K} {v : W} :
    (colorNeighbors χ' k v).Nonempty ↔ k ∈ incidentColors χ' v :=
  Iff.rfl

/-- Every `k`-neighbor of `v` belongs to `G'.neighborSet v`. -/
theorem colorNeighbors_subset_neighborSet (χ' : G'.EdgeLabeling K) (k : K) (v : W) :
    colorNeighbors χ' k v ⊆ G'.neighborSet v :=
  fun _ ⟨h, _⟩ ↦ h

/-- The non-`k` neighborhood `N^{≠ k}(v)` of `v` in `G'`. -/
def nonColorNeighbors (χ' : G'.EdgeLabeling K) (k : K) (v : W) : Set W :=
  {u : W | ∃ h : G'.Adj v u, χ'.get v u h ≠ k}

theorem nonColorNeighbors_def (χ' : G'.EdgeLabeling K) (k : K) (v : W) :
    nonColorNeighbors χ' k v = {u : W | ∃ h : G'.Adj v u, χ'.get v u h ≠ k} :=
  rfl

@[simp, grind =]
theorem mem_nonColorNeighbors_iff {χ' : G'.EdgeLabeling K} {k : K} {v u : W} :
    u ∈ nonColorNeighbors χ' k v ↔ ∃ h : G'.Adj v u, χ'.get v u h ≠ k :=
  Iff.rfl

/-- `N^k(v)` and `N^{≠ k}(v)` partition `G'.neighborSet v`. -/
theorem colorNeighbors_union_nonColorNeighbors (χ' : G'.EdgeLabeling K) (k : K) (v : W) :
    colorNeighbors χ' k v ∪ nonColorNeighbors χ' k v = G'.neighborSet v := by
  ext u
  simp only [Set.mem_union, mem_colorNeighbors_iff, mem_nonColorNeighbors_iff,
    SimpleGraph.mem_neighborSet]
  exact ⟨fun h ↦ h.elim Exists.fst Exists.fst,
    fun h ↦ (eq_or_ne (χ'.get v u h) k).elim (fun hk ↦ Or.inl ⟨h, hk⟩) (fun hk ↦ Or.inr ⟨h, hk⟩)⟩

/-- `N^k(v)` and `N^{≠ k}(v)` are disjoint. -/
theorem disjoint_colorNeighbors_nonColorNeighbors (χ' : G'.EdgeLabeling K) (k : K) (v : W) :
    Disjoint (colorNeighbors χ' k v) (nonColorNeighbors χ' k v) :=
  Set.disjoint_left.mpr fun _ ⟨_, hk⟩ ⟨_, hnk⟩ ↦ hnk hk

/-- Vertex class `A(j, k, ℓ)` in `G'`: vertices `v` with `L(v) = {j, k}`, independent `N^j(v)`
and `N^k(v)`, and all edges in `G'[N^j(v) ∪ N^k(v)]` colored `ℓ`. -/
def typeA (χ' : G'.EdgeLabeling K) (j k ℓ : K) : Set W :=
  {v : W | incidentColors χ' v = {j, k} ∧
    G'.IsIndepSet (colorNeighbors χ' j v) ∧
    G'.IsIndepSet (colorNeighbors χ' k v) ∧
    ∀ ⦃u w : W⦄, u ∈ colorNeighbors χ' j v ∪ colorNeighbors χ' k v →
      w ∈ colorNeighbors χ' j v ∪ colorNeighbors χ' k v →
      ∀ h : G'.Adj u w, χ'.get u w h = ℓ}

theorem typeA_def (χ' : G'.EdgeLabeling K) (j k ℓ : K) :
    typeA χ' j k ℓ = {v : W | incidentColors χ' v = {j, k} ∧
      G'.IsIndepSet (colorNeighbors χ' j v) ∧
      G'.IsIndepSet (colorNeighbors χ' k v) ∧
      ∀ ⦃u w : W⦄, u ∈ colorNeighbors χ' j v ∪ colorNeighbors χ' k v →
        w ∈ colorNeighbors χ' j v ∪ colorNeighbors χ' k v →
        ∀ h : G'.Adj u w, χ'.get u w h = ℓ} :=
  rfl

@[simp, grind =]
theorem mem_typeA_iff {χ' : G'.EdgeLabeling K} {j k ℓ : K} {v : W} :
    v ∈ typeA χ' j k ℓ ↔ incidentColors χ' v = {j, k} ∧
      G'.IsIndepSet (colorNeighbors χ' j v) ∧
      G'.IsIndepSet (colorNeighbors χ' k v) ∧
      ∀ ⦃u w : W⦄, u ∈ colorNeighbors χ' j v ∪ colorNeighbors χ' k v →
        w ∈ colorNeighbors χ' j v ∪ colorNeighbors χ' k v →
        ∀ h : G'.Adj u w, χ'.get u w h = ℓ :=
  Iff.rfl

/-- Symmetry `A(j, k, ℓ) = A(k, j, ℓ)`. -/
theorem typeA_comm (χ' : G'.EdgeLabeling K) (j k ℓ : K) :
    typeA χ' j k ℓ = typeA χ' k j ℓ := by
  ext v
  simp only [mem_typeA_iff, Set.pair_comm j k, Set.union_comm (colorNeighbors χ' j v)]
  tauto

/-- Vertex class `B(k, ℓ)` in `G'`: vertices `v` with `L(v) = {k}` and all edges in `G'[N^k(v)]`
colored `ℓ`. -/
def typeB (χ' : G'.EdgeLabeling K) (k ℓ : K) : Set W :=
  {v : W | incidentColors χ' v = {k} ∧
    ∀ ⦃u w : W⦄, u ∈ colorNeighbors χ' k v → w ∈ colorNeighbors χ' k v →
      ∀ h : G'.Adj u w, χ'.get u w h = ℓ}

theorem typeB_def (χ' : G'.EdgeLabeling K) (k ℓ : K) :
    typeB χ' k ℓ = {v : W | incidentColors χ' v = {k} ∧
      ∀ ⦃u w : W⦄, u ∈ colorNeighbors χ' k v → w ∈ colorNeighbors χ' k v →
        ∀ h : G'.Adj u w, χ'.get u w h = ℓ} :=
  rfl

@[simp, grind =]
theorem mem_typeB_iff {χ' : G'.EdgeLabeling K} {k ℓ : K} {v : W} :
    v ∈ typeB χ' k ℓ ↔ incidentColors χ' v = {k} ∧
      ∀ ⦃u w : W⦄, u ∈ colorNeighbors χ' k v → w ∈ colorNeighbors χ' k v →
        ∀ h : G'.Adj u w, χ'.get u w h = ℓ :=
  Iff.rfl

/-- Vertex class `C(k)` in `G'`: vertices `v` such that all edges in `G'[N^k(v)]` have color `k`,
`N^{≠ k}(v)` is independent in `G'`, and for each `ℓ ∈ L(v) \ {k}` every edge between `N^k(v)` and
`N^ℓ(v)` has color `ℓ`. -/
def typeC (χ' : G'.EdgeLabeling K) (k : K) : Set W :=
  {v : W | (∀ ⦃u₁ u₂ : W⦄, u₁ ∈ colorNeighbors χ' k v → u₂ ∈ colorNeighbors χ' k v →
      ∀ h : G'.Adj u₁ u₂, χ'.get u₁ u₂ h = k) ∧
    G'.IsIndepSet (nonColorNeighbors χ' k v) ∧
    ∀ ℓ ∈ incidentColors χ' v \ {k}, ∀ ⦃u w : W⦄,
      u ∈ colorNeighbors χ' k v → w ∈ colorNeighbors χ' ℓ v →
      ∀ h : G'.Adj u w, χ'.get u w h = ℓ}

theorem typeC_def (χ' : G'.EdgeLabeling K) (k : K) :
    typeC χ' k = {v : W | (∀ ⦃u₁ u₂ : W⦄, u₁ ∈ colorNeighbors χ' k v →
        u₂ ∈ colorNeighbors χ' k v → ∀ h : G'.Adj u₁ u₂, χ'.get u₁ u₂ h = k) ∧
      G'.IsIndepSet (nonColorNeighbors χ' k v) ∧
      ∀ ℓ ∈ incidentColors χ' v \ {k}, ∀ ⦃u w : W⦄,
        u ∈ colorNeighbors χ' k v → w ∈ colorNeighbors χ' ℓ v →
        ∀ h : G'.Adj u w, χ'.get u w h = ℓ} :=
  rfl

@[simp, grind =]
theorem mem_typeC_iff {χ' : G'.EdgeLabeling K} {k : K} {v : W} :
    v ∈ typeC χ' k ↔
      (∀ ⦃u₁ u₂ : W⦄, u₁ ∈ colorNeighbors χ' k v → u₂ ∈ colorNeighbors χ' k v →
        ∀ h : G'.Adj u₁ u₂, χ'.get u₁ u₂ h = k) ∧
      G'.IsIndepSet (nonColorNeighbors χ' k v) ∧
      ∀ ℓ ∈ incidentColors χ' v \ {k}, ∀ ⦃u w : W⦄,
        u ∈ colorNeighbors χ' k v → w ∈ colorNeighbors χ' ℓ v →
        ∀ h : G'.Adj u w, χ'.get u w h = ℓ :=
  Iff.rfl

end LocalTypes

/-! ### 6. Structural Stability Predicates and Concluding Conjecture -/

section StabilityAndConjecture

/-- **Dominant-color structural stability.** An `r`-colored graph `(G, χ)` satisfies dominant-color
stability at matching threshold `s` if `V` admits an `r`-partition `P` and a dominant color `k`
with `| |P_k| - (r+1)n/(2r) | < 1`, `| |P_i| - n/(2r) | < 1` for `i ≠ k`, `G[P_k]` `(s, k)`-nearly
monochromatic, `G[P_i, P_k]` `(s, i)`-nearly monochromatic for `i ≠ k`, and
`G[⋃_{i ≠ k} P_i]` `s`-nearly empty. -/
def HasDominantColorStability {V : Type*} [Fintype V] {r : ℕ}
    (G : SimpleGraph V) (χ : G.EdgeLabeling (Fin r)) (s : ℕ) : Prop :=
  ∃ (k : Fin r) (P : Fin r → Set V),
    IsIndexedPartition P ∧
    |((P k).ncard : ℝ) - ((r : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (r : ℝ))| < 1 ∧
    (∀ i : Fin r, i ≠ k → |((P i).ncard : ℝ) - (Fintype.card V : ℝ) / (2 * (r : ℝ))| < 1) ∧
    IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
    (∀ i : Fin r, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
    IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin r) (_ : i ≠ k), P i)) s

theorem hasDominantColorStability_def {V : Type*} [Fintype V] {r : ℕ}
    (G : SimpleGraph V) (χ : G.EdgeLabeling (Fin r)) (s : ℕ) :
    HasDominantColorStability G χ s ↔
      ∃ (k : Fin r) (P : Fin r → Set V),
        IsIndexedPartition P ∧
        |((P k).ncard : ℝ) - ((r : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (r : ℝ))| < 1 ∧
        (∀ i : Fin r, i ≠ k → |((P i).ncard : ℝ) - (Fintype.card V : ℝ) / (2 * (r : ℝ))| < 1) ∧
        IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
        (∀ i : Fin r, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
        IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin r) (_ : i ≠ k), P i)) s :=
  Iff.rfl

@[simp, grind =]
theorem hasDominantColorStability_iff {V : Type*} [Fintype V] {r : ℕ}
    {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin r)} {s : ℕ} :
    HasDominantColorStability G χ s ↔
      ∃ (k : Fin r) (P : Fin r → Set V),
        IsIndexedPartition P ∧
        |((P k).ncard : ℝ) - ((r : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (r : ℝ))| < 1 ∧
        (∀ i : Fin r, i ≠ k → |((P i).ncard : ℝ) - (Fintype.card V : ℝ) / (2 * (r : ℝ))| < 1) ∧
        IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
        (∀ i : Fin r, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
        IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin r) (_ : i ≠ k), P i)) s :=
  Iff.rfl

/-- **Symmetric tripartite structural stability.** A `3`-colored graph `(G, χ)` satisfies symmetric
tripartite stability at matching threshold `s` if `V` admits a `3`-partition `P` with
`| |P_i| - n/3 | < 1` for each `i`, `G[P_i]` `s`-nearly empty, and `G[P_i, P_j]`
`(s, k)`-nearly monochromatic for all pairwise distinct `i, j, k ∈ Fin 3`. -/
def HasSymmetricTripartiteStability {V : Type*} [Fintype V]
    (G : SimpleGraph V) (χ : G.EdgeLabeling (Fin 3)) (s : ℕ) : Prop :=
  ∃ P : Fin 3 → Set V,
    IsIndexedPartition P ∧
    (∀ i : Fin 3, |((P i).ncard : ℝ) - (Fintype.card V : ℝ) / 3| < 1) ∧
    (∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (P i)) s) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P j)) s k)

theorem hasSymmetricTripartiteStability_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (χ : G.EdgeLabeling (Fin 3)) (s : ℕ) :
    HasSymmetricTripartiteStability G χ s ↔
      ∃ P : Fin 3 → Set V,
        IsIndexedPartition P ∧
        (∀ i : Fin 3, |((P i).ncard : ℝ) - (Fintype.card V : ℝ) / 3| < 1) ∧
        (∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (P i)) s) ∧
        (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P j)) s k) :=
  Iff.rfl

@[simp, grind =]
theorem hasSymmetricTripartiteStability_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin 3)} {s : ℕ} :
    HasSymmetricTripartiteStability G χ s ↔
      ∃ P : Fin 3 → Set V,
        IsIndexedPartition P ∧
        (∀ i : Fin 3, |((P i).ncard : ℝ) - (Fintype.card V : ℝ) / 3| < 1) ∧
        (∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (P i)) s) ∧
        (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P j)) s k) :=
  Iff.rfl

/-- An `r`-colored graph `(G, χ)` structurally resembles one of the extremal balanced constructions
at threshold `s` if it satisfies dominant-color stability or (when `r = 3`) symmetric tripartite
stability. -/
def ResemblesExtremalConstruction {V : Type*} [Fintype V] {r : ℕ}
    (G : SimpleGraph V) (χ : G.EdgeLabeling (Fin r)) (s : ℕ) : Prop :=
  HasDominantColorStability G χ s ∨
    ∃ h : r = 3, HasSymmetricTripartiteStability G (χ.compRight (Fin.cast h)) s

theorem resemblesExtremalConstruction_def {V : Type*} [Fintype V] {r : ℕ}
    (G : SimpleGraph V) (χ : G.EdgeLabeling (Fin r)) (s : ℕ) :
    ResemblesExtremalConstruction G χ s ↔
      HasDominantColorStability G χ s ∨
        ∃ h : r = 3, HasSymmetricTripartiteStability G (χ.compRight (Fin.cast h)) s :=
  Iff.rfl

@[simp, grind =]
theorem resemblesExtremalConstruction_iff {V : Type*} [Fintype V] {r : ℕ}
    {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin r)} {s : ℕ} :
    ResemblesExtremalConstruction G χ s ↔
      HasDominantColorStability G χ s ∨
        ∃ h : r = 3, HasSymmetricTripartiteStability G (χ.compRight (Fin.cast h)) s :=
  Iff.rfl

/-- **Local-resilience stability conjecture** (Chen–Rong–Xu, arXiv:2507.17739v2): for every
`r ≥ 2`, there exist constants `C > 0` and `K > 0` such that if an `n`-vertex `r`-edge-colored
graph `(G, χ)` has a Hamilton cycle in `G \ U` for every `U ⊆ V(G)` with `|U| ≤ C m` and every
Hamilton cycle of `G` has color-bias `< m`, then `(G, χ)` structurally resembles one of the
extremal constructions at matching threshold `K m`. -/
def LocalResilienceStabilityConjecture : Prop :=
  ∀ (r : ℕ) [NeZero r], 2 ≤ r →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (χ : G.EdgeLabeling (Fin r)) (m : ℕ), 1 ≤ m →
        (∀ U : Set (Fin n), (U.ncard : ℝ) ≤ C * (m : ℝ) →
          ∃ H : (G.induce Uᶜ).Subgraph, IsHamiltonCycle (G.induce Uᶜ) H) →
        (∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) →
        ResemblesExtremalConstruction G χ (K * m)

theorem localResilienceStabilityConjecture_def :
    LocalResilienceStabilityConjecture ↔
      ∀ (r : ℕ) [NeZero r], 2 ≤ r →
        ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 0 < K ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (χ : G.EdgeLabeling (Fin r)) (m : ℕ), 1 ≤ m →
            (∀ U : Set (Fin n), (U.ncard : ℝ) ≤ C * (m : ℝ) →
              ∃ H : (G.induce Uᶜ).Subgraph, IsHamiltonCycle (G.induce Uᶜ) H) →
            (∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) →
            ResemblesExtremalConstruction G χ (K * m) :=
  Iff.rfl

@[simp, grind =]
theorem localResilienceStabilityConjecture_iff :
    LocalResilienceStabilityConjecture ↔
      ∀ (r : ℕ) [NeZero r], 2 ≤ r →
        ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 0 < K ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (χ : G.EdgeLabeling (Fin r)) (m : ℕ), 1 ≤ m →
            (∀ U : Set (Fin n), (U.ncard : ℝ) ≤ C * (m : ℝ) →
              ∃ H : (G.induce Uᶜ).Subgraph, IsHamiltonCycle (G.induce Uᶜ) H) →
            (∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) →
            ResemblesExtremalConstruction G χ (K * m) :=
  Iff.rfl

end StabilityAndConjecture

end Papers.arxiv_2507_17739
