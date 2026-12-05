module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco D'Elia, Irene Finocchi, Maurizio
   Patrignani, "Engineering Algorithms for $\ell$-Isolated Maximal Clique Enumeration",
   arXiv:2511.03525, https://arxiv.org/abs/2511.03525. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preliminaries for $\ell$-Isolated Maximal Clique Enumeration

This module formalizes the foundational definitions and basic properties from Section 2
(`sec:preliminaries`, `ss:l-isolation`) and Section 3 (`sec:enumeration`) of
M. D'Elia, I. Finocchi, and M. Patrignani, *Engineering Algorithms for $\ell$-Isolated Maximal
Clique Enumeration* (`arXiv:2511.03525`).

## Main definitions

* `Papers.arxiv_2511_03525.externalDegreeAt`: external degree $\delta_e(v, I)$ of a vertex
  $v$ with respect to a vertex subset $I$.
* `Papers.arxiv_2511_03525.externalDegree`: external degree $\delta_e(I)$ of a vertex subset
  $I$, defined via `SimpleGraph.CoreOps.edgeBoundaryFinset`.
* `Papers.arxiv_2511_03525.externalDegreeNeglecting`: external degree $\delta_e(I, L)$ of $I$
  neglecting $L$.
* `Papers.arxiv_2511_03525.IsLIsolated`, `Papers.arxiv_2511_03525.IsMaxLIsolated`,
  `Papers.arxiv_2511_03525.IsMaximalClique`,
  `Papers.arxiv_2511_03525.IsLIsolatedMaximalClique`: $\ell$-isolation and $\ell$-isolated
  maximal cliques.
* `Papers.arxiv_2511_03525.inducedCliqueNum`, `Papers.arxiv_2511_03525.sizeBound`,
  `Papers.arxiv_2511_03525.degreeBound`, `Papers.arxiv_2511_03525.softcore`,
  `Papers.arxiv_2511_03525.softcoreBound`, `Papers.arxiv_2511_03525.degeneracyBound`:
  the induced clique number $\omega(G[P])$ and its four upper bounds $|P|$, $\Delta(G[P]) + 1$,
  $\tau(G[P])$, and $\kappa(G[P]) + 1$.

## Main results

* `Papers.arxiv_2511_03525.externalDegree_eq_sum`:
  $\delta_e(I) = \sum_{v \in I} \delta_e(v, I)$.
* `Papers.arxiv_2511_03525.externalDegreeNeglecting_eq_card_edges`: edge-set characterization
  of $\delta_e(I, L)$.
* `Papers.arxiv_2511_03525.IsLIsolated.mono`: monotonicity of $\ell$-isolation in $\ell$.
* `Papers.arxiv_2511_03525.isLIsolatedMaximalClique_iff_isMaximalClique_of_card_le`:
  saturation of $\ell$-isolated maximal cliques for $\ell \ge |V|$.
* `Papers.arxiv_2511_03525.le_softcore_iff`: exact downward-closed characterization of
  $\tau(H)$.
-/

public section

open Finset

namespace Papers.arxiv_2511_03525

section ExternalDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The external degree $\delta_e(v, I)$ of a vertex `v` with respect to a vertex subset `I`:
the number of neighbors of `v` in `G` lying outside `I`. -/
def externalDegreeAt (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (I : Finset V) : ℕ :=
  #(G.neighborFinset v \ I)

/-- Characterization of `externalDegreeAt G v I` as the number of neighbors of `v` not in `I`. -/
theorem externalDegreeAt_eq_card_sdiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (I : Finset V) :
    externalDegreeAt G v I = #(G.neighborFinset v \ I) := by
  rfl

/-- Characterization of `externalDegreeAt G v I` as the number of edges incident to `v` whose
other endpoint lies outside `I` (`main.tex:187`). -/
theorem externalDegreeAt_eq_card_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (I : Finset V) :
    externalDegreeAt G v I =
      #(G.edgeFinset.filter fun e ↦ v ∈ e ∧ ∃ u ∉ I, u ∈ e ∧ u ≠ v) := by
  rw [externalDegreeAt]
  refine Finset.card_bij (fun u _ ↦ s(u, v)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hu.1.symm, Sym2.mem_mk_right u v, u, hu.2, Sym2.mem_mk_left u v,
      (G.ne_of_adj hu.1).symm⟩
  · intro u₁ hu₁ u₂ _ hEq
    have hmem : u₁ ∈ s(u₂, v) := hEq ▸ Sym2.mem_mk_left u₁ v
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · exact h1
    · simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu₁
      exact (G.loopless.irrefl v (h2 ▸ hu₁.1)).elim
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.mem_iff] at he
      rcases he with ⟨hadj, hvx | hvy, u, huI, hux | huy, huv⟩
      · exact (huv (hux.trans hvx.symm)).elim
      · refine ⟨y, Finset.mem_sdiff.mpr
          ⟨(SimpleGraph.mem_neighborFinset G v y).mpr (hvx ▸ hadj), huy ▸ huI⟩, ?_⟩
        rw [hvx, Sym2.eq_swap]
      · refine ⟨x, Finset.mem_sdiff.mpr
          ⟨(SimpleGraph.mem_neighborFinset G v x).mpr (hvy ▸ hadj.symm), hux ▸ huI⟩, ?_⟩
        rw [hvy]
      · exact (huv (huy.trans hvy.symm)).elim

/-- The external degree $\delta_e(I)$ of a vertex subset `I` in `G`: the number of edges of `G`
with one endpoint in `I` and the other in `V \ I` (`main.tex:188-192`), defined via
`SimpleGraph.CoreOps.edgeBoundaryFinset`. -/
def externalDegree (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : ℕ :=
  #(SimpleGraph.CoreOps.edgeBoundaryFinset G I)

/-- External degree of `I` equals the cardinality of its edge boundary finset. -/
theorem externalDegree_eq_card_edgeBoundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) :
    externalDegree G I = #(SimpleGraph.CoreOps.edgeBoundaryFinset G I) := by
  rfl

/-- Sum formula for the external degree of `I`:
$\delta_e(I) = \sum_{v \in I} \delta_e(v, I)$ (`main.tex:191`). -/
theorem externalDegree_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    externalDegree G I = ∑ v ∈ I, externalDegreeAt G v I := by
  exact SimpleGraph.CoreOps.card_edgeBoundaryFinset_eq_sum G I

/-- The empty vertex set has external degree `0`. -/
@[simp]
theorem externalDegree_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    externalDegree G ∅ = 0 := by
  simp [externalDegree]

/-- The full vertex set has external degree `0`. -/
@[simp]
theorem externalDegree_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    externalDegree G Finset.univ = 0 := by
  simp [externalDegree]

/-- Upper bound on the external degree of a vertex subset `I` in terms of `|I|` and `|V|`. -/
theorem externalDegree_le_mul_card_sub (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    externalDegree G I ≤ I.card * (Fintype.card V - I.card) := by
  rw [externalDegree_eq_sum]
  calc ∑ v ∈ I, externalDegreeAt G v I
      ≤ ∑ _v ∈ I, (Fintype.card V - I.card) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [externalDegreeAt]
        have hsub : G.neighborFinset v \ I ⊆ Finset.univ \ I :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
        calc #(G.neighborFinset v \ I)
            ≤ #(Finset.univ \ I) := Finset.card_le_card hsub
          _ = Fintype.card V - I.card := by
            simp [Finset.card_sdiff]
    _ = I.card * (Fintype.card V - I.card) := by simp

/-- The external degree $\delta_e(I, L)$ of `I` neglecting `L`: the sum over `v ∈ I` of the
number of neighbors of `v` in `V \ (I ∪ L)` (`main.tex:193`). This equals the exact number of
edges with one endpoint in `I` and the other in `V \ (I ∪ L)`. -/
def externalDegreeNeglecting (G : SimpleGraph V) [DecidableRel G.Adj]
    (I L : Finset V) : ℕ :=
  ∑ v ∈ I, #(G.neighborFinset v \ (I ∪ L))

/-- Sum expansion of `externalDegreeNeglecting G I L`. -/
theorem externalDegreeNeglecting_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (I L : Finset V) :
    externalDegreeNeglecting G I L = ∑ v ∈ I, #(G.neighborFinset v \ (I ∪ L)) := by
  rfl

/-- Neglecting the empty set recovers the ordinary external degree $\delta_e(I)$. -/
@[simp]
theorem externalDegreeNeglecting_empty (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    externalDegreeNeglecting G I ∅ = externalDegree G I := by
  rw [externalDegreeNeglecting, externalDegree_eq_sum]
  simp [externalDegreeAt]

/-- `externalDegreeNeglecting G I L` equals the exact number of edges of `G` with one endpoint
in `I` and the other in `V \ (I ∪ L)` (`main.tex:193`). -/
theorem externalDegreeNeglecting_eq_card_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (I L : Finset V) :
    externalDegreeNeglecting G I L =
      #(G.edgeFinset.filter fun e ↦ (∃ v ∈ I, v ∈ e) ∧ (∃ u ∉ I ∪ L, u ∈ e)) := by
  rw [externalDegreeNeglecting]
  have hsigma :
      ∑ v ∈ I, #(G.neighborFinset v \ (I ∪ L)) =
        #(I.sigma fun v ↦ G.neighborFinset v \ (I ∪ L)) :=
    (Finset.card_sigma _ _).symm
  rw [hsigma]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hp
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hp.2.1, ⟨p.1, hp.1, Sym2.mem_mk_left _ _⟩, ⟨p.2, hp.2.2, Sym2.mem_mk_right _ _⟩⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hp₁ hp₂
    have hp1_not : p₁.2 ∉ I := fun h ↦ hp₁.2.2 (Finset.mem_union_left _ h)
    have hmem1 : p₁.1 ∈ s(p₂.1, p₂.2) := hEq ▸ Sym2.mem_mk_left p₁.1 p₁.2
    have hmem2 : p₁.2 ∈ s(p₂.1, p₂.2) := hEq ▸ Sym2.mem_mk_right p₁.1 p₁.2
    rcases Sym2.mem_iff.mp hmem1 with h11 | h12
    · rcases Sym2.mem_iff.mp hmem2 with h21 | h22
      · exact absurd (h21 ▸ hp₂.1) hp1_not
      · exact Sigma.ext h11 (heq_of_eq h22)
    · exact absurd (h12 ▸ hp₁.1) (fun h ↦ hp₂.2.2 (Finset.mem_union_left _ h))
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.mem_iff] at he
      rcases he with ⟨hadj, ⟨v, hvI, rfl | rfl⟩, ⟨u, huNot, rfl | rfl⟩⟩
      · exact absurd (Finset.mem_union_left _ hvI) huNot
      · refine ⟨⟨v, u⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        exact ⟨hvI, hadj, huNot⟩
      · refine ⟨⟨v, u⟩, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        exact ⟨hvI, hadj.symm, huNot⟩
      · exact absurd (Finset.mem_union_left _ hvI) huNot

end ExternalDegrees

section MaximalCliques

variable {V : Type*}

/-- A finite vertex set `C` is a maximal clique of `G` (`main.tex:198`). -/
def IsMaximalClique (G : SimpleGraph V) (C : Finset V) : Prop :=
  Maximal G.IsClique (C : Set V)

/-- Characterization of `IsMaximalClique` in terms of `G.IsClique` and non-extendability. -/
theorem isMaximalClique_iff {G : SimpleGraph V} {C : Finset V} :
    IsMaximalClique G C ↔ G.IsClique (C : Set V) ∧ ∀ v ∉ C, ∃ u ∈ C, ¬ G.Adj v u := by
  constructor
  · intro hC
    refine ⟨hC.1, fun v hv ↦ ?_⟩
    by_contra hall
    push Not at hall
    have hclq : G.IsClique (insert v (C : Set V)) := by
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxC <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyC
      · exact (hxy rfl).elim
      · exact hall y hyC
      · exact (hall x hxC).symm
      · exact hC.1 hxC hyC hxy
    have hsub : insert v (C : Set V) ⊆ (C : Set V) :=
      hC.2 hclq (Set.subset_insert v (C : Set V))
    exact hv (hsub (Set.mem_insert v (C : Set V)))
  · rintro ⟨hclq, hmax⟩
    refine ⟨hclq, fun t ht hCt v hv ↦ ?_⟩
    by_contra hvC
    obtain ⟨u, huC, hnadj⟩ := hmax v hvC
    have huv : v ≠ u := fun h ↦ hvC (h ▸ huC)
    exact hnadj (ht hv (hCt huC) huv)

/-- Every maximal clique in a graph on a nonempty vertex type is nonempty. -/
theorem IsMaximalClique.nonempty [Nonempty V] {G : SimpleGraph V} {C : Finset V}
    (hC : IsMaximalClique G C) : C.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u, hu, _⟩ := (isMaximalClique_iff.mp hC).2 v (Finset.notMem_empty v)
  exact (Finset.notMem_empty u hu).elim

end MaximalCliques

section LIsolation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex subset `I` is `ℓ`-isolated in `G` if $\delta_e(I) < \ell \cdot |I|$
(`main.tex:203`). -/
def IsLIsolated (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) (I : Finset V) : Prop :=
  externalDegree G I < ℓ * I.card

/-- Unfolding equivalence for `IsLIsolated`. -/
theorem isLIsolated_iff (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) (I : Finset V) :
    IsLIsolated G ℓ I ↔ externalDegree G I < ℓ * I.card := by
  rfl

/-- Decidability of `IsLIsolated`. -/
instance instDecidableIsLIsolated (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) (I : Finset V) : Decidable (IsLIsolated G ℓ I) :=
  decidable_of_iff (externalDegree G I < ℓ * I.card) (isLIsolated_iff G ℓ I).symm

/-- The empty vertex set is never `ℓ`-isolated. -/
@[simp]
theorem not_isLIsolated_empty (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    ¬ IsLIsolated G ℓ ∅ := by
  simp [IsLIsolated]

/-- For a nonempty set `I`, `ℓ`-isolation is equivalent to having average external degree
strictly less than `ℓ` (`main.tex:205`). -/
theorem isLIsolated_iff_avg_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) {I : Finset V} (hI : I.Nonempty) :
    IsLIsolated G ℓ I ↔ ((externalDegree G I : ℝ) / (I.card : ℝ)) < (ℓ : ℝ) := by
  have hpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [isLIsolated_iff, div_lt_iff₀ hpos]
  exact_mod_cast Iff.rfl

/-- Max-`ℓ`-isolation (Footnote 1, `main.tex:205`): every vertex `v ∈ I` has strictly fewer than
`ℓ` external edges with respect to `I`. -/
def IsMaxLIsolated (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) (I : Finset V) : Prop :=
  ∀ v ∈ I, externalDegreeAt G v I < ℓ

/-- Every nonempty max-`ℓ`-isolated set is `ℓ`-isolated (Footnote 1, `main.tex:205`). -/
theorem IsMaxLIsolated.isLIsolated {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} {I : Finset V} (hI : I.Nonempty) (hmax : IsMaxLIsolated G ℓ I) :
    IsLIsolated G ℓ I := by
  rw [isLIsolated_iff, externalDegree_eq_sum]
  calc ∑ v ∈ I, externalDegreeAt G v I
      < ∑ _v ∈ I, ℓ := Finset.sum_lt_sum_of_nonempty hI hmax
    _ = ℓ * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Monotonicity of `ℓ`-isolation (`main.tex:214-220`): if `ℓ₂ ≤ ℓ₁` (in particular
`ℓ₁ > ℓ₂ > 0`), then any `ℓ₂`-isolated vertex set is also `ℓ₁`-isolated. -/
theorem IsLIsolated.mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ₁ ℓ₂ : ℕ} {I : Finset V} (hle : ℓ₂ ≤ ℓ₁) (h : IsLIsolated G ℓ₂ I) :
    IsLIsolated G ℓ₁ I :=
  lt_of_lt_of_le h (Nat.mul_le_mul_right I.card hle)

/-- An `ℓ`-isolated maximal clique of `G` (`main.tex:204`). -/
def IsLIsolatedMaximalClique (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) (C : Finset V) : Prop :=
  IsMaximalClique G C ∧ IsLIsolated G ℓ C

/-- Characterization of `IsLIsolatedMaximalClique`. -/
theorem isLIsolatedMaximalClique_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) (C : Finset V) :
    IsLIsolatedMaximalClique G ℓ C ↔ IsMaximalClique G C ∧ IsLIsolated G ℓ C := by
  rfl

/-- Every nonempty vertex subset `I` is `ℓ`-isolated whenever `|V| ≤ ℓ` (`main.tex:222-223`). -/
theorem isLIsolated_of_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℕ} {I : Finset V} (hI : I.Nonempty) (hℓ : Fintype.card V ≤ ℓ) :
    IsLIsolated G ℓ I := by
  rw [isLIsolated_iff]
  have hlt : Fintype.card V - I.card < ℓ := by
    have hpos : 0 < I.card := hI.card_pos
    have hle : I.card ≤ Fintype.card V := Finset.card_le_univ I
    omega
  calc externalDegree G I
      ≤ I.card * (Fintype.card V - I.card) := externalDegree_le_mul_card_sub G I
    _ < I.card * ℓ := Nat.mul_lt_mul_of_pos_left hlt hI.card_pos
    _ = ℓ * I.card := Nat.mul_comm _ _

/-- Saturation (`main.tex:223`): on a nonempty finite graph, once `ℓ ≥ |V|`, the `ℓ`-isolated
maximal cliques coincide with all maximal cliques of `G`. -/
theorem isLIsolatedMaximalClique_iff_isMaximalClique_of_card_le [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : Fintype.card V ≤ ℓ) (C : Finset V) :
    IsLIsolatedMaximalClique G ℓ C ↔ IsMaximalClique G C :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, isLIsolated_of_card_le G h.nonempty hℓ⟩⟩

end LIsolation

section UpperBoundDefs

variable {V W : Type*}

/-- The clique number $\omega(G[P])$ of the subgraph of `G` induced by `P` (`main.tex:406`). -/
noncomputable def inducedCliqueNum (G : SimpleGraph V) (P : Finset V) : ℕ :=
  (G.induce (P : Set V)).cliqueNum

/-- Characterization of `inducedCliqueNum G P`. -/
theorem inducedCliqueNum_eq (G : SimpleGraph V) (P : Finset V) :
    inducedCliqueNum G P = (G.induce (P : Set V)).cliqueNum := by
  rfl

/-- Heuristic 1 (`size`, `main.tex:432`): the vertex count $|P|$ of `G[P]`. -/
def sizeBound (P : Finset V) : ℕ :=
  P.card

/-- Characterization of `sizeBound P`. -/
theorem sizeBound_eq (P : Finset V) : sizeBound P = P.card := by
  rfl

/-- Heuristic 2 (`degree`, `main.tex:433`): the maximum degree of `G[P]` augmented by `1`,
$\Delta(G[P]) + 1$. -/
def degreeBound (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : ℕ :=
  (G.induce (P : Set V)).maxDegree + 1

/-- Characterization of `degreeBound G P`. -/
theorem degreeBound_eq (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    degreeBound G P = (G.induce (P : Set V)).maxDegree + 1 := by
  rfl

/-- The softcore number $\tau(H)$ of a finite simple graph `H`: the maximum `k : ℕ` such that
`H` contains at least `k` vertices of degree at least `k - 1` (`main.tex:434`). -/
def softcore [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] : ℕ :=
  ((Finset.range (Fintype.card W + 1)).filter fun k ↦
    k ≤ #(Finset.univ.filter fun v : W ↦ k - 1 ≤ H.degree v)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), Nat.zero_le _⟩⟩

/-- Exact characterization of `k ≤ softcore H`: `H` has at least `k` vertices of degree at
least `k - 1`. -/
theorem le_softcore_iff [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} :
    k ≤ softcore H ↔ k ≤ #(Finset.univ.filter fun v : W ↦ k - 1 ≤ H.degree v) := by
  let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter fun j ↦
    j ≤ #(Finset.univ.filter fun v : W ↦ j - 1 ≤ H.degree v)
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), Nat.zero_le _⟩⟩
  constructor
  · intro hk
    have hm_mem : softcore H ∈ S := Finset.max'_mem S hS_ne
    have hm_prop : softcore H ≤ #(Finset.univ.filter fun v : W ↦ softcore H - 1 ≤ H.degree v) :=
      (Finset.mem_filter.mp hm_mem).2
    have hsub :
        (Finset.univ.filter fun v : W ↦ softcore H - 1 ≤ H.degree v) ⊆
          (Finset.univ.filter fun v : W ↦ k - 1 ≤ H.degree v) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    exact hk.trans (hm_prop.trans (Finset.card_le_card hsub))
  · intro hk
    have hkle : k ≤ Fintype.card W := hk.trans (Finset.card_le_univ _)
    have hk_mem : k ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), hk⟩
    exact Finset.le_max' S k hk_mem

/-- The softcore number of a finite graph is at most the number of its vertices. -/
theorem softcore_le_card [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    softcore H ≤ Fintype.card W := by
  have h := (le_softcore_iff H).mp (le_refl (softcore H))
  exact h.trans (Finset.card_le_univ _)

/-- Heuristic 3 (`softcore`, `main.tex:434`): the relaxed degeneracy bound $\tau(G[P])$. -/
def softcoreBound (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : ℕ :=
  softcore (G.induce (P : Set V))

/-- Characterization of `softcoreBound G P`. -/
theorem softcoreBound_eq (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    softcoreBound G P = softcore (G.induce (P : Set V)) := by
  rfl

/-- Heuristic 4 (`degeneracy`, `main.tex:435`): the degeneracy of `G[P]` augmented by `1`,
$\kappa(G[P]) + 1$, reusing `SimpleGraph.degeneracy` from
`PaperLib.Combinatorics.SimpleGraph.Degeneracy`. -/
noncomputable def degeneracyBound (G : SimpleGraph V) (P : Finset V) : ℕ :=
  (G.induce (P : Set V)).degeneracy + 1

/-- Characterization of `degeneracyBound G P`. -/
theorem degeneracyBound_eq (G : SimpleGraph V) (P : Finset V) :
    degeneracyBound G P = (G.induce (P : Set V)).degeneracy + 1 := by
  rfl

end UpperBoundDefs

end Papers.arxiv_2511_03525
