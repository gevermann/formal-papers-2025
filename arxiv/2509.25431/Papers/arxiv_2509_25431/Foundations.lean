module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaiyuan Rao, Calvin Hawkins, Alexander
   Benvenuti, Matthew Hale, "Generating Differentially Private Networks with a Modified
   Erdős-Rényi Model", arXiv:2509.25431, https://arxiv.org/abs/2509.25431v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.MeasureTheory.VectorMeasure.FrechetNikodym
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Independence.Basic

import PaperLib.InformationTheory.DifferentialPrivacy.Basic

/-!
# Graph-Theoretic and Differential Privacy Foundations for Private Network Generation

This module formalizes under standard Lean axioms the foundational graph-theoretic, metric,
probabilistic, and sensitivity infrastructure for differentially private network synthesis on
undirected simple graphs:

1. **Measurable-space and finite-edge structure on `SimpleGraph V`**: measurable singletons on
   countable vertex sets (`measurableSingletonClass_simpleGraph`), the discrete measurable space on
   finite vertex sets (`discreteMeasurableSpace_simpleGraph`), decidability-free finite edge sets
   (`offDiagPairs`, `edgeFinsetOf`), complement cardinality identities, and exact enumeration
   $|\mathcal{G}_n| = 2^{\binom{n}{2}}$ (`card_simpleGraph`, `GraphSpace`, `card_graphSpace`).
2. **Fréchet–Nikodym symmetric-difference metric**: `frechetNikodymDist` on `Finset α` and
   `graphEdgeDist` on `SimpleGraph V`, together with identity of indiscernibles, symmetry, the
   triangle and reverse triangle inequalities, the $\binom{|V|}{2}$ diameter bound, unique
   attainment at the graph complement $G^{\mathrm{c}}$, and canonical bridges to
   `MeasureTheory.FrechetNikodym` with counting measure `Measure.count`
   (`frechetNikodymDist_eq_dist_frechetNikodym_count`,
   `graphEdgeDist_eq_dist_frechetNikodym_count`).
3. **Edge adjacency and concrete benchmark graphs**: parameterized $A$-edge adjacency
   `EdgeAdjacent` and its $\{0, 1\}$-valued indicator `edgeAdjIndicator`, instantiated and verified
   on the concrete four-vertex complete, four-cycle, and three-edge path graphs (`fig1OrigGraph`,
   `fig1AdjGraph`, `fig1NonAdjGraph`), including connectivity of `fig1AdjGraph`.
4. **Differential privacy, sequential composition, and post-processing**: measure-valued
   (`IsDiffPrivateMeasure`), random-variable (`IsDiffPrivateRV`), and finite-graph edge
   (`IsGraphEdgeDP`) pure $\varepsilon$-differential privacy, equivalence bridges to
   `InformationTheory.IsApproxIndistinguishable`, `InformationTheory.IsDiscreteMarkovKernel`,
   `PMF.toMeasure`, and `InformationTheory.IsPureDP`, finite independent sequential composition,
   and post-processing invariance (including measurability-free post-processing out of finite
   graph spaces).
5. **Graph utility and global sensitivity**: negative symmetric-difference utility `graphUtility`,
   its exact extremum `globalSensitivity` (`isGreatest_globalSensitivity`), the sensitivity bound
   $\Delta u \le A$ (`globalSensitivity_le`), bridges to `InformationTheory.HasSensitivity`, and
   the exact closed form $\Delta u = \min\bigl(A, \binom{|V|}{2}\bigr)$
   (`globalSensitivity_eq_min`).

## Main declarations

- `Papers.arxiv_2509_25431.measurableSingletonClass_simpleGraph`,
  `Papers.arxiv_2509_25431.discreteMeasurableSpace_simpleGraph`: measurable singletons and
  discrete $\sigma$-algebra on `SimpleGraph V`.
- `Papers.arxiv_2509_25431.offDiagPairs`, `Papers.arxiv_2509_25431.edgeFinsetOf`,
  `Papers.arxiv_2509_25431.GraphSpace`, `Papers.arxiv_2509_25431.card_simpleGraph`,
  `Papers.arxiv_2509_25431.card_graphSpace`: finite unordered vertex pairs, decidability-free
  edge finsets, and graph-space cardinality $2^{\binom{n}{2}}$.
- `Papers.arxiv_2509_25431.frechetNikodymDist`, `Papers.arxiv_2509_25431.graphEdgeDist`,
  `Papers.arxiv_2509_25431.frechetNikodymDist_triangle`,
  `Papers.arxiv_2509_25431.frechetNikodymDist_eq_dist_frechetNikodym_count`,
  `Papers.arxiv_2509_25431.graphEdgeDist_eq_dist_frechetNikodym_count`: Fréchet–Nikodym
  distance, metric properties, and canonical bridges to `MeasureTheory.FrechetNikodym`.
- `Papers.arxiv_2509_25431.EdgeAdjacent`, `Papers.arxiv_2509_25431.edgeAdjIndicator`,
  `Papers.arxiv_2509_25431.fig1OrigGraph`, `Papers.arxiv_2509_25431.fig1AdjGraph`,
  `Papers.arxiv_2509_25431.fig1NonAdjGraph`, `Papers.arxiv_2509_25431.connected_fig1AdjGraph`:
  $A$-edge adjacency and concrete four-vertex examples.
- `Papers.arxiv_2509_25431.IsDiffPrivateMeasure`, `Papers.arxiv_2509_25431.IsDiffPrivateRV`,
  `Papers.arxiv_2509_25431.IsGraphEdgeDP`,
  `Papers.arxiv_2509_25431.IsDiffPrivateMeasure.pi`,
  `Papers.arxiv_2509_25431.IsDiffPrivateRV.pi`,
  `Papers.arxiv_2509_25431.IsGraphEdgeDP.postProcess`: pure $\varepsilon$-differential privacy,
  sequential composition, and immunity to post-processing.
- `Papers.arxiv_2509_25431.graphUtility`, `Papers.arxiv_2509_25431.globalSensitivity`,
  `Papers.arxiv_2509_25431.isGreatest_globalSensitivity`,
  `Papers.arxiv_2509_25431.globalSensitivity_le`,
  `Papers.arxiv_2509_25431.globalSensitivity_eq_min`: graph utility, global sensitivity, and the
  exact formula $\min\bigl(A, \binom{|V|}{2}\bigr)$.

## Source correspondence

From `root.tex` (arXiv:2509.25431v1) and
`Figure/Adj_pretty.tex`:

- Section `\label{sec:II}` (Notation and Graph Theory):
  `measurableSingletonClass_simpleGraph`, `discreteMeasurableSpace_simpleGraph`, `offDiagPairs`,
  `edgeFinsetOf`, `edgeFinsetOf_compl`, `card_edgeFinsetOf_compl`, `card_edgeFinsetOf_add_compl`,
  `card_simpleGraph`, `GraphSpace`, `card_graphSpace`.
- Definition `\label{def:FN}`: `frechetNikodymDist`, `frechetNikodymDist_triangle`,
  `natAbs_sub_frechetNikodymDist_le`, `abs_cast_frechetNikodymDist_sub_le`, `graphEdgeDist`,
  `graphEdgeDist_compl_right`, `graphEdgeDist_eq_choose_two_iff`,
  `frechetNikodymDist_eq_dist_frechetNikodym_count`,
  `graphEdgeDist_eq_dist_frechetNikodym_count`.
- Definition `\label{def:adj}` and Figure `\label{fig:adj}` (`Figure/Adj_pretty.tex`):
  `EdgeAdjacent`, `edgeAdjIndicator`, `fig1OrigGraph`, `fig1AdjGraph`, `fig1NonAdjGraph`,
  `frechetNikodymDist_fig1_adj`, `edgeAdjacent_fig1`, `edgeAdjIndicator_fig1_adj`,
  `frechetNikodymDist_fig1_nonAdj`, `not_edgeAdjacent_fig1`, `edgeAdjIndicator_fig1_nonAdj`,
  `connected_fig1AdjGraph`.
- Definition `\label{def:dp}`: `IsDiffPrivateMeasure`, `IsDiffPrivateRV`, `IsGraphEdgeDP`,
  `isDiffPrivateRV_iff_isDiffPrivateMeasure_map`, `isGraphEdgeDP_iff_isDiffPrivateRV`,
  `isDiffPrivateMeasure_toMeasure_iff_isPureDP`, `isDiffPrivateMeasure_pmf_iff_isPureDP`.
- Lemma `\label{lemma:comp}`: `IsDiffPrivateMeasure.prod`, `IsDiffPrivateMeasure.pi`,
  `isDiffPrivateMeasure_fin_pi`, `IsDiffPrivateRV.pi`, `isDiffPrivateRV_fin_pi`.
- Lemma `\label{lemma:immunity}`: `IsDiffPrivateMeasure.map`, `IsDiffPrivateRV.comp`,
  `isDiffPrivateRV_postProcess_realVec`, `IsDiffPrivateMeasure.postProcess_graph`,
  `IsGraphEdgeDP.postProcess`, `IsGraphEdgeDP.postProcess_graph`.
- Subsection `\label{sec:utility}`, Definition `\label{def:util}`, Definition
  `\label{def:sensitivity}`, and Lemma `\label{lem:sensitivity}`: `graphUtility`,
  `graphUtility_compl_right`, `graphUtility_eq_neg_choose_two_iff`, `globalSensitivity`,
  `isGreatest_globalSensitivity`, `abs_graphUtility_sub_le_globalSensitivity`,
  `abs_graphUtility_sub_le_dist`, `globalSensitivity_le`,
  `hasSensitivity_graphUtility_globalSensitivity`, `hasSensitivity_graphUtility`,
  `globalSensitivity_eq_min`, `globalSensitivity_eq_of_le_choose_two`,
  `globalSensitivity_eq_self_iff`, `globalSensitivity_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_25431

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Sym2

/-! ### 1. Measurable-space and finite-edge infrastructure on `SimpleGraph V` -/

section GraphInfrastructure

/-- On a countable vertex type $V$, every singleton $\{G\}$ in `SimpleGraph V` is measurable with
respect to the $\sigma$-algebra induced by adjacency. -/
scoped instance measurableSingletonClass_simpleGraph {V : Type*} [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    have hpre : (SimpleGraph.Adj : SimpleGraph V → V → V → Prop) ⁻¹' {G.Adj} = {G} := by
      ext H
      simp [SimpleGraph.adj_inj]
    rw [← hpre]
    exact SimpleGraph.measurable_adj (measurableSet_singleton G.Adj)

/-- On a finite vertex type $V$, `SimpleGraph V` carries the discrete measurable space in which
every subset of graphs is measurable. -/
scoped instance discreteMeasurableSpace_simpleGraph {V : Type*} [Finite V] :
    DiscreteMeasurableSpace (SimpleGraph V) where
  forall_measurableSet s := (Set.to_countable s).measurableSet

/-- The finite set of all unordered off-diagonal vertex pairs $\{u, v\}$ ($u \ne v$) on a finite
decidable vertex type $V$, defined as the edge finset of the complete graph $\top$. -/
def offDiagPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset

/-- Unfolding formula for `offDiagPairs`. -/
lemma offDiagPairs_def (V : Type*) [Fintype V] [DecidableEq V] :
    offDiagPairs V = (⊤ : SimpleGraph V).edgeFinset := by rfl

/-- Membership characterization for `offDiagPairs`: an unordered pair belongs to `offDiagPairs V`
if and only if it is non-diagonal. -/
@[simp, grind =]
lemma mem_offDiagPairs {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V} :
    e ∈ offDiagPairs V ↔ ¬ e.IsDiag := by
  simp [offDiagPairs]

/-- The number of unordered off-diagonal vertex pairs on $V$ is $\binom{|V|}{2}$. -/
@[simp]
lemma card_offDiagPairs {V : Type*} [Fintype V] [DecidableEq V] :
    #(offDiagPairs V) = (Fintype.card V).choose 2 :=
  SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- Decidability-free finite edge set $E(G) \subseteq \mathrm{Sym}^2(V)$ of a simple graph $G$ on
a finite vertex type $V$. -/
noncomputable def edgeFinsetOf {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact G.edgeFinset

/-- Unfolding formula for `edgeFinsetOf` when `G.edgeSet` already carries a `Fintype` instance. -/
lemma edgeFinsetOf_eq_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : edgeFinsetOf G = G.edgeFinset := by
  classical
  ext e
  simp [edgeFinsetOf]

/-- Membership in `edgeFinsetOf G` agrees with membership in `G.edgeSet`. -/
@[simp, grind =]
lemma mem_edgeFinsetOf {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgeFinsetOf G ↔ e ∈ G.edgeSet := by
  classical
  simp [edgeFinsetOf]

/-- Coercing `edgeFinsetOf G` to `Set (Sym2 V)` recovers `G.edgeSet`. -/
@[simp, norm_cast]
lemma coe_edgeFinsetOf {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (edgeFinsetOf G : Set (Sym2 V)) = G.edgeSet := by
  ext e
  simp

/-- Two simple graphs on a finite vertex type have equal `edgeFinsetOf` if and only if they are
equal. -/
@[simp]
lemma edgeFinsetOf_inj {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    edgeFinsetOf G = edgeFinsetOf H ↔ G = H := by
  rw [← Finset.coe_inj, coe_edgeFinsetOf, coe_edgeFinsetOf, SimpleGraph.edgeSet_inj]

/-- The empty graph $\bot$ has empty finite edge set. -/
@[simp]
lemma edgeFinsetOf_bot {V : Type*} [Fintype V] :
    edgeFinsetOf (⊥ : SimpleGraph V) = ∅ := by
  ext e
  simp

/-- The complete graph $\top$ has finite edge set `offDiagPairs V`. -/
@[simp]
lemma edgeFinsetOf_top {V : Type*} [Fintype V] [DecidableEq V] :
    edgeFinsetOf (⊤ : SimpleGraph V) = offDiagPairs V := by
  ext e
  simp

/-- Every edge of a simple graph on $V$ is an off-diagonal unordered vertex pair. -/
lemma edgeFinsetOf_subset_offDiagPairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : edgeFinsetOf G ⊆ offDiagPairs V := by
  intro e he
  rw [mem_offDiagPairs]
  exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinsetOf.mp he)

/-- Constructing a simple graph from a subset $E \subseteq \mathrm{offDiagPairs}(V)$ of non-diagonal
pairs recovers $E$ as its finite edge set. -/
lemma edgeFinsetOf_fromEdgeSet {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}
    (hE : E ⊆ offDiagPairs V) :
    edgeFinsetOf (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) = E := by
  ext e
  rw [mem_edgeFinsetOf, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
  exact mem_offDiagPairs.mp (hE he)

/-- Reconstructing a graph from `edgeFinsetOf G` via `SimpleGraph.fromEdgeSet` yields `G`. -/
lemma fromEdgeSet_edgeFinsetOf {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.fromEdgeSet (edgeFinsetOf G : Set (Sym2 V)) = G := by
  rw [coe_edgeFinsetOf, SimpleGraph.fromEdgeSet_edgeSet]

/-- The finite edge set of the complement graph $G^{\mathrm{c}}$ consists of all off-diagonal
vertex pairs not in $E(G)$. -/
lemma edgeFinsetOf_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    edgeFinsetOf Gᶜ = offDiagPairs V \ edgeFinsetOf G := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp [offDiagPairs]

/-- Every simple graph on $V$ has at most $\binom{|V|}{2}$ edges. -/
lemma card_edgeFinsetOf_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    #(edgeFinsetOf G) ≤ (Fintype.card V).choose 2 := by
  classical
  calc
    #(edgeFinsetOf G) ≤ #(offDiagPairs V) :=
      Finset.card_le_card (edgeFinsetOf_subset_offDiagPairs G)
    _ = (Fintype.card V).choose 2 := card_offDiagPairs

/-- The complement graph $G^{\mathrm{c}}$ has $\binom{|V|}{2} - |E(G)|$ edges. -/
lemma card_edgeFinsetOf_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    #(edgeFinsetOf Gᶜ) = (Fintype.card V).choose 2 - #(edgeFinsetOf G) := by
  classical
  rw [edgeFinsetOf_compl, Finset.card_sdiff_of_subset (edgeFinsetOf_subset_offDiagPairs G),
    card_offDiagPairs]

/-- The edge counts of $G$ and its complement $G^{\mathrm{c}}$ sum to $\binom{|V|}{2}$. -/
lemma card_edgeFinsetOf_add_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    #(edgeFinsetOf G) + #(edgeFinsetOf Gᶜ) = (Fintype.card V).choose 2 := by
  have hle := card_edgeFinsetOf_le_choose_two G
  rw [card_edgeFinsetOf_compl]
  omega

/-- Equivalence between simple graphs on $V$ and subsets of `offDiagPairs V`. -/
private noncomputable def simpleGraphEquivPowerset (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (offDiagPairs V).powerset where
  toFun G := ⟨edgeFinsetOf G, Finset.mem_powerset.mpr (edgeFinsetOf_subset_offDiagPairs G)⟩
  invFun E := SimpleGraph.fromEdgeSet (E.1 : Set (Sym2 V))
  left_inv G := fromEdgeSet_edgeFinsetOf G
  right_inv E := Subtype.ext (edgeFinsetOf_fromEdgeSet (Finset.mem_powerset.mp E.2))

/-- The number of simple graphs on a finite vertex type $V$ is $2^{\binom{|V|}{2}}$. -/
theorem card_simpleGraph {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  rw [Fintype.card_congr (simpleGraphEquivPowerset V), Fintype.card_coe, Finset.card_powerset,
    card_offDiagPairs]

/-- The space $\mathcal{G}_n$ of simple, undirected, unweighted graphs on $n$ labeled nodes
$\mathrm{Fin}\,n$. -/
abbrev GraphSpace (n : ℕ) : Type := SimpleGraph (Fin n)

/-- The space $\mathcal{G}_n$ of simple graphs on $n$ nodes has cardinality $2^{\binom{n}{2}}$. -/
theorem card_graphSpace (n : ℕ) : Fintype.card (GraphSpace n) = 2 ^ n.choose 2 := by
  simpa using card_simpleGraph (V := Fin n)

end GraphInfrastructure

/-! ### 2. Fréchet–Nikodym symmetric-difference metric -/

section FrechetNikodymMetric

/-- The Fréchet–Nikodym distance $d_\Delta(S_1, S_2) = |S_1 \triangle S_2|$ between two finite sets
with respect to the counting measure. -/
noncomputable def frechetNikodymDist {α : Type*} (S₁ S₂ : Finset α) : ℕ := by
  classical exact #(symmDiff S₁ S₂)

/-- Unfolding formula for `frechetNikodymDist`. -/
lemma frechetNikodymDist_def {α : Type*} (S₁ S₂ : Finset α) :
    frechetNikodymDist S₁ S₂ = (by classical exact #(symmDiff S₁ S₂)) := by rfl

/-- Under decidable equality on $\alpha$, `frechetNikodymDist S₁ S₂` equals `#(symmDiff S₁ S₂)`. -/
@[simp]
lemma frechetNikodymDist_eq_card_symmDiff {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    frechetNikodymDist S₁ S₂ = #(symmDiff S₁ S₂) := by
  rw [frechetNikodymDist_def]
  congr 1
  ext x
  simp [Finset.mem_symmDiff]

/-- The Fréchet–Nikodym distance from any finite set to itself is $0$. -/
@[simp]
lemma frechetNikodymDist_self {α : Type*} (S : Finset α) :
    frechetNikodymDist S S = 0 := by
  classical
  simp

/-- The Fréchet–Nikodym distance from $\emptyset$ to $S$ equals $|S|$. -/
@[simp]
lemma frechetNikodymDist_empty_left {α : Type*} (S : Finset α) :
    frechetNikodymDist ∅ S = #S := by
  classical
  rw [frechetNikodymDist_eq_card_symmDiff, ← Finset.bot_eq_empty, bot_symmDiff]

/-- The Fréchet–Nikodym distance from $S$ to $\emptyset$ equals $|S|$. -/
@[simp]
lemma frechetNikodymDist_empty_right {α : Type*} (S : Finset α) :
    frechetNikodymDist S ∅ = #S := by
  classical
  rw [frechetNikodymDist_eq_card_symmDiff, ← Finset.bot_eq_empty, symmDiff_bot]

/-- Identity of indiscernibles for `frechetNikodymDist`: $d_\Delta(S_1, S_2) = 0$ if and only if
$S_1 = S_2$. -/
lemma frechetNikodymDist_eq_zero_iff {α : Type*} {S₁ S₂ : Finset α} :
    frechetNikodymDist S₁ S₂ = 0 ↔ S₁ = S₂ := by
  classical
  simp

/-- Symmetry of the Fréchet–Nikodym distance: $d_\Delta(S_1, S_2) = d_\Delta(S_2, S_1)$. -/
lemma frechetNikodymDist_comm {α : Type*} (S₁ S₂ : Finset α) :
    frechetNikodymDist S₁ S₂ = frechetNikodymDist S₂ S₁ := by
  classical
  simp [symmDiff_comm]

/-- Triangle inequality for the Fréchet–Nikodym distance:
$d_\Delta(S_1, S_3) \le d_\Delta(S_1, S_2) + d_\Delta(S_2, S_3)$. -/
theorem frechetNikodymDist_triangle {α : Type*} (S₁ S₂ S₃ : Finset α) :
    frechetNikodymDist S₁ S₃ ≤ frechetNikodymDist S₁ S₂ + frechetNikodymDist S₂ S₃ := by
  classical
  simp only [frechetNikodymDist_eq_card_symmDiff]
  calc
    #(symmDiff S₁ S₃) ≤ #(symmDiff S₁ S₂ ∪ symmDiff S₂ S₃) :=
      Finset.card_le_card (symmDiff_triangle S₁ S₂ S₃)
    _ ≤ #(symmDiff S₁ S₂) + #(symmDiff S₂ S₃) := Finset.card_union_le _ _

/-- Natural-number reverse triangle inequality for the Fréchet–Nikodym distance. -/
lemma natAbs_sub_frechetNikodymDist_le {α : Type*} (S₁ S₂ S₃ : Finset α) :
    ((frechetNikodymDist S₁ S₃ : ℤ) - (frechetNikodymDist S₂ S₃ : ℤ)).natAbs ≤
      frechetNikodymDist S₁ S₂ := by
  have h₁ := frechetNikodymDist_triangle S₁ S₂ S₃
  have h₂ := frechetNikodymDist_triangle S₂ S₁ S₃
  rw [frechetNikodymDist_comm S₂ S₁] at h₂
  omega

/-- Integer reverse triangle inequality for the Fréchet–Nikodym distance:
$|d_\Delta(S_1, S_3) - d_\Delta(S_2, S_3)| \le d_\Delta(S_1, S_2)$. -/
theorem abs_cast_frechetNikodymDist_sub_le {α : Type*} (S₁ S₂ S₃ : Finset α) :
    |(frechetNikodymDist S₁ S₃ : ℤ) - (frechetNikodymDist S₂ S₃ : ℤ)| ≤
      (frechetNikodymDist S₁ S₂ : ℤ) := by
  have h₁ := frechetNikodymDist_triangle S₁ S₂ S₃
  have h₂ := frechetNikodymDist_triangle S₂ S₁ S₃
  rw [frechetNikodymDist_comm S₂ S₁] at h₂
  rw [abs_le]
  omega

/-- Edge symmetric-difference distance $d_\Delta(E(G), E(H))$ between two simple graphs on a finite
vertex type $V$. -/
noncomputable def graphEdgeDist {V : Type*} [Fintype V] (G H : SimpleGraph V) : ℕ :=
  frechetNikodymDist (edgeFinsetOf G) (edgeFinsetOf H)

/-- Unfolding formula for `graphEdgeDist`. -/
lemma graphEdgeDist_def {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphEdgeDist G H = frechetNikodymDist (edgeFinsetOf G) (edgeFinsetOf H) := by rfl

/-- Under decidable vertex equality, `graphEdgeDist G H` is the cardinality of the symmetric
difference of `edgeFinsetOf G` and `edgeFinsetOf H`. -/
lemma graphEdgeDist_eq_card_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) :
    graphEdgeDist G H = #(symmDiff (edgeFinsetOf G) (edgeFinsetOf H)) := by
  simp [graphEdgeDist]

/-- The edge distance from any graph $G$ to itself is $0$. -/
@[simp]
lemma graphEdgeDist_self {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeDist G G = 0 := by
  simp [graphEdgeDist]

/-- The edge distance from $\bot$ to $G$ equals $|E(G)|$. -/
@[simp]
lemma graphEdgeDist_bot_left {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeDist ⊥ G = #(edgeFinsetOf G) := by
  simp [graphEdgeDist]

/-- The edge distance from $G$ to $\bot$ equals $|E(G)|$. -/
@[simp]
lemma graphEdgeDist_bot_right {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeDist G ⊥ = #(edgeFinsetOf G) := by
  simp [graphEdgeDist]

/-- Two finite graphs have zero edge distance if and only if they are equal. -/
lemma graphEdgeDist_eq_zero_iff {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    graphEdgeDist G H = 0 ↔ G = H := by
  rw [graphEdgeDist_def, frechetNikodymDist_eq_zero_iff, edgeFinsetOf_inj]

/-- Symmetry of graph edge distance: $d_\Delta(E(G), E(H)) = d_\Delta(E(H), E(G))$. -/
lemma graphEdgeDist_comm {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphEdgeDist G H = graphEdgeDist H G :=
  frechetNikodymDist_comm _ _

/-- Triangle inequality for graph edge distance on `SimpleGraph V`. -/
theorem graphEdgeDist_triangle {V : Type*} [Fintype V] (G₁ G₂ G₃ : SimpleGraph V) :
    graphEdgeDist G₁ G₃ ≤ graphEdgeDist G₁ G₂ + graphEdgeDist G₂ G₃ :=
  frechetNikodymDist_triangle _ _ _

/-- Any two simple graphs on $V$ differ in at most $\binom{|V|}{2}$ edges. -/
theorem graphEdgeDist_le_choose_two {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphEdgeDist G H ≤ (Fintype.card V).choose 2 := by
  classical
  have hsub : symmDiff (edgeFinsetOf G) (edgeFinsetOf H) ⊆ offDiagPairs V := by
    intro e he
    rw [Finset.mem_symmDiff] at he
    rcases he with ⟨heG, _⟩ | ⟨heH, _⟩
    · exact edgeFinsetOf_subset_offDiagPairs G heG
    · exact edgeFinsetOf_subset_offDiagPairs H heH
  calc
    graphEdgeDist G H = #(symmDiff (edgeFinsetOf G) (edgeFinsetOf H)) :=
      graphEdgeDist_eq_card_symmDiff G H
    _ ≤ #(offDiagPairs V) := Finset.card_le_card hsub
    _ = (Fintype.card V).choose 2 := card_offDiagPairs

/-- A graph $G$ and its complement $G^{\mathrm{c}}$ differ in all $\binom{|V|}{2}$ unordered vertex
pairs. -/
@[simp]
theorem graphEdgeDist_compl_right {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeDist G Gᶜ = (Fintype.card V).choose 2 := by
  classical
  have hsymm : symmDiff (edgeFinsetOf G) (edgeFinsetOf Gᶜ) = offDiagPairs V := by
    ext e
    have hG : e ∈ edgeFinsetOf G → e ∈ offDiagPairs V := fun h ↦
      edgeFinsetOf_subset_offDiagPairs G h
    rw [edgeFinsetOf_compl, Finset.mem_symmDiff, Finset.mem_sdiff]
    tauto
  rw [graphEdgeDist_eq_card_symmDiff, hsymm, card_offDiagPairs]

/-- Two graphs $G, H$ on $V$ have maximum edge distance $\binom{|V|}{2}$ if and only if
$H = G^{\mathrm{c}}$. -/
theorem graphEdgeDist_eq_choose_two_iff {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    graphEdgeDist G H = (Fintype.card V).choose 2 ↔ H = Gᶜ := by
  refine ⟨fun hdist ↦ ?_, fun hEq ↦ hEq ▸ graphEdgeDist_compl_right G⟩
  classical
  have hsub : symmDiff (edgeFinsetOf G) (edgeFinsetOf H) ⊆ offDiagPairs V := by
    intro e he
    rw [Finset.mem_symmDiff] at he
    rcases he with ⟨heG, _⟩ | ⟨heH, _⟩
    · exact edgeFinsetOf_subset_offDiagPairs G heG
    · exact edgeFinsetOf_subset_offDiagPairs H heH
  have hcard : #(offDiagPairs V) ≤ #(symmDiff (edgeFinsetOf G) (edgeFinsetOf H)) := by
    rw [card_offDiagPairs, ← graphEdgeDist_eq_card_symmDiff, hdist]
  have hEqSymm : symmDiff (edgeFinsetOf G) (edgeFinsetOf H) = offDiagPairs V :=
    Finset.eq_of_subset_of_card_le hsub hcard
  rw [← edgeFinsetOf_inj, edgeFinsetOf_compl]
  ext e
  have hG : e ∈ edgeFinsetOf G → e ∈ offDiagPairs V := fun h ↦
    edgeFinsetOf_subset_offDiagPairs G h
  have hH : e ∈ edgeFinsetOf H → e ∈ offDiagPairs V := fun h ↦
    edgeFinsetOf_subset_offDiagPairs H h
  have hmem := Finset.ext_iff.mp hEqSymm e
  rw [Finset.mem_symmDiff] at hmem
  rw [Finset.mem_sdiff]
  tauto

/-- Bridge to the canonical `MeasureTheory.FrechetNikodym` pseudometric space: on a finite discrete
measurable space, `frechetNikodymDist S₁ S₂` equals the Fréchet–Nikodym distance under the counting
measure `Measure.count`. -/
theorem frechetNikodymDist_eq_dist_frechetNikodym_count {α : Type*} [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (S₁ S₂ : Finset α) :
    (frechetNikodymDist S₁ S₂ : ℝ) =
      dist (⟨(S₁ : Set α), MeasurableSet.of_discrete⟩ :
          MeasureTheory.FrechetNikodym (Measure.count : Measure α))
        ⟨(S₂ : Set α), MeasurableSet.of_discrete⟩ := by
  classical
  rw [MeasureTheory.FrechetNikodym.dist_eq, frechetNikodymDist_eq_card_symmDiff]
  change (#(symmDiff S₁ S₂) : ℝ) =
    (Measure.count : Measure α).real (symmDiff (S₁ : Set α) (S₂ : Set α))
  rw [← Finset.coe_symmDiff, measureReal_def, Measure.count_apply_finset, ENNReal.toReal_natCast]

/-- Bridge from `graphEdgeDist` to the canonical `MeasureTheory.FrechetNikodym` pseudometric space
on `Sym2 V` equipped with the counting measure `Measure.count`. -/
theorem graphEdgeDist_eq_dist_frechetNikodym_count {V : Type*} [Fintype V]
    [MeasurableSpace (Sym2 V)] [DiscreteMeasurableSpace (Sym2 V)] (G H : SimpleGraph V) :
    (graphEdgeDist G H : ℝ) =
      dist (⟨G.edgeSet, MeasurableSet.of_discrete⟩ :
          MeasureTheory.FrechetNikodym (Measure.count : Measure (Sym2 V)))
        ⟨H.edgeSet, MeasurableSet.of_discrete⟩ := by
  rw [graphEdgeDist_def, frechetNikodymDist_eq_dist_frechetNikodym_count]
  simp only [coe_edgeFinsetOf]

end FrechetNikodymMetric

/-! ### 3. Edge adjacency and concrete four-vertex examples -/

section EdgeAdjacencyAndFigure1

/-- Two simple graphs $G, G'$ on a finite vertex type $V$ are $A$-edge-adjacent if their edge sets
differ in at most $A$ edges: $d_\Delta(E(G), E(G')) \le A$. -/
def EdgeAdjacent {V : Type*} [Fintype V] (A : ℕ) (G G' : SimpleGraph V) : Prop :=
  frechetNikodymDist (edgeFinsetOf G) (edgeFinsetOf G') ≤ A

/-- Unfolding formula for `EdgeAdjacent`. -/
lemma edgeAdjacent_def {V : Type*} [Fintype V] (A : ℕ) (G G' : SimpleGraph V) :
    EdgeAdjacent A G G' = (frechetNikodymDist (edgeFinsetOf G) (edgeFinsetOf G') ≤ A) := by rfl

/-- Characterization of `EdgeAdjacent A G G'` via `frechetNikodymDist`. -/
@[simp, grind =]
lemma edgeAdjacent_iff {V : Type*} [Fintype V] {A : ℕ} {G G' : SimpleGraph V} :
    EdgeAdjacent A G G' ↔ frechetNikodymDist (edgeFinsetOf G) (edgeFinsetOf G') ≤ A := by rfl

/-- Characterization of `EdgeAdjacent A G G'` via `graphEdgeDist`. -/
lemma edgeAdjacent_iff_graphEdgeDist_le {V : Type*} [Fintype V] {A : ℕ} {G G' : SimpleGraph V} :
    EdgeAdjacent A G G' ↔ graphEdgeDist G G' ≤ A := by rfl

/-- Reflexivity of $A$-edge adjacency: every graph is $A$-edge-adjacent to itself. -/
lemma edgeAdjacent_refl {V : Type*} [Fintype V] (A : ℕ) (G : SimpleGraph V) :
    EdgeAdjacent A G G := by
  simp

/-- Symmetry of $A$-edge adjacency. -/
lemma EdgeAdjacent.symm {V : Type*} [Fintype V] {A : ℕ} {G G' : SimpleGraph V}
    (h : EdgeAdjacent A G G') : EdgeAdjacent A G' G := by
  rw [edgeAdjacent_iff, frechetNikodymDist_comm]
  exact h

/-- Symmetry equivalence for $A$-edge adjacency. -/
lemma edgeAdjacent_comm {V : Type*} [Fintype V] (A : ℕ) (G G' : SimpleGraph V) :
    EdgeAdjacent A G G' ↔ EdgeAdjacent A G' G :=
  ⟨EdgeAdjacent.symm, EdgeAdjacent.symm⟩

/-- Monotonicity of `EdgeAdjacent` in the adjacency threshold $A$. -/
lemma EdgeAdjacent.mono {V : Type*} [Fintype V] {A₁ A₂ : ℕ} {G G' : SimpleGraph V}
    (hA : A₁ ≤ A₂) (h : EdgeAdjacent A₁ G G') : EdgeAdjacent A₂ G G' :=
  le_trans h hA

/-- $\{0, 1\}$-valued edge-adjacency indicator $\mathrm{Adj}(G, G')$, equal to $1$ when $G$ and $G'$
differ in at most $A$ edges and $0$ otherwise. -/
noncomputable def edgeAdjIndicator {V : Type*} [Fintype V] (A : ℕ) (G G' : SimpleGraph V) : ℕ := by
  classical exact if EdgeAdjacent A G G' then 1 else 0

/-- Unfolding formula for `edgeAdjIndicator`. -/
lemma edgeAdjIndicator_def {V : Type*} [Fintype V] (A : ℕ) (G G' : SimpleGraph V) :
    edgeAdjIndicator A G G' = (by classical exact if EdgeAdjacent A G G' then 1 else 0) := by rfl

/-- `edgeAdjIndicator A G G'` equals $1$ if and only if `EdgeAdjacent A G G'` holds. -/
lemma edgeAdjIndicator_eq_one_iff {V : Type*} [Fintype V] {A : ℕ} {G G' : SimpleGraph V} :
    edgeAdjIndicator A G G' = 1 ↔ EdgeAdjacent A G G' := by
  classical
  rw [edgeAdjIndicator_def]
  by_cases h : EdgeAdjacent A G G'
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, zero_ne_one]

/-- `edgeAdjIndicator A G G'` equals $0$ if and only if `EdgeAdjacent A G G'` fails. -/
lemma edgeAdjIndicator_eq_zero_iff {V : Type*} [Fintype V] {A : ℕ} {G G' : SimpleGraph V} :
    edgeAdjIndicator A G G' = 0 ↔ ¬ EdgeAdjacent A G G' := by
  classical
  rw [edgeAdjIndicator_def]
  by_cases h : EdgeAdjacent A G G'
  · simp only [h, ↓reduceIte, one_ne_zero, not_true_eq_false]
  · simp only [h, ↓reduceIte, not_false_eq_true]

/-- Concrete four-vertex complete graph $K_4$ on `Fin 4` (with $6$ edges), serving as the reference
graph for $2$-edge adjacency comparison. -/
def fig1OrigGraph : SimpleGraph (Fin 4) := ⊤

/-- Concrete four-cycle graph on `Fin 4` with edges $\{0, 1\}, \{1, 2\}, \{2, 3\}, \{3, 0\}$,
obtained from $K_4$ by deleting the two diagonals. -/
def fig1AdjGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

/-- Concrete three-edge path graph on `Fin 4` with edges $\{2, 1\}, \{2, 3\}, \{3, 0\}$, differing
from $K_4$ in $3$ edges. -/
def fig1NonAdjGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(2, 1), s(2, 3), s(3, 0)}

private lemma edgeFinsetOf_fig1AdjGraph_eq :
    edgeFinsetOf fig1AdjGraph = ({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
  have hcoe :
      ({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Set (Sym2 (Fin 4))) =
        (({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
    simp
  rw [fig1AdjGraph, hcoe]
  exact edgeFinsetOf_fromEdgeSet (by decide)

private lemma edgeFinsetOf_fig1NonAdjGraph_eq :
    edgeFinsetOf fig1NonAdjGraph = ({s(2, 1), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
  have hcoe :
      ({s(2, 1), s(2, 3), s(3, 0)} : Set (Sym2 (Fin 4))) =
        (({s(2, 1), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
    simp
  rw [fig1NonAdjGraph, hcoe]
  exact edgeFinsetOf_fromEdgeSet (by decide)

/-- The four-vertex complete graph `fig1OrigGraph` has $6$ edges. -/
lemma card_edgeFinsetOf_fig1OrigGraph : #(edgeFinsetOf fig1OrigGraph) = 6 := by
  rw [fig1OrigGraph, edgeFinsetOf_top, card_offDiagPairs]
  decide

/-- The four-cycle graph `fig1AdjGraph` has $4$ edges. -/
lemma card_edgeFinsetOf_fig1AdjGraph : #(edgeFinsetOf fig1AdjGraph) = 4 := by
  rw [edgeFinsetOf_fig1AdjGraph_eq]
  decide

/-- The three-edge path graph `fig1NonAdjGraph` has $3$ edges. -/
lemma card_edgeFinsetOf_fig1NonAdjGraph : #(edgeFinsetOf fig1NonAdjGraph) = 3 := by
  rw [edgeFinsetOf_fig1NonAdjGraph_eq]
  decide

/-- The Fréchet–Nikodym edge distance between `fig1OrigGraph` ($K_4$) and `fig1AdjGraph` ($C_4$)
is $2$. -/
theorem frechetNikodymDist_fig1_adj :
    frechetNikodymDist (edgeFinsetOf fig1OrigGraph) (edgeFinsetOf fig1AdjGraph) = 2 := by
  rw [fig1OrigGraph, edgeFinsetOf_top, edgeFinsetOf_fig1AdjGraph_eq,
    frechetNikodymDist_eq_card_symmDiff]
  decide

/-- `fig1OrigGraph` and `fig1AdjGraph` are $2$-edge-adjacent. -/
theorem edgeAdjacent_fig1 : EdgeAdjacent 2 fig1OrigGraph fig1AdjGraph := by
  rw [edgeAdjacent_iff, frechetNikodymDist_fig1_adj]

/-- The $2$-edge-adjacency indicator between `fig1OrigGraph` and `fig1AdjGraph` equals $1$. -/
theorem edgeAdjIndicator_fig1_adj : edgeAdjIndicator 2 fig1OrigGraph fig1AdjGraph = 1 :=
  edgeAdjIndicator_eq_one_iff.mpr edgeAdjacent_fig1

/-- The Fréchet–Nikodym edge distance between `fig1OrigGraph` ($K_4$) and `fig1NonAdjGraph` ($P_4$)
is $3$. -/
theorem frechetNikodymDist_fig1_nonAdj :
    frechetNikodymDist (edgeFinsetOf fig1OrigGraph) (edgeFinsetOf fig1NonAdjGraph) = 3 := by
  rw [fig1OrigGraph, edgeFinsetOf_top, edgeFinsetOf_fig1NonAdjGraph_eq,
    frechetNikodymDist_eq_card_symmDiff]
  decide

/-- `fig1OrigGraph` and `fig1NonAdjGraph` are not $2$-edge-adjacent. -/
theorem not_edgeAdjacent_fig1 : ¬ EdgeAdjacent 2 fig1OrigGraph fig1NonAdjGraph := by
  rw [edgeAdjacent_iff, frechetNikodymDist_fig1_nonAdj]
  omega

/-- The $2$-edge-adjacency indicator between `fig1OrigGraph` and `fig1NonAdjGraph` equals $0$. -/
theorem edgeAdjIndicator_fig1_nonAdj : edgeAdjIndicator 2 fig1OrigGraph fig1NonAdjGraph = 0 :=
  edgeAdjIndicator_eq_zero_iff.mpr not_edgeAdjacent_fig1

/-- The four-cycle graph `fig1AdjGraph` on `Fin 4` is connected. -/
theorem connected_fig1AdjGraph : fig1AdjGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  have h01 : fig1AdjGraph.Adj 0 1 := by simp [fig1AdjGraph]
  have h12 : fig1AdjGraph.Adj 1 2 := by simp [fig1AdjGraph]
  have h03 : fig1AdjGraph.Adj 0 3 := by simp [fig1AdjGraph, Sym2.eq_swap]
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h03.reachable

end EdgeAdjacencyAndFigure1

/-! ### 4. Differential privacy, sequential composition, and immunity to post-processing -/

section DifferentialPrivacy

/-- A family of output measures $M : D \to \mathrm{Measure}(Y)$ satisfies pure
$\varepsilon$-differential privacy with respect to an adjacency relation $\mathrm{Adj}$ if each
$M(x)$ is a probability measure and
$(M x).\mathrm{real}(S) \le e^\varepsilon (M x').\mathrm{real}(S)$ for all adjacent $x, x' \in D$
and measurable events $S \subseteq Y$. -/
def IsDiffPrivateMeasure {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (ε : ℝ) (M : D → Measure Y) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧
    ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
      (M x).real S ≤ Real.exp ε * (M x').real S

/-- Unfolding formula for `IsDiffPrivateMeasure`. -/
lemma isDiffPrivateMeasure_def {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (ε : ℝ) (M : D → Measure Y) :
    IsDiffPrivateMeasure Adj ε M =
      ((∀ x, IsProbabilityMeasure (M x)) ∧
        ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
          (M x).real S ≤ Real.exp ε * (M x').real S) := by rfl

/-- Characterization of `IsDiffPrivateMeasure`. -/
@[simp, grind =]
lemma isDiffPrivateMeasure_iff {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {ε : ℝ} {M : D → Measure Y} :
    IsDiffPrivateMeasure Adj ε M ↔
      (∀ x, IsProbabilityMeasure (M x)) ∧
        ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
          (M x).real S ≤ Real.exp ε * (M x').real S := by rfl

/-- Every output distribution of an `IsDiffPrivateMeasure` mechanism is a probability measure. -/
lemma IsDiffPrivateMeasure.isProbabilityMeasure {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {ε : ℝ} {M : D → Measure Y}
    (hM : IsDiffPrivateMeasure Adj ε M) (x : D) : IsProbabilityMeasure (M x) :=
  hM.1 x

/-- Eventwise real-measure privacy inequality for `IsDiffPrivateMeasure`. -/
lemma IsDiffPrivateMeasure.measureReal_le {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {ε : ℝ} {M : D → Measure Y}
    (hM : IsDiffPrivateMeasure Adj ε M) {x x' : D} (hx : Adj x x') {S : Set Y}
    (hS : MeasurableSet S) :
    (M x).real S ≤ Real.exp ε * (M x').real S :=
  hM.2 hx S hS

/-- Measure domination $M(x) \le \mathrm{ofReal}(e^\varepsilon) \cdot M(x')$ on adjacent inputs
for `IsDiffPrivateMeasure`. -/
lemma IsDiffPrivateMeasure.le_smul {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {ε : ℝ} {M : D → Measure Y}
    (hM : IsDiffPrivateMeasure Adj ε M) {x x' : D} (hx : Adj x x') :
    M x ≤ ENNReal.ofReal (Real.exp ε) • M x' := by
  have _ := hM.isProbabilityMeasure x
  have _ := hM.isProbabilityMeasure x'
  rw [Measure.le_iff]
  intro S hS
  have hof := ENNReal.ofReal_le_ofReal (hM.measureReal_le hx hS)
  rw [ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at hof
  simpa [smul_apply, smul_eq_mul] using hof

/-- `ℝ≥0∞`-valued characterization of `IsDiffPrivateMeasure` over measurable events. -/
theorem isDiffPrivateMeasure_iff_ennreal {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {ε : ℝ} {M : D → Measure Y} :
    IsDiffPrivateMeasure Adj ε M ↔
      (∀ x, IsProbabilityMeasure (M x)) ∧
        ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
          M x S ≤ ENNReal.ofReal (Real.exp ε) * M x' S := by
  refine ⟨fun hM ↦ ⟨hM.1, fun x x' hx S _ ↦ ?_⟩, fun ⟨hProb, hle⟩ ↦ ⟨hProb, fun x x' hx S hS ↦ ?_⟩⟩
  · simpa [smul_apply, smul_eq_mul] using hM.le_smul hx S
  · have _ := hProb x
    have _ := hProb x'
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (M x') S)) (hle hx S hS)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), ← measureReal_def]
      using htr

/-- When the adjacency relation $\mathrm{Adj}$ is symmetric, `IsDiffPrivateMeasure Adj ε M` is
equivalent to probability-measure outputs together with two-sided $(\varepsilon, 0)$ measure
indistinguishability (`InformationTheory.IsApproxIndistinguishable ε 0`) on adjacent inputs. -/
theorem isDiffPrivateMeasure_iff_isApproxIndistinguishable {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} (hSymm : ∀ ⦃x x' : D⦄, Adj x x' → Adj x' x) {ε : ℝ}
    {M : D → Measure Y} :
    IsDiffPrivateMeasure Adj ε M ↔
      (∀ x, IsProbabilityMeasure (M x)) ∧
        ∀ ⦃x x' : D⦄, Adj x x' → InformationTheory.IsApproxIndistinguishable ε 0 (M x) (M x') := by
  refine ⟨fun hM ↦ ⟨hM.1, fun x x' hx ↦ ?_⟩, fun ⟨hProb, hInd⟩ ↦ ⟨hProb, fun x x' hx S hS ↦ ?_⟩⟩
  · have _ := hM.isProbabilityMeasure x
    have _ := hM.isProbabilityMeasure x'
    rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨hM.measureReal_le hx hS, hM.measureReal_le (hSymm hx) hS⟩
  · have hReal := (hInd hx).approxIndistinguishableReal hS
    simpa [InformationTheory.approxIndistinguishableReal_iff] using hReal.1

/-- Monotonicity of `IsDiffPrivateMeasure` in the privacy budget $\varepsilon$. -/
lemma IsDiffPrivateMeasure.mono {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {ε₁ ε₂ : ℝ} {M : D → Measure Y}
    (hε : ε₁ ≤ ε₂) (hM : IsDiffPrivateMeasure Adj ε₁ M) :
    IsDiffPrivateMeasure Adj ε₂ M := by
  refine ⟨hM.1, fun x x' hx S hS ↦ ?_⟩
  exact (hM.measureReal_le hx hS).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) measureReal_nonneg)

/-- Random-variable pure $\varepsilon$-differential privacy on a probability space $(\Omega, P)$:
$P$ is a probability measure, each $M(x) : \Omega \to Y$ is measurable, and
$P.\mathrm{real}\{\omega \mid M(x, \omega) \in S\} \le
e^\varepsilon P.\mathrm{real}\{\omega \mid M(x', \omega) \in S\}$
for all adjacent $x, x' \in D$ and measurable events $S \subseteq Y$. -/
def IsDiffPrivateRV {D Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) (Adj : D → D → Prop) (ε : ℝ) (M : D → Ω → Y) : Prop :=
  IsProbabilityMeasure P ∧ (∀ x, Measurable (M x)) ∧
    ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
      P.real {ω | M x ω ∈ S} ≤ Real.exp ε * P.real {ω | M x' ω ∈ S}

/-- Unfolding formula for `IsDiffPrivateRV`. -/
lemma isDiffPrivateRV_def {D Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) (Adj : D → D → Prop) (ε : ℝ) (M : D → Ω → Y) :
    IsDiffPrivateRV P Adj ε M =
      (IsProbabilityMeasure P ∧ (∀ x, Measurable (M x)) ∧
        ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
          P.real {ω | M x ω ∈ S} ≤ Real.exp ε * P.real {ω | M x' ω ∈ S}) := by rfl

/-- Characterization of `IsDiffPrivateRV`. -/
@[simp, grind =]
lemma isDiffPrivateRV_iff {D Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {Adj : D → D → Prop} {ε : ℝ} {M : D → Ω → Y} :
    IsDiffPrivateRV P Adj ε M ↔
      IsProbabilityMeasure P ∧ (∀ x, Measurable (M x)) ∧
        ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
          P.real {ω | M x ω ∈ S} ≤ Real.exp ε * P.real {ω | M x' ω ∈ S} := by rfl

/-- Probability-measure projection for `IsDiffPrivateRV`. -/
lemma IsDiffPrivateRV.isProbabilityMeasure {D Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {Adj : D → D → Prop} {ε : ℝ} {M : D → Ω → Y}
    (hM : IsDiffPrivateRV P Adj ε M) : IsProbabilityMeasure P :=
  hM.1

/-- Measurability projection for `IsDiffPrivateRV`. -/
lemma IsDiffPrivateRV.measurable {D Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {Adj : D → D → Prop} {ε : ℝ} {M : D → Ω → Y}
    (hM : IsDiffPrivateRV P Adj ε M) (x : D) : Measurable (M x) :=
  hM.2.1 x

/-- Monotonicity of `IsDiffPrivateRV` in $\varepsilon$. -/
lemma IsDiffPrivateRV.mono {D Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {Adj : D → D → Prop} {ε₁ ε₂ : ℝ} {M : D → Ω → Y}
    (hε : ε₁ ≤ ε₂) (hM : IsDiffPrivateRV P Adj ε₁ M) :
    IsDiffPrivateRV P Adj ε₂ M := by
  refine ⟨hM.1, hM.2.1, fun x x' hx S hS ↦ ?_⟩
  exact (hM.2.2 hx S hS).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) measureReal_nonneg)

/-- Equivalence between random-variable differential privacy `IsDiffPrivateRV P Adj ε M` and
measure-valued differential privacy of the pushforward laws $x \mapsto P.\mathrm{map}(M x)$ on a
probability space $(\Omega, P)$. -/
theorem isDiffPrivateRV_iff_isDiffPrivateMeasure_map {D Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {Adj : D → D → Prop} {ε : ℝ} {M : D → Ω → Y} :
    IsDiffPrivateRV P Adj ε M ↔
      (∀ x, Measurable (M x)) ∧ IsDiffPrivateMeasure Adj ε (fun x ↦ P.map (M x)) := by
  refine ⟨fun ⟨_, hm, hle⟩ ↦ ⟨hm, fun x ↦ ⟨?_⟩, ?_⟩,
    fun ⟨hm, _, hle⟩ ↦ ⟨inferInstance, hm, fun x x' hx S hS ↦ ?_⟩⟩
  · rw [Measure.map_apply (hm x) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · intro x x' hx S hS
    rw [map_measureReal_apply (hm x) hS, map_measureReal_apply (hm x') hS]
    exact hle hx S hS
  · have h := hle hx S hS
    rwa [map_measureReal_apply (hm x) hS, map_measureReal_apply (hm x') hS] at h

/-- Graph edge $\varepsilon$-differential privacy on a finite vertex type $V$ with adjacency
parameter $A$: $P$ is a probability measure, each $M(G)$ is measurable, and every subset
$\mathcal{S} \subseteq \mathrm{SimpleGraph}\,V$ satisfies
$P.\mathrm{real}\{\omega \mid M(G, \omega) \in \mathcal{S}\} \le
e^\varepsilon P.\mathrm{real}\{\omega \mid M(G', \omega) \in \mathcal{S}\}$ whenever
`EdgeAdjacent A G G'`. -/
def IsGraphEdgeDP {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ) (ε : ℝ) (M : SimpleGraph V → Ω → SimpleGraph V) : Prop :=
  IsProbabilityMeasure P ∧ (∀ G, Measurable (M G)) ∧
    ∀ ⦃G G' : SimpleGraph V⦄, EdgeAdjacent A G G' → ∀ S : Set (SimpleGraph V),
      P.real {ω | M G ω ∈ S} ≤ Real.exp ε * P.real {ω | M G' ω ∈ S}

/-- Unfolding formula for `IsGraphEdgeDP`. -/
lemma isGraphEdgeDP_def {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ) (ε : ℝ) (M : SimpleGraph V → Ω → SimpleGraph V) :
    IsGraphEdgeDP P A ε M =
      (IsProbabilityMeasure P ∧ (∀ G, Measurable (M G)) ∧
        ∀ ⦃G G' : SimpleGraph V⦄, EdgeAdjacent A G G' → ∀ S : Set (SimpleGraph V),
          P.real {ω | M G ω ∈ S} ≤ Real.exp ε * P.real {ω | M G' ω ∈ S}) := by rfl

/-- Characterization of `IsGraphEdgeDP`. -/
@[simp, grind =]
lemma isGraphEdgeDP_iff {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ} {ε : ℝ} {M : SimpleGraph V → Ω → SimpleGraph V} :
    IsGraphEdgeDP P A ε M ↔
      IsProbabilityMeasure P ∧ (∀ G, Measurable (M G)) ∧
        ∀ ⦃G G' : SimpleGraph V⦄, EdgeAdjacent A G G' → ∀ S : Set (SimpleGraph V),
          P.real {ω | M G ω ∈ S} ≤ Real.exp ε * P.real {ω | M G' ω ∈ S} := by rfl

/-- Probability-measure projection for `IsGraphEdgeDP`. -/
lemma IsGraphEdgeDP.isProbabilityMeasure {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ} {ε : ℝ} {M : SimpleGraph V → Ω → SimpleGraph V}
    (hM : IsGraphEdgeDP P A ε M) : IsProbabilityMeasure P :=
  hM.1

/-- Because `SimpleGraph V` has the discrete $\sigma$-algebra on finite $V$, `IsGraphEdgeDP` is
equivalent to `IsDiffPrivateRV P (EdgeAdjacent A) ε M`. -/
theorem isGraphEdgeDP_iff_isDiffPrivateRV {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ} {ε : ℝ} {M : SimpleGraph V → Ω → SimpleGraph V} :
    IsGraphEdgeDP P A ε M ↔ IsDiffPrivateRV P (EdgeAdjacent A) ε M := by
  refine ⟨fun ⟨hP, hm, hle⟩ ↦ ⟨hP, hm, fun G G' hAdj S _ ↦ hle hAdj S⟩,
    fun ⟨hP, hm, hle⟩ ↦ ⟨hP, hm, fun G G' hAdj S ↦ hle hAdj S MeasurableSet.of_discrete⟩⟩

/-- Pushforward-law characterization of `IsGraphEdgeDP` (requiring no separate probability-measure
assumption on $P$, since `SimpleGraph V` is inhabited by $\bot$). -/
theorem isGraphEdgeDP_iff_isDiffPrivateMeasure_map {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ} {ε : ℝ} {M : SimpleGraph V → Ω → SimpleGraph V} :
    IsGraphEdgeDP P A ε M ↔
      (∀ G, Measurable (M G)) ∧
        IsDiffPrivateMeasure (EdgeAdjacent A) ε (fun G ↦ P.map (M G)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hDP⟩ ↦ ?_⟩
  · have _ := h.isProbabilityMeasure
    exact isDiffPrivateRV_iff_isDiffPrivateMeasure_map.mp (isGraphEdgeDP_iff_isDiffPrivateRV.mp h)
  · have _ : IsProbabilityMeasure P := by
      have _ := hDP.isProbabilityMeasure (⊥ : SimpleGraph V)
      refine ⟨?_⟩
      have hu := measure_univ (μ := P.map (M ⊥))
      rwa [Measure.map_apply (hm ⊥) MeasurableSet.univ, Set.preimage_univ] at hu
    exact isGraphEdgeDP_iff_isDiffPrivateRV.mpr
      (isDiffPrivateRV_iff_isDiffPrivateMeasure_map.mpr ⟨hm, hDP⟩)

/-- For a discrete Markov kernel $K$ on `SimpleGraph V`, measure-valued edge differential privacy
of `hK.toMeasure` is equivalent to `InformationTheory.IsPureDP (EdgeAdjacent A) K ε`. -/
theorem isDiffPrivateMeasure_toMeasure_iff_isPureDP {V : Type*} [Fintype V] [DecidableEq V]
    {A : ℕ} {ε : ℝ} {K : SimpleGraph V → SimpleGraph V → ℝ}
    (hK : InformationTheory.IsDiscreteMarkovKernel K) :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε hK.toMeasure ↔
      InformationTheory.IsPureDP (EdgeAdjacent (V := V) A) K ε := by
  refine ⟨fun hDP ↦ ?_, fun hPure ↦ ⟨hK.toMeasure_isProbabilityMeasure, fun G G' hAdj S _ ↦ ?_⟩⟩
  · rw [InformationTheory.isPureDP_iff_pointwise]
    intro G G' hAdj H
    have hle := hDP.measureReal_le hAdj (measurableSet_singleton H)
    simpa [hK.measureReal_toMeasure_singleton] using hle
  · classical
    rw [InformationTheory.isPureDP_iff, InformationTheory.isApproxDP_iff] at hPure
    let F : Finset (SimpleGraph V) := S.toFinset
    have hF : (F : Set (SimpleGraph V)) = S := Set.coe_toFinset S
    rw [← hF, hK.measureReal_toMeasure_finset, hK.measureReal_toMeasure_finset]
    have hle := hPure hAdj F
    linarith

/-- Any `PMF`-valued mechanism on `SimpleGraph V` induces a real discrete Markov transition kernel
via `ENNReal.toReal`. -/
lemma isDiscreteMarkovKernel_pmfToReal {V : Type*} [Fintype V] [DecidableEq V]
    (M : SimpleGraph V → PMF (SimpleGraph V)) :
    InformationTheory.IsDiscreteMarkovKernel (fun G H ↦ (M G H).toReal) := by
  rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun G ↦ ?_⟩
  have htsum : ∑' H : SimpleGraph V, M G H = ∑ H : SimpleGraph V, M G H :=
    tsum_eq_sum fun H h ↦ absurd (Finset.mem_univ H) h
  rw [← ENNReal.toReal_sum fun H _ ↦ (M G).apply_ne_top H, ← htsum, (M G).tsum_coe,
    ENNReal.toReal_one]

/-- Bridge between measure-valued differential privacy of a `PMF`-valued graph mechanism
`fun G ↦ (M G).toMeasure` and discrete pure differential privacy `InformationTheory.IsPureDP`. -/
theorem isDiffPrivateMeasure_pmf_iff_isPureDP {V : Type*} [Fintype V]
    {A : ℕ} {ε : ℝ} {M : SimpleGraph V → PMF (SimpleGraph V)} :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (fun G ↦ (M G).toMeasure) ↔
      InformationTheory.IsPureDP (EdgeAdjacent (V := V) A) (fun G H ↦ (M G H).toReal) ε := by
  classical
  have hK := isDiscreteMarkovKernel_pmfToReal M
  have hEq : hK.toMeasure = fun G ↦ (M G).toMeasure := by
    ext G S _
    have hF : (S.toFinset : Set (SimpleGraph V)) = S := Set.coe_toFinset S
    rw [← hF, hK.toMeasure_apply, PMF.toMeasure_apply_finset, PMF.toMeasure_apply_finset]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [(hK G).toPMF_apply, ENNReal.ofReal_toReal ((M G).apply_ne_top H)]
  rw [← hEq]
  exact isDiffPrivateMeasure_toMeasure_iff_isPureDP hK

/-- Pointwise mass characterization of `IsDiffPrivateMeasure` for `PMF`-valued graph mechanisms. -/
theorem isDiffPrivateMeasure_pmf_iff_pointwise {V : Type*} [Fintype V]
    {A : ℕ} {ε : ℝ} {M : SimpleGraph V → PMF (SimpleGraph V)} :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (fun G ↦ (M G).toMeasure) ↔
      ∀ ⦃G G' : SimpleGraph V⦄, EdgeAdjacent A G G' → ∀ H : SimpleGraph V,
        (M G H).toReal ≤ Real.exp ε * (M G' H).toReal := by
  rw [isDiffPrivateMeasure_pmf_iff_isPureDP, InformationTheory.isPureDP_iff_pointwise]

/-! #### Sequential / independent composition -/

private lemma prod_le_smul_exp_add {Θ₁ Θ₂ : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    {ε₁ ε₂ : ℝ} {P₁ Q₁ : Measure Θ₁} {P₂ Q₂ : Measure Θ₂}
    [SigmaFinite P₁] [SigmaFinite Q₁] [SigmaFinite P₂] [SigmaFinite Q₂]
    (h₁ : P₁ ≤ ENNReal.ofReal (Real.exp ε₁) • Q₁)
    (h₂ : P₂ ≤ ENNReal.ofReal (Real.exp ε₂) • Q₂) :
    P₁.prod P₂ ≤ ENNReal.ofReal (Real.exp (ε₁ + ε₂)) • (Q₁.prod Q₂) := by
  rw [Measure.le_iff]
  intro E hE
  have hstep₁ : (P₁.prod P₂) E ≤ ENNReal.ofReal (Real.exp ε₂) * (P₁.prod Q₂) E := by
    rw [Measure.prod_apply hE, Measure.prod_apply hE,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
    refine lintegral_mono fun x ↦ ?_
    simpa [smul_apply, smul_eq_mul] using h₂ (Prod.mk x ⁻¹' E)
  have hstep₂ : (P₁.prod Q₂) E ≤ ENNReal.ofReal (Real.exp ε₁) * (Q₁.prod Q₂) E := by
    rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hE,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hE)]
    refine lintegral_mono fun y ↦ ?_
    simpa [smul_apply, smul_eq_mul] using h₁ ((fun x ↦ (x, y)) ⁻¹' E)
  calc
    (P₁.prod P₂) E ≤
        ENNReal.ofReal (Real.exp ε₂) * (ENNReal.ofReal (Real.exp ε₁) * (Q₁.prod Q₂) E) :=
      hstep₁.trans (mul_le_mul_of_nonneg_left hstep₂ (by positivity))
    _ = (ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂)) * (Q₁.prod Q₂) E := by ring
    _ = (ENNReal.ofReal (Real.exp (ε₁ + ε₂)) • (Q₁.prod Q₂)) E := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add, smul_apply, smul_eq_mul]

private lemma tprod_le_smul_exp_sum {ι : Type*} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {P Q : ∀ i, Measure (Y i)} [∀ i, SigmaFinite (P i)] [∀ i, SigmaFinite (Q i)] {ε : ι → ℝ}
    (h : ∀ i, P i ≤ ENNReal.ofReal (Real.exp (ε i)) • Q i) :
    ∀ l : List ι,
      Measure.tprod l P ≤ ENNReal.ofReal (Real.exp ((l.map ε).sum)) • Measure.tprod l Q
  | [] => by
    rw [List.map_nil, List.sum_nil, Real.exp_zero, ENNReal.ofReal_one, one_smul]
    exact le_of_eq ((Measure.tprod_nil P).trans (Measure.tprod_nil Q).symm)
  | i :: l => by
    simp only [List.map_cons, List.sum_cons, Measure.tprod_cons]
    exact prod_le_smul_exp_add (h i) (tprod_le_smul_exp_sum h l)

/-- Binary independent composition of measure-valued differentially private mechanisms without any
symmetry hypothesis on $\mathrm{Adj}$. -/
theorem IsDiffPrivateMeasure.prod {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {Adj : D → D → Prop} {ε₁ ε₂ : ℝ} {M₁ : D → Measure Y₁} {M₂ : D → Measure Y₂}
    (h₁ : IsDiffPrivateMeasure Adj ε₁ M₁) (h₂ : IsDiffPrivateMeasure Adj ε₂ M₂) :
    IsDiffPrivateMeasure Adj (ε₁ + ε₂) (fun x ↦ (M₁ x).prod (M₂ x)) := by
  rw [isDiffPrivateMeasure_iff_ennreal]
  refine ⟨fun x ↦ ?_, fun x x' hx S _ ↦ ?_⟩
  · have _ := h₁.isProbabilityMeasure x
    have _ := h₂.isProbabilityMeasure x
    infer_instance
  · have _ := h₁.isProbabilityMeasure x
    have _ := h₁.isProbabilityMeasure x'
    have _ := h₂.isProbabilityMeasure x
    have _ := h₂.isProbabilityMeasure x'
    have hle := prod_le_smul_exp_add (h₁.le_smul hx) (h₂.le_smul hx) S
    simpa [smul_apply, smul_eq_mul] using hle

/-- Finite independent product composition for measure-valued $\varepsilon_i$-differentially private
mechanisms over any `Fintype` index set $\iota$ (requiring no symmetry assumption on
$\mathrm{Adj}$). -/
theorem IsDiffPrivateMeasure.pi {D ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {Adj : D → D → Prop} {ε : ι → ℝ}
    {M : ∀ i, D → Measure (Y i)} (hM : ∀ i, IsDiffPrivateMeasure Adj (ε i) (M i)) :
    IsDiffPrivateMeasure Adj (∑ i, ε i) (fun x ↦ Measure.pi fun i ↦ M i x) := by
  classical
  rw [isDiffPrivateMeasure_iff_ennreal]
  refine ⟨fun x ↦ ?_, fun x x' hx S hS ↦ ?_⟩
  · have _ : ∀ i, IsProbabilityMeasure (M i x) := fun i ↦ (hM i).isProbabilityMeasure x
    infer_instance
  · have _ : ∀ i, IsProbabilityMeasure (M i x) := fun i ↦ (hM i).isProbabilityMeasure x
    have _ : ∀ i, IsProbabilityMeasure (M i x') := fun i ↦ (hM i).isProbabilityMeasure x'
    have _ : Encodable ι := Fintype.toEncodable ι
    let f : List.TProd Y (Encodable.sortedUniv ι) → ∀ i, Y i :=
      List.TProd.elim' Encodable.mem_sortedUniv
    have hf : Measurable f := measurable_tProd_elim' Encodable.mem_sortedUniv
    have hsum : ∑ i, ε i = ((Encodable.sortedUniv ι).map ε).sum := by
      rw [← List.sum_toFinset ε (Encodable.sortedUniv_nodup ι), Encodable.sortedUniv_toFinset]
    rw [← Measure.pi'_eq_pi (fun i ↦ M i x), ← Measure.pi'_eq_pi (fun i ↦ M i x'), hsum]
    change Measure.map f (Measure.tprod (Encodable.sortedUniv ι) fun i ↦ M i x) S ≤
      ENNReal.ofReal (Real.exp ((Encodable.sortedUniv ι).map ε).sum) *
        Measure.map f (Measure.tprod (Encodable.sortedUniv ι) fun i ↦ M i x') S
    rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
    have htprod :=
      tprod_le_smul_exp_sum (fun i ↦ (hM i).le_smul hx) (Encodable.sortedUniv ι) (f ⁻¹' S)
    simpa [smul_apply, smul_eq_mul] using htprod

/-- Sequential / independent product composition of $k$ measure-valued mechanisms indexed by
`Fin k`: if each $M_i$ is $\varepsilon_i$-differentially private, their product tuple is
$(\sum_{i=1}^k \varepsilon_i)$-differentially private. -/
theorem isDiffPrivateMeasure_fin_pi {D : Type*} {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] {Adj : D → D → Prop} {ε : Fin k → ℝ}
    {M : ∀ i : Fin k, D → Measure (Y i)} (hM : ∀ i, IsDiffPrivateMeasure Adj (ε i) (M i)) :
    IsDiffPrivateMeasure Adj (∑ i : Fin k, ε i) (fun x ↦ Measure.pi fun i ↦ M i x) :=
  IsDiffPrivateMeasure.pi hM

/-- Sequential composition of mutually independent random-variable mechanisms on $(\Omega, P)$ over
a finite index type $\iota$. -/
theorem IsDiffPrivateRV.pi {D Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {Adj : D → D → Prop} {ε : ι → ℝ} {M : ∀ i, D → Ω → Y i}
    (hM : ∀ i, IsDiffPrivateRV P Adj (ε i) (M i))
    (hIndep : ∀ x, ProbabilityTheory.iIndepFun (fun i ω ↦ M i x ω) P) :
    IsDiffPrivateRV P Adj (∑ i, ε i) (fun x ω i ↦ M i x ω) := by
  have hm : ∀ i x, Measurable (M i x) := fun i x ↦ (hM i).measurable x
  have hmTuple : ∀ x, Measurable (fun ω i ↦ M i x ω) :=
    fun x ↦ Measurable.of_eval fun i ↦ hm i x
  rw [isDiffPrivateRV_iff_isDiffPrivateMeasure_map]
  refine ⟨hmTuple, ?_⟩
  have hMapEq : (fun x ↦ P.map (fun ω i ↦ M i x ω)) =
      fun x ↦ Measure.pi fun i ↦ P.map (M i x) := by
    ext x : 1
    exact (hIndep x).map_fun_eq_pi_map fun i ↦ (hm i x).aemeasurable
  rw [hMapEq]
  exact IsDiffPrivateMeasure.pi fun i ↦
    (isDiffPrivateRV_iff_isDiffPrivateMeasure_map.mp (hM i)).2

/-- Sequential composition of $k$ mutually independent random-variable mechanisms
$M_{[k]} = (M_1, \dots, M_k)$ indexed by `Fin k` on $(\Omega, P)$. -/
theorem isDiffPrivateRV_fin_pi {D Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    {Y : Fin k → Type*} [∀ i, MeasurableSpace (Y i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {Adj : D → D → Prop} {ε : Fin k → ℝ} {M : ∀ i : Fin k, D → Ω → Y i}
    (hM : ∀ i, IsDiffPrivateRV P Adj (ε i) (M i))
    (hIndep : ∀ x, ProbabilityTheory.iIndepFun (fun i ω ↦ M i x ω) P) :
    IsDiffPrivateRV P Adj (∑ i : Fin k, ε i) (fun x ω i ↦ M i x ω) :=
  IsDiffPrivateRV.pi hM hIndep

/-- Sequential composition of $k$ mutually independent graph edge-DP mechanisms on
`SimpleGraph V`. -/
theorem isDiffPrivateRV_graph_fin_pi {V Ω : Type*} [Fintype V] {k : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ} {ε : Fin k → ℝ}
    {M : Fin k → SimpleGraph V → Ω → SimpleGraph V}
    (hM : ∀ i, IsGraphEdgeDP P A (ε i) (M i))
    (hIndep : ∀ G, ProbabilityTheory.iIndepFun (fun i ω ↦ M i G ω) P) :
    IsDiffPrivateRV P (EdgeAdjacent A) (∑ i : Fin k, ε i) (fun G ω i ↦ M i G ω) := by
  have _ : IsProbabilityMeasure P := (hIndep ⊥).isProbabilityMeasure
  exact isDiffPrivateRV_fin_pi (fun i ↦ isGraphEdgeDP_iff_isDiffPrivateRV.mp (hM i)) hIndep

/-! #### Immunity to post-processing -/

/-- Measurable post-processing invariance for measure-valued pure differential privacy: if $M$ is
$\varepsilon$-differentially private and $h : Y \to Z$ is measurable, then
$x \mapsto (M x).\mathrm{map}\,h$ is $\varepsilon$-differentially private. -/
theorem IsDiffPrivateMeasure.map {D Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : D → D → Prop} {ε : ℝ} {M : D → Measure Y}
    (hM : IsDiffPrivateMeasure Adj ε M) {h : Y → Z} (hh : Measurable h) :
    IsDiffPrivateMeasure Adj ε (fun x ↦ (M x).map h) := by
  refine ⟨fun x ↦ ⟨?_⟩, fun x x' hx S hS ↦ ?_⟩
  · have _ := hM.isProbabilityMeasure x
    rw [Measure.map_apply hh MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · rw [map_measureReal_apply hh hS, map_measureReal_apply hh hS]
    exact hM.measureReal_le hx (hh hS)

/-- Measurable post-processing invariance for random-variable differential privacy: if $M$ is
$\varepsilon$-differentially private and $h : Y \to Z$ is measurable, then $h \circ M$ is
$\varepsilon$-differentially private. -/
theorem IsDiffPrivateRV.comp {D Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] {P : Measure Ω}
    {Adj : D → D → Prop} {ε : ℝ} {M : D → Ω → Y}
    (hM : IsDiffPrivateRV P Adj ε M) {h : Y → Z} (hh : Measurable h) :
    IsDiffPrivateRV P Adj ε (fun x ω ↦ h (M x ω)) := by
  refine ⟨hM.isProbabilityMeasure, fun x ↦ hh.comp (hM.measurable x), fun x x' hx S hS ↦ ?_⟩
  exact hM.2.2 hx (h ⁻¹' S) (hh hS)

/-- Euclidean-vector specialization of immunity to post-processing on
$(\mathrm{Fin}\,n \to \mathbb{R}) \to \Omega \to (\mathrm{Fin}\,m \to \mathbb{R})$ composed with a
measurable map $h : (\mathrm{Fin}\,m \to \mathbb{R}) \to (\mathrm{Fin}\,p \to \mathbb{R})$. -/
theorem isDiffPrivateRV_postProcess_realVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m p : ℕ}
    {Adj : (Fin n → ℝ) → (Fin n → ℝ) → Prop} {ε : ℝ}
    {M : (Fin n → ℝ) → Ω → (Fin m → ℝ)} (hM : IsDiffPrivateRV P Adj ε M)
    {h : (Fin m → ℝ) → (Fin p → ℝ)} (hh : Measurable h) :
    IsDiffPrivateRV P Adj ε (fun x ω ↦ h (M x ω)) :=
  hM.comp hh

/-- Arbitrary-function post-processing on finite graphs (measure version): for **any** function
$h : \mathrm{SimpleGraph}\,V \to Z$ into any measurable space $Z$ (requiring no measurability
assumption on $h$), pushing forward an edge-differentially private graph distribution by $h$
preserves $\varepsilon$-differential privacy. -/
theorem IsDiffPrivateMeasure.postProcess_graph {V Z : Type*} [Fintype V] [MeasurableSpace Z]
    {A : ℕ} {ε : ℝ} {μ : SimpleGraph V → Measure (SimpleGraph V)}
    (hμ : IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε μ) (h : SimpleGraph V → Z) :
    IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (fun G ↦ (μ G).map h) :=
  hμ.map Measurable.of_discrete

/-- Arbitrary-function post-processing on finite graphs (random-variable version): if
$M : \mathrm{SimpleGraph}\,V \to \Omega \to \mathrm{SimpleGraph}\,V$ satisfies `IsGraphEdgeDP`, then
for **any** post-processing function $h : \mathrm{SimpleGraph}\,V \to Z$ into any measurable space
$Z$ (requiring no measurability assumption on $h$), $(G, \omega) \mapsto h(M(G, \omega))$ is
$\varepsilon$-differentially private. -/
theorem IsGraphEdgeDP.postProcess {V Ω Z : Type*} [Fintype V] [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {A : ℕ} {ε : ℝ}
    {M : SimpleGraph V → Ω → SimpleGraph V} (hM : IsGraphEdgeDP P A ε M)
    (h : SimpleGraph V → Z) :
    IsDiffPrivateRV P (EdgeAdjacent A) ε (fun G ω ↦ h (M G ω)) :=
  (isGraphEdgeDP_iff_isDiffPrivateRV.mp hM).comp Measurable.of_discrete

/-- Graph-to-graph arbitrary post-processing: composing an `IsGraphEdgeDP` mechanism with any
graph transformation $h : \mathrm{SimpleGraph}\,V \to \mathrm{SimpleGraph}\,V$ preserves
`IsGraphEdgeDP`. -/
theorem IsGraphEdgeDP.postProcess_graph {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ} {ε : ℝ}
    {M : SimpleGraph V → Ω → SimpleGraph V} (hM : IsGraphEdgeDP P A ε M)
    (h : SimpleGraph V → SimpleGraph V) :
    IsGraphEdgeDP P A ε (fun G ω ↦ h (M G ω)) :=
  isGraphEdgeDP_iff_isDiffPrivateRV.mpr (hM.postProcess h)

end DifferentialPrivacy

/-! ### 5. Utility function, global sensitivity, and exact sensitivity formula -/

section UtilityAndSensitivity

/-- Graph utility function $u(G, H) = -d_\Delta(E(G), E(H)) \in \mathbb{Z}$ measuring closeness of a
candidate output graph $H$ to a sensitive input graph $G$. -/
noncomputable def graphUtility {V : Type*} [Fintype V] (G H : SimpleGraph V) : ℤ :=
  -(frechetNikodymDist (edgeFinsetOf G) (edgeFinsetOf H) : ℤ)

/-- Unfolding formula for `graphUtility`. -/
lemma graphUtility_def {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphUtility G H = -(frechetNikodymDist (edgeFinsetOf G) (edgeFinsetOf H) : ℤ) := by rfl

/-- `graphUtility G H` equals the negated integer cast of `graphEdgeDist G H`. -/
lemma graphUtility_eq_neg_graphEdgeDist {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphUtility G H = -(graphEdgeDist G H : ℤ) := by rfl

/-- Symmetry of the graph utility function: $u(G, H) = u(H, G)$. -/
lemma graphUtility_comm {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphUtility G H = graphUtility H G := by
  rw [graphUtility_def, graphUtility_def, frechetNikodymDist_comm]

/-- Self-utility of any graph equals $0$: $u(G, G) = 0$. -/
@[simp]
lemma graphUtility_self {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphUtility G G = 0 := by
  simp [graphUtility_def]

/-- Graph utility is nonpositive for all $G, H$: $u(G, H) \le 0$. -/
lemma graphUtility_le_zero {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    graphUtility G H ≤ 0 := by
  rw [graphUtility_def]
  omega

/-- Graph utility achieves its maximum $0$ if and only if $H = G$. -/
lemma graphUtility_eq_zero_iff {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    graphUtility G H = 0 ↔ H = G := by
  rw [graphUtility_eq_neg_graphEdgeDist, neg_eq_zero, Nat.cast_eq_zero, graphEdgeDist_eq_zero_iff,
    eq_comm]

/-- Graph utility is strictly negative if and only if $H \ne G$. -/
lemma graphUtility_lt_zero_iff {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    graphUtility G H < 0 ↔ H ≠ G := by
  have hle := graphUtility_le_zero G H
  have heq := graphUtility_eq_zero_iff (G := G) (H := H)
  refine ⟨fun hlt hEq ↦ ?_, fun hne ↦ lt_of_le_of_ne hle fun h0 ↦ hne (heq.mp h0)⟩
  rw [hEq, graphUtility_self] at hlt
  omega

/-- Lower bound on graph utility: $-\binom{|V|}{2} \le u(G, H)$. -/
lemma neg_choose_two_le_graphUtility {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    -((Fintype.card V).choose 2 : ℤ) ≤ graphUtility G H := by
  rw [graphUtility_eq_neg_graphEdgeDist, neg_le_neg_iff]
  exact Nat.cast_le.mpr (graphEdgeDist_le_choose_two G H)

/-- At the complementary graph $H = G^{\mathrm{c}}$, utility attains $-\binom{|V|}{2}$. -/
@[simp]
lemma graphUtility_compl_right {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphUtility G Gᶜ = -((Fintype.card V).choose 2 : ℤ) := by
  rw [graphUtility_eq_neg_graphEdgeDist, graphEdgeDist_compl_right]

/-- Graph utility attains its global minimum $-\binom{|V|}{2}$ if and only if
$H = G^{\mathrm{c}}$. -/
theorem graphUtility_eq_neg_choose_two_iff {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    graphUtility G H = -((Fintype.card V).choose 2 : ℤ) ↔ H = Gᶜ := by
  rw [graphUtility_eq_neg_graphEdgeDist, neg_inj, Nat.cast_inj, graphEdgeDist_eq_choose_two_iff]

/-- Global sensitivity
$\Delta u = \max_{H \in \mathcal{G}_V} \max_{G_1, G_2 : \mathrm{Adj}(G_1, G_2) = 1}
|u(G_1, H) - u(G_2, H)|$ of the graph utility function under $A$-edge adjacency. -/
noncomputable def globalSensitivity (V : Type*) [Fintype V] (A : ℕ) : ℕ := by
  classical
  let S : Finset (SimpleGraph V × SimpleGraph V × SimpleGraph V) :=
    Finset.univ.filter fun t ↦ EdgeAdjacent A t.2.1 t.2.2
  have hne : S.Nonempty :=
    ⟨(⊥, ⊥, ⊥), Finset.mem_filter.mpr ⟨Finset.mem_univ _, edgeAdjacent_refl A ⊥⟩⟩
  exact S.sup' hne fun t ↦ (graphUtility t.2.1 t.1 - graphUtility t.2.2 t.1).natAbs

/-- Natural-number sensitivity bound: for all $A$-edge-adjacent $G_1, G_2$ and candidate $H$,
$|u(G_1, H) - u(G_2, H)| \le \Delta u$. -/
lemma natAbs_graphUtility_sub_le_globalSensitivity {V : Type*} [Fintype V] {A : ℕ}
    {G₁ G₂ : SimpleGraph V} (hAdj : EdgeAdjacent A G₁ G₂) (H : SimpleGraph V) :
    (graphUtility G₁ H - graphUtility G₂ H).natAbs ≤ globalSensitivity V A := by
  classical
  unfold globalSensitivity
  exact Finset.le_sup' (f := fun t : SimpleGraph V × SimpleGraph V × SimpleGraph V ↦
    (graphUtility t.2.1 t.1 - graphUtility t.2.2 t.1).natAbs)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (H, G₁, G₂), hAdj⟩)

/-- Existence of an $A$-edge-adjacent pair $(G_1, G_2)$ and output graph $H$ attaining
`globalSensitivity V A`. -/
lemma exists_eq_globalSensitivity (V : Type*) [Fintype V] (A : ℕ) :
    ∃ H G₁ G₂ : SimpleGraph V,
      EdgeAdjacent A G₁ G₂ ∧
        (graphUtility G₁ H - graphUtility G₂ H).natAbs = globalSensitivity V A := by
  classical
  let S : Finset (SimpleGraph V × SimpleGraph V × SimpleGraph V) :=
    Finset.univ.filter fun t ↦ EdgeAdjacent A t.2.1 t.2.2
  have hne : S.Nonempty :=
    ⟨(⊥, ⊥, ⊥), Finset.mem_filter.mpr ⟨Finset.mem_univ _, edgeAdjacent_refl A ⊥⟩⟩
  obtain ⟨⟨H, G₁, G₂⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup' hne
    (fun t : SimpleGraph V × SimpleGraph V × SimpleGraph V ↦
      (graphUtility t.2.1 t.1 - graphUtility t.2.2 t.1).natAbs)
  exact ⟨H, G₁, G₂, (Finset.mem_filter.mp hmem).2, heq.symm⟩

/-- Upper-bound universal property of `globalSensitivity V A`. -/
lemma globalSensitivity_le_iff {V : Type*} [Fintype V] {A k : ℕ} :
    globalSensitivity V A ≤ k ↔
      ∀ H G₁ G₂ : SimpleGraph V, EdgeAdjacent A G₁ G₂ →
        (graphUtility G₁ H - graphUtility G₂ H).natAbs ≤ k := by
  refine ⟨fun hle H G₁ G₂ hAdj ↦ (natAbs_graphUtility_sub_le_globalSensitivity hAdj H).trans hle,
    fun h ↦ ?_⟩
  obtain ⟨H, G₁, G₂, hAdj, heq⟩ := exists_eq_globalSensitivity V A
  rw [← heq]
  exact h H G₁ G₂ hAdj

/-- Integer absolute-difference bound for `graphUtility` on $A$-edge-adjacent graphs in terms of
`globalSensitivity V A`. -/
theorem abs_graphUtility_sub_le_globalSensitivity {V : Type*} [Fintype V] {A : ℕ}
    {G₁ G₂ : SimpleGraph V} (hAdj : EdgeAdjacent A G₁ G₂) (H : SimpleGraph V) :
    |graphUtility G₁ H - graphUtility G₂ H| ≤ (globalSensitivity V A : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact Nat.cast_le.mpr (natAbs_graphUtility_sub_le_globalSensitivity hAdj H)

/-- Exact `IsGreatest` characterization of `(globalSensitivity V A : ℤ)` as the maximum of
$|u(G_1, H) - u(G_2, H)|$ over all $H \in \mathcal{G}_V$ and $A$-edge-adjacent $G_1, G_2$. -/
theorem isGreatest_globalSensitivity (V : Type*) [Fintype V] (A : ℕ) :
    IsGreatest
      {z : ℤ | ∃ H G₁ G₂ : SimpleGraph V,
        EdgeAdjacent A G₁ G₂ ∧ z = |graphUtility G₁ H - graphUtility G₂ H|}
      (globalSensitivity V A : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, G₁, G₂, hAdj, heq⟩ := exists_eq_globalSensitivity V A
    refine ⟨H, G₁, G₂, hAdj, ?_⟩
    rw [← Int.natCast_natAbs, heq]
  · rintro z ⟨H, G₁, G₂, hAdj, rfl⟩
    exact abs_graphUtility_sub_le_globalSensitivity hAdj H

/-- Lipschitz bound of `graphUtility` with respect to Fréchet–Nikodym edge distance:
$|u(G_1, H) - u(G_2, H)| \le d_\Delta(E(G_1), E(G_2))$ for all graphs $G_1, G_2, H$. -/
theorem abs_graphUtility_sub_le_dist {V : Type*} [Fintype V] (G₁ G₂ H : SimpleGraph V) :
    |graphUtility G₁ H - graphUtility G₂ H| ≤
      (frechetNikodymDist (edgeFinsetOf G₁) (edgeFinsetOf G₂) : ℤ) := by
  have hsub :
      graphUtility G₁ H - graphUtility G₂ H =
        (frechetNikodymDist (edgeFinsetOf G₂) (edgeFinsetOf H) : ℤ) -
          (frechetNikodymDist (edgeFinsetOf G₁) (edgeFinsetOf H) : ℤ) := by
    simp only [graphUtility_def]
    ring
  rw [hsub, abs_sub_comm]
  exact abs_cast_frechetNikodymDist_sub_le (edgeFinsetOf G₁) (edgeFinsetOf G₂) (edgeFinsetOf H)

/-- Global sensitivity bound: for every finite vertex type $V$ and adjacency parameter
$A \in \mathbb{N}$, $\Delta u \le A$. -/
theorem globalSensitivity_le (V : Type*) [Fintype V] (A : ℕ) :
    globalSensitivity V A ≤ A := by
  rw [globalSensitivity_le_iff]
  intro H G₁ G₂ hAdj
  have h1 := abs_graphUtility_sub_le_dist G₁ G₂ H
  rw [← Int.natCast_natAbs, Nat.cast_le] at h1
  exact h1.trans hAdj

/-- `graphUtility` (cast to $\mathbb{R}$) has `InformationTheory.HasSensitivity` equal to
`(globalSensitivity V A : ℝ)` under `EdgeAdjacent A`. -/
theorem hasSensitivity_graphUtility_globalSensitivity (V : Type*) [Fintype V] (A : ℕ) :
    InformationTheory.HasSensitivity (EdgeAdjacent (V := V) A)
      (fun G H ↦ (graphUtility G H : ℝ)) (globalSensitivity V A : ℝ) := by
  rw [InformationTheory.hasSensitivity_iff]
  intro G₁ G₂ hAdj H
  exact_mod_cast abs_graphUtility_sub_le_globalSensitivity hAdj H

/-- `graphUtility` (cast to $\mathbb{R}$) has `InformationTheory.HasSensitivity` bounded by $A$
under `EdgeAdjacent A`. -/
theorem hasSensitivity_graphUtility (V : Type*) [Fintype V] (A : ℕ) :
    InformationTheory.HasSensitivity (EdgeAdjacent (V := V) A)
      (fun G H ↦ (graphUtility G H : ℝ)) (A : ℝ) := by
  rw [InformationTheory.hasSensitivity_iff]
  intro G₁ G₂ hAdj H
  have hle : |graphUtility G₁ H - graphUtility G₂ H| ≤ (A : ℤ) :=
    (abs_graphUtility_sub_le_globalSensitivity hAdj H).trans
      (Nat.cast_le.mpr (globalSensitivity_le V A))
  exact_mod_cast hle

/-- Exact value of the global sensitivity: $\Delta u = \min\bigl(A, \binom{|V|}{2}\bigr)$ for every
finite vertex type $V$ and adjacency parameter $A \in \mathbb{N}$. -/
theorem globalSensitivity_eq_min (V : Type*) [Fintype V] (A : ℕ) :
    globalSensitivity V A = min A ((Fintype.card V).choose 2) := by
  apply le_antisymm
  · refine le_min (globalSensitivity_le V A) ?_
    rw [globalSensitivity_le_iff]
    intro H G₁ G₂ _
    have h1 := abs_graphUtility_sub_le_dist G₁ G₂ H
    rw [← Int.natCast_natAbs, Nat.cast_le] at h1
    exact h1.trans (graphEdgeDist_le_choose_two G₁ G₂)
  · classical
    let k : ℕ := min A ((Fintype.card V).choose 2)
    have hk_le_card : k ≤ #(offDiagPairs V) := by
      rw [card_offDiagPairs]
      exact min_le_right A _
    obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.le_card_iff_exists_subset_card.mp hk_le_card
    let G₁ : SimpleGraph V := SimpleGraph.fromEdgeSet (E₀ : Set (Sym2 V))
    have hEdgeG₁ : edgeFinsetOf G₁ = E₀ := edgeFinsetOf_fromEdgeSet hE₀_sub
    have hAdj : EdgeAdjacent A G₁ ⊥ := by
      rw [edgeAdjacent_iff, hEdgeG₁, edgeFinsetOf_bot, frechetNikodymDist_empty_right, hE₀_card]
      exact min_le_left A _
    have hUtil : (graphUtility G₁ ⊥ - graphUtility (⊥ : SimpleGraph V) ⊥).natAbs = k := by
      rw [graphUtility_def, graphUtility_self, sub_zero, hEdgeG₁, edgeFinsetOf_bot,
        frechetNikodymDist_empty_right, Int.natAbs_neg, Int.natAbs_natCast, hE₀_card]
    change k ≤ globalSensitivity V A
    rw [← hUtil]
    exact natAbs_graphUtility_sub_le_globalSensitivity hAdj ⊥

/-- Whenever $A \le \binom{|V|}{2}$, the global sensitivity equals $A$. -/
theorem globalSensitivity_eq_of_le_choose_two {V : Type*} [Fintype V] {A : ℕ}
    (hA : A ≤ (Fintype.card V).choose 2) :
    globalSensitivity V A = A := by
  rw [globalSensitivity_eq_min, min_eq_left hA]

/-- The global sensitivity equals $A$ if and only if $A \le \binom{|V|}{2}$. -/
theorem globalSensitivity_eq_self_iff {V : Type*} [Fintype V] {A : ℕ} :
    globalSensitivity V A = A ↔ A ≤ (Fintype.card V).choose 2 := by
  rw [globalSensitivity_eq_min, min_eq_left_iff]

/-- For $|V| \ge 2$ and $A > 0$, the global sensitivity `globalSensitivity V A` is strictly
positive. -/
theorem globalSensitivity_pos {V : Type*} [Fintype V] {A : ℕ}
    (hV : 2 ≤ Fintype.card V) (hA : 0 < A) :
    0 < globalSensitivity V A := by
  rw [globalSensitivity_eq_min, lt_min_iff]
  exact ⟨hA, Nat.choose_pos hV⟩

end UtilityAndSensitivity

end Papers.arxiv_2509_25431
