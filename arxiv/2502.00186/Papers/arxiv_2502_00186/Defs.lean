module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vibhu Dalal, "Formalising Propositional
   Information via Implication Hypergraphs", arXiv:2502.00186, https://arxiv.org/abs/2502.00186.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Implication Hypergraphs and Propositional Information — Definitions

Core structures, adjacency matrices, propositional information systems, configuredness predicates,
hyperedge-reversal dualities, and concrete finite benchmarks for Vibhu Dalal, *Formalising
Propositional Information via Implication Hypergraphs* (`arXiv:2502.00186`), formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00186.DirectedHypergraph`: directed hypergraphs on a vertex type `V` whose
  hyperedges are pairs `(T, H')` of nonempty subsets of `V`, with projections `tail` and `head`,
  leaf sets `DirectedHypergraph.leafSet` and `DirectedHypergraph.sinkLeafSet`, and the
  hyperedge-reversal involution `DirectedHypergraph.reverse`.
- `Papers.arxiv_2502_00186.DirectedHypergraph.IsStrict`,
  `Papers.arxiv_2502_00186.DirectedHypergraph.IsMinimal`, and
  `Papers.arxiv_2502_00186.DirectedHypergraph.IsMinimalStrict`: strictness, minimality, and their
  conjunction, with finite constructors (`DirectedHypergraph.ofFinset`) and single-vertex lemmas.
- `Papers.arxiv_2502_00186.ImplicationHypergraph`: directed hypergraphs equipped with a logical
  interpretation `prop : V → Ω → Prop` over a model space `Ω`, together with the canonical
  closed-subset realization `DirectedHypergraph.toImplicationHypergraph` on
  `DirectedHypergraph.ClosedModel`.
- `Papers.arxiv_2502_00186.section2Example` and `Papers.arxiv_2502_00186.transitiveTriangle`:
  three-vertex benchmarks witnessing minimal strictness and failure of minimality via a shortcut.
- `Papers.arxiv_2502_00186.DirectedHypergraph.adjMatrix` and
  `Papers.arxiv_2502_00186.DirectedHypergraph.tailAdjMatrix`: head-normalized and tail-normalized
  adjacency matrices on finite vertex types, swapped under `DirectedHypergraph.reverse`.
- `Papers.arxiv_2502_00186.DirectedHypergraph.IsPropInfoSolution`,
  `Papers.arxiv_2502_00186.DirectedHypergraph.IsWellDefined`,
  `Papers.arxiv_2502_00186.DirectedHypergraph.propInfo`, and
  `Papers.arxiv_2502_00186.DirectedHypergraph.IsConfigured` (along with tail-normalized duals and
  `ImplicationHypergraph` lifts): implicit propositional information equations, unique solvability,
  canonical solution vectors, and strict positivity on all vertices.

## Source correspondence

- `\label{def:hypergraph}` (Hypergraph): `DirectedHypergraph`, `tail`, `head`,
  `DirectedHypergraph.leafSet`, `DirectedHypergraph.sinkLeafSet`, `DirectedHypergraph.ofFinset`.
- Inline three-vertex example (`main.tex`, line 92): `section2Example`.
- `\label{def:implication_hypergraph}` (Implication Hypergraph, Strict Implication Hypergraph, and
  Minimal Implication Hypergraph; duplicated label in `main.tex`): `ImplicationHypergraph`,
  `DirectedHypergraph.ClosedModel`, `DirectedHypergraph.toImplicationHypergraph`,
  `DirectedHypergraph.IsStrict`, `DirectedHypergraph.IsMinimal`,
  `DirectedHypergraph.IsMinimalStrict`, and their `ImplicationHypergraph` lifts.
- Non-minimal three-vertex benchmark (`main.tex`, line 140 / Figure 2): `transitiveTriangle`.
- `\label{def:prop_info}` (Adjacency Matrix and Propositional Information; duplicated label in
  `main.tex`): `DirectedHypergraph.headEdges`, `DirectedHypergraph.tailEdges`,
  `DirectedHypergraph.adjMatrix`, `DirectedHypergraph.tailAdjMatrix`, `onesVec`,
  `DirectedHypergraph.leafVec`, `DirectedHypergraph.sinkLeafVec`,
  `DirectedHypergraph.IsPropInfoSolution`, `DirectedHypergraph.IsWellDefined`,
  `DirectedHypergraph.propInfo`, and their `ImplicationHypergraph` lifts.
- `\label{def:rep}` (Configured Implication Hypergraph): `DirectedHypergraph.IsConfigured`,
  `DirectedHypergraph.IsTailConfigured`, `ImplicationHypergraph.IsConfigured`,
  `ImplicationHypergraph.IsTailConfigured`.

## Formalization Notes

In `arXiv:2502.00186`, the motivating principles in Section 3 describe propositional information
accumulating at premises from implied conclusions with equal tail-sharing weights `1 / |t(e)|`,
whereas the formal matrix equation indexes rows by head membership
`E_i = {e ∈ E | p_i ∈ h(e)}` with weights `1 / |h(e)|` and leaf set
`L(H) = {v | ∀ e ∈ E, v ∉ h(e)}`. Both conventions are formalized here and linked cleanly by the
hyperedge-reversal involution `DirectedHypergraph.reverse`.
-/

public section

namespace Papers.arxiv_2502_00186

/-! ### Directed hypergraphs, leaf sets, and hyperedge reversal -/

/-- A directed hypergraph on a vertex type `V`, whose hyperedges are ordered pairs `(T, H')` of
nonempty subsets of `V` representing tail (source) and head (target) vertex sets. -/
@[ext]
structure DirectedHypergraph (V : Type*) where
  /-- The set of directed hyperedges `(T, H')` with `T, H' ⊆ V`. -/
  edges : Set (Set V × Set V)
  /-- Every hyperedge has a nonempty tail set. -/
  tail_nonempty : ∀ ⦃e⦄, e ∈ edges → e.1.Nonempty
  /-- Every hyperedge has a nonempty head set. -/
  head_nonempty : ∀ ⦃e⦄, e ∈ edges → e.2.Nonempty

/-- The tail (source vertex set) of a directed hyperedge `e = (T, H')`. -/
def tail {V : Type*} (e : Set V × Set V) : Set V := e.1

theorem tail_def (V : Type*) : tail (V := V) = Prod.fst := by rfl
@[simp, grind =] theorem tail_apply {V : Type*} (e : Set V × Set V) : tail e = e.1 := by rfl

/-- The head (target vertex set) of a directed hyperedge `e = (T, H')`. -/
def head {V : Type*} (e : Set V × Set V) : Set V := e.2

theorem head_def (V : Type*) : head (V := V) = Prod.snd := by rfl
@[simp, grind =] theorem head_apply {V : Type*} (e : Set V × Set V) : head e = e.2 := by rfl

/-- The constant vector of all ones on a vertex type `V`. -/
def onesVec (V : Type*) : V → ℝ := fun _ ↦ 1

theorem onesVec_def (V : Type*) : onesVec V = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem onesVec_apply {V : Type*} (i : V) : onesVec V i = 1 := by rfl

namespace DirectedHypergraph

section Basic

variable {V : Type*}

/-- The set of leaf vertices of `H` under the head-indexed convention, consisting of vertices that
do not appear in the head of any hyperedge of `H`. -/
def leafSet (H : DirectedHypergraph V) : Set V := {v | ∀ e ∈ H.edges, v ∉ e.2}

theorem leafSet_def (H : DirectedHypergraph V) : H.leafSet = {v | ∀ e ∈ H.edges, v ∉ e.2} := by rfl

@[simp, grind =] theorem mem_leafSet_iff {H : DirectedHypergraph V} {v : V} :
    v ∈ H.leafSet ↔ ∀ e ∈ H.edges, v ∉ e.2 := Iff.rfl

theorem notMem_leafSet_iff {H : DirectedHypergraph V} {v : V} :
    v ∉ H.leafSet ↔ ∃ e ∈ H.edges, v ∈ e.2 := by simp [mem_leafSet_iff]

/-- The set of out-degree-zero (sink) leaf vertices of `H` under the tail-indexed convention,
consisting of vertices that do not appear in the tail of any hyperedge of `H`. -/
def sinkLeafSet (H : DirectedHypergraph V) : Set V := {v | ∀ e ∈ H.edges, v ∉ e.1}

theorem sinkLeafSet_def (H : DirectedHypergraph V) :
    H.sinkLeafSet = {v | ∀ e ∈ H.edges, v ∉ e.1} := by rfl

@[simp, grind =] theorem mem_sinkLeafSet_iff {H : DirectedHypergraph V} {v : V} :
    v ∈ H.sinkLeafSet ↔ ∀ e ∈ H.edges, v ∉ e.1 := Iff.rfl

theorem notMem_sinkLeafSet_iff {H : DirectedHypergraph V} {v : V} :
    v ∉ H.sinkLeafSet ↔ ∃ e ∈ H.edges, v ∈ e.1 := by simp [mem_sinkLeafSet_iff]

/-- Reverses every directed hyperedge `(T, H')` of `H` to `(H', T)`. -/
def reverse (H : DirectedHypergraph V) : DirectedHypergraph V where
  edges := {e | (e.2, e.1) ∈ H.edges}
  tail_nonempty _ he := H.head_nonempty he
  head_nonempty _ he := H.tail_nonempty he

theorem reverse_def (H : DirectedHypergraph V) :
    H.reverse = ⟨{e | (e.2, e.1) ∈ H.edges},
      fun _ he ↦ H.head_nonempty he, fun _ he ↦ H.tail_nonempty he⟩ := by rfl

theorem edges_reverse (H : DirectedHypergraph V) :
    H.reverse.edges = {e | (e.2, e.1) ∈ H.edges} := by rfl

@[simp, grind =] theorem mem_edges_reverse_iff {H : DirectedHypergraph V} {e : Set V × Set V} :
    e ∈ H.reverse.edges ↔ (e.2, e.1) ∈ H.edges := Iff.rfl

theorem pair_mem_edges_reverse_iff {H : DirectedHypergraph V} {T H' : Set V} :
    (T, H') ∈ H.reverse.edges ↔ (H', T) ∈ H.edges := Iff.rfl

@[simp, grind =] theorem reverse_reverse (H : DirectedHypergraph V) : H.reverse.reverse = H := by
  ext ⟨T, H'⟩; simp

@[simp, grind =] theorem leafSet_reverse (H : DirectedHypergraph V) :
    H.reverse.leafSet = H.sinkLeafSet := by
  ext v
  simp only [mem_leafSet_iff, mem_edges_reverse_iff, mem_sinkLeafSet_iff, Prod.forall]
  exact ⟨fun h T H' he ↦ h H' T he, fun h T H' he ↦ h H' T he⟩

@[simp, grind =] theorem sinkLeafSet_reverse (H : DirectedHypergraph V) :
    H.reverse.sinkLeafSet = H.leafSet := by rw [← leafSet_reverse, reverse_reverse]

/-! ### Strictness, minimality, and finite constructors -/

/-- A directed hypergraph is strict if it contains no symmetric pair of singleton hyperedges. -/
def IsStrict (H : DirectedHypergraph V) : Prop :=
  ∀ v w : V, ({v}, {w}) ∈ H.edges → ({w}, {v}) ∉ H.edges

theorem isStrict_def (H : DirectedHypergraph V) :
    H.IsStrict = ∀ v w : V, ({v}, {w}) ∈ H.edges → ({w}, {v}) ∉ H.edges := by rfl

theorem isStrict_iff {H : DirectedHypergraph V} :
    H.IsStrict ↔ ∀ v w : V, ({v}, {w}) ∈ H.edges → ({w}, {v}) ∉ H.edges := Iff.rfl

@[simp, grind =] theorem isStrict_reverse_iff {H : DirectedHypergraph V} :
    H.reverse.IsStrict ↔ H.IsStrict := by
  simp only [isStrict_iff, mem_edges_reverse_iff]
  exact ⟨fun h v w hvw hwv ↦ h w v hvw hwv, fun h v w hvw hwv ↦ h w v hvw hwv⟩

/-- A directed hypergraph is minimal if it has no singleton self-loops, no singleton edge `(v, u)`
shortcuts a nontrivial directed path of singleton edges from `v` to `u`, and no hyperedge tail is
a proper subset of another hyperedge tail sharing the same head. -/
def IsMinimal (H : DirectedHypergraph V) : Prop :=
  (∀ v : V, ({v}, {v}) ∉ H.edges) ∧
    (∀ v u : V,
      Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) v u →
        ({v}, {u}) ∉ H.edges) ∧
    (∀ ⦃T T' H' : Set V⦄, (T, H') ∈ H.edges → T ⊂ T' → (T', H') ∉ H.edges)

theorem isMinimal_def (H : DirectedHypergraph V) :
    H.IsMinimal =
      ((∀ v : V, ({v}, {v}) ∉ H.edges) ∧
        (∀ v u : V,
          Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) v u →
            ({v}, {u}) ∉ H.edges) ∧
        (∀ ⦃T T' H' : Set V⦄, (T, H') ∈ H.edges → T ⊂ T' → (T', H') ∉ H.edges)) := by rfl

theorem isMinimal_iff {H : DirectedHypergraph V} :
    H.IsMinimal ↔
      (∀ v : V, ({v}, {v}) ∉ H.edges) ∧
        (∀ v u : V,
          Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) v u →
            ({v}, {u}) ∉ H.edges) ∧
        (∀ ⦃T T' H' : Set V⦄, (T, H') ∈ H.edges → T ⊂ T' → (T', H') ∉ H.edges) := Iff.rfl

theorem IsMinimal.irrefl {H : DirectedHypergraph V} (h : H.IsMinimal) (v : V) :
    ({v}, {v}) ∉ H.edges := h.1 v

theorem IsMinimal.no_shortcut {H : DirectedHypergraph V} (h : H.IsMinimal) {v u : V}
    (hp : Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) v u) :
    ({v}, {u}) ∉ H.edges := h.2.1 v u hp

theorem IsMinimal.no_proper_superset_tail {H : DirectedHypergraph V} (h : H.IsMinimal)
    {T T' H' : Set V} (he : (T, H') ∈ H.edges) (hsub : T ⊂ T') :
    (T', H') ∉ H.edges := h.2.2 he hsub

private lemma transGen_first_step {r : V → V → Prop} {a b : V} (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h with
  | single hab => exact Or.inl hab
  | tail _ hbc ih =>
    rcases ih with hab | ⟨c, hac, hcb⟩
    · exact Or.inr ⟨_, hab, Relation.TransGen.single hbc⟩
    · exact Or.inr ⟨c, hac, Relation.TransGen.tail hcb hbc⟩

/-- Unwinds the first step of a nontrivial singleton path to verify absence of singleton shortcuts
from a condition on distinct intermediate neighbors `w` of `v`. -/
theorem no_shortcut_of_forall_composable {H : DirectedHypergraph V}
    (hirrefl : ∀ v : V, ({v}, {v}) ∉ H.edges)
    (hstep : ∀ v w u : V, ({v}, {u}) ∈ H.edges → v ≠ w → w ≠ u → ({v}, {w}) ∈ H.edges →
      ¬ Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) w u)
    (v u : V)
    (hp : Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) v u) :
    ({v}, {u}) ∉ H.edges := by
  intro hvu
  rcases transGen_first_step hp with ⟨hneq, -⟩ | ⟨w, ⟨hneq, hvw⟩, hwu⟩
  · exact hneq ⟨rfl, rfl⟩
  · have hvw_ne : v ≠ w := by rintro rfl; exact hirrefl v hvw
    exact hstep v w u hvu hvw_ne (fun h_eq ↦ hneq ⟨rfl, h_eq⟩) hvw hwu

/-- Convenience constructor for `DirectedHypergraph.IsMinimal` checking absence of shortcuts only
on pairs `(v, u)` that actually form singleton hyperedges. -/
theorem IsMinimal.of_criteria {H : DirectedHypergraph V}
    (hirrefl : ∀ v : V, ({v}, {v}) ∉ H.edges)
    (hshort : ∀ v u : V, ({v}, {u}) ∈ H.edges → v ≠ u →
      ∀ w : V, v ≠ w → w ≠ u → ({v}, {w}) ∈ H.edges →
        ¬ Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) w u)
    (hsub : ∀ ⦃T T' H' : Set V⦄, (T, H') ∈ H.edges → T ⊂ T' → (T', H') ∉ H.edges) :
    H.IsMinimal := by
  refine ⟨hirrefl, no_shortcut_of_forall_composable hirrefl fun v w u hvu hvw hwu hvw_e ↦ ?_, hsub⟩
  have hvu_ne : v ≠ u := by rintro rfl; exact hirrefl v hvu
  exact hshort v u hvu hvu_ne w hvw hwu hvw_e

/-- Sufficient criterion for `DirectedHypergraph.IsMinimal` when the hypergraph has no three-step
walk of singleton hyperedges and no composable pair of singleton hyperedges forms a shortcut. -/
theorem IsMinimal.of_no_three_step {H : DirectedHypergraph V}
    (hirrefl : ∀ v : V, ({v}, {v}) ∉ H.edges)
    (h2 : ∀ v w u : V, ({v}, {w}) ∈ H.edges → ({w}, {u}) ∈ H.edges → ({v}, {u}) ∉ H.edges)
    (h3 : ∀ v w x y : V, ({v}, {w}) ∈ H.edges → ({w}, {x}) ∈ H.edges → ({x}, {y}) ∉ H.edges)
    (hsub : ∀ ⦃T T' H' : Set V⦄, (T, H') ∈ H.edges → T ⊂ T' → (T', H') ∉ H.edges) :
    H.IsMinimal := by
  refine IsMinimal.of_criteria hirrefl (fun v u hvu _ w _ _ hvw hwu ↦ ?_) hsub
  rcases transGen_first_step hwu with ⟨-, hwu_e⟩ | ⟨x, ⟨-, hwx⟩, hxu⟩
  · exact h2 v w u hvw hwu_e hvu
  · rcases transGen_first_step hxu with ⟨-, hxu_e⟩ | ⟨y, ⟨-, hxy⟩, -⟩
    · exact h3 v w x u hvw hwx hxu_e
    · exact h3 v w x y hvw hwx hxy

/-- A directed hypergraph is minimal strict if it is both minimal and strict. -/
def IsMinimalStrict (H : DirectedHypergraph V) : Prop := H.IsMinimal ∧ H.IsStrict

theorem isMinimalStrict_def (H : DirectedHypergraph V) :
    H.IsMinimalStrict = (H.IsMinimal ∧ H.IsStrict) := by rfl

@[simp, grind =] theorem isMinimalStrict_iff {H : DirectedHypergraph V} :
    H.IsMinimalStrict ↔ H.IsMinimal ∧ H.IsStrict := Iff.rfl

theorem IsMinimalStrict.isMinimal {H : DirectedHypergraph V} (h : H.IsMinimalStrict) :
    H.IsMinimal := h.1
theorem IsMinimalStrict.isStrict {H : DirectedHypergraph V} (h : H.IsMinimalStrict) :
    H.IsStrict := h.2

/-- Every minimal directed hypergraph on a subsingleton vertex type has an empty hyperedge set. -/
theorem edges_eq_empty_of_subsingleton [Subsingleton V] {H : DirectedHypergraph V}
    (hH : H.IsMinimal) : H.edges = ∅ := by
  ext ⟨T, H'⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  rcases H.tail_nonempty he with ⟨v, hv⟩
  rcases H.head_nonempty he with ⟨w, hw⟩
  have hT : T = {v} := by ext x; simp [Subsingleton.elim x v, hv]
  have hH' : H' = {v} := by
    ext x; rcases Subsingleton.elim w v with rfl; simp [Subsingleton.elim x w, hw]
  subst hT hH'
  exact hH.irrefl v he

/-- Every vertex of a minimal directed hypergraph on a subsingleton vertex type is a leaf vertex. -/
theorem mem_leafSet_of_subsingleton [Subsingleton V] {H : DirectedHypergraph V}
    (hH : H.IsMinimal) (v : V) : v ∈ H.leafSet := by
  simp [mem_leafSet_iff, edges_eq_empty_of_subsingleton hH]

/-- Every vertex of a minimal directed hypergraph on a subsingleton vertex type is a sink leaf. -/
theorem mem_sinkLeafSet_of_subsingleton [Subsingleton V] {H : DirectedHypergraph V}
    (hH : H.IsMinimal) (v : V) : v ∈ H.sinkLeafSet := by
  simp [mem_sinkLeafSet_iff, edges_eq_empty_of_subsingleton hH]

/-- Constructs a `DirectedHypergraph` from a `Finset` of pairs of nonempty finite vertex sets. -/
def ofFinset (edges : Finset (Finset V × Finset V))
    (hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty) : DirectedHypergraph V where
  edges := (fun e : Finset V × Finset V ↦ ((e.1 : Set V), (e.2 : Set V))) ''
    (edges : Set (Finset V × Finset V))
  tail_nonempty := by rintro _ ⟨e, he, rfl⟩; exact Finset.coe_nonempty.mpr (hne e he).1
  head_nonempty := by rintro _ ⟨e, he, rfl⟩; exact Finset.coe_nonempty.mpr (hne e he).2

theorem ofFinset_def (edges : Finset (Finset V × Finset V))
    (hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty) :
    (ofFinset edges hne).edges =
      (fun e : Finset V × Finset V ↦ ((e.1 : Set V), (e.2 : Set V))) ''
        (edges : Set (Finset V × Finset V)) := by rfl

@[simp, grind =] theorem pair_coe_mem_edges_ofFinset_iff {edges : Finset (Finset V × Finset V)}
    {hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty} {T H' : Finset V} :
    ((T : Set V), (H' : Set V)) ∈ (ofFinset edges hne).edges ↔ (T, H') ∈ edges := by
  simp [ofFinset]

@[simp, grind =] theorem pair_singleton_mem_edges_ofFinset_iff
    {edges : Finset (Finset V × Finset V)}
    {hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty} {v w : V} :
    (({v} : Set V), ({w} : Set V)) ∈ (ofFinset edges hne).edges ↔ ({v}, {w}) ∈ edges := by
  simpa using pair_coe_mem_edges_ofFinset_iff (edges := edges) (hne := hne) (T := {v}) (H' := {w})

theorem mem_leafSet_ofFinset_iff {edges : Finset (Finset V × Finset V)}
    {hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty} {v : V} :
    v ∈ (ofFinset edges hne).leafSet ↔ ∀ e ∈ edges, v ∉ e.2 := by
  refine ⟨fun h e he hv ↦ h (e.1, e.2) ⟨e, he, rfl⟩ (Finset.mem_coe.mpr hv), ?_⟩
  rintro h _ ⟨e, he, rfl⟩ hv; exact h e he (Finset.mem_coe.mp hv)

theorem mem_sinkLeafSet_ofFinset_iff {edges : Finset (Finset V × Finset V)}
    {hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty} {v : V} :
    v ∈ (ofFinset edges hne).sinkLeafSet ↔ ∀ e ∈ edges, v ∉ e.1 := by
  refine ⟨fun h e he hv ↦ h (e.1, e.2) ⟨e, he, rfl⟩ (Finset.mem_coe.mpr hv), ?_⟩
  rintro h _ ⟨e, he, rfl⟩ hv; exact h e he (Finset.mem_coe.mp hv)

theorem isStrict_ofFinset_iff {edges : Finset (Finset V × Finset V)}
    {hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty} :
    (ofFinset edges hne).IsStrict ↔ ∀ v w : V, ({v}, {w}) ∈ edges → ({w}, {v}) ∉ edges := by
  simp [IsStrict]

theorem isMinimal_ofFinset_iff {edges : Finset (Finset V × Finset V)}
    {hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty} :
    (ofFinset edges hne).IsMinimal ↔
      (∀ v : V, ({v}, {v}) ∉ edges) ∧
        (∀ v u : V, ({v}, {u}) ∈ edges →
          ¬ Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ edges) v u) ∧
        (∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.2 = e₂.2 → ¬ (e₁.1 ⊂ e₂.1)) := by
  simp only [IsMinimal, pair_singleton_mem_edges_ofFinset_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun h v u hvu hp ↦ h v u hp hvu, fun h v u hp hvu ↦ h v u hvu hp⟩
  · constructor
    · intro h e₁ he₁ e₂ he₂ hhead hssub
      have he₁' : ((e₁.1 : Set V), (e₁.2 : Set V)) ∈ (ofFinset edges hne).edges := by
        simpa using he₁
      have he₂' : ((e₂.1 : Set V), (e₁.2 : Set V)) ∈ (ofFinset edges hne).edges := by
        rw [hhead]; simpa using he₂
      exact h he₁' (Finset.coe_ssubset.mpr hssub) he₂'
    · rintro h _ _ _ ⟨e₁, he₁, hEq₁⟩ hssub ⟨e₂, he₂, hEq₂⟩
      rcases Prod.mk.inj hEq₁ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hEq₂ with ⟨rfl, hhead⟩
      exact h e₁ he₁ e₂ he₂ (Finset.coe_inj.mp hhead.symm) (Finset.coe_ssubset.mp hssub)

end Basic

end DirectedHypergraph

/-! ### Implication hypergraphs and canonical closed-set realization -/

/-- An implication hypergraph over a model space `Ω` and vertex type `V`: a directed hypergraph
together with an interpretation `prop : V → Ω → Prop` such that for every hyperedge `(T, H')` and
model `ω : Ω`, satisfaction of all propositions in `T` implies satisfaction of all propositions in
`H'`. -/
structure ImplicationHypergraph (Ω : Type*) (V : Type*) extends DirectedHypergraph V where
  /-- Assignment of a proposition over the model space `Ω` to each vertex of `V`. -/
  prop : V → Ω → Prop
  /-- Soundness of every hyperedge as a logical entailment across all models `ω : Ω`. -/
  valid : ∀ ⦃e⦄, e ∈ edges → ∀ ω : Ω, (∀ p ∈ e.1, prop p ω) → ∀ q ∈ e.2, prop q ω

namespace DirectedHypergraph

/-- The canonical model space of subsets of `V` closed under every hyperedge of `G`. -/
abbrev ClosedModel {V : Type*} (G : DirectedHypergraph V) : Type _ :=
  {S : Set V // ∀ e ∈ G.edges, e.1 ⊆ S → e.2 ⊆ S}

theorem closedModel_def {V : Type*} (G : DirectedHypergraph V) :
    G.ClosedModel = {S : Set V // ∀ e ∈ G.edges, e.1 ⊆ S → e.2 ⊆ S} := by rfl

/-- Canonical realization of any directed hypergraph `G` as an `ImplicationHypergraph` over its
space `G.ClosedModel` of hyperedge-closed vertex subsets. -/
def toImplicationHypergraph {V : Type*} (G : DirectedHypergraph V) :
    ImplicationHypergraph G.ClosedModel V where
  toDirectedHypergraph := G
  prop v S := v ∈ S.1
  valid _ he S hT _ hq := S.2 _ he hT hq

theorem toImplicationHypergraph_def {V : Type*} (G : DirectedHypergraph V) :
    G.toImplicationHypergraph =
      { toDirectedHypergraph := G, prop := fun v S ↦ v ∈ S.1,
        valid := fun _ he S hT _ hq ↦ S.2 _ he hT hq } := by rfl

@[simp, grind =] theorem toImplicationHypergraph_toDirectedHypergraph {V : Type*}
    (G : DirectedHypergraph V) : G.toImplicationHypergraph.toDirectedHypergraph = G := by rfl

@[simp, grind =] theorem toImplicationHypergraph_prop {V : Type*} (G : DirectedHypergraph V)
    (v : V) (S : G.ClosedModel) : G.toImplicationHypergraph.prop v S ↔ v ∈ S.1 := Iff.rfl

end DirectedHypergraph

namespace ImplicationHypergraph

section Structural

variable {Ω V : Type*}

/-- The head-indexed leaf vertex set of an implication hypergraph. -/
def leafSet (H : ImplicationHypergraph Ω V) : Set V := H.toDirectedHypergraph.leafSet
theorem leafSet_def (H : ImplicationHypergraph Ω V) :
    H.leafSet = H.toDirectedHypergraph.leafSet := by rfl
@[simp, grind =] theorem leafSet_toDirectedHypergraph (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.leafSet = H.leafSet := by rfl
@[simp, grind =] theorem mem_leafSet_iff {H : ImplicationHypergraph Ω V} {v : V} :
    v ∈ H.leafSet ↔ ∀ e ∈ H.edges, v ∉ e.2 := Iff.rfl

/-- The tail-indexed sink leaf vertex set of an implication hypergraph. -/
def sinkLeafSet (H : ImplicationHypergraph Ω V) : Set V := H.toDirectedHypergraph.sinkLeafSet
theorem sinkLeafSet_def (H : ImplicationHypergraph Ω V) :
    H.sinkLeafSet = H.toDirectedHypergraph.sinkLeafSet := by rfl
@[simp, grind =] theorem sinkLeafSet_toDirectedHypergraph (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.sinkLeafSet = H.sinkLeafSet := by rfl
@[simp, grind =] theorem mem_sinkLeafSet_iff {H : ImplicationHypergraph Ω V} {v : V} :
    v ∈ H.sinkLeafSet ↔ ∀ e ∈ H.edges, v ∉ e.1 := Iff.rfl

/-- An implication hypergraph is strict if its underlying directed hypergraph has no symmetric
pair of singleton hyperedges. -/
def IsStrict (H : ImplicationHypergraph Ω V) : Prop := H.toDirectedHypergraph.IsStrict
theorem isStrict_def (H : ImplicationHypergraph Ω V) :
    H.IsStrict = H.toDirectedHypergraph.IsStrict := by rfl
@[simp, grind =] theorem isStrict_toDirectedHypergraph_iff (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.IsStrict ↔ H.IsStrict := Iff.rfl
theorem isStrict_iff {H : ImplicationHypergraph Ω V} :
    H.IsStrict ↔ ∀ v w : V, ({v}, {w}) ∈ H.edges → ({w}, {v}) ∉ H.edges := Iff.rfl

/-- An implication hypergraph is minimal if its underlying directed hypergraph has no singleton
self-loops, no singleton shortcuts, and no proper-superset hyperedge tails sharing a head. -/
def IsMinimal (H : ImplicationHypergraph Ω V) : Prop := H.toDirectedHypergraph.IsMinimal
theorem isMinimal_def (H : ImplicationHypergraph Ω V) :
    H.IsMinimal = H.toDirectedHypergraph.IsMinimal := by rfl
@[simp, grind =] theorem isMinimal_toDirectedHypergraph_iff (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.IsMinimal ↔ H.IsMinimal := Iff.rfl
theorem isMinimal_iff {H : ImplicationHypergraph Ω V} :
    H.IsMinimal ↔
      (∀ v : V, ({v}, {v}) ∉ H.edges) ∧
        (∀ v u : V,
          Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) v u →
            ({v}, {u}) ∉ H.edges) ∧
        (∀ ⦃T T' H' : Set V⦄, (T, H') ∈ H.edges → T ⊂ T' → (T', H') ∉ H.edges) := Iff.rfl

theorem IsMinimal.irrefl {H : ImplicationHypergraph Ω V} (h : H.IsMinimal) (v : V) :
    ({v}, {v}) ∉ H.edges := h.1 v
theorem IsMinimal.no_shortcut {H : ImplicationHypergraph Ω V} (h : H.IsMinimal) {v u : V}
    (hp : Relation.TransGen (fun x y ↦ ¬(x = v ∧ y = u) ∧ ({x}, {y}) ∈ H.edges) v u) :
    ({v}, {u}) ∉ H.edges := h.2.1 v u hp
theorem IsMinimal.no_proper_superset_tail {H : ImplicationHypergraph Ω V} (h : H.IsMinimal)
    {T T' H' : Set V} (he : (T, H') ∈ H.edges) (hsub : T ⊂ T') :
    (T', H') ∉ H.edges := h.2.2 he hsub

/-- An implication hypergraph is minimal strict if it is both minimal and strict. -/
def IsMinimalStrict (H : ImplicationHypergraph Ω V) : Prop := H.toDirectedHypergraph.IsMinimalStrict
theorem isMinimalStrict_def (H : ImplicationHypergraph Ω V) :
    H.IsMinimalStrict = H.toDirectedHypergraph.IsMinimalStrict := by rfl
theorem isMinimalStrict_toDirectedHypergraph_iff (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.IsMinimalStrict ↔ H.IsMinimalStrict := Iff.rfl
@[simp, grind =] theorem isMinimalStrict_iff {H : ImplicationHypergraph Ω V} :
    H.IsMinimalStrict ↔ H.IsMinimal ∧ H.IsStrict := Iff.rfl
theorem IsMinimalStrict.isMinimal {H : ImplicationHypergraph Ω V} (h : H.IsMinimalStrict) :
    H.IsMinimal := h.1
theorem IsMinimalStrict.isStrict {H : ImplicationHypergraph Ω V} (h : H.IsMinimalStrict) :
    H.IsStrict := h.2

theorem edges_eq_empty_of_subsingleton [Subsingleton V] {H : ImplicationHypergraph Ω V}
    (hH : H.IsMinimal) : H.edges = ∅ :=
  DirectedHypergraph.edges_eq_empty_of_subsingleton hH

theorem mem_leafSet_of_subsingleton [Subsingleton V] {H : ImplicationHypergraph Ω V}
    (hH : H.IsMinimal) (v : V) : v ∈ H.leafSet :=
  DirectedHypergraph.mem_leafSet_of_subsingleton hH v

end Structural

end ImplicationHypergraph

/-! ### Concrete three-vertex implication hypergraph benchmarks -/

private lemma section2Example_hne :
    ∀ e ∈ ({({0, 1}, {2})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
      e.1.Nonempty ∧ e.2.Nonempty := by decide

/-- Concrete three-vertex implication hypergraph with single hyperedge `({0, 1}, {2})` and
distinct propositions on `Fin 2`. -/
def section2Example : ImplicationHypergraph (Fin 2) (Fin 3) where
  toDirectedHypergraph := DirectedHypergraph.ofFinset {({0, 1}, {2})} section2Example_hne
  prop i ω := match i with | ⟨0, _⟩ => ω = 0 | ⟨1, _⟩ => ω = 1 | ⟨2, _⟩ => False
  valid := by
    rintro _ ⟨e, he, rfl⟩ ω hT q _
    rcases Finset.mem_singleton.mp (Finset.mem_coe.mp he) with rfl
    have h0 : ω = 0 := hT 0 (by decide)
    have h1 : ω = 1 := hT 1 (by decide)
    omega

theorem section2Example_edges :
    section2Example.edges = {(({0, 1} : Set (Fin 3)), ({2} : Set (Fin 3)))} := by
  ext ⟨T, H'⟩; simp [section2Example, DirectedHypergraph.ofFinset]

@[simp, grind =] theorem section2Example_prop_iff (i : Fin 3) (ω : Fin 2) :
    section2Example.prop i ω ↔
      (i = 0 ∧ ω = 0) ∨ (i = 1 ∧ ω = 1) := by
  fin_cases i <;> fin_cases ω <;> simp [section2Example]

theorem section2Example_isStrict : section2Example.IsStrict := by
  rw [← section2Example.isStrict_toDirectedHypergraph_iff]
  change (DirectedHypergraph.ofFinset {({0, 1}, {2})} section2Example_hne).IsStrict
  rw [DirectedHypergraph.isStrict_ofFinset_iff]; decide

theorem section2Example_isMinimal : section2Example.IsMinimal := by
  rw [← section2Example.isMinimal_toDirectedHypergraph_iff]
  change (DirectedHypergraph.ofFinset {({0, 1}, {2})} section2Example_hne).IsMinimal
  rw [DirectedHypergraph.isMinimal_ofFinset_iff]
  refine ⟨by decide, fun v _ hvu ↦ ?_, by decide⟩
  have hcard := congrArg Finset.card (Prod.mk.inj (Finset.mem_singleton.mp hvu)).1
  simp at hcard

/-- The single-hyperedge three-vertex benchmark `section2Example` is minimal strict. -/
theorem section2Example_isMinimalStrict : section2Example.IsMinimalStrict :=
  ⟨section2Example_isMinimal, section2Example_isStrict⟩

/-- The proposition assignment of `section2Example` assigns distinct predicates to all vertices. -/
theorem section2Example_prop_injective : Function.Injective section2Example.prop := by
  intro i j hij
  have h0 := congrFun hij 0; have h1 := congrFun hij 1
  fin_cases i <;> fin_cases j <;> simp_all

private lemma transitiveTriangle_hne :
    ∀ e ∈ ({({0}, {1}), ({1}, {2}), ({0}, {2})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
      e.1.Nonempty ∧ e.2.Nonempty := by decide

/-- Concrete three-vertex transitive-triangle implication hypergraph with singleton hyperedges
`({0}, {1})`, `({1}, {2})`, and `({0}, {2})`. -/
def transitiveTriangle : ImplicationHypergraph (Fin 4) (Fin 3) where
  toDirectedHypergraph :=
    DirectedHypergraph.ofFinset {({0}, {1}), ({1}, {2}), ({0}, {2})} transitiveTriangle_hne
  prop i ω := ω.val ≤ i.val
  valid := by
    rintro _ ⟨e, he, rfl⟩ ω hT q hq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have := hT 0 (by simp); rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have := hT 1 (by simp); rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have := hT 0 (by simp); rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega

theorem transitiveTriangle_edges :
    transitiveTriangle.edges =
      {(({0} : Set (Fin 3)), ({1} : Set (Fin 3))),
        (({1} : Set (Fin 3)), ({2} : Set (Fin 3))),
        (({0} : Set (Fin 3)), ({2} : Set (Fin 3)))} := by
  ext ⟨T, H'⟩; simp [transitiveTriangle, DirectedHypergraph.ofFinset]

@[simp, grind =] theorem transitiveTriangle_prop_iff (i : Fin 3) (ω : Fin 4) :
    transitiveTriangle.prop i ω ↔ ω.val ≤ i.val := Iff.rfl

/-- The transitive-triangle benchmark `transitiveTriangle` is strict. -/
theorem transitiveTriangle_isStrict : transitiveTriangle.IsStrict := by
  rw [← transitiveTriangle.isStrict_toDirectedHypergraph_iff]
  change (DirectedHypergraph.ofFinset _ transitiveTriangle_hne).IsStrict
  rw [DirectedHypergraph.isStrict_ofFinset_iff]; decide

/-- The transitive-triangle benchmark `transitiveTriangle` is not minimal because `({0}, {2})`
shortcuts the two-step singleton path `0 → 1 → 2`. -/
theorem transitiveTriangle_not_isMinimal : ¬ transitiveTriangle.IsMinimal := by
  intro h
  have h01 : (({0} : Set (Fin 3)), ({1} : Set (Fin 3))) ∈ transitiveTriangle.edges := by
    change _ ∈ (DirectedHypergraph.ofFinset _ transitiveTriangle_hne).edges; simp
  have h12 : (({1} : Set (Fin 3)), ({2} : Set (Fin 3))) ∈ transitiveTriangle.edges := by
    change _ ∈ (DirectedHypergraph.ofFinset _ transitiveTriangle_hne).edges; simp
  have h02 : (({0} : Set (Fin 3)), ({2} : Set (Fin 3))) ∈ transitiveTriangle.edges := by
    change _ ∈ (DirectedHypergraph.ofFinset _ transitiveTriangle_hne).edges; simp
  exact h.no_shortcut
    (Relation.TransGen.tail (Relation.TransGen.single ⟨by decide, h01⟩) ⟨by decide, h12⟩) h02

/-- The proposition assignment of `transitiveTriangle` is injective. -/
theorem transitiveTriangle_prop_injective : Function.Injective transitiveTriangle.prop := by
  intro i j hij
  have h0 := congrFun hij 0; have h1 := congrFun hij 1; have h2 := congrFun hij 2
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### Adjacency matrices, propositional information, and configured hypergraphs -/

namespace DirectedHypergraph

section IncidenceSets

variable {V : Type*}

/-- The set of hyperedges of `H` whose head contains vertex `i`. -/
def headEdges (H : DirectedHypergraph V) (i : V) : Set (Set V × Set V) := {e ∈ H.edges | i ∈ e.2}
theorem headEdges_def (H : DirectedHypergraph V) (i : V) :
    H.headEdges i = {e ∈ H.edges | i ∈ e.2} := by rfl
@[simp, grind =] theorem mem_headEdges_iff {H : DirectedHypergraph V} {i : V} {e : Set V × Set V} :
    e ∈ H.headEdges i ↔ e ∈ H.edges ∧ i ∈ e.2 := Iff.rfl

/-- The set of hyperedges of `H` whose tail contains vertex `i`. -/
def tailEdges (H : DirectedHypergraph V) (i : V) : Set (Set V × Set V) := {e ∈ H.edges | i ∈ e.1}
theorem tailEdges_def (H : DirectedHypergraph V) (i : V) :
    H.tailEdges i = {e ∈ H.edges | i ∈ e.1} := by rfl
@[simp, grind =] theorem mem_tailEdges_iff {H : DirectedHypergraph V} {i : V} {e : Set V × Set V} :
    e ∈ H.tailEdges i ↔ e ∈ H.edges ∧ i ∈ e.1 := Iff.rfl

/-- The indicator vector on `V` taking value `1` on `H.leafSet` and `0` elsewhere. -/
noncomputable def leafVec (H : DirectedHypergraph V) : V → ℝ := by
  classical exact fun i ↦ if i ∈ H.leafSet then 1 else 0

theorem leafVec_def (H : DirectedHypergraph V) :
    H.leafVec = fun i ↦ @ite ℝ (i ∈ H.leafSet) (Classical.propDecidable _) 1 0 := by rfl

theorem leafVec_apply (H : DirectedHypergraph V) (i : V) [Decidable (i ∈ H.leafSet)] :
    H.leafVec i = if i ∈ H.leafSet then 1 else 0 := by
  change @ite ℝ (i ∈ H.leafSet) (Classical.propDecidable _) 1 0 = if i ∈ H.leafSet then 1 else 0
  split_ifs <;> rfl

@[simp, grind =] theorem leafVec_of_mem {H : DirectedHypergraph V} {i : V} (hi : i ∈ H.leafSet) :
    H.leafVec i = 1 := by simp [leafVec_def, hi]
@[simp, grind =] theorem leafVec_of_notMem {H : DirectedHypergraph V} {i : V} (hi : i ∉ H.leafSet) :
    H.leafVec i = 0 := by simp [leafVec_def, hi]

theorem leafVec_nonneg (H : DirectedHypergraph V) (i : V) : 0 ≤ H.leafVec i := by
  by_cases hi : i ∈ H.leafSet <;> simp [hi]

/-- The indicator vector on `V` taking value `1` on `H.sinkLeafSet` and `0` elsewhere. -/
noncomputable def sinkLeafVec (H : DirectedHypergraph V) : V → ℝ := by
  classical exact fun i ↦ if i ∈ H.sinkLeafSet then 1 else 0

theorem sinkLeafVec_def (H : DirectedHypergraph V) :
    H.sinkLeafVec = fun i ↦ @ite ℝ (i ∈ H.sinkLeafSet) (Classical.propDecidable _) 1 0 := by rfl

theorem sinkLeafVec_apply (H : DirectedHypergraph V) (i : V) [Decidable (i ∈ H.sinkLeafSet)] :
    H.sinkLeafVec i = if i ∈ H.sinkLeafSet then 1 else 0 := by
  change @ite ℝ (i ∈ H.sinkLeafSet) (Classical.propDecidable _) 1 0 =
    if i ∈ H.sinkLeafSet then 1 else 0
  split_ifs <;> rfl

@[simp, grind =] theorem sinkLeafVec_of_mem {H : DirectedHypergraph V} {i : V}
    (hi : i ∈ H.sinkLeafSet) : H.sinkLeafVec i = 1 := by simp [sinkLeafVec_def, hi]
@[simp, grind =] theorem sinkLeafVec_of_notMem {H : DirectedHypergraph V} {i : V}
    (hi : i ∉ H.sinkLeafSet) : H.sinkLeafVec i = 0 := by simp [sinkLeafVec_def, hi]

theorem sinkLeafVec_nonneg (H : DirectedHypergraph V) (i : V) : 0 ≤ H.sinkLeafVec i := by
  by_cases hi : i ∈ H.sinkLeafSet <;> simp [hi]

@[simp, grind =] theorem leafVec_reverse (H : DirectedHypergraph V) :
    H.reverse.leafVec = H.sinkLeafVec := by
  ext i; by_cases hi : i ∈ H.sinkLeafSet <;> simp [hi]

@[simp, grind =] theorem sinkLeafVec_reverse (H : DirectedHypergraph V) :
    H.reverse.sinkLeafVec = H.leafVec := by rw [← leafVec_reverse, reverse_reverse]

end IncidenceSets

section FiniteAdjacency

variable {V : Type*} [Fintype V]

/-- The head-normalized adjacency matrix of a directed hypergraph on a finite vertex type, whose
`(i, j)`-entry sums `1 / |h(e)|` over all hyperedges `e` with `i ∈ h(e)` and `j ∈ t(e)`. -/
noncomputable def adjMatrix (H : DirectedHypergraph V) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦
    ∑ e ∈ (Set.toFinite (H.headEdges i)).toFinset,
      if j ∈ e.1 then (1 : ℝ) / (e.2.ncard : ℝ) else 0

theorem adjMatrix_def (H : DirectedHypergraph V) :
    H.adjMatrix = Matrix.of fun i j ↦
      ∑ e ∈ (Set.toFinite (H.headEdges i)).toFinset,
        @ite ℝ (j ∈ e.1) (Classical.propDecidable _) ((1 : ℝ) / (e.2.ncard : ℝ)) 0 := by rfl

theorem adjMatrix_apply (H : DirectedHypergraph V) (i j : V) :
    H.adjMatrix i j =
      ∑ e ∈ (Set.toFinite (H.headEdges i)).toFinset,
        @ite ℝ (j ∈ e.1) (Classical.propDecidable _) ((1 : ℝ) / (e.2.ncard : ℝ)) 0 := by rfl

theorem adjMatrix_nonneg (H : DirectedHypergraph V) (i j : V) : 0 ≤ H.adjMatrix i j := by
  rw [adjMatrix_apply]; refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · positivity
  · exact le_rfl

theorem adjMatrix_eq_zero_iff {H : DirectedHypergraph V} {i j : V} :
    H.adjMatrix i j = 0 ↔ ∀ e ∈ H.edges, i ∈ e.2 → j ∉ e.1 := by
  rw [adjMatrix_apply, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Set.Finite.mem_toFinset, mem_headEdges_iff, and_imp]
    refine forall_congr' fun e ↦ forall_congr' fun he ↦ forall_congr' fun _ ↦ ?_
    have hne : e.2.ncard ≠ 0 := ((Set.ncard_pos (Set.toFinite e.2)).mpr (H.head_nonempty he)).ne'
    split_ifs with hj <;> simp [hne, hj]
  · intro e _; split_ifs
    · positivity
    · exact le_rfl

theorem adjMatrix_pos_iff {H : DirectedHypergraph V} {i j : V} :
    0 < H.adjMatrix i j ↔ ∃ e ∈ H.edges, i ∈ e.2 ∧ j ∈ e.1 := by
  rw [(H.adjMatrix_nonneg i j).lt_iff_ne', ne_eq, adjMatrix_eq_zero_iff]; push Not; rfl

theorem mem_leafSet_iff_forall_adjMatrix_eq_zero {H : DirectedHypergraph V} {i : V} :
    i ∈ H.leafSet ↔ ∀ j, H.adjMatrix i j = 0 := by
  simp only [mem_leafSet_iff, adjMatrix_eq_zero_iff]
  refine ⟨fun hi j e he hi' ↦ (hi e he hi').elim, fun h e he hi' ↦ ?_⟩
  rcases H.tail_nonempty he with ⟨j, hj⟩; exact h j e he hi' hj

theorem notMem_leafSet_iff_exists_adjMatrix_pos {H : DirectedHypergraph V} {i : V} :
    i ∉ H.leafSet ↔ ∃ j, 0 < H.adjMatrix i j := by
  rw [mem_leafSet_iff_forall_adjMatrix_eq_zero]; push Not
  exact exists_congr fun j ↦ ((H.adjMatrix_nonneg i j).lt_iff_ne').symm

/-- Explicit `Finset`-sum formula for the head-normalized adjacency matrix of `ofFinset`. -/
theorem adjMatrix_ofFinset_apply [DecidableEq V]
    (edges : Finset (Finset V × Finset V))
    (hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty) (i j : V) :
    (ofFinset edges hne).adjMatrix i j =
      ∑ e ∈ edges with i ∈ e.2, if j ∈ e.1 then (1 : ℝ) / (e.2.card : ℝ) else 0 := by
  rw [adjMatrix_apply]; symm
  refine Finset.sum_nbij (fun e : Finset V × Finset V ↦ ((e.1 : Set V), (e.2 : Set V)))
    (fun e he ↦ ?_) (fun e₁ _ e₂ _ hEq ↦ ?_) (fun e' he' ↦ ?_) (fun e _ ↦ ?_)
  · simp only [Finset.mem_filter] at he
    simp only [Set.Finite.mem_toFinset, mem_headEdges_iff, pair_coe_mem_edges_ofFinset_iff]
    exact ⟨he.1, Finset.mem_coe.mpr he.2⟩
  · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact Prod.ext (Finset.coe_inj.mp h1) (Finset.coe_inj.mp h2)
  · simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_headEdges_iff] at he'
    rcases he'.1 with ⟨e, he, rfl⟩
    exact ⟨e, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp he,
      Finset.mem_coe.mp he'.2⟩), rfl⟩
  · simp only [Finset.mem_coe, Set.ncard_coe_finset]

/-- The tail-normalized adjacency matrix of a directed hypergraph on a finite vertex type, whose
`(i, j)`-entry sums `1 / |t(e)|` over all hyperedges `e` with `i ∈ t(e)` and `j ∈ h(e)`. -/
noncomputable def tailAdjMatrix (H : DirectedHypergraph V) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦
    ∑ e ∈ (Set.toFinite (H.tailEdges i)).toFinset,
      if j ∈ e.2 then (1 : ℝ) / (e.1.ncard : ℝ) else 0

theorem tailAdjMatrix_def (H : DirectedHypergraph V) :
    H.tailAdjMatrix = Matrix.of fun i j ↦
      ∑ e ∈ (Set.toFinite (H.tailEdges i)).toFinset,
        @ite ℝ (j ∈ e.2) (Classical.propDecidable _) ((1 : ℝ) / (e.1.ncard : ℝ)) 0 := by rfl

theorem tailAdjMatrix_apply (H : DirectedHypergraph V) (i j : V) :
    H.tailAdjMatrix i j =
      ∑ e ∈ (Set.toFinite (H.tailEdges i)).toFinset,
        @ite ℝ (j ∈ e.2) (Classical.propDecidable _) ((1 : ℝ) / (e.1.ncard : ℝ)) 0 := by rfl

@[simp, grind =] theorem adjMatrix_reverse (H : DirectedHypergraph V) :
    H.reverse.adjMatrix = H.tailAdjMatrix := by
  ext i j; rw [adjMatrix_apply, tailAdjMatrix_apply]
  refine Finset.sum_nbij Prod.swap (fun e he ↦ ?_) (fun _ _ _ _ hEq ↦ Prod.swap_injective hEq)
    (fun e he ↦ ?_) (fun e _ ↦ ?_)
  · simp only [Set.Finite.mem_toFinset, mem_headEdges_iff, mem_edges_reverse_iff] at he
    simp only [Set.Finite.mem_toFinset, mem_tailEdges_iff, Prod.swap]; exact he
  · simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_tailEdges_iff] at he
    refine ⟨Prod.swap e, ?_, Prod.swap_swap e⟩
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_headEdges_iff,
      mem_edges_reverse_iff, Prod.swap]; exact he
  · simp only [Prod.swap]

@[simp, grind =] theorem tailAdjMatrix_reverse (H : DirectedHypergraph V) :
    H.reverse.tailAdjMatrix = H.adjMatrix := by rw [← adjMatrix_reverse, reverse_reverse]

theorem tailAdjMatrix_nonneg (H : DirectedHypergraph V) (i j : V) : 0 ≤ H.tailAdjMatrix i j := by
  rw [← adjMatrix_reverse]; exact H.reverse.adjMatrix_nonneg i j

theorem tailAdjMatrix_eq_zero_iff {H : DirectedHypergraph V} {i j : V} :
    H.tailAdjMatrix i j = 0 ↔ ∀ e ∈ H.edges, i ∈ e.1 → j ∉ e.2 := by
  rw [← adjMatrix_reverse, adjMatrix_eq_zero_iff]
  simp only [mem_edges_reverse_iff, Prod.forall]
  exact ⟨fun h T H' he ↦ h H' T he, fun h T H' he ↦ h H' T he⟩

theorem tailAdjMatrix_pos_iff {H : DirectedHypergraph V} {i j : V} :
    0 < H.tailAdjMatrix i j ↔ ∃ e ∈ H.edges, i ∈ e.1 ∧ j ∈ e.2 := by
  rw [← adjMatrix_reverse, adjMatrix_pos_iff]; simp only [mem_edges_reverse_iff, Prod.exists]
  exact ⟨fun ⟨H', T, he, hi, hj⟩ ↦ ⟨T, H', he, hi, hj⟩,
    fun ⟨T, H', he, hi, hj⟩ ↦ ⟨H', T, he, hi, hj⟩⟩

theorem mem_sinkLeafSet_iff_forall_tailAdjMatrix_eq_zero {H : DirectedHypergraph V} {i : V} :
    i ∈ H.sinkLeafSet ↔ ∀ j, H.tailAdjMatrix i j = 0 := by
  rw [← leafSet_reverse, mem_leafSet_iff_forall_adjMatrix_eq_zero, adjMatrix_reverse]

theorem notMem_sinkLeafSet_iff_exists_tailAdjMatrix_pos {H : DirectedHypergraph V} {i : V} :
    i ∉ H.sinkLeafSet ↔ ∃ j, 0 < H.tailAdjMatrix i j := by
  rw [← leafSet_reverse, notMem_leafSet_iff_exists_adjMatrix_pos, adjMatrix_reverse]

/-- Explicit `Finset`-sum formula for the tail-normalized adjacency matrix of `ofFinset`. -/
theorem tailAdjMatrix_ofFinset_apply [DecidableEq V]
    (edges : Finset (Finset V × Finset V))
    (hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty) (i j : V) :
    (ofFinset edges hne).tailAdjMatrix i j =
      ∑ e ∈ edges with i ∈ e.1, if j ∈ e.2 then (1 : ℝ) / (e.1.card : ℝ) else 0 := by
  rw [tailAdjMatrix_apply]; symm
  refine Finset.sum_nbij (fun e : Finset V × Finset V ↦ ((e.1 : Set V), (e.2 : Set V)))
    (fun e he ↦ ?_) (fun e₁ _ e₂ _ hEq ↦ ?_) (fun e' he' ↦ ?_) (fun e _ ↦ ?_)
  · simp only [Finset.mem_filter] at he
    simp only [Set.Finite.mem_toFinset, mem_tailEdges_iff, pair_coe_mem_edges_ofFinset_iff]
    exact ⟨he.1, Finset.mem_coe.mpr he.2⟩
  · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact Prod.ext (Finset.coe_inj.mp h1) (Finset.coe_inj.mp h2)
  · simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_tailEdges_iff] at he'
    rcases he'.1 with ⟨e, he, rfl⟩
    exact ⟨e, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp he,
      Finset.mem_coe.mp he'.2⟩), rfl⟩
  · simp only [Finset.mem_coe, Set.ncard_coe_finset]

/-! ### Propositional information equations, well-definedness, and configuredness -/

/-- Predicate expressing that `I : V → ℝ` satisfies the head-normalized propositional information
system of `H` with leaf parameter `ν` and implication buffer `ε`. -/
def IsPropInfoSolution (H : DirectedHypergraph V) (ν ε : ℝ) (I : V → ℝ) : Prop :=
  (∀ i ∉ H.leafSet, I i = ∑ j, H.adjMatrix i j * (I j + ε)) ∧ (∀ i ∈ H.leafSet, I i = ν)

theorem isPropInfoSolution_def (H : DirectedHypergraph V) (ν ε : ℝ) (I : V → ℝ) :
    H.IsPropInfoSolution ν ε I =
      ((∀ i ∉ H.leafSet, I i = ∑ j, H.adjMatrix i j * (I j + ε)) ∧
        (∀ i ∈ H.leafSet, I i = ν)) := by rfl

theorem isPropInfoSolution_iff {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ} :
    H.IsPropInfoSolution ν ε I ↔
      (∀ i ∉ H.leafSet, I i = ∑ j, H.adjMatrix i j * (I j + ε)) ∧
        (∀ i ∈ H.leafSet, I i = ν) := Iff.rfl

theorem IsPropInfoSolution.eq_of_notMem_leafSet {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ}
    (hI : H.IsPropInfoSolution ν ε I) {i : V} (hi : i ∉ H.leafSet) :
    I i = ∑ j, H.adjMatrix i j * (I j + ε) := hI.1 i hi

theorem IsPropInfoSolution.eq_of_mem_leafSet {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ}
    (hI : H.IsPropInfoSolution ν ε I) {i : V} (hi : i ∈ H.leafSet) : I i = ν := hI.2 i hi

theorem isPropInfoSolution_iff_forall {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ} :
    H.IsPropInfoSolution ν ε I ↔
      ∀ i, I i = @ite ℝ (i ∈ H.leafSet) (Classical.propDecidable _)
        ν (∑ j, H.adjMatrix i j * (I j + ε)) := by
  rw [isPropInfoSolution_iff]
  refine ⟨fun ⟨hnot, hmem⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ by simpa [hi] using h i,
    fun i hi ↦ by simpa [hi] using h i⟩⟩
  split_ifs with hi
  · exact hmem i hi
  · exact hnot i hi

/-- Propositional information on `H` is well-defined at `(ν, ε)` if the propositional information
system admits a unique solution vector `I : V → ℝ`. -/
def IsWellDefined (H : DirectedHypergraph V) (ν ε : ℝ) : Prop :=
  ∃! I : V → ℝ, H.IsPropInfoSolution ν ε I

theorem isWellDefined_def (H : DirectedHypergraph V) (ν ε : ℝ) :
    H.IsWellDefined ν ε = ∃! I : V → ℝ, H.IsPropInfoSolution ν ε I := by rfl
theorem isWellDefined_iff {H : DirectedHypergraph V} {ν ε : ℝ} :
    H.IsWellDefined ν ε ↔ ∃! I : V → ℝ, H.IsPropInfoSolution ν ε I := Iff.rfl

/-- The propositional information vector `I_{ν, ε} : V → ℝ` of `H`, choosing a solution of
`H.IsPropInfoSolution ν ε` when one exists and `0` otherwise. -/
noncomputable def propInfo (H : DirectedHypergraph V) (ν ε : ℝ) : V → ℝ := by
  classical exact if h : ∃ I, H.IsPropInfoSolution ν ε I then Classical.choose h else 0

theorem propInfo_def (H : DirectedHypergraph V) (ν ε : ℝ) :
    H.propInfo ν ε =
      @dite (V → ℝ) (∃ I, H.IsPropInfoSolution ν ε I) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

theorem IsWellDefined.isPropInfoSolution {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsWellDefined ν ε) : H.IsPropInfoSolution ν ε (H.propInfo ν ε) := by
  rcases h with ⟨I, hI, _⟩
  have hex : ∃ J, H.IsPropInfoSolution ν ε J := ⟨I, hI⟩
  rw [propInfo_def]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

theorem IsWellDefined.eq_propInfo {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ}
    (h : H.IsWellDefined ν ε) (hI : H.IsPropInfoSolution ν ε I) : I = H.propInfo ν ε :=
  h.unique hI h.isPropInfoSolution

theorem IsWellDefined.propInfo_eq_iff {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ}
    (h : H.IsWellDefined ν ε) : H.propInfo ν ε = I ↔ H.IsPropInfoSolution ν ε I :=
  ⟨fun hEq ↦ hEq ▸ h.isPropInfoSolution, fun hI ↦ (h.eq_propInfo hI).symm⟩

theorem IsWellDefined.propInfo_of_mem_leafSet {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsWellDefined ν ε) {i : V} (hi : i ∈ H.leafSet) : H.propInfo ν ε i = ν :=
  h.isPropInfoSolution.eq_of_mem_leafSet hi

theorem IsWellDefined.propInfo_of_notMem_leafSet {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsWellDefined ν ε) {i : V} (hi : i ∉ H.leafSet) :
    H.propInfo ν ε i = ∑ j, H.adjMatrix i j * (H.propInfo ν ε j + ε) :=
  h.isPropInfoSolution.eq_of_notMem_leafSet hi

/-- A directed hypergraph is configured at `(ν, ε)` if its propositional information vector is
well-defined and strictly positive at every vertex. -/
def IsConfigured (H : DirectedHypergraph V) (ν ε : ℝ) : Prop :=
  H.IsWellDefined ν ε ∧ ∀ i : V, 0 < H.propInfo ν ε i

theorem isConfigured_def (H : DirectedHypergraph V) (ν ε : ℝ) :
    H.IsConfigured ν ε = (H.IsWellDefined ν ε ∧ ∀ i : V, 0 < H.propInfo ν ε i) := by rfl
theorem isConfigured_iff {H : DirectedHypergraph V} {ν ε : ℝ} :
    H.IsConfigured ν ε ↔ H.IsWellDefined ν ε ∧ ∀ i : V, 0 < H.propInfo ν ε i := Iff.rfl
theorem IsConfigured.isWellDefined {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsConfigured ν ε) : H.IsWellDefined ν ε := h.1
theorem IsConfigured.propInfo_pos {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsConfigured ν ε) (i : V) : 0 < H.propInfo ν ε i := h.2 i

/-! ### Tail-normalized propositional information duals and reversal bridges -/

/-- Predicate expressing that `I : V → ℝ` satisfies the tail-normalized propositional information
system of `H` with sink-leaf parameter `ν` and implication buffer `ε`. -/
def IsTailPropInfoSolution (H : DirectedHypergraph V) (ν ε : ℝ) (I : V → ℝ) : Prop :=
  (∀ i ∉ H.sinkLeafSet, I i = ∑ j, H.tailAdjMatrix i j * (I j + ε)) ∧
    (∀ i ∈ H.sinkLeafSet, I i = ν)

theorem isTailPropInfoSolution_def (H : DirectedHypergraph V) (ν ε : ℝ) (I : V → ℝ) :
    H.IsTailPropInfoSolution ν ε I =
      ((∀ i ∉ H.sinkLeafSet, I i = ∑ j, H.tailAdjMatrix i j * (I j + ε)) ∧
        (∀ i ∈ H.sinkLeafSet, I i = ν)) := by rfl

theorem isTailPropInfoSolution_iff {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ} :
    H.IsTailPropInfoSolution ν ε I ↔
      (∀ i ∉ H.sinkLeafSet, I i = ∑ j, H.tailAdjMatrix i j * (I j + ε)) ∧
        (∀ i ∈ H.sinkLeafSet, I i = ν) := Iff.rfl

theorem IsTailPropInfoSolution.eq_of_notMem_sinkLeafSet {H : DirectedHypergraph V} {ν ε : ℝ}
    {I : V → ℝ} (hI : H.IsTailPropInfoSolution ν ε I) {i : V} (hi : i ∉ H.sinkLeafSet) :
    I i = ∑ j, H.tailAdjMatrix i j * (I j + ε) := hI.1 i hi

theorem IsTailPropInfoSolution.eq_of_mem_sinkLeafSet {H : DirectedHypergraph V} {ν ε : ℝ}
    {I : V → ℝ} (hI : H.IsTailPropInfoSolution ν ε I) {i : V} (hi : i ∈ H.sinkLeafSet) :
    I i = ν := hI.2 i hi

@[simp, grind =] theorem isPropInfoSolution_reverse_iff {H : DirectedHypergraph V} {ν ε : ℝ}
    {I : V → ℝ} : H.reverse.IsPropInfoSolution ν ε I ↔ H.IsTailPropInfoSolution ν ε I := by
  simp [IsPropInfoSolution, IsTailPropInfoSolution]

@[simp, grind =] theorem isTailPropInfoSolution_reverse_iff {H : DirectedHypergraph V} {ν ε : ℝ}
    {I : V → ℝ} : H.reverse.IsTailPropInfoSolution ν ε I ↔ H.IsPropInfoSolution ν ε I := by
  rw [← isPropInfoSolution_reverse_iff, reverse_reverse]

theorem isTailPropInfoSolution_iff_forall {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ} :
    H.IsTailPropInfoSolution ν ε I ↔
      ∀ i, I i = @ite ℝ (i ∈ H.sinkLeafSet) (Classical.propDecidable _)
        ν (∑ j, H.tailAdjMatrix i j * (I j + ε)) := by
  rw [← isPropInfoSolution_reverse_iff, isPropInfoSolution_iff_forall,
    H.leafSet_reverse, H.adjMatrix_reverse]

/-- Tail-normalized propositional information on `H` is well-defined at `(ν, ε)` if the
tail-normalized propositional information system admits a unique solution vector `I : V → ℝ`. -/
def IsTailWellDefined (H : DirectedHypergraph V) (ν ε : ℝ) : Prop :=
  ∃! I : V → ℝ, H.IsTailPropInfoSolution ν ε I

theorem isTailWellDefined_def (H : DirectedHypergraph V) (ν ε : ℝ) :
    H.IsTailWellDefined ν ε = ∃! I : V → ℝ, H.IsTailPropInfoSolution ν ε I := by rfl
theorem isTailWellDefined_iff {H : DirectedHypergraph V} {ν ε : ℝ} :
    H.IsTailWellDefined ν ε ↔ ∃! I : V → ℝ, H.IsTailPropInfoSolution ν ε I := Iff.rfl

@[simp, grind =] theorem isWellDefined_reverse_iff {H : DirectedHypergraph V} {ν ε : ℝ} :
    H.reverse.IsWellDefined ν ε ↔ H.IsTailWellDefined ν ε := by
  simp [IsWellDefined, IsTailWellDefined]
@[simp, grind =] theorem isTailWellDefined_reverse_iff {H : DirectedHypergraph V} {ν ε : ℝ} :
    H.reverse.IsTailWellDefined ν ε ↔ H.IsWellDefined ν ε := by
  rw [← isWellDefined_reverse_iff, reverse_reverse]

/-- The tail-normalized propositional information vector of `H`, choosing a solution of
`H.IsTailPropInfoSolution ν ε` when one exists and `0` otherwise. -/
noncomputable def tailPropInfo (H : DirectedHypergraph V) (ν ε : ℝ) : V → ℝ := by
  classical exact if h : ∃ I, H.IsTailPropInfoSolution ν ε I then Classical.choose h else 0

theorem tailPropInfo_def (H : DirectedHypergraph V) (ν ε : ℝ) :
    H.tailPropInfo ν ε =
      @dite (V → ℝ) (∃ I, H.IsTailPropInfoSolution ν ε I) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

@[simp, grind =] theorem propInfo_reverse (H : DirectedHypergraph V) (ν ε : ℝ) :
    H.reverse.propInfo ν ε = H.tailPropInfo ν ε := by
  have hPQ : H.reverse.IsPropInfoSolution ν ε = H.IsTailPropInfoSolution ν ε :=
    funext fun I ↦ propext isPropInfoSolution_reverse_iff
  rw [propInfo_def, tailPropInfo_def, hPQ]

@[simp, grind =] theorem tailPropInfo_reverse (H : DirectedHypergraph V) (ν ε : ℝ) :
    H.reverse.tailPropInfo ν ε = H.propInfo ν ε := by rw [← propInfo_reverse, reverse_reverse]

theorem IsTailWellDefined.isTailPropInfoSolution {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsTailWellDefined ν ε) : H.IsTailPropInfoSolution ν ε (H.tailPropInfo ν ε) := by
  rw [← isPropInfoSolution_reverse_iff, ← propInfo_reverse]
  exact (isWellDefined_reverse_iff.mpr h).isPropInfoSolution

theorem IsTailWellDefined.eq_tailPropInfo {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ}
    (h : H.IsTailWellDefined ν ε) (hI : H.IsTailPropInfoSolution ν ε I) :
    I = H.tailPropInfo ν ε := h.unique hI h.isTailPropInfoSolution

theorem IsTailWellDefined.tailPropInfo_eq_iff {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ}
    (h : H.IsTailWellDefined ν ε) : H.tailPropInfo ν ε = I ↔ H.IsTailPropInfoSolution ν ε I :=
  ⟨fun hEq ↦ hEq ▸ h.isTailPropInfoSolution, fun hI ↦ (h.eq_tailPropInfo hI).symm⟩

theorem IsTailWellDefined.tailPropInfo_of_mem_sinkLeafSet {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsTailWellDefined ν ε) {i : V} (hi : i ∈ H.sinkLeafSet) : H.tailPropInfo ν ε i = ν :=
  h.isTailPropInfoSolution.eq_of_mem_sinkLeafSet hi

theorem IsTailWellDefined.tailPropInfo_of_notMem_sinkLeafSet {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsTailWellDefined ν ε) {i : V} (hi : i ∉ H.sinkLeafSet) :
    H.tailPropInfo ν ε i = ∑ j, H.tailAdjMatrix i j * (H.tailPropInfo ν ε j + ε) :=
  h.isTailPropInfoSolution.eq_of_notMem_sinkLeafSet hi

/-- A directed hypergraph is tail-configured at `(ν, ε)` if its tail-normalized propositional
information vector is well-defined and strictly positive at every vertex. -/
def IsTailConfigured (H : DirectedHypergraph V) (ν ε : ℝ) : Prop :=
  H.IsTailWellDefined ν ε ∧ ∀ i : V, 0 < H.tailPropInfo ν ε i

theorem isTailConfigured_def (H : DirectedHypergraph V) (ν ε : ℝ) :
    H.IsTailConfigured ν ε = (H.IsTailWellDefined ν ε ∧ ∀ i : V, 0 < H.tailPropInfo ν ε i) := by rfl
theorem isTailConfigured_iff {H : DirectedHypergraph V} {ν ε : ℝ} :
    H.IsTailConfigured ν ε ↔ H.IsTailWellDefined ν ε ∧ ∀ i : V, 0 < H.tailPropInfo ν ε i := Iff.rfl
theorem IsTailConfigured.isTailWellDefined {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsTailConfigured ν ε) : H.IsTailWellDefined ν ε := h.1
theorem IsTailConfigured.tailPropInfo_pos {H : DirectedHypergraph V} {ν ε : ℝ}
    (h : H.IsTailConfigured ν ε) (i : V) : 0 < H.tailPropInfo ν ε i := h.2 i

@[simp, grind =] theorem isConfigured_reverse_iff {H : DirectedHypergraph V} {ν ε : ℝ} :
    H.reverse.IsConfigured ν ε ↔ H.IsTailConfigured ν ε := by simp [IsConfigured, IsTailConfigured]
@[simp, grind =] theorem isTailConfigured_reverse_iff {H : DirectedHypergraph V} {ν ε : ℝ} :
    H.reverse.IsTailConfigured ν ε ↔ H.IsConfigured ν ε := by
  rw [← isConfigured_reverse_iff, reverse_reverse]

end FiniteAdjacency

end DirectedHypergraph

/-! ### Lifted adjacency and propositional information API on `ImplicationHypergraph` -/

namespace ImplicationHypergraph

section IncidenceAndVectors

variable {Ω V : Type*}

/-- The set of hyperedges of an implication hypergraph whose head contains vertex `i`. -/
def headEdges (H : ImplicationHypergraph Ω V) (i : V) : Set (Set V × Set V) :=
  H.toDirectedHypergraph.headEdges i
theorem headEdges_def (H : ImplicationHypergraph Ω V) (i : V) :
    H.headEdges i = H.toDirectedHypergraph.headEdges i := by rfl
@[simp, grind =] theorem headEdges_toDirectedHypergraph (H : ImplicationHypergraph Ω V) (i : V) :
    H.toDirectedHypergraph.headEdges i = H.headEdges i := by rfl
@[simp, grind =] theorem mem_headEdges_iff {H : ImplicationHypergraph Ω V} {i : V}
    {e : Set V × Set V} : e ∈ H.headEdges i ↔ e ∈ H.edges ∧ i ∈ e.2 := Iff.rfl

/-- The set of hyperedges of an implication hypergraph whose tail contains vertex `i`. -/
def tailEdges (H : ImplicationHypergraph Ω V) (i : V) : Set (Set V × Set V) :=
  H.toDirectedHypergraph.tailEdges i
theorem tailEdges_def (H : ImplicationHypergraph Ω V) (i : V) :
    H.tailEdges i = H.toDirectedHypergraph.tailEdges i := by rfl
@[simp, grind =] theorem tailEdges_toDirectedHypergraph (H : ImplicationHypergraph Ω V) (i : V) :
    H.toDirectedHypergraph.tailEdges i = H.tailEdges i := by rfl
@[simp, grind =] theorem mem_tailEdges_iff {H : ImplicationHypergraph Ω V} {i : V}
    {e : Set V × Set V} : e ∈ H.tailEdges i ↔ e ∈ H.edges ∧ i ∈ e.1 := Iff.rfl

/-- The head-indexed leaf indicator vector of an implication hypergraph. -/
noncomputable def leafVec (H : ImplicationHypergraph Ω V) : V → ℝ :=
  H.toDirectedHypergraph.leafVec
theorem leafVec_def (H : ImplicationHypergraph Ω V) :
    H.leafVec = H.toDirectedHypergraph.leafVec := by rfl
@[simp, grind =] theorem leafVec_toDirectedHypergraph (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.leafVec = H.leafVec := by rfl
theorem leafVec_apply (H : ImplicationHypergraph Ω V) (i : V) [inst : Decidable (i ∈ H.leafSet)] :
    H.leafVec i = if i ∈ H.leafSet then 1 else 0 := by
  exact @DirectedHypergraph.leafVec_apply _ H.toDirectedHypergraph i inst
@[simp, grind =] theorem leafVec_of_mem {H : ImplicationHypergraph Ω V} {i : V}
    (hi : i ∈ H.leafSet) : H.leafVec i = 1 := H.toDirectedHypergraph.leafVec_of_mem hi
@[simp, grind =] theorem leafVec_of_notMem {H : ImplicationHypergraph Ω V} {i : V}
    (hi : i ∉ H.leafSet) : H.leafVec i = 0 := H.toDirectedHypergraph.leafVec_of_notMem hi
theorem leafVec_nonneg (H : ImplicationHypergraph Ω V) (i : V) : 0 ≤ H.leafVec i :=
  H.toDirectedHypergraph.leafVec_nonneg i

/-- The tail-indexed sink leaf indicator vector of an implication hypergraph. -/
noncomputable def sinkLeafVec (H : ImplicationHypergraph Ω V) : V → ℝ :=
  H.toDirectedHypergraph.sinkLeafVec
theorem sinkLeafVec_def (H : ImplicationHypergraph Ω V) :
    H.sinkLeafVec = H.toDirectedHypergraph.sinkLeafVec := by rfl
@[simp, grind =] theorem sinkLeafVec_toDirectedHypergraph (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.sinkLeafVec = H.sinkLeafVec := by rfl
theorem sinkLeafVec_apply (H : ImplicationHypergraph Ω V) (i : V)
    [inst : Decidable (i ∈ H.sinkLeafSet)] :
    H.sinkLeafVec i = if i ∈ H.sinkLeafSet then 1 else 0 := by
  exact @DirectedHypergraph.sinkLeafVec_apply _ H.toDirectedHypergraph i inst
@[simp, grind =] theorem sinkLeafVec_of_mem {H : ImplicationHypergraph Ω V} {i : V}
    (hi : i ∈ H.sinkLeafSet) : H.sinkLeafVec i = 1 := H.toDirectedHypergraph.sinkLeafVec_of_mem hi
@[simp, grind =] theorem sinkLeafVec_of_notMem {H : ImplicationHypergraph Ω V} {i : V}
    (hi : i ∉ H.sinkLeafSet) : H.sinkLeafVec i = 0 :=
  H.toDirectedHypergraph.sinkLeafVec_of_notMem hi
theorem sinkLeafVec_nonneg (H : ImplicationHypergraph Ω V) (i : V) : 0 ≤ H.sinkLeafVec i :=
  H.toDirectedHypergraph.sinkLeafVec_nonneg i

end IncidenceAndVectors

section FinitePropInfo

variable {Ω V : Type*} [Fintype V]

/-- The head-normalized adjacency matrix of an implication hypergraph on a finite vertex type. -/
noncomputable def adjMatrix (H : ImplicationHypergraph Ω V) : Matrix V V ℝ :=
  H.toDirectedHypergraph.adjMatrix
theorem adjMatrix_def (H : ImplicationHypergraph Ω V) :
    H.adjMatrix = H.toDirectedHypergraph.adjMatrix := by rfl
@[simp, grind =] theorem adjMatrix_toDirectedHypergraph (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.adjMatrix = H.adjMatrix := by rfl
theorem adjMatrix_apply (H : ImplicationHypergraph Ω V) (i j : V) :
    H.adjMatrix i j = ∑ e ∈ (Set.toFinite (H.headEdges i)).toFinset,
      @ite ℝ (j ∈ e.1) (Classical.propDecidable _) ((1 : ℝ) / (e.2.ncard : ℝ)) 0 := by rfl
theorem adjMatrix_nonneg (H : ImplicationHypergraph Ω V) (i j : V) : 0 ≤ H.adjMatrix i j :=
  H.toDirectedHypergraph.adjMatrix_nonneg i j
theorem adjMatrix_eq_zero_iff {H : ImplicationHypergraph Ω V} {i j : V} :
    H.adjMatrix i j = 0 ↔ ∀ e ∈ H.edges, i ∈ e.2 → j ∉ e.1 :=
  H.toDirectedHypergraph.adjMatrix_eq_zero_iff
theorem adjMatrix_pos_iff {H : ImplicationHypergraph Ω V} {i j : V} :
    0 < H.adjMatrix i j ↔ ∃ e ∈ H.edges, i ∈ e.2 ∧ j ∈ e.1 :=
  H.toDirectedHypergraph.adjMatrix_pos_iff
theorem mem_leafSet_iff_forall_adjMatrix_eq_zero {H : ImplicationHypergraph Ω V} {i : V} :
    i ∈ H.leafSet ↔ ∀ j, H.adjMatrix i j = 0 :=
  H.toDirectedHypergraph.mem_leafSet_iff_forall_adjMatrix_eq_zero
theorem notMem_leafSet_iff_exists_adjMatrix_pos {H : ImplicationHypergraph Ω V} {i : V} :
    i ∉ H.leafSet ↔ ∃ j, 0 < H.adjMatrix i j :=
  H.toDirectedHypergraph.notMem_leafSet_iff_exists_adjMatrix_pos

/-- The tail-normalized adjacency matrix of an implication hypergraph on a finite vertex type. -/
noncomputable def tailAdjMatrix (H : ImplicationHypergraph Ω V) : Matrix V V ℝ :=
  H.toDirectedHypergraph.tailAdjMatrix
theorem tailAdjMatrix_def (H : ImplicationHypergraph Ω V) :
    H.tailAdjMatrix = H.toDirectedHypergraph.tailAdjMatrix := by rfl
@[simp, grind =] theorem tailAdjMatrix_toDirectedHypergraph (H : ImplicationHypergraph Ω V) :
    H.toDirectedHypergraph.tailAdjMatrix = H.tailAdjMatrix := by rfl
theorem tailAdjMatrix_apply (H : ImplicationHypergraph Ω V) (i j : V) :
    H.tailAdjMatrix i j = ∑ e ∈ (Set.toFinite (H.tailEdges i)).toFinset,
      @ite ℝ (j ∈ e.2) (Classical.propDecidable _) ((1 : ℝ) / (e.1.ncard : ℝ)) 0 := by rfl
theorem tailAdjMatrix_nonneg (H : ImplicationHypergraph Ω V) (i j : V) : 0 ≤ H.tailAdjMatrix i j :=
  H.toDirectedHypergraph.tailAdjMatrix_nonneg i j
theorem tailAdjMatrix_pos_iff {H : ImplicationHypergraph Ω V} {i j : V} :
    0 < H.tailAdjMatrix i j ↔ ∃ e ∈ H.edges, i ∈ e.1 ∧ j ∈ e.2 :=
  H.toDirectedHypergraph.tailAdjMatrix_pos_iff

/-- Predicate expressing that `I : V → ℝ` solves the head-normalized propositional information
system of `H` at `(ν, ε)`. -/
def IsPropInfoSolution (H : ImplicationHypergraph Ω V) (ν ε : ℝ) (I : V → ℝ) : Prop :=
  H.toDirectedHypergraph.IsPropInfoSolution ν ε I
theorem isPropInfoSolution_def (H : ImplicationHypergraph Ω V) (ν ε : ℝ) (I : V → ℝ) :
    H.IsPropInfoSolution ν ε I = H.toDirectedHypergraph.IsPropInfoSolution ν ε I := by rfl
@[simp, grind =] theorem isPropInfoSolution_toDirectedHypergraph_iff (H : ImplicationHypergraph Ω V)
    (ν ε : ℝ) (I : V → ℝ) :
    H.toDirectedHypergraph.IsPropInfoSolution ν ε I ↔ H.IsPropInfoSolution ν ε I := Iff.rfl
theorem isPropInfoSolution_iff {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {I : V → ℝ} :
    H.IsPropInfoSolution ν ε I ↔
      (∀ i ∉ H.leafSet, I i = ∑ j, H.adjMatrix i j * (I j + ε)) ∧
        (∀ i ∈ H.leafSet, I i = ν) := Iff.rfl
theorem IsPropInfoSolution.eq_of_notMem_leafSet {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    {I : V → ℝ} (hI : H.IsPropInfoSolution ν ε I) {i : V} (hi : i ∉ H.leafSet) :
    I i = ∑ j, H.adjMatrix i j * (I j + ε) := hI.1 i hi
theorem IsPropInfoSolution.eq_of_mem_leafSet {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {I : V → ℝ}
    (hI : H.IsPropInfoSolution ν ε I) {i : V} (hi : i ∈ H.leafSet) : I i = ν := hI.2 i hi

/-- Propositional information on `H` is well-defined at `(ν, ε)` if `H.IsPropInfoSolution ν ε`
admits a unique solution vector. -/
def IsWellDefined (H : ImplicationHypergraph Ω V) (ν ε : ℝ) : Prop :=
  H.toDirectedHypergraph.IsWellDefined ν ε
theorem isWellDefined_def (H : ImplicationHypergraph Ω V) (ν ε : ℝ) :
    H.IsWellDefined ν ε = H.toDirectedHypergraph.IsWellDefined ν ε := by rfl
@[simp, grind =] theorem isWellDefined_toDirectedHypergraph_iff (H : ImplicationHypergraph Ω V)
    (ν ε : ℝ) : H.toDirectedHypergraph.IsWellDefined ν ε ↔ H.IsWellDefined ν ε := Iff.rfl
theorem isWellDefined_iff {H : ImplicationHypergraph Ω V} {ν ε : ℝ} :
    H.IsWellDefined ν ε ↔ ∃! I : V → ℝ, H.IsPropInfoSolution ν ε I := Iff.rfl

/-- The propositional information vector `I_{ν, ε} : V → ℝ` of an implication hypergraph `H`. -/
noncomputable def propInfo (H : ImplicationHypergraph Ω V) (ν ε : ℝ) : V → ℝ :=
  H.toDirectedHypergraph.propInfo ν ε
theorem propInfo_def (H : ImplicationHypergraph Ω V) (ν ε : ℝ) :
    H.propInfo ν ε = H.toDirectedHypergraph.propInfo ν ε := by rfl
@[simp, grind =] theorem propInfo_toDirectedHypergraph (H : ImplicationHypergraph Ω V) (ν ε : ℝ) :
    H.toDirectedHypergraph.propInfo ν ε = H.propInfo ν ε := by rfl
theorem IsWellDefined.isPropInfoSolution {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (h : H.IsWellDefined ν ε) : H.IsPropInfoSolution ν ε (H.propInfo ν ε) :=
  DirectedHypergraph.IsWellDefined.isPropInfoSolution h
theorem IsWellDefined.eq_propInfo {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {I : V → ℝ}
    (h : H.IsWellDefined ν ε) (hI : H.IsPropInfoSolution ν ε I) : I = H.propInfo ν ε :=
  DirectedHypergraph.IsWellDefined.eq_propInfo h hI
theorem IsWellDefined.propInfo_eq_iff {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {I : V → ℝ}
    (h : H.IsWellDefined ν ε) : H.propInfo ν ε = I ↔ H.IsPropInfoSolution ν ε I :=
  DirectedHypergraph.IsWellDefined.propInfo_eq_iff h
theorem IsWellDefined.propInfo_of_mem_leafSet {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (h : H.IsWellDefined ν ε) {i : V} (hi : i ∈ H.leafSet) : H.propInfo ν ε i = ν :=
  DirectedHypergraph.IsWellDefined.propInfo_of_mem_leafSet h hi
theorem IsWellDefined.propInfo_of_notMem_leafSet {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (h : H.IsWellDefined ν ε) {i : V} (hi : i ∉ H.leafSet) :
    H.propInfo ν ε i = ∑ j, H.adjMatrix i j * (H.propInfo ν ε j + ε) :=
  DirectedHypergraph.IsWellDefined.propInfo_of_notMem_leafSet h hi

/-- An implication hypergraph is configured at `(ν, ε)` if its propositional information vector is
well-defined and strictly positive at every vertex. -/
def IsConfigured (H : ImplicationHypergraph Ω V) (ν ε : ℝ) : Prop :=
  H.toDirectedHypergraph.IsConfigured ν ε
theorem isConfigured_def (H : ImplicationHypergraph Ω V) (ν ε : ℝ) :
    H.IsConfigured ν ε = H.toDirectedHypergraph.IsConfigured ν ε := by rfl
@[simp, grind =] theorem isConfigured_toDirectedHypergraph_iff (H : ImplicationHypergraph Ω V)
    (ν ε : ℝ) : H.toDirectedHypergraph.IsConfigured ν ε ↔ H.IsConfigured ν ε := Iff.rfl
theorem isConfigured_iff {H : ImplicationHypergraph Ω V} {ν ε : ℝ} :
    H.IsConfigured ν ε ↔ H.IsWellDefined ν ε ∧ ∀ i : V, 0 < H.propInfo ν ε i := Iff.rfl
theorem IsConfigured.isWellDefined {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (h : H.IsConfigured ν ε) : H.IsWellDefined ν ε := h.1
theorem IsConfigured.propInfo_pos {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (h : H.IsConfigured ν ε) (i : V) : 0 < H.propInfo ν ε i := h.2 i

/-- Predicate expressing that `I : V → ℝ` solves the tail-normalized propositional information
system of `H` at `(ν, ε)`. -/
def IsTailPropInfoSolution (H : ImplicationHypergraph Ω V) (ν ε : ℝ) (I : V → ℝ) : Prop :=
  H.toDirectedHypergraph.IsTailPropInfoSolution ν ε I
theorem isTailPropInfoSolution_def (H : ImplicationHypergraph Ω V) (ν ε : ℝ) (I : V → ℝ) :
    H.IsTailPropInfoSolution ν ε I = H.toDirectedHypergraph.IsTailPropInfoSolution ν ε I := by rfl
@[simp, grind =] theorem isTailPropInfoSolution_toDirectedHypergraph_iff
    (H : ImplicationHypergraph Ω V) (ν ε : ℝ) (I : V → ℝ) :
    H.toDirectedHypergraph.IsTailPropInfoSolution ν ε I ↔ H.IsTailPropInfoSolution ν ε I := Iff.rfl
theorem isTailPropInfoSolution_iff {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {I : V → ℝ} :
    H.IsTailPropInfoSolution ν ε I ↔
      (∀ i ∉ H.sinkLeafSet, I i = ∑ j, H.tailAdjMatrix i j * (I j + ε)) ∧
        (∀ i ∈ H.sinkLeafSet, I i = ν) := Iff.rfl

/-- Tail-normalized propositional information on `H` is well-defined at `(ν, ε)` if
`H.IsTailPropInfoSolution ν ε` admits a unique solution vector. -/
def IsTailWellDefined (H : ImplicationHypergraph Ω V) (ν ε : ℝ) : Prop :=
  H.toDirectedHypergraph.IsTailWellDefined ν ε
theorem isTailWellDefined_def (H : ImplicationHypergraph Ω V) (ν ε : ℝ) :
    H.IsTailWellDefined ν ε = H.toDirectedHypergraph.IsTailWellDefined ν ε := by rfl
@[simp, grind =] theorem isTailWellDefined_toDirectedHypergraph_iff (H : ImplicationHypergraph Ω V)
    (ν ε : ℝ) : H.toDirectedHypergraph.IsTailWellDefined ν ε ↔ H.IsTailWellDefined ν ε := Iff.rfl
theorem isTailWellDefined_iff {H : ImplicationHypergraph Ω V} {ν ε : ℝ} :
    H.IsTailWellDefined ν ε ↔ ∃! I : V → ℝ, H.IsTailPropInfoSolution ν ε I := Iff.rfl

/-- The tail-normalized propositional information vector of an implication hypergraph `H`. -/
noncomputable def tailPropInfo (H : ImplicationHypergraph Ω V) (ν ε : ℝ) : V → ℝ :=
  H.toDirectedHypergraph.tailPropInfo ν ε
theorem tailPropInfo_def (H : ImplicationHypergraph Ω V) (ν ε : ℝ) :
    H.tailPropInfo ν ε = H.toDirectedHypergraph.tailPropInfo ν ε := by rfl
@[simp, grind =] theorem tailPropInfo_toDirectedHypergraph (H : ImplicationHypergraph Ω V)
    (ν ε : ℝ) : H.toDirectedHypergraph.tailPropInfo ν ε = H.tailPropInfo ν ε := by rfl
theorem IsTailWellDefined.isTailPropInfoSolution {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (h : H.IsTailWellDefined ν ε) : H.IsTailPropInfoSolution ν ε (H.tailPropInfo ν ε) :=
  DirectedHypergraph.IsTailWellDefined.isTailPropInfoSolution h
theorem IsTailWellDefined.eq_tailPropInfo {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {I : V → ℝ}
    (h : H.IsTailWellDefined ν ε) (hI : H.IsTailPropInfoSolution ν ε I) : I = H.tailPropInfo ν ε :=
  DirectedHypergraph.IsTailWellDefined.eq_tailPropInfo h hI
theorem IsTailWellDefined.tailPropInfo_eq_iff {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    {I : V → ℝ} (h : H.IsTailWellDefined ν ε) :
    H.tailPropInfo ν ε = I ↔ H.IsTailPropInfoSolution ν ε I :=
  DirectedHypergraph.IsTailWellDefined.tailPropInfo_eq_iff h
theorem IsTailWellDefined.tailPropInfo_of_mem_sinkLeafSet {H : ImplicationHypergraph Ω V}
    {ν ε : ℝ} (h : H.IsTailWellDefined ν ε) {i : V} (hi : i ∈ H.sinkLeafSet) :
    H.tailPropInfo ν ε i = ν :=
  DirectedHypergraph.IsTailWellDefined.tailPropInfo_of_mem_sinkLeafSet h hi
theorem IsTailWellDefined.tailPropInfo_of_notMem_sinkLeafSet {H : ImplicationHypergraph Ω V}
    {ν ε : ℝ} (h : H.IsTailWellDefined ν ε) {i : V} (hi : i ∉ H.sinkLeafSet) :
    H.tailPropInfo ν ε i = ∑ j, H.tailAdjMatrix i j * (H.tailPropInfo ν ε j + ε) :=
  DirectedHypergraph.IsTailWellDefined.tailPropInfo_of_notMem_sinkLeafSet h hi

/-- An implication hypergraph is tail-configured at `(ν, ε)` if its tail-normalized propositional
information vector is well-defined and strictly positive at every vertex. -/
def IsTailConfigured (H : ImplicationHypergraph Ω V) (ν ε : ℝ) : Prop :=
  H.toDirectedHypergraph.IsTailConfigured ν ε
theorem isTailConfigured_def (H : ImplicationHypergraph Ω V) (ν ε : ℝ) :
    H.IsTailConfigured ν ε = H.toDirectedHypergraph.IsTailConfigured ν ε := by rfl
@[simp, grind =] theorem isTailConfigured_toDirectedHypergraph_iff (H : ImplicationHypergraph Ω V)
    (ν ε : ℝ) : H.toDirectedHypergraph.IsTailConfigured ν ε ↔ H.IsTailConfigured ν ε := Iff.rfl
theorem isTailConfigured_iff {H : ImplicationHypergraph Ω V} {ν ε : ℝ} :
    H.IsTailConfigured ν ε ↔ H.IsTailWellDefined ν ε ∧ ∀ i : V, 0 < H.tailPropInfo ν ε i := Iff.rfl
theorem IsTailConfigured.isTailWellDefined {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (h : H.IsTailConfigured ν ε) : H.IsTailWellDefined ν ε := h.1
theorem IsTailConfigured.tailPropInfo_pos {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (h : H.IsTailConfigured ν ε) (i : V) : 0 < H.tailPropInfo ν ε i := h.2 i

end FinitePropInfo

end ImplicationHypergraph

namespace DirectedHypergraph

section CanonicalModelBridges

variable {V : Type*}

@[simp, grind =] theorem leafSet_toImplicationHypergraph (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.leafSet = G.leafSet := by rfl
@[simp, grind =] theorem sinkLeafSet_toImplicationHypergraph (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.sinkLeafSet = G.sinkLeafSet := by rfl
@[simp, grind =] theorem isStrict_toImplicationHypergraph_iff (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.IsStrict ↔ G.IsStrict := Iff.rfl
@[simp, grind =] theorem isMinimal_toImplicationHypergraph_iff (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.IsMinimal ↔ G.IsMinimal := Iff.rfl
theorem isMinimalStrict_toImplicationHypergraph_iff (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.IsMinimalStrict ↔ G.IsMinimalStrict := Iff.rfl
@[simp, grind =] theorem headEdges_toImplicationHypergraph (G : DirectedHypergraph V) (i : V) :
    G.toImplicationHypergraph.headEdges i = G.headEdges i := by rfl
@[simp, grind =] theorem tailEdges_toImplicationHypergraph (G : DirectedHypergraph V) (i : V) :
    G.toImplicationHypergraph.tailEdges i = G.tailEdges i := by rfl
@[simp, grind =] theorem leafVec_toImplicationHypergraph (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.leafVec = G.leafVec := by rfl
@[simp, grind =] theorem sinkLeafVec_toImplicationHypergraph (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.sinkLeafVec = G.sinkLeafVec := by rfl

section Finite

variable [Fintype V]

@[simp, grind =] theorem adjMatrix_toImplicationHypergraph (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.adjMatrix = G.adjMatrix := by rfl
@[simp, grind =] theorem tailAdjMatrix_toImplicationHypergraph (G : DirectedHypergraph V) :
    G.toImplicationHypergraph.tailAdjMatrix = G.tailAdjMatrix := by rfl
@[simp, grind =] theorem isPropInfoSolution_toImplicationHypergraph_iff (G : DirectedHypergraph V)
    (ν ε : ℝ) (I : V → ℝ) :
    G.toImplicationHypergraph.IsPropInfoSolution ν ε I ↔ G.IsPropInfoSolution ν ε I := Iff.rfl
@[simp, grind =] theorem isWellDefined_toImplicationHypergraph_iff (G : DirectedHypergraph V)
    (ν ε : ℝ) : G.toImplicationHypergraph.IsWellDefined ν ε ↔ G.IsWellDefined ν ε := Iff.rfl
@[simp, grind =] theorem propInfo_toImplicationHypergraph (G : DirectedHypergraph V) (ν ε : ℝ) :
    G.toImplicationHypergraph.propInfo ν ε = G.propInfo ν ε := by rfl
@[simp, grind =] theorem isConfigured_toImplicationHypergraph_iff (G : DirectedHypergraph V)
    (ν ε : ℝ) : G.toImplicationHypergraph.IsConfigured ν ε ↔ G.IsConfigured ν ε := Iff.rfl
@[simp, grind =] theorem isTailPropInfoSolution_toImplicationHypergraph_iff
    (G : DirectedHypergraph V) (ν ε : ℝ) (I : V → ℝ) :
    G.toImplicationHypergraph.IsTailPropInfoSolution ν ε I ↔ G.IsTailPropInfoSolution ν ε I :=
  Iff.rfl
@[simp, grind =] theorem isTailWellDefined_toImplicationHypergraph_iff (G : DirectedHypergraph V)
    (ν ε : ℝ) :
    G.toImplicationHypergraph.IsTailWellDefined ν ε ↔ G.IsTailWellDefined ν ε := Iff.rfl
@[simp, grind =] theorem tailPropInfo_toImplicationHypergraph (G : DirectedHypergraph V) (ν ε : ℝ) :
    G.toImplicationHypergraph.tailPropInfo ν ε = G.tailPropInfo ν ε := by rfl
@[simp, grind =] theorem isTailConfigured_toImplicationHypergraph_iff (G : DirectedHypergraph V)
    (ν ε : ℝ) :
    G.toImplicationHypergraph.IsTailConfigured ν ε ↔ G.IsTailConfigured ν ε := Iff.rfl

end Finite

end CanonicalModelBridges

end DirectedHypergraph

end Papers.arxiv_2502_00186
