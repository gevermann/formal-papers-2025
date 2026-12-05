module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamitra Chaudhuri, Yang Ni, and Anirban
   Bhattacharya, "Consistent Bayesian causal discovery for structural equation models with equal
   error variances", arXiv:2509.15197v2 (2026-03-23 revision, 2026-03-25 update),
   https://arxiv.org/abs/2509.15197. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Combinatorial DAG Preliminaries and Shifted Log-Ratio Bound

Foundational combinatorial and elementary real-analytic preliminaries for directed acyclic graph
(DAG) models (`arXiv:2509.15197v2`, Section 2 and Appendix):

1. **Parent finsets and canonical inclusions**: `parentFinset`, membership, coercion to
   `Digraph.inNeighborSet`, cardinality equality with `Digraph.inDegree`, monotonicity under
   spanning subdigraph inclusion, edge-count decomposition `sum_card_parentFinset`, strict
   monotonicity `arcCount_lt_of_lt`, and injective parent-subtype maps `parentInclusion`.
2. **Finite space of DAGs, non-supergraphs, and complete DAGs**: `dagFinset`, the subtype
   `AcyclicDigraph` with term-mode `Fintype` and `Bot`/`Inhabited` instances, finiteness and
   boundary lemmas (`nonempty_acyclicDigraph`, `subsingleton_acyclicDigraph_of_subsingleton`,
   `two_le_of_isAcyclic_of_ne_bot`), `nonSupergraphFinset`, `strictSupergraphFinset`, and
   `IsCompleteDAG` with the maximality equivalence `isCompleteDAG_iff_forall_not_lt` and
   `strictSupergraphFinset_eq_empty_iff`.
3. **Shifted log-ratio contraction**: `abs_log_add_sub_log_add_le`, showing that adding a
   nonnegative shift `t` contracts `|Real.log a - Real.log b|` for `a, b > 0`.

## Main declarations

- `Papers.arxiv_2509_15197.parentFinset`, `Papers.arxiv_2509_15197.sum_card_parentFinset`,
  `Papers.arxiv_2509_15197.arcCount_lt_of_lt`, `Papers.arxiv_2509_15197.parentInclusion`,
  `Papers.arxiv_2509_15197.parentInclusion_injective`
- `Papers.arxiv_2509_15197.dagFinset`, `Papers.arxiv_2509_15197.AcyclicDigraph`,
  `Papers.arxiv_2509_15197.subsingleton_acyclicDigraph_of_subsingleton`,
  `Papers.arxiv_2509_15197.two_le_of_isAcyclic_of_ne_bot`,
  `Papers.arxiv_2509_15197.nonSupergraphFinset`,
  `Papers.arxiv_2509_15197.nonSupergraphFinset_nonempty_iff`,
  `Papers.arxiv_2509_15197.strictSupergraphFinset`
- `Papers.arxiv_2509_15197.IsCompleteDAG`,
  `Papers.arxiv_2509_15197.isCompleteDAG_iff_toSimpleGraphInclusive_eq_top`,
  `Papers.arxiv_2509_15197.isCompleteDAG_iff_forall_not_lt`,
  `Papers.arxiv_2509_15197.strictSupergraphFinset_eq_empty_iff`,
  `Papers.arxiv_2509_15197.IsCompleteDAG.ne_bot_of_one_lt_card`
- `Papers.arxiv_2509_15197.abs_log_add_sub_log_add_le`

## Source correspondence

- `uai2026-template.tex`:
  - Section 2: `parentFinset`, `sum_card_parentFinset`, `AcyclicDigraph`, `dagFinset`.
  - Section 4, Theorem 2 & Appendix: `arcCount_lt_of_lt`, `nonSupergraphFinset`,
    `strictSupergraphFinset`, `IsCompleteDAG`, `isCompleteDAG_iff_forall_not_lt`,
    `strictSupergraphFinset_eq_empty_iff`.
  - Appendix, Lemma 2: `abs_log_add_sub_log_add_le`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15197

open Digraph

section ParentFinset

variable {V : Type*} [Fintype V]

/-- The finite set of parents of vertex `j` in a digraph `D` on a finite vertex type `V`. -/
noncomputable def parentFinset (D : Digraph V) (j : V) : Finset V := by
  classical exact Finset.univ.filter (fun k ↦ D.Adj k j)

/-- Definitional unfolding of `parentFinset`. -/
lemma parentFinset_def (D : Digraph V) (j : V) :
    parentFinset D j = by classical exact Finset.univ.filter (fun k ↦ D.Adj k j) := by rfl

/-- Membership in `parentFinset D j` characterizes incoming arcs `D.Adj k j`. -/
@[simp, grind =]
theorem mem_parentFinset_iff {D : Digraph V} {j k : V} :
    k ∈ parentFinset D j ↔ D.Adj k j := by
  classical simp [parentFinset_def]

/-- As a set, `parentFinset D j` coincides with `D.inNeighborSet j`. -/
@[simp]
theorem coe_parentFinset (D : Digraph V) (j : V) :
    (parentFinset D j : Set V) = D.inNeighborSet j := by
  ext k; simp

/-- The cardinality of `parentFinset D j` equals `D.inDegree j`. -/
@[simp]
theorem card_parentFinset (D : Digraph V) (j : V) :
    (parentFinset D j).card = D.inDegree j := by
  rw [inDegree_def, ← coe_parentFinset, Set.ncard_coe_finset]

/-- Every vertex has an empty parent finset in the empty digraph `⊥`. -/
@[simp]
theorem parentFinset_bot (j : V) : parentFinset (⊥ : Digraph V) j = ∅ := by
  ext k; simp

/-- Parent finsets are monotone with respect to spanning subdigraph inclusion. -/
@[gcongr]
theorem parentFinset_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (j : V) :
    parentFinset D₁ j ⊆ parentFinset D₂ j :=
  fun _ hk ↦ mem_parentFinset_iff.mpr (h (mem_parentFinset_iff.mp hk))

/-- Summing parent-set cardinalities over all vertices equals `D.arcCount`. -/
theorem sum_card_parentFinset (D : Digraph V) :
    ∑ j : V, (parentFinset D j).card = D.arcCount := by
  simp_rw [card_parentFinset, sum_inDegree_eq_arcCount]

/-- Strictly larger spanning digraphs on a finite vertex type have strictly more arcs. -/
theorem arcCount_lt_of_lt {D₁ D₂ : Digraph V} (h : D₁ < D₂) :
    D₁.arcCount < D₂.arcCount := by
  rw [arcCount_def, arcCount_def]
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun _ hp ↦ h.le hp, fun heq ↦ h.not_ge fun u v huv ↦ ?_⟩
  have hp : (u, v) ∈ D₁.arcSet := heq ▸ huv
  exact hp

/-- Canonical inclusion of parent subtypes induced by a spanning subdigraph relation `D₁ ≤ D₂`. -/
def parentInclusion {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (j : V)
    (k : ↥(parentFinset D₁ j)) : ↥(parentFinset D₂ j) :=
  ⟨k.1, parentFinset_mono h j k.2⟩

/-- Definitional unfolding of `parentInclusion`. -/
lemma parentInclusion_def {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (j : V)
    (k : ↥(parentFinset D₁ j)) :
    parentInclusion h j k = ⟨k.1, parentFinset_mono h j k.2⟩ := by rfl

/-- Coercing `parentInclusion h j k` back to `V` recovers `(k : V)`. -/
@[simp, grind =]
theorem coe_parentInclusion {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (j : V)
    (k : ↥(parentFinset D₁ j)) :
    (parentInclusion h j k : V) = k := by rfl

/-- The canonical parent inclusion `parentInclusion h j` is injective. -/
theorem parentInclusion_injective {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (j : V) :
    Function.Injective (parentInclusion h j) :=
  fun _ _ hk ↦ Subtype.ext (congrArg (Subtype.val : ↥(parentFinset D₂ j) → V) hk)

end ParentFinset

section AcyclicDigraphSection

/-- The finset of all directed acyclic graphs on a finite vertex type `V`. -/
noncomputable def dagFinset (V : Type*) [Fintype V] [DecidableEq V] : Finset (Digraph V) :=
  @Finset.filter (Digraph V) Digraph.IsAcyclic (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `dagFinset`. -/
lemma dagFinset_def (V : Type*) [Fintype V] [DecidableEq V] :
    dagFinset V =
      @Finset.filter (Digraph V) Digraph.IsAcyclic (Classical.decPred _) Finset.univ := by rfl

/-- A digraph belongs to `dagFinset V` if and only if it is acyclic. -/
@[simp, grind =]
theorem mem_dagFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} :
    D ∈ dagFinset V ↔ D.IsAcyclic := by
  classical simp [dagFinset_def]

/-- The type of directed acyclic graphs (DAGs) on a vertex type `V`. -/
def AcyclicDigraph (V : Type*) : Type _ := {D : Digraph V // D.IsAcyclic}

/-- Definitional unfolding of `AcyclicDigraph`. -/
lemma acyclicDigraph_def (V : Type*) :
    AcyclicDigraph V = {D : Digraph V // D.IsAcyclic} := rfl

namespace AcyclicDigraph

/-- The underlying digraph of an `AcyclicDigraph V`. -/
@[coe]
def toDigraph {V : Type*} (γ : AcyclicDigraph V) : Digraph V := γ.1

/-- Definitional unfolding of `AcyclicDigraph.toDigraph`. -/
lemma toDigraph_def {V : Type*} (γ : AcyclicDigraph V) : γ.toDigraph = γ.1 := rfl

/-- Coercion from an acyclic digraph to its underlying `Digraph V`. -/
instance instCoeOut {V : Type*} : CoeOut (AcyclicDigraph V) (Digraph V) := ⟨toDigraph⟩

/-- Extensionality for `AcyclicDigraph V` via the underlying `Digraph V`. -/
@[ext]
theorem ext {V : Type*} {γ₁ γ₂ : AcyclicDigraph V}
    (h : (γ₁ : Digraph V) = (γ₂ : Digraph V)) : γ₁ = γ₂ :=
  Subtype.ext h

/-- Every `γ : AcyclicDigraph V` is acyclic as a `Digraph V`. -/
theorem isAcyclic {V : Type*} (γ : AcyclicDigraph V) : (γ : Digraph V).IsAcyclic := γ.2

/-- The empty acyclic digraph on `V`. -/
protected def bot (V : Type*) : AcyclicDigraph V := ⟨⊥, isAcyclic_bot⟩

/-- `Bot` instance for `AcyclicDigraph V`, given by the empty digraph. -/
instance instBot {V : Type*} : Bot (AcyclicDigraph V) := ⟨AcyclicDigraph.bot V⟩

/-- Coercing `⊥ : AcyclicDigraph V` to `Digraph V` yields `⊥`. -/
@[simp]
theorem coe_bot {V : Type*} : ((⊥ : AcyclicDigraph V) : Digraph V) = ⊥ := rfl

/-- `Inhabited` instance for `AcyclicDigraph V`, defaulting to the empty digraph `⊥`. -/
instance instInhabited {V : Type*} : Inhabited (AcyclicDigraph V) := ⟨⊥⟩

/-- Coercing `⟨D, hD⟩ : AcyclicDigraph V` to `Digraph V` yields `D`. -/
@[simp]
theorem coe_mk {V : Type*} (D : Digraph V) (hD : D.IsAcyclic) :
    ((⟨D, hD⟩ : AcyclicDigraph V) : Digraph V) = D := rfl

/-- Finite type instance on `AcyclicDigraph V` constructed via `dagFinset V`. -/
noncomputable instance instFintype {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype (AcyclicDigraph V) :=
  Fintype.ofEquiv {D : Digraph V // D ∈ dagFinset V}
    { toFun := fun D ↦ ⟨D.1, mem_dagFinset_iff.mp D.2⟩
      invFun := fun γ ↦ ⟨γ.1, mem_dagFinset_iff.mpr γ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The cardinality of `AcyclicDigraph V` equals `(dagFinset V).card`. -/
theorem card_eq_card_dagFinset (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (AcyclicDigraph V) = (dagFinset V).card := by
  let e : AcyclicDigraph V ≃ {D : Digraph V // D ∈ dagFinset V} :=
    { toFun := fun γ ↦ ⟨γ.1, mem_dagFinset_iff.mpr γ.2⟩
      invFun := fun D ↦ ⟨D.1, mem_dagFinset_iff.mp D.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe (dagFinset V))

end AcyclicDigraph

/-- The type of acyclic digraphs on any vertex type `V` is nonempty, witnessed by `⊥`. -/
theorem nonempty_acyclicDigraph (V : Type*) : Nonempty (AcyclicDigraph V) :=
  ⟨⟨⊥, isAcyclic_bot⟩⟩

/-- On a subsingleton vertex type, `⊥` is the unique acyclic digraph. -/
theorem subsingleton_acyclicDigraph_of_subsingleton {V : Type*} [Subsingleton V] :
    Subsingleton (AcyclicDigraph V) := by
  refine ⟨fun γ₁ γ₂ ↦ AcyclicDigraph.ext ?_⟩
  ext u v
  obtain rfl : u = v := Subsingleton.elim u v
  exact iff_of_false (γ₁.isAcyclic.isLoopless.not_adj_self u)
    (γ₂.isAcyclic.isLoopless.not_adj_self u)

/-- A nonempty acyclic digraph on `Fin p` forces at least two vertices (`2 ≤ p`). -/
theorem two_le_of_isAcyclic_of_ne_bot {p : ℕ} {D : Digraph (Fin p)} (hD : D.IsAcyclic)
    (hne : D ≠ ⊥) : 2 ≤ p := by
  by_contra hp
  have hsub : Subsingleton (Fin p) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  apply hne
  ext u v
  obtain rfl : u = v := Subsingleton.elim u v
  exact iff_of_false (hD.isLoopless.not_adj_self u) id

section SupergraphFinsets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of acyclic digraphs on `V` that are not spanning supergraphs of `D₀`. -/
noncomputable def nonSupergraphFinset (D₀ : Digraph V) : Finset (AcyclicDigraph V) := by
  classical exact Finset.univ.filter (fun γ ↦ ¬ D₀ ≤ (γ : Digraph V))

/-- Definitional unfolding of `nonSupergraphFinset`. -/
lemma nonSupergraphFinset_def (D₀ : Digraph V) :
    nonSupergraphFinset D₀ =
      by classical exact Finset.univ.filter (fun γ ↦ ¬ D₀ ≤ (γ : Digraph V)) := by rfl

/-- Membership in `nonSupergraphFinset D₀` means `D₀` is not contained in `γ`. -/
@[simp, grind =]
theorem mem_nonSupergraphFinset_iff {D₀ : Digraph V} {γ : AcyclicDigraph V} :
    γ ∈ nonSupergraphFinset D₀ ↔ ¬ D₀ ≤ (γ : Digraph V) := by
  classical simp [nonSupergraphFinset_def]

/-- Every acyclic digraph is a supergraph of `⊥`, so `nonSupergraphFinset ⊥` is empty. -/
@[simp]
theorem nonSupergraphFinset_bot : nonSupergraphFinset (⊥ : Digraph V) = ∅ := by
  ext γ; simp

/-- There exists an acyclic non-supergraph of `D₀` if and only if `D₀ ≠ ⊥`. -/
theorem nonSupergraphFinset_nonempty_iff {D₀ : Digraph V} :
    (nonSupergraphFinset D₀).Nonempty ↔ D₀ ≠ ⊥ := by
  refine ⟨fun ⟨γ, hγ⟩ heq ↦ ?_, fun hne ↦ ⟨⊥, ?_⟩⟩
  · subst heq; simp at hγ
  · rw [mem_nonSupergraphFinset_iff, AcyclicDigraph.coe_bot]
    exact fun hle ↦ hne (le_antisymm hle bot_le)

/-- The finite set of acyclic digraphs on `V` that strictly contain `D₀`. -/
noncomputable def strictSupergraphFinset (D₀ : Digraph V) : Finset (AcyclicDigraph V) := by
  classical exact Finset.univ.filter (fun γ ↦ D₀ < (γ : Digraph V))

/-- Definitional unfolding of `strictSupergraphFinset`. -/
lemma strictSupergraphFinset_def (D₀ : Digraph V) :
    strictSupergraphFinset D₀ =
      by classical exact Finset.univ.filter (fun γ ↦ D₀ < (γ : Digraph V)) := by rfl

/-- Membership in `strictSupergraphFinset D₀` means `D₀ < γ`. -/
@[simp, grind =]
theorem mem_strictSupergraphFinset_iff {D₀ : Digraph V} {γ : AcyclicDigraph V} :
    γ ∈ strictSupergraphFinset D₀ ↔ D₀ < (γ : Digraph V) := by
  classical simp [strictSupergraphFinset_def]

end SupergraphFinsets

end AcyclicDigraphSection

section CompleteDAG

/-- A digraph `D` is a complete DAG if it is acyclic and every pair of distinct vertices is joined
by at least one directed arc. -/
def IsCompleteDAG {V : Type*} (D : Digraph V) : Prop :=
  D.IsAcyclic ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u

/-- Definitional unfolding of `IsCompleteDAG`. -/
lemma isCompleteDAG_def {V : Type*} (D : Digraph V) :
    IsCompleteDAG D = (D.IsAcyclic ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u) := by rfl

/-- Characterization of `IsCompleteDAG`. -/
@[grind =]
theorem isCompleteDAG_iff {V : Type*} {D : Digraph V} :
    IsCompleteDAG D ↔ D.IsAcyclic ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u := by rfl

/-- Every complete DAG is acyclic. -/
theorem IsCompleteDAG.isAcyclic {V : Type*} {D : Digraph V} (h : IsCompleteDAG D) :
    D.IsAcyclic := h.1

/-- Between any two distinct vertices of a complete DAG, at least one directed arc is present. -/
theorem IsCompleteDAG.adj_or_adj {V : Type*} {D : Digraph V} (h : IsCompleteDAG D)
    {u v : V} (hne : u ≠ v) : D.Adj u v ∨ D.Adj v u := h.2 hne

/-- A digraph is a complete DAG if and only if it is acyclic and its inclusive underlying simple
graph is complete (`⊤`). -/
theorem isCompleteDAG_iff_toSimpleGraphInclusive_eq_top {V : Type*} {D : Digraph V} :
    IsCompleteDAG D ↔ D.IsAcyclic ∧ D.toSimpleGraphInclusive = ⊤ := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hacyc, htop⟩ ↦ ⟨hacyc, fun u v hne ↦ ?_⟩⟩
  · ext u v
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    exact ⟨And.left, fun hne ↦ ⟨hne, h.2 hne⟩⟩
  · have hadj : D.toSimpleGraphInclusive.Adj u v := by rw [htop]; exact hne
    exact hadj.2

/-- An acyclic digraph `D` is a complete DAG if and only if no acyclic digraph strictly contains
`D`. -/
theorem isCompleteDAG_iff_forall_not_lt {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    IsCompleteDAG D ↔ ∀ γ : Digraph V, γ.IsAcyclic → ¬ D < γ := by
  constructor
  · intro hcomp γ hγ hlt
    have hnot : ¬ γ ≤ D := hlt.not_ge
    obtain ⟨u, v, huvγ, hnD⟩ : ∃ u v, γ.Adj u v ∧ ¬ D.Adj u v := by
      by_contra hall
      apply hnot
      intro u v huv
      by_contra hnuv
      exact hall ⟨u, v, huv, hnuv⟩
    have hne : u ≠ v := hγ.isLoopless.ne_of_adj huvγ
    have hDvu : D.Adj v u := (hcomp.adj_or_adj hne).resolve_left hnD
    exact hγ.isOriented huvγ (hlt.le hDvu)
  · intro hmax
    refine ⟨hD, fun u v hne ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    obtain ⟨l, hl⟩ := isAcyclic_iff_exists_linearOrder.mp hD
    let _ := l
    let γ : Digraph V := ⟨fun x y ↦ x < y⟩
    have hγ_acyc : γ.IsAcyclic :=
      isAcyclic_iff_exists_linearOrder.mpr ⟨l, fun _ _ h ↦ h⟩
    have hD_le : D ≤ γ := fun _ _ hxy ↦ hl hxy
    have hnot_le : ¬ γ ≤ D := by
      intro hle
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hnone.1 (hle hlt)
      · exact hnone.2 (hle hlt)
    exact hmax γ hγ_acyc (lt_of_le_not_ge hD_le hnot_le)

/-- For an acyclic digraph `D`, `strictSupergraphFinset D` is empty if and only if `D` is a
complete DAG. -/
@[simp]
theorem strictSupergraphFinset_eq_empty_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) :
    strictSupergraphFinset D = ∅ ↔ IsCompleteDAG D := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_strictSupergraphFinset_iff]
  rw [isCompleteDAG_iff_forall_not_lt hD]
  exact ⟨fun h γ hγ ↦ h ⟨γ, hγ⟩, fun h γ ↦ h γ.1 γ.2⟩

/-- Any complete DAG on a finite vertex type with at least two vertices has at least one arc. -/
theorem IsCompleteDAG.ne_bot_of_one_lt_card {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsCompleteDAG D) (hcard : 1 < Fintype.card V) : D ≠ ⊥ := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  intro hbot
  have hor := hD.adj_or_adj hne
  rw [hbot] at hor
  exact hor.elim id id

end CompleteDAG

section ShiftedLogRatio

/-- Adding a nonnegative shift `t` contracts the log-ratio distance `|Real.log a - Real.log b|`
for positive `a, b` (`arXiv:2509.15197v2`, Appendix Lemma 2). -/
theorem abs_log_add_sub_log_add_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    |Real.log (a + t) - Real.log (b + t)| ≤ |Real.log a - Real.log b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.log (a + t)), abs_sub_comm (Real.log a)]
    exact this hb ha (le_of_not_ge hab)
  have hat : 0 < a + t := add_pos_of_pos_of_nonneg ha ht
  have hbt : 0 < b + t := add_pos_of_pos_of_nonneg hb ht
  have habt : a + t ≤ b + t := add_le_add_left hab t
  rw [abs_sub_comm (Real.log (a + t)), abs_sub_comm (Real.log a)]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hat habt))]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab))]
  rw [← Real.log_div hbt.ne' hat.ne', ← Real.log_div hb.ne' ha.ne']
  refine Real.log_le_log (div_pos hbt hat) ?_
  rw [div_le_div_iff₀ hat ha]
  nlinarith

end ShiftedLogRatio

end Papers.arxiv_2509_15197
