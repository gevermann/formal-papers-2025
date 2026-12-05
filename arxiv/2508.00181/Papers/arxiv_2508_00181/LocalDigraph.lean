module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Flores, Elisenda Molina, Juan
   Tejada, "Measuring leadership and productivity in an organisational structure",
   arXiv:2508.00181, https://arxiv.org/abs/2508.00181v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00181.Defs

/-!
# Inessential Arcs, Successor Equivalence, Local Digraphs, and Competitors

This module defines the arc-deletion structural predicates, local neighborhood digraphs, and
competitor sets used to analyze how removing a reporting relationship affects the Average Forest
leadership measure:

- **Inessential arcs and successor equivalence**: `IsInessentialArc`,
  `IsAcyclic.isInessentialArc_iff`, `IsAcyclic.isInessentialArc_iff_transGen_deleteArc`,
  `HasInessentialArcProperty`, and `IsSuccessorEquivalent`.
- **Local digraphs**: `localVertexFinset`, `rawLocalDigraph` (literal statement without arc
  membership), and repaired `localDigraph` with its arc-deletion invariance characterization
  `localDigraph_eq_deleteArc_iff`.
- **Competitor sets**: `directCompetitors` ($DC(i_0, j_0)$) and `indirectCompetitors`
  ($IC(i_0, j_0)$).

## Main declarations

- `Papers.arxiv_2508_00181.IsInessentialArc`,
  `Papers.arxiv_2508_00181.IsAcyclic.isInessentialArc_iff`,
  `Papers.arxiv_2508_00181.IsAcyclic.isInessentialArc_iff_transGen_deleteArc`,
  `Papers.arxiv_2508_00181.IsAcyclic.strictPredecessorsFinset_deleteArc_of_isInessentialArc`,
  `Papers.arxiv_2508_00181.HasInessentialArcProperty`,
  `Papers.arxiv_2508_00181.IsSuccessorEquivalent`
- `Papers.arxiv_2508_00181.localVertexFinset`,
  `Papers.arxiv_2508_00181.rawLocalDigraph`,
  `Papers.arxiv_2508_00181.localDigraph`,
  `Papers.arxiv_2508_00181.localDigraph_le`,
  `Papers.arxiv_2508_00181.localDigraph_adj_iff`,
  `Papers.arxiv_2508_00181.localDigraph_eq_deleteArc_iff`
- `Papers.arxiv_2508_00181.directCompetitors`,
  `Papers.arxiv_2508_00181.indirectCompetitors`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`, Section 5):

- `\label{delarc}` (L675–682): `IsInessentialArc`, `HasInessentialArcProperty`.
- `\label{SE-property}` (L853–861): `IsSuccessorEquivalent`.
- L865–872: `localVertexFinset`, `rawLocalDigraph`, `localDigraph`.
- L944–945: `directCompetitors`, `indirectCompetitors`.

## Formalization Notes

1. **Notation in the inessential arc property (L681)**: the text refers to $\mathcal{G}_N^\Gamma$
   (earlier notation for $\mathcal{G}^N$) and writes $\xi(N, v, \Gamma) = \xi(v, \Gamma \setminus
   \{(i, j)\})$ suppressing $N$ on the right-hand side.
2. **Local digraph arc set (L870)**: the second disjunct defining $A_\Gamma(k)$ literally states
   $\{(i, j) \mid i \in \hat{P}_\Gamma(S_\Gamma(k)) \text{ and } j \in S_\Gamma(k)\}$ without
   requiring $(i, j) \in A_\Gamma$ (`rawLocalDigraph`). Without $(i, j) \in A_\Gamma$, invariance
   of $A_\Gamma(k)$ under arc deletion fails to guarantee invariance of $AF_k$ (for instance at
   vertex $5$ when deleting $(1, 3)$ in the 5-vertex example). Adding `D.Adj u v` yields
   the repaired `localDigraph`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section ArcDeletionPredicates

variable {N : Type*} [Fintype N]

/-- An arc `(i, j)` in `D` is inessential if `i ∉ D.strictSuccessorsFinset j` and there exists an
alternative immediate successor `i'` of `i` with `i ∉ D.strictSuccessorsFinset i'` and
`j ∈ D.strictSuccessorsFinset i'`. -/
def IsInessentialArc (D : Digraph N) (i j : N) : Prop :=
  D.Adj i j ∧ i ∉ D.strictSuccessorsFinset j ∧
    ∃ i' : N, D.Adj i i' ∧ i ∉ D.strictSuccessorsFinset i' ∧ j ∈ D.strictSuccessorsFinset i'

/-- Definitional unfolding of `IsInessentialArc`. -/
theorem isInessentialArc_def (D : Digraph N) (i j : N) :
    IsInessentialArc D i j =
      (D.Adj i j ∧ i ∉ D.strictSuccessorsFinset j ∧
        ∃ i' : N,
          D.Adj i i' ∧ i ∉ D.strictSuccessorsFinset i' ∧ j ∈ D.strictSuccessorsFinset i') :=
  rfl

/-- Logical characterization of `IsInessentialArc`. -/
@[grind =] theorem isInessentialArc_iff {D : Digraph N} {i j : N} :
    IsInessentialArc D i j ↔
      D.Adj i j ∧ i ∉ D.strictSuccessorsFinset j ∧
        ∃ i' : N,
          D.Adj i i' ∧ i ∉ D.strictSuccessorsFinset i' ∧ j ∈ D.strictSuccessorsFinset i' :=
  .rfl

/-- On an acyclic digraph `D`, `(i, j)` is inessential if and only if `D.Adj i j` and there
exists an immediate successor `i'` of `i` strictly reaching `j`. -/
theorem IsAcyclic.isInessentialArc_iff {D : Digraph N} (hD : D.IsAcyclic) {i j : N} :
    IsInessentialArc D i j ↔
      D.Adj i j ∧ ∃ i' : N, D.Adj i i' ∧ j ∈ D.strictSuccessorsFinset i' := by
  simp only [Papers.arxiv_2508_00181.isInessentialArc_iff, mem_strictSuccessorsFinset]
  constructor
  · rintro ⟨hij, _, i', hii', _, hi'j⟩
    exact ⟨hij, i', hii', hi'j⟩
  · rintro ⟨hij, i', hii', hi'j⟩
    refine ⟨hij, fun hji ↦ hD i (TransGen.head hij hji), i', hii',
      fun hi'i ↦ hD i (TransGen.head hii' hi'i), hi'j⟩

/-- On an acyclic digraph `D`, `(i, j)` is inessential if and only if `D.Adj i j` and `j` remains
strictly reachable from `i` after deleting `(i, j)`. -/
theorem IsAcyclic.isInessentialArc_iff_transGen_deleteArc {D : Digraph N} (hD : D.IsAcyclic)
    {i j : N} :
    IsInessentialArc D i j ↔ D.Adj i j ∧ TransGen (D.deleteArc i j).Adj i j := by
  rw [IsAcyclic.isInessentialArc_iff hD]
  constructor
  · rintro ⟨hij, i', hii', hi'j⟩
    refine ⟨hij, ?_⟩
    have hi'j_tr : TransGen D.Adj i' j := mem_strictSuccessorsFinset.mp hi'j
    have hne_ij : i' ≠ j := fun heq ↦ hD j (heq ▸ hi'j_tr)
    have hii'_del : (D.deleteArc i j).Adj i i' :=
      (deleteArc_adj D i j i i').mpr ⟨hii', fun h ↦ hne_ij h.2⟩
    have hpath : ∀ {x : N}, TransGen D.Adj i' x → TransGen (D.deleteArc i j).Adj i' x := by
      intro x hix
      induction hix with
      | @single y hy =>
        refine .single ((deleteArc_adj D i j i' y).mpr ⟨hy, ?_⟩)
        rintro ⟨hai, _⟩
        exact hD i (TransGen.single (hai ▸ hii'))
      | @tail a b hia hab ih =>
        refine ih.tail ((deleteArc_adj D i j a b).mpr ⟨hab, ?_⟩)
        rintro ⟨hai, _⟩
        exact hD i (TransGen.head hii' (hai ▸ hia))
    exact TransGen.head hii'_del (hpath hi'j_tr)
  · rintro ⟨hij, hdel⟩
    obtain ⟨i', hii', hi'j⟩ := TransGen.head'_iff.mp hdel
    have hii'D : D.Adj i i' := ((deleteArc_adj D i j i i').mp hii').1
    have hne_ij : i' ≠ j := fun h ↦ ((deleteArc_adj D i j i i').mp hii').2 ⟨rfl, h⟩
    have hi'j_tr : TransGen (D.deleteArc i j).Adj i' j := by
      rcases reflTransGen_iff_eq_or_transGen.mp hi'j with rfl | htr
      · exact absurd rfl hne_ij
      · exact htr
    exact ⟨hij, i', hii'D, mem_strictSuccessorsFinset.mpr
      (TransGen.mono (D.deleteArc_le i j) _ _ hi'j_tr)⟩

/-- Deleting an inessential arc from an acyclic digraph leaves the strict predecessor finset of
every vertex unchanged. -/
theorem IsAcyclic.strictPredecessorsFinset_deleteArc_of_isInessentialArc {D : Digraph N}
    (hD : D.IsAcyclic) {i j : N} (h : IsInessentialArc D i j) (k : N) :
    (D.deleteArc i j).strictPredecessorsFinset k = D.strictPredecessorsFinset k := by
  have hdel : TransGen (D.deleteArc i j).Adj i j :=
    ((IsAcyclic.isInessentialArc_iff_transGen_deleteArc hD).mp h).2
  ext u
  simp only [mem_strictPredecessorsFinset]
  refine ⟨fun hu ↦ TransGen.mono (D.deleteArc_le i j) _ _ hu, fun hu ↦ ?_⟩
  induction hu with
  | @single y huy =>
    by_cases hne : u = i ∧ y = j
    · rcases hne with ⟨rfl, rfl⟩
      exact hdel
    · exact .single ((deleteArc_adj D i j u y).mpr ⟨huy, hne⟩)
  | @tail a b hua hab ih =>
    by_cases hne : a = i ∧ b = j
    · rcases hne with ⟨rfl, rfl⟩
      exact ih.trans hdel
    · exact ih.tail ((deleteArc_adj D i j a b).mpr ⟨hab, hne⟩)

/-- A leadership measure `ξ` satisfies the inessential arc property if deleting any inessential arc
leaves `ξ` unchanged on all agents. -/
def HasInessentialArcProperty (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  ∀ (S : OrgSituation N) (i j : N),
    IsInessentialArc S.digraph i j →
      ∀ k : N, ξ S.digraph S.game k = ξ (S.digraph.deleteArc i j) S.game k

/-- Definitional unfolding of `HasInessentialArcProperty`. -/
theorem hasInessentialArcProperty_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    HasInessentialArcProperty ξ =
      (∀ (S : OrgSituation N) (i j : N),
        IsInessentialArc S.digraph i j →
          ∀ k : N, ξ S.digraph S.game k = ξ (S.digraph.deleteArc i j) S.game k) :=
  rfl

/-- Logical characterization of `HasInessentialArcProperty`. -/
@[grind =] theorem hasInessentialArcProperty_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    HasInessentialArcProperty ξ ↔
      ∀ (S : OrgSituation N) (i j : N),
        IsInessentialArc S.digraph i j →
          ∀ k : N, ξ S.digraph S.game k = ξ (S.digraph.deleteArc i j) S.game k :=
  .rfl

/-- A leadership measure `ξ` is successor equivalent (SE) if deleting an arc `(i₀, j₀)` leaves
the measure unchanged on all closed successors `k ∈ S.digraph.closedSuccessorsFinset j₀`. -/
def IsSuccessorEquivalent (ξ : Digraph N → TuGame N ℝ → N → ℝ) : Prop :=
  ∀ (S : OrgSituation N) (i₀ j₀ : N), S.digraph.Adj i₀ j₀ →
    ∀ k ∈ S.digraph.closedSuccessorsFinset j₀,
      ξ S.digraph S.game k = ξ (S.digraph.deleteArc i₀ j₀) S.game k

/-- Definitional unfolding of `IsSuccessorEquivalent`. -/
theorem isSuccessorEquivalent_def (ξ : Digraph N → TuGame N ℝ → N → ℝ) :
    IsSuccessorEquivalent ξ =
      (∀ (S : OrgSituation N) (i₀ j₀ : N), S.digraph.Adj i₀ j₀ →
        ∀ k ∈ S.digraph.closedSuccessorsFinset j₀,
          ξ S.digraph S.game k = ξ (S.digraph.deleteArc i₀ j₀) S.game k) :=
  rfl

/-- Logical characterization of `IsSuccessorEquivalent`. -/
@[grind =] theorem isSuccessorEquivalent_iff {ξ : Digraph N → TuGame N ℝ → N → ℝ} :
    IsSuccessorEquivalent ξ ↔
      ∀ (S : OrgSituation N) (i₀ j₀ : N), S.digraph.Adj i₀ j₀ →
        ∀ k ∈ S.digraph.closedSuccessorsFinset j₀,
          ξ S.digraph S.game k = ξ (S.digraph.deleteArc i₀ j₀) S.game k :=
  .rfl

end ArcDeletionPredicates

section LocalDigraphAndCompetitors

variable {N : Type*} [Fintype N]

/-- The local vertex set `SP_D(k) = \bar{S}_D(k) ∪ \hat{P}_D(S_D(k))` associated to vertex `k`
in digraph `D`. -/
noncomputable def localVertexFinset [DecidableEq N] (D : Digraph N) (k : N) : Finset N :=
  D.closedSuccessorsFinset k ∪ (D.strictSuccessorsFinset k).biUnion D.inNeighborsFinset

/-- Definitional unfolding of `localVertexFinset`. -/
theorem localVertexFinset_def [DecidableEq N] (D : Digraph N) (k : N) :
    localVertexFinset D k =
      D.closedSuccessorsFinset k ∪ (D.strictSuccessorsFinset k).biUnion D.inNeighborsFinset :=
  rfl

/-- Membership characterization for `localVertexFinset`. -/
@[simp, grind =] theorem mem_localVertexFinset [DecidableEq N] {D : Digraph N} {k v : N} :
    v ∈ localVertexFinset D k ↔
      ReflTransGen D.Adj k v ∨ ∃ w : N, TransGen D.Adj k w ∧ D.Adj v w := by
  simp [localVertexFinset_def]

/-- Literal un-repaired local digraph of `D` at `k` matching the second disjunct without
requiring `D.Adj u v`. -/
noncomputable def rawLocalDigraph (D : Digraph N) (k : N) : Digraph N where
  Adj u v :=
    (D.Adj u v ∧ u ∈ D.closedSuccessorsFinset k ∧ v ∈ D.closedSuccessorsFinset k) ∨
      ((∃ w ∈ D.strictSuccessorsFinset k, D.Adj u w) ∧ v ∈ D.strictSuccessorsFinset k)

/-- Definitional unfolding of `rawLocalDigraph`. -/
theorem rawLocalDigraph_def (D : Digraph N) (k : N) :
    rawLocalDigraph D k =
      ⟨fun u v ↦
        (D.Adj u v ∧ u ∈ D.closedSuccessorsFinset k ∧ v ∈ D.closedSuccessorsFinset k) ∨
          ((∃ w ∈ D.strictSuccessorsFinset k, D.Adj u w) ∧ v ∈ D.strictSuccessorsFinset k)⟩ :=
  rfl

/-- Adjacency characterization for `rawLocalDigraph`. -/
@[simp, grind =] theorem rawLocalDigraph_adj (D : Digraph N) (k u v : N) :
    (rawLocalDigraph D k).Adj u v ↔
      (D.Adj u v ∧ ReflTransGen D.Adj k u ∧ ReflTransGen D.Adj k v) ∨
        ((∃ w : N, TransGen D.Adj k w ∧ D.Adj u w) ∧ TransGen D.Adj k v) := by
  change ((D.Adj u v ∧ u ∈ D.closedSuccessorsFinset k ∧ v ∈ D.closedSuccessorsFinset k) ∨
    ((∃ w ∈ D.strictSuccessorsFinset k, D.Adj u w) ∧ v ∈ D.strictSuccessorsFinset k)) ↔ _
  simp only [mem_closedSuccessorsFinset, mem_strictSuccessorsFinset]

/-- Repaired local digraph of `D` at `k`, retaining only genuine arcs `D.Adj u v` in the local
neighborhood of `k`'s successors. -/
noncomputable def localDigraph (D : Digraph N) (k : N) : Digraph N where
  Adj u v :=
    D.Adj u v ∧
      ((u ∈ D.closedSuccessorsFinset k ∧ v ∈ D.closedSuccessorsFinset k) ∨
        ((∃ w ∈ D.strictSuccessorsFinset k, D.Adj u w) ∧ v ∈ D.strictSuccessorsFinset k))

/-- Definitional unfolding of `localDigraph`. -/
theorem localDigraph_def (D : Digraph N) (k : N) :
    localDigraph D k =
      ⟨fun u v ↦
        D.Adj u v ∧
          ((u ∈ D.closedSuccessorsFinset k ∧ v ∈ D.closedSuccessorsFinset k) ∨
            ((∃ w ∈ D.strictSuccessorsFinset k, D.Adj u w) ∧
              v ∈ D.strictSuccessorsFinset k))⟩ :=
  rfl

/-- Adjacency characterization for `localDigraph`. -/
@[simp, grind =] theorem localDigraph_adj (D : Digraph N) (k u v : N) :
    (localDigraph D k).Adj u v ↔
      D.Adj u v ∧
        ((ReflTransGen D.Adj k u ∧ ReflTransGen D.Adj k v) ∨
          ((∃ w : N, TransGen D.Adj k w ∧ D.Adj u w) ∧ TransGen D.Adj k v)) := by
  change (D.Adj u v ∧
    ((u ∈ D.closedSuccessorsFinset k ∧ v ∈ D.closedSuccessorsFinset k) ∨
      ((∃ w ∈ D.strictSuccessorsFinset k, D.Adj u w) ∧
        v ∈ D.strictSuccessorsFinset k))) ↔ _
  simp only [mem_closedSuccessorsFinset, mem_strictSuccessorsFinset]

/-- Every arc of `localDigraph D k` is an arc of `D`. -/
theorem localDigraph_le (D : Digraph N) (k : N) : localDigraph D k ≤ D :=
  fun _ _ h ↦ h.1

/-- Every arc of `localDigraph D k` is an arc of `rawLocalDigraph D k`. -/
theorem localDigraph_le_rawLocalDigraph (D : Digraph N) (k : N) :
    localDigraph D k ≤ rawLocalDigraph D k := by
  intro u v huv
  rw [localDigraph_adj] at huv
  rw [rawLocalDigraph_adj]
  rcases huv.2 with h1 | h2
  · exact .inl ⟨huv.1, h1.1, h1.2⟩
  · exact .inr h2

/-- An ordered pair `(u, v)` is an arc of `localDigraph D k` if and only if `D.Adj u v` and
`v ∈ D.strictSuccessorsFinset k`. -/
theorem localDigraph_adj_iff (D : Digraph N) (k u v : N) :
    (localDigraph D k).Adj u v ↔ D.Adj u v ∧ v ∈ D.strictSuccessorsFinset k := by
  rw [localDigraph_adj, mem_strictSuccessorsFinset]
  constructor
  · rintro ⟨huv, ⟨hku, _⟩ | ⟨_, hkv⟩⟩
    · exact ⟨huv, TransGen.tail' hku huv⟩
    · exact ⟨huv, hkv⟩
  · rintro ⟨huv, hkv⟩
    exact ⟨huv, .inr ⟨⟨v, hkv, huv⟩, hkv⟩⟩

/-- Deleting an arc `(i₀, j₀)` from a digraph `D` leaves `localDigraph D k` unchanged if and only if
`j₀ ∉ D.strictSuccessorsFinset k`. -/
theorem localDigraph_eq_deleteArc_iff {D : Digraph N} {i₀ j₀ : N} (hij : D.Adj i₀ j₀) (k : N) :
    localDigraph D k = localDigraph (D.deleteArc i₀ j₀) k ↔ j₀ ∉ D.strictSuccessorsFinset k := by
  let D' := D.deleteArc i₀ j₀
  constructor
  · intro heq hj₀
    have hadj : (localDigraph D k).Adj i₀ j₀ :=
      (localDigraph_adj_iff D k i₀ j₀).mpr ⟨hij, hj₀⟩
    rw [heq] at hadj
    have hdel : D'.Adj i₀ j₀ := localDigraph_le D' k hadj
    exact ((deleteArc_adj D i₀ j₀ i₀ j₀).mp hdel).2 ⟨rfl, rfl⟩
  · intro hj₀
    rw [mem_strictSuccessorsFinset] at hj₀
    have htr : ∀ x : N, TransGen D.Adj k x → TransGen D'.Adj k x := by
      intro x hkx
      induction hkx with
      | @single y hky =>
        refine .single ((deleteArc_adj D i₀ j₀ k y).mpr ⟨hky, ?_⟩)
        rintro ⟨rfl, rfl⟩
        exact hj₀ (.single hky)
      | @tail a b hka hab ih =>
        refine ih.tail ((deleteArc_adj D i₀ j₀ a b).mpr ⟨hab, ?_⟩)
        rintro ⟨rfl, rfl⟩
        exact hj₀ (hka.tail hab)
    ext u v
    rw [localDigraph_adj_iff D k u v, localDigraph_adj_iff D' k u v]
    simp only [mem_strictSuccessorsFinset]
    constructor
    · rintro ⟨huv, hkv⟩
      have hne : ¬ (u = i₀ ∧ v = j₀) := by
        rintro ⟨rfl, rfl⟩
        exact hj₀ hkv
      exact ⟨(deleteArc_adj D i₀ j₀ u v).mpr ⟨huv, hne⟩, htr v hkv⟩
    · rintro ⟨huv, hkv⟩
      exact ⟨D.deleteArc_le i₀ j₀ huv, TransGen.mono (D.deleteArc_le i₀ j₀) _ _ hkv⟩

/-- Direct competitors of `i₀` over `j₀` in digraph `D`: immediate predecessors of `j₀` other
than `i₀`. -/
noncomputable def directCompetitors [DecidableEq N] (D : Digraph N) (i₀ j₀ : N) : Finset N :=
  (D.inNeighborsFinset j₀).erase i₀

/-- Definitional unfolding of `directCompetitors`. -/
theorem directCompetitors_def [DecidableEq N] (D : Digraph N) (i₀ j₀ : N) :
    directCompetitors D i₀ j₀ = (D.inNeighborsFinset j₀).erase i₀ :=
  rfl

/-- Membership characterization for `directCompetitors`. -/
@[simp, grind =] theorem mem_directCompetitors [DecidableEq N] {D : Digraph N} {i₀ j₀ k : N} :
    k ∈ directCompetitors D i₀ j₀ ↔ k ≠ i₀ ∧ D.Adj k j₀ := by
  simp [directCompetitors_def]

/-- Indirect competitors of `i₀` over `j₀` in digraph `D`: strict predecessors of direct
competitors of `i₀` over `j₀`. -/
noncomputable def indirectCompetitors [DecidableEq N] (D : Digraph N) (i₀ j₀ : N) : Finset N :=
  (directCompetitors D i₀ j₀).biUnion D.strictPredecessorsFinset

/-- Definitional unfolding of `indirectCompetitors`. -/
theorem indirectCompetitors_def [DecidableEq N] (D : Digraph N) (i₀ j₀ : N) :
    indirectCompetitors D i₀ j₀ =
      (directCompetitors D i₀ j₀).biUnion D.strictPredecessorsFinset :=
  rfl

/-- Membership characterization for `indirectCompetitors`. -/
@[simp, grind =] theorem mem_indirectCompetitors [DecidableEq N] {D : Digraph N} {i₀ j₀ u : N} :
    u ∈ indirectCompetitors D i₀ j₀ ↔ ∃ k : N, k ≠ i₀ ∧ D.Adj k j₀ ∧ TransGen D.Adj u k := by
  simp [indirectCompetitors_def, and_assoc]

end LocalDigraphAndCompetitors

end Papers.arxiv_2508_00181
