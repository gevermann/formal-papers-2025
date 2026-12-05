module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Papers.arxiv_2505_09584.NestedFan

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith

/-!
# Complete-Graph Cycle Matroid, Ardila–Klivans Ultrametric Characterization, and Clique Cones

This module constructs the complete graph $K_p$ (`completeGraph p`) on `Fin p` with edge carrier
`CompleteGraphEdge p` of cardinality $\binom{p}{2}$ and its graphic cycle matroid
$M(K_p)$ (`completeGraphMatroid p`), establishes its matroidal properties (ground set `Set.univ`,
looplessness, triangle circuits, connectedness, and rank $p - 1$), proves the Ardila–Klivans
characterization identifying the Bergman fan $\widetilde{\mathcal{B}}(M(K_p))$ with weight vectors
satisfying the three-point ultrametric inequality, classifies the connected flats and
Feichtner–Sturmfels nested sets of $M(K_p)$ in terms of laminar families of proper nonsingleton
vertex clusters (rooted phylogenetic tree topologies on $p$ leaves, bounded in size by $p - 2$ with
equality characterizing maximal nested cones), and exhibits distinct concrete maximal nested cones
of $M(K_4)$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_09584.CompleteGraphEdge`, `Papers.arxiv_2505_09584.mkCompleteEdge`,
  `Papers.arxiv_2505_09584.completeGraph`, `Papers.arxiv_2505_09584.completeGraphMatroid`:
  the $\binom{p}{2}$-element edge carrier, unordered-pair constructor, complete graph $K_p$, and
  graphic cycle matroid $M(K_p)$.
- `Papers.arxiv_2505_09584.completeGraphMatroid_ground`,
  `Papers.arxiv_2505_09584.instLooplessCompleteGraphMatroid`,
  `Papers.arxiv_2505_09584.triangleCircuit`,
  `Papers.arxiv_2505_09584.instConnectedCompleteGraphMatroid`,
  `Papers.arxiv_2505_09584.connected_completeGraphMatroid`,
  `Papers.arxiv_2505_09584.rank_completeGraphMatroid`,
  `Papers.arxiv_2505_09584.two_le_rank_completeGraphMatroid`:
  core matroidal properties, triangle circuits, connectivity, and rank of $M(K_p)$.
- `Papers.arxiv_2505_09584.mem_bergmanFan_completeGraphMatroid_iff`,
  `Papers.arxiv_2505_09584.mem_bergmanFan_completeGraphMatroid_iff_triangles`:
  Ardila–Klivans characterization of $\widetilde{\mathcal{B}}(M(K_p))$ via the three-point
  ultrametric condition.
- `Papers.arxiv_2505_09584.cliqueEdges`,
  `Papers.arxiv_2505_09584.isConnectedFlat_cliqueEdges`,
  `Papers.arxiv_2505_09584.isConnectedFlat_completeGraphMatroid_iff`,
  `Papers.arxiv_2505_09584.IsClusterLaminar`,
  `Papers.arxiv_2505_09584.isNestedSet_image_cliqueEdges_iff`,
  `Papers.arxiv_2505_09584.isNestedSet_completeGraphMatroid_iff`,
  `Papers.arxiv_2505_09584.ncard_le_of_isNestedSet_completeGraphMatroid`,
  `Papers.arxiv_2505_09584.isMaximalNestedCone_completeGraphMatroid_iff_ncard_eq`:
  clique flats, connected-flat classification, cluster-laminarity bijection, and cardinality
  characterization of maximal cones of $\mathcal{N}(M(K_p))$.
- `Papers.arxiv_2505_09584.k4MaximalNestedSet₁`,
  `Papers.arxiv_2505_09584.k4MaximalNestedSet₂`,
  `Papers.arxiv_2505_09584.isMaximalNestedCone_k4MaximalNestedSet₁`,
  `Papers.arxiv_2505_09584.isMaximalNestedCone_k4MaximalNestedSet₂`,
  `Papers.arxiv_2505_09584.nestedCone_k4MaximalNestedSet₁_ne_two`:
  explicit distinct maximal nested cones of $M(K_4)$.

## Source correspondence

In `prototype.tex`:
- Section 1 & Section 2.2 (lines 114, 186, 231–238, 339–344, 477):
  `completeGraph`, `completeGraphMatroid`, `mem_bergmanFan_completeGraphMatroid_iff`,
  `cliqueEdges`, `isConnectedFlat_completeGraphMatroid_iff`, `IsClusterLaminar`,
  `isNestedSet_completeGraphMatroid_iff`, `isMaximalNestedCone_completeGraphMatroid_iff_ncard_eq`,
  `isMaximalNestedCone_k4MaximalNestedSet₁`, `isMaximalNestedCone_k4MaximalNestedSet₂`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_09584

open Set Matroid
open scoped Graph BigOperators

/-! ### 1. Complete Graph Edge Carrier and Multigraph Structure -/

section CompleteGraph

/-- The edge carrier of the complete graph $K_p$ on `Fin p`, consisting of unordered pairs of
distinct vertices in `Fin p`. -/
abbrev CompleteGraphEdge (p : ℕ) : Type := {e : Sym2 (Fin p) // ¬ e.IsDiag}

/-- The number of edges of $K_p$ is $\binom{p}{2}$. -/
theorem card_completeGraphEdge (p : ℕ) : Fintype.card (CompleteGraphEdge p) = p.choose 2 :=
  (Sym2.card_subtype_not_diag (α := Fin p)).trans (by simp)

/-- Construct an edge of $K_p$ from two distinct vertices `i ≠ j` in `Fin p`. -/
def mkCompleteEdge {p : ℕ} (i j : Fin p) (hij : i ≠ j) : CompleteGraphEdge p :=
  ⟨s(i, j), by simpa using hij⟩

/-- Unfolded definition of `mkCompleteEdge`. -/
theorem mkCompleteEdge_def {p : ℕ} (i j : Fin p) (hij : i ≠ j) :
    mkCompleteEdge i j hij = ⟨s(i, j), by simpa using hij⟩ := rfl

/-- Underlying unordered pair of `mkCompleteEdge i j hij`. -/
@[simp, grind =]
theorem val_mkCompleteEdge {p : ℕ} (i j : Fin p) (hij : i ≠ j) :
    (mkCompleteEdge i j hij).1 = s(i, j) := rfl

/-- Symmetry of `mkCompleteEdge` in its two endpoint arguments. -/
theorem mkCompleteEdge_symm {p : ℕ} (i j : Fin p) (hij : i ≠ j) :
    mkCompleteEdge i j hij = mkCompleteEdge j i hij.symm :=
  Subtype.ext Sym2.eq_swap

/-- Equality of two `mkCompleteEdge` constructors holds if and only if they have the same unordered
endpoints. -/
@[simp]
theorem mkCompleteEdge_eq_iff {p : ℕ} {i j k l : Fin p} {hij : i ≠ j} {hkl : k ≠ l} :
    mkCompleteEdge i j hij = mkCompleteEdge k l hkl ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  simp [Subtype.ext_iff]

/-- Membership of a vertex in `(mkCompleteEdge i j hij).1`. -/
@[grind =]
theorem mem_mkCompleteEdge_iff {p : ℕ} {x i j : Fin p} {hij : i ≠ j} :
    x ∈ (mkCompleteEdge i j hij).1 ↔ x = i ∨ x = j := by
  simp

/-- Every edge `e : CompleteGraphEdge p` arises as `mkCompleteEdge i j hij` for two distinct
vertices `i ≠ j`. -/
theorem exists_mkCompleteEdge {p : ℕ} (e : CompleteGraphEdge p) :
    ∃ (i j : Fin p) (hij : i ≠ j), e = mkCompleteEdge i j hij := by
  obtain ⟨z, hz⟩ := e
  refine Sym2.ind (fun i j hij ↦ ?_) z hz
  have hne : i ≠ j := by simpa using hij
  exact ⟨i, j, hne, rfl⟩

/-- `CompleteGraphEdge p` is nonempty whenever `2 ≤ p`. -/
theorem nonempty_completeGraphEdge {p : ℕ} (hp : 2 ≤ p) : Nonempty (CompleteGraphEdge p) :=
  ⟨mkCompleteEdge ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)⟩

/-- `CompleteGraphEdge p` is nonempty if and only if `2 ≤ p`. -/
theorem nonempty_completeGraphEdge_iff {p : ℕ} : Nonempty (CompleteGraphEdge p) ↔ 2 ≤ p := by
  refine ⟨fun ⟨e⟩ ↦ ?_, nonempty_completeGraphEdge⟩
  obtain ⟨i, j, hij, _⟩ := exists_mkCompleteEdge e
  omega

/-- For `p ≤ 2`, `CompleteGraphEdge p` has at most one element. -/
theorem subsingleton_completeGraphEdge_of_le_two {p : ℕ} (hp : p ≤ 2) :
    Subsingleton (CompleteGraphEdge p) := by
  refine Fintype.card_le_one_iff_subsingleton.mp ?_
  rw [card_completeGraphEdge]
  interval_cases p <;> decide

/-- The complete graph $K_p$ on vertex set `Set.univ : Set (Fin p)` and edge set
`Set.univ : Set (CompleteGraphEdge p)`, where an edge `e` links `x` and `y` precisely when
`e.1 = s(x, y)`. -/
def completeGraph (p : ℕ) : Graph (Fin p) (CompleteGraphEdge p) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := e.1 = s(x, y)
  isLink_symm := by
    intro _ _
    exact ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro _ _ _ _ _ h1 h2
    exact (Sym2.eq_iff.mp (h1.symm.trans h2)).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  edge_mem_iff_exists_isLink := by
    intro e
    simp only [mem_univ, true_iff]
    obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
    exact ⟨i, j, rfl⟩
  left_mem_of_isLink := by
    intro _ _ _ _
    exact mem_univ _

/-- The vertex set of `completeGraph p` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_completeGraph (p : ℕ) : V(completeGraph p) = Set.univ := rfl

/-- The edge set of `completeGraph p` is `Set.univ`. -/
@[simp, grind =]
theorem edgeSet_completeGraph (p : ℕ) : E(completeGraph p) = Set.univ := rfl

/-- Link characterization in `completeGraph p`. -/
@[simp, grind =]
theorem completeGraph_isLink {p : ℕ} {e : CompleteGraphEdge p} {x y : Fin p} :
    (completeGraph p).IsLink e x y ↔ e.1 = s(x, y) := Iff.rfl

/-- `mkCompleteEdge i j hij` links `i` and `j` in `completeGraph p`. -/
theorem completeGraph_isLink_mkCompleteEdge {p : ℕ} (i j : Fin p) (hij : i ≠ j) :
    (completeGraph p).IsLink (mkCompleteEdge i j hij) i j := rfl

/-- `completeGraph p` is a simple multigraph (hence also loopless). -/
instance instSimpleCompleteGraph (p : ℕ) : (completeGraph p).Simple where
  not_isLoopAt e x h := e.2 (by
    have hlink : e.1 = s(x, x) := completeGraph_isLink.mp (Graph.isLink_self_iff.mpr h)
    simp [hlink])
  eq_of_isLink _ _ _ _ he hf :=
    Subtype.ext ((completeGraph_isLink.mp he).trans (completeGraph_isLink.mp hf).symm)

/-- When `1 ≤ p`, `completeGraph p` is a connected multigraph. -/
theorem connected_completeGraph {p : ℕ} (hp : 1 ≤ p) : (completeGraph p).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨⟨0, hp⟩, mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · exact Graph.Reachable.refl (mem_univ x)
  · exact (completeGraph_isLink_mkCompleteEdge x y hxy).reachable

/-- When `1 ≤ p`, `completeGraph p` has a single connected component. -/
@[simp]
theorem componentCount_completeGraph {p : ℕ} (hp : 1 ≤ p) :
    (completeGraph p).componentCount = 1 :=
  Graph.componentCount_eq_one_iff.mpr (connected_completeGraph hp)

/-- The graphic cycle matroid $M(K_p)$ of the complete graph `completeGraph p`. -/
noncomputable def completeGraphMatroid (p : ℕ) : Matroid (CompleteGraphEdge p) :=
  (completeGraph p).cycleMatroid

/-- Unfolded definition of `completeGraphMatroid`. -/
theorem completeGraphMatroid_def (p : ℕ) :
    completeGraphMatroid p = (completeGraph p).cycleMatroid := rfl

end CompleteGraph

/-! ### 2. Matroid Properties of `completeGraphMatroid`: Loops, Triangles, Connectivity, Rank -/

section MatroidProperties

/-- The ground set of `completeGraphMatroid p` is `Set.univ`. -/
@[simp, grind =]
theorem completeGraphMatroid_ground (p : ℕ) : (completeGraphMatroid p).E = Set.univ := by
  simp [completeGraphMatroid]

/-- `completeGraphMatroid p` is finitary. -/
instance instFinitaryCompleteGraphMatroid (p : ℕ) : (completeGraphMatroid p).Finitary :=
  inferInstanceAs (completeGraph p).cycleMatroid.Finitary

/-- `completeGraphMatroid p` is a finite matroid. -/
instance instFiniteCompleteGraphMatroid (p : ℕ) : (completeGraphMatroid p).Finite :=
  ⟨toFinite _⟩

/-- `completeGraphMatroid p` has finite rank. -/
instance instRankFiniteCompleteGraphMatroid (p : ℕ) : (completeGraphMatroid p).RankFinite :=
  inferInstance

/-- `completeGraphMatroid p` has no loops. -/
instance instLooplessCompleteGraphMatroid (p : ℕ) : (completeGraphMatroid p).Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  rintro e -
  rw [completeGraphMatroid_def, Graph.cycleMatroid_isLoop_iff]
  rintro ⟨x, -, hx⟩
  exact (completeGraph p).not_isLoopAt e x hx

/-- For any pairwise distinct vertices `i, j, k : Fin p`, the three edges between them form a
triangle circuit of `completeGraphMatroid p`. -/
theorem triangleCircuit {p : ℕ} {i j k : Fin p} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (completeGraphMatroid p).IsCircuit
      {mkCompleteEdge i j hij, mkCompleteEdge j k hjk, mkCompleteEdge k i hki} := by
  rw [completeGraphMatroid_def, Graph.cycleMatroid_isCircuit_iff]
  let e₁ := mkCompleteEdge i j hij
  let e₂ := mkCompleteEdge j k hjk
  let e₃ := mkCompleteEdge k i hki
  let c : (completeGraph p).Walk i i :=
    .cons e₁ (completeGraph_isLink_mkCompleteEdge i j hij)
      (.cons e₂ (completeGraph_isLink_mkCompleteEdge j k hjk)
        (.cons e₃ (completeGraph_isLink_mkCompleteEdge k i hki) .nil))
  have he₁₂ : e₁ ≠ e₂ := by simp [e₁, e₂, hij, hki.symm]
  have he₁₃ : e₁ ≠ e₃ := by simp [e₁, e₃, hki.symm, hjk]
  have he₂₃ : e₂ ≠ e₃ := by simp [e₂, e₃, hjk, hij.symm]
  have hc : c.IsCycle := by
    rw [Graph.Walk.isCycle_def]
    refine ⟨nofun, ?_, ?_⟩
    · simp [c, he₁₂, he₁₃, he₂₃]
    · simp [c, hjk, hij.symm, hki]
  refine ⟨i, mem_univ i, c, hc, ?_⟩
  ext f
  simp [c, e₁, e₂, e₃]

/-- Symmetric-orientation form of `triangleCircuit` with `hik : i ≠ k` on the third edge. -/
theorem triangleCircuit' {p : ℕ} {i j k : Fin p} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (completeGraphMatroid p).IsCircuit
      {mkCompleteEdge i j hij, mkCompleteEdge j k hjk, mkCompleteEdge i k hik} := by
  rw [mkCompleteEdge_symm i k hik]
  exact triangleCircuit hij hjk hik.symm

/-- Clique edge subset induced by a vertex subset `A ⊆ Fin p`: all edges of `completeGraph p`
whose endpoints both lie in `A`. -/
def cliqueEdges {p : ℕ} (A : Set (Fin p)) : Set (CompleteGraphEdge p) :=
  {e | ∀ x ∈ e.1, x ∈ A}

/-- Unfolded definition of `cliqueEdges`. -/
theorem cliqueEdges_def {p : ℕ} (A : Set (Fin p)) :
    cliqueEdges A = {e | ∀ x ∈ e.1, x ∈ A} := rfl

/-- Membership characterization for `cliqueEdges`. -/
@[simp, grind =]
theorem mem_cliqueEdges {p : ℕ} {A : Set (Fin p)} {e : CompleteGraphEdge p} :
    e ∈ cliqueEdges A ↔ ∀ x ∈ e.1, x ∈ A := Iff.rfl

/-- `mkCompleteEdge i j hij` lies in `cliqueEdges A` if and only if both `i ∈ A` and `j ∈ A`. -/
@[grind =]
theorem mkCompleteEdge_mem_cliqueEdges_iff {p : ℕ} {A : Set (Fin p)} {i j : Fin p} {hij : i ≠ j} :
    mkCompleteEdge i j hij ∈ cliqueEdges A ↔ i ∈ A ∧ j ∈ A := by
  simp

/-- `cliqueEdges Set.univ` is the entire edge set `Set.univ`. -/
@[simp]
theorem cliqueEdges_univ (p : ℕ) : cliqueEdges (Set.univ : Set (Fin p)) = Set.univ := by
  ext e; simp

private theorem circuitRel_restrict_cliqueEdges_of_share {p : ℕ} {A : Set (Fin p)}
    {a b d : Fin p} (ha : a ∈ A) (hb : b ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    ((completeGraphMatroid p) ↾ cliqueEdges A).CircuitRel
      (mkCompleteEdge a b hab) (mkCompleteEdge b d hbd) := by
  have hT := triangleCircuit hab hbd had.symm
  have hsub : {mkCompleteEdge a b hab, mkCompleteEdge b d hbd, mkCompleteEdge d a had.symm} ⊆
      cliqueEdges A := by
    rintro e (rfl | rfl | rfl) <;> simp [ha, hb, hd]
  exact (hT.isCircuit_restrict_of_subset hsub).circuitRel
    (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))

/-- For every vertex subset `A ⊆ Fin p`, the restriction `(completeGraphMatroid p) ↾ cliqueEdges A`
is a connected matroid. -/
theorem connected_restrict_cliqueEdges {p : ℕ} (A : Set (Fin p)) :
    ((completeGraphMatroid p) ↾ cliqueEdges A).Connected := by
  refine connected_of_forall_circuitRel fun e₁ he₁ e₂ he₂ ↦ ?_
  rw [restrict_ground_eq] at he₁ he₂
  by_cases heq : e₁ = e₂
  · subst heq
    exact circuitRel_refl (by simpa using he₁)
  · obtain ⟨a, b, hab, rfl⟩ := exists_mkCompleteEdge e₁
    obtain ⟨c, d, hcd, rfl⟩ := exists_mkCompleteEdge e₂
    obtain ⟨ha, hb⟩ := mkCompleteEdge_mem_cliqueEdges_iff.mp he₁
    obtain ⟨hc, hd⟩ := mkCompleteEdge_mem_cliqueEdges_iff.mp he₂
    by_cases hbc : b = c
    · subst hbc
      have had : a ≠ d := fun h ↦ heq (by subst h; exact mkCompleteEdge_symm a b hab)
      exact circuitRel_restrict_cliqueEdges_of_share ha hb hd hab hcd had
    · by_cases hbd : b = d
      · subst hbd
        have hac : a ≠ c := fun h ↦ heq (by subst h; rfl)
        rw [mkCompleteEdge_symm c b hcd]
        exact circuitRel_restrict_cliqueEdges_of_share ha hb hc hab hcd.symm hac
      · by_cases hac : a = c
        · subst hac
          rw [mkCompleteEdge_symm a b hab]
          exact circuitRel_restrict_cliqueEdges_of_share hb ha hd hab.symm hcd hbd
        · by_cases had : a = d
          · subst had
            rw [mkCompleteEdge_symm a b hab, mkCompleteEdge_symm c a hcd]
            exact circuitRel_restrict_cliqueEdges_of_share hb ha hc hab.symm hcd.symm hbc
          · exact (circuitRel_restrict_cliqueEdges_of_share ha hb hc hab hbc hac).trans
              (circuitRel_restrict_cliqueEdges_of_share hb hc hd hbc hcd hbd)

/-- For every `p : ℕ`, `completeGraphMatroid p` is a connected matroid. -/
instance instConnectedCompleteGraphMatroid (p : ℕ) : (completeGraphMatroid p).Connected := by
  have h := connected_restrict_cliqueEdges (Set.univ : Set (Fin p))
  rwa [cliqueEdges_univ, ← completeGraphMatroid_ground, restrict_ground_eq_self] at h

/-- Explicit theorem form of `instConnectedCompleteGraphMatroid`. -/
theorem connected_completeGraphMatroid (p : ℕ) : (completeGraphMatroid p).Connected :=
  inferInstance

/-- Subtraction-free rank identity: when `1 ≤ p`, `(completeGraphMatroid p).rank + 1 = p`. -/
theorem rank_completeGraphMatroid_add_one {p : ℕ} (hp : 1 ≤ p) :
    (completeGraphMatroid p).rank + 1 = p := by
  have h := (completeGraph p).cycleMatroid_rank_add_componentCount
  rw [← completeGraphMatroid_def, componentCount_completeGraph hp, vertexSet_completeGraph,
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

/-- When `1 ≤ p`, the rank of `completeGraphMatroid p` is `p - 1`. -/
theorem rank_completeGraphMatroid {p : ℕ} (hp : 1 ≤ p) :
    (completeGraphMatroid p).rank = p - 1 := by
  have h := rank_completeGraphMatroid_add_one hp
  omega

/-- When `3 ≤ p`, `completeGraphMatroid p` has rank at least `2`. -/
theorem two_le_rank_completeGraphMatroid {p : ℕ} (hp : 3 ≤ p) :
    2 ≤ (completeGraphMatroid p).rank := by
  rw [rank_completeGraphMatroid (by omega)]
  omega

end MatroidProperties

/-! ### 3. Ardila–Klivans Characterization of the Bergman Fan of $M(K_p)$ -/

section ArdilaKlivans

/-- Along any nonempty simple path `s : (completeGraph p).Walk x y` (`s.IsPath`, `1 ≤ s.length`)
under the three-point ultrametric inequality, the direct edge between `x` and `y` has weight
bounded above by the weight of at least one edge traversed by `s`. -/
private theorem le_exists_edge_of_isPath {p : ℕ} {w : CompleteGraphEdge p → ℝ}
    (htri : ∀ (i j k : Fin p) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      w (mkCompleteEdge i k hik) ≤ max (w (mkCompleteEdge i j hij)) (w (mkCompleteEdge j k hjk)))
    {x y : Fin p} (s : (completeGraph p).Walk x y) (hs : s.IsPath) (hpos : 1 ≤ s.length)
    (hxy : x ≠ y) :
    ∃ f ∈ s.edges, w (mkCompleteEdge x y hxy) ≤ w f := by
  induction s with
  | nil => simp at hpos
  | @cons x z y e he r ih =>
    obtain ⟨hr, _⟩ := (Graph.Walk.isPath_cons e he r).mp hs
    have hxz : x ≠ z := he.ne
    have he_eq : e = mkCompleteEdge x z hxz := Subtype.ext he
    cases r with
    | nil =>
      exact ⟨e, by simp, by rw [he_eq]⟩
    | @cons z u y e' he' r' =>
      have hzy : z ≠ y := by
        obtain ⟨_, hz_not⟩ := (Graph.Walk.isPath_cons e' he' r').mp hr
        exact fun h ↦ hz_not (h ▸ r'.end_mem_support)
      obtain ⟨f, hf_mem, hf_le⟩ := ih hr (by simp) hzy
      rcases le_max_iff.mp (htri x z y hxz hzy hxy) with hleft | hright
      · exact ⟨e, by simp, he_eq ▸ hleft⟩
      · exact ⟨f, by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem e hf_mem,
          hright.trans hf_le⟩

/-- Decomposing a cycle `c` in a multigraph `G` at a traversed edge `f ∈ c.edges` yields a path
between the endpoints of `f` whose edge set is `{d | d ∈ c.edges} \ {f}`. -/
private theorem exists_isPath_sdiff_of_isCycle_mem_edges {α β : Type*} {G : Graph α β}
    {u : α} {c : G.Walk u u} (hc : c.IsCycle) {f : β} (hf : f ∈ c.edges) :
    ∃ x y : α, G.IsLink f x y ∧ ∃ s : G.Walk y x, s.IsPath ∧
      {d | d ∈ s.edges} = {d | d ∈ c.edges} \ {f} := by
  obtain ⟨x, y, h, q, r, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
  let s : G.Walk y x := r.append q
  have hnodup_edges : (q.edges ++ f :: r.edges).Nodup := by
    simpa only [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_cons] using
      hc.isTrail
  have hf_not_q : f ∉ q.edges :=
    fun hfq ↦ List.disjoint_of_nodup_append hnodup_edges hfq List.mem_cons_self
  have hf_not_r : f ∉ r.edges :=
    (List.nodup_cons.mp (List.nodup_append.mp hnodup_edges).2.1).1
  have hs_edges : {d | d ∈ s.edges} = {d | d ∈ (q.append (.cons f h r)).edges} \ {f} := by
    ext d
    simp only [s, Graph.Walk.edges_append, Graph.Walk.edges_cons, List.mem_append, List.mem_cons,
      mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hdrq ↦ hdrq.elim
        (fun hdr ↦ ⟨Or.inr (Or.inr hdr), fun hdf ↦ hf_not_r (hdf ▸ hdr)⟩)
        (fun hdq ↦ ⟨Or.inl hdq, fun hdf ↦ hf_not_q (hdf ▸ hdq)⟩),
      fun ⟨hd, hdf⟩ ↦ hd.elim Or.inr fun hfr ↦ hfr.elim (fun hfeq ↦ (hdf hfeq).elim) Or.inl⟩
  have hp_drop : (q.append (.cons f h r)).support.dropLast.Nodup :=
    (((q.append (.cons f h r)).tail_support_perm_dropLast_support).nodup_iff).mp
      hc.support_tail_nodup
  have hdrop_eq : (q.append (.cons f h r)).support.dropLast =
      q.support ++ r.support.dropLast := by
    rw [Graph.Walk.support_append, Graph.Walk.support_cons, List.tail_cons,
      List.dropLast_append_of_ne_nil r.support_ne_nil]
  rw [hdrop_eq] at hp_drop
  have hs_path : s.IsPath := by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_append_eq_support_dropLast_append]
    exact (List.perm_append_comm.nodup_iff).mp hp_drop
  exact ⟨x, y, h, s, hs_path, hs_edges⟩

private theorem le_max_of_two_le_ncard_circuitArgmax_triple {p : ℕ}
    {w : CompleteGraphEdge p → ℝ} {e₁ e₂ e₃ : CompleteGraphEdge p}
    (hcard : 2 ≤ (circuitArgmax {e₁, e₂, e₃} w).ncard) :
    w e₃ ≤ max (w e₁) (w e₂) := by
  by_contra hlt
  rw [not_le, max_lt_iff] at hlt
  have hsub : circuitArgmax {e₁, e₂, e₃} w ⊆ {e₃} := by
    rintro f ⟨hfT, hmax⟩
    have hle := hmax e₃ (by simp)
    rcases hfT with h1 | h2 | h3
    · rw [h1] at hle; linarith
    · rw [h2] at hle; linarith
    · exact mem_singleton_iff.mpr h3
  have hle1 := ncard_le_ncard hsub (finite_singleton e₃)
  rw [ncard_singleton] at hle1
  omega

/-- **Ardila–Klivans Characterization of $\widetilde{\mathcal{B}}(M(K_p))$**: a weight vector
`w : CompleteGraphEdge p → ℝ` belongs to `bergmanFan (completeGraphMatroid p)` if and only if `w`
satisfies the three-point ultrametric inequality
$w_{ik} \le \max(w_{ij}, w_{jk})$ for all pairwise distinct vertices `i, j, k : Fin p`. -/
theorem mem_bergmanFan_completeGraphMatroid_iff {p : ℕ} {w : CompleteGraphEdge p → ℝ} :
    w ∈ bergmanFan (completeGraphMatroid p) ↔
      ∀ (i j k : Fin p) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        w (mkCompleteEdge i k hik) ≤
          max (w (mkCompleteEdge i j hij)) (w (mkCompleteEdge j k hjk)) := by
  constructor
  · intro hw i j k hij hjk hik
    exact le_max_of_two_le_ncard_circuitArgmax_triple (hw _ (triangleCircuit' hij hjk hik))
  · intro htri C hC
    obtain ⟨e_max, he_arg⟩ := circuitArgmax_nonempty hC.nonempty w
    rw [completeGraphMatroid_def, Graph.cycleMatroid_isCircuit_iff] at hC
    obtain ⟨u, -, c, hc, hC_eq⟩ := hC
    have he_edges : e_max ∈ c.edges := by
      have : e_max ∈ {e | e ∈ c.edges} := hC_eq.symm ▸ he_arg.1
      exact this
    obtain ⟨x, y, hlink, s, hs_path, hs_edges⟩ :=
      exists_isPath_sdiff_of_isCycle_mem_edges hc he_edges
    have hyx : y ≠ x := hlink.symm.ne
    have hs_pos : 1 ≤ s.length := by
      cases s with
      | nil => exact (hyx rfl).elim
      | cons _ _ _ => simp
    have he_eq : e_max = mkCompleteEdge y x hyx := Subtype.ext hlink.symm
    obtain ⟨f, hf_edges, hf_le⟩ := le_exists_edge_of_isPath htri s hs_path hs_pos hyx
    have hf_sdiff : f ∈ C \ {e_max} := by
      rw [← hC_eq, ← hs_edges]
      exact hf_edges
    have hf_arg : f ∈ circuitArgmax C w :=
      ⟨hf_sdiff.1, fun g hgC ↦ (he_arg.2 g hgC).trans (he_eq ▸ hf_le)⟩
    have hne : e_max ≠ f := fun h ↦ hf_sdiff.2 (mem_singleton_iff.mpr h.symm)
    exact (ncard_pair hne).symm.trans_le
      (ncard_le_ncard (pair_subset he_arg hf_arg) (toFinite _))

/-- Triangle-circuit argmax formulation of `mem_bergmanFan_completeGraphMatroid_iff`: `w` lies in
`bergmanFan (completeGraphMatroid p)` if and only if the maximum of `w` on every triangle is
achieved at least twice. -/
theorem mem_bergmanFan_completeGraphMatroid_iff_triangles {p : ℕ} {w : CompleteGraphEdge p → ℝ} :
    w ∈ bergmanFan (completeGraphMatroid p) ↔
      ∀ (i j k : Fin p) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i),
        2 ≤ (circuitArgmax
          {mkCompleteEdge i j hij, mkCompleteEdge j k hjk, mkCompleteEdge k i hki} w).ncard := by
  refine ⟨fun hw i j k hij hjk hki ↦ hw _ (triangleCircuit hij hjk hki), fun htri ↦ ?_⟩
  rw [mem_bergmanFan_completeGraphMatroid_iff]
  intro i j k hij hjk hik
  rw [mkCompleteEdge_symm i k hik]
  exact le_max_of_two_le_ncard_circuitArgmax_triple (htri i j k hij hjk hik.symm)

end ArdilaKlivans

/-! ### 4. Clique Flats, Laminar Cluster Bijection, and Maximal Cones of $M(K_p)$ and $M(K_4)$ -/

section CliqueFlatsAndNestedSets

/-- `cliqueEdges ∅` is empty. -/
@[simp]
theorem cliqueEdges_empty (p : ℕ) : cliqueEdges (∅ : Set (Fin p)) = ∅ := by
  ext e
  simp only [mem_cliqueEdges, mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
  exact ⟨i, by simp, id⟩

/-- `cliqueEdges {x}` is empty since `completeGraph p` has no loops. -/
@[simp]
theorem cliqueEdges_singleton {p : ℕ} (x : Fin p) : cliqueEdges ({x} : Set (Fin p)) = ∅ := by
  ext e
  obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
  simp only [mkCompleteEdge_mem_cliqueEdges_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
    not_and]
  rintro rfl rfl
  exact hij rfl

/-- `cliqueEdges {i, j}` for `i ≠ j` is the singleton `{mkCompleteEdge i j hij}`. -/
@[simp]
theorem cliqueEdges_pair {p : ℕ} {i j : Fin p} (hij : i ≠ j) :
    cliqueEdges ({i, j} : Set (Fin p)) = {mkCompleteEdge i j hij} := by
  ext e
  obtain ⟨a, b, hab, rfl⟩ := exists_mkCompleteEdge e
  simp only [mkCompleteEdge_mem_cliqueEdges_iff, mem_insert_iff, mem_singleton_iff,
    mkCompleteEdge_eq_iff]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact (hab rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- Monotonicity of `cliqueEdges` under vertex-set inclusion. -/
theorem cliqueEdges_mono {p : ℕ} {A B : Set (Fin p)} (h : A ⊆ B) :
    cliqueEdges A ⊆ cliqueEdges B :=
  fun _ he x hx ↦ h (he x hx)

/-- `cliqueEdges` commutes with binary intersection. -/
@[simp]
theorem cliqueEdges_inter {p : ℕ} (A B : Set (Fin p)) :
    cliqueEdges (A ∩ B) = cliqueEdges A ∩ cliqueEdges B := by
  ext e
  simp [forall_and]

/-- `cliqueEdges A` is nonempty if and only if `2 ≤ A.ncard`. -/
@[simp]
theorem nonempty_cliqueEdges_iff {p : ℕ} {A : Set (Fin p)} :
    (cliqueEdges A).Nonempty ↔ 2 ≤ A.ncard := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
    obtain ⟨hi, hj⟩ := mkCompleteEdge_mem_cliqueEdges_iff.mp he
    exact (ncard_pair hij).symm.trans_le (ncard_le_ncard (pair_subset hi hj) (toFinite A))
  · intro hcard
    obtain ⟨i, hi, j, hj, hij⟩ := (one_lt_ncard_iff_nontrivial (s := A)).mp (by omega)
    exact ⟨mkCompleteEdge i j hij, mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hi, hj⟩⟩

/-- When `2 ≤ A.ncard`, `cliqueEdges A ⊆ cliqueEdges B` holds if and only if `A ⊆ B`. -/
theorem cliqueEdges_subset_cliqueEdges_iff {p : ℕ} {A B : Set (Fin p)} (hA : 2 ≤ A.ncard) :
    cliqueEdges A ⊆ cliqueEdges B ↔ A ⊆ B := by
  refine ⟨fun hsub x hxA ↦ ?_, cliqueEdges_mono⟩
  obtain ⟨u, huA, v, hvA, huv⟩ := (one_lt_ncard_iff_nontrivial (s := A)).mp (by omega)
  by_cases hxu : x = u
  · subst hxu
    have hmem : mkCompleteEdge x v huv ∈ cliqueEdges A :=
      mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hxA, hvA⟩
    exact (mkCompleteEdge_mem_cliqueEdges_iff.mp (hsub hmem)).1
  · have hmem : mkCompleteEdge x u hxu ∈ cliqueEdges A :=
      mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hxA, huA⟩
    exact (mkCompleteEdge_mem_cliqueEdges_iff.mp (hsub hmem)).1

/-- `cliqueEdges` is injective on `{A : Set (Fin p) | 2 ≤ A.ncard}`. -/
theorem cliqueEdges_injOn (p : ℕ) :
    Set.InjOn (@cliqueEdges p) {A : Set (Fin p) | 2 ≤ A.ncard} :=
  fun _ hA _ hB heq ↦ Subset.antisymm
    ((cliqueEdges_subset_cliqueEdges_iff hA).mp heq.subset)
    ((cliqueEdges_subset_cliqueEdges_iff hB).mp heq.symm.subset)

/-- Disjoint vertex clusters determine disjoint clique edge sets. -/
theorem disjoint_cliqueEdges_of_disjoint {p : ℕ} {A B : Set (Fin p)} (hdj : Disjoint A B) :
    Disjoint (cliqueEdges A) (cliqueEdges B) := by
  rw [disjoint_iff_forall_ne]
  rintro e heA _ heB rfl
  obtain ⟨i, j, hij, rfl⟩ := exists_mkCompleteEdge e
  exact hdj.notMem_of_mem_left (mkCompleteEdge_mem_cliqueEdges_iff.mp heA).1
    (mkCompleteEdge_mem_cliqueEdges_iff.mp heB).1

private theorem triangle_mem_closure {p : ℕ} {X : Set (CompleteGraphEdge p)}
    {a b c : Fin p} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : mkCompleteEdge a b hab ∈ X) (h2 : mkCompleteEdge b c hbc ∈ X) :
    mkCompleteEdge a c hac ∈ (completeGraphMatroid p).closure X := by
  have hT := triangleCircuit hab hbc hac.symm
  have hmem : mkCompleteEdge c a hac.symm ∈
      (completeGraphMatroid p).closure
        ({mkCompleteEdge a b hab, mkCompleteEdge b c hbc, mkCompleteEdge c a hac.symm} \
          {mkCompleteEdge c a hac.symm}) :=
    hT.subset_closure_sdiff_singleton (mkCompleteEdge c a hac.symm)
      (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  rw [mkCompleteEdge_symm c a hac.symm] at hmem
  refine (completeGraphMatroid p).closure_subset_closure ?_ hmem
  rintro f ⟨hfT, hne⟩
  rcases hfT with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact (hne rfl).elim

/-- For vertex-disjoint subsets `X` and `Y`, every walk in `completeGraph p` whose edges lie in
`cliqueEdges X ∪ cliqueEdges Y` and whose starting vertex lies in `X` stays entirely within `X`. -/
private theorem end_mem_of_walk_cliqueEdges_union_of_disjoint {p : ℕ} {X Y : Set (Fin p)}
    (hdj : Disjoint X Y) {u v : Fin p} (q : (completeGraph p).Walk u v)
    (hq : ∀ f ∈ q.edges, f ∈ cliqueEdges X ∪ cliqueEdges Y) (hu : u ∈ X) :
    v ∈ X := by
  induction q with
  | nil => exact hu
  | @cons a b v e he r ih =>
    have hb : b ∈ X := by
      rcases hq e (by simp) with heX | heY
      · exact heX b (by rw [completeGraph_isLink.mp he]; simp)
      · exact False.elim (hdj.notMem_of_mem_left hu
          (heY a (by rw [completeGraph_isLink.mp he]; simp)))
    exact ih (fun f hf ↦ hq f (by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem e hf)) hb

/-- For vertex-disjoint subsets `X` and `Y`, `cliqueEdges X ∪ cliqueEdges Y` is a flat of
`completeGraphMatroid p`. -/
theorem isFlat_cliqueEdges_union_of_disjoint {p : ℕ} {X Y : Set (Fin p)} (hdj : Disjoint X Y) :
    (completeGraphMatroid p).IsFlat (cliqueEdges X ∪ cliqueEdges Y) := by
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun e he ↦ ?_)
    ((completeGraphMatroid p).subset_closure _ (by simp))
  by_contra he_not
  obtain ⟨C, hCsub, hC, heC⟩ := exists_isCircuit_of_mem_closure he he_not
  rw [completeGraphMatroid_def, Graph.cycleMatroid_isCircuit_iff] at hC
  obtain ⟨u, -, c, hc, hC_eq⟩ := hC
  have he_edges : e ∈ c.edges := by
    have : e ∈ {d | d ∈ c.edges} := hC_eq.symm ▸ heC
    exact this
  obtain ⟨x, y, hlink, s, _, hs_edges⟩ := exists_isPath_sdiff_of_isCycle_mem_edges hc he_edges
  have hs_sub : ∀ f ∈ s.edges, f ∈ cliqueEdges X ∪ cliqueEdges Y := fun f hf ↦ by
    have hfsdiff : f ∈ C \ {e} := by
      rw [← hC_eq, ← hs_edges]
      exact hf
    exact (hCsub hfsdiff.1).resolve_left hfsdiff.2
  have hyx : y ≠ x := hlink.symm.ne
  cases hcons : s with
  | nil => exact (hyx rfl).elim
  | @cons _ z _ f₀ hf₀ r =>
    rcases hs_sub f₀ (by simp [hcons]) with hf₀X | hf₀Y
    · have hyX : y ∈ X := hf₀X y (by rw [completeGraph_isLink.mp hf₀]; simp)
      have hxX : x ∈ X := end_mem_of_walk_cliqueEdges_union_of_disjoint hdj s hs_sub hyX
      refine he_not (Or.inl ?_)
      simp only [mem_cliqueEdges, completeGraph_isLink.mp hlink, Sym2.mem_iff]
      rintro v (rfl | rfl) <;> assumption
    · have hyY : y ∈ Y := hf₀Y y (by rw [completeGraph_isLink.mp hf₀]; simp)
      have hxY : x ∈ Y := end_mem_of_walk_cliqueEdges_union_of_disjoint hdj.symm s
        (fun f hf ↦ (hs_sub f hf).symm) hyY
      refine he_not (Or.inr ?_)
      simp only [mem_cliqueEdges, completeGraph_isLink.mp hlink, Sym2.mem_iff]
      rintro v (rfl | rfl) <;> assumption

/-- Every clique edge subset `cliqueEdges A` is a flat of `completeGraphMatroid p`. -/
theorem isFlat_cliqueEdges {p : ℕ} (A : Set (Fin p)) :
    (completeGraphMatroid p).IsFlat (cliqueEdges A) := by
  simpa using isFlat_cliqueEdges_union_of_disjoint (disjoint_empty A)

/-- Characterization of when `cliqueEdges A` is a proper nonempty connected flat of
`completeGraphMatroid p`: precisely when `2 ≤ A.ncard` and `A ≠ Set.univ`. -/
@[simp]
theorem isConnectedFlat_cliqueEdges_iff {p : ℕ} {A : Set (Fin p)} :
    IsConnectedFlat (completeGraphMatroid p) (cliqueEdges A) ↔
      2 ≤ A.ncard ∧ A ≠ Set.univ := by
  rw [isConnectedFlat_def, completeGraphMatroid_ground]
  refine ⟨fun ⟨_, hne, hne_univ, _⟩ ↦ ⟨nonempty_cliqueEdges_iff.mp hne, fun hA ↦ ?_⟩,
    fun ⟨hcard, hne_univ⟩ ↦ ⟨isFlat_cliqueEdges A, nonempty_cliqueEdges_iff.mpr hcard, ?_,
      connected_restrict_cliqueEdges A⟩⟩
  · exact hne_univ (by simp [hA])
  · intro heq
    obtain ⟨z, hz⟩ := nonempty_compl.mpr hne_univ
    obtain ⟨a, ha⟩ := (ncard_pos (toFinite A)).mp (by omega)
    have haz : a ≠ z := fun h ↦ hz (h ▸ ha)
    have hmem : mkCompleteEdge a z haz ∈ cliqueEdges A := heq ▸ mem_univ _
    exact hz (mkCompleteEdge_mem_cliqueEdges_iff.mp hmem).2

/-- Whenever `2 ≤ A.ncard` and `A ≠ Set.univ`, `cliqueEdges A` is a proper nonempty connected flat
of `completeGraphMatroid p`. -/
theorem isConnectedFlat_cliqueEdges {p : ℕ} {A : Set (Fin p)} (hcard : 2 ≤ A.ncard)
    (hne : A ≠ Set.univ) :
    IsConnectedFlat (completeGraphMatroid p) (cliqueEdges A) :=
  isConnectedFlat_cliqueEdges_iff.mpr ⟨hcard, hne⟩

/-- In a flat `F` of `completeGraphMatroid p`, any two distinct vertices `u ≠ v` connected by a
walk in `(completeGraph p).restrict F` have `mkCompleteEdge u v huv ∈ F`. -/
private theorem mkCompleteEdge_mem_of_isFlat_of_reachable_restrict {p : ℕ}
    {F : Set (CompleteGraphEdge p)} (hF : (completeGraphMatroid p).IsFlat F) {u v : Fin p}
    (hr : ((completeGraph p).restrict F).Reachable u v) (huv : u ≠ v) :
    mkCompleteEdge u v huv ∈ F := by
  obtain ⟨-, ⟨q⟩⟩ := Graph.reachable_def.mp hr
  clear hr
  induction q with
  | nil => exact (huv rfl).elim
  | @cons a b v e he r ih =>
    obtain ⟨heF, hlink⟩ := he
    have hab : a ≠ b := hlink.ne
    have he_eq : e = mkCompleteEdge a b hab := Subtype.ext hlink
    by_cases hbv : b = v
    · subst hbv
      exact he_eq ▸ heF
    · exact hF.closure ▸ triangle_mem_closure hab hbv huv (he_eq ▸ heF) (ih hbv)

private theorem mem_support_of_mem_edges_of_mem_val {p : ℕ} {w₁ w₂ x : Fin p}
    (c : (completeGraph p).Walk w₁ w₂) {e : CompleteGraphEdge p} (he : e ∈ c.edges)
    (hx : x ∈ e.1) : x ∈ c.support := by
  obtain ⟨a, b, hab, rfl⟩ := exists_mkCompleteEdge e
  rcases mem_mkCompleteEdge_iff.mp hx with rfl | rfl
  · exact c.mem_support_of_isLink_of_mem_edges (completeGraph_isLink_mkCompleteEdge x b hab) he
  · exact c.mem_support_of_isLink_of_mem_edges
      (completeGraph_isLink_mkCompleteEdge a x hab).symm he

/-- **Classification of Connected Flats of $M(K_p)$**: a subset `F ⊆ CompleteGraphEdge p` is a
proper nonempty connected flat of `completeGraphMatroid p` if and only if `F = cliqueEdges A` for
some vertex cluster `A ⊆ Fin p` with `2 ≤ A.ncard` and `A ≠ Set.univ`. -/
theorem isConnectedFlat_completeGraphMatroid_iff {p : ℕ} {F : Set (CompleteGraphEdge p)} :
    IsConnectedFlat (completeGraphMatroid p) F ↔
      ∃ A : Set (Fin p), 2 ≤ A.ncard ∧ A ≠ Set.univ ∧ F = cliqueEdges A := by
  constructor
  · intro hF
    let A : Set (Fin p) := {x : Fin p | ∃ e ∈ F, x ∈ e.1}
    suffices hEq : F = cliqueEdges A by
      rw [hEq] at hF
      obtain ⟨hcard, hne⟩ := isConnectedFlat_cliqueEdges_iff.mp hF
      exact ⟨A, hcard, hne, hEq⟩
    refine Subset.antisymm (fun e heF x hxe ↦ ⟨e, heF, hxe⟩) fun e heA ↦ ?_
    obtain ⟨u, v, huv, rfl⟩ := exists_mkCompleteEdge e
    obtain ⟨⟨eu, heuF, hu_eu⟩, ⟨ev, hevF, hv_ev⟩⟩ := mkCompleteEdge_mem_cliqueEdges_iff.mp heA
    rcases (connected_iff_forall_circuitRel.mp hF.connected) eu heuF ev hevF with
      ⟨rfl, -⟩ | ⟨C, hCrest, heuC, hevC⟩
    · have hpair : eu.1 = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu_eu, hv_ev⟩
      have heq : mkCompleteEdge u v huv = eu := Subtype.ext hpair.symm
      exact heq ▸ heuF
    · obtain ⟨hCM, hCF⟩ := (restrict_isCircuit_iff hF.subset_ground).mp hCrest
      rw [completeGraphMatroid_def, Graph.cycleMatroid_isCircuit_iff] at hCM
      obtain ⟨w₀, -, c, _, hC_eq⟩ := hCM
      have heu_edges : eu ∈ c.edges := by
        have : eu ∈ {f | f ∈ c.edges} := hC_eq.symm ▸ heuC
        exact this
      have hev_edges : ev ∈ c.edges := by
        have : ev ∈ {f | f ∈ c.edges} := hC_eq.symm ▸ hevC
        exact this
      have hle : (completeGraph p).walkGraph c ≤ (completeGraph p).restrict F :=
        ⟨fun z _ ↦ mem_univ z,
          fun f a b hab ↦ ⟨hCF (hC_eq ▸ ((c.walkGraph_isLink f a b).mp hab).2),
            ((c.walkGraph_isLink f a b).mp hab).1⟩⟩
      exact mkCompleteEdge_mem_of_isFlat_of_reachable_restrict hF.isFlat
        ((c.reachable_walkGraph_of_mem_support
          (mem_support_of_mem_edges_of_mem_val c heu_edges hu_eu)
          (mem_support_of_mem_edges_of_mem_val c hev_edges hv_ev)).mono hle) huv
  · rintro ⟨A, hcard, hne, rfl⟩
    exact isConnectedFlat_cliqueEdges hcard hne

/-- Whenever two vertex subsets `A` and `B` intersect, the matroid closure of
`cliqueEdges A ∪ cliqueEdges B` in `completeGraphMatroid p` equals `cliqueEdges (A ∪ B)`. -/
theorem closure_cliqueEdges_union_of_not_disjoint {p : ℕ} {A B : Set (Fin p)}
    (hAB : ¬ Disjoint A B) :
    (completeGraphMatroid p).closure (cliqueEdges A ∪ cliqueEdges B) = cliqueEdges (A ∪ B) := by
  obtain ⟨z, hzA, hzB⟩ := not_disjoint_iff.mp hAB
  refine Subset.antisymm
    (((completeGraphMatroid p).closure_subset_closure
      (union_subset (cliqueEdges_mono subset_union_left)
        (cliqueEdges_mono subset_union_right))).trans_eq (isFlat_cliqueEdges (A ∪ B)).closure)
    fun e he ↦ ?_
  obtain ⟨x, y, hxy, rfl⟩ := exists_mkCompleteEdge e
  obtain ⟨hx, hy⟩ := mkCompleteEdge_mem_cliqueEdges_iff.mp he
  have hsub := (completeGraphMatroid p).subset_closure (cliqueEdges A ∪ cliqueEdges B) (by simp)
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · exact hsub (Or.inl (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hxA, hyA⟩))
  · by_cases hxz : x = z
    · subst hxz; exact hsub (Or.inr (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hzB, hyB⟩))
    · by_cases hyz : y = z
      · subst hyz; exact hsub (Or.inl (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hxA, hzA⟩))
      · exact triangle_mem_closure hxz (Ne.symm hyz) hxy
          (Or.inl (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hxA, hzA⟩))
          (Or.inr (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hzB, hyB⟩))
  · by_cases hxz : x = z
    · subst hxz; exact hsub (Or.inl (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hzA, hyA⟩))
    · by_cases hyz : y = z
      · subst hyz; exact hsub (Or.inr (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hxB, hzB⟩))
      · exact triangle_mem_closure hxz (Ne.symm hyz) hxy
          (Or.inr (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hxB, hzB⟩))
          (Or.inl (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hzA, hyA⟩))
  · exact hsub (Or.inr (mkCompleteEdge_mem_cliqueEdges_iff.mpr ⟨hxB, hyB⟩))

private theorem edges_subset_cliqueEdges_of_start_mem {p : ℕ} {X Y : Set (Fin p)}
    (hdj : Disjoint X Y) {u : Fin p} (c : (completeGraph p).Walk u u)
    (hc_edges : ∀ f ∈ c.edges, f ∈ cliqueEdges X ∪ cliqueEdges Y) (huX : u ∈ X) :
    {f | f ∈ c.edges} ⊆ cliqueEdges X := by
  have hallX : ∀ a ∈ c.support, a ∈ X := fun a ha ↦ by
    obtain ⟨q₁, _, hq₁⟩ := Graph.Walk.mem_support_iff_exists_append.mp ha
    exact end_mem_of_walk_cliqueEdges_union_of_disjoint hdj q₁
      (fun f hf ↦ hc_edges f
        (by rw [hq₁, Graph.Walk.edges_append]; exact List.mem_append_left _ hf))
      huX
  intro f hf_edges
  obtain ⟨a, b, hab, rfl⟩ := exists_mkCompleteEdge f
  exact mkCompleteEdge_mem_cliqueEdges_iff.mpr
    ⟨hallX a (c.mem_support_of_isLink_of_mem_edges
      (completeGraph_isLink_mkCompleteEdge a b hab) hf_edges),
     hallX b (c.mem_support_of_isLink_of_mem_edges
      (completeGraph_isLink_mkCompleteEdge a b hab).symm hf_edges)⟩

/-- For vertex-disjoint subsets `X` and `Y`, every circuit `C` of `completeGraphMatroid p`
contained in `cliqueEdges X ∪ cliqueEdges Y` lies wholly in `cliqueEdges X` or wholly in
`cliqueEdges Y`. -/
private theorem circuit_subset_left_or_right_of_disjoint {p : ℕ} {X Y : Set (Fin p)}
    (hdj : Disjoint X Y) {C : Set (CompleteGraphEdge p)}
    (hC : (completeGraphMatroid p).IsCircuit C) (hCsub : C ⊆ cliqueEdges X ∪ cliqueEdges Y) :
    C ⊆ cliqueEdges X ∨ C ⊆ cliqueEdges Y := by
  rw [completeGraphMatroid_def, Graph.cycleMatroid_isCircuit_iff] at hC
  obtain ⟨u, -, c, hc, rfl⟩ := hC
  cases hcons : c with
  | nil => exact (hc.ne_nil hcons).elim
  | @cons _ z _ e₀ he₀ r =>
    have he₀C : e₀ ∈ {e | e ∈ c.edges} := by simp [hcons]
    rcases hCsub he₀C with he₀X | he₀Y
    · exact Or.inl (hcons ▸ edges_subset_cliqueEdges_of_start_mem hdj (.cons e₀ he₀ r)
        (fun f hf ↦ hCsub (hcons ▸ hf)) (he₀X u (by rw [completeGraph_isLink.mp he₀]; simp)))
    · exact Or.inr (hcons ▸ edges_subset_cliqueEdges_of_start_mem hdj.symm (.cons e₀ he₀ r)
        (fun f hf ↦ (hCsub (hcons ▸ hf)).symm)
        (he₀Y u (by rw [completeGraph_isLink.mp he₀]; simp)))

/-- A family `𝒞` of subsets of `Fin p` is a laminar family of proper nonsingleton clusters
(representing the nontrivial clade clusters of a rooted phylogenetic tree topology on `Fin p`) if
every `A ∈ 𝒞` has `2 ≤ A.ncard` and `A ≠ Set.univ`, and any two clusters in `𝒞` are either
comparable or vertex-disjoint. -/
def IsClusterLaminar {p : ℕ} (𝒞 : Set (Set (Fin p))) : Prop :=
  (∀ A ∈ 𝒞, 2 ≤ A.ncard ∧ A ≠ Set.univ) ∧
    ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- Unfolded definition of `IsClusterLaminar`. -/
theorem isClusterLaminar_def {p : ℕ} (𝒞 : Set (Set (Fin p))) :
    IsClusterLaminar 𝒞 ↔
      (∀ A ∈ 𝒞, 2 ≤ A.ncard ∧ A ≠ Set.univ) ∧
        ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := Iff.rfl

/-- **Ardila–Klivans Cluster-Laminarity Theorem (Image Form)**: for any collection `𝒞` of vertex
clusters of cardinality at least `2`, `cliqueEdges '' 𝒞` is a Feichtner–Sturmfels nested set of
`completeGraphMatroid p` if and only if `𝒞` is laminar (`IsClusterLaminar 𝒞`). -/
theorem isNestedSet_image_cliqueEdges_iff {p : ℕ} {𝒞 : Set (Set (Fin p))}
    (hcard : ∀ A ∈ 𝒞, 2 ≤ A.ncard) :
    IsNestedSet (completeGraphMatroid p) (cliqueEdges '' 𝒞) ↔ IsClusterLaminar 𝒞 := by
  constructor
  · intro hS
    refine ⟨fun A hA ↦ isConnectedFlat_cliqueEdges_iff.mp (hS.1 _ (mem_image_of_mem _ hA)),
      fun A hA B hB ↦ ?_⟩
    by_cases hAB : A ⊆ B
    · exact Or.inl hAB
    · by_cases hBA : B ⊆ A
      · exact Or.inr (Or.inl hBA)
      · right; right
        by_contra hndj
        have hnot1 : ¬ cliqueEdges A ⊆ cliqueEdges B :=
          mt (cliqueEdges_subset_cliqueEdges_iff (hcard A hA)).mp hAB
        have hnot2 : ¬ cliqueEdges B ⊆ cliqueEdges A :=
          mt (cliqueEdges_subset_cliqueEdges_iff (hcard B hB)).mp hBA
        have hne : cliqueEdges A ≠ cliqueEdges B := fun h ↦ hnot1 h.subset
        let 𝒜 : Set (Set (CompleteGraphEdge p)) := {cliqueEdges A, cliqueEdges B}
        have hinc : ∀ F₁ ∈ 𝒜, ∀ F₂ ∈ 𝒜, F₁ ≠ F₂ → ¬ (F₁ ⊆ F₂ ∨ F₂ ⊆ F₁) := by
          rintro F₁ (rfl | rfl) F₂ (rfl | rfl) hF
          · exact (hF rfl).elim
          · exact not_or.mpr ⟨hnot1, hnot2⟩
          · exact not_or.mpr ⟨hnot2, hnot1⟩
          · exact (hF rfl).elim
        refine hS.2 𝒜 (pair_subset (mem_image_of_mem _ hA) (mem_image_of_mem _ hB))
          (by rw [ncard_pair hne]) hinc ?_
        rw [sUnion_pair, closure_cliqueEdges_union_of_not_disjoint hndj]
        exact connected_restrict_cliqueEdges (A ∪ B)
  · intro hL
    refine ⟨?_, fun 𝒜 h𝒜 h𝒜card hinc hconn ↦ ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact isConnectedFlat_cliqueEdges (hL.1 A hA).1 (hL.1 A hA).2
    · obtain ⟨F₁, hF₁𝒜, F₂, hF₂𝒜, hF₁₂⟩ :=
        (one_lt_ncard_iff_nontrivial (s := 𝒜)).mp (by omega)
      obtain ⟨A₁, hA₁𝒞, rfl⟩ := h𝒜 hF₁𝒜
      obtain ⟨A₂, hA₂𝒞, rfl⟩ := h𝒜 hF₂𝒜
      let ℬ : Set (Set (Fin p)) := {B ∈ 𝒞 | cliqueEdges B ∈ 𝒜 ∧ B ≠ A₁}
      let U : Set (Fin p) := ⋃ B ∈ ℬ, B
      have hdj : Disjoint A₁ U := by
        rw [disjoint_iUnion₂_right]
        rintro B ⟨hB𝒞, hB𝒜, hBA₁⟩
        have hFne : cliqueEdges A₁ ≠ cliqueEdges B := fun heq ↦
          hBA₁ (cliqueEdges_injOn p (hL.1 A₁ hA₁𝒞).1 (hL.1 B hB𝒞).1 heq).symm
        have hn12 : ¬ A₁ ⊆ B := fun h ↦ hinc _ hF₁𝒜 _ hB𝒜 hFne (Or.inl (cliqueEdges_mono h))
        have hn21 : ¬ B ⊆ A₁ := fun h ↦ hinc _ hF₁𝒜 _ hB𝒜 hFne (Or.inr (cliqueEdges_mono h))
        exact ((hL.2 A₁ hA₁𝒞 B hB𝒞).resolve_left hn12).resolve_left hn21
      have hsU_sub : ⋃₀ 𝒜 ⊆ cliqueEdges A₁ ∪ cliqueEdges U := by
        rintro e ⟨F, hF𝒜, heF⟩
        obtain ⟨B, hB𝒞, rfl⟩ := h𝒜 hF𝒜
        by_cases hBA₁ : B = A₁
        · subst hBA₁; exact Or.inl heF
        · have hBℬ : B ∈ ℬ := ⟨hB𝒞, hF𝒜, hBA₁⟩
          exact Or.inr (cliqueEdges_mono (subset_biUnion_of_mem (u := id) hBℬ) heF)
      set R := (completeGraphMatroid p).closure (⋃₀ 𝒜)
      have hR_sub : R ⊆ cliqueEdges A₁ ∪ cliqueEdges U :=
        ((completeGraphMatroid p).closure_subset_closure hsU_sub).trans_eq
          (isFlat_cliqueEdges_union_of_disjoint hdj).closure
      have hsep : ((completeGraphMatroid p) ↾ R).IsSeparator (R ∩ cliqueEdges A₁) := by
        rw [isSeparator_iff_forall_isCircuit, restrict_ground_eq]
        refine ⟨inter_subset_left, fun C hCrest ↦ ?_⟩
        obtain ⟨hCM, hCR⟩ := (restrict_isCircuit_iff (by simp)).mp hCrest
        rcases circuit_subset_left_or_right_of_disjoint hdj hCM (hCR.trans hR_sub) with hCX | hCU
        · exact Or.inl (subset_inter hCR hCX)
        · exact Or.inr ((disjoint_cliqueEdges_of_disjoint hdj.symm).mono hCU inter_subset_right)
      have _ : ((completeGraphMatroid p) ↾ R).Connected := hconn
      rcases hsep.eq_empty_or_eq_ground with hemp | hgr
      · obtain ⟨e₁, he₁⟩ := nonempty_cliqueEdges_iff.mpr (hL.1 A₁ hA₁𝒞).1
        have he₁R : e₁ ∈ R := (completeGraphMatroid p).subset_closure _ (by simp)
          (mem_sUnion_of_mem he₁ hF₁𝒜)
        exact notMem_empty e₁ (hemp ▸ ⟨he₁R, he₁⟩)
      · rw [restrict_ground_eq] at hgr
        have hA₂_ne : A₂ ≠ A₁ := fun h ↦ hF₁₂ (congrArg cliqueEdges h.symm)
        have hA₂ℬ : A₂ ∈ ℬ := ⟨hA₂𝒞, hF₂𝒜, hA₂_ne⟩
        have hA₂_U : A₂ ⊆ U := subset_biUnion_of_mem (u := id) hA₂ℬ
        obtain ⟨e₂, he₂⟩ := nonempty_cliqueEdges_iff.mpr (hL.1 A₂ hA₂𝒞).1
        have he₂R : e₂ ∈ R := (completeGraphMatroid p).subset_closure _ (by simp)
          (mem_sUnion_of_mem he₂ hF₂𝒜)
        have he₂A₁ : e₂ ∈ cliqueEdges A₁ := (hgr ▸ he₂R).2
        exact (disjoint_cliqueEdges_of_disjoint hdj).notMem_of_mem_left he₂A₁
          (cliqueEdges_mono hA₂_U he₂)

/-- **Classification of Nested Sets of $M(K_p)$**: a collection `S` of edge sets is a
Feichtner–Sturmfels nested set of `completeGraphMatroid p` if and only if `S = cliqueEdges '' 𝒞`
for a laminar family `𝒞` of proper nonsingleton vertex clusters on `Fin p`. -/
theorem isNestedSet_completeGraphMatroid_iff {p : ℕ} {S : Set (Set (CompleteGraphEdge p))} :
    IsNestedSet (completeGraphMatroid p) S ↔
      ∃ 𝒞 : Set (Set (Fin p)), IsClusterLaminar 𝒞 ∧ S = cliqueEdges '' 𝒞 := by
  constructor
  · intro hS
    let 𝒞 : Set (Set (Fin p)) := {A | 2 ≤ A.ncard ∧ A ≠ Set.univ ∧ cliqueEdges A ∈ S}
    have hS_eq : S = cliqueEdges '' 𝒞 := by
      refine Subset.antisymm (fun F hFS ↦ ?_) ?_
      · obtain ⟨A, hcard, hne, rfl⟩ := isConnectedFlat_completeGraphMatroid_iff.mp (hS.1 F hFS)
        exact ⟨A, ⟨hcard, hne, hFS⟩, rfl⟩
      · rintro _ ⟨A, ⟨-, -, hAS⟩, rfl⟩
        exact hAS
    rw [hS_eq] at hS
    exact ⟨𝒞, (isNestedSet_image_cliqueEdges_iff (fun A (hA : A ∈ 𝒞) ↦ hA.1)).mp hS, hS_eq⟩
  · rintro ⟨𝒞, h𝒞, rfl⟩
    exact (isNestedSet_image_cliqueEdges_iff (fun A hA ↦ (h𝒞.1 A hA).1)).mpr h𝒞

/-- Relative laminarity bound on a subset `U ⊆ Fin p` (`2 ≤ U.ncard`): any laminar family `ℱ` of
proper subsets `A ⊂ U` of cardinality `2 ≤ A.ncard` has `ℱ.ncard ≤ U.ncard - 2`, and can be
strictly extended whenever `ℱ.ncard < U.ncard - 2`. -/
private theorem laminar_subclusters_ncard_le_and_extend {p : ℕ} :
    ∀ n : ℕ, ∀ {U : Set (Fin p)}, U.ncard = n → 2 ≤ n →
      ∀ {ℱ : Set (Set (Fin p))},
        (∀ A ∈ ℱ, 2 ≤ A.ncard ∧ A ⊂ U) →
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) →
        ℱ.ncard ≤ n - 2 ∧
          (ℱ.ncard < n - 2 →
            ∃ C : Set (Fin p), 2 ≤ C.ncard ∧ C ⊂ U ∧ C ∉ ℱ ∧
              ∀ A ∈ ℱ, C ⊆ A ∨ A ⊆ C ∨ Disjoint C A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hUncard hn2 ℱ hℱsub hℱlam
    by_cases hn_eq2 : n = 2
    · subst hn_eq2
      have hemp : ℱ = ∅ := eq_empty_of_forall_notMem fun A hA ↦ by
        have hlt := ncard_lt_ncard (hℱsub A hA).2 (toFinite U)
        have hge := (hℱsub A hA).1
        omega
      simp [hemp]
    · let ℳ : Set (Set (Fin p)) := {M | Maximal (· ∈ ℱ) M}
      have hℳ_dj : ℳ.PairwiseDisjoint id := fun M₁ hM₁ M₂ hM₂ hne ↦ by
        rcases hℱlam M₁ hM₁.prop M₂ hM₂.prop with h12 | h21 | hdj
        · exact False.elim (hne (le_antisymm h12 (hM₁.le_of_ge hM₂.prop h12)))
        · exact False.elim (hne (le_antisymm (hM₂.le_of_ge hM₁.prop h21) h21))
        · exact hdj
      have hℱ_cover : ℱ = ⋃ M ∈ ℳ, {A ∈ ℱ | A ⊆ M} := Subset.antisymm
        (fun A hA ↦ by
          obtain ⟨M, hAM, hMmax⟩ := (toFinite ℱ).exists_le_maximal hA
          exact mem_biUnion hMmax ⟨hA, hAM⟩)
        (iUnion₂_subset fun _ _ _ h ↦ h.1)
      have hslice_eq : ∀ M ∈ ℳ, {A ∈ ℱ | A ⊆ M} = insert M {A ∈ ℱ | A ⊂ M} := fun M hM ↦ by
        ext A; simp only [mem_ofPred_eq, mem_insert_iff]
        exact ⟨fun ⟨hA, hAM⟩ ↦ (eq_or_ne A M).imp_right fun hne ↦
            ⟨hA, ssubset_of_subset_of_ne hAM hne⟩,
          fun h ↦ h.elim (fun hEq ↦ ⟨hEq ▸ hM.prop, hEq.subset⟩)
            fun ⟨hA, hss⟩ ↦ ⟨hA, hss.subset⟩⟩
      have hslice_le : ∀ M ∈ ℳ, {A ∈ ℱ | A ⊆ M}.ncard ≤ M.ncard - 1 := fun M hM ↦ by
        have hMlt : M.ncard < n := hUncard ▸ ncard_lt_ncard (hℱsub M hM.prop).2 (toFinite U)
        have hM2 : 2 ≤ M.ncard := (hℱsub M hM.prop).1
        have hihM := (ih M.ncard hMlt rfl hM2 (ℱ := {A ∈ ℱ | A ⊂ M})
          (fun A hA ↦ ⟨(hℱsub A hA.1).1, hA.2⟩)
          (fun A hA B hB ↦ hℱlam A hA.1 B hB.1)).1
        rw [hslice_eq M hM]
        have hle := ncard_insert_le M {A ∈ ℱ | A ⊂ M}
        omega
      classical
      let fℳ := (toFinite ℳ).toFinset
      have hncard_fin : ∀ S : Set (Set (Fin p)), S.ncard = (toFinite S).toFinset.card :=
        fun S ↦ by rw [← ncard_coe_finset, Finite.coe_toFinset]
      have hncard_finV : ∀ X : Set (Fin p), X.ncard = (toFinite X).toFinset.card :=
        fun X ↦ by rw [← ncard_coe_finset, Finite.coe_toFinset]
      have hcard_bound : ℱ.ncard ≤ n - 2 := by
        rcases ℳ.eq_empty_or_nonempty with hℳemp | hℳne
        · have hℱemp : ℱ = ∅ := by rw [hℱ_cover, hℳemp]; simp
          rw [hℱemp, ncard_empty]; omega
        · rcases lt_or_ge ℳ.ncard 2 with hℳ1 | hℳ2
          · obtain ⟨M₀, hℳeq⟩ : ∃ M₀, ℳ = {M₀} :=
              ((ncard_le_one_iff_eq (toFinite ℳ)).mp (by omega)).resolve_left hℳne.ne_empty
            have hM₀ℳ : M₀ ∈ ℳ := hℳeq ▸ mem_singleton M₀
            have hℱ_eq : ℱ = {A ∈ ℱ | A ⊆ M₀} := by
              conv_lhs => rw [hℱ_cover]
              simp [hℳeq]
            have hM₀lt : M₀.ncard < n :=
              hUncard ▸ ncard_lt_ncard (hℱsub M₀ hM₀ℳ.prop).2 (toFinite U)
            have hle := hslice_le M₀ hM₀ℳ
            rw [hℱ_eq]; omega
          · have hℱ_finset : (toFinite ℱ).toFinset ⊆
                fℳ.biUnion (fun M ↦ (toFinite {A ∈ ℱ | A ⊆ M}).toFinset) := fun A hA ↦ by
              have hA' : A ∈ ⋃ M ∈ ℳ, {B ∈ ℱ | B ⊆ M} :=
                hℱ_cover ▸ (Finite.mem_toFinset _).mp hA
              obtain ⟨M, hM, hAM⟩ := mem_iUnion₂.mp hA'
              exact Finset.mem_biUnion.mpr ⟨M, (Finite.mem_toFinset _).mpr hM,
                (Finite.mem_toFinset _).mpr hAM⟩
            have hle1 : ℱ.ncard ≤ ∑ M ∈ fℳ, {A ∈ ℱ | A ⊆ M}.ncard := by
              rw [hncard_fin ℱ]
              refine (Finset.card_le_card hℱ_finset).trans
                ((Finset.card_biUnion_le (s := fℳ)
                  (t := fun M ↦ (toFinite {A ∈ ℱ | A ⊆ M}).toFinset)).trans_eq ?_)
              exact Finset.sum_congr rfl fun M _ ↦ (hncard_fin {A ∈ ℱ | A ⊆ M}).symm
            have hle2 : ∑ M ∈ fℳ, {A ∈ ℱ | A ⊆ M}.ncard ≤ ∑ M ∈ fℳ, (M.ncard - 1) :=
              Finset.sum_le_sum fun M hM ↦ hslice_le M ((Finite.mem_toFinset _).mp hM)
            have hsum_add : ∑ M ∈ fℳ, (M.ncard - 1) + fℳ.card = ∑ M ∈ fℳ, M.ncard := by
              have hc1 : fℳ.card = ∑ _ ∈ fℳ, 1 := by simp
              rw [hc1, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun M hM ↦ ?_
              have hM2 := (hℱsub M ((Finite.mem_toFinset _).mp hM).prop).1
              omega
            have hsum_U : ∑ M ∈ fℳ, M.ncard ≤ n := by
              have hsubU : fℳ.biUnion (fun M ↦ (toFinite M).toFinset) ⊆
                  (toFinite U).toFinset := fun x hx ↦ by
                obtain ⟨M, hM, hxM⟩ := Finset.mem_biUnion.mp hx
                exact (Finite.mem_toFinset _).mpr ((hℱsub M
                  ((Finite.mem_toFinset _).mp hM).prop).2.subset ((Finite.mem_toFinset _).mp hxM))
              have hdj_fin : (fℳ : Set (Set (Fin p))).PairwiseDisjoint
                  (fun M ↦ (toFinite M).toFinset) := fun M₁ hM₁ M₂ hM₂ hne ↦ by
                change Disjoint (toFinite M₁).toFinset (toFinite M₂).toFinset
                rw [← Finset.disjoint_coe, Finite.coe_toFinset, Finite.coe_toFinset]
                exact hℳ_dj ((Finite.mem_toFinset _).mp hM₁) ((Finite.mem_toFinset _).mp hM₂) hne
              have hcard_le := Finset.card_le_card hsubU
              rw [Finset.card_biUnion hdj_fin, ← hncard_finV U, hUncard] at hcard_le
              refine (Finset.sum_congr rfl fun M _ ↦ hncard_finV M).trans_le hcard_le
            have hfℳ_card : fℳ.card = ℳ.ncard := (hncard_fin ℳ).symm
            omega
      refine ⟨hcard_bound, fun hlt ↦ ?_⟩
      rcases ℳ.eq_empty_or_nonempty with hℳemp | hℳne
      · have hℱemp : ℱ = ∅ := by rw [hℱ_cover, hℳemp]; simp
        obtain ⟨u, hu, v, hv, huv⟩ :=
          (one_lt_ncard_iff_nontrivial (s := U)).mp (by omega)
        have hss : ({u, v} : Set (Fin p)) ⊂ U := ssubset_of_subset_of_ne (pair_subset hu hv)
          fun heq ↦ by have := heq ▸ ncard_pair huv; omega
        exact ⟨{u, v}, by rw [ncard_pair huv], hss, by simp [hℱemp], by simp [hℱemp]⟩
      · rcases lt_or_ge ℳ.ncard 2 with hℳ1 | hℳ2
        · obtain ⟨M₀, hℳeq⟩ : ∃ M₀, ℳ = {M₀} :=
            ((ncard_le_one_iff_eq (toFinite ℳ)).mp (by omega)).resolve_left hℳne.ne_empty
          have hM₀ℳ : M₀ ∈ ℳ := hℳeq ▸ mem_singleton M₀
          have hsubM₀ : ∀ A ∈ ℱ, A ⊆ M₀ := fun A hA ↦ by
            have hA' : A ∈ ⋃ M ∈ ℳ, {B ∈ ℱ | B ⊆ M} := hℱ_cover ▸ hA
            rw [hℳeq, biUnion_singleton] at hA'
            exact hA'.2
          have hM₀2 : 2 ≤ M₀.ncard := (hℱsub M₀ hM₀ℳ.prop).1
          have hM₀ss : M₀ ⊂ U := (hℱsub M₀ hM₀ℳ.prop).2
          by_cases hM₀_coatom : M₀.ncard < n - 1
          · obtain ⟨x, hxU, hxM₀⟩ := exists_of_ssubset hM₀ss
            let C := insert x M₀
            have hCcard : C.ncard = M₀.ncard + 1 := ncard_insert_of_notMem hxM₀ (toFinite M₀)
            have hCss : C ⊂ U := ssubset_of_subset_of_ne (insert_subset hxU hM₀ss.subset)
              fun heq ↦ by rw [heq, hUncard] at hCcard; omega
            exact ⟨C, by omega, hCss, fun hCℱ ↦ hxM₀ (hsubM₀ C hCℱ (mem_insert x M₀)),
              fun A hA ↦ Or.inr (Or.inl ((hsubM₀ A hA).trans (subset_insert x M₀)))⟩
          · have hM₀_lt_n : M₀.ncard < n := hUncard ▸ ncard_lt_ncard hM₀ss (toFinite U)
            let ℱM₀ := {A ∈ ℱ | A ⊂ M₀}
            have hℱ_eq : ℱ = insert M₀ ℱM₀ := by
              conv_lhs => rw [hℱ_cover]
              rw [hℳeq, biUnion_singleton]
              exact hslice_eq M₀ hM₀ℳ
            have hℱ_card : ℱ.ncard = ℱM₀.ncard + 1 := by
              rw [hℱ_eq, ncard_insert_of_notMem (fun (h : M₀ ∈ ℱM₀) ↦ h.2.ne rfl) (toFinite ℱM₀)]
            obtain ⟨C, hC2, hCssM₀, hCnotM₀, hCcomp⟩ :=
              (ih M₀.ncard hM₀_lt_n rfl hM₀2 (ℱ := ℱM₀)
                (fun A hA ↦ ⟨(hℱsub A hA.1).1, hA.2⟩)
                (fun A hA B hB ↦ hℱlam A hA.1 B hB.1)).2 (by omega)
            refine ⟨C, hC2, hCssM₀.trans hM₀ss, fun hCℱ ↦ hCnotM₀ ⟨hCℱ, hCssM₀⟩, fun A hA ↦ ?_⟩
            rcases eq_or_ne A M₀ with rfl | hne
            · exact Or.inl hCssM₀.subset
            · exact hCcomp A ⟨hA, ssubset_of_subset_of_ne (hsubM₀ A hA) hne⟩
        · obtain ⟨M₁, hM₁, M₂, hM₂, hM₁₂⟩ :=
            (one_lt_ncard_iff_nontrivial (s := ℳ)).mp (by omega)
          by_cases hunion_ss : M₁ ∪ M₂ ⊂ U
          · let C := M₁ ∪ M₂
            have hC2 : 2 ≤ C.ncard :=
              (hℱsub M₁ hM₁.prop).1.trans (ncard_le_ncard subset_union_left (toFinite C))
            have hCnot : C ∉ ℱ := fun hCℱ ↦ by
              have heq := le_antisymm subset_union_left (hM₁.le_of_ge hCℱ subset_union_left)
              obtain ⟨y, hy₂⟩ :=
                (ncard_pos (toFinite M₂)).mp (by have := (hℱsub M₂ hM₂.prop).1; omega)
              exact (hℳ_dj hM₁ hM₂ hM₁₂).notMem_of_mem_left (heq.symm ▸ Or.inr hy₂) hy₂
            refine ⟨C, hC2, hunion_ss, hCnot, fun A hA ↦ ?_⟩
            obtain ⟨M, hM, -, hAM⟩ := mem_iUnion₂.mp (hℱ_cover ▸ hA)
            by_cases h1 : M = M₁
            · exact Or.inr (Or.inl (hAM.trans (h1 ▸ subset_union_left)))
            · by_cases h2 : M = M₂
              · exact Or.inr (Or.inl (hAM.trans (h2 ▸ subset_union_right)))
              · exact Or.inr (Or.inr (((hℳ_dj hM₁ hM (Ne.symm h1)).union_left
                  (hℳ_dj hM₂ hM (Ne.symm h2))).mono_right hAM))
          · have hunion_sub :=
              union_subset (hℱsub M₁ hM₁.prop).2.subset (hℱsub M₂ hM₂.prop).2.subset
            have hunion_eq : M₁ ∪ M₂ = U := Subset.antisymm hunion_sub
              (by_contra fun hnot ↦ hunion_ss (ssubset_of_subset_not_subset hunion_sub hnot))
            have hℳ_pair : ℳ = {M₁, M₂} := Subset.antisymm (fun M hM ↦ by
              by_contra hnot
              rw [mem_insert_iff, mem_singleton_iff, not_or] at hnot
              obtain ⟨z, hzM⟩ := (ncard_pos (toFinite M)).mp
                (by have := (hℱsub M hM.prop).1; omega)
              exact (hunion_eq ▸ (hℱsub M hM.prop).2.subset hzM : z ∈ M₁ ∪ M₂).elim
                (fun hz₁ ↦ (hℳ_dj hM hM₁ hnot.1).notMem_of_mem_left hzM hz₁)
                (fun hz₂ ↦ (hℳ_dj hM hM₂ hnot.2).notMem_of_mem_left hzM hz₂))
              (pair_subset hM₁ hM₂)
            have hdj12 : Disjoint M₁ M₂ := hℳ_dj hM₁ hM₂ hM₁₂
            have hsum12 : M₁.ncard + M₂.ncard = n := by
              rw [← ncard_union_eq hdj12 (toFinite M₁) (toFinite M₂), hunion_eq, hUncard]
            set S₁ := {A ∈ ℱ | A ⊆ M₁}
            set S₂ := {A ∈ ℱ | A ⊆ M₂}
            have hℱ_split : ℱ = S₁ ∪ S₂ := by
              conv_lhs => rw [hℱ_cover]
              simp [hℳ_pair, S₁, S₂]
            have hdjS : Disjoint S₁ S₂ := by
              rw [disjoint_iff_forall_ne]
              rintro A ⟨hAℱ, hAM₁⟩ _ ⟨_, hAM₂⟩ rfl
              obtain ⟨x, hxA⟩ :=
                (ncard_pos (toFinite A)).mp (by have := (hℱsub A hAℱ).1; omega)
              exact hdj12.notMem_of_mem_left (hAM₁ hxA) (hAM₂ hxA)
            have heq_split : ℱ.ncard = S₁.ncard + S₂.ncard := by
              conv_lhs => rw [hℱ_split]
              exact ncard_union_eq hdjS (toFinite S₁) (toFinite S₂)
            have h1_le : S₁.ncard ≤ M₁.ncard - 1 := hslice_le M₁ hM₁
            have h2_le : S₂.ncard ≤ M₂.ncard - 1 := hslice_le M₂ hM₂
            have hM₁_2 := (hℱsub M₁ hM₁.prop).1
            have hM₂_2 := (hℱsub M₂ hM₂.prop).1
            have hor_lt : S₁.ncard < M₁.ncard - 1 ∨ S₂.ncard < M₂.ncard - 1 := by omega
            have hext_side : ∀ {Ma Mb : Set (Fin p)}, Ma ∈ ℳ → Disjoint Ma Mb →
                ℳ = {Ma, Mb} → {A ∈ ℱ | A ⊆ Ma}.ncard < Ma.ncard - 1 →
                ∃ C : Set (Fin p), 2 ≤ C.ncard ∧ C ⊂ U ∧ C ∉ ℱ ∧
                  ∀ A ∈ ℱ, C ⊆ A ∨ A ⊆ C ∨ Disjoint C A := by
              intro Ma Mb hMa hdjab hpair hlt_a
              have hMa_lt : Ma.ncard < n :=
                hUncard ▸ ncard_lt_ncard (hℱsub Ma hMa.prop).2 (toFinite U)
              let ℱMa := {A ∈ ℱ | A ⊂ Ma}
              have hcard_a : {A ∈ ℱ | A ⊆ Ma}.ncard = ℱMa.ncard + 1 := by
                rw [hslice_eq Ma hMa,
                  ncard_insert_of_notMem (fun (h : Ma ∈ ℱMa) ↦ h.2.ne rfl) (toFinite ℱMa)]
              obtain ⟨C, hC2, hCssMa, hCnotMa, hCcomp⟩ :=
                (ih Ma.ncard hMa_lt rfl (hℱsub Ma hMa.prop).1 (ℱ := ℱMa)
                  (fun A hA ↦ ⟨(hℱsub A hA.1).1, hA.2⟩)
                  (fun A hA B hB ↦ hℱlam A hA.1 B hB.1)).2 (by omega)
              refine ⟨C, hC2, hCssMa.trans (hℱsub Ma hMa.prop).2,
                fun hCℱ ↦ hCnotMa ⟨hCℱ, hCssMa⟩, fun A hA ↦ ?_⟩
              obtain ⟨M, hM, -, hAM⟩ := mem_iUnion₂.mp (hℱ_cover ▸ hA)
              have hMpair : M ∈ ({Ma, Mb} : Set (Set (Fin p))) := hpair ▸ hM
              rcases hMpair with hEqA | hEqB
              · subst hEqA
                rcases eq_or_ne A M with rfl | hne
                · exact Or.inl hCssMa.subset
                · exact hCcomp A ⟨hA, ssubset_of_subset_of_ne hAM hne⟩
              · rw [mem_singleton_iff.mp hEqB] at hAM
                exact Or.inr (Or.inr (hdjab.mono hCssMa.subset hAM))
            rcases hor_lt with hlt1 | hlt2
            · exact hext_side hM₁ hdj12 hℳ_pair hlt1
            · exact hext_side hM₂ hdj12.symm (by rw [pair_comm]; exact hℳ_pair) hlt2

/-- When `2 ≤ p`, every laminar family of proper nonsingleton clusters on `Fin p` has cardinality
at most `p - 2`. -/
theorem IsClusterLaminar.ncard_le {p : ℕ} (hp : 2 ≤ p) {𝒞 : Set (Set (Fin p))}
    (h𝒞 : IsClusterLaminar 𝒞) : 𝒞.ncard ≤ p - 2 := by
  have huniv : (Set.univ : Set (Fin p)).ncard = p := by
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact (laminar_subclusters_ncard_le_and_extend p huniv hp
    (fun A hA ↦ ⟨(h𝒞.1 A hA).1, ssubset_of_subset_of_ne (subset_univ A) (h𝒞.1 A hA).2⟩)
    h𝒞.2).1

/-- When `2 ≤ p`, every nested set `S` of `completeGraphMatroid p` has cardinality at most
`p - 2`. -/
theorem ncard_le_of_isNestedSet_completeGraphMatroid {p : ℕ} (hp : 2 ≤ p)
    {S : Set (Set (CompleteGraphEdge p))} (hS : IsNestedSet (completeGraphMatroid p) S) :
    S.ncard ≤ p - 2 := by
  obtain ⟨𝒞, h𝒞, rfl⟩ := isNestedSet_completeGraphMatroid_iff.mp hS
  rw [((cliqueEdges_injOn p).mono fun A hA ↦ (h𝒞.1 A hA).1).ncard_image]
  exact h𝒞.ncard_le hp

/-- **Cardinality Characterization of Maximal Nested Sets of $M(K_p)$**: when `2 ≤ p`, a nested set
`S` of `completeGraphMatroid p` is maximal under inclusion if and only if `S.ncard = p - 2`. -/
theorem maximal_isNestedSet_completeGraphMatroid_iff_ncard_eq {p : ℕ} (hp : 2 ≤ p)
    {S : Set (Set (CompleteGraphEdge p))} (hS : IsNestedSet (completeGraphMatroid p) S) :
    Maximal (IsNestedSet (completeGraphMatroid p)) S ↔ S.ncard = p - 2 := by
  obtain ⟨𝒞, h𝒞, rfl⟩ := isNestedSet_completeGraphMatroid_iff.mp hS
  have hinj : Set.InjOn (@cliqueEdges p) 𝒞 :=
    (cliqueEdges_injOn p).mono fun A hA ↦ (h𝒞.1 A hA).1
  have hncard_eq : (cliqueEdges '' 𝒞).ncard = 𝒞.ncard := hinj.ncard_image
  rw [hncard_eq]
  constructor
  · intro hmax
    have hle := h𝒞.ncard_le hp
    by_contra hne
    have huniv : (Set.univ : Set (Fin p)).ncard = p := by
      rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    obtain ⟨C, hC2, hCss, hCnot, hCcomp⟩ :=
      (laminar_subclusters_ncard_le_and_extend p huniv hp
        (fun A hA ↦ ⟨(h𝒞.1 A hA).1, ssubset_of_subset_of_ne (subset_univ A) (h𝒞.1 A hA).2⟩)
        h𝒞.2).2 (by omega)
    let 𝒞' := insert C 𝒞
    have h𝒞'lam : IsClusterLaminar 𝒞' := by
      refine ⟨fun A hA ↦ ?_, fun A hA B hB ↦ ?_⟩
      · rcases mem_insert_iff.mp hA with rfl | hA𝒞
        · exact ⟨hC2, hCss.ne⟩
        · exact h𝒞.1 A hA𝒞
      · rcases mem_insert_iff.mp hA with rfl | hA𝒞 <;>
          rcases mem_insert_iff.mp hB with rfl | hB𝒞
        · exact Or.inl Subset.rfl
        · exact hCcomp B hB𝒞
        · rcases hCcomp A hA𝒞 with hCA | hAC | hdj
          · exact Or.inr (Or.inl hCA)
          · exact Or.inl hAC
          · exact Or.inr (Or.inr hdj.symm)
        · exact h𝒞.2 A hA𝒞 B hB𝒞
    have hS' : IsNestedSet (completeGraphMatroid p) (cliqueEdges '' 𝒞') :=
      (isNestedSet_image_cliqueEdges_iff (fun A hA ↦ (h𝒞'lam.1 A hA).1)).mpr h𝒞'lam
    have hle_max := hmax.le_of_ge hS' (image_mono (subset_insert C 𝒞))
    obtain ⟨A, hA𝒞, heq⟩ := hle_max (mem_image_of_mem cliqueEdges (mem_insert C 𝒞))
    exact hCnot (cliqueEdges_injOn p (h𝒞.1 A hA𝒞).1 hC2 heq ▸ hA𝒞)
  · intro heq
    refine ⟨hS, fun S' hS' hsub ↦ ?_⟩
    have hle' := ncard_le_of_isNestedSet_completeGraphMatroid hp hS'
    exact (eq_of_subset_of_ncard_le hsub
      (by rw [hncard_eq, heq]; exact hle') (toFinite S')).symm.subset

/-- **Cardinality Characterization of Maximal Nested Cones of $\mathcal{N}(M(K_p))$**: when `2 ≤ p`,
for any nested set `S` of `completeGraphMatroid p`, `nestedCone S` is a maximal cone of
`nestedFan (completeGraphMatroid p)` if and only if `S.ncard = p - 2` (matching the $p - 2$ proper
nonsingleton clade clusters of a binary rooted phylogenetic tree topology on $p$ leaves). -/
theorem isMaximalNestedCone_completeGraphMatroid_iff_ncard_eq {p : ℕ} (hp : 2 ≤ p)
    {S : Set (Set (CompleteGraphEdge p))} (hS : IsNestedSet (completeGraphMatroid p) S) :
    IsMaximalNestedCone (completeGraphMatroid p) (nestedCone S) ↔ S.ncard = p - 2 := by
  have _ : Nonempty (CompleteGraphEdge p) := nonempty_completeGraphEdge hp
  rw [isMaximalNestedCone_iff_maximal_isNestedSet (completeGraphMatroid_ground p) hS,
    maximal_isNestedSet_completeGraphMatroid_iff_ncard_eq hp hS]

/-! #### Concrete Maximal Nested Sets and Cones of $M(K_4)$ -/

/-- First caterpillar nested set `S₁ = {cliqueEdges {0, 1}, cliqueEdges {0, 1, 2}}` of $M(K_4)$,
corresponding to the binary tree topology `(((0, 1), 2), 3)` on `Fin 4`. -/
def k4MaximalNestedSet₁ : Set (Set (CompleteGraphEdge 4)) :=
  {cliqueEdges ({0, 1} : Set (Fin 4)), cliqueEdges ({0, 1, 2} : Set (Fin 4))}

/-- Second caterpillar nested set `S₂ = {cliqueEdges {0, 1}, cliqueEdges {0, 1, 3}}` of $M(K_4)$,
corresponding to the binary tree topology `(((0, 1), 3), 2)` on `Fin 4`. -/
def k4MaximalNestedSet₂ : Set (Set (CompleteGraphEdge 4)) :=
  {cliqueEdges ({0, 1} : Set (Fin 4)), cliqueEdges ({0, 1, 3} : Set (Fin 4))}

/-- Helper proving `IsMaximalNestedCone` on $M(K_4)$ for any two-step proper cluster chain
`{cliqueEdges A, cliqueEdges B}` (`2 ≤ A.ncard`, `A ⊂ B`, `B ≠ Set.univ`). -/
private theorem isNestedSet_and_maximal_pair_of_ssubset_four {A B : Set (Fin 4)}
    (hA : 2 ≤ A.ncard) (hAB : A ⊂ B) (hBne : B ≠ Set.univ) :
    IsNestedSet (completeGraphMatroid 4) {cliqueEdges A, cliqueEdges B} ∧
      IsMaximalNestedCone (completeGraphMatroid 4) (nestedCone {cliqueEdges A, cliqueEdges B}) := by
  have hB : 2 ≤ B.ncard := hA.trans (ncard_le_ncard hAB.subset (toFinite B))
  have hAne : A ≠ Set.univ := fun h ↦ hBne (eq_univ_of_subset hAB.subset h)
  have hlam : IsClusterLaminar ({A, B} : Set (Set (Fin 4))) := by
    refine ⟨?_, ?_⟩
    · rintro X (rfl | rfl)
      · exact ⟨hA, hAne⟩
      · exact ⟨hB, hBne⟩
    · rintro X (rfl | rfl) Y (rfl | rfl)
      · exact Or.inl Subset.rfl
      · exact Or.inl hAB.subset
      · exact Or.inr (Or.inl hAB.subset)
      · exact Or.inl Subset.rfl
  have himg : cliqueEdges '' ({A, B} : Set (Set (Fin 4))) = {cliqueEdges A, cliqueEdges B} := by
    simp
  have hS : IsNestedSet (completeGraphMatroid 4) {cliqueEdges A, cliqueEdges B} := by
    rw [← himg]
    exact (isNestedSet_image_cliqueEdges_iff (fun X hX ↦ (hlam.1 X hX).1)).mpr hlam
  have hne_cl : cliqueEdges A ≠ cliqueEdges B := fun heq ↦
    hAB.ne (cliqueEdges_injOn 4 hA hB heq)
  refine ⟨hS, (isMaximalNestedCone_completeGraphMatroid_iff_ncard_eq (by decide) hS).mpr ?_⟩
  rw [ncard_pair hne_cl]

private theorem two_le_ncard_pair_zero_one :
    2 ≤ ({(0 : Fin 4), 1} : Set (Fin 4)).ncard := by
  rw [ncard_pair (by decide : (0 : Fin 4) ≠ 1)]

private theorem pair_zero_one_ssubset_zero_one_two :
    ({(0 : Fin 4), 1} : Set (Fin 4)) ⊂ {0, 1, 2} := by
  refine ssubset_of_subset_not_subset (fun x hx ↦ by rcases hx with rfl | rfl <;> simp) fun h ↦ ?_
  have hmem : (2 : Fin 4) ∈ ({(0 : Fin 4), 1} : Set (Fin 4)) := h (by simp)
  simp at hmem

private theorem pair_zero_one_ssubset_zero_one_three :
    ({(0 : Fin 4), 1} : Set (Fin 4)) ⊂ {0, 1, 3} := by
  refine ssubset_of_subset_not_subset (fun x hx ↦ by rcases hx with rfl | rfl <;> simp) fun h ↦ ?_
  have hmem : (3 : Fin 4) ∈ ({(0 : Fin 4), 1} : Set (Fin 4)) := h (by simp)
  simp at hmem

private theorem zero_one_two_ne_univ :
    ({(0 : Fin 4), 1, 2} : Set (Fin 4)) ≠ Set.univ := by
  intro h
  have hmem : (3 : Fin 4) ∈ ({(0 : Fin 4), 1, 2} : Set (Fin 4)) := h ▸ mem_univ 3
  simp at hmem

private theorem zero_one_three_ne_univ :
    ({(0 : Fin 4), 1, 3} : Set (Fin 4)) ≠ Set.univ := by
  intro h
  have hmem : (2 : Fin 4) ∈ ({(0 : Fin 4), 1, 3} : Set (Fin 4)) := h ▸ mem_univ 2
  simp at hmem

/-- `k4MaximalNestedSet₁` is a Feichtner–Sturmfels nested set of `completeGraphMatroid 4`. -/
theorem isNestedSet_k4MaximalNestedSet₁ :
    IsNestedSet (completeGraphMatroid 4) k4MaximalNestedSet₁ :=
  (isNestedSet_and_maximal_pair_of_ssubset_four two_le_ncard_pair_zero_one
    pair_zero_one_ssubset_zero_one_two zero_one_two_ne_univ).1

/-- `k4MaximalNestedSet₂` is a Feichtner–Sturmfels nested set of `completeGraphMatroid 4`. -/
theorem isNestedSet_k4MaximalNestedSet₂ :
    IsNestedSet (completeGraphMatroid 4) k4MaximalNestedSet₂ :=
  (isNestedSet_and_maximal_pair_of_ssubset_four two_le_ncard_pair_zero_one
    pair_zero_one_ssubset_zero_one_three zero_one_three_ne_univ).1

/-- `nestedCone k4MaximalNestedSet₁` is a maximal cone of `nestedFan (completeGraphMatroid 4)`. -/
theorem isMaximalNestedCone_k4MaximalNestedSet₁ :
    IsMaximalNestedCone (completeGraphMatroid 4) (nestedCone k4MaximalNestedSet₁) :=
  (isNestedSet_and_maximal_pair_of_ssubset_four two_le_ncard_pair_zero_one
    pair_zero_one_ssubset_zero_one_two zero_one_two_ne_univ).2

/-- `nestedCone k4MaximalNestedSet₂` is a maximal cone of `nestedFan (completeGraphMatroid 4)`. -/
theorem isMaximalNestedCone_k4MaximalNestedSet₂ :
    IsMaximalNestedCone (completeGraphMatroid 4) (nestedCone k4MaximalNestedSet₂) :=
  (isNestedSet_and_maximal_pair_of_ssubset_four two_le_ncard_pair_zero_one
    pair_zero_one_ssubset_zero_one_three zero_one_three_ne_univ).2

/-- The two maximal cones `nestedCone k4MaximalNestedSet₁` and `nestedCone k4MaximalNestedSet₂` of
`completeGraphMatroid 4` are distinct. -/
theorem nestedCone_k4MaximalNestedSet₁_ne_two :
    nestedCone k4MaximalNestedSet₁ ≠ nestedCone k4MaximalNestedSet₂ := by
  have _ : Nonempty (CompleteGraphEdge 4) := nonempty_completeGraphEdge (by decide)
  rw [ne_eq, nestedCone_eq_nestedCone_iff (completeGraphMatroid_ground 4)
    isNestedSet_k4MaximalNestedSet₁ isNestedSet_k4MaximalNestedSet₂]
  intro heq
  have hmem : cliqueEdges ({(0 : Fin 4), 1, 2} : Set (Fin 4)) ∈ k4MaximalNestedSet₂ :=
    heq ▸ Or.inr rfl
  have h2_012 : 2 ≤ ({(0 : Fin 4), 1, 2} : Set (Fin 4)).ncard :=
    two_le_ncard_pair_zero_one.trans
      (ncard_le_ncard pair_zero_one_ssubset_zero_one_two.subset (toFinite _))
  have h2_013 : 2 ≤ ({(0 : Fin 4), 1, 3} : Set (Fin 4)).ncard :=
    two_le_ncard_pair_zero_one.trans
      (ncard_le_ncard pair_zero_one_ssubset_zero_one_three.subset (toFinite _))
  rcases hmem with h1 | h2
  · have hEqSet := cliqueEdges_injOn 4 h2_012 two_le_ncard_pair_zero_one h1
    exact pair_zero_one_ssubset_zero_one_two.ne hEqSet.symm
  · have hEqSet := cliqueEdges_injOn 4 h2_012 h2_013 h2
    have hmem2 : (2 : Fin 4) ∈ ({(0 : Fin 4), 1, 3} : Set (Fin 4)) := hEqSet ▸ by simp
    simp at hmem2

end CliqueFlatsAndNestedSets

end Papers.arxiv_2505_09584
