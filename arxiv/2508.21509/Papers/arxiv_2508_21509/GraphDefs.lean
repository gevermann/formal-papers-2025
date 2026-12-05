module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21509.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Underlying Signed Graphs, Composite Cycles, Paths, and Forbidden Tridiagonal Patterns

This module defines the graph-theoretic and combinatorial structures attached to a sign pattern
`P : Matrix ι ι SignType`: its underlying signed undirected graph `underlyingGraph P` with edge
signs `edgeSign P`, tree patterns `IsTreePattern`, edge-negated patterns `IsNegEdgePattern`,
composite cycles `(S, σ)` and their determinant signs `compositeCycleSign`, maximum composite
cycle length `maxCompositeCycleLen`, cycle-graph and unicyclic predicates, path-adjacent cycles
and cycle distances, maximal signed paths on tridiagonal patterns and cycles, and the forbidden
tridiagonal subpatterns `P₄, P₆, P₆', P₈'`.

## Main declarations

* **Underlying signed graphs**: `underlyingGraph`, `edgeSign`, `IsTreePattern`,
  `IsNegEdgePattern`, `negUpperPattern`.
* **Composite cycles**: `IsCompositeCycle`, `compositeCycleSign`, `maxCompositeCycleLen`,
  `HasOnlyEvenCycles`, `IsTwoCycleComposite`, `AllTwoCyclesPosEdge`, `AllTwoCyclesNegEdge`.
* **Graph cycle and distance predicates**: `IsCycleGraph`, `HasUniqueCycle`, `IsLeaf`,
  `distToCycle`, `OnCycle`, `ArePathAdjacent`, `distBetweenCycles`.
* **Maximal signed paths**: `tridiagEdgeSign`, `IsTridiagMaxSignedPath`,
  `tridiagOddMaxPathCount`, `cycleNegEdgeCount`, `CycleAllNegEdges`, `cycleEdgeSignAt`,
  `CycleHasOddMaxSignedPath`.
* **Forbidden tridiagonal subpatterns**: `mkTridiagPattern`, `patternP4`, `patternP4Neg`,
  `patternP6`, `patternP6Neg`, `patternP6Prime`, `patternP6PrimeNeg`, `patternP8Prime`,
  `patternP8PrimeNeg`, `IsSubmatrix`.

## Source correspondence

Corresponds to Section 1 (`Introduction`), Definition of $\mathcal{P}_-$ (Section 2, L514–516),
definitions of $\mathcal{P}_4, \mathcal{P}_6, \mathcal{P}_6', \mathcal{P}_8'$ (Section 2,
L858–862, L1000–1005), and Definition of path-adjacent cycles (Section 3, L1806–1808) of
`arXiv:2508.21509`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix

/-! ### 1. Underlying Signed Undirected Graph and Composite Cycles -/

section GraphsAndCycles

variable {ι : Type*}

/-- The underlying undirected simple graph `G` of a sign pattern `P`: distinct vertices `u, v`
are adjacent iff both `P u v ≠ 0` and `P v u ≠ 0`. -/
def underlyingGraph (P : Matrix ι ι SignType) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ P u v ≠ 0 ∧ P v u ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `underlyingGraph`. -/
@[simp]
theorem underlyingGraph_adj_iff (P : Matrix ι ι SignType) (u v : ι) :
    (underlyingGraph P).Adj u v ↔ u ≠ v ∧ P u v ≠ 0 ∧ P v u ≠ 0 := by
  rfl

/-- For a combinatorially symmetric pattern `P`, adjacency in `underlyingGraph P` simplifies to
`u ≠ v ∧ P u v ≠ 0`. -/
theorem IsCombinatoriallySymmetric.underlyingGraph_adj_iff {P : Matrix ι ι SignType}
    (hP : IsCombinatoriallySymmetric P) (u v : ι) :
    (underlyingGraph P).Adj u v ↔ u ≠ v ∧ P u v ≠ 0 := by
  simp [isCombinatoriallySymmetric_iff.mp hP u v]

/-- The sign of an undirected edge `{u, v}` in the signed undirected graph of `P`:
`P u v * P v u`. -/
def edgeSign (P : Matrix ι ι SignType) (u v : ι) : SignType :=
  P u v * P v u

/-- Definitional formula for `edgeSign`. -/
theorem edgeSign_def (P : Matrix ι ι SignType) (u v : ι) :
    edgeSign P u v = P u v * P v u := by
  rfl

/-- `edgeSign` is symmetric in its two vertices. -/
theorem edgeSign_comm (P : Matrix ι ι SignType) (u v : ι) :
    edgeSign P u v = edgeSign P v u :=
  mul_comm _ _

/-- Every adjacent pair in `underlyingGraph P` has edge sign either `1` or `-1`. -/
theorem edgeSign_eq_one_or_neg_one_of_adj {P : Matrix ι ι SignType} {u v : ι}
    (h : (underlyingGraph P).Adj u v) :
    edgeSign P u v = 1 ∨ edgeSign P u v = -1 := by
  have hne : edgeSign P u v ≠ 0 := mul_ne_zero h.2.1 h.2.2
  rcases SignType.trichotomy (edgeSign P u v) with h1 | h0 | h2
  · exact Or.inr h1
  · exact absurd h0 hne
  · exact Or.inl h2

/-- A combinatorially symmetric sign pattern `P` is a tree sign pattern if its underlying
undirected graph is a tree (`SimpleGraph.IsTree`). -/
def IsTreePattern (P : Matrix ι ι SignType) : Prop :=
  IsCombinatoriallySymmetric P ∧ (underlyingGraph P).IsTree

/-- Definitional characterization of `IsTreePattern`. -/
theorem isTreePattern_iff {P : Matrix ι ι SignType} :
    IsTreePattern P ↔ IsCombinatoriallySymmetric P ∧ (underlyingGraph P).IsTree := by
  rfl

/-- `P'` is a negated-edge-sign pattern `P_-` of `P` if both are combinatorially symmetric with
zero diagonal, share the same underlying undirected graph, and every edge has opposite sign. -/
def IsNegEdgePattern (P P' : Matrix ι ι SignType) : Prop :=
  IsCombinatoriallySymmetric P ∧ IsCombinatoriallySymmetric P' ∧
    HasZeroDiag P ∧ HasZeroDiag P' ∧
    underlyingGraph P' = underlyingGraph P ∧
    ∀ u v, (underlyingGraph P).Adj u v → edgeSign P' u v = -edgeSign P u v

/-- Definitional characterization of `IsNegEdgePattern`. -/
theorem isNegEdgePattern_iff {P P' : Matrix ι ι SignType} :
    IsNegEdgePattern P P' ↔
      IsCombinatoriallySymmetric P ∧ IsCombinatoriallySymmetric P' ∧
        HasZeroDiag P ∧ HasZeroDiag P' ∧
        underlyingGraph P' = underlyingGraph P ∧
        ∀ u v, (underlyingGraph P).Adj u v → edgeSign P' u v = -edgeSign P u v := by
  rfl

/-- Symmetry of `IsNegEdgePattern`: if `P'` is `P_-`, then `P` is `(P')_-`. -/
theorem IsNegEdgePattern.symm {P P' : Matrix ι ι SignType} (h : IsNegEdgePattern P P') :
    IsNegEdgePattern P' P := by
  rcases h with ⟨hcs, hcs', hzd, hzd', hg, hsign⟩
  refine ⟨hcs', hcs, hzd', hzd, hg.symm, fun u v huv ↦ ?_⟩
  rw [hg] at huv
  rw [hsign u v huv, neg_neg]

/-- If `P` is a combinatorially symmetric sign pattern with a zero diagonal and `P'` is obtained
by negating every entry in the strict upper triangle of `Fin n`, then `IsNegEdgePattern P P'`. -/
def negUpperPattern {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType) :
    Matrix (Fin n) (Fin n) SignType :=
  Matrix.of fun i j ↦ if i < j then -P i j else P i j

/-- Entrywise evaluation of `negUpperPattern`. -/
@[simp]
theorem negUpperPattern_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType) (i j : Fin n) :
    negUpperPattern P i j = if i < j then -P i j else P i j := by
  rfl

/-- `negUpperPattern P` satisfies `IsNegEdgePattern P (negUpperPattern P)` whenever `P` is
combinatorially symmetric with a zero diagonal. -/
theorem isNegEdgePattern_negUpperPattern {n : ℕ} {P : Matrix (Fin n) (Fin n) SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P) :
    IsNegEdgePattern P (negUpperPattern P) := by
  have hne : ∀ i j, negUpperPattern P i j ≠ 0 ↔ P i j ≠ 0 := by
    intro i j
    rw [negUpperPattern_apply]
    split_ifs <;> simp
  refine ⟨hcs, isCombinatoriallySymmetric_iff.mpr fun i j ↦ ?_, hzd,
    hasZeroDiag_iff.mpr fun i ↦ ?_, ?_, fun u v huv ↦ ?_⟩
  · rw [hne, hne]; exact isCombinatoriallySymmetric_iff.mp hcs i j
  · simp [hasZeroDiag_iff.mp hzd i]
  · ext u v
    simp only [underlyingGraph_adj_iff]
    rw [hne u v, hne v u]
  · rw [edgeSign_def, edgeSign_def, negUpperPattern_apply, negUpperPattern_apply]
    rcases lt_trichotomy u v with hlt | heq | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · exact absurd heq huv.1
    · simp [hgt, not_lt_of_gt hgt]

/-- A composite cycle of length `S.card` in the signed directed graph `D(P)` is a vertex subset
`S : Finset ι` together with a permutation `σ : Equiv.Perm S` whose directed arcs all lie in
`D(P)` (i.e. `P x (σ x) ≠ 0` for every `x ∈ S`). -/
def IsCompositeCycle (P : Matrix ι ι SignType) (S : Finset ι) (σ : Equiv.Perm S) : Prop :=
  ∀ x : S, P x.1 (σ x).1 ≠ 0

/-- Definitional characterization of `IsCompositeCycle`. -/
@[simp]
theorem isCompositeCycle_iff {P : Matrix ι ι SignType} {S : Finset ι} {σ : Equiv.Perm S} :
    IsCompositeCycle P S σ ↔ ∀ x : S, P x.1 (σ x).1 ≠ 0 := by
  rfl

/-- Decidability of `IsCompositeCycle P S σ`. -/
instance instDecidableIsCompositeCycle (P : Matrix ι ι SignType) (S : Finset ι)
    (σ : Equiv.Perm S) : Decidable (IsCompositeCycle P S σ) :=
  decidable_of_iff (∀ x : S, P x.1 (σ x).1 ≠ 0) isCompositeCycle_iff.symm

/-- The determinant sign of a composite cycle `(S, σ)` in `D(P)`:
`Equiv.Perm.sign σ * ∏ x : S, P x (σ x)` in `SignType`, matching
`∏_r (-1)^{k_r - 1} ∏_{(i,j) ∈ γ_r} P i j`. -/
noncomputable def compositeCycleSign (P : Matrix ι ι SignType) (S : Finset ι)
    (σ : Equiv.Perm S) : SignType :=
  let _ := Classical.decEq ι
  SignType.sign (Equiv.Perm.sign σ : ℤ) * ∏ x : S, P x.1 (σ x).1

/-- Definitional formula for `compositeCycleSign`. -/
theorem compositeCycleSign_def [DecidableEq ι] (P : Matrix ι ι SignType) (S : Finset ι)
    (σ : Equiv.Perm S) :
    compositeCycleSign P S σ =
      SignType.sign (Equiv.Perm.sign σ : ℤ) * ∏ x : S, P x.1 (σ x).1 := by
  unfold compositeCycleSign
  convert rfl

/-- Every composite cycle `(S, σ)` in `D(P)` has nonzero sign (`1` or `-1`). -/
theorem compositeCycleSign_ne_zero {P : Matrix ι ι SignType} {S : Finset ι} {σ : Equiv.Perm S}
    (h : IsCompositeCycle P S σ) :
    compositeCycleSign P S σ ≠ 0 := by
  classical
  rw [compositeCycleSign_def]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun x _ ↦ h x)
  rw [sign_ne_zero]
  exact Units.ne_zero _

/-- The maximum length of a composite cycle in `D(P)` (returning `0` if `D(P)` has no nonempty
composite cycle). -/
noncomputable def maxCompositeCycleLen [Fintype ι] (P : Matrix ι ι SignType) : ℕ :=
  let _ := Classical.decEq ι
  let _ := Classical.decPred fun S : Finset ι ↦ ∃ σ : Equiv.Perm S, IsCompositeCycle P S σ
  ((Finset.univ : Finset (Finset ι)).filter
    fun S : Finset ι ↦ ∃ σ : Equiv.Perm S, IsCompositeCycle P S σ).sup Finset.card

/-- Every composite cycle in `D(P)` has length at most `maxCompositeCycleLen P`. -/
theorem card_le_maxCompositeCycleLen [Fintype ι] {P : Matrix ι ι SignType} {S : Finset ι}
    {σ : Equiv.Perm S} (h : IsCompositeCycle P S σ) :
    S.card ≤ maxCompositeCycleLen P := by
  unfold maxCompositeCycleLen
  let _ := Classical.decEq ι
  let _ := Classical.decPred fun T : Finset ι ↦ ∃ τ : Equiv.Perm T, IsCompositeCycle P T τ
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ S, ⟨σ, h⟩⟩)

/-- `maxCompositeCycleLen P` is attained by some composite cycle `(S, σ)` in `D(P)`. -/
theorem exists_maxCompositeCycle [Fintype ι] (P : Matrix ι ι SignType) :
    ∃ (S : Finset ι) (σ : Equiv.Perm S),
      IsCompositeCycle P S σ ∧ S.card = maxCompositeCycleLen P := by
  let _ := Classical.decEq ι
  let _ := Classical.decPred fun T : Finset ι ↦ ∃ τ : Equiv.Perm T, IsCompositeCycle P T τ
  let s : Finset (Finset ι) :=
    (Finset.univ : Finset (Finset ι)).filter
      fun T : Finset ι ↦ ∃ τ : Equiv.Perm T, IsCompositeCycle P T τ
  have hs : s.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ ∅, ⟨1, fun x ↦ nomatch x.2⟩⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_mem_eq_sup s hs Finset.card
  obtain ⟨σ, hσ⟩ := (Finset.mem_filter.1 hSmem).2
  refine ⟨S, σ, hσ, ?_⟩
  unfold maxCompositeCycleLen
  exact hSmax.symm

/-- `maxCompositeCycleLen P ≤ k` iff every composite cycle in `D(P)` has length at most `k`. -/
theorem maxCompositeCycleLen_le_iff [Fintype ι] {P : Matrix ι ι SignType} {k : ℕ} :
    maxCompositeCycleLen P ≤ k ↔
      ∀ (S : Finset ι) (σ : Equiv.Perm S), IsCompositeCycle P S σ → S.card ≤ k := by
  constructor
  · intro h S σ hσ
    exact (card_le_maxCompositeCycleLen hσ).trans h
  · intro h
    obtain ⟨S, σ, hσ, hcard⟩ := exists_maxCompositeCycle P
    exact hcard ▸ h S σ hσ

/-- `D(P)` contains only cycles of even length: every composite cycle supported in `P` has even
length (equivalently, every simple directed cycle in `D(P)` has even length). -/
def HasOnlyEvenCycles (P : Matrix ι ι SignType) : Prop :=
  ∀ (S : Finset ι) (σ : Equiv.Perm S), IsCompositeCycle P S σ → Even S.card

/-- Definitional characterization of `HasOnlyEvenCycles`. -/
theorem hasOnlyEvenCycles_iff {P : Matrix ι ι SignType} :
    HasOnlyEvenCycles P ↔
      ∀ (S : Finset ι) (σ : Equiv.Perm S), IsCompositeCycle P S σ → Even S.card := by
  rfl

/-- A composite cycle `(S, σ)` consists only of `2`-cycles if `σ` is a fixed-point-free
involution on `S`. -/
def IsTwoCycleComposite (P : Matrix ι ι SignType) (S : Finset ι) (σ : Equiv.Perm S) : Prop :=
  IsCompositeCycle P S σ ∧ ∀ x : S, σ (σ x) = x ∧ σ x ≠ x

/-- Definitional characterization of `IsTwoCycleComposite`. -/
theorem isTwoCycleComposite_iff {P : Matrix ι ι SignType} {S : Finset ι} {σ : Equiv.Perm S} :
    IsTwoCycleComposite P S σ ↔
      IsCompositeCycle P S σ ∧ ∀ x : S, σ (σ x) = x ∧ σ x ≠ x := by
  rfl

/-- A composite cycle `(S, σ)` consisting only of `2`-cycles with positive undirected edge signs
(`P x (σ x) * P (σ x) x = 1`, equivalently determinant-negative `2`-cycles). -/
def AllTwoCyclesPosEdge (P : Matrix ι ι SignType) (S : Finset ι) (σ : Equiv.Perm S) : Prop :=
  IsTwoCycleComposite P S σ ∧ ∀ x : S, edgeSign P x.1 (σ x).1 = 1

/-- A composite cycle `(S, σ)` consisting only of `2`-cycles with negative undirected edge signs
(`P x (σ x) * P (σ x) x = -1`, equivalently determinant-positive `2`-cycles). -/
def AllTwoCyclesNegEdge (P : Matrix ι ι SignType) (S : Finset ι) (σ : Equiv.Perm S) : Prop :=
  IsTwoCycleComposite P S σ ∧ ∀ x : S, edgeSign P x.1 (σ x).1 = -1

/-- Definitional characterization of `AllTwoCyclesPosEdge`. -/
theorem allTwoCyclesPosEdge_iff {P : Matrix ι ι SignType} {S : Finset ι} {σ : Equiv.Perm S} :
    AllTwoCyclesPosEdge P S σ ↔
      IsTwoCycleComposite P S σ ∧ ∀ x : S, edgeSign P x.1 (σ x).1 = 1 := by
  rfl

/-- Definitional characterization of `AllTwoCyclesNegEdge`. -/
theorem allTwoCyclesNegEdge_iff {P : Matrix ι ι SignType} {S : Finset ι} {σ : Equiv.Perm S} :
    AllTwoCyclesNegEdge P S σ ↔
      IsTwoCycleComposite P S σ ∧ ∀ x : S, edgeSign P x.1 (σ x).1 = -1 := by
  rfl

/-- A simple graph `G` is a cycle graph if it has a Hamiltonian cycle `c` whose edges are all
the edges of `G`. -/
def IsCycleGraph [Fintype ι] (G : SimpleGraph ι) : Prop :=
  ∃ (u : ι) (c : G.Walk u u), c.IsCycle ∧ c.length = Fintype.card ι ∧
    ∀ v w, G.Adj v w ↔ s(v, w) ∈ c.edges

/-- Definitional characterization of `IsCycleGraph`. -/
theorem isCycleGraph_iff [Fintype ι] {G : SimpleGraph ι} :
    IsCycleGraph G ↔
      ∃ (u : ι) (c : G.Walk u u), c.IsCycle ∧ c.length = Fintype.card ι ∧
        ∀ v w, G.Adj v w ↔ s(v, w) ∈ c.edges := by
  rfl

/-- A simple graph `G` has a unique cycle `c` if `c` is a cycle and every cycle in `G` has the
same edge set as `c`. -/
def HasUniqueCycle (G : SimpleGraph ι) {u : ι} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ (v : ι) (c' : G.Walk v v), c'.IsCycle → c'.edgeSet = c.edgeSet

/-- Definitional characterization of `HasUniqueCycle`. -/
theorem hasUniqueCycle_iff {G : SimpleGraph ι} {u : ι} {c : G.Walk u u} :
    HasUniqueCycle G c ↔
      c.IsCycle ∧ ∀ (v : ι) (c' : G.Walk v v), c'.IsCycle → c'.edgeSet = c.edgeSet := by
  rfl

/-- A vertex `v` is a leaf of a finite simple graph `G` if its degree is `1`. -/
def IsLeaf [Fintype ι] (G : SimpleGraph ι) (v : ι) : Prop :=
  let _ := Classical.decRel G.Adj
  G.degree v = 1

/-- Definitional characterization of `IsLeaf`. -/
theorem isLeaf_iff [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (v : ι) :
    IsLeaf G v ↔ G.degree v = 1 := by
  unfold IsLeaf
  convert Iff.rfl

/-- Distance from a vertex `v` to a cycle `c` in `G`: `min {G.dist v w : w ∈ c.support}`. -/
noncomputable def distToCycle (G : SimpleGraph ι) {u : ι} (c : G.Walk u u) (v : ι) : ℕ :=
  let _ := Classical.decEq ι
  (c.support.toFinset.image (G.dist v)).min'
    (Finset.Nonempty.image ⟨u, List.mem_toFinset.2 c.start_mem_support⟩ _)

/-- Characterization of `distToCycle` via `min'`. -/
theorem distToCycle_le_of_mem_support {G : SimpleGraph ι} {u : ι} {c : G.Walk u u}
    {v w : ι} (hw : w ∈ c.support) :
    distToCycle G c v ≤ G.dist v w := by
  classical
  unfold distToCycle
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hw))

/-- `distToCycle G c v` is attained at some vertex `w ∈ c.support`. -/
theorem exists_mem_support_dist_eq_distToCycle (G : SimpleGraph ι) {u : ι} (c : G.Walk u u)
    (v : ι) :
    ∃ w ∈ c.support, G.dist v w = distToCycle G c v := by
  classical
  unfold distToCycle
  have hmem := Finset.min'_mem (c.support.toFinset.image (G.dist v))
    (Finset.Nonempty.image ⟨u, List.mem_toFinset.2 c.start_mem_support⟩ _)
  obtain ⟨w, hw, heq⟩ := Finset.mem_image.1 hmem
  exact ⟨w, List.mem_toFinset.1 hw, heq⟩

/-- A vertex `v` lies on some cycle of `G`. -/
def OnCycle (G : SimpleGraph ι) (v : ι) : Prop :=
  ∃ (u : ι) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support

/-- Definitional characterization of `OnCycle`. -/
theorem onCycle_iff {G : SimpleGraph ι} {v : ι} :
    OnCycle G v ↔ ∃ (u : ι) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support := by
  rfl

/-- Two distinct cycles `c₁, c₂` in `G` are path-adjacent if there is a simple path between a
vertex of `c₁` and a vertex of `c₂` whose internal vertices lie on no cycle of `G`. -/
def ArePathAdjacent (G : SimpleGraph ι) {u₁ u₂ : ι} (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂) :
    Prop :=
  c₁.IsCycle ∧ c₂.IsCycle ∧ c₁.edgeSet ≠ c₂.edgeSet ∧
    ∃ (u w : ι), u ∈ c₁.support ∧ w ∈ c₂.support ∧
      ∃ p : G.Walk u w, p.IsPath ∧ ∀ v ∈ p.support.tail.dropLast, ¬ OnCycle G v

/-- Definitional characterization of `ArePathAdjacent`. -/
theorem arePathAdjacent_iff {G : SimpleGraph ι} {u₁ u₂ : ι} {c₁ : G.Walk u₁ u₁}
    {c₂ : G.Walk u₂ u₂} :
    ArePathAdjacent G c₁ c₂ ↔
      c₁.IsCycle ∧ c₂.IsCycle ∧ c₁.edgeSet ≠ c₂.edgeSet ∧
        ∃ (u w : ι), u ∈ c₁.support ∧ w ∈ c₂.support ∧
          ∃ p : G.Walk u w, p.IsPath ∧ ∀ v ∈ p.support.tail.dropLast, ¬ OnCycle G v := by
  rfl

/-- Distance between two cycles `c₁, c₂` in `G`: `min {distToCycle G c₂ v : v ∈ c₁.support}`. -/
noncomputable def distBetweenCycles (G : SimpleGraph ι) {u₁ u₂ : ι}
    (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂) : ℕ :=
  let _ := Classical.decEq ι
  (c₁.support.toFinset.image (distToCycle G c₂)).min'
    (Finset.Nonempty.image ⟨u₁, List.mem_toFinset.2 c₁.start_mem_support⟩ _)

/-- `distBetweenCycles G c₁ c₂ ≤ G.dist v w` for any `v ∈ c₁.support` and `w ∈ c₂.support`. -/
theorem distBetweenCycles_le_dist {G : SimpleGraph ι} {u₁ u₂ : ι} {c₁ : G.Walk u₁ u₁}
    {c₂ : G.Walk u₂ u₂} {v w : ι} (hv : v ∈ c₁.support) (hw : w ∈ c₂.support) :
    distBetweenCycles G c₁ c₂ ≤ G.dist v w := by
  classical
  unfold distBetweenCycles
  exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hv))).trans
    (distToCycle_le_of_mem_support hw)

/-- `distBetweenCycles G c₁ c₂` is attained by a pair of vertices `v ∈ c₁.support`,
`w ∈ c₂.support`. -/
theorem exists_dist_eq_distBetweenCycles (G : SimpleGraph ι) {u₁ u₂ : ι}
    (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂) :
    ∃ v ∈ c₁.support, ∃ w ∈ c₂.support, G.dist v w = distBetweenCycles G c₁ c₂ := by
  classical
  unfold distBetweenCycles
  have hmem := Finset.min'_mem (c₁.support.toFinset.image (distToCycle G c₂))
    (Finset.Nonempty.image ⟨u₁, List.mem_toFinset.2 c₁.start_mem_support⟩ _)
  obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.1 hmem
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_support_dist_eq_distToCycle G c₂ v
  exact ⟨v, List.mem_toFinset.1 hv, w, hw, hw_eq.trans hv_eq⟩

/-! ### 2. Maximal Signed Paths on Tridiagonal Patterns and Cycles -/

/-- Edge sign of edge `{i, i + 1}` in an `n × n` tridiagonal sign pattern. -/
def tridiagEdgeSign {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType) (i : Fin (n - 1)) : SignType :=
  edgeSign P ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- Definitional formula for `tridiagEdgeSign`. -/
theorem tridiagEdgeSign_def {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType) (i : Fin (n - 1)) :
    tridiagEdgeSign P i = edgeSign P ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- Predicate that `[a, b]` (`0 ≤ a ≤ b < n - 1`) is a maximal monochromatic signed path of edge
indices in an `n × n` tridiagonal sign pattern `P`. -/
def IsTridiagMaxSignedPath {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType) (a b : ℕ) : Prop :=
  ∃ (hab : a ≤ b) (hb : b < n - 1),
    (∀ (k : ℕ) (hk : k < n - 1), a ≤ k → k ≤ b →
      tridiagEdgeSign P ⟨k, hk⟩ = tridiagEdgeSign P ⟨b, hb⟩) ∧
    (∀ ha : 0 < a, tridiagEdgeSign P ⟨a - 1, by omega⟩ ≠ tridiagEdgeSign P ⟨b, hb⟩) ∧
    (∀ hb' : b + 1 < n - 1, tridiagEdgeSign P ⟨b + 1, hb'⟩ ≠ tridiagEdgeSign P ⟨b, hb⟩)

/-- Definitional characterization of `IsTridiagMaxSignedPath`. -/
theorem isTridiagMaxSignedPath_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) SignType} {a b : ℕ} :
    IsTridiagMaxSignedPath P a b ↔
      ∃ (hab : a ≤ b) (hb : b < n - 1),
        (∀ (k : ℕ) (hk : k < n - 1), a ≤ k → k ≤ b →
          tridiagEdgeSign P ⟨k, hk⟩ = tridiagEdgeSign P ⟨b, hb⟩) ∧
        (∀ ha : 0 < a, tridiagEdgeSign P ⟨a - 1, by omega⟩ ≠ tridiagEdgeSign P ⟨b, hb⟩) ∧
        (∀ hb' : b + 1 < n - 1, tridiagEdgeSign P ⟨b + 1, hb'⟩ ≠ tridiagEdgeSign P ⟨b, hb⟩) := by
  rfl

/-- Number of maximal signed paths of odd length (`Odd (b - a + 1)`) in an `n × n` tridiagonal
sign pattern `P`. -/
noncomputable def tridiagOddMaxPathCount {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType) : ℕ :=
  let _ := Classical.decPred fun p : Fin (n - 1) × Fin (n - 1) ↦
    IsTridiagMaxSignedPath P p.1.1 p.2.1 ∧ Odd (p.2.1 - p.1.1 + 1)
  ((Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).filter
    fun p ↦ IsTridiagMaxSignedPath P p.1.1 p.2.1 ∧ Odd (p.2.1 - p.1.1 + 1)).card

/-- Definitional formula for `tridiagOddMaxPathCount`. -/
theorem tridiagOddMaxPathCount_def {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType)
    [DecidablePred fun p : Fin (n - 1) × Fin (n - 1) ↦
      IsTridiagMaxSignedPath P p.1.1 p.2.1 ∧ Odd (p.2.1 - p.1.1 + 1)] :
    tridiagOddMaxPathCount P =
      ((Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).filter
        fun p ↦ IsTridiagMaxSignedPath P p.1.1 p.2.1 ∧ Odd (p.2.1 - p.1.1 + 1)).card := by
  unfold tridiagOddMaxPathCount
  convert rfl

/-- Number of negative edges along a cycle walk `c` in `underlyingGraph P`. -/
def cycleNegEdgeCount (P : Matrix ι ι SignType) {u : ι} (c : (underlyingGraph P).Walk u u) : ℕ :=
  (c.darts.filter fun d ↦ decide (edgeSign P d.fst d.snd = -1)).length

/-- Definitional formula for `cycleNegEdgeCount`. -/
theorem cycleNegEdgeCount_def (P : Matrix ι ι SignType) {u : ι}
    (c : (underlyingGraph P).Walk u u) :
    cycleNegEdgeCount P c =
      (c.darts.filter fun d ↦ decide (edgeSign P d.fst d.snd = -1)).length := by
  rfl

/-- Every edge along a cycle walk `c` in `underlyingGraph P` is negatively signed. -/
def CycleAllNegEdges (P : Matrix ι ι SignType) {u : ι}
    (c : (underlyingGraph P).Walk u u) : Prop :=
  ∀ d ∈ c.darts, edgeSign P d.fst d.snd = -1

/-- Definitional characterization of `CycleAllNegEdges`. -/
theorem cycleAllNegEdges_iff {P : Matrix ι ι SignType} {u : ι}
    {c : (underlyingGraph P).Walk u u} :
    CycleAllNegEdges P c ↔ ∀ d ∈ c.darts, edgeSign P d.fst d.snd = -1 := by
  rfl

/-- The sign of the `i`-th edge (mod `c.length`) along a cycle walk `c` of length `k > 0`. -/
def cycleEdgeSignAt (P : Matrix ι ι SignType) {u : ι} (c : (underlyingGraph P).Walk u u)
    (hc : 0 < c.length) (i : ℕ) : SignType :=
  let d := c.darts[i % c.length]'(by rw [SimpleGraph.Walk.length_darts]; exact Nat.mod_lt _ hc)
  edgeSign P d.fst d.snd

/-- Definitional formula for `cycleEdgeSignAt`. -/
theorem cycleEdgeSignAt_def (P : Matrix ι ι SignType) {u : ι}
    (c : (underlyingGraph P).Walk u u) (hc : 0 < c.length) (i : ℕ) :
    cycleEdgeSignAt P c hc i =
      let d := c.darts[i % c.length]'(by rw [SimpleGraph.Walk.length_darts]; exact Nat.mod_lt _ hc)
      edgeSign P d.fst d.snd := by
  rfl

/-- A cycle `c` in `underlyingGraph P` contains a maximal signed path of odd length if there is
a contiguous cyclic run of `L` (`1 ≤ L < c.length`, `Odd L`) edges of identical sign bounded on
both sides by edges of the opposite sign. -/
def CycleHasOddMaxSignedPath (P : Matrix ι ι SignType) {u : ι}
    (c : (underlyingGraph P).Walk u u) : Prop :=
  ∃ hc : 0 < c.length, ∃ (i L : ℕ) (s : SignType),
    1 ≤ L ∧ L < c.length ∧ Odd L ∧
    (∀ j < L, cycleEdgeSignAt P c hc (i + j) = s) ∧
    cycleEdgeSignAt P c hc (i + c.length - 1) ≠ s ∧
    cycleEdgeSignAt P c hc (i + L) ≠ s

/-- Definitional characterization of `CycleHasOddMaxSignedPath`. -/
theorem cycleHasOddMaxSignedPath_iff {P : Matrix ι ι SignType} {u : ι}
    {c : (underlyingGraph P).Walk u u} :
    CycleHasOddMaxSignedPath P c ↔
      ∃ hc : 0 < c.length, ∃ (i L : ℕ) (s : SignType),
        1 ≤ L ∧ L < c.length ∧ Odd L ∧
        (∀ j < L, cycleEdgeSignAt P c hc (i + j) = s) ∧
        cycleEdgeSignAt P c hc (i + c.length - 1) ≠ s ∧
        cycleEdgeSignAt P c hc (i + L) ≠ s := by
  rfl

end GraphsAndCycles

/-! ### 3. Forbidden Tridiagonal Subpatterns `P₄, P₆, P₆', P₈'` -/

section ForbiddenPatterns

/-- Construct a `0`-diagonal tridiagonal sign pattern from its upper-diagonal and lower-diagonal
entries. -/
def mkTridiagPattern {n : ℕ} (up lo : Fin (n - 1) → SignType) :
    Matrix (Fin n) (Fin n) SignType :=
  Matrix.of fun i j ↦
    if h1 : (i : ℕ) + 1 = j then up ⟨i.1, by omega⟩
    else if h2 : (j : ℕ) + 1 = i then lo ⟨j.1, by omega⟩
    else 0

/-- Entrywise evaluation of `mkTridiagPattern`. -/
theorem mkTridiagPattern_apply {n : ℕ} (up lo : Fin (n - 1) → SignType) (i j : Fin n) :
    mkTridiagPattern up lo i j =
      if h1 : (i : ℕ) + 1 = j then up ⟨i.1, by omega⟩
      else if h2 : (j : ℕ) + 1 = i then lo ⟨j.1, by omega⟩
      else 0 := by
  rfl

/-- `mkTridiagPattern up lo` always has zero diagonal. -/
theorem hasZeroDiag_mkTridiagPattern {n : ℕ} (up lo : Fin (n - 1) → SignType) :
    HasZeroDiag (mkTridiagPattern up lo) := by
  rw [hasZeroDiag_iff]
  intro i
  simp [mkTridiagPattern_apply]

/-- `mkTridiagPattern up lo` is always tridiagonal. -/
theorem isTridiagonal_mkTridiagPattern {n : ℕ} (up lo : Fin (n - 1) → SignType) :
    (mkTridiagPattern up lo).IsTridiagonal := by
  intro i j hij
  rw [mkTridiagPattern_apply]
  have h1 : ¬ ((i : ℕ) + 1 = j) := by omega
  have h2 : ¬ ((j : ℕ) + 1 = i) := by omega
  simp [h1, h2]

/-- The `4 × 4` forbidden tridiagonal sign pattern `P₄` (edge signs `+, -, +`). -/
def patternP4 : Matrix (Fin 4) (Fin 4) SignType :=
  mkTridiagPattern ![1, -1, 1] ![1, 1, 1]

/-- The edge-sign negation `(P₄)_-` (edge signs `-, +, -`). -/
def patternP4Neg : Matrix (Fin 4) (Fin 4) SignType :=
  negUpperPattern patternP4

/-- The `6 × 6` tridiagonal sign pattern `P₆` (edge signs `+, +, -, +, +`). -/
def patternP6 : Matrix (Fin 6) (Fin 6) SignType :=
  mkTridiagPattern ![1, 1, -1, 1, 1] ![1, 1, 1, 1, 1]

/-- The edge-sign negation `(P₆)_-` (edge signs `-, -, +, -, -`). -/
def patternP6Neg : Matrix (Fin 6) (Fin 6) SignType :=
  negUpperPattern patternP6

/-- The `6 × 6` forbidden tridiagonal sign pattern `P₆'` (edge signs `+, -, -, -, +`). -/
def patternP6Prime : Matrix (Fin 6) (Fin 6) SignType :=
  mkTridiagPattern ![1, -1, -1, -1, 1] ![1, 1, 1, 1, 1]

/-- The edge-sign negation `(P₆')_-` (edge signs `-, +, +, +, -`). -/
def patternP6PrimeNeg : Matrix (Fin 6) (Fin 6) SignType :=
  negUpperPattern patternP6Prime

/-- The `8 × 8` tridiagonal sign pattern `P₈'` (edge signs `+, +, -, -, -, +, +`). -/
def patternP8Prime : Matrix (Fin 8) (Fin 8) SignType :=
  mkTridiagPattern ![1, 1, -1, -1, -1, 1, 1] ![1, 1, 1, 1, 1, 1, 1]

/-- The edge-sign negation `(P₈')_-` (edge signs `-, -, +, +, +, -, -`). -/
def patternP8PrimeNeg : Matrix (Fin 8) (Fin 8) SignType :=
  negUpperPattern patternP8Prime

/-- Definitional formula for `patternP4`. -/
theorem patternP4_def : patternP4 = mkTridiagPattern ![1, -1, 1] ![1, 1, 1] := by rfl

/-- Definitional formula for `patternP4Neg`. -/
theorem patternP4Neg_def : patternP4Neg = negUpperPattern patternP4 := by rfl

/-- Definitional formula for `patternP6`. -/
theorem patternP6_def : patternP6 = mkTridiagPattern ![1, 1, -1, 1, 1] ![1, 1, 1, 1, 1] := by rfl

/-- Definitional formula for `patternP6Neg`. -/
theorem patternP6Neg_def : patternP6Neg = negUpperPattern patternP6 := by rfl

/-- Definitional formula for `patternP6Prime`. -/
theorem patternP6Prime_def :
    patternP6Prime = mkTridiagPattern ![1, -1, -1, -1, 1] ![1, 1, 1, 1, 1] := by rfl

/-- Definitional formula for `patternP6PrimeNeg`. -/
theorem patternP6PrimeNeg_def : patternP6PrimeNeg = negUpperPattern patternP6Prime := by rfl

/-- Definitional formula for `patternP8Prime`. -/
theorem patternP8Prime_def :
    patternP8Prime = mkTridiagPattern ![1, 1, -1, -1, -1, 1, 1] ![1, 1, 1, 1, 1, 1, 1] := by rfl

/-- Definitional formula for `patternP8PrimeNeg`. -/
theorem patternP8PrimeNeg_def : patternP8PrimeNeg = negUpperPattern patternP8Prime := by rfl

/-- A `k × k` matrix `Q` is a submatrix of an `n × n` matrix `P` if `Q = P.submatrix r c` for
strictly increasing row and column index selections `r, c : Fin k → Fin n`. -/
def IsSubmatrix {k n : ℕ} (Q : Matrix (Fin k) (Fin k) SignType)
    (P : Matrix (Fin n) (Fin n) SignType) : Prop :=
  ∃ r c : Fin k → Fin n, StrictMono r ∧ StrictMono c ∧ P.submatrix r c = Q

/-- Definitional characterization of `IsSubmatrix`. -/
theorem isSubmatrix_iff {k n : ℕ} {Q : Matrix (Fin k) (Fin k) SignType}
    {P : Matrix (Fin n) (Fin n) SignType} :
    IsSubmatrix Q P ↔
      ∃ r c : Fin k → Fin n, StrictMono r ∧ StrictMono c ∧ P.submatrix r c = Q := by
  rfl

end ForbiddenPatterns

end Papers.arxiv_2508_21509
