module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Setoid.Partition

/-!
# Core Definitions for Coloring Graphs as Complete Graph Invariants

This module defines the paper-specific notions from Shamil Asgarli, Sara Krehbiel, and Howard W.
Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`), built directly on
canonical `Mathlib` and `PaperLib` graph, coloring, recoloring-graph, and hypercube carriers:

- **Link colorings**: `compColorImage`, `IsLinkColoring`.
- **Component-wise symmetric group action and partitions**: `componentPermAct`,
  `AreEquivalentColorings`, `compColorClass`, `compPartition`, `compIntPartition`.
- **Algorithm 1 (Reconstruction and Link Vertex Identification)**: `NeighborClique`,
  `isCliqueNeighborhood`, `step1Set`, `alg1N`, `step2Set`, `IsSpanningSquare`,
  `inducedSquareCount`, `reconstructedGraphAt`, `alg1M`, `alg1MMax`, `step3Set`,
  `ValidColorSelection`, `IsDisjointSelectionFamily`, `alg1FComp`, `alg1FAt`, `alg1F`, `step6Set`,
  `Alg1SucceedsAt`, `IsAbstractLinkVertex`.
- **Algorithm 2 (Partition Extraction)**: `IsHypercubeExtension`, `IsConsistentHypercubeAntipode`,
  `IsValidAlg2Partition`, `extractPartition`.
- **Labeled Link Graphs**: `partColor`, `linkOrbit`, `linkGraph`, `HasLLGEdgeLabel`,
  `HasLLGPrimeEdgeLabel`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section LinkColorings

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- The finite set of colors used by a proper `k`-coloring `α` on the vertices of connected
component `c` of `G`. -/
noncomputable def compColorImage (α : G.Coloring (Fin k))
    (c : G.ConnectedComponent) : Finset (Fin k) :=
  (Set.toFinite {a : Fin k | ∃ v ∈ c, α v = a}).toFinset

theorem compColorImage_def (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    compColorImage α c = (Set.toFinite {a : Fin k | ∃ v ∈ c, α v = a}).toFinset := by
  rfl

@[simp]
theorem mem_compColorImage {α : G.Coloring (Fin k)} {c : G.ConnectedComponent} {a : Fin k} :
    a ∈ compColorImage α c ↔ ∃ v ∈ c, α v = a := by
  rw [compColorImage_def, Set.Finite.mem_toFinset]
  rfl

/-- A proper `k`-coloring of `G` restricts to a proper coloring of `c.toSimpleGraph` using the
colors in `compColorImage α c`. -/
theorem chromaticNumber_component_le_card_compColorImage (α : G.Coloring (Fin k))
    (c : G.ConnectedComponent) :
    c.toSimpleGraph.chromaticNumber ≤ ((compColorImage α c).card : ℕ∞) := by
  let col : c.toSimpleGraph.Coloring (compColorImage α c) :=
    Coloring.mk (fun v ↦ ⟨α v.1, mem_compColorImage.mpr ⟨v.1, v.2, rfl⟩⟩) fun hadj h ↦
      α.valid hadj (congrArg Subtype.val h)
  rw [← Fintype.card_coe (compColorImage α c)]
  exact col.colorable.chromaticNumber_le

/-- A proper `k`-coloring `α` of `G` is a link `k`-coloring if on every connected component `c`,
the image of `c` under `α` has cardinality equal to `χ(c)`. -/
def IsLinkColoring (α : G.Coloring (Fin k)) : Prop :=
  ∀ c : G.ConnectedComponent,
    ((compColorImage α c).card : ℕ∞) = c.toSimpleGraph.chromaticNumber

theorem isLinkColoring_def (α : G.Coloring (Fin k)) :
    IsLinkColoring α =
      ∀ c : G.ConnectedComponent,
        ((compColorImage α c).card : ℕ∞) = c.toSimpleGraph.chromaticNumber := by
  rfl

theorem isLinkColoring_iff {α : G.Coloring (Fin k)} :
    IsLinkColoring α ↔
      ∀ c : G.ConnectedComponent,
        ((compColorImage α c).card : ℕ∞) = c.toSimpleGraph.chromaticNumber := Iff.rfl

/-- Transferring a coloring along a graph isomorphism and a color permutation preserves
`compColorImage` up to image under the permutation. -/
theorem compColorImage_recoloringGraphIso (e : G ≃g H) (eα : Fin k ≃ Fin k)
    (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    compColorImage (recoloringGraphIso e eα α) (c.map e.toHom) =
      (compColorImage α c).image eα := by
  classical
  ext b
  simp only [mem_compColorImage, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨α (e.symm w), ⟨e.symm w, ?_, rfl⟩, rfl⟩
    change H.connectedComponentMk w = c.map ↑e at hw
    change G.connectedComponentMk (e.symm w) = c
    exact ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hw
  · rintro ⟨a, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨e v, ?_, ?_⟩
    · change H.connectedComponentMk (e v) = c.map e.toHom
      have hmk : G.connectedComponentMk v = c := hv
      rw [← hmk, ConnectedComponent.map_mk]
      rfl
    · simp [recoloringGraphIso_apply]

end LinkColorings

section ComponentActionAndPartitions

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Component-wise action of `S_k^d` (`G.ConnectedComponent → Perm (Fin k)`) on `k`-colorings
of `G`, permuting colors independently on each connected component. -/
def componentPermAct (σ : G.ConnectedComponent → Equiv.Perm (Fin k))
    (α : G.Coloring (Fin k)) : G.Coloring (Fin k) :=
  Coloring.mk (fun v ↦ σ (G.connectedComponentMk v) (α v)) fun {u v} hadj h ↦ by
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable hadj)
    rw [hcomp] at h
    exact α.valid hadj ((σ (G.connectedComponentMk v)).injective h)

theorem componentPermAct_def (σ : G.ConnectedComponent → Equiv.Perm (Fin k))
    (α : G.Coloring (Fin k)) :
    componentPermAct σ α =
      Coloring.mk (fun v ↦ σ (G.connectedComponentMk v) (α v)) fun {u v} hadj h ↦ by
        have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
          ConnectedComponent.sound (Adj.reachable hadj)
        rw [hcomp] at h
        exact α.valid hadj ((σ (G.connectedComponentMk v)).injective h) := by
  rfl

@[simp]
theorem componentPermAct_apply (σ : G.ConnectedComponent → Equiv.Perm (Fin k))
    (α : G.Coloring (Fin k)) (v : V) :
    componentPermAct σ α v = σ (G.connectedComponentMk v) (α v) := by
  rfl

@[simp]
theorem componentPermAct_one (α : G.Coloring (Fin k)) :
    componentPermAct (1 : G.ConnectedComponent → Equiv.Perm (Fin k)) α = α := by
  ext v
  rfl

theorem componentPermAct_mul (σ τ : G.ConnectedComponent → Equiv.Perm (Fin k))
    (α : G.Coloring (Fin k)) :
    componentPermAct (σ * τ) α = componentPermAct σ (componentPermAct τ α) := by
  ext v
  rfl

/-- Scoped multiplicative group action of `G.ConnectedComponent → Equiv.Perm (Fin k)` on
`G.Coloring (Fin k)`. -/
scoped instance instMulActionComponentPerm :
    MulAction (G.ConnectedComponent → Equiv.Perm (Fin k)) (G.Coloring (Fin k)) where
  smul := componentPermAct
  one_smul := componentPermAct_one
  mul_smul := componentPermAct_mul

@[simp]
theorem compColorImage_componentPermAct (σ : G.ConnectedComponent → Equiv.Perm (Fin k))
    (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    compColorImage (componentPermAct σ α) c = (compColorImage α c).image (σ c) := by
  ext b
  simp only [mem_compColorImage, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨α v, ⟨v, hv, rfl⟩, ?_⟩
    have hmk : G.connectedComponentMk v = c := hv
    simp [hmk]
  · rintro ⟨a, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    have hmk : G.connectedComponentMk v = c := hv
    simp [hmk]

@[simp]
theorem isLinkColoring_componentPermAct (σ : G.ConnectedComponent → Equiv.Perm (Fin k))
    (α : G.Coloring (Fin k)) :
    IsLinkColoring (componentPermAct σ α) ↔ IsLinkColoring α := by
  simp only [isLinkColoring_iff, compColorImage_componentPermAct]
  refine forall_congr' fun c ↦ ?_
  rw [Finset.card_image_of_injective _ (σ c).injective]

/-- Two `k`-colorings of `G` are equivalent if they lie in the same `S_k^d`-orbit under
`componentPermAct`. -/
def AreEquivalentColorings (α β : G.Coloring (Fin k)) : Prop :=
  ∃ σ : G.ConnectedComponent → Equiv.Perm (Fin k), componentPermAct σ α = β

theorem areEquivalentColorings_def (α β : G.Coloring (Fin k)) :
    AreEquivalentColorings α β =
      ∃ σ : G.ConnectedComponent → Equiv.Perm (Fin k), componentPermAct σ α = β := by
  rfl

@[simp]
theorem areEquivalentColorings_iff {α β : G.Coloring (Fin k)} :
    AreEquivalentColorings α β ↔
      ∃ σ : G.ConnectedComponent → Equiv.Perm (Fin k), componentPermAct σ α = β := Iff.rfl

theorem areEquivalentColorings_refl (α : G.Coloring (Fin k)) :
    AreEquivalentColorings α α :=
  ⟨1, componentPermAct_one α⟩

theorem areEquivalentColorings_symm {α β : G.Coloring (Fin k)}
    (h : AreEquivalentColorings α β) : AreEquivalentColorings β α := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ⁻¹, by simp [← componentPermAct_mul]⟩

theorem areEquivalentColorings_trans {α β γ : G.Coloring (Fin k)}
    (h₁ : AreEquivalentColorings α β) (h₂ : AreEquivalentColorings β γ) :
    AreEquivalentColorings α γ := by
  rcases h₁ with ⟨σ₁, rfl⟩
  rcases h₂ with ⟨σ₂, rfl⟩
  exact ⟨σ₂ * σ₁, componentPermAct_mul σ₂ σ₁ α⟩

theorem AreEquivalentColorings.isLinkColoring_iff {α β : G.Coloring (Fin k)}
    (h : AreEquivalentColorings α β) :
    IsLinkColoring α ↔ IsLinkColoring β := by
  rcases h with ⟨σ, rfl⟩
  exact (isLinkColoring_componentPermAct σ α).symm

/-- The color class of color `a` restricted to connected component `c` under `α`. -/
def compColorClass (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) (a : Fin k) :
    Set V :=
  {v : V | v ∈ c ∧ α v = a}

theorem compColorClass_def (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) (a : Fin k) :
    compColorClass α c a = {v : V | v ∈ c ∧ α v = a} := by
  rfl

@[simp]
theorem mem_compColorClass {α : G.Coloring (Fin k)} {c : G.ConnectedComponent}
    {a : Fin k} {v : V} :
    v ∈ compColorClass α c a ↔ v ∈ c ∧ α v = a := Iff.rfl

/-- The component-wise color partition induced by `α` on connected component `c`, discarding
empty color classes. -/
def compPartition (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) : Set (Set V) :=
  {S : Set V | ∃ a ∈ compColorImage α c, S = compColorClass α c a}

theorem compPartition_def (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    compPartition α c = {S : Set V | ∃ a ∈ compColorImage α c, S = compColorClass α c a} := by
  rfl

@[simp]
theorem mem_compPartition {α : G.Coloring (Fin k)} {c : G.ConnectedComponent} {S : Set V} :
    S ∈ compPartition α c ↔ ∃ a ∈ compColorImage α c, S = compColorClass α c a := Iff.rfl

/-- Component-wise partition equivalence: `compPartition (componentPermAct σ α) = compPartition α`.
-/
@[simp]
theorem compPartition_componentPermAct (σ : G.ConnectedComponent → Equiv.Perm (Fin k))
    (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    compPartition (componentPermAct σ α) c = compPartition α c := by
  ext S
  simp only [mem_compPartition, compColorImage_componentPermAct, Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, Set.ext fun v ↦ ?_⟩
    simp only [mem_compColorClass, componentPermAct_apply]
    refine and_congr_right fun hv ↦ ?_
    have hmk : G.connectedComponentMk v = c := hv
    rw [hmk, (σ c).apply_eq_iff_eq]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨σ c a, ⟨a, ha, rfl⟩, Set.ext fun v ↦ ?_⟩
    simp only [mem_compColorClass, componentPermAct_apply]
    refine and_congr_right fun hv ↦ ?_
    have hmk : G.connectedComponentMk v = c := hv
    rw [hmk, (σ c).apply_eq_iff_eq]

/-- The component-wise integer partition multiset `λ(α)_c` recording the cardinalities of the
nonempty color classes of `α` inside component `c`. -/
noncomputable def compIntPartition (α : G.Coloring (Fin k))
    (c : G.ConnectedComponent) : Multiset ℕ :=
  (compColorImage α c).val.map fun a ↦ (compColorClass α c a).ncard

theorem compIntPartition_def (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    compIntPartition α c =
      (compColorImage α c).val.map fun a ↦ (compColorClass α c a).ncard := by
  rfl

end ComponentActionAndPartitions

section Algorithm1

variable {U : Type*}

/-- The type of cliques (connected components of the neighborhood subgraph) around `α` in `C`. -/
abbrev NeighborClique (C : SimpleGraph U) (α : U) : Type _ :=
  (C.induce (C.neighborSet α)).ConnectedComponent

/-- Step 1 condition of Algorithm 1: the neighborhood subgraph of `α` in `C` is a disjoint union
of cliques (every connected component of `C[N(α)]` is a clique). -/
def isCliqueNeighborhood (C : SimpleGraph U) (α : U) : Prop :=
  ∀ c : NeighborClique C α, (C.induce (C.neighborSet α)).IsClique c.supp

theorem isCliqueNeighborhood_def (C : SimpleGraph U) (α : U) :
    isCliqueNeighborhood C α =
      ∀ c : NeighborClique C α, (C.induce (C.neighborSet α)).IsClique c.supp := by
  rfl

@[simp]
theorem isCliqueNeighborhood_iff {C : SimpleGraph U} {α : U} :
    isCliqueNeighborhood C α ↔
      ∀ c : NeighborClique C α, (C.induce (C.neighborSet α)).IsClique c.supp := Iff.rfl

/-- Set of vertices surviving Step 1 of Algorithm 1. -/
def step1Set (C : SimpleGraph U) : Set U :=
  {α : U | isCliqueNeighborhood C α}

theorem step1Set_def (C : SimpleGraph U) :
    step1Set C = {α : U | isCliqueNeighborhood C α} := by
  rfl

@[simp]
theorem mem_step1Set {C : SimpleGraph U} {α : U} :
    α ∈ step1Set C ↔ isCliqueNeighborhood C α := Iff.rfl

/-- Step 2 maximum `n` in Algorithm 1: maximum number of neighborhood cliques over vertices in
`step1Set C`. -/
noncomputable def alg1N (C : SimpleGraph U) : ℕ :=
  sSup ((fun α ↦ Nat.card (NeighborClique C α)) '' step1Set C)

theorem alg1N_def (C : SimpleGraph U) :
    alg1N C = sSup ((fun α ↦ Nat.card (NeighborClique C α)) '' step1Set C) := by
  rfl

/-- Set of vertices surviving Step 2 of Algorithm 1. -/
def step2Set (C : SimpleGraph U) : Set U :=
  {α ∈ step1Set C | Nat.card (NeighborClique C α) = alg1N C}

theorem step2Set_def (C : SimpleGraph U) :
    step2Set C = {α ∈ step1Set C | Nat.card (NeighborClique C α) = alg1N C} := by
  rfl

@[simp]
theorem mem_step2Set {C : SimpleGraph U} {α : U} :
    α ∈ step2Set C ↔ isCliqueNeighborhood C α ∧ Nat.card (NeighborClique C α) = alg1N C :=
  Iff.rfl

/-- A vertex `x` completes an induced square `(α, u, x, v)` spanning two neighbors `u, v` in
distinct cliques around `α` when `x ≠ α`, `¬ C.Adj α x`, `C.Adj u x`, and `C.Adj v x`. -/
def IsSpanningSquare (C : SimpleGraph U) (α u v x : U) : Prop :=
  x ≠ α ∧ ¬ C.Adj α x ∧ C.Adj u x ∧ C.Adj v x

theorem isSpanningSquare_def (C : SimpleGraph U) (α u v x : U) :
    IsSpanningSquare C α u v x = (x ≠ α ∧ ¬ C.Adj α x ∧ C.Adj u x ∧ C.Adj v x) := by
  rfl

@[simp]
theorem isSpanningSquare_iff {C : SimpleGraph U} {α u v x : U} :
    IsSpanningSquare C α u v x ↔ x ≠ α ∧ ¬ C.Adj α x ∧ C.Adj u x ∧ C.Adj v x := Iff.rfl

theorem isSpanningSquare_symm {C : SimpleGraph U} {α u v x : U} :
    IsSpanningSquare C α u v x ↔ IsSpanningSquare C α v u x := by
  simp [and_comm]

/-- The number of induced squares spanning neighborhood cliques `i` and `j` around `α`. -/
noncomputable def inducedSquareCount (C : SimpleGraph U) (α : U)
    (i j : NeighborClique C α) : ℕ :=
  Nat.card {p : (↥i × ↥j) × U // IsSpanningSquare C α p.1.1.1.1 p.1.2.1.1 p.2}

theorem inducedSquareCount_def (C : SimpleGraph U) (α : U) (i j : NeighborClique C α) :
    inducedSquareCount C α i j =
      Nat.card {p : (↥i × ↥j) × U // IsSpanningSquare C α p.1.1.1.1 p.1.2.1.1 p.2} := by
  rfl

theorem inducedSquareCount_symm (C : SimpleGraph U) (α : U) (i j : NeighborClique C α) :
    inducedSquareCount C α i j = inducedSquareCount C α j i := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨((u, v), x), h⟩ ↦ ⟨((v, u), x), isSpanningSquare_symm.mp h⟩
      invFun := fun ⟨((v, u), x), h⟩ ↦ ⟨((u, v), x), isSpanningSquare_symm.mp h⟩
      left_inv := fun ⟨((u, v), x), _⟩ ↦ rfl
      right_inv := fun ⟨((v, u), x), _⟩ ↦ rfl }

/-- The candidate base graph `M_α` constructed in Step 4 of Algorithm 1 on the neighborhood
cliques of `α`, where distinct cliques `i` and `j` are adjacent iff they span strictly fewer
than `|i| * |j|` squares. -/
noncomputable def reconstructedGraphAt (C : SimpleGraph U) (α : U) :
    SimpleGraph (NeighborClique C α) where
  Adj i j := i ≠ j ∧ inducedSquareCount C α i j < Nat.card ↥i * Nat.card ↥j
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rw [inducedSquareCount_symm, mul_comm]
    exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem reconstructedGraphAt_adj {C : SimpleGraph U} {α : U} {i j : NeighborClique C α} :
    (reconstructedGraphAt C α).Adj i j ↔
      i ≠ j ∧ inducedSquareCount C α i j < Nat.card ↥i * Nat.card ↥j := Iff.rfl

/-- Number of edges `m_α` of `reconstructedGraphAt C α` in Step 3 of Algorithm 1. -/
noncomputable def alg1M (C : SimpleGraph U) (α : U) : ℕ :=
  Nat.card (reconstructedGraphAt C α).edgeSet

theorem alg1M_def (C : SimpleGraph U) (α : U) :
    alg1M C α = Nat.card (reconstructedGraphAt C α).edgeSet := by
  rfl

/-- Step 3 maximum `m` in Algorithm 1 over vertices in `step2Set C`. -/
noncomputable def alg1MMax (C : SimpleGraph U) : ℕ :=
  sSup (alg1M C '' step2Set C)

theorem alg1MMax_def (C : SimpleGraph U) :
    alg1MMax C = sSup (alg1M C '' step2Set C) := by
  rfl

/-- Set of vertices surviving Step 3 of Algorithm 1. -/
def step3Set (C : SimpleGraph U) : Set U :=
  {α ∈ step2Set C | alg1M C α = alg1MMax C}

theorem step3Set_def (C : SimpleGraph U) :
    step3Set C = {α ∈ step2Set C | alg1M C α = alg1MMax C} := by
  rfl

@[simp]
theorem mem_step3Set {C : SimpleGraph U} {α : U} :
    α ∈ step3Set C ↔ α ∈ step2Set C ∧ alg1M C α = alg1MMax C := Iff.rfl

/-- A choice of one neighbor of `α` from each clique in connected component `comp` of
`reconstructedGraphAt C α` such that no square spans any pair corresponding to an edge of
`comp`. -/
abbrev ValidColorSelection (C : SimpleGraph U) (α : U)
    (comp : (reconstructedGraphAt C α).ConnectedComponent) : Type _ :=
  {s : (v : ↥comp) → ↥v.1 //
    ∀ (u v : ↥comp), (reconstructedGraphAt C α).Adj u.1 v.1 →
      ¬ ∃ x : U, IsSpanningSquare C α (s u).1.1 (s v).1.1 x}

/-- A family of `r` valid color selections in component `comp` that assign pairwise disjoint
neighbors of `α` in every clique of `comp`. -/
def IsDisjointSelectionFamily (C : SimpleGraph U) (α : U)
    (comp : (reconstructedGraphAt C α).ConnectedComponent) {r : ℕ}
    (F : Fin r → ValidColorSelection C α comp) : Prop :=
  ∀ a b : Fin r, a ≠ b → ∀ v : ↥comp, (F a).1 v ≠ (F b).1 v

theorem isDisjointSelectionFamily_def (C : SimpleGraph U) (α : U)
    (comp : (reconstructedGraphAt C α).ConnectedComponent) {r : ℕ}
    (F : Fin r → ValidColorSelection C α comp) :
    IsDisjointSelectionFamily C α comp F =
      ∀ a b : Fin r, a ≠ b → ∀ v : ↥comp, (F a).1 v ≠ (F b).1 v := by
  rfl

/-- Step 5 count `f_ℓ` for connected component `comp` at vertex `α`: maximum number of mutually
disjoint valid color selections for `comp`. -/
noncomputable def alg1FComp (C : SimpleGraph U) (α : U)
    (comp : (reconstructedGraphAt C α).ConnectedComponent) : ℕ :=
  sSup {r : ℕ | ∃ F : Fin r → ValidColorSelection C α comp,
    IsDisjointSelectionFamily C α comp F}

theorem alg1FComp_def (C : SimpleGraph U) (α : U)
    (comp : (reconstructedGraphAt C α).ConnectedComponent) :
    alg1FComp C α comp =
      sSup {r : ℕ | ∃ F : Fin r → ValidColorSelection C α comp,
        IsDisjointSelectionFamily C α comp F} := by
  rfl

/-- Total count `∑_ℓ f_ℓ` at vertex `α` in Steps 5–6 of Algorithm 1. -/
noncomputable def alg1FAt (C : SimpleGraph U) (α : U) : ℕ :=
  ∑ᶠ comp : (reconstructedGraphAt C α).ConnectedComponent, alg1FComp C α comp

theorem alg1FAt_def (C : SimpleGraph U) (α : U) :
    alg1FAt C α =
      ∑ᶠ comp : (reconstructedGraphAt C α).ConnectedComponent, alg1FComp C α comp := by
  rfl

/-- Step 6 maximum `f` of `∑_ℓ f_ℓ` over vertices surviving Step 3 of Algorithm 1. -/
noncomputable def alg1F (C : SimpleGraph U) : ℕ :=
  sSup (alg1FAt C '' step3Set C)

theorem alg1F_def (C : SimpleGraph U) :
    alg1F C = sSup (alg1FAt C '' step3Set C) := by
  rfl

/-- Set of vertices surviving Steps 1–6 of Algorithm 1. -/
def step6Set (C : SimpleGraph U) : Set U :=
  {α ∈ step3Set C | alg1FAt C α = alg1F C}

theorem step6Set_def (C : SimpleGraph U) :
    step6Set C = {α ∈ step3Set C | alg1FAt C α = alg1F C} := by
  rfl

@[simp]
theorem mem_step6Set {C : SimpleGraph U} {α : U} :
    α ∈ step6Set C ↔ α ∈ step3Set C ∧ alg1FAt C α = alg1F C := Iff.rfl

/-- Steps 7–8 verification condition of Algorithm 1 at representative `α₀ ∈ step6Set C` and
reconstructed palette size `k`: `reconstructedGraphAt C α₀` has `d > 0` components of finite
chromatic numbers summing with `alg1F C` to `d * k`, and `C ≃g C_k(G)`. -/
def Alg1SucceedsAt (C : SimpleGraph U) (α₀ : U) (k : ℕ) : Prop :=
  α₀ ∈ step6Set C ∧
    0 < Nat.card (reconstructedGraphAt C α₀).ConnectedComponent ∧
    (∃ χs : (reconstructedGraphAt C α₀).ConnectedComponent → ℕ,
      (∀ c, c.toSimpleGraph.chromaticNumber = (χs c : ℕ∞)) ∧
      Nat.card (reconstructedGraphAt C α₀).ConnectedComponent * k =
        alg1F C + ∑ᶠ c, χs c) ∧
    Nonempty (C ≃g (reconstructedGraphAt C α₀).recoloringGraph (Fin k))

theorem alg1SucceedsAt_def (C : SimpleGraph U) (α₀ : U) (k : ℕ) :
    Alg1SucceedsAt C α₀ k =
      (α₀ ∈ step6Set C ∧
        0 < Nat.card (reconstructedGraphAt C α₀).ConnectedComponent ∧
        (∃ χs : (reconstructedGraphAt C α₀).ConnectedComponent → ℕ,
          (∀ c, c.toSimpleGraph.chromaticNumber = (χs c : ℕ∞)) ∧
          Nat.card (reconstructedGraphAt C α₀).ConnectedComponent * k =
            alg1F C + ∑ᶠ c, χs c) ∧
        Nonempty (C ≃g (reconstructedGraphAt C α₀).recoloringGraph (Fin k))) := by
  rfl

/-- Abstract link vertex (`def:link-vertex`): `α ∈ V(C)` survives Steps 1–6 of Algorithm 1 and
Algorithm 1 successfully reconstructs `(G, k)` with `C ≃g C_k(G)` in Steps 7–8. -/
def IsAbstractLinkVertex (C : SimpleGraph U) (α : U) : Prop :=
  α ∈ step6Set C ∧ ∃ α₀ k, Alg1SucceedsAt C α₀ k

theorem isAbstractLinkVertex_def (C : SimpleGraph U) (α : U) :
    IsAbstractLinkVertex C α = (α ∈ step6Set C ∧ ∃ α₀ k, Alg1SucceedsAt C α₀ k) := by
  rfl

@[simp]
theorem isAbstractLinkVertex_iff {C : SimpleGraph U} {α : U} :
    IsAbstractLinkVertex C α ↔ α ∈ step6Set C ∧ ∃ α₀ k, Alg1SucceedsAt C α₀ k := Iff.rfl

end Algorithm1

section Algorithm2

variable {U : Type*}

/-- Step 4 of Algorithm 2: an induced hypercube embedding `Q : indexedHypercubeGraph S ↪g C`
sending `fun _ ↦ false` to `α` and each coordinate flip at `v ∈ S` to `(s.1 v.1).1.1`. -/
def IsHypercubeExtension (C : SimpleGraph U) (α : U)
    {comp : (reconstructedGraphAt C α).ConnectedComponent}
    (s : ValidColorSelection C α comp) (S : Set ↥comp)
    (Q : indexedHypercubeGraph S ↪g C) : Prop :=
  Q (fun _ ↦ false) = α ∧
    ∀ (v : S) (f : S → Bool), f v = true → (∀ w : S, w ≠ v → f w = false) →
      Q f = (s.1 v.1).1.1

theorem isHypercubeExtension_def (C : SimpleGraph U) (α : U)
    {comp : (reconstructedGraphAt C α).ConnectedComponent}
    (s : ValidColorSelection C α comp) (S : Set ↥comp)
    (Q : indexedHypercubeGraph S ↪g C) :
    IsHypercubeExtension C α s S Q =
      (Q (fun _ ↦ false) = α ∧
        ∀ (v : S) (f : S → Bool), f v = true → (∀ w : S, w ≠ v → f w = false) →
          Q f = (s.1 v.1).1.1) := by
  rfl

/-- Step 5 of Algorithm 2: the antipodal vertex `α' = Q (fun _ ↦ true)` is an abstract link
vertex of `C` and all hypercube neighbors of `α'` lie in a single common free color selection
at `α'`. -/
def IsConsistentHypercubeAntipode (C : SimpleGraph U) {S : Type*}
    (Q : indexedHypercubeGraph S ↪g C) : Prop :=
  let α' := Q (fun _ ↦ true)
  IsAbstractLinkVertex C α' ∧
    ∃ (comp' : (reconstructedGraphAt C α').ConnectedComponent)
      (s' : ValidColorSelection C α' comp'),
      ∀ (v : S) (f : S → Bool), f v = false → (∀ w : S, w ≠ v → f w = true) →
        ∃ u : ↥comp', Q f = (s'.1 u).1.1

theorem isConsistentHypercubeAntipode_def (C : SimpleGraph U) {S : Type*}
    (Q : indexedHypercubeGraph S ↪g C) :
    IsConsistentHypercubeAntipode C Q =
      (IsAbstractLinkVertex C (Q (fun _ ↦ true)) ∧
        ∃ (comp' : (reconstructedGraphAt C (Q (fun _ ↦ true))).ConnectedComponent)
          (s' : ValidColorSelection C (Q (fun _ ↦ true)) comp'),
          ∀ (v : S) (f : S → Bool), f v = false → (∀ w : S, w ≠ v → f w = true) →
            ∃ u : ↥comp', Q f = (s'.1 u).1.1) := by
  rfl

/-- Candidate partition acceptance predicate in Algorithm 2 for connected component `comp` and
common free color selection `s` at `α`: `P` is a partition of `↥comp` with `χ(comp)` parts,
and every part `S ∈ P` extends to a hypercube whose antipode satisfies Step 5. -/
def IsValidAlg2Partition (C : SimpleGraph U) (α : U)
    (comp : (reconstructedGraphAt C α).ConnectedComponent)
    (s : ValidColorSelection C α comp) (P : Set (Set ↥comp)) : Prop :=
  Setoid.IsPartition P ∧
    (P.ncard : ℕ∞) = comp.toSimpleGraph.chromaticNumber ∧
    ∀ S ∈ P, ∃ Q : indexedHypercubeGraph S ↪g C,
      IsHypercubeExtension C α s S Q ∧ IsConsistentHypercubeAntipode C Q

theorem isValidAlg2Partition_def (C : SimpleGraph U) (α : U)
    (comp : (reconstructedGraphAt C α).ConnectedComponent)
    (s : ValidColorSelection C α comp) (P : Set (Set ↥comp)) :
    IsValidAlg2Partition C α comp s P =
      (Setoid.IsPartition P ∧
        (P.ncard : ℕ∞) = comp.toSimpleGraph.chromaticNumber ∧
        ∀ S ∈ P, ∃ Q : indexedHypercubeGraph S ↪g C,
          IsHypercubeExtension C α s S Q ∧ IsConsistentHypercubeAntipode C Q) := by
  rfl

end Algorithm2

section LabeledLinkGraphs

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

/-- Given equivalent link colorings `α` and `β`, `partColor α β c a` is the common color assigned
by `β` to every vertex in `compColorClass α c a`. -/
noncomputable def partColor (α β : G.Coloring (Fin k))
    (c : G.ConnectedComponent) (a : compColorImage α c) : Fin k :=
  β (mem_compColorImage.mp a.2).choose

theorem partColor_def (α β : G.Coloring (Fin k))
    (c : G.ConnectedComponent) (a : compColorImage α c) :
    partColor α β c a = β (mem_compColorImage.mp a.2).choose := by
  rfl

theorem partColor_eq_of_areEquivalent {α β : G.Coloring (Fin k)}
    (h : AreEquivalentColorings α β) {c : G.ConnectedComponent}
    {a : compColorImage α c} {v : V} (hv : v ∈ c) (hva : α v = a.1) :
    partColor α β c a = β v := by
  rcases h with ⟨σ, rfl⟩
  rw [partColor_def]
  have hw := (mem_compColorImage.mp a.2).choose_spec
  have hmk1 : G.connectedComponentMk (mem_compColorImage.mp a.2).choose = c := hw.1
  have hmk2 : G.connectedComponentMk v = c := hv
  simp [componentPermAct_apply, hmk1, hmk2, hw.2, hva]

/-- The `S_k^d`-orbit `[α]` of a `k`-coloring `α` of `G` as a subtype of `G.Coloring (Fin k)`. -/
abbrev linkOrbit (α : G.Coloring (Fin k)) : Type _ :=
  {β : G.Coloring (Fin k) // AreEquivalentColorings α β}

theorem linkOrbit_def (α : G.Coloring (Fin k)) :
    linkOrbit α = {β : G.Coloring (Fin k) // AreEquivalentColorings α β} := by
  rfl

/-- The unlabeled link graph `L_{[α]}` on the `S_k^d`-orbit `[α]`, where two equivalent
colorings `β` and `γ` are adjacent iff they differ on the color of a unique part `P^c_a` of
`P(α)`. -/
noncomputable def linkGraph (α : G.Coloring (Fin k)) : SimpleGraph (linkOrbit α) where
  Adj β γ := ∃! p : Σ c : G.ConnectedComponent, compColorImage α c,
    partColor α β.1 p.1 p.2 ≠ partColor α γ.1 p.1 p.2
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨p, hp, huniq⟩
    exact ⟨p, hp.symm, fun q hq ↦ huniq q hq.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨p, hp, _⟩
    exact hp rfl⟩

@[simp]
theorem linkGraph_adj {α : G.Coloring (Fin k)} {β γ : linkOrbit α} :
    (linkGraph α).Adj β γ ↔
      ∃! p : Σ c : G.ConnectedComponent, compColorImage α c,
        partColor α β.1 p.1 p.2 ≠ partColor α γ.1 p.1 p.2 := Iff.rfl

/-- Edge label `β ↔[c₁ P^c_a c₂] γ` in `L_{[α]}`: `β` and `γ` are adjacent in `L_{[α]}`,
differing uniquely on part `(c, a)` where `β` assigns color `c₁` and `γ` assigns color `c₂`. -/
def HasLLGEdgeLabel (α : G.Coloring (Fin k)) (β γ : linkOrbit α)
    (c : G.ConnectedComponent) (a : compColorImage α c) (c₁ c₂ : Fin k) : Prop :=
  (linkGraph α).Adj β γ ∧
    partColor α β.1 c a = c₁ ∧
    partColor α γ.1 c a = c₂ ∧
    c₁ ≠ c₂ ∧
    ∀ p : Σ c' : G.ConnectedComponent, compColorImage α c',
      p ≠ ⟨c, a⟩ → partColor α β.1 p.1 p.2 = partColor α γ.1 p.1 p.2

theorem hasLLGEdgeLabel_def (α : G.Coloring (Fin k)) (β γ : linkOrbit α)
    (c : G.ConnectedComponent) (a : compColorImage α c) (c₁ c₂ : Fin k) :
    HasLLGEdgeLabel α β γ c a c₁ c₂ =
      ((linkGraph α).Adj β γ ∧
        partColor α β.1 c a = c₁ ∧
        partColor α γ.1 c a = c₂ ∧
        c₁ ≠ c₂ ∧
        ∀ p : Σ c' : G.ConnectedComponent, compColorImage α c',
          p ≠ ⟨c, a⟩ → partColor α β.1 p.1 p.2 = partColor α γ.1 p.1 p.2) := by
  rfl

/-- Edge label `β ↔[c'₁ Q c'₂] γ` in `L'_{[α]}` under a graph isomorphism
`iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')`: `β` and `γ` are adjacent in
`L_{[α]}`, while their images `iso β` and `iso γ` in `C_{χ'}(G')` agree off the nonempty
subset `Q ⊆ W` and take constant distinct colors `c'₁ ≠ c'₂` on `Q`. -/
def HasLLGPrimeEdgeLabel (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    (α : G.Coloring (Fin k)) (β γ : linkOrbit α)
    (Q : Set W) (c'₁ c'₂ : Fin χ') : Prop :=
  (linkGraph α).Adj β γ ∧
    Q.Nonempty ∧
    c'₁ ≠ c'₂ ∧
    (∀ w ∈ Q, iso β.1 w = c'₁ ∧ iso γ.1 w = c'₂) ∧
    (∀ w ∉ Q, iso β.1 w = iso γ.1 w)

theorem hasLLGPrimeEdgeLabel_def
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    (α : G.Coloring (Fin k)) (β γ : linkOrbit α)
    (Q : Set W) (c'₁ c'₂ : Fin χ') :
    HasLLGPrimeEdgeLabel iso α β γ Q c'₁ c'₂ =
      ((linkGraph α).Adj β γ ∧
        Q.Nonempty ∧
        c'₁ ≠ c'₂ ∧
        (∀ w ∈ Q, iso β.1 w = c'₁ ∧ iso γ.1 w = c'₂) ∧
        (∀ w ∉ Q, iso β.1 w = iso γ.1 w)) := by
  rfl

end LabeledLinkGraphs

end Papers.arxiv_2504_20978
