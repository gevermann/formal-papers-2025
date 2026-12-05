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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2504_20978.LabeledLinkGraph

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card

/-!
# Algorithm 3 and Uniqueness of Labeled Link Graphs (Section 4.3)

This module formalizes Algorithm 3 (`algo:LLG`), its breadth-first discovery and degree partition
counts, and Lemma `lem:unique-LLG-labeling` (`paper.tex:1317-1469`):

1. **`LLGLabeling` and `IsAlgo3ValidLabeling`**:
   - `LLGLabeling α`: edge labeling of `linkGraph α` assigning component-parts and endpoint colors.
   - `canonicalLLGLabeling α` and `canonicalLLGLabeling_spec`: canonical edge labeling given by
     `HasLLGEdgeLabel`.
   - `IsAlgo3ValidLabeling α α₀ L`: intrinsic Algorithm 3 validity conditions (Steps 1–4
     initialization at `α₀` and Steps 5(a)–(d) propagation rules via 6-cycles, same-component
     squares, 3-cycles, and cross-component squares).
2. **BFS discovery and degree counts**:
   - `alg3Vertices`, `mem_alg3Vertices_iff_dist_le`, and `alg3Vertices_iUnion_eq_univ`: BFS layer
     discovery exhausts `linkOrbit α` when `k > χ(G)`.
   - `linkGraph_degree`, `linkGraph_ncard_neighborSet`, `linkGraph_degree_of_isLinkColoring`,
     `step5_degree_count_eq`, `step5_degree_partition_eq`, and `step5_neighborSet_partition`:
     every vertex of `linkGraph α` has degree `∑ c, |P^c| * (k - |P^c|)` partitioned into the
     predecessor and Steps 5(a)–(d) neighbor classes.
3. **Consistency and uniqueness (`lem:unique-LLG-labeling`)**:
   - `canonicalLLGLabeling_isAlgo3Valid`: the canonical `HasLLGEdgeLabel` labeling satisfies
     `IsAlgo3ValidLabeling`.
   - `unique_LLG_labeling`: every `IsAlgo3ValidLabeling` on `linkGraph α` (`k > χ(G)`) agrees
     with `HasLLGEdgeLabel` on every edge and equals `canonicalLLGLabeling α`.
   - `abstractLinkOrbit`, `abstractLinkGraph`, `abstractLinkGraphIso`, `AbstractLLGLabeling`,
     `IsAbstractAlgo3ValidLabeling`, and `unique_LLG_labeling_of_iso`: transport across an
     abstract isomorphism `C ≃g G.recoloringGraph (Fin k)`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section Helpers

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private lemma sigma_mk_ne_of_ne {α : G.Coloring (Fin k)} {c : G.ConnectedComponent}
    {p₁ p₂ : compColorImage α c} (h : p₁ ≠ p₂) :
    (⟨c, p₁⟩ : Σ x, compColorImage α x) ≠ ⟨c, p₂⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.ext_iff.mp heq).2)

private lemma linkOrbit_ext {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    (h : ∀ c a, partColor α β.1 c a = partColor α γ.1 c a) : β = γ := by
  refine Subtype.ext (DFunLike.ext _ _ fun v ↦ ?_)
  let c := G.connectedComponentMk v
  let a : compColorImage α c := ⟨α v, mem_compColorImage.mpr ⟨v, rfl, rfl⟩⟩
  rw [← partColor_eq_of_areEquivalent β.2 (c := c) (a := a) rfl rfl,
    ← partColor_eq_of_areEquivalent γ.2 (c := c) (a := a) rfl rfl]
  exact h c a

private lemma linkOrbit_ext_one {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ : compColorImage α c₀}
    (h1 : partColor α β.1 c₀ p₁ = partColor α γ.1 c₀ p₁)
    (ho : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ →
      partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2) : β = γ := by
  refine linkOrbit_ext fun c a ↦ ?_
  by_cases hca : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₀, p₁⟩
  · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hca
    obtain rfl : a = p₁ := eq_of_heq ha
    exact h1
  · exact ho ⟨c, a⟩ hca

private lemma linkOrbit_ext_two {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₁ c₂ : G.ConnectedComponent} {p₁ : compColorImage α c₁} {p₂ : compColorImage α c₂}
    (h1 : partColor α β.1 c₁ p₁ = partColor α γ.1 c₁ p₁)
    (h2 : partColor α β.1 c₂ p₂ = partColor α γ.1 c₂ p₂)
    (ho : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₁, p₁⟩ → q ≠ ⟨c₂, p₂⟩ →
      partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2) : β = γ := by
  refine linkOrbit_ext fun c a ↦ ?_
  by_cases hca1 : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₁, p₁⟩
  · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hca1
    obtain rfl : a = p₁ := eq_of_heq ha
    exact h1
  · by_cases hca2 : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₂, p₂⟩
    · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hca2
      obtain rfl : a = p₂ := eq_of_heq ha
      exact h2
    · exact ho ⟨c, a⟩ hca1 hca2

private lemma partColor_eq_of_edge_other {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p : compColorImage α c₀} {c₁ c₂ : Fin k}
    (h : HasLLGEdgeLabel α β γ c₀ p c₁ c₂)
    {q : Σ x, compColorImage α x} (hq : q ≠ ⟨c₀, p⟩) :
    partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2 :=
  ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h).2.2.2.2 q hq

private lemma hasLLGEdgeLabel_of_partColor {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p : compColorImage α c₀} {c₁ c₂ : Fin k}
    (hβ : partColor α β.1 c₀ p = c₁) (hγ : partColor α γ.1 c₀ p = c₂) (hne : c₁ ≠ c₂)
    (hother : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p⟩ →
      partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2) :
    HasLLGEdgeLabel α β γ c₀ p c₁ c₂ := by
  rw [hasLLGEdgeLabel_def]
  refine ⟨linkGraph_adj.mpr ⟨⟨c₀, p⟩, ?_, fun q hq ↦ ?_⟩, hβ, hγ, hne, hother⟩
  · change partColor α β.1 c₀ p ≠ partColor α γ.1 c₀ p
    rw [hβ, hγ]
    exact hne
  · by_contra hnq
    exact hq (hother q hnq)

end Helpers

section LabelingDefs

/-- An edge labeling of `linkGraph α` assigning to every directed edge `(β, γ)` a component-part
`part h`, a source color `src h`, and a target color `dst h`, compatible with edge reversal. -/
structure LLGLabeling {V : Type*} {G : SimpleGraph V} {k : ℕ} (α : G.Coloring (Fin k)) where
  /-- Connected component and component color-class part assigned to a directed edge. -/
  part : ∀ {β γ : linkOrbit α}, (linkGraph α).Adj β γ →
    Σ c : G.ConnectedComponent, compColorImage α c
  /-- Color assigned to the source endpoint on the edge's part. -/
  src : ∀ {β γ : linkOrbit α}, (linkGraph α).Adj β γ → Fin k
  /-- Color assigned to the target endpoint on the edge's part. -/
  dst : ∀ {β γ : linkOrbit α}, (linkGraph α).Adj β γ → Fin k
  src_ne_dst : ∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ), src h ≠ dst h
  part_symm : ∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ), part h.symm = part h
  src_symm : ∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ), src h.symm = dst h
  dst_symm : ∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ), dst h.symm = src h

private lemma llgLabeling_ext {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {L₁ L₂ : LLGLabeling α}
    (hpart : ∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ), L₁.part h = L₂.part h)
    (hsrc : ∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ), L₁.src h = L₂.src h)
    (hdst : ∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ), L₁.dst h = L₂.dst h) :
    L₁ = L₂ := by
  cases L₁
  cases L₂
  simp only [LLGLabeling.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext β γ h; exact hpart h
  · funext β γ h; exact hsrc h
  · funext β γ h; exact hdst h

/-- The canonical edge labeling of `linkGraph α` induced by `HasLLGEdgeLabel α`. -/
noncomputable def canonicalLLGLabeling {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) : LLGLabeling α where
  part {_ _} h :=
    ⟨(hasLLGEdgeLabel_exists_of_adj h).choose,
      (hasLLGEdgeLabel_exists_of_adj h).choose_spec.choose⟩
  src {β _} h :=
    partColor α β.1 (hasLLGEdgeLabel_exists_of_adj h).choose
      (hasLLGEdgeLabel_exists_of_adj h).choose_spec.choose
  dst {_ γ} h :=
    partColor α γ.1 (hasLLGEdgeLabel_exists_of_adj h).choose
      (hasLLGEdgeLabel_exists_of_adj h).choose_spec.choose
  src_ne_dst {_ _} h :=
    ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp
      (hasLLGEdgeLabel_exists_of_adj h).choose_spec.choose_spec).2.2.2.1
  part_symm {_ _} h :=
    hasLLGEdgeLabel_unique_part
      (hasLLGEdgeLabel_symm (hasLLGEdgeLabel_exists_of_adj h.symm).choose_spec.choose_spec)
      (hasLLGEdgeLabel_exists_of_adj h).choose_spec.choose_spec
  src_symm {β _} h := by
    have heq := hasLLGEdgeLabel_unique_part
      (hasLLGEdgeLabel_symm (hasLLGEdgeLabel_exists_of_adj h.symm).choose_spec.choose_spec)
      (hasLLGEdgeLabel_exists_of_adj h).choose_spec.choose_spec
    exact congrArg (fun q : Σ c, compColorImage α c ↦ partColor α _ q.1 q.2) heq
  dst_symm {_ γ} h := by
    have heq := hasLLGEdgeLabel_unique_part
      (hasLLGEdgeLabel_symm (hasLLGEdgeLabel_exists_of_adj h.symm).choose_spec.choose_spec)
      (hasLLGEdgeLabel_exists_of_adj h).choose_spec.choose_spec
    exact congrArg (fun q : Σ c, compColorImage α c ↦ partColor α _ q.1 q.2) heq

/-- Every edge label of `canonicalLLGLabeling α` satisfies `HasLLGEdgeLabel α`. -/
theorem canonicalLLGLabeling_spec {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ) :
    HasLLGEdgeLabel α β γ (canonicalLLGLabeling α |>.part h).1
      (canonicalLLGLabeling α |>.part h).2
      (canonicalLLGLabeling α |>.src h)
      (canonicalLLGLabeling α |>.dst h) :=
  (hasLLGEdgeLabel_exists_of_adj h).choose_spec.choose_spec

private lemma hasLLGEdgeLabel_eq_label {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {L : LLGLabeling α} {β γ : linkOrbit α}
    {h : (linkGraph α).Adj β γ} {c : G.ConnectedComponent} {a : compColorImage α c}
    {c₁ c₂ : Fin k}
    (hL : HasLLGEdgeLabel α β γ (L.part h).1 (L.part h).2 (L.src h) (L.dst h))
    (hlab : HasLLGEdgeLabel α β γ c a c₁ c₂) :
    L.part h = ⟨c, a⟩ ∧ L.src h = c₁ ∧ L.dst h = c₂ := by
  have hp : L.part h = ⟨c, a⟩ := hasLLGEdgeLabel_unique_part hL hlab
  have hLd := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hL
  have hld := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab
  refine ⟨hp, ?_, ?_⟩
  · exact hLd.2.1.symm.trans
      ((congrArg (fun q : Σ x, compColorImage α x ↦ partColor α β.1 q.1 q.2) hp).trans hld.2.1)
  · exact hLd.2.2.1.symm.trans
      ((congrArg (fun q : Σ x, compColorImage α x ↦ partColor α γ.1 q.1 q.2) hp).trans
        hld.2.2.1)

/-- Algorithm 3 validity conditions for an edge labeling `L : LLGLabeling α` seeded at `α₀`:
edges incident to `α₀` match `HasLLGEdgeLabel`, and propagation around any vertex `γ` satisfies
Steps 5(a)–(d) via intrinsic graph structure. -/
structure IsAlgo3ValidLabeling {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (α₀ : linkOrbit α) (L : LLGLabeling α) : Prop where
  init : ∀ {β : linkOrbit α} (h : (linkGraph α).Adj α₀ β),
    HasLLGEdgeLabel α α₀ β (L.part h).1 (L.part h).2 (L.src h) (L.dst h)
  step5a : ∀ {γ β δ β₁ β₂ β₃ : linkOrbit α}
      (hγβ : (linkGraph α).Adj γ β) (hγδ : (linkGraph α).Adj γ δ),
      (L.part hγβ).1 = (L.part hγδ).1 →
      L.part hγβ ≠ L.part hγδ →
      L.dst hγβ = L.dst hγδ →
      IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) γ β δ β₁ β₂ β₃ →
      ∀ (hβ₁ : (linkGraph α).Adj β β₁) (h₁₂ : (linkGraph α).Adj β₁ β₂)
        (h₂₃ : (linkGraph α).Adj β₂ β₃) (h₃δ : (linkGraph α).Adj β₃ δ),
        L.part hβ₁ = L.part hγδ ∧ L.src hβ₁ = L.src hγδ ∧ L.dst hβ₁ = L.src hγβ ∧
        L.part h₁₂ = L.part hγβ ∧ L.src h₁₂ = L.dst hγβ ∧ L.dst h₁₂ = L.src hγδ ∧
        L.part h₂₃ = L.part hγδ ∧ L.src h₂₃ = L.src hγβ ∧ L.dst h₂₃ = L.dst hγβ ∧
        L.part h₃δ = L.part hγβ ∧ L.src h₃δ = L.src hγδ ∧ L.dst h₃δ = L.src hγβ
  step5b : ∀ {γ β δ β₁ : linkOrbit α}
      (hγβ : (linkGraph α).Adj γ β) (hγδ : (linkGraph α).Adj γ δ),
      (L.part hγβ).1 = (L.part hγδ).1 →
      L.part hγβ ≠ L.part hγδ →
      L.dst hγβ ≠ L.dst hγδ →
      β₁ ≠ γ →
      ∀ (hβ₁ : (linkGraph α).Adj β β₁) (h₁δ : (linkGraph α).Adj β₁ δ),
        L.part hβ₁ = L.part hγδ ∧ L.src hβ₁ = L.src hγδ ∧ L.dst hβ₁ = L.dst hγδ ∧
        L.part h₁δ = L.part hγβ ∧ L.src h₁δ = L.dst hγβ ∧ L.dst h₁δ = L.src hγβ
  step5c : ∀ {γ β δ : linkOrbit α}
      (hγβ : (linkGraph α).Adj γ β) (hγδ : (linkGraph α).Adj γ δ),
      L.part hγβ = L.part hγδ →
      L.dst hγβ ≠ L.dst hγδ →
      ∀ hβδ : (linkGraph α).Adj β δ,
        L.part hβδ = L.part hγβ ∧ L.src hβδ = L.dst hγβ ∧ L.dst hβδ = L.dst hγδ
  step5d : ∀ {γ β δ β₁ : linkOrbit α}
      (hγβ : (linkGraph α).Adj γ β) (hγδ : (linkGraph α).Adj γ δ),
      (L.part hγβ).1 ≠ (L.part hγδ).1 →
      β₁ ≠ γ →
      ∀ (hβ₁ : (linkGraph α).Adj β β₁) (h₁δ : (linkGraph α).Adj β₁ δ),
        L.part hβ₁ = L.part hγδ ∧ L.src hβ₁ = L.src hγδ ∧ L.dst hβ₁ = L.dst hγδ ∧
        L.part h₁δ = L.part hγβ ∧ L.src h₁δ = L.dst hγβ ∧ L.dst h₁δ = L.src hγβ

end LabelingDefs

section BFSDiscovery

/-- Vertices of `linkGraph α` discovered within `n` BFS layers from `α₀` in Algorithm 3. -/
def alg3Vertices {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (α₀ : linkOrbit α) : ℕ → Set (linkOrbit α)
  | 0 => {α₀}
  | n + 1 => alg3Vertices α α₀ n ∪
      {β : linkOrbit α | ∃ γ ∈ alg3Vertices α α₀ n, (linkGraph α).Adj γ β}

@[simp]
theorem alg3Vertices_zero {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (α₀ : linkOrbit α) :
    alg3Vertices α α₀ 0 = {α₀} := by
  rfl

@[simp]
theorem alg3Vertices_succ {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (α₀ : linkOrbit α) (n : ℕ) :
    alg3Vertices α α₀ (n + 1) = alg3Vertices α α₀ n ∪
      {β : linkOrbit α | ∃ γ ∈ alg3Vertices α α₀ n, (linkGraph α).Adj γ β} := by
  rfl

/-- Under `k > χ(G)` for a link `k`-coloring `α`, a vertex `β` lies in BFS layer `n` iff its
distance from `α₀` in `linkGraph α` is at most `n`. -/
theorem mem_alg3Vertices_iff_dist_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (α₀ β : linkOrbit α) (n : ℕ) :
    β ∈ alg3Vertices α α₀ n ↔ (linkGraph α).dist α₀ β ≤ n := by
  have hconn : (linkGraph α).Connected := linkGraph_connected hk hα
  induction n generalizing β with
  | zero =>
    rw [alg3Vertices_zero, Set.mem_singleton_iff, Nat.le_zero, hconn.dist_eq_zero_iff, eq_comm]
  | succ n ih =>
    rw [alg3Vertices_succ]
    constructor
    · rintro (h | ⟨γ, hγ, hadj⟩)
      · exact Nat.le_succ_of_le ((ih β).mp h)
      · have h1 := (ih γ).mp hγ
        have htri : (linkGraph α).dist α₀ β ≤
            (linkGraph α).dist α₀ γ + (linkGraph α).dist γ β := hconn.dist_triangle
        have hstep : (linkGraph α).dist γ β = 1 := dist_eq_one_iff_adj.mpr hadj
        omega
    · intro hle
      by_cases hn : (linkGraph α).dist α₀ β ≤ n
      · exact Or.inl ((ih β).mpr hn)
      · have heq : (linkGraph α).dist α₀ β = n + 1 := by omega
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist α₀ β
        have hrev : p.reverse.length = n + 1 := by simp [hp, heq]
        cases hq : p.reverse with
        | nil => simp [hq] at hrev
        | cons hadj q =>
          rename_i γ
          have hqlen : q.length = n := by
            have hcons : (Walk.cons hadj q).length = q.length + 1 := Walk.length_cons hadj q
            rw [← hq, hrev] at hcons
            omega
          have hdistγ : (linkGraph α).dist α₀ γ ≤ n := by
            rw [dist_comm, ← hqlen]
            exact dist_le q
          exact Or.inr ⟨γ, (ih γ).mpr hdistγ, hadj.symm⟩

/-- When `G` is finite, `k > χ(G)`, and `α` is a link coloring, BFS discovery covers all of
`linkOrbit α`. -/
theorem alg3Vertices_iUnion_eq_univ {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (α₀ : linkOrbit α) :
    (⋃ n : ℕ, alg3Vertices α α₀ n) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun β ↦ Set.mem_iUnion.mpr ?_
  exact ⟨(linkGraph α).dist α₀ β, (mem_alg3Vertices_iff_dist_le hk hα α₀ β _).mpr le_rfl⟩

end BFSDiscovery

section DegreeCount

private noncomputable def unusedColorFinset {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (β : linkOrbit α) (c : G.ConnectedComponent) : Finset (Fin k) := by
  classical
  exact (Finset.univ.image (partColor α β.1 c))ᶜ

private lemma mem_unusedColorFinset {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {β : linkOrbit α} {c : G.ConnectedComponent} {d : Fin k} :
    d ∈ unusedColorFinset α β c ↔ ∀ a : compColorImage α c, partColor α β.1 c a ≠ d := by
  classical
  simp only [unusedColorFinset, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
    not_exists]

private lemma card_unusedColorFinset {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (β : linkOrbit α) (c : G.ConnectedComponent) :
    (unusedColorFinset α β c).card = k - (compColorImage α c).card := by
  classical
  simp only [unusedColorFinset, Finset.card_compl, Fintype.card_fin]
  rw [Finset.card_image_of_injective _ (partColor_injective α β c), Finset.card_univ,
    Fintype.card_coe]

private lemma sigma_prod_mk_eq {α : Type*} {β : α → Type*} {γ : Type*}
    {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂} {c₁ c₂ : γ}
    (h1 : (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩) (h2 : c₁ = c₂) :
    (⟨a₁, b₁, c₁⟩ : Σ a, β a × γ) = ⟨a₂, b₂, c₂⟩ := by
  obtain ⟨rfl, hb⟩ := Sigma.ext_iff.mp h1
  obtain rfl := eq_of_heq hb
  subst h2
  rfl

private lemma sigma_cast_ne {α : Type*} {β : α → Type*} {a a₀ : α} {b : β a} {b₀ : β a₀}
    (ha : a = a₀) (hne : (⟨a, b⟩ : Σ x, β x) ≠ ⟨a₀, b₀⟩) : (ha ▸ b) ≠ b₀ := by
  cases ha
  exact fun h ↦ hne (congrArg (Sigma.mk _) h)

private lemma sigma_prod_cast_eq {α : Type*} {β : α → Type*} {γ : Type*}
    {a a₀ : α} {b : β a} {d d₀ : γ} (ha : a = a₀) (hd : d = d₀) :
    (⟨a₀, ha ▸ b, d₀⟩ : Σ x, β x × γ) = ⟨a, b, d⟩ := by
  cases ha
  cases hd
  rfl

private noncomputable def neighborSubsetEquiv {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (β : linkOrbit α)
    (P : (Σ c : G.ConnectedComponent, compColorImage α c × Fin k) → Prop)
    (hunused : ∀ c p d, P ⟨c, p, d⟩ → ∀ a : compColorImage α c, partColor α β.1 c a ≠ d) :
    {v : linkOrbit α // ∃ (c : G.ConnectedComponent) (p : compColorImage α c) (d : Fin k),
        P ⟨c, p, d⟩ ∧ HasLLGEdgeLabel α β v c p (partColor α β.1 c p) d} ≃
      {x : Σ c : G.ConnectedComponent, compColorImage α c × Fin k // P x} := by
  classical
  refine
    { toFun := fun v ↦
        ⟨⟨v.2.choose, v.2.choose_spec.choose, v.2.choose_spec.choose_spec.choose⟩,
          v.2.choose_spec.choose_spec.choose_spec.1⟩
      invFun := fun x ↦
        let w := update_partColor_in_linkOrbit β x.1.1 x.1.2.1 (hunused _ _ _ x.2)
        ⟨w.choose, x.1.1, x.1.2.1, x.1.2.2, x.2, w.choose_spec.1⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨v, hv⟩
    apply Subtype.ext
    dsimp only
    let c := hv.choose
    let p := hv.choose_spec.choose
    let d := hv.choose_spec.choose_spec.choose
    have hlab1 : HasLLGEdgeLabel α β v c p (partColor α β.1 c p) d :=
      hv.choose_spec.choose_spec.choose_spec.2
    let w := update_partColor_in_linkOrbit β c p (hunused _ _ _
      hv.choose_spec.choose_spec.choose_spec.1)
    have hlab2 : HasLLGEdgeLabel α β w.choose c p (partColor α β.1 c p) d := w.choose_spec.1
    refine linkOrbit_ext_one (c₀ := c) (p₁ := p) ?_ fun q hq ↦ ?_
    · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab2).2.2.1.trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab1).2.2.1.symm
    · exact (partColor_eq_of_edge_other hlab2 hq).symm.trans (partColor_eq_of_edge_other hlab1 hq)
  · rintro ⟨⟨c, p, d⟩, hP⟩
    apply Subtype.ext
    dsimp only
    let w := update_partColor_in_linkOrbit β c p (hunused _ _ _ hP)
    let hv : ∃ (c' : G.ConnectedComponent) (p' : compColorImage α c') (d' : Fin k),
        P ⟨c', p', d'⟩ ∧ HasLLGEdgeLabel α β w.choose c' p' (partColor α β.1 c' p') d' :=
      ⟨c, p, d, hP, w.choose_spec.1⟩
    change (⟨hv.choose, hv.choose_spec.choose, hv.choose_spec.choose_spec.choose⟩ :
      Σ x, compColorImage α x × Fin k) = ⟨c, p, d⟩
    have hlab1 := hv.choose_spec.choose_spec.choose_spec.2
    have hlab2 := w.choose_spec.1
    have hpair := hasLLGEdgeLabel_unique_part hlab1 hlab2
    have hd : hv.choose_spec.choose_spec.choose = d := by
      have h1 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab1).2.2.1
      have h2 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab2).2.2.1
      have h3 := congrArg
        (fun q : Σ x, compColorImage α x ↦ partColor α w.choose.1 q.1 q.2) hpair
      exact h1.symm.trans (h3.trans h2)
    exact sigma_prod_mk_eq hpair hd

private noncomputable def neighborSetAllEquiv {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (β : linkOrbit α) :
    (linkGraph α).neighborSet β ≃
      Σ c : G.ConnectedComponent, compColorImage α c × ↥(unusedColorFinset α β c) := by
  classical
  let e1 : (linkGraph α).neighborSet β ≃
      {v : linkOrbit α // ∃ (c : G.ConnectedComponent) (p : compColorImage α c) (d : Fin k),
        (d ∈ unusedColorFinset α β c) ∧ HasLLGEdgeLabel α β v c p (partColor α β.1 c p) d} :=
    { toFun := fun v ↦ by
        have h := hasLLGEdgeLabel_exists_of_adj v.2
        let c := h.choose
        let p := h.choose_spec.choose
        let hlab := h.choose_spec.choose_spec
        refine ⟨v.1, c, p, partColor α v.1.1 c p, mem_unusedColorFinset.mpr fun a ha ↦ ?_, hlab⟩
        by_cases hap : a = p
        · rw [hap] at ha
          exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.2.1 ha
        · have heq := partColor_eq_of_edge_other hlab (sigma_mk_ne_of_ne hap)
          exact hap (partColor_injective α v.1 c (heq.symm.trans ha))
      invFun := fun v ↦
        ⟨v.1, ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp
          v.2.choose_spec.choose_spec.choose_spec.2).1⟩
      left_inv := fun v ↦ rfl
      right_inv := fun v ↦ rfl }
  let e2 := neighborSubsetEquiv α β (fun x ↦ x.2.2 ∈ unusedColorFinset α β x.1)
    (fun _ _ _ h ↦ mem_unusedColorFinset.mp h)
  let e3 : {x : Σ c : G.ConnectedComponent, compColorImage α c × Fin k //
        x.2.2 ∈ unusedColorFinset α β x.1} ≃
      Σ c : G.ConnectedComponent, compColorImage α c × ↥(unusedColorFinset α β c) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, ⟨x.1.2.2, x.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e1.trans (e2.trans e3)

/-- Degree formula for every vertex `β` in `linkGraph α`:
`deg(β) = ∑ c, |compColorImage α c| * (k - |compColorImage α c|)`. -/
theorem linkGraph_degree {V : Type*} {G : SimpleGraph V} {k : ℕ}
    [Fintype G.ConnectedComponent]
    (α : G.Coloring (Fin k)) (β : linkOrbit α)
    [Fintype ((linkGraph α).neighborSet β)] :
    (linkGraph α).degree β =
      ∑ c : G.ConnectedComponent,
        (compColorImage α c).card * (k - (compColorImage α c).card) := by
  classical
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (neighborSetAllEquiv α β),
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_unusedColorFinset]

/-- Neighborhood cardinality formula for `linkGraph α` without requiring `Fintype` binders in the
statement. -/
theorem linkGraph_ncard_neighborSet {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (β : linkOrbit α) :
    ((linkGraph α).neighborSet β).ncard =
      ∑ᶠ c : G.ConnectedComponent,
        (compColorImage α c).card * (k - (compColorImage α c).card) := by
  classical
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun c ↦ c.exists_rep
  let _ := Fintype.ofFinite G.ConnectedComponent
  have : Finite ((linkGraph α).neighborSet β) :=
    Finite.of_equiv _ (neighborSetAllEquiv α β).symm
  let _ := Fintype.ofFinite ((linkGraph α).neighborSet β)
  rw [ncard_neighborSet, linkGraph_degree α β, finsum_eq_sum_of_fintype]

/-- For a link `k`-coloring `α`, the degree of any `β` in `linkGraph α` equals
`∑ c, χ(H_c) * (k - χ(H_c))`. -/
theorem linkGraph_degree_of_isLinkColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    [Fintype G.ConnectedComponent]
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (β : linkOrbit α)
    [Fintype ((linkGraph α).neighborSet β)] :
    ((linkGraph α).degree β : ℕ∞) =
      ∑ c : G.ConnectedComponent,
        c.toSimpleGraph.chromaticNumber * ((k : ℕ∞) - c.toSimpleGraph.chromaticNumber) := by
  rw [linkGraph_degree α β, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := (isLinkColoring_iff.mp hα) c
  rw [← hc, Nat.cast_mul]
  congr 1

/-- Arithmetic degree-partition identity for Step 5(a)–(d) plus the predecessor edge:
`(m - 1) + (m - 1) * (k - m - 1) + (k - m - 1) + 1 = m * (k - m)` when `1 ≤ m < k`. -/
theorem step5_degree_count_eq {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k) :
    (m - 1) + (m - 1) * (k - m - 1) + (k - m - 1) + 1 = m * (k - m) := by
  have h1 : 1 ≤ k - m := Nat.sub_pos_of_lt hmk
  zify [hm, h1, hmk.le]
  ring

/-- Degree partition identity for `linkGraph α` at a vertex `β` with predecessor in component
`c₀` when `k > χ(G)`. -/
theorem step5_degree_partition_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : linkOrbit α) [Fintype ((linkGraph α).neighborSet β)] (c₀ : G.ConnectedComponent) :
    let m := (compColorImage α c₀).card
    (m - 1) + (m - 1) * (k - m - 1) + (k - m - 1) +
      (∑ c ∈ Finset.univ.erase c₀,
        (compColorImage α c).card * (k - (compColorImage α c).card)) + 1 =
      (linkGraph α).degree β := by
  intro m
  obtain ⟨v₀, hv₀⟩ := c₀.nonempty_supp
  have hm : 1 ≤ m := Finset.card_pos.mpr
    ⟨α v₀, mem_compColorImage.mpr ⟨v₀, (c₀.mem_supp_iff v₀).mp hv₀, rfl⟩⟩
  have hmk : m < k := by
    have hlink := (isLinkColoring_iff.mp hα) c₀
    have hle : c₀.toSimpleGraph.chromaticNumber ≤ G.chromaticNumber := by
      rw [chromaticNumber_eq_iSup_connectedComponent G]
      exact le_iSup (fun c' : G.ConnectedComponent ↦ c'.toSimpleGraph.chromaticNumber) c₀
    exact Nat.cast_lt.mp (hlink ▸ lt_of_le_of_lt hle hk)
  rw [linkGraph_degree α β, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
  calc
    (m - 1) + (m - 1) * (k - m - 1) + (k - m - 1) +
        (∑ c ∈ Finset.univ.erase c₀,
          (compColorImage α c).card * (k - (compColorImage α c).card)) + 1
      = ((m - 1) + (m - 1) * (k - m - 1) + (k - m - 1) + 1) +
          (∑ c ∈ Finset.univ.erase c₀,
            (compColorImage α c).card * (k - (compColorImage α c).card)) := by ring
    _ = m * (k - m) +
          (∑ c ∈ Finset.univ.erase c₀,
            (compColorImage α c).card * (k - (compColorImage α c).card)) := by
        rw [step5_degree_count_eq hm hmk]

/-- Exact 5-way disjoint partition of `(linkGraph α).neighborSet β` into the predecessor `{γ}`
and Steps 5(a)–(d) neighbor classes around `γ ↔ β` with label `HasLLGEdgeLabel α γ β c₀ p₀ a₀ b₀`,
together with the exact cardinality of each piece. -/
theorem step5_neighborSet_partition {V : Type*} {G : SimpleGraph V} {k : ℕ}
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {γ β : linkOrbit α} {c₀ : G.ConnectedComponent} {p₀ : compColorImage α c₀} {a₀ b₀ : Fin k}
    (hγβ : HasLLGEdgeLabel α γ β c₀ p₀ a₀ b₀) :
    let m := (compColorImage α c₀).card
    let predSet : Set (linkOrbit α) := {γ}
    let step5aSet : Set (linkOrbit α) :=
      {v : linkOrbit α | ∃ p : compColorImage α c₀, p ≠ p₀ ∧
        HasLLGEdgeLabel α β v c₀ p (partColor α β.1 c₀ p) a₀}
    let step5bSet : Set (linkOrbit α) :=
      {v : linkOrbit α | ∃ (p : compColorImage α c₀) (d : Fin k), p ≠ p₀ ∧ d ≠ a₀ ∧
        HasLLGEdgeLabel α β v c₀ p (partColor α β.1 c₀ p) d}
    let step5cSet : Set (linkOrbit α) :=
      {v : linkOrbit α | ∃ d : Fin k, d ≠ a₀ ∧ HasLLGEdgeLabel α β v c₀ p₀ b₀ d}
    let step5dSet : Set (linkOrbit α) :=
      {v : linkOrbit α | ∃ (c : G.ConnectedComponent) (p : compColorImage α c) (d : Fin k),
        c ≠ c₀ ∧ HasLLGEdgeLabel α β v c p (partColor α β.1 c p) d}
    (linkGraph α).neighborSet β =
      predSet ∪ step5aSet ∪ step5bSet ∪ step5cSet ∪ step5dSet ∧
    Disjoint predSet step5aSet ∧ Disjoint predSet step5bSet ∧ Disjoint predSet step5cSet ∧
    Disjoint predSet step5dSet ∧ Disjoint step5aSet step5bSet ∧ Disjoint step5aSet step5cSet ∧
    Disjoint step5aSet step5dSet ∧ Disjoint step5bSet step5cSet ∧ Disjoint step5bSet step5dSet ∧
    Disjoint step5cSet step5dSet ∧
    predSet.ncard = 1 ∧
    step5aSet.ncard = m - 1 ∧
    step5bSet.ncard = (m - 1) * (k - m - 1) ∧
    step5cSet.ncard = k - m - 1 ∧
    step5dSet.ncard =
      ∑ c ∈ Finset.univ.erase c₀,
        (compColorImage α c).card * (k - (compColorImage α c).card) := by
  classical
  have _ := hk; have _ := hα
  intro m predSet step5aSet step5bSet step5cSet step5dSet
  have ha₀_unused : ∀ a : compColorImage α c₀, partColor α β.1 c₀ a ≠ a₀ := by
    intro a ha
    by_cases hap : a = p₀
    · subst hap
      exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.2.2.1
        (ha.symm.trans ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.2.1)
    · have heq := partColor_eq_of_edge_other hγβ (sigma_mk_ne_of_ne hap)
      exact hap (partColor_injective α γ c₀
        (heq.trans (ha.trans ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.1.symm)))
  have ha₀_mem : a₀ ∈ unusedColorFinset α β c₀ := mem_unusedColorFinset.mpr ha₀_unused
  have hb₀_eq : partColor α β.1 c₀ p₀ = b₀ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.2.1
  have hβγ_lab : HasLLGEdgeLabel α β γ c₀ p₀ b₀ a₀ := hasLLGEdgeLabel_symm hγβ
  have hunion : (linkGraph α).neighborSet β =
      predSet ∪ step5aSet ∪ step5bSet ∪ step5cSet ∪ step5dSet := by
    ext v
    constructor
    · intro hv
      obtain ⟨c, p, hlab⟩ := hasLLGEdgeLabel_exists_of_adj hv
      let d := partColor α v.1 c p
      by_cases hcc₀ : c = c₀
      · subst hcc₀
        by_cases hpp₀ : p = p₀
        · subst hpp₀
          by_cases hda₀ : d = a₀
          · refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
            rw [Set.mem_singleton_iff]
            refine linkOrbit_ext_one (hda₀.trans
              ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβγ_lab).2.2.1.symm) fun q hq ↦ ?_
            exact (partColor_eq_of_edge_other hlab hq).symm.trans
              (partColor_eq_of_edge_other hβγ_lab hq)
          · refine Or.inl (Or.inr ⟨d, hda₀, ?_⟩)
            rwa [← hb₀_eq]
        · by_cases hda₀ : d = a₀
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hpp₀, hda₀ ▸ hlab⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨p, d, hpp₀, hda₀, hlab⟩))
      · exact Or.inr ⟨c, p, d, hcc₀, hlab⟩
    · rintro ((((hv | ⟨p, _, h⟩) | ⟨p, d, _, _, h⟩) | ⟨d, _, h⟩) | ⟨c, p, d, _, h⟩)
      · obtain rfl : v = γ := hv
        exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβγ_lab).1
      · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h).1
      · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h).1
      · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h).1
      · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h).1
  have hdisj_pa : Disjoint predSet step5aSet := Set.disjoint_left.mpr fun v hv1 ⟨p, hpp, hv2⟩ ↦ by
    obtain rfl : v = γ := hv1
    have hp := hasLLGEdgeLabel_unique_part hβγ_lab hv2
    exact hpp (eq_of_heq (Sigma.ext_iff.mp hp).2).symm
  have hdisj_pb : Disjoint predSet step5bSet :=
    Set.disjoint_left.mpr fun v hv1 ⟨p, _, hpp, _, hv2⟩ ↦ by
      obtain rfl : v = γ := hv1
      have hp := hasLLGEdgeLabel_unique_part hβγ_lab hv2
      exact hpp (eq_of_heq (Sigma.ext_iff.mp hp).2).symm
  have hdisj_pc : Disjoint predSet step5cSet :=
    Set.disjoint_left.mpr fun v hv1 ⟨d, hda, hv2⟩ ↦ by
      obtain rfl : v = γ := hv1
      exact hda (((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hv2).2.2.1.symm.trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβγ_lab).2.2.1)
  have hdisj_pd : Disjoint predSet step5dSet :=
    Set.disjoint_left.mpr fun v hv1 ⟨c, p, d, hcc, hv2⟩ ↦ by
      obtain rfl : v = γ := hv1
      have hp := hasLLGEdgeLabel_unique_part hβγ_lab hv2
      exact hcc (Sigma.ext_iff.mp hp).1.symm
  have hdisj_ab : Disjoint step5aSet step5bSet :=
    Set.disjoint_left.mpr fun v ⟨p₁, _, h1⟩ ⟨p₂, d, _, hda, h2⟩ ↦ by
      have hp := hasLLGEdgeLabel_unique_part h1 h2
      obtain rfl : p₁ = p₂ := eq_of_heq (Sigma.ext_iff.mp hp).2
      exact hda (((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h2).2.2.1.symm.trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h1).2.2.1)
  have hdisj_ac : Disjoint step5aSet step5cSet :=
    Set.disjoint_left.mpr fun v ⟨p₁, hpp, h1⟩ ⟨d, _, h2⟩ ↦ by
      have hp := hasLLGEdgeLabel_unique_part h1 h2
      exact hpp (eq_of_heq (Sigma.ext_iff.mp hp).2)
  have hdisj_ad : Disjoint step5aSet step5dSet :=
    Set.disjoint_left.mpr fun v ⟨p₁, _, h1⟩ ⟨c, p₂, d, hcc, h2⟩ ↦ by
      have hp := hasLLGEdgeLabel_unique_part h1 h2
      exact hcc (Sigma.ext_iff.mp hp).1.symm
  have hdisj_bc : Disjoint step5bSet step5cSet :=
    Set.disjoint_left.mpr fun v ⟨p₁, d₁, hpp, _, h1⟩ ⟨d₂, _, h2⟩ ↦ by
      have hp := hasLLGEdgeLabel_unique_part h1 h2
      exact hpp (eq_of_heq (Sigma.ext_iff.mp hp).2)
  have hdisj_bd : Disjoint step5bSet step5dSet :=
    Set.disjoint_left.mpr fun v ⟨p₁, d₁, _, _, h1⟩ ⟨c, p₂, d₂, hcc, h2⟩ ↦ by
      have hp := hasLLGEdgeLabel_unique_part h1 h2
      exact hcc (Sigma.ext_iff.mp hp).1.symm
  have hdisj_cd : Disjoint step5cSet step5dSet :=
    Set.disjoint_left.mpr fun v ⟨d₁, _, h1⟩ ⟨c, p, d₂, hcc, h2⟩ ↦ by
      have hp := hasLLGEdgeLabel_unique_part h1 h2
      exact hcc (Sigma.ext_iff.mp hp).1.symm
  let parts0 : Type _ := {p : compColorImage α c₀ // p ≠ p₀}
  let cols0 : Type _ := ↥((unusedColorFinset α β c₀).erase a₀)
  have hparts0_card : Fintype.card parts0 = m - 1 := by
    let eP : parts0 ≃ ↥((compColorImage α c₀).erase p₀.1) :=
      { toFun := fun p ↦ ⟨p.1.1, Finset.mem_erase.mpr ⟨fun h ↦ p.2 (Subtype.ext h), p.1.2⟩⟩
        invFun := fun p ↦ ⟨⟨p.1, (Finset.mem_erase.mp p.2).2⟩,
          fun h ↦ (Finset.mem_erase.mp p.2).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eP, Fintype.card_coe, Finset.card_erase_of_mem p₀.2]
  have hcols0_card : Fintype.card cols0 = k - m - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ha₀_mem, card_unusedColorFinset]
  have hncard_a : step5aSet.ncard = m - 1 := by
    let Pa : (Σ c : G.ConnectedComponent, compColorImage α c × Fin k) → Prop :=
      fun x ↦ x.1 = c₀ ∧ (⟨x.1, x.2.1⟩ : Σ c, compColorImage α c) ≠ ⟨c₀, p₀⟩ ∧ x.2.2 = a₀
    let eSub := neighborSubsetEquiv α β Pa (by
      rintro c p d ⟨rfl, _, rfl⟩
      exact ha₀_unused)
    let eSrc : step5aSet ≃
        {v : linkOrbit α // ∃ c p d,
          Pa ⟨c, p, d⟩ ∧ HasLLGEdgeLabel α β v c p (partColor α β.1 c p) d} :=
      { toFun := fun v ↦
          ⟨v.1, c₀, v.2.choose, a₀, ⟨rfl, sigma_mk_ne_of_ne v.2.choose_spec.1, rfl⟩,
            v.2.choose_spec.2⟩
        invFun := fun v ↦ ⟨v.1, by
          obtain ⟨c, p, d, ⟨rfl, hne, rfl⟩, hlab⟩ := v.2
          exact ⟨p, fun h ↦ hne (congrArg (Sigma.mk _) h), hlab⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eTgt : {x : Σ c, compColorImage α c × Fin k // Pa x} ≃ parts0 :=
      { toFun := fun x ↦ ⟨x.2.1 ▸ x.1.2.1, sigma_cast_ne x.2.1 x.2.2.1⟩
        invFun := fun p ↦ ⟨⟨c₀, p.1, a₀⟩, rfl, sigma_mk_ne_of_ne p.2, rfl⟩
        left_inv := fun x ↦ by
          obtain ⟨⟨c, p, d⟩, hc, _, hd⟩ := x
          dsimp only at hc hd
          exact Subtype.ext
            (sigma_prod_cast_eq (β := fun c ↦ ↥(compColorImage α c)) (b := p) hc hd)
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr (eSrc.trans (eSub.trans eTgt)),
      Nat.card_eq_fintype_card, hparts0_card]
  have hncard_b : step5bSet.ncard = (m - 1) * (k - m - 1) := by
    let Pb : (Σ c : G.ConnectedComponent, compColorImage α c × Fin k) → Prop :=
      fun x ↦ x.1 = c₀ ∧ (⟨x.1, x.2.1⟩ : Σ c, compColorImage α c) ≠ ⟨c₀, p₀⟩ ∧
        x.2.2 ∈ (unusedColorFinset α β c₀).erase a₀
    let eSub := neighborSubsetEquiv α β Pb (by
      rintro c p d ⟨rfl, _, hd⟩
      exact mem_unusedColorFinset.mp (Finset.mem_erase.mp hd).2)
    let eSrc : step5bSet ≃
        {v : linkOrbit α // ∃ c p d,
          Pb ⟨c, p, d⟩ ∧ HasLLGEdgeLabel α β v c p (partColor α β.1 c p) d} :=
      { toFun := fun v ↦
          let p := v.2.choose
          let d := v.2.choose_spec.choose
          let hp := v.2.choose_spec.choose_spec.1
          let hd := v.2.choose_spec.choose_spec.2.1
          let hlab := v.2.choose_spec.choose_spec.2.2
          ⟨v.1, c₀, p, d, ⟨rfl, sigma_mk_ne_of_ne hp, Finset.mem_erase.mpr
            ⟨hd, mem_unusedColorFinset.mpr fun a ha ↦ by
              by_cases hap : a = p
              · rw [hap] at ha
                exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.2.1 ha
              · have hv_p := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.1
                have heq :=
                  (partColor_eq_of_edge_other hlab (sigma_mk_ne_of_ne hap)).symm.trans ha
                exact hap (partColor_injective α v.1 c₀ (heq.trans hv_p.symm))⟩⟩, hlab⟩
        invFun := fun v ↦ ⟨v.1, by
          obtain ⟨c, p, d, ⟨rfl, hne, hd⟩, hlab⟩ := v.2
          exact ⟨p, d, fun h ↦ hne (congrArg (Sigma.mk _) h), (Finset.mem_erase.mp hd).1, hlab⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eTgt : {x : Σ c, compColorImage α c × Fin k // Pb x} ≃ parts0 × cols0 :=
      { toFun := fun x ↦ ⟨⟨x.2.1 ▸ x.1.2.1, sigma_cast_ne x.2.1 x.2.2.1⟩, ⟨x.1.2.2, x.2.2.2⟩⟩
        invFun := fun x ↦ ⟨⟨c₀, x.1.1, x.2.1⟩, rfl, sigma_mk_ne_of_ne x.1.2, x.2.2⟩
        left_inv := fun x ↦ by
          obtain ⟨⟨c, p, d⟩, hc, _, _⟩ := x
          dsimp only at hc
          exact Subtype.ext
            (sigma_prod_cast_eq (β := fun c ↦ ↥(compColorImage α c)) (b := p) hc rfl)
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr (eSrc.trans (eSub.trans eTgt)),
      Nat.card_eq_fintype_card, Fintype.card_prod, hparts0_card, hcols0_card]
  have hncard_c : step5cSet.ncard = k - m - 1 := by
    let Pc : (Σ c : G.ConnectedComponent, compColorImage α c × Fin k) → Prop :=
      fun x ↦ (⟨x.1, x.2.1⟩ : Σ c, compColorImage α c) = ⟨c₀, p₀⟩ ∧
        x.2.2 ∈ (unusedColorFinset α β c₀).erase a₀
    let eSub := neighborSubsetEquiv α β Pc (by
      rintro c p d ⟨hcp, hd⟩
      obtain ⟨rfl, _⟩ := Sigma.ext_iff.mp hcp
      exact mem_unusedColorFinset.mp (Finset.mem_erase.mp hd).2)
    let eSrc : step5cSet ≃
        {v : linkOrbit α // ∃ c p d,
          Pc ⟨c, p, d⟩ ∧ HasLLGEdgeLabel α β v c p (partColor α β.1 c p) d} :=
      { toFun := fun v ↦
          let d := v.2.choose
          let hd := v.2.choose_spec.1
          let hlab := v.2.choose_spec.2
          ⟨v.1, c₀, p₀, d, ⟨rfl, Finset.mem_erase.mpr
            ⟨hd, mem_unusedColorFinset.mpr fun a ha ↦ by
              by_cases hap : a = p₀
              · rw [hap] at ha
                exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.2.1
                  (hb₀_eq.symm.trans ha)
              · have hv_p := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.1
                have heq :=
                  (partColor_eq_of_edge_other hlab (sigma_mk_ne_of_ne hap)).symm.trans ha
                exact hap (partColor_injective α v.1 c₀ (heq.trans hv_p.symm))⟩⟩,
            hb₀_eq.symm ▸ hlab⟩
        invFun := fun v ↦ ⟨v.1, by
          obtain ⟨c, p, d, ⟨hcp, hd⟩, hlab⟩ := v.2
          obtain ⟨rfl, hp⟩ := Sigma.ext_iff.mp hcp
          obtain rfl := eq_of_heq hp
          exact ⟨d, (Finset.mem_erase.mp hd).1, hb₀_eq ▸ hlab⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eTgt : {x : Σ c, compColorImage α c × Fin k // Pc x} ≃ cols0 :=
      { toFun := fun x ↦ ⟨x.1.2.2, x.2.2⟩
        invFun := fun d ↦ ⟨⟨c₀, p₀, d.1⟩, rfl, d.2⟩
        left_inv := fun x ↦ Subtype.ext (sigma_prod_mk_eq x.2.1.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr (eSrc.trans (eSub.trans eTgt)),
      Nat.card_eq_fintype_card, hcols0_card]
  have hncard_d : step5dSet.ncard =
      ∑ c ∈ Finset.univ.erase c₀,
        (compColorImage α c).card * (k - (compColorImage α c).card) := by
    let Pd : (Σ c : G.ConnectedComponent, compColorImage α c × Fin k) → Prop :=
      fun x ↦ x.1 ≠ c₀ ∧ x.2.2 ∈ unusedColorFinset α β x.1
    let eSub := neighborSubsetEquiv α β Pd (fun _ _ _ h ↦ mem_unusedColorFinset.mp h.2)
    let eSrc : step5dSet ≃
        {v : linkOrbit α // ∃ c p d,
          Pd ⟨c, p, d⟩ ∧ HasLLGEdgeLabel α β v c p (partColor α β.1 c p) d} :=
      { toFun := fun v ↦
          let c := v.2.choose
          let p := v.2.choose_spec.choose
          let d := v.2.choose_spec.choose_spec.choose
          let hcc := v.2.choose_spec.choose_spec.choose_spec.1
          let hlab := v.2.choose_spec.choose_spec.choose_spec.2
          ⟨v.1, c, p, d, ⟨hcc, mem_unusedColorFinset.mpr fun a ha ↦ by
            by_cases hap : a = p
            · rw [hap] at ha
              exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.2.1 ha
            · have hv_p := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.1
              have heq :=
                (partColor_eq_of_edge_other hlab (sigma_mk_ne_of_ne hap)).symm.trans ha
              exact hap (partColor_injective α v.1 c (heq.trans hv_p.symm))⟩, hlab⟩
        invFun := fun v ↦ ⟨v.1, by
          obtain ⟨c, p, d, ⟨hcc, _⟩, hlab⟩ := v.2
          exact ⟨c, p, d, hcc, hlab⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eTgt : {x : Σ c, compColorImage α c × Fin k // Pd x} ≃
        Σ c : ↥(Finset.univ.erase c₀), compColorImage α c.1 × ↥(unusedColorFinset α β c.1) :=
      { toFun := fun x ↦
          ⟨⟨x.1.1, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩, x.1.2.1, ⟨x.1.2.2, x.2.2⟩⟩
        invFun := fun ⟨c, p, d⟩ ↦ ⟨⟨c.1, p, d.1⟩, (Finset.mem_erase.mp c.2).1, d.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr (eSrc.trans (eSub.trans eTgt)),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [Fintype.card_prod, Fintype.card_coe, card_unusedColorFinset]
    exact Finset.sum_coe_sort (Finset.univ.erase c₀)
      (fun c ↦ (compColorImage α c).card * (k - (compColorImage α c).card))
  exact ⟨hunion, hdisj_pa, hdisj_pb, hdisj_pc, hdisj_pd, hdisj_ab, hdisj_ac, hdisj_ad,
    hdisj_bc, hdisj_bd, hdisj_cd, Set.ncard_singleton γ, hncard_a, hncard_b, hncard_c, hncard_d⟩

end DegreeCount

section ConsistencyAndUniqueness

private lemma common_neighbor_of_two_diff_edges {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {γ β δ β₁ : linkOrbit α}
    {c₁ c₂ : G.ConnectedComponent} {p₁ : compColorImage α c₁} {p₂ : compColorImage α c₂}
    {a₁ b₁ a₂ b₂ : Fin k}
    (hp : (⟨c₁, p₁⟩ : Σ c, compColorImage α c) ≠ ⟨c₂, p₂⟩)
    (hγβ : HasLLGEdgeLabel α γ β c₁ p₁ a₁ b₁)
    (hγδ : HasLLGEdgeLabel α γ δ c₂ p₂ a₂ b₂)
    (hne : β₁ ≠ γ) (hβ₁ : (linkGraph α).Adj β β₁) (h₁δ : (linkGraph α).Adj β₁ δ) :
    HasLLGEdgeLabel α β β₁ c₂ p₂ a₂ b₂ ∧ HasLLGEdgeLabel α β₁ δ c₁ p₁ b₁ a₁ := by
  obtain ⟨c', p', hlab1⟩ := hasLLGEdgeLabel_exists_of_adj hβ₁
  obtain ⟨c'', p'', hlab2⟩ := hasLLGEdgeLabel_exists_of_adj h₁δ
  have hdiff : (⟨c', p'⟩ : Σ x, compColorImage α x) ≠ ⟨c'', p''⟩ := by
    intro heq
    have h1 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.2.2.1
    have h2 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ).2.2.2.1
    have hq : (⟨c₁, p₁⟩ : Σ x, compColorImage α x) ≠ ⟨c', p'⟩ ∨
        (⟨c₂, p₂⟩ : Σ x, compColorImage α x) ≠ ⟨c', p'⟩ := by
      by_contra hnot
      push Not at hnot
      exact hp (hnot.1.trans hnot.2.symm)
    rcases hq with hq1 | hq2
    · have hb := (partColor_eq_of_edge_other hlab1 hq1).trans
        (partColor_eq_of_edge_other hlab2 (heq ▸ hq1))
      have hβ1 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.2.1
      have hδ1 := (partColor_eq_of_edge_other hγδ hp).symm.trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.1
      exact h1 ((hδ1.symm.trans hb.symm).trans hβ1)
    · have hb := (partColor_eq_of_edge_other hlab1 hq2).trans
        (partColor_eq_of_edge_other hlab2 (heq ▸ hq2))
      have hβ2 := (partColor_eq_of_edge_other hγβ hp.symm).symm.trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ).2.1
      have hδ2 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ).2.2.1
      exact h2 ((hβ2.symm.trans hb).trans hδ2)
  have hmem1 : (⟨c', p'⟩ : Σ x, compColorImage α x) = ⟨c₁, p₁⟩ ∨
      (⟨c', p'⟩ : Σ x, compColorImage α x) = ⟨c₂, p₂⟩ := by
    by_contra hnot
    push Not at hnot
    have hneq := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab1).2.2.2.1
    have hβ_q := (partColor_eq_of_edge_other hγβ hnot.1).symm
    have hδ_q := partColor_eq_of_edge_other hγδ hnot.2
    exact hneq ((hβ_q.trans hδ_q).trans (partColor_eq_of_edge_other hlab2 hdiff).symm)
  have hmem2 : (⟨c'', p''⟩ : Σ x, compColorImage α x) = ⟨c₁, p₁⟩ ∨
      (⟨c'', p''⟩ : Σ x, compColorImage α x) = ⟨c₂, p₂⟩ := by
    by_contra hnot
    push Not at hnot
    have hneq := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab2).2.2.2.1
    have hβ_q := (partColor_eq_of_edge_other hγβ hnot.1).symm
    have hδ_q := partColor_eq_of_edge_other hγδ hnot.2
    exact hneq ((partColor_eq_of_edge_other hlab1 hdiff.symm).symm.trans (hβ_q.trans hδ_q))
  rcases hmem1 with hm1 | hm1 <;> rcases hmem2 with hm2 | hm2
  · exact False.elim (hdiff (hm1.trans hm2.symm))
  · exfalso
    have h1 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.1
    have h2 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ).2.1
    have hβ₁_1 : partColor α β₁.1 c₁ p₁ = a₁ :=
      (partColor_eq_of_edge_other hlab2 (hm2 ▸ hp)).trans
        ((partColor_eq_of_edge_other hγδ hp).symm.trans h1)
    have hβ₁_2 : partColor α β₁.1 c₂ p₂ = a₂ :=
      (partColor_eq_of_edge_other hlab1 (hm1 ▸ hp.symm)).symm.trans
        ((partColor_eq_of_edge_other hγβ hp.symm).symm.trans h2)
    refine hne (linkOrbit_ext_two (hβ₁_1.trans h1.symm) (hβ₁_2.trans h2.symm) fun q hq1 hq2 ↦ ?_)
    exact (partColor_eq_of_edge_other hlab1 (hm1 ▸ hq1)).symm.trans
      (partColor_eq_of_edge_other hγβ hq1).symm
  · have hβ_2 : partColor α β.1 c₂ p₂ = a₂ :=
      (partColor_eq_of_edge_other hγβ hp.symm).symm.trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ).2.1
    have hδ_1 : partColor α δ.1 c₁ p₁ = a₁ :=
      (partColor_eq_of_edge_other hγδ hp).symm.trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.1
    have hβ₁_2 : partColor α β₁.1 c₂ p₂ = b₂ :=
      (partColor_eq_of_edge_other hlab2 (hm2 ▸ hp.symm)).trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ).2.2.1
    have hβ₁_1 : partColor α β₁.1 c₁ p₁ = b₁ :=
      (partColor_eq_of_edge_other hlab1 (hm1 ▸ hp)).symm.trans
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.2.1
    refine ⟨hasLLGEdgeLabel_of_partColor hβ_2 hβ₁_2
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ).2.2.2.1 fun q hq2 ↦ ?_,
      hasLLGEdgeLabel_of_partColor hβ₁_1 hδ_1
        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγβ).2.2.2.1.symm fun q hq1 ↦ ?_⟩
    · exact partColor_eq_of_edge_other hlab1 (hm1 ▸ hq2)
    · exact partColor_eq_of_edge_other hlab2 (hm2 ▸ hq1)
  · exact False.elim (hdiff (hm1.trans hm2.symm))

private lemma hasLLGEdgeLabel_cast_part {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) {p₁ : compColorImage α c₁}
    {a b : Fin k} (h : HasLLGEdgeLabel α β γ c₁ p₁ a b) :
    HasLLGEdgeLabel α β γ c₂ (hc ▸ p₁) a b := by
  subst hc
  exact h

private lemma sigma_cast_eq {α : Type*} {β : α → Type*} {a₁ a₂ : α} (h : a₁ = a₂)
    (b₁ : β a₁) : (⟨a₂, h ▸ b₁⟩ : Σ a, β a) = ⟨a₁, b₁⟩ := by
  subst h
  rfl

private lemma sigma_snd_cast_ne {α : Type*} {β : α → Type*} {x y : Σ a, β a}
    (hc : x.1 = y.1) (hne : x ≠ y) : (hc ▸ x.2) ≠ y.2 := by
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  dsimp at hc
  subst hc
  intro h
  exact hne (congrArg (Sigma.mk a₁) h)

/-- Consistency of `canonicalLLGLabeling`: the canonical `HasLLGEdgeLabel` labeling satisfies
`IsAlgo3ValidLabeling` for every base vertex `α₀`. -/
theorem canonicalLLGLabeling_isAlgo3Valid {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) (α₀ : linkOrbit α) :
    IsAlgo3ValidLabeling α α₀ (canonicalLLGLabeling α) where
  init {_} h := canonicalLLGLabeling_spec α h
  step5a {γ β δ β₁ β₂ β₃} hγβ hγδ hc hnepart hdst hpath hβ₁ h₁₂ h₂₃ h₃δ := by
    let L₀ := canonicalLLGLabeling α
    have hs1 := canonicalLLGLabeling_spec α hγβ
    have hs2 := canonicalLLGLabeling_spec α hγδ
    have hp : (hc ▸ (L₀.part hγβ).2) ≠ (L₀.part hγδ).2 :=
      sigma_snd_cast_ne hc hnepart
    have hs1' : HasLLGEdgeLabel α β γ (L₀.part hγδ).1 (hc ▸ (L₀.part hγβ).2)
        (L₀.dst hγδ) (L₀.src hγβ) := by
      rw [← hdst]
      exact hasLLGEdgeLabel_cast_part hc (hasLLGEdgeLabel_symm hs1)
    have hs2' : HasLLGEdgeLabel α γ δ (L₀.part hγδ).1 (L₀.part hγδ).2
        (L₀.src hγδ) (L₀.dst hγδ) := hs2
    obtain ⟨l1, l2, l3, l4, _⟩ := unique_length4Path hp hs1' hs2' hpath
    have e1 := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α hβ₁) l1
    have e2 := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α h₁₂) l2
    have e3 := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α h₂₃) l3
    have e4 := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α h₃δ) l4
    have hp1 : L₀.part h₁₂ = L₀.part hγβ := e2.1.trans (sigma_cast_eq hc _)
    have hp4 : L₀.part h₃δ = L₀.part hγβ := e4.1.trans (sigma_cast_eq hc _)
    exact ⟨e1.1, e1.2.1, e1.2.2, hp1, e2.2.1.trans hdst.symm, e2.2.2,
      e3.1, e3.2.1, e3.2.2.trans hdst.symm, hp4, e4.2.1, e4.2.2⟩
  step5b {γ β δ β₁} hγβ hγδ _ hnepart _ hβ₁ne hβ₁ h₁δ := by
    let L₀ := canonicalLLGLabeling α
    obtain ⟨l1, l2⟩ := common_neighbor_of_two_diff_edges hnepart
      (canonicalLLGLabeling_spec α hγβ) (canonicalLLGLabeling_spec α hγδ) hβ₁ne hβ₁ h₁δ
    have e1 := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α hβ₁) l1
    have e2 := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α h₁δ) l2
    exact ⟨e1.1, e1.2.1, e1.2.2, e2.1, e2.2.1, e2.2.2⟩
  step5c {γ β δ} hγβ hγδ hpeq hdne hβδ := by
    let L₀ := canonicalLLGLabeling α
    have hs1 := canonicalLLGLabeling_spec α hγβ
    have hs2 := canonicalLLGLabeling_spec α hγδ
    have hβ_p : partColor α β.1 (L₀.part hγβ).1 (L₀.part hγβ).2 = L₀.dst hγβ :=
      ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hs1).2.2.1
    have hδ_p : partColor α δ.1 (L₀.part hγβ).1 (L₀.part hγβ).2 = L₀.dst hγδ := by
      have h2 := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hs2).2.2.1
      rw [← h2]
      exact congrArg (fun q : Σ c, compColorImage α c ↦ partColor α δ.1 q.1 q.2) hpeq
    have hother : ∀ q : Σ x, compColorImage α x, q ≠ L₀.part hγβ →
        partColor α β.1 q.1 q.2 = partColor α δ.1 q.1 q.2 := fun q hq ↦
      (partColor_eq_of_edge_other hs1 hq).symm.trans
        (partColor_eq_of_edge_other hs2 (hpeq ▸ hq))
    have e := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α hβδ)
      (hasLLGEdgeLabel_of_partColor hβ_p hδ_p hdne hother)
    exact ⟨e.1, e.2.1, e.2.2⟩
  step5d {γ β δ β₁} hγβ hγδ hcne hβ₁ne hβ₁ h₁δ := by
    let L₀ := canonicalLLGLabeling α
    have hnepart : L₀.part hγβ ≠ L₀.part hγδ := fun h ↦ hcne (congrArg Sigma.fst h)
    obtain ⟨l1, l2⟩ := common_neighbor_of_two_diff_edges hnepart
      (canonicalLLGLabeling_spec α hγβ) (canonicalLLGLabeling_spec α hγδ) hβ₁ne hβ₁ h₁δ
    have e1 := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α hβ₁) l1
    have e2 := hasLLGEdgeLabel_eq_label (canonicalLLGLabeling_spec α h₁δ) l2
    exact ⟨e1.1, e1.2.1, e1.2.2, e2.1, e2.2.1, e2.2.2⟩

/-- Lemma `lem:unique-LLG-labeling`: when `G` is finite, `k > χ(G)`, and `α` is a link
`k`-coloring, any edge labeling `L : LLGLabeling α` satisfying `IsAlgo3ValidLabeling α α₀ L`
labels every edge of `linkGraph α` by `HasLLGEdgeLabel α` and equals `canonicalLLGLabeling α`. -/
theorem unique_LLG_labeling {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (α₀ : linkOrbit α) {L : LLGLabeling α} (hL : IsAlgo3ValidLabeling α α₀ L) :
    (∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ),
      HasLLGEdgeLabel α β γ (L.part h).1 (L.part h).2 (L.src h) (L.dst h)) ∧
    L = canonicalLLGLabeling α := by
  have hconn : (linkGraph α).Connected := linkGraph_connected hk hα
  have hmain : ∀ (m : ℕ) {u v : linkOrbit α} (h : (linkGraph α).Adj u v),
      (linkGraph α).dist α₀ u ≤ m →
      HasLLGEdgeLabel α u v (L.part h).1 (L.part h).2 (L.src h) (L.dst h) := by
    intro m
    induction m with
    | zero =>
      intro u v h hdist
      have hu : u = α₀ := hconn.dist_eq_zero_iff.mp (Nat.le_zero.mp hdist) |>.symm
      subst hu
      exact hL.init h
    | succ m ih =>
      intro u v huv hdist
      by_cases hle : (linkGraph α).dist α₀ u ≤ m
      · exact ih huv hle
      · have heq : (linkGraph α).dist α₀ u = m + 1 := by omega
        obtain ⟨walk, hwalk⟩ := hconn.exists_walk_length_eq_dist α₀ u
        have hrev : walk.reverse.length = m + 1 := by simp [hwalk, heq]
        cases hq : walk.reverse with
        | nil => simp [hq] at hrev
        | cons huγ q =>
          rename_i γ
          have hqlen : q.length = m := by
            have hcons : (Walk.cons huγ q).length = q.length + 1 := Walk.length_cons huγ q
            rw [← hq, hrev] at hcons
            omega
          have hdistγ : (linkGraph α).dist α₀ γ ≤ m := by
            rw [dist_comm, ← hqlen]
            exact dist_le q
          let hγu : (linkGraph α).Adj γ u := huγ.symm
          have hγu_L := ih hγu hdistγ
          by_cases hvγ : v = γ
          · subst hvγ
            rw [L.part_symm hγu, L.src_symm hγu, L.dst_symm hγu]
            exact hasLLGEdgeLabel_symm hγu_L
          · obtain ⟨c', p', huv_can⟩ := hasLLGEdgeLabel_exists_of_adj huv
            let c := (L.part hγu).1
            let pγ := (L.part hγu).2
            let a₁ := L.src hγu
            let a₂ := L.dst hγu
            let b₁ := partColor α u.1 c' p'
            let b₂ := partColor α v.1 c' p'
            change HasLLGEdgeLabel α γ u c pγ a₁ a₂ at hγu_L
            change HasLLGEdgeLabel α u v c' p' b₁ b₂ at huv_can
            have h_vδ : ∀ (c₂ : G.ConnectedComponent) (p₂ : compColorImage α c₂)
                (d₁ d₂ : Fin k), (⟨c₂, p₂⟩ : Σ x, compColorImage α x) = ⟨c', p'⟩ →
                partColor α γ.1 c₂ p₂ = d₁ → partColor α v.1 c₂ p₂ = d₂ →
                ∀ {δ : linkOrbit α}, HasLLGEdgeLabel α γ δ c₂ p₂ d₁ d₂ →
                (⟨c₂, p₂⟩ : Σ x, compColorImage α x) ≠ ⟨c, pγ⟩ →
                HasLLGEdgeLabel α v δ c pγ a₂ a₁ := by
              intro c₂ p₂ d₁ d₂ hcp hγ2 hv2 δ hγδ hne2
              have hv_pγ : partColor α v.1 c pγ = a₂ :=
                (partColor_eq_of_edge_other huv_can (hcp ▸ hne2.symm)).symm.trans
                  ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.2.1
              have hδ_pγ : partColor α δ.1 c pγ = a₁ :=
                (partColor_eq_of_edge_other hγδ (q := ⟨c, pγ⟩) hne2.symm).symm.trans
                  ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.1
              refine hasLLGEdgeLabel_of_partColor hv_pγ hδ_pγ
                ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.2.2.1.symm fun q hqpγ ↦ ?_
              by_cases hqc2 : q = ⟨c₂, p₂⟩
              · subst hqc2
                exact hv2.trans ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ).2.2.1.symm
              · have h1 := (partColor_eq_of_edge_other huv_can (hcp ▸ hqc2)).symm
                have h2 := (partColor_eq_of_edge_other hγu_L hqpγ).symm
                exact h1.trans (h2.trans (partColor_eq_of_edge_other hγδ hqc2))
            by_cases hpart_eq : (⟨c', p'⟩ : Σ x, compColorImage α x) = ⟨c, pγ⟩
            · obtain ⟨hc', hp'⟩ := Sigma.ext_iff.mp hpart_eq
              have hc_eq : c' = c := hc'
              subst hc_eq
              obtain rfl : p' = pγ := eq_of_heq hp'
              have hb₂_ne : b₂ ≠ a₁ := by
                intro h
                apply hvγ
                refine linkOrbit_ext_one (h.trans
                  ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.1.symm) fun q hq ↦ ?_
                exact (partColor_eq_of_edge_other huv_can hq).symm.trans
                  (partColor_eq_of_edge_other hγu_L hq).symm
              have hb₁_eq : b₁ = a₂ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.2.1
              have hγv_can : HasLLGEdgeLabel α γ v c pγ a₁ b₂ :=
                hasLLGEdgeLabel_of_partColor
                  ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.1 rfl hb₂_ne.symm
                  fun q hq ↦ (partColor_eq_of_edge_other hγu_L hq).trans
                    (partColor_eq_of_edge_other huv_can hq)
              have hγv : (linkGraph α).Adj γ v :=
                ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγv_can).1
              have hγv_L := ih hγv hdistγ
              have eγv := hasLLGEdgeLabel_eq_label hγv_L hγv_can
              have hpart_γv : L.part hγu = L.part hγv := eγv.1.symm
              have hdst_ne : L.dst hγu ≠ L.dst hγv := by
                change a₂ ≠ L.dst hγv
                rw [eγv.2.2, ← hb₁_eq]
                exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp huv_can).2.2.2.1
              obtain ⟨s1, s2, s3⟩ := hL.step5c hγu hγv hpart_γv hdst_ne huv
              rw [s1, s2, s3, eγv.2.2]
              change HasLLGEdgeLabel α u v c pγ a₂ b₂
              rwa [hb₁_eq] at huv_can
            · by_cases hcc' : c' = c
              · subst hcc'
                have hp' : p' ≠ pγ := fun h ↦ hpart_eq (congrArg (Sigma.mk c) h)
                have hγp' : partColor α γ.1 c p' = b₁ :=
                  partColor_eq_of_edge_other hγu_L (sigma_mk_ne_of_ne hp')
                by_cases hb₂a₁ : b₂ = a₁
                · have ha₂_unused : ∀ a : compColorImage α c, partColor α γ.1 c a ≠ a₂ := by
                    intro a ha
                    by_cases hap : a = pγ
                    · subst hap
                      exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.2.2.1
                        (((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.1.symm.trans ha)
                    · have heq_u := partColor_eq_of_edge_other hγu_L (sigma_mk_ne_of_ne hap)
                      have hu_pγ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.2.1
                      exact hap (partColor_injective α u c
                        (heq_u.symm.trans (ha.trans hu_pγ.symm)))
                  obtain ⟨δ, hγδ_lab, _, _⟩ := update_partColor_in_linkOrbit γ c p' ha₂_unused
                  rw [hγp'] at hγδ_lab
                  have hγδ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ_lab).1
                  have hγδ_L := ih hγδ hdistγ
                  have eγδ := hasLLGEdgeLabel_eq_label hγδ_L hγδ_lab
                  obtain ⟨β₁, β₂, β₃, hpath, hβ₁_lab, _⟩ :=
                    exists_length4Path_of_same_target hp'.symm
                      (hasLLGEdgeLabel_symm hγu_L) hγδ_lab
                  have hβ₁_eq : β₁ = v := by
                    refine linkOrbit_ext_one (c₀ := c) (p₁ := p') ?_ fun q hq ↦ ?_
                    · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβ₁_lab).2.2.1.trans
                        (hb₂a₁.symm.trans
                          ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp huv_can).2.2.1.symm)
                    · exact (partColor_eq_of_edge_other hβ₁_lab hq).symm.trans
                        (partColor_eq_of_edge_other huv_can hq)
                  subst hβ₁_eq
                  have hpathd :=
                    (isClosedNeighborhoodAvoidingLength4Path_def _ _ _ _ _ _ _).mp hpath
                  have hdst_eq : L.dst hγu = L.dst hγδ := eγδ.2.2.symm
                  have hne_part : L.part hγu ≠ L.part hγδ := fun h ↦ hpart_eq (eγδ.1 ▸ h.symm)
                  have hc_eq : (L.part hγu).1 = (L.part hγδ).1 :=
                    (congrArg Sigma.fst eγδ.1).symm
                  obtain ⟨s1, s2, s3, _⟩ := hL.step5a hγu hγδ hc_eq hne_part hdst_eq hpath
                    huv hpathd.2.1 hpathd.2.2.1 hpathd.2.2.2.1
                  rw [s1, s2, s3, eγδ.1, eγδ.2.1]
                  change HasLLGEdgeLabel α u β₁ c p' b₁ a₁
                  rw [← hb₂a₁]
                  exact huv_can
                · have hb₂_unused : ∀ a : compColorImage α c, partColor α γ.1 c a ≠ b₂ := by
                    intro a ha
                    by_cases hap : a = pγ
                    · subst hap
                      exact hb₂a₁
                        (((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.1.symm.trans ha).symm
                    · have hu_a :=
                        (partColor_eq_of_edge_other hγu_L (sigma_mk_ne_of_ne hap)).symm.trans ha
                      by_cases hap' : a = p'
                      · subst hap'
                        exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp huv_can).2.2.2.1 hu_a
                      · have hv_a :=
                          (partColor_eq_of_edge_other huv_can (sigma_mk_ne_of_ne hap')).symm.trans
                            hu_a
                        exact hap' (partColor_injective α v c hv_a)
                  obtain ⟨δ, hγδ_lab, _, _⟩ := update_partColor_in_linkOrbit γ c p' hb₂_unused
                  rw [hγp'] at hγδ_lab
                  have hγδ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ_lab).1
                  have hγδ_L := ih hγδ hdistγ
                  have eγδ := hasLLGEdgeLabel_eq_label hγδ_L hγδ_lab
                  have hvδ_lab := h_vδ c p' b₁ b₂ rfl hγp' rfl hγδ_lab hpart_eq
                  have hvδ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hvδ_lab).1
                  have hc_eq : (L.part hγu).1 = (L.part hγδ).1 :=
                    (congrArg Sigma.fst eγδ.1).symm
                  have hne_part : L.part hγu ≠ L.part hγδ := fun h ↦ hpart_eq (eγδ.1 ▸ h.symm)
                  have hdst_ne : L.dst hγu ≠ L.dst hγδ := by
                    rw [eγδ.2.2]
                    have hu_pγ : partColor α v.1 c pγ = a₂ :=
                      (partColor_eq_of_edge_other huv_can (sigma_mk_ne_of_ne hp'.symm)).symm.trans
                        ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγu_L).2.2.1
                    intro h
                    exact hp'.symm (partColor_injective α v c (hu_pγ.trans h))
                  obtain ⟨s1, s2, s3, _⟩ :=
                    hL.step5b hγu hγδ hc_eq hne_part hdst_ne hvγ huv hvδ
                  rw [s1, s2, s3, eγδ.1, eγδ.2.1, eγδ.2.2]
                  exact huv_can
              · have hγp' : partColor α γ.1 c' p' = b₁ :=
                  partColor_eq_of_edge_other hγu_L (q := ⟨c', p'⟩)
                    (fun h ↦ hcc' (Sigma.ext_iff.mp h).1)
                have hb₂_unused : ∀ a : compColorImage α c', partColor α γ.1 c' a ≠ b₂ := by
                  intro a ha
                  have hu_a := (partColor_eq_of_edge_other hγu_L (q := ⟨c', a⟩)
                    (fun h ↦ hcc' (Sigma.ext_iff.mp h).1)).symm.trans ha
                  by_cases hap' : a = p'
                  · subst hap'
                    exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp huv_can).2.2.2.1 hu_a
                  · have hv_a :=
                      (partColor_eq_of_edge_other huv_can (sigma_mk_ne_of_ne hap')).symm.trans hu_a
                    exact hap' (partColor_injective α v c' hv_a)
                obtain ⟨δ, hγδ_lab, _, _⟩ := update_partColor_in_linkOrbit γ c' p' hb₂_unused
                rw [hγp'] at hγδ_lab
                have hγδ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγδ_lab).1
                have hγδ_L := ih hγδ hdistγ
                have eγδ := hasLLGEdgeLabel_eq_label hγδ_L hγδ_lab
                have hvδ_lab := h_vδ c' p' b₁ b₂ rfl hγp' rfl hγδ_lab hpart_eq
                have hvδ := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hvδ_lab).1
                have hc_ne : (L.part hγu).1 ≠ (L.part hγδ).1 := by
                  rw [eγδ.1]
                  exact Ne.symm hcc'
                obtain ⟨s1, s2, s3, _⟩ := hL.step5d hγu hγδ hc_ne hvγ huv hvδ
                rw [s1, s2, s3, eγδ.1, eγδ.2.1, eγδ.2.2]
                exact huv_can
  have hAll : ∀ {β γ : linkOrbit α} (h : (linkGraph α).Adj β γ),
      HasLLGEdgeLabel α β γ (L.part h).1 (L.part h).2 (L.src h) (L.dst h) :=
    fun {β γ} h ↦ hmain ((linkGraph α).dist α₀ β) h le_rfl
  refine ⟨hAll, llgLabeling_ext (fun {β γ} h ↦ ?_) (fun {β γ} h ↦ ?_) (fun {β γ} h ↦ ?_)⟩
  · exact (hasLLGEdgeLabel_eq_label (hAll h) (canonicalLLGLabeling_spec α h)).1
  · exact (hasLLGEdgeLabel_eq_label (hAll h) (canonicalLLGLabeling_spec α h)).2.1
  · exact (hasLLGEdgeLabel_eq_label (hAll h) (canonicalLLGLabeling_spec α h)).2.2

end ConsistencyAndUniqueness

section AbstractIso

/-- The abstract link orbit `[αC]` in a graph `C` equipped with
`e : C ≃g G.recoloringGraph (Fin k)`: all vertices `x : U` whose image `e x` is
component-permutation equivalent to `e αC`. -/
abbrev abstractLinkOrbit {U V : Type*} {C : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (e : C ≃g G.recoloringGraph (Fin k)) (αC : U) : Type _ :=
  {x : U // AreEquivalentColorings (e αC) (e x)}

theorem abstractLinkOrbit_def {U V : Type*} {C : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (e : C ≃g G.recoloringGraph (Fin k)) (αC : U) :
    abstractLinkOrbit e αC = {x : U // AreEquivalentColorings (e αC) (e x)} := by
  rfl

/-- The link graph structure on `abstractLinkOrbit e αC` induced via `e`. -/
noncomputable def abstractLinkGraph {U V : Type*} {C : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (e : C ≃g G.recoloringGraph (Fin k)) (αC : U) : SimpleGraph (abstractLinkOrbit e αC) :=
  SimpleGraph.comap (fun x : abstractLinkOrbit e αC ↦ (⟨e x.1, x.2⟩ : linkOrbit (e αC)))
    (linkGraph (e αC))

@[simp]
theorem abstractLinkGraph_adj {U V : Type*} {C : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (e : C ≃g G.recoloringGraph (Fin k)) (αC : U) (x y : abstractLinkOrbit e αC) :
    (abstractLinkGraph e αC).Adj x y ↔
      (linkGraph (e αC)).Adj ⟨e x.1, x.2⟩ ⟨e y.1, y.2⟩ := Iff.rfl

/-- Canonical graph isomorphism between `abstractLinkGraph e αC` and `linkGraph (e αC)`. -/
noncomputable def abstractLinkGraphIso {U V : Type*} {C : SimpleGraph U} {G : SimpleGraph V}
    {k : ℕ} (e : C ≃g G.recoloringGraph (Fin k)) (αC : U) :
    abstractLinkGraph e αC ≃g linkGraph (e αC) where
  toFun x := ⟨e x.1, x.2⟩
  invFun β := ⟨e.symm β.1, by rw [e.apply_symm_apply]; exact β.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv β := Subtype.ext (e.apply_symm_apply β.1)
  map_rel_iff' := Iff.rfl

@[simp]
theorem abstractLinkGraphIso_apply {U V : Type*} {C : SimpleGraph U} {G : SimpleGraph V}
    {k : ℕ} (e : C ≃g G.recoloringGraph (Fin k)) (αC : U) (x : abstractLinkOrbit e αC) :
    abstractLinkGraphIso e αC x = ⟨e x.1, x.2⟩ := by
  rfl

/-- Edge labeling of an abstract graph `LG` with labels in parts and colors of a coloring `α` of
`G`. -/
structure AbstractLLGLabeling {W V : Type*} (LG : SimpleGraph W) {G : SimpleGraph V} {k : ℕ}
    (α : G.Coloring (Fin k)) where
  /-- Connected component and component color-class part assigned to a directed edge. -/
  part : ∀ {u v : W}, LG.Adj u v → Σ c : G.ConnectedComponent, compColorImage α c
  /-- Color assigned to the source endpoint on the edge's part. -/
  src : ∀ {u v : W}, LG.Adj u v → Fin k
  /-- Color assigned to the target endpoint on the edge's part. -/
  dst : ∀ {u v : W}, LG.Adj u v → Fin k
  src_ne_dst : ∀ {u v : W} (h : LG.Adj u v), src h ≠ dst h
  part_symm : ∀ {u v : W} (h : LG.Adj u v), part h.symm = part h
  src_symm : ∀ {u v : W} (h : LG.Adj u v), src h.symm = dst h
  dst_symm : ∀ {u v : W} (h : LG.Adj u v), dst h.symm = src h

/-- Algorithm 3 validity conditions for `L : AbstractLLGLabeling LG α` with isomorphism
`φ : LG ≃g linkGraph α` and base vertex `v₀ : W`. -/
structure IsAbstractAlgo3ValidLabeling {W V : Type*} {LG : SimpleGraph W}
    {G : SimpleGraph V} {k : ℕ} {α : G.Coloring (Fin k)}
    (φ : LG ≃g linkGraph α) (v₀ : W) (L : AbstractLLGLabeling LG α) : Prop where
  init : ∀ {v : W} (h : LG.Adj v₀ v),
    HasLLGEdgeLabel α (φ v₀) (φ v) (L.part h).1 (L.part h).2 (L.src h) (L.dst h)
  step5a : ∀ {γ β δ β₁ β₂ β₃ : W}
      (hγβ : LG.Adj γ β) (hγδ : LG.Adj γ δ),
      (L.part hγβ).1 = (L.part hγδ).1 →
      L.part hγβ ≠ L.part hγδ →
      L.dst hγβ = L.dst hγδ →
      IsClosedNeighborhoodAvoidingLength4Path LG γ β δ β₁ β₂ β₃ →
      ∀ (hβ₁ : LG.Adj β β₁) (h₁₂ : LG.Adj β₁ β₂)
        (h₂₃ : LG.Adj β₂ β₃) (h₃δ : LG.Adj β₃ δ),
        L.part hβ₁ = L.part hγδ ∧ L.src hβ₁ = L.src hγδ ∧ L.dst hβ₁ = L.src hγβ ∧
        L.part h₁₂ = L.part hγβ ∧ L.src h₁₂ = L.dst hγβ ∧ L.dst h₁₂ = L.src hγδ ∧
        L.part h₂₃ = L.part hγδ ∧ L.src h₂₃ = L.src hγβ ∧ L.dst h₂₃ = L.dst hγβ ∧
        L.part h₃δ = L.part hγβ ∧ L.src h₃δ = L.src hγδ ∧ L.dst h₃δ = L.src hγβ
  step5b : ∀ {γ β δ β₁ : W}
      (hγβ : LG.Adj γ β) (hγδ : LG.Adj γ δ),
      (L.part hγβ).1 = (L.part hγδ).1 →
      L.part hγβ ≠ L.part hγδ →
      L.dst hγβ ≠ L.dst hγδ →
      β₁ ≠ γ →
      ∀ (hβ₁ : LG.Adj β β₁) (h₁δ : LG.Adj β₁ δ),
        L.part hβ₁ = L.part hγδ ∧ L.src hβ₁ = L.src hγδ ∧ L.dst hβ₁ = L.dst hγδ ∧
        L.part h₁δ = L.part hγβ ∧ L.src h₁δ = L.dst hγβ ∧ L.dst h₁δ = L.src hγβ
  step5c : ∀ {γ β δ : W}
      (hγβ : LG.Adj γ β) (hγδ : LG.Adj γ δ),
      L.part hγβ = L.part hγδ →
      L.dst hγβ ≠ L.dst hγδ →
      ∀ hβδ : LG.Adj β δ,
        L.part hβδ = L.part hγβ ∧ L.src hβδ = L.dst hγβ ∧ L.dst hβδ = L.dst hγδ
  step5d : ∀ {γ β δ β₁ : W}
      (hγβ : LG.Adj γ β) (hγδ : LG.Adj γ δ),
      (L.part hγβ).1 ≠ (L.part hγδ).1 →
      β₁ ≠ γ →
      ∀ (hβ₁ : LG.Adj β β₁) (h₁δ : LG.Adj β₁ δ),
        L.part hβ₁ = L.part hγδ ∧ L.src hβ₁ = L.src hγδ ∧ L.dst hβ₁ = L.dst hγδ ∧
        L.part h₁δ = L.part hγβ ∧ L.src h₁δ = L.dst hγβ ∧ L.dst h₁δ = L.src hγβ

private lemma isClosedNeighborhoodAvoidingLength4Path_iso {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂)
    {α₀ α₁ α₂ β γ δ : W₂}
    (h : IsClosedNeighborhoodAvoidingLength4Path G₂ α₀ α₁ α₂ β γ δ) :
    IsClosedNeighborhoodAvoidingLength4Path G₁ (φ.symm α₀) (φ.symm α₁) (φ.symm α₂)
      (φ.symm β) (φ.symm γ) (φ.symm δ) := by
  rw [isClosedNeighborhoodAvoidingLength4Path_def] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, hβ0, hβn, hγ0, hγn, hδ0, hδn, hβu, hδu⟩
  refine ⟨φ.symm.map_rel_iff.mpr h1, φ.symm.map_rel_iff.mpr h2,
    φ.symm.map_rel_iff.mpr h3, φ.symm.map_rel_iff.mpr h4,
    fun h ↦ hβ0 (φ.symm.injective h), fun h ↦ hβn (φ.symm.map_rel_iff.mp h),
    fun h ↦ hγ0 (φ.symm.injective h), fun h ↦ hγn (φ.symm.map_rel_iff.mp h),
    fun h ↦ hδ0 (φ.symm.injective h), fun h ↦ hδn (φ.symm.map_rel_iff.mp h),
    fun ζ hζ1 hζ2 ↦ ?_, fun ζ hζ1 hζ2 ↦ ?_⟩
  · have hφζ := hβu (φ ζ) (by simpa using φ.map_rel_iff.mpr hζ1)
      (by simpa using φ.map_rel_iff.mpr hζ2)
    exact φ.symm_apply_apply ζ ▸ congrArg φ.symm hφζ
  · have hφζ := hδu (φ ζ) (by simpa using φ.map_rel_iff.mpr hζ1)
      (by simpa using φ.map_rel_iff.mpr hζ2)
    exact φ.symm_apply_apply ζ ▸ congrArg φ.symm hφζ

private lemma hasLLGEdgeLabel_of_congr_adj {W V : Type*} {LG : SimpleGraph W}
    {G : SimpleGraph V} {k : ℕ} {α : G.Coloring (Fin k)} (φ : LG ≃g linkGraph α)
    (L : AbstractLLGLabeling LG α) {u u' v v' : W} (hu : u = u') (hv : v = v')
    (h : LG.Adj u v) (h' : LG.Adj u' v')
    (hlab : HasLLGEdgeLabel α (φ u) (φ v) (L.part h).1 (L.part h).2 (L.src h) (L.dst h)) :
    HasLLGEdgeLabel α (φ u') (φ v') (L.part h').1 (L.part h').2 (L.src h') (L.dst h') := by
  subst hu
  subst hv
  exact hlab

private lemma abstractLLGLabeling_congr {W V : Type*} {LG : SimpleGraph W}
    {G : SimpleGraph V} {k : ℕ} {α : G.Coloring (Fin k)} (L : AbstractLLGLabeling LG α)
    {u u' v v' : W} (hu : u = u') (hv : v = v') (h : LG.Adj u v) (h' : LG.Adj u' v') :
    L.part h = L.part h' ∧ L.src h = L.src h' ∧ L.dst h = L.dst h' := by
  subst hu
  subst hv
  exact ⟨rfl, rfl, rfl⟩

/-- Lemma `lem:unique-LLG-labeling` across an abstract isomorphism `e : C ≃g G.recoloringGraph
(Fin k)`: any Algorithm 3 valid labeling on `abstractLinkGraph e αC` coincides with the pullback
of `canonicalLLGLabeling (e αC)` and satisfies `HasLLGEdgeLabel (e αC)` on every edge. -/
theorem unique_LLG_labeling_of_iso {U V : Type*} [Finite V]
    {C : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) (e : C ≃g G.recoloringGraph (Fin k))
    (αC : U) (hα : IsLinkColoring (e αC))
    (L : AbstractLLGLabeling (abstractLinkGraph e αC) (e αC))
    (hL : IsAbstractAlgo3ValidLabeling (abstractLinkGraphIso e αC)
      ⟨αC, areEquivalentColorings_refl _⟩ L) :
    (∀ {x y : abstractLinkOrbit e αC} (h : (abstractLinkGraph e αC).Adj x y),
      HasLLGEdgeLabel (e αC) (abstractLinkGraphIso e αC x) (abstractLinkGraphIso e αC y)
        (L.part h).1 (L.part h).2 (L.src h) (L.dst h)) ∧
    (∀ {x y : abstractLinkOrbit e αC} (h : (abstractLinkGraph e αC).Adj x y),
      let L₀ := canonicalLLGLabeling (e αC)
      let h' := (abstractLinkGraphIso e αC).map_rel_iff.mpr h
      L.part h = L₀.part h' ∧ L.src h = L₀.src h' ∧ L.dst h = L₀.dst h') := by
  let φ := abstractLinkGraphIso e αC
  let v₀ : abstractLinkOrbit e αC := ⟨αC, areEquivalentColorings_refl _⟩
  let pushL : LLGLabeling (e αC) :=
    { part := fun {_ _} h ↦ L.part (φ.symm.map_rel_iff.mpr h)
      src := fun {_ _} h ↦ L.src (φ.symm.map_rel_iff.mpr h)
      dst := fun {_ _} h ↦ L.dst (φ.symm.map_rel_iff.mpr h)
      src_ne_dst := fun {_ _} h ↦ L.src_ne_dst (φ.symm.map_rel_iff.mpr h)
      part_symm := fun {_ _} h ↦ L.part_symm (φ.symm.map_rel_iff.mpr h)
      src_symm := fun {_ _} h ↦ L.src_symm (φ.symm.map_rel_iff.mpr h)
      dst_symm := fun {_ _} h ↦ L.dst_symm (φ.symm.map_rel_iff.mpr h) }
  have hpush : IsAlgo3ValidLabeling (e αC) (φ v₀) pushL :=
    { init := fun {β} h ↦ by
        have hadj : (abstractLinkGraph e αC).Adj v₀ (φ.symm β) := by
          rw [← φ.map_rel_iff, φ.apply_symm_apply]
          exact h
        have h' := hasLLGEdgeLabel_of_congr_adj φ L (φ.symm_apply_apply v₀).symm rfl hadj
          (φ.symm.map_rel_iff.mpr h) (hL.init hadj)
        rwa [φ.apply_symm_apply (φ v₀), φ.apply_symm_apply β] at h'
      step5a := fun {γ β δ β₁ β₂ β₃} hγβ hγδ hc hne hdst hpath hβ₁ h₁₂ h₂₃ h₃δ ↦
        hL.step5a (φ.symm.map_rel_iff.mpr hγβ) (φ.symm.map_rel_iff.mpr hγδ) hc hne hdst
          (isClosedNeighborhoodAvoidingLength4Path_iso φ hpath)
          (φ.symm.map_rel_iff.mpr hβ₁) (φ.symm.map_rel_iff.mpr h₁₂)
          (φ.symm.map_rel_iff.mpr h₂₃) (φ.symm.map_rel_iff.mpr h₃δ)
      step5b := fun {γ β δ β₁} hγβ hγδ hc hne hdst hβ₁ne hβ₁ h₁δ ↦
        hL.step5b (φ.symm.map_rel_iff.mpr hγβ) (φ.symm.map_rel_iff.mpr hγδ) hc hne hdst
          (fun h ↦ hβ₁ne (φ.symm.injective h))
          (φ.symm.map_rel_iff.mpr hβ₁) (φ.symm.map_rel_iff.mpr h₁δ)
      step5c := fun {γ β δ} hγβ hγδ hpeq hdne hβδ ↦
        hL.step5c (φ.symm.map_rel_iff.mpr hγβ) (φ.symm.map_rel_iff.mpr hγδ) hpeq hdne
          (φ.symm.map_rel_iff.mpr hβδ)
      step5d := fun {γ β δ β₁} hγβ hγδ hcne hβ₁ne hβ₁ h₁δ ↦
        hL.step5d (φ.symm.map_rel_iff.mpr hγβ) (φ.symm.map_rel_iff.mpr hγδ) hcne
          (fun h ↦ hβ₁ne (φ.symm.injective h))
          (φ.symm.map_rel_iff.mpr hβ₁) (φ.symm.map_rel_iff.mpr h₁δ) }
  obtain ⟨hAll, hEq⟩ := unique_LLG_labeling hk hα (φ v₀) hpush
  refine ⟨fun {x y} h ↦ ?_, fun {x y} h ↦ ?_⟩
  · have h' := φ.map_rel_iff.mpr h
    have hc := abstractLLGLabeling_congr L (φ.symm_apply_apply x).symm
      (φ.symm_apply_apply y).symm h (φ.symm.map_rel_iff.mpr h')
    have hlab := hAll h'
    change HasLLGEdgeLabel (e αC) (φ x) (φ y)
      (L.part (φ.symm.map_rel_iff.mpr h')).1 (L.part (φ.symm.map_rel_iff.mpr h')).2
      (L.src (φ.symm.map_rel_iff.mpr h')) (L.dst (φ.symm.map_rel_iff.mpr h')) at hlab
    rwa [← hc.1, ← hc.2.1, ← hc.2.2] at hlab
  · have h' := φ.map_rel_iff.mpr h
    have hc := abstractLLGLabeling_congr L (φ.symm_apply_apply x).symm
      (φ.symm_apply_apply y).symm h (φ.symm.map_rel_iff.mpr h')
    have hp : pushL.part h' = (canonicalLLGLabeling (e αC)).part h' := by rw [hEq]
    have hs : pushL.src h' = (canonicalLLGLabeling (e αC)).src h' := by rw [hEq]
    have hd : pushL.dst h' = (canonicalLLGLabeling (e αC)).dst h' := by rw [hEq]
    exact ⟨hc.1.trans hp, hc.2.1.trans hs, hc.2.2.trans hd⟩

end AbstractIso

end Papers.arxiv_2504_20978
