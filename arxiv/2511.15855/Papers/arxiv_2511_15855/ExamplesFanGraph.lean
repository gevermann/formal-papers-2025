module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.ExamplesGraphs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Example 4 and Remark 8 (Triangular Column Graph) for `arXiv:2511.15855`

This module constructs and analyzes Example 4 (Section 3, p. 7) and Remark 8
(Section 4, p. 10) of V. Manuilov, *Paths in graphs: bounded geometry and property A*
(`arXiv:2511.15855`), under standard Lean axioms:

* `Example4Vert`, `Example4Edge`, `example4Graph`: the triangular fan/column graph on
  `{p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ)}` with top ray, bottom ray, and vertical columns of length
  $2k$.
* `example4Graph_loopless`, `example4Graph_connected`, `example4Graph_hasUniformlyBoundedDegree`
  (maximum degree $3$).
* `example4Graph_cycle_characterization`: every cycle has the form `example4CycleEdges i j`
  ($i < j$) and exact length $4j$.
* `example4Graph_hasControlledCycles`: `example4Graph` has controlled cycles.
* `example4Graph_endpointSimplePath_infinite` (Remark 8): $P_{(1,1)}(\Gamma)$ is infinite.
* `example4Graph_cycles_le_finite`, `example4Graph_cycles_le_bound`: finiteness and uniform
  bound on cycles of length $\le n$ (helper for Example 7).
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

section Example4Fan

/-- Vertices of Example 4 (Section 3, p. 7): lattice points `(k, y)` with
`k : ℕ` and `-k ≤ y ≤ k`. -/
abbrev Example4Vert : Type := {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ)}

/-- Root vertex `(0, 0)` of `example4Graph`. -/
def example4Root : Example4Vert := ⟨(0, 0), by simp⟩

/-- Top boundary vertex `(k, k)` of column `k` in `example4Graph`. -/
def example4Top (k : ℕ) : Example4Vert := ⟨(k, (k : ℤ)), by simp⟩

/-- Bottom boundary vertex `(k, -k)` of column `k` in `example4Graph`. -/
def example4Bot (k : ℕ) : Example4Vert := ⟨(k, -(k : ℤ)), by simp⟩

/-- Vertex `(1, 1)` of `example4Graph` used in Remark 8. -/
def example4TopOne : Example4Vert := example4Top 1

theorem example4TopOne_eq : example4TopOne = example4Top 1 := by rfl

/-- The $m$-th vertex up column `k` ($0 \le m \le 2k$), at height `m - k`. -/
def example4ColVert (k m : ℕ) (hm : m ≤ 2 * k) : Example4Vert :=
  ⟨(k, (m : ℤ) - (k : ℤ)), by rw [abs_le]; omega⟩

/-- Edges of Example 4 (Section 3, p. 7): top ray edges `top k`, bottom ray
edges `bot k`, and vertical column edges `vert k m` ($0 \le m < 2k$). -/
inductive Example4Edge
  | top (k : ℕ)
  | bot (k : ℕ)
  | vert (k : ℕ) (m : Fin (2 * k))
  deriving DecidableEq

instance instCountableExample4Edge : Countable Example4Edge := by
  let f : Example4Edge → (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) := fun e ↦ match e with
    | .top k => Sum.inl (Sum.inl k)
    | .bot k => Sum.inl (Sum.inr k)
    | .vert k m => Sum.inr (k, m.1)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;>
      simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
    · exact congrArg Example4Edge.top h
    · exact congrArg Example4Edge.bot h
    · rcases h with ⟨rfl, hm⟩; exact congrArg (Example4Edge.vert _) (Fin.ext hm)
  exact hf.countable

/-- Source endpoint of an edge in `example4Graph`. -/
def example4Src : Example4Edge → Example4Vert
  | .top k => example4Top k
  | .bot k => example4Bot k
  | .vert k m => example4ColVert k m.1 (by omega)

/-- Target endpoint of an edge in `example4Graph`. -/
def example4Dst : Example4Edge → Example4Vert
  | .top k => example4Top (k + 1)
  | .bot k => example4Bot (k + 1)
  | .vert k m => example4ColVert k (m.1 + 1) (by omega)

/-- **Example 4** (Section 3, p. 7): the triangular fan/column graph. -/
def example4Graph : Graph Example4Vert Example4Edge :=
  graphOfEnds example4Src example4Dst

@[simp]
theorem example4Graph_vertexSet : example4Graph.vertexSet = Set.univ :=
  graphOfEnds_vertexSet example4Src example4Dst

@[simp]
theorem example4Graph_isLink (e : Example4Edge) (x y : Example4Vert) :
    example4Graph.IsLink e x y ↔
      (x = example4Src e ∧ y = example4Dst e) ∨ (x = example4Dst e ∧ y = example4Src e) :=
  graphOfEnds_isLink example4Src example4Dst e x y

@[simp]
theorem example4Graph_inc (e : Example4Edge) (x : Example4Vert) :
    example4Graph.Inc e x ↔ x = example4Src e ∨ x = example4Dst e :=
  graphOfEnds_inc example4Src example4Dst e x

theorem example4Graph_isLink_top (k : ℕ) :
    example4Graph.IsLink (.top k) (example4Top k) (example4Top (k + 1)) :=
  (example4Graph_isLink _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

theorem example4Graph_isLink_bot (k : ℕ) :
    example4Graph.IsLink (.bot k) (example4Bot k) (example4Bot (k + 1)) :=
  (example4Graph_isLink _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

theorem example4Graph_isLink_vert (k : ℕ) (m : Fin (2 * k)) :
    example4Graph.IsLink (.vert k m)
      (example4ColVert k m.1 (by omega)) (example4ColVert k (m.1 + 1) (by omega)) :=
  (example4Graph_isLink _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

instance example4Graph_loopless : example4Graph.Loopless := by
  refine graphOfEnds_loopless ?_
  intro e h
  cases e with
  | top k =>
    have := congrArg (fun v : Example4Vert ↦ v.1.1) h
    simp [example4Src, example4Dst, example4Top] at this
  | bot k =>
    have := congrArg (fun v : Example4Vert ↦ v.1.1) h
    simp [example4Src, example4Dst, example4Bot] at this
  | vert k m =>
    have := congrArg (fun v : Example4Vert ↦ v.1.2) h
    simp [example4Src, example4Dst, example4ColVert] at this

private lemma notMem_support_tail_of_isPath {V E : Type*} {G : Graph V E} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons e h q =>
    have hnd := hp.support_nodup
    rw [Graph.Walk.support_cons, List.nodup_cons] at hnd
    simpa using hnd.1

/-- Walk of `d` steps along the top ray from `(i, i)` to `(i + d, i + d)`. -/
def example4TopRay (i : ℕ) : ∀ d : ℕ, example4Graph.Walk (example4Top i) (example4Top (i + d))
  | 0 => Graph.Walk.nil
  | d + 1 =>
    (example4TopRay i d).append
      (Graph.Walk.cons (.top (i + d)) (example4Graph_isLink_top (i + d)) Graph.Walk.nil)

/-- Walk along the top ray from `(i, i)` to `(j, j)` (`i ≤ j`). -/
def example4TopWalk (i j : ℕ) (hij : i ≤ j) :
    example4Graph.Walk (example4Top i) (example4Top j) :=
  (example4TopRay i (j - i)).copy rfl (congrArg example4Top (Nat.add_sub_cancel' hij))

/-- Walk of `d` steps along the bottom ray from `(i, -i)` to `(i + d, -(i + d))`. -/
def example4BotRay (i : ℕ) : ∀ d : ℕ, example4Graph.Walk (example4Bot i) (example4Bot (i + d))
  | 0 => Graph.Walk.nil
  | d + 1 =>
    (example4BotRay i d).append
      (Graph.Walk.cons (.bot (i + d)) (example4Graph_isLink_bot (i + d)) Graph.Walk.nil)

/-- Walk along the bottom ray from `(i, -i)` to `(j, -j)` (`i ≤ j`). -/
def example4BotWalk (i j : ℕ) (hij : i ≤ j) :
    example4Graph.Walk (example4Bot i) (example4Bot j) :=
  (example4BotRay i (j - i)).copy rfl (congrArg example4Bot (Nat.add_sub_cancel' hij))

/-- Partial walk up column `k` from `(k, -k)` to `(k, m - k)` (`m ≤ 2k`). -/
def example4ColPrefix (k : ℕ) :
    ∀ m : ℕ, (hm : m ≤ 2 * k) → example4Graph.Walk (example4ColVert k 0 (Nat.zero_le _))
      (example4ColVert k m hm)
  | 0, _ => Graph.Walk.nil
  | m + 1, hm =>
    (example4ColPrefix k m (by omega)).append
      (Graph.Walk.cons (.vert k ⟨m, by omega⟩) (example4Graph_isLink_vert k ⟨m, by omega⟩)
        Graph.Walk.nil)

/-- Full walk up column `k` from `(k, -k)` to `(k, k)`. -/
def example4ColWalk (k : ℕ) : example4Graph.Walk (example4Bot k) (example4Top k) :=
  (example4ColPrefix k (2 * k) le_rfl).copy
    (Subtype.ext (Prod.ext rfl (by simp [example4ColVert, example4Bot])))
    (Subtype.ext (Prod.ext rfl (by simp [example4ColVert, example4Top]; omega)))

/-- `example4Graph` is connected. -/
theorem example4Graph_connected : example4Graph.Connected := by
  refine graphOfEnds_connected example4Root ?_
  rintro ⟨⟨k, y⟩, hy⟩
  have hbot : example4Graph.Reachable example4Root (example4Bot k) := by
    have h0 : example4Root = example4Bot 0 := Subtype.ext (by simp [example4Root, example4Bot])
    rw [h0]
    exact (example4BotWalk 0 k (Nat.zero_le k)).reachable (by simp)
  have hlo : -(k : ℤ) ≤ y := (abs_le.mp hy).1
  have hhi : y ≤ (k : ℤ) := (abs_le.mp hy).2
  let m : ℕ := (y + (k : ℤ)).toNat
  have hm : m ≤ 2 * k := by omega
  have hstart : example4ColVert k 0 (Nat.zero_le _) = example4Bot k :=
    Subtype.ext (Prod.ext rfl (by simp [example4ColVert, example4Bot]))
  have hend : example4ColVert k m hm = ⟨(k, y), hy⟩ :=
    Subtype.ext (Prod.ext rfl (by simp only [example4ColVert, m]; omega))
  exact hbot.trans (((example4ColPrefix k m hm).copy hstart hend).reachable (by simp))

/-- Every vertex of `example4Graph` has extended degree at most $3$, so `example4Graph` has
uniformly bounded degree. -/
theorem example4Graph_hasUniformlyBoundedDegree : HasUniformlyBoundedDegree example4Graph := by
  rw [hasUniformlyBoundedDegree_iff]
  refine ⟨3, fun v _ ↦ ?_⟩
  rcases v with ⟨⟨k, y⟩, hy⟩
  have hlo : -(k : ℤ) ≤ y := (abs_le.mp hy).1
  have hhi : y ≤ (k : ℤ) := (abs_le.mp hy).2
  cases k with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0
    refine eDegree_le_of_incidenceSet_subset (F := {.top 0, .bot 0}) ?_
      (Finset.card_le_two.trans (by omega))
    intro e hinc
    rw [Graph.mem_incidenceSet, example4Graph_inc] at hinc
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    cases e with
    | top a =>
      rcases hinc with h | h <;>
        have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h <;>
        simp [example4Src, example4Dst, example4Top] at h1
      exact Or.inl (congrArg Example4Edge.top h1.symm)
    | bot a =>
      rcases hinc with h | h <;>
        have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h <;>
        simp [example4Src, example4Dst, example4Bot] at h1
      exact Or.inr (congrArg Example4Edge.bot h1.symm)
    | vert a m =>
      rcases hinc with h | h <;>
      · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
        simp only [example4Src, example4Dst, example4ColVert] at h1
        subst h1
        exact absurd m.2 (by simp)
  | succ k =>
    by_cases htop : y = ((k + 1 : ℕ) : ℤ)
    · subst htop
      let F : Finset Example4Edge :=
        {.top k, .top (k + 1), .vert (k + 1) ⟨2 * (k + 1) - 1, by omega⟩}
      have hcard3 : F.card ≤ 3 := by
        have h1 := Finset.card_insert_le (Example4Edge.top k)
          ({.top (k + 1), .vert (k + 1) ⟨2 * (k + 1) - 1, by omega⟩} : Finset Example4Edge)
        have h2 := Finset.card_le_two (a := Example4Edge.top (k + 1))
          (b := Example4Edge.vert (k + 1) ⟨2 * (k + 1) - 1, by omega⟩)
        exact h1.trans (by omega)
      refine eDegree_le_of_incidenceSet_subset (F := F) ?_ hcard3
      intro e hinc
      rw [Graph.mem_incidenceSet, example4Graph_inc] at hinc
      simp only [Finset.mem_coe, F, Finset.mem_insert, Finset.mem_singleton]
      cases e with
      | top a =>
        rcases hinc with h | h <;>
          have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h <;>
          simp only [example4Src, example4Dst, example4Top] at h1
        · exact Or.inr (Or.inl (congrArg Example4Edge.top (by omega)))
        · exact Or.inl (congrArg Example4Edge.top (by omega))
      | bot a =>
        rcases hinc with h | h <;>
          have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h <;>
          simp only [example4Src, example4Dst, example4Bot] at h2 <;> omega
      | vert a m =>
        rcases hinc with h | h <;>
        · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
          have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
          simp only [example4Src, example4Dst, example4ColVert] at h1 h2
          subst h1
          have hmlt := m.2
          first | omega | exact Or.inr (Or.inr (by congr 1; exact Fin.ext (by dsimp; omega)))
    · by_cases hbot : y = -((k + 1 : ℕ) : ℤ)
      · subst hbot
        let F : Finset Example4Edge :=
          {.bot k, .bot (k + 1), .vert (k + 1) ⟨0, by omega⟩}
        have hcard3 : F.card ≤ 3 := by
          have h1 := Finset.card_insert_le (Example4Edge.bot k)
            ({.bot (k + 1), .vert (k + 1) ⟨0, by omega⟩} : Finset Example4Edge)
          have h2 := Finset.card_le_two (a := Example4Edge.bot (k + 1))
            (b := Example4Edge.vert (k + 1) ⟨0, by omega⟩)
          exact h1.trans (by omega)
        refine eDegree_le_of_incidenceSet_subset (F := F) ?_ hcard3
        intro e hinc
        rw [Graph.mem_incidenceSet, example4Graph_inc] at hinc
        simp only [Finset.mem_coe, F, Finset.mem_insert, Finset.mem_singleton]
        cases e with
        | top a =>
          rcases hinc with h | h <;>
            have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h <;>
            simp only [example4Src, example4Dst, example4Top] at h2 <;> omega
        | bot a =>
          rcases hinc with h | h <;>
            have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h <;>
            simp only [example4Src, example4Dst, example4Bot] at h1
          · exact Or.inr (Or.inl (congrArg Example4Edge.bot (by omega)))
          · exact Or.inl (congrArg Example4Edge.bot (by omega))
        | vert a m =>
          rcases hinc with h | h <;>
          · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
            have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
            simp only [example4Src, example4Dst, example4ColVert] at h1 h2
            subst h1
            first | omega | exact Or.inr (Or.inr (by congr 1; exact Fin.ext (by dsimp; omega)))
      · let m : ℕ := (y + ((k + 1 : ℕ) : ℤ)).toNat
        have hm_pos : 0 < m := by omega
        have hm_lt : m < 2 * (k + 1) := by omega
        let e₁ : Example4Edge := .vert (k + 1) ⟨m - 1, by omega⟩
        let e₂ : Example4Edge := .vert (k + 1) ⟨m, hm_lt⟩
        refine eDegree_le_of_incidenceSet_subset (F := {e₁, e₂}) ?_
          (Finset.card_le_two.trans (by omega))
        intro e hinc
        rw [Graph.mem_incidenceSet, example4Graph_inc] at hinc
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, e₁, e₂]
        cases e with
        | top a =>
          rcases hinc with h | h <;>
          · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
            have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
            simp only [example4Src, example4Dst, example4Top] at h1 h2; omega
        | bot a =>
          rcases hinc with h | h <;>
          · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
            have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
            simp only [example4Src, example4Dst, example4Bot] at h1 h2; omega
        | vert a t =>
          rcases hinc with h | h <;>
          · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
            have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
            simp only [example4Src, example4Dst, example4ColVert] at h1 h2
            subst h1
            first
              | exact Or.inr (by congr 1; exact Fin.ext (by dsimp; omega))
              | exact Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))

/-- Column index of an edge in `example4Graph`: `k + 1` for `top k` / `bot k`, and `k` for
`vert k m`. -/
def example4EdgeCol : Example4Edge → ℕ
  | .top k => k + 1
  | .bot k => k + 1
  | .vert k _ => k

/-- Finset of all vertical edges in column `k` of `example4Graph`. -/
def example4ColEdges (k : ℕ) : Finset Example4Edge :=
  Finset.univ.image (fun m : Fin (2 * k) ↦ Example4Edge.vert k m)

/-- Candidate cycle edge finset between columns `i` and `j` (`i < j`) in `example4Graph`:
column `j`, column `i` (empty if `i = 0`), and the top and bottom rays from `i` to `j`. -/
def example4CycleEdges (i j : ℕ) : Finset Example4Edge :=
  example4ColEdges j ∪ example4ColEdges i ∪
    (Finset.Ico i j).image Example4Edge.top ∪ (Finset.Ico i j).image Example4Edge.bot

private lemma card_example4CycleEdges {i j : ℕ} (hij : i < j) :
    (example4CycleEdges i j).card = 4 * j := by
  have hcol : ∀ k, (example4ColEdges k).card = 2 * k := fun k ↦ by
    rw [example4ColEdges, Finset.card_image_of_injective]
    · simp
    · intro a b h; cases h; rfl
  have htop : ((Finset.Ico i j).image Example4Edge.top).card = j - i := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Nat.card_Ico]
  have hbot : ((Finset.Ico i j).image Example4Edge.bot).card = j - i := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Nat.card_Ico]
  have hd1 : Disjoint (example4ColEdges j) (example4ColEdges i) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h; omega
  have hd2 : Disjoint (example4ColEdges j ∪ example4ColEdges i)
      ((Finset.Ico i j).image Example4Edge.top) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h | h <;>
      rcases Finset.mem_image.mp h with ⟨_, _, hc⟩ <;> cases hc
  have hd3 : Disjoint (example4ColEdges j ∪ example4ColEdges i ∪
      (Finset.Ico i j).image Example4Edge.top) ((Finset.Ico i j).image Example4Edge.bot) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h | h
    · rcases Finset.mem_union.mp h with h' | h' <;>
        rcases Finset.mem_image.mp h' with ⟨_, _, hc⟩ <;> cases hc
    · rcases Finset.mem_image.mp h with ⟨_, _, hc⟩; cases hc
  rw [example4CycleEdges, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hcol j, hcol i, htop, hbot]
  omega

private lemma example4TopRay_support (i d : ℕ) (v : Example4Vert) :
    v ∈ (example4TopRay i d).support ↔ ∃ m, i ≤ m ∧ m ≤ i + d ∧ v = example4Top m := by
  induction d with
  | zero =>
    simp only [example4TopRay, Graph.Walk.support_nil, List.mem_singleton, Nat.add_zero]
    exact ⟨fun h ↦ ⟨i, le_rfl, le_rfl, h⟩,
      fun ⟨m, h1, h2, hv⟩ ↦ by have hmi : m = i := by omega
                               subst hmi; exact hv⟩
  | succ d ih =>
    simp only [example4TopRay, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨m, h1, h2, rfl⟩ | rfl)
      · exact ⟨m, h1, by omega, rfl⟩
      · exact ⟨i + d + 1, by omega, le_rfl, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩
      by_cases hmd : m ≤ i + d
      · exact Or.inl ⟨m, h1, hmd, rfl⟩
      · exact Or.inr (congrArg example4Top (by omega))

private lemma example4TopRay_edges (i d : ℕ) (e : Example4Edge) :
    e ∈ (example4TopRay i d).edges ↔ ∃ m, i ≤ m ∧ m < i + d ∧ e = .top m := by
  induction d with
  | zero =>
    simp only [example4TopRay, Graph.Walk.edges_nil, List.not_mem_nil, false_iff]
    rintro ⟨m, h1, h2, _⟩; omega
  | succ d ih =>
    simp only [example4TopRay, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨m, h1, h2, rfl⟩ | rfl)
      · exact ⟨m, h1, by omega, rfl⟩
      · exact ⟨i + d, by omega, by omega, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩
      by_cases hmd : m < i + d
      · exact Or.inl ⟨m, h1, hmd, rfl⟩
      · exact Or.inr (congrArg Example4Edge.top (by omega))

private lemma example4TopRay_isPath (i d : ℕ) : (example4TopRay i d).IsPath := by
  induction d with
  | zero => simp [example4TopRay]
  | succ d ih =>
    rw [Graph.Walk.isPath_def, example4TopRay, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.nodup_append]
    refine ⟨ih.support_nodup, List.nodup_singleton _, fun v hv w hw hEq ↦ ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw hEq
    obtain ⟨m, _, hm, hvt⟩ := (example4TopRay_support i d _).mp hv
    have h1 := congrArg (fun x : Example4Vert ↦ x.1.1) hvt
    simp [example4Top] at h1; omega

private lemma example4TopWalk_support (i j : ℕ) (hij : i ≤ j) (v : Example4Vert) :
    v ∈ (example4TopWalk i j hij).support ↔ ∃ m, i ≤ m ∧ m ≤ j ∧ v = example4Top m := by
  rw [example4TopWalk, Graph.Walk.support_copy, example4TopRay_support, Nat.add_sub_cancel' hij]

private lemma example4TopWalk_edges (i j : ℕ) (hij : i ≤ j) (e : Example4Edge) :
    e ∈ (example4TopWalk i j hij).edges ↔ ∃ m, i ≤ m ∧ m < j ∧ e = .top m := by
  rw [example4TopWalk, Graph.Walk.edges_copy, example4TopRay_edges, Nat.add_sub_cancel' hij]

private lemma example4TopWalk_isPath (i j : ℕ) (hij : i ≤ j) :
    (example4TopWalk i j hij).IsPath := by
  rw [example4TopWalk, Graph.Walk.isPath_copy]; exact example4TopRay_isPath i (j - i)

private lemma example4BotRay_support (i d : ℕ) (v : Example4Vert) :
    v ∈ (example4BotRay i d).support ↔ ∃ m, i ≤ m ∧ m ≤ i + d ∧ v = example4Bot m := by
  induction d with
  | zero =>
    simp only [example4BotRay, Graph.Walk.support_nil, List.mem_singleton, Nat.add_zero]
    exact ⟨fun h ↦ ⟨i, le_rfl, le_rfl, h⟩,
      fun ⟨m, h1, h2, hv⟩ ↦ by have hmi : m = i := by omega
                               subst hmi; exact hv⟩
  | succ d ih =>
    simp only [example4BotRay, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨m, h1, h2, rfl⟩ | rfl)
      · exact ⟨m, h1, by omega, rfl⟩
      · exact ⟨i + d + 1, by omega, le_rfl, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩
      by_cases hmd : m ≤ i + d
      · exact Or.inl ⟨m, h1, hmd, rfl⟩
      · exact Or.inr (congrArg example4Bot (by omega))

private lemma example4BotRay_edges (i d : ℕ) (e : Example4Edge) :
    e ∈ (example4BotRay i d).edges ↔ ∃ m, i ≤ m ∧ m < i + d ∧ e = .bot m := by
  induction d with
  | zero =>
    simp only [example4BotRay, Graph.Walk.edges_nil, List.not_mem_nil, false_iff]
    rintro ⟨m, h1, h2, _⟩; omega
  | succ d ih =>
    simp only [example4BotRay, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨m, h1, h2, rfl⟩ | rfl)
      · exact ⟨m, h1, by omega, rfl⟩
      · exact ⟨i + d, by omega, by omega, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩
      by_cases hmd : m < i + d
      · exact Or.inl ⟨m, h1, hmd, rfl⟩
      · exact Or.inr (congrArg Example4Edge.bot (by omega))

private lemma example4BotRay_isPath (i d : ℕ) : (example4BotRay i d).IsPath := by
  induction d with
  | zero => simp [example4BotRay]
  | succ d ih =>
    rw [Graph.Walk.isPath_def, example4BotRay, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.nodup_append]
    refine ⟨ih.support_nodup, List.nodup_singleton _, fun v hv w hw hEq ↦ ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw hEq
    obtain ⟨m, _, hm, hvt⟩ := (example4BotRay_support i d _).mp hv
    have h1 := congrArg (fun x : Example4Vert ↦ x.1.1) hvt
    simp [example4Bot] at h1; omega

private lemma example4BotWalk_support (i j : ℕ) (hij : i ≤ j) (v : Example4Vert) :
    v ∈ (example4BotWalk i j hij).support ↔ ∃ m, i ≤ m ∧ m ≤ j ∧ v = example4Bot m := by
  rw [example4BotWalk, Graph.Walk.support_copy, example4BotRay_support, Nat.add_sub_cancel' hij]

private lemma example4BotWalk_edges (i j : ℕ) (hij : i ≤ j) (e : Example4Edge) :
    e ∈ (example4BotWalk i j hij).edges ↔ ∃ m, i ≤ m ∧ m < j ∧ e = .bot m := by
  rw [example4BotWalk, Graph.Walk.edges_copy, example4BotRay_edges, Nat.add_sub_cancel' hij]

private lemma example4BotWalk_isPath (i j : ℕ) (hij : i ≤ j) :
    (example4BotWalk i j hij).IsPath := by
  rw [example4BotWalk, Graph.Walk.isPath_copy]; exact example4BotRay_isPath i (j - i)

private lemma example4ColPrefix_support (k m : ℕ) (hm : m ≤ 2 * k) (v : Example4Vert) :
    v ∈ (example4ColPrefix k m hm).support ↔
      ∃ t ≤ m, ∃ ht : t ≤ 2 * k, v = example4ColVert k t ht := by
  induction m with
  | zero =>
    simp only [example4ColPrefix, Graph.Walk.support_nil, List.mem_singleton]
    exact ⟨fun h ↦ ⟨0, le_rfl, Nat.zero_le _, h⟩,
      fun ⟨t, ht, _, hv⟩ ↦ by have h0 : t = 0 := by omega
                              subst h0; exact hv⟩
  | succ m ih =>
    simp only [example4ColPrefix, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨t, ht, ht2, rfl⟩ | rfl)
      · exact ⟨t, by omega, ht2, rfl⟩
      · exact ⟨m + 1, le_rfl, hm, rfl⟩
    · rintro ⟨t, ht, ht2, rfl⟩
      by_cases htm : t ≤ m
      · exact Or.inl ⟨t, htm, ht2, rfl⟩
      · have hEq : t = m + 1 := by omega
        subst hEq; exact Or.inr rfl

private lemma example4ColPrefix_edges (k m : ℕ) (hm : m ≤ 2 * k) (e : Example4Edge) :
    e ∈ (example4ColPrefix k m hm).edges ↔ ∃ t : Fin (2 * k), t.1 < m ∧ e = .vert k t := by
  induction m with
  | zero => simp [example4ColPrefix]
  | succ m ih =>
    simp only [example4ColPrefix, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htm : t.1 < m
      · exact Or.inl ⟨t, htm, rfl⟩
      · have hteq : t = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (by rw [hteq])

private lemma example4ColPrefix_isPath (k m : ℕ) (hm : m ≤ 2 * k) :
    (example4ColPrefix k m hm).IsPath := by
  induction m with
  | zero => simp [example4ColPrefix]
  | succ m ih =>
    rw [Graph.Walk.isPath_def, example4ColPrefix, Graph.Walk.support_append,
      Graph.Walk.support_cons, Graph.Walk.support_nil, List.tail_cons, List.nodup_append]
    refine ⟨(ih (by omega)).support_nodup, List.nodup_singleton _, fun v hv w hw hEq ↦ ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw hEq
    obtain ⟨t, ht, _, hvt⟩ := (example4ColPrefix_support k m (by omega) _).mp hv
    have h2 := congrArg (fun x : Example4Vert ↦ x.1.2) hvt
    simp [example4ColVert] at h2; omega

private lemma example4ColWalk_isPath (k : ℕ) : (example4ColWalk k).IsPath := by
  rw [example4ColWalk, Graph.Walk.isPath_copy]; exact example4ColPrefix_isPath k (2 * k) le_rfl

private lemma example4ColWalk_support (k : ℕ) (v : Example4Vert) :
    v ∈ (example4ColWalk k).support ↔ v.1.1 = k := by
  rw [example4ColWalk, Graph.Walk.support_copy, example4ColPrefix_support]
  constructor
  · rintro ⟨_, _, _, rfl⟩; rfl
  · intro hk
    rcases v with ⟨⟨k', y⟩, hy⟩
    dsimp at hk; subst hk
    have hlo := (abs_le.mp hy).1
    have hhi := (abs_le.mp hy).2
    refine ⟨(y + (k' : ℤ)).toNat, by omega, by omega, Subtype.ext (Prod.ext rfl ?_)⟩
    simp only [example4ColVert]; omega

private lemma example4ColWalk_edges (k : ℕ) (e : Example4Edge) :
    e ∈ (example4ColWalk k).edges ↔ e ∈ example4ColEdges k := by
  rw [example4ColWalk, Graph.Walk.edges_copy, example4ColPrefix_edges, example4ColEdges,
    Finset.mem_image]
  exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, Finset.mem_univ t, ht.symm⟩,
    fun ⟨t, _, ht⟩ ↦ ⟨t, t.2, ht.symm⟩⟩

/-- Every candidate cycle `example4CycleEdges i j` (`i < j`) is a genuine cycle in
`example4Graph`. -/
theorem example4Graph_isCycle_of_lt {i j : ℕ} (hij : i < j) :
    IsCycleEdgeFinset example4Graph (example4CycleEdges i j) := by
  let p₁ : example4Graph.Walk (example4Bot j) (example4Top j) := example4ColWalk j
  let q_mid : example4Graph.Walk (example4Bot i) (example4Top j) :=
    (example4ColWalk i).append (example4TopWalk i j hij.le)
  have hq_mid_path : q_mid.IsPath := by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append]
    refine ⟨(example4ColWalk_isPath i).support_nodup,
      (example4TopWalk_isPath i j hij.le).support_nodup.tail, fun v hv w hw hEq ↦ ?_⟩
    subst hEq
    have hv1 : v.1.1 = i := (example4ColWalk_support i v).mp hv
    obtain ⟨m, h1, _, hvm⟩ :=
      (example4TopWalk_support i j hij.le v).mp (List.mem_of_mem_tail hw)
    have hmi : m = i := by
      have := congrArg (fun x : Example4Vert ↦ x.1.1) hvm; simp [example4Top] at this; omega
    rw [hmi] at hvm; rw [hvm] at hw
    exact notMem_support_tail_of_isPath (example4TopWalk_isPath i j hij.le) hw
  let p₂ : example4Graph.Walk (example4Bot j) (example4Top j) :=
    (example4BotWalk i j hij.le).reverse.append q_mid
  have hp₂ : p₂.IsPath := by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append]
    refine ⟨((Graph.Walk.isPath_reverse _).mpr (example4BotWalk_isPath i j hij.le)).support_nodup,
      hq_mid_path.support_nodup.tail, fun v hv w hw hEq ↦ ?_⟩
    subst hEq
    have hvb : v ∈ (example4BotWalk i j hij.le).support := by simpa using hv
    obtain ⟨m, hm1, _, rfl⟩ := (example4BotWalk_support i j hij.le v).mp hvb
    have hne_bot_i : example4Bot m ≠ example4Bot i := by
      intro hEq; rw [hEq] at hw
      exact notMem_support_tail_of_isPath hq_mid_path hw
    have hm_gt : i < m := by
      by_contra hle; exact hne_bot_i (congrArg example4Bot (by omega))
    have hqm : example4Bot m ∈ q_mid.support := List.mem_of_mem_tail hw
    rw [Graph.Walk.support_append, List.mem_append] at hqm
    rcases hqm with hcol | htop
    · have := (example4ColWalk_support i _).mp hcol
      simp [example4Bot] at this; omega
    · obtain ⟨m', _, _, hEq⟩ :=
        (example4TopWalk_support i j hij.le _).mp (List.mem_of_mem_tail htop)
      have h2 := congrArg (fun x : Example4Vert ↦ x.1.2) hEq
      simp [example4Bot, example4Top] at h2; omega
  have hint : p₁.InternallyDisjoint p₂ := by
    rw [Graph.Walk.internallyDisjoint_def]
    intro v hv₁ hv₂
    have hvj : v.1.1 = j := (example4ColWalk_support j v).mp hv₁
    rw [Graph.Walk.support_append, List.mem_append] at hv₂
    rcases hv₂ with hb | hq
    · have hvb : v ∈ (example4BotWalk i j hij.le).support := by simpa using hb
      obtain ⟨m, _, _, rfl⟩ := (example4BotWalk_support i j hij.le v).mp hvb
      have hmj : m = j := by simpa [example4Bot] using hvj
      subst hmj; exact Or.inl rfl
    · have hqm : v ∈ q_mid.support := List.mem_of_mem_tail hq
      rw [Graph.Walk.support_append, List.mem_append] at hqm
      rcases hqm with hcol | htop
      · have := (example4ColWalk_support i v).mp hcol; omega
      · obtain ⟨m, _, _, rfl⟩ :=
          (example4TopWalk_support i j hij.le v).mp (List.mem_of_mem_tail htop)
        have hmj : m = j := by simpa [example4Top] using hvj
        subst hmj; exact Or.inr rfl
  have hedge : p₁.edges.Disjoint p₂.edges := by
    intro e he₁ he₂
    have h1 := (example4ColWalk_edges j e).mp he₁
    rcases Finset.mem_image.mp h1 with ⟨m, _, rfl⟩
    simp only [p₂, q_mid, Graph.Walk.edges_append, Graph.Walk.edges_reverse, List.mem_append,
      List.mem_reverse, example4BotWalk_edges, example4ColWalk_edges, example4TopWalk_edges] at he₂
    rcases he₂ with ⟨_, _, _, hc⟩ | (hcol | ⟨_, _, _, hc⟩)
    · cases hc
    · rcases Finset.mem_image.mp hcol with ⟨_, _, hc⟩; cases hc; omega
    · cases hc
  have hne_end : example4Bot j ≠ example4Top j := by
    intro h
    have h2 := congrArg (fun x : Example4Vert ↦ x.1.2) h
    simp [example4Bot, example4Top] at h2; omega
  have hc := isCycle_append_reverse_of_internallyDisjoint hne_end (example4ColWalk_isPath j) hp₂
    hint hedge
  refine isCycleEdgeFinset_iff.mpr ⟨example4Bot j, by simp, p₁.append p₂.reverse, hc, ?_⟩
  ext e
  simp only [mem_walkEdgeFinset_iff, p₁, p₂, q_mid, Graph.Walk.edges_append,
    Graph.Walk.edges_reverse, List.mem_append, List.mem_reverse, example4ColWalk_edges,
    example4BotWalk_edges, example4TopWalk_edges, example4CycleEdges, Finset.mem_union,
    Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro (hj | (⟨m, h1, h2, rfl⟩ | (hi | ⟨m, h1, h2, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl hj))
    · exact Or.inr ⟨m, ⟨h1, h2⟩, rfl⟩
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr ⟨m, ⟨h1, h2⟩, rfl⟩)
  · rintro (((hj | hi) | ⟨m, ⟨h1, h2⟩, rfl⟩) | ⟨m, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl hj
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr ⟨m, h1, h2, rfl⟩))
    · exact Or.inr (Or.inl ⟨m, h1, h2, rfl⟩)

/-- Exact cycle classification for `example4Graph` (Section 3, p. 7): every
cycle `C` has the form `example4CycleEdges i j` for some `i < j`, and has exact length
`C.card = 4 * j`. -/
theorem example4Graph_cycle_characterization {C : Finset Example4Edge}
    (hC : IsCycleEdgeFinset example4Graph C) :
    ∃ i j : ℕ, i < j ∧ C = example4CycleEdges i j ∧ C.card = 4 * j := by
  classical
  have hCcard : 2 ≤ C.card := two_le_card_of_isCycleEdgeFinset hC
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  let j : ℕ := (C.image example4EdgeCol).max' (hCne.image example4EdgeCol)
  have hj_mem : j ∈ C.image example4EdgeCol := Finset.max'_mem _ _
  have hj_le : ∀ e ∈ C, example4EdgeCol e ≤ j := fun e he ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem example4EdgeCol he)
  have hj_pos : 1 ≤ j := by
    obtain ⟨e, _, hej⟩ := Finset.mem_image.mp hj_mem
    cases e with
    | top k => simp only [example4EdgeCol] at hej; omega
    | bot k => simp only [example4EdgeCol] at hej; omega
    | vert k m => simp only [example4EdgeCol] at hej; subst hej; have := m.2; omega
  have hinc_top : ∀ (k : ℕ) (hk : 1 ≤ k) (e : Example4Edge),
      example4Graph.Inc e (example4Top k) →
      e = .top (k - 1) ∨ e = .top k ∨ e = .vert k ⟨2 * k - 1, by omega⟩ := by
    intro k hk e hinc
    rw [example4Graph_inc] at hinc
    cases e with
    | top a =>
      rcases hinc with h | h <;>
        have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h <;>
        simp only [example4Src, example4Dst, example4Top] at h1
      · exact Or.inr (Or.inl (congrArg Example4Edge.top h1.symm))
      · exact Or.inl (congrArg Example4Edge.top (by omega))
    | bot a =>
      rcases hinc with h | h <;>
        have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h <;>
        simp only [example4Src, example4Dst, example4Top, example4Bot] at h2 <;> omega
    | vert a m =>
      rcases hinc with h | h <;>
      · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
        have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
        simp only [example4Src, example4Dst, example4Top, example4ColVert] at h1 h2
        subst h1
        have hmlt := m.2
        first | omega | exact Or.inr (Or.inr (by congr 1; exact Fin.ext (by dsimp; omega)))
  have hinc_bot : ∀ (k : ℕ) (hk : 1 ≤ k) (e : Example4Edge),
      example4Graph.Inc e (example4Bot k) →
      e = .bot (k - 1) ∨ e = .bot k ∨ e = .vert k ⟨0, by omega⟩ := by
    intro k hk e hinc
    rw [example4Graph_inc] at hinc
    cases e with
    | top a =>
      rcases hinc with h | h <;>
        have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h <;>
        simp only [example4Src, example4Dst, example4Top, example4Bot] at h2 <;> omega
    | bot a =>
      rcases hinc with h | h <;>
        have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h <;>
        simp only [example4Src, example4Dst, example4Bot] at h1
      · exact Or.inr (Or.inl (congrArg Example4Edge.bot h1.symm))
      · exact Or.inl (congrArg Example4Edge.bot (by omega))
    | vert a m =>
      rcases hinc with h | h <;>
      · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
        have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
        simp only [example4Src, example4Dst, example4Bot, example4ColVert] at h1 h2
        subst h1
        first | omega | exact Or.inr (Or.inr (by congr 1; exact Fin.ext (by dsimp; omega)))
  have hcol_all : ∀ (k : ℕ) (m : Fin (2 * k)), Example4Edge.vert k m ∈ C →
      example4ColEdges k ⊆ C := by
    intro k m hm
    have hmid_inc : ∀ (t : ℕ) (ht : t + 1 < 2 * k) (e : Example4Edge),
        example4Graph.Inc e (example4ColVert k (t + 1) (by omega)) →
        e = .vert k ⟨t, by omega⟩ ∨ e = .vert k ⟨t + 1, ht⟩ := by
      intro t ht e hinc
      rw [example4Graph_inc] at hinc
      cases e with
      | top a =>
        rcases hinc with h | h <;>
        · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
          have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
          simp only [example4Src, example4Dst, example4Top, example4ColVert] at h1 h2; omega
      | bot a =>
        rcases hinc with h | h <;>
        · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
          have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
          simp only [example4Src, example4Dst, example4Bot, example4ColVert] at h1 h2; omega
      | vert a s =>
        rcases hinc with h | h <;>
        · have h1 := congrArg (fun v : Example4Vert ↦ v.1.1) h
          have h2 := congrArg (fun v : Example4Vert ↦ v.1.2) h
          simp only [example4Src, example4Dst, example4ColVert] at h1 h2
          subst h1
          first
            | exact Or.inr (by congr 1; exact Fin.ext (by dsimp; omega))
            | exact Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))
    have hup : ∀ (t : ℕ) (ht : t + 1 < 2 * k),
        Example4Edge.vert k ⟨t, by omega⟩ ∈ C → Example4Edge.vert k ⟨t + 1, ht⟩ ∈ C :=
      fun t ht hmem ↦ mem_cycle_of_incidence_pair hC (v := example4ColVert k (t + 1) (by omega))
        (fun e _ hi ↦ hmid_inc t ht e hi) ((example4Graph_inc _ _).mpr (Or.inr rfl)) hmem
    have hdn : ∀ (t : ℕ) (ht : t + 1 < 2 * k),
        Example4Edge.vert k ⟨t + 1, ht⟩ ∈ C → Example4Edge.vert k ⟨t, by omega⟩ ∈ C :=
      fun t ht hmem ↦ mem_cycle_of_incidence_pair hC (v := example4ColVert k (t + 1) (by omega))
        (fun e _ hi ↦ (hmid_inc t ht e hi).symm) ((example4Graph_inc _ _).mpr (Or.inl rfl)) hmem
    have hk2 : 0 < 2 * k := by have := m.2; omega
    have h0 : Example4Edge.vert k ⟨0, hk2⟩ ∈ C := by
      suffices h : ∀ t (ht : t < 2 * k), Example4Edge.vert k ⟨t, ht⟩ ∈ C →
          Example4Edge.vert k ⟨0, hk2⟩ ∈ C from h m.1 m.2 hm
      intro t; induction t with
      | zero => intro _ h; exact h
      | succ t ih => intro ht hmem; exact ih (by omega) (hdn t ht hmem)
    intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    suffices h : ∀ t (ht : t < 2 * k), Example4Edge.vert k ⟨t, ht⟩ ∈ C from h s.1 s.2
    intro t; induction t with
    | zero => intro _; exact h0
    | succ t ih => intro ht; exact hup t ht (ih (by omega))
  have hnot_top_j : Example4Edge.top j ∉ C := fun h ↦ by
    have := hj_le _ h; simp [example4EdgeCol] at this
  have hnot_bot_j : Example4Edge.bot j ∉ C := fun h ↦ by
    have := hj_le _ h; simp [example4EdgeCol] at this
  have htop_j_pair : ∀ e ∈ C, example4Graph.Inc e (example4Top j) →
      e = .top (j - 1) ∨ e = .vert j ⟨2 * j - 1, by omega⟩ := fun e he hi ↦ by
    rcases hinc_top j hj_pos e hi with h | rfl | h
    · exact Or.inl h
    · exact absurd he hnot_top_j
    · exact Or.inr h
  have hbot_j_pair : ∀ e ∈ C, example4Graph.Inc e (example4Bot j) →
      e = .bot (j - 1) ∨ e = .vert j ⟨0, by omega⟩ := fun e he hi ↦ by
    rcases hinc_bot j hj_pos e hi with h | rfl | h
    · exact Or.inl h
    · exact absurd he hnot_bot_j
    · exact Or.inr h
  have hinc_top_prev : example4Graph.Inc (.top (j - 1)) (example4Top j) := by
    rw [example4Graph_inc]; right; simp [example4Dst, Nat.sub_add_cancel hj_pos]
  have hinc_bot_prev : example4Graph.Inc (.bot (j - 1)) (example4Bot j) := by
    rw [example4Graph_inc]; right; simp [example4Dst, Nat.sub_add_cancel hj_pos]
  have hinc_vert_top : example4Graph.Inc (.vert j ⟨2 * j - 1, by omega⟩) (example4Top j) := by
    rw [example4Graph_inc]; right
    exact Subtype.ext (Prod.ext rfl (by simp [example4Dst, example4ColVert, example4Top]; omega))
  have hinc_vert_bot : example4Graph.Inc (.vert j ⟨0, by omega⟩) (example4Bot j) := by
    rw [example4Graph_inc]; left
    exact Subtype.ext (Prod.ext rfl (by simp [example4Src, example4ColVert, example4Bot]))
  have hcol_j : example4ColEdges j ⊆ C := by
    obtain ⟨e, heC, hej⟩ := Finset.mem_image.mp hj_mem
    cases e with
    | top k =>
      have hk : k = j - 1 := by simp [example4EdgeCol] at hej; omega
      subst hk
      exact hcol_all j ⟨2 * j - 1, by omega⟩
        (mem_cycle_of_incidence_pair hC htop_j_pair hinc_top_prev heC)
    | bot k =>
      have hk : k = j - 1 := by simp [example4EdgeCol] at hej; omega
      subst hk
      exact hcol_all j ⟨0, by omega⟩
        (mem_cycle_of_incidence_pair hC hbot_j_pair hinc_bot_prev heC)
    | vert k m =>
      have hk : k = j := by simpa [example4EdgeCol] using hej
      subst hk
      exact hcol_all j m heC
  have htop_j1 : Example4Edge.top (j - 1) ∈ C :=
    mem_cycle_of_incidence_pair hC (fun e he hi ↦ (htop_j_pair e he hi).symm) hinc_vert_top
      (hcol_j (Finset.mem_image.mpr ⟨⟨2 * j - 1, by omega⟩, Finset.mem_univ _, rfl⟩))
  have hbot_j1 : Example4Edge.bot (j - 1) ∈ C :=
    mem_cycle_of_incidence_pair hC (fun e he hi ↦ (hbot_j_pair e he hi).symm) hinc_vert_bot
      (hcol_j (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩))
  let I : Finset ℕ := (Finset.range j).filter (fun m ↦ m = 0 ∨ ∃ s : Fin (2 * m), .vert m s ∈ C)
  have h0I : 0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  let i : ℕ := I.max' ⟨0, h0I⟩
  have hiI : i ∈ I := Finset.max'_mem I ⟨0, h0I⟩
  have hij : i < j := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
  have hno_vert : ∀ m, i < m → m < j → ∀ s : Fin (2 * m), Example4Edge.vert m s ∉ C := by
    intro m hm1 hm2 s hs
    have hmI : m ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm2, Or.inr ⟨s, hs⟩⟩
    have := Finset.le_max' I m hmI; omega
  have hray_down : ∀ d : ℕ, d ≤ j - 1 - i →
      Example4Edge.top (j - 1 - d) ∈ C ∧ Example4Edge.bot (j - 1 - d) ∈ C := by
    intro d
    induction d with
    | zero => intro _; simpa using ⟨htop_j1, hbot_j1⟩
    | succ d ih =>
      intro hd
      obtain ⟨ht, hb⟩ := ih (by omega)
      let m := j - 1 - d
      have hm1 : i < m := by omega
      have hm2 : m < j := by omega
      have hm_pos : 1 ≤ m := by omega
      have ht' : Example4Edge.top (m - 1) ∈ C :=
        mem_cycle_of_incidence_pair hC (v := example4Top m)
          (fun e he hi ↦ by
            rcases hinc_top m hm_pos e hi with h | h | h
            · exact Or.inr h
            · exact Or.inl h
            · exact absurd (h ▸ he) (hno_vert m hm1 hm2 _))
          ((example4Graph_inc _ _).mpr (Or.inl rfl)) ht
      have hb' : Example4Edge.bot (m - 1) ∈ C :=
        mem_cycle_of_incidence_pair hC (v := example4Bot m)
          (fun e he hi ↦ by
            rcases hinc_bot m hm_pos e hi with h | h | h
            · exact Or.inr h
            · exact Or.inl h
            · exact absurd (h ▸ he) (hno_vert m hm1 hm2 _))
          ((example4Graph_inc _ _).mpr (Or.inl rfl)) hb
      have hsub_eq : j - 1 - (d + 1) = m - 1 := by omega
      rw [hsub_eq]
      exact ⟨ht', hb'⟩
  have hcol_i : example4ColEdges i ⊆ C := by
    rcases (Finset.mem_filter.mp hiI).2 with hi0 | ⟨s, hs⟩
    · rw [hi0]
      intro e he
      rcases Finset.mem_image.mp he with ⟨s, _, _⟩
      exact absurd s.2 (by simp)
    · exact hcol_all i s hs
  have hsub : example4CycleEdges i j ⊆ C := by
    intro e he
    simp only [example4CycleEdges, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at he
    rcases he with ((hj' | hi') | ⟨m, ⟨h1, h2⟩, rfl⟩) | ⟨m, ⟨h1, h2⟩, rfl⟩
    · exact hcol_j hj'
    · exact hcol_i hi'
    · have hm_eq : j - 1 - (j - 1 - m) = m := by omega
      exact hm_eq ▸ (hray_down (j - 1 - m) (by omega)).1
    · have hm_eq : j - 1 - (j - 1 - m) = m := by omega
      exact hm_eq ▸ (hray_down (j - 1 - m) (by omega)).2
  have hCeq : example4CycleEdges i j = C :=
    isCycleEdgeFinset_eq_of_subset (example4Graph_isCycle_of_lt hij) hC hsub
  exact ⟨i, j, hij, hCeq.symm, hCeq ▸ card_example4CycleEdges hij⟩

/-- **Example 4** (Section 3, p. 7): `example4Graph` has controlled cycles. -/
theorem example4Graph_hasControlledCycles : HasControlledCycles example4Graph := by
  let w : Example4Edge → ℕ := fun e ↦ 4 * example4EdgeCol e
  refine hasControlledCycles_of_cycle_max_weight example4Graph_connected w ?_
  intro C hC
  obtain ⟨i, j, hij, hEq, hcard⟩ := example4Graph_cycle_characterization hC
  refine ⟨?_, ?_⟩
  · intro e he
    rw [hEq, example4CycleEdges] at he
    simp only [Finset.mem_union, example4ColEdges, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_Ico] at he
    rcases he with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨m, ⟨_, hmj⟩, rfl⟩) | ⟨m, ⟨_, hmj⟩, rfl⟩ <;>
      simp only [w, example4EdgeCol] <;> omega
  · refine ⟨.vert j ⟨0, by omega⟩, ?_, by simp [w, example4EdgeCol, hcard]⟩
    rw [hEq, example4CycleEdges]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)))

/-- **Remark 8** (Section 4, p. 10): in `example4Graph`, the set $P_{(1,1)}(\Gamma)$ of simple
paths from `(0, 0)` to `(1, 1)` is infinite. -/
theorem example4Graph_endpointSimplePath_infinite :
    Infinite (EndpointSimplePath example4Graph example4Root example4TopOne) := by
  have h0 : example4Root = example4Bot 0 := Subtype.ext (by simp [example4Root, example4Bot])
  let pathOf (k : ℕ) : EndpointSimplePath example4Graph example4Root example4TopOne :=
    let p_up : example4Graph.Walk (example4Bot (k + 1)) (example4Top 1) :=
      (example4ColWalk (k + 1)).append (example4TopWalk 1 (k + 1) (by omega)).reverse
    have hp_up : p_up.IsPath := by
      rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append]
      have hrev_path :=
        (Graph.Walk.isPath_reverse _).mpr (example4TopWalk_isPath 1 (k + 1) (by omega))
      refine ⟨(example4ColWalk_isPath (k + 1)).support_nodup, hrev_path.support_nodup.tail,
        fun v hv w hw hEq ↦ ?_⟩
      subst hEq
      have hvk : v.1.1 = k + 1 := (example4ColWalk_support (k + 1) v).mp hv
      have hvt : v ∈ (example4TopWalk 1 (k + 1) (by omega)).support := by
        simpa using List.mem_of_mem_tail hw
      obtain ⟨m, _, _, rfl⟩ := (example4TopWalk_support 1 (k + 1) (by omega) v).mp hvt
      have hmk : m = k + 1 := by simpa [example4Top] using hvk
      subst hmk
      exact notMem_support_tail_of_isPath hrev_path hw
    let p : example4Graph.Walk (example4Bot 0) (example4Top 1) :=
      (example4BotWalk 0 (k + 1) (Nat.zero_le _)).append p_up
    have hp : p.IsPath := by
      rw [Graph.Walk.isPath_def, Graph.Walk.support_append, List.nodup_append]
      refine ⟨(example4BotWalk_isPath 0 (k + 1) (Nat.zero_le _)).support_nodup,
        hp_up.support_nodup.tail, fun v hv w hw hEq ↦ ?_⟩
      subst hEq
      obtain ⟨m, _, hm, rfl⟩ := (example4BotWalk_support 0 (k + 1) (Nat.zero_le _) v).mp hv
      have hne_end : example4Bot m ≠ example4Bot (k + 1) := by
        intro hEq; rw [hEq] at hw
        exact notMem_support_tail_of_isPath hp_up hw
      have hmlt : m < k + 1 := by
        by_contra hge; exact hne_end (congrArg example4Bot (by omega))
      have hpm : example4Bot m ∈ p_up.support := List.mem_of_mem_tail hw
      rw [Graph.Walk.support_append, List.mem_append] at hpm
      rcases hpm with hcol | htop
      · have := (example4ColWalk_support (k + 1) _).mp hcol
        simp [example4Bot] at this; omega
      · have hvt : example4Bot m ∈ (example4TopWalk 1 (k + 1) (by omega)).support := by
          simpa using List.mem_of_mem_tail htop
        obtain ⟨m', hm1, _, hEq⟩ := (example4TopWalk_support 1 (k + 1) (by omega) _).mp hvt
        have h2 := congrArg (fun x : Example4Vert ↦ x.1.2) hEq
        simp [example4Bot, example4Top] at h2; omega
    ⟨p.copy h0.symm example4TopOne_eq.symm, by rw [Graph.Walk.isPath_copy]; exact hp⟩
  refine Infinite.of_injective pathOf fun k₁ k₂ hEq ↦ ?_
  have hmem : Example4Edge.vert (k₁ + 1) ⟨0, by omega⟩ ∈ (pathOf k₁).edgeFinset := by
    rw [EndpointSimplePath.mem_edgeFinset_iff]
    dsimp only [pathOf]
    rw [Graph.Walk.edges_copy, Graph.Walk.edges_append, Graph.Walk.edges_append, List.mem_append,
      List.mem_append]
    right; left
    rw [example4ColWalk_edges]
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  rw [hEq, EndpointSimplePath.mem_edgeFinset_iff] at hmem
  dsimp only [pathOf] at hmem
  rw [Graph.Walk.edges_copy, Graph.Walk.edges_append, Graph.Walk.edges_append,
    Graph.Walk.edges_reverse, List.mem_append, List.mem_append, List.mem_reverse,
    example4BotWalk_edges, example4ColWalk_edges, example4TopWalk_edges] at hmem
  rcases hmem with ⟨_, _, _, hc⟩ | (hcol | ⟨_, _, _, hc⟩)
  · cases hc
  · rcases Finset.mem_image.mp hcol with ⟨_, _, hc⟩; cases hc; rfl
  · cases hc

/-- Helper for Example 7 (Section 5, p. 11): for every `n : ℕ`, `example4Graph` has only finitely
many cycles of length `≤ n`. -/
theorem example4Graph_cycles_le_finite (n : ℕ) :
    {C : Finset Example4Edge | IsCycleEdgeFinset example4Graph C ∧ C.card ≤ n}.Finite := by
  let allCycs : Finset (Finset Example4Edge) :=
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).image
      (fun p ↦ example4CycleEdges p.1 p.2)
  refine (Finset.finite_toSet allCycs).subset ?_
  rintro C ⟨hC, hle⟩
  obtain ⟨i, j, hij, rfl, hcard⟩ := example4Graph_cycle_characterization hC
  rw [Finset.mem_coe]
  exact Finset.mem_image.mpr ⟨(i, j),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
    rfl⟩

/-- Uniform cycle-intersection bound for `example4Graph` (helper for Example 7). -/
theorem example4Graph_cycles_le_bound (n : ℕ) :
    ∃ m : ℕ, ∀ (v : example4Graph.vertexSet)
      (γ : EndpointSimplePath example4Graph example4Root v.1),
      {C : Finset Example4Edge |
        IsCycleEdgeFinset example4Graph C ∧ C.card ≤ n ∧
        PathIntersectsCycle γ.edgeFinset C}.Finite ∧
      {C : Finset Example4Edge |
        IsCycleEdgeFinset example4Graph C ∧ C.card ≤ n ∧
        PathIntersectsCycle γ.edgeFinset C}.ncard ≤ m := by
  have hfin := example4Graph_cycles_le_finite n
  refine ⟨{C : Finset Example4Edge |
    IsCycleEdgeFinset example4Graph C ∧ C.card ≤ n}.ncard, fun v γ ↦ ?_⟩
  have hsub : {C : Finset Example4Edge |
      IsCycleEdgeFinset example4Graph C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C} ⊆
      {C : Finset Example4Edge | IsCycleEdgeFinset example4Graph C ∧ C.card ≤ n} :=
    fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ⟨hfin.subset hsub, Set.ncard_le_ncard hsub hfin⟩

end Example4Fan

end Papers.arxiv_2511_15855
