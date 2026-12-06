module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukrit Chakraborty, Prasanta Choudhury,
   Arindam Mukherjee, "Shortest Paths in a Weighted Simplicial Complex", arXiv:2506.12921v1,
   https://arxiv.org/abs/2506.12921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2506_12921.Defs

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# `d`-Paths, `d`-Cycles, and Weighted Distance in Simplicial Complexes

This file formalizes Definition 3 (`main.tex:402–404`) and weighted distance `d_w(σ₁, σ₂)` from
Section 2.1 of Chakraborty, Choudhury, and Mukherjee,
*Shortest Paths in a Weighted Simplicial Complex* (`arXiv:2506.12921v1`):

- The sequence `dSimplicesOfWalk` of traversed `d`-simplices `σ_i ∪ σ_{i+1}` along a walk in
  `neighborGraph K d hd`.
- Simple `d`-paths (`IsDPath`, `DPath`) requiring both pairwise distinct `(d - 1)`-simplices and
  pairwise distinct `d`-simplices `σ_i ∪ σ_{i+1}`.
- Simple `d`-cycles (`IsDCycle`), proving every `d`-cycle has length at least `3` and is a graph
  cycle in `neighborGraph`.
- Formal clarification (`consecutive_dSimplices_nonempty_inter` and
  `no_vertex_disjoint_dPath_of_two_le`) that consecutive `d`-simplices along any walk of length
  at least `2` always intersect in the shared nonempty `(d - 1)`-simplex `σ_{i+1}`, so
  Definition 3's requirement means pairwise distinctness of traversed `d`-simplices rather than
  vertex-set disjointness.
- The walk-to-`d`-path shortcut theorem (`exists_dPath_weight_le_of_walk`): for nonnegative
  weights, every walk (chain of `d`-simplices) can be shortened to a simple `d`-path of weight at
  most the original walk weight.
- The weighted distance `weightedDist` (`d_w(σ₁, σ₂) : WithTop ℝ`) as the minimum weight over
  all `d`-paths (`⊤` when unreachable), together with attainment (`exists_shortest_dPath`),
  symmetry, nonnegativity, triangle inequality, and walk-infimum equivalence.
-/

public section

namespace Papers.arxiv_2506_12921

section DPathAndCycle

variable {ι : Type*} [DecidableEq ι]

/-- The list of `d`-simplices `σ_i ∪ σ_{i+1}` traversed along a walk `p` in `neighborGraph`. -/
def dSimplicesOfWalk {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim K (d - 1)} :
    (neighborGraph K d hd).Walk σ σ' → List (SimplexOfDim K d)
  | .nil => []
  | .cons h q => (neighborGraph_adj.mp h).toDSimplex :: dSimplicesOfWalk q

/-- `dSimplicesOfWalk` on the empty walk is empty. -/
@[simp]
theorem dSimplicesOfWalk_nil {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    (σ : SimplexOfDim K (d - 1)) :
    dSimplicesOfWalk (SimpleGraph.Walk.nil (G := neighborGraph K d hd) (u := σ)) = [] := by
  rfl

/-- `dSimplicesOfWalk` on a `cons` walk prepends the `d`-simplex `u ∪ v`. -/
@[simp]
theorem dSimplicesOfWalk_cons {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {u v w : SimplexOfDim K (d - 1)} (h : (neighborGraph K d hd).Adj u v)
    (q : (neighborGraph K d hd).Walk v w) :
    dSimplicesOfWalk (SimpleGraph.Walk.cons h q) =
      (neighborGraph_adj.mp h).toDSimplex :: dSimplicesOfWalk q := by
  rfl

/-- `dSimplicesOfWalk` equals mapping `d`-simplex union over the walk's darts. -/
theorem dSimplicesOfWalk_eq_map_darts {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim K (d - 1)} (p : (neighborGraph K d hd).Walk σ σ') :
    dSimplicesOfWalk p = p.darts.map (fun e => (neighborGraph_adj.mp e.adj).toDSimplex) := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [dSimplicesOfWalk, ih]

/-- The length of `dSimplicesOfWalk p` equals `p.length`. -/
@[simp]
theorem length_dSimplicesOfWalk {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim K (d - 1)} (p : (neighborGraph K d hd).Walk σ σ') :
    (dSimplicesOfWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [dSimplicesOfWalk, ih]

/-- `dSimplicesOfWalk` distributes over walk concatenation. -/
@[simp]
theorem dSimplicesOfWalk_append {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {u v w : SimplexOfDim K (d - 1)} (p : (neighborGraph K d hd).Walk u v)
    (q : (neighborGraph K d hd).Walk v w) :
    dSimplicesOfWalk (p.append q) = dSimplicesOfWalk p ++ dSimplicesOfWalk q := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [dSimplicesOfWalk, ih]

/-- Reversing a walk reverses its list of traversed `d`-simplices. -/
@[simp]
theorem dSimplicesOfWalk_reverse {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {u v : SimplexOfDim K (d - 1)} (p : (neighborGraph K d hd).Walk u v) :
    dSimplicesOfWalk p.reverse = (dSimplicesOfWalk p).reverse := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    rw [SimpleGraph.Walk.reverse_cons, dSimplicesOfWalk_append, ih]
    simp only [dSimplicesOfWalk_cons, dSimplicesOfWalk_nil, List.reverse_cons]
    congr 2
    exact Subtype.ext (by simp [Finset.union_comm])

/-- A `d`-path (Definition 3, `main.tex:402–404` of `arXiv:2506.12921v1`): a walk of
`(d - 1)`-simplices in `neighborGraph K d hd` whose `(d - 1)`-simplices are pairwise distinct
(`p.IsPath`) and whose traversed `d`-simplices `σ_i ∪ σ_{i+1}` are pairwise distinct. -/
structure IsDPath {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim K (d - 1)} (p : (neighborGraph K d hd).Walk σ σ') : Prop where
  /-- All `(d - 1)`-simplices along `p` are pairwise distinct. -/
  isPath : p.IsPath
  /-- All `d`-simplices `σ_i ∪ σ_{i+1}` traversed by `p` are pairwise distinct. -/
  dSimplices_nodup : (dSimplicesOfWalk p).Nodup

/-- The type of `d`-paths from `σ` to `σ'` in `K`. -/
abbrev DPath (K : AbstractSimplicialComplex ι) (d : ℕ) (hd : 1 ≤ d)
    (σ σ' : SimplexOfDim K (d - 1)) : Type _ :=
  {p : (neighborGraph K d hd).Walk σ σ' // IsDPath p}

/-- The trivial length-0 walk at `σ` is a `d`-path. -/
theorem isDPath_nil {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    (σ : SimplexOfDim K (d - 1)) :
    IsDPath (SimpleGraph.Walk.nil (G := neighborGraph K d hd) (u := σ)) :=
  ⟨SimpleGraph.Walk.IsPath.nil, List.nodup_nil⟩

/-- A single neighbor step is a `d`-path of length `1`. -/
theorem isDPath_cons_nil {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim K (d - 1)} (h : (neighborGraph K d hd).Adj σ σ') :
    IsDPath (SimpleGraph.Walk.cons h .nil) :=
  ⟨SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact h.ne),
   List.nodup_singleton _⟩

/-- Reversing a `d`-path yields a `d`-path. -/
theorem IsDPath.reverse {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim K (d - 1)} {p : (neighborGraph K d hd).Walk σ σ'} (hp : IsDPath p) :
    IsDPath p.reverse :=
  ⟨hp.isPath.reverse, by
    rw [dSimplicesOfWalk_reverse]
    exact List.nodup_reverse.mpr hp.dSimplices_nodup⟩

/-- A `d`-cycle (Definition 3, `main.tex:402–404` of `arXiv:2506.12921v1`): a nonempty closed walk
starting and ending at `σ` whose internal `(d - 1)`-simplices are pairwise distinct and whose
traversed `d`-simplices `σ_i ∪ σ_{i+1}` are pairwise distinct. -/
structure IsDCycle {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ : SimplexOfDim K (d - 1)} (p : (neighborGraph K d hd).Walk σ σ) : Prop where
  /-- A `d`-cycle has positive length. -/
  ne_nil : p ≠ .nil
  /-- The `(d - 1)`-simplices `σ_1, ..., σ_l` (equivalently `σ_0, ..., σ_{l-1}`) are distinct. -/
  support_tail_nodup : p.support.tail.Nodup
  /-- All traversed `d`-simplices `σ_i ∪ σ_{i+1}` are pairwise distinct. -/
  dSimplices_nodup : (dSimplicesOfWalk p).Nodup

/-- Every `d`-cycle has length at least `3`. -/
theorem IsDCycle.three_le_length {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ : SimplexOfDim K (d - 1)} {p : (neighborGraph K d hd).Walk σ σ} (hp : IsDCycle p) :
    3 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | cons h₁ q₁ =>
    cases q₁ with
    | nil => exact absurd (neighborGraph_adj.mp h₁) (isNeighbor_irrefl hd σ)
    | cons h₂ q₂ =>
      cases q₂ with
      | nil =>
        have hnd := hp.dSimplices_nodup
        simp only [dSimplicesOfWalk_cons, dSimplicesOfWalk_nil, List.nodup_cons,
          List.mem_singleton] at hnd
        exact absurd (Subtype.ext (by simp [Finset.union_comm])) hnd.1
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons]
        omega

/-- Every `d`-cycle is a `SimpleGraph.Walk.IsCycle` in `neighborGraph K d hd`. -/
theorem IsDCycle.isCycle {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {σ : SimplexOfDim K (d - 1)} {p : (neighborGraph K d hd).Walk σ σ} (hp : IsDCycle p) :
    p.IsCycle := by
  let edgeUnion : Sym2 (SimplexOfDim K (d - 1)) → Finset ι :=
    Sym2.lift ⟨fun u v => u.1 ∪ v.1, fun u v => Finset.union_comm u.1 v.1⟩
  have hmap : ∀ {a b : SimplexOfDim K (d - 1)} (r : (neighborGraph K d hd).Walk a b),
      r.edges.map edgeUnion = (dSimplicesOfWalk r).map Subtype.val := by
    intro a b r
    induction r with
    | nil => rfl
    | cons _ _ ih => simp [SimpleGraph.Walk.edges_cons, dSimplicesOfWalk_cons, edgeUnion, ih]
  have hedges : p.edges.Nodup := by
    refine List.Nodup.of_map edgeUnion ?_
    rw [hmap p]
    exact hp.dSimplices_nodup.map Subtype.val_injective
  exact ⟨⟨⟨hedges⟩, hp.ne_nil⟩, hp.support_tail_nodup⟩

/-- Consecutive `d`-simplices along any walk of length at least `2` share the intermediate
`(d - 1)`-simplex, and therefore have nonempty intersection whenever `1 ≤ d`.
This clarifies Definition 3 (`main.tex:402–404` of `arXiv:2506.12921v1`): the phrase
"disjoint collection" cannot mean pairwise vertex-set disjointness for paths of length `≥ 2`, and
instead means pairwise distinctness of the traversed `d`-simplices. -/
theorem consecutive_dSimplices_nonempty_inter {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) {σ₀ σ₁ σ₂ : SimplexOfDim K (d - 1)} :
    ((σ₀.1 ∪ σ₁.1) ∩ (σ₁.1 ∪ σ₂.1)).Nonempty := by
  have hne : σ₁.1.Nonempty :=
    Finset.card_pos.mp (by rw [card_eq_of_simplexOfDim_pred hd σ₁]; omega)
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hv, Finset.mem_union_left _ hv⟩⟩

/-- No walk of length at least `2` in a `d`-complex (`1 ≤ d`) can have pairwise vertex-disjoint
traversed `d`-simplices. -/
theorem no_vertex_disjoint_dPath_of_two_le {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) {σ σ' : SimplexOfDim K (d - 1)} (p : (neighborGraph K d hd).Walk σ σ')
    (hlen : 2 ≤ p.length) :
    ¬ (dSimplicesOfWalk p).Pairwise (fun τ₁ τ₂ => Disjoint τ₁.1 τ₂.1) := by
  cases p with
  | nil => simp at hlen
  | cons h₁ q₁ =>
    rename_i σ₁
    cases q₁ with
    | nil => simp at hlen
    | cons h₂ q₂ =>
      rename_i σ₂
      intro hpw
      simp only [dSimplicesOfWalk_cons, List.pairwise_cons] at hpw
      have hdisj : Disjoint (σ.1 ∪ σ₁.1) (σ₁.1 ∪ σ₂.1) := by
        simpa only [IsNeighbor.toDSimplex_val] using hpw.1 _ (List.mem_cons_self ..)
      obtain ⟨v, hv⟩ := consecutive_dSimplices_nonempty_inter hd (σ₀ := σ) (σ₁ := σ₁) (σ₂ := σ₂)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

/-- When `d = 1` (graphs), a walk is a `1`-path iff it is a simple graph path (every `1`-simplex
has only two `0`-faces, so distinct vertices automatically prevent repeating edges). -/
theorem isDPath_iff_isPath_of_dim_one {K : AbstractSimplicialComplex ι}
    {σ σ' : SimplexOfDim K (1 - 1)} (p : (neighborGraph K 1 (le_refl 1)).Walk σ σ') :
    IsDPath p ↔ p.IsPath := by
  refine ⟨fun h => h.isPath, fun hp => ⟨hp, ?_⟩⟩
  induction p with
  | nil => exact List.nodup_nil
  | @cons u v w h q ih =>
    have hq : q.IsPath := hp.of_cons
    have hu : u ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rw [dSimplicesOfWalk_cons, List.nodup_cons]
    refine ⟨?_, ih hq⟩
    intro hmem
    have hcard_u : u.1.card = 1 := u.2.2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard_u
    have hmem_sub : ∀ {a b : SimplexOfDim K (1 - 1)}
        (r : (neighborGraph K 1 (le_refl 1)).Walk a b)
        (τ : SimplexOfDim K 1), τ ∈ dSimplicesOfWalk r →
        ∀ y ∈ τ.1, ∃ s ∈ r.support, s.1 = {y} := by
      intro a b r τ hτ y hy
      induction r with
      | nil => cases hτ
      | @cons a₁ a₂ a₃ ha r' ihr =>
        simp only [dSimplicesOfWalk_cons, List.mem_cons] at hτ
        rcases hτ with rfl | hτ'
        · simp only [IsNeighbor.toDSimplex_val] at hy
          rcases Finset.mem_union.mp hy with hy₁ | hy₂
          · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp a₁.2.2
            have hyz : y = z := Finset.mem_singleton.mp (hz ▸ hy₁)
            exact ⟨a₁, SimpleGraph.Walk.start_mem_support _, hyz ▸ hz⟩
          · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp a₂.2.2
            have hyz : y = z := Finset.mem_singleton.mp (hz ▸ hy₂)
            exact ⟨a₂, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), hyz ▸ hz⟩
        · obtain ⟨s, hs, hsy⟩ := ihr hτ'
          exact ⟨s, List.mem_cons_of_mem _ hs, hsy⟩
    have hx_in : x ∈ (neighborGraph_adj.mp h).toDSimplex.1 := by
      rw [IsNeighbor.toDSimplex_val]
      exact Finset.mem_union_left _ (hx ▸ Finset.mem_singleton_self x)
    obtain ⟨s, hs, hsx⟩ := hmem_sub q _ hmem x hx_in
    have hsu : s = u := Subtype.ext (by rw [hsx, hx])
    exact hu (hsu ▸ hs)

end DPathAndCycle

section WalkWeightAndDistance

variable {ι : Type*} [DecidableEq ι]

/-- The total weight of a walk `p` in a weighted `d`-complex `W`, defined as the sum of `W.weight`
over all `d`-simplices `σ_i ∪ σ_{i+1}` traversed by `p`. -/
def walkWeight {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    {σ σ' : SimplexOfDim W.complex (d - 1)} (p : (neighborGraph W.complex d hd).Walk σ σ') : ℝ :=
  ((dSimplicesOfWalk p).map W.weight).sum

/-- The empty walk has weight `0`. -/
@[simp]
theorem walkWeight_nil {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    (σ : SimplexOfDim W.complex (d - 1)) :
    walkWeight W hd (SimpleGraph.Walk.nil (G := neighborGraph W.complex d hd) (u := σ)) = 0 := by
  rfl

/-- Prepending a neighbor step adds the weight of the `d`-simplex `u ∪ v`. -/
@[simp]
theorem walkWeight_cons {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    {u v w : SimplexOfDim W.complex (d - 1)} (h : (neighborGraph W.complex d hd).Adj u v)
    (q : (neighborGraph W.complex d hd).Walk v w) :
    walkWeight W hd (SimpleGraph.Walk.cons h q) =
      W.weight (neighborGraph_adj.mp h).toDSimplex + walkWeight W hd q := by rfl

/-- Walk weight is additive under walk concatenation. -/
@[simp]
theorem walkWeight_append {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    {u v w : SimplexOfDim W.complex (d - 1)} (p : (neighborGraph W.complex d hd).Walk u v)
    (q : (neighborGraph W.complex d hd).Walk v w) :
    walkWeight W hd (p.append q) = walkWeight W hd p + walkWeight W hd q := by
  simp only [walkWeight, dSimplicesOfWalk_append, List.map_append (f := W.weight), List.sum_append]

/-- Reversing a walk preserves its total weight. -/
@[simp]
theorem walkWeight_reverse {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    {u v : SimplexOfDim W.complex (d - 1)} (p : (neighborGraph W.complex d hd).Walk u v) :
    walkWeight W hd p.reverse = walkWeight W hd p := by
  simp only [walkWeight, dSimplicesOfWalk_reverse, List.map_reverse (f := W.weight),
    List.sum_reverse]

/-- Under nonnegative weights, every walk has nonnegative weight. -/
theorem walkWeight_nonneg {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {u v : SimplexOfDim W.complex (d - 1)}
    (p : (neighborGraph W.complex d hd).Walk u v) :
    0 ≤ walkWeight W hd p := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hr
  exact hw.weight_nonneg τ

private theorem list_sum_le_of_sublist_nonneg {l₁ l₂ : List ℝ} (hsub : List.Sublist l₁ l₂)
    (hnn : ∀ x ∈ l₂, 0 ≤ x) : l₁.sum ≤ l₂.sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a h ih =>
    have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
    have hrec := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons]
    linarith
  | cons_cons a h ih =>
    have hrec := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons]
    linarith

private theorem walkWeight_bypass_le {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {u v : SimplexOfDim W.complex (d - 1)}
    (p : (neighborGraph W.complex d hd).Walk u v) :
    walkWeight W hd p.bypass ≤ walkWeight W hd p := by
  have hsub : List.Sublist (dSimplicesOfWalk p.bypass) (dSimplicesOfWalk p) := by
    rw [dSimplicesOfWalk_eq_map_darts, dSimplicesOfWalk_eq_map_darts]
    exact p.darts_bypass_sublist_darts.map _
  refine list_sum_le_of_sublist_nonneg (hsub.map W.weight) fun r hr => ?_
  obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hr
  exact hw.weight_nonneg τ

private theorem split_at_dSimplex_mem {K : AbstractSimplicialComplex ι} {d : ℕ} {hd : 1 ≤ d}
    {u w : SimplexOfDim K (d - 1)} (q : (neighborGraph K d hd).Walk u w)
    {τ : SimplexOfDim K d} (hτ : τ ∈ dSimplicesOfWalk q) :
    ∃ (a b : SimplexOfDim K (d - 1)) (r₁ : (neighborGraph K d hd).Walk u a)
      (hab : (neighborGraph K d hd).Adj a b) (r₂ : (neighborGraph K d hd).Walk b w),
      (neighborGraph_adj.mp hab).toDSimplex = τ ∧ q = r₁.append (.cons hab r₂) := by
  induction q with
  | nil => cases hτ
  | @cons x y z h q' ih =>
    simp only [dSimplicesOfWalk_cons, List.mem_cons] at hτ
    rcases hτ with rfl | hτ'
    · exact ⟨x, y, .nil, h, q', rfl, rfl⟩
    · obtain ⟨a, b, r₁, hab, r₂, hEq, hq⟩ := ih hτ'
      exact ⟨a, b, .cons h r₁, hab, r₂, hEq, by rw [hq]; rfl⟩

private theorem walk_support_eq_cons_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support = u :: p.support.tail := by
  cases p <;> rfl

private theorem isPath_of_append_right {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (h : (p.append q).IsPath) : q.IsPath := by
  refine SimpleGraph.Walk.IsPath.mk' ?_
  have hnd := h.support_nodup
  rw [SimpleGraph.Walk.support_append] at hnd
  have hq_tail : q.support.tail.Nodup := (List.nodup_append.mp hnd).2.1
  have hv_mem : v ∈ p.support := SimpleGraph.Walk.end_mem_support p
  have hv_not : v ∉ q.support.tail := fun hv => (List.nodup_append.mp hnd).2.2 v hv_mem v hv rfl
  rw [walk_support_eq_cons_tail q]
  exact List.nodup_cons.mpr ⟨hv_not, hq_tail⟩

private theorem support_subset_append_right {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : q.support ⊆ (p.append q).support := by
  intro x hx
  rw [SimpleGraph.Walk.support_append]
  rw [walk_support_eq_cons_tail q] at hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support p)
  · exact List.mem_append_right _ hx'

private theorem exists_dPath_of_isPath {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {u v : SimplexOfDim W.complex (d - 1)}
    (p : (neighborGraph W.complex d hd).Walk u v) (hp : p.IsPath) :
    ∃ q : (neighborGraph W.complex d hd).Walk u v,
      IsDPath q ∧ walkWeight W hd q ≤ walkWeight W hd p ∧ q.support ⊆ p.support := by
  induction p with
  | nil => exact ⟨.nil, isDPath_nil _, le_rfl, List.Subset.refl _⟩
  | @cons x y z h p' ih =>
    have hp' : p'.IsPath := hp.of_cons
    have hx_not : x ∉ p'.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    obtain ⟨q', hq'D, hq'w, hq'sub⟩ := ih hp'
    have hx_not_q' : x ∉ q'.support := fun hx => hx_not (hq'sub hx)
    let τ : SimplexOfDim W.complex d := (neighborGraph_adj.mp h).toDSimplex
    by_cases hτ : τ ∈ dSimplicesOfWalk q'
    · obtain ⟨a, b, r₁, hab, r₂, hEq, hq'eq⟩ := split_at_dSimplex_mem q' hτ
      have hr₂_sub_q' : r₂.support ⊆ q'.support := by
        rw [hq'eq]
        intro s hs
        exact support_subset_append_right r₁ (.cons hab r₂) (List.mem_cons_of_mem _ hs)
      have hb_in_q' : b ∈ q'.support := hr₂_sub_q' (SimpleGraph.Walk.start_mem_support r₂)
      have hxb : x ≠ b := fun heq => hx_not_q' (heq ▸ hb_in_q')
      have hx_sub : x.1 ⊆ τ.1 := by
        change x.1 ⊆ (neighborGraph_adj.mp h).toDSimplex.1
        rw [IsNeighbor.toDSimplex_val]
        exact Finset.subset_union_left
      have hb_sub : b.1 ⊆ τ.1 := by
        have hval : a.1 ∪ b.1 = τ.1 := by
          have := congrArg Subtype.val hEq
          simpa only [IsNeighbor.toDSimplex_val] using this
        rw [← hval]
        exact Finset.subset_union_right
      have hxb_adj : (neighborGraph W.complex d hd).Adj x b :=
        neighborGraph_adj.mpr (isNeighbor_of_subset_dSimplex hd hx_sub hb_sub hxb)
      have hxb_union : (neighborGraph_adj.mp hxb_adj).toDSimplex = τ := by
        refine Subtype.ext ?_
        rw [IsNeighbor.toDSimplex_val]
        exact union_eq_of_subset_dSimplex hd hx_sub hb_sub hxb
      have hr₂_path : r₂.IsPath := by
        have h1 : (SimpleGraph.Walk.cons hab r₂).IsPath :=
          isPath_of_append_right (hq'eq ▸ hq'D.isPath)
        exact h1.of_cons
      have hr₂_dsim_nd : (dSimplicesOfWalk (SimpleGraph.Walk.cons hxb_adj r₂)).Nodup := by
        have hnd := hq'D.dSimplices_nodup
        rw [hq'eq, dSimplicesOfWalk_append, dSimplicesOfWalk_cons, hEq] at hnd
        have hnd2 := (List.nodup_append.mp hnd).2.1
        rw [dSimplicesOfWalk_cons, hxb_union]
        exact hnd2
      have hcons_path : (SimpleGraph.Walk.cons hxb_adj r₂).IsPath :=
        hr₂_path.cons (fun hx => hx_not_q' (hr₂_sub_q' hx))
      have hw_le : walkWeight W hd (.cons hxb_adj r₂) ≤ walkWeight W hd (.cons h p') := by
        have hq'w_eq : walkWeight W hd q' =
            walkWeight W hd r₁ + W.weight τ + walkWeight W hd r₂ := by
          rw [hq'eq, walkWeight_append, walkWeight_cons, hEq, add_assoc]
        have hr₁_nn : 0 ≤ walkWeight W hd r₁ := walkWeight_nonneg hw r₁
        have hτ_nn : 0 ≤ W.weight τ := hw.weight_nonneg τ
        rw [walkWeight_cons, hxb_union, walkWeight_cons]
        change W.weight τ + walkWeight W hd r₂ ≤ W.weight τ + walkWeight W hd p'
        linarith
      refine ⟨.cons hxb_adj r₂, ⟨hcons_path, hr₂_dsim_nd⟩, hw_le, ?_⟩
      intro s hs
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hs ⊢
      rcases hs with rfl | hs'
      · exact Or.inl rfl
      · exact Or.inr (hq'sub (hr₂_sub_q' hs'))
    · refine ⟨.cons h q', ⟨hq'D.isPath.cons hx_not_q',
        List.nodup_cons.mpr ⟨hτ, hq'D.dSimplices_nodup⟩⟩, ?_, ?_⟩
      · rw [walkWeight_cons, walkWeight_cons]
        linarith
      · intro s hs
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hs ⊢
        rcases hs with rfl | hs'
        · exact Or.inl rfl
        · exact Or.inr (hq'sub hs')

/-- **Walk-to-`d`-path shortcut theorem**: under nonnegative weights, every walk (chain of
`d`-simplices) from `σ` to `σ'` can be shortened to a simple `d`-path from `σ` to `σ'` whose
weight is at most that of the original walk. -/
theorem exists_dPath_weight_le_of_walk {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {σ σ' : SimplexOfDim W.complex (d - 1)}
    (p : (neighborGraph W.complex d hd).Walk σ σ') :
    ∃ q : (neighborGraph W.complex d hd).Walk σ σ',
      IsDPath q ∧ walkWeight W hd q ≤ walkWeight W hd p := by
  obtain ⟨q, hqD, hqw, _⟩ := exists_dPath_of_isPath hw p.bypass p.bypass_isPath
  exact ⟨q, hqD, hqw.trans (walkWeight_bypass_le hw p)⟩

private theorem walk_ext_support {V : Type*} {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (h : p.support = q.support) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ q' =>
      simp only [SimpleGraph.Walk.support_nil, SimpleGraph.Walk.support_cons] at h
      have hlen := congrArg List.length h
      simp at hlen
  | @cons a b c hab p' ih =>
    cases q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, SimpleGraph.Walk.support_cons] at h
      have hlen := congrArg List.length h
      simp at hlen
    | @cons _ b' _ hab' q' =>
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq, true_and] at h
      have hb : b = b' := by
        have h1 := congrArg List.head? h
        rw [walk_support_eq_cons_tail p', walk_support_eq_cons_tail q'] at h1
        exact Option.some.inj (by simpa only [List.head?_cons] using h1)
      subst hb
      congr 1
      exact ih h

/-- On a finite vertex type, there are only finitely many simple `d`-paths between any two
`(d - 1)`-simplices. -/
theorem finite_dPath [Finite ι] (K : AbstractSimplicialComplex ι) (d : ℕ) (hd : 1 ≤ d)
    (σ σ' : SimplexOfDim K (d - 1)) : Finite (DPath K d hd σ σ') := by
  have hfin : Finite (SimplexOfDim K (d - 1)) := finite_simplexOfDim K (d - 1)
  let N := Nat.card (SimplexOfDim K (d - 1))
  let f : DPath K d hd σ σ' → Fin N → Option (SimplexOfDim K (d - 1)) :=
    fun p i => p.1.support[i.1]?
  have hinj : Function.Injective f := by
    intro p q hpq
    refine Subtype.ext (walk_ext_support (List.ext_getElem? fun i => ?_))
    by_cases hi : i < N
    · exact congrFun hpq ⟨i, hi⟩
    · have hp_len : p.1.support.length ≤ N := by
        rw [SimpleGraph.Walk.length_support]
        exact p.2.isPath.length_lt_natCard
      have hq_len : q.1.support.length ≤ N := by
        rw [SimpleGraph.Walk.length_support]
        exact q.2.isPath.length_lt_natCard
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  exact Finite.of_injective f hinj

/-- The finite set of total weights of all simple `d`-paths from `σ` to `σ'`. -/
noncomputable def dPathWeights [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    (σ σ' : SimplexOfDim W.complex (d - 1)) : Finset ℝ :=
  let _ : Finite (DPath W.complex d hd σ σ') := finite_dPath W.complex d hd σ σ'
  (Set.finite_range fun p : DPath W.complex d hd σ σ' => walkWeight W hd p.1).toFinset

/-- Membership in `dPathWeights`. -/
theorem mem_dPathWeights [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim W.complex (d - 1)} {r : ℝ} :
    r ∈ dPathWeights W hd σ σ' ↔ ∃ p : DPath W.complex d hd σ σ', walkWeight W hd p.1 = r := by
  simp only [dPathWeights, Set.Finite.mem_toFinset, Set.mem_range]

/-- The **weighted distance** `d_w(σ, σ')` between two `(d - 1)`-simplices (Section 2.1 of
`arXiv:2506.12921v1`): the minimum total weight of a `d`-path from `σ` to `σ'`, and `⊤` (`∞`)
if no `d`-path exists. -/
noncomputable def weightedDist [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    (σ σ' : SimplexOfDim W.complex (d - 1)) : WithTop ℝ :=
  (dPathWeights W hd σ σ').min

/-- The weighted distance is at most the weight of any simple `d`-path. -/
theorem weightedDist_le_dPath [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim W.complex (d - 1)} (p : DPath W.complex d hd σ σ') :
    weightedDist W hd σ σ' ≤ (walkWeight W hd p.1 : ℝ) :=
  Finset.min_le (mem_dPathWeights.mpr ⟨p, rfl⟩)

/-- Under nonnegative weights, the weighted distance is at most the weight of any walk
(chain of `d`-simplices). -/
theorem weightedDist_le_walk [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} {σ σ' : SimplexOfDim W.complex (d - 1)}
    (p : (neighborGraph W.complex d hd).Walk σ σ') :
    weightedDist W hd σ σ' ≤ (walkWeight W hd p : ℝ) := by
  obtain ⟨q, hqD, hqw⟩ := exists_dPath_weight_le_of_walk hw p
  exact (weightedDist_le_dPath ⟨q, hqD⟩).trans (WithTop.coe_le_coe.mpr hqw)

/-- Whenever `d_w(σ, σ') < ⊤`, there exists a shortest `d`-path attaining `d_w(σ, σ')`. -/
theorem exists_shortest_dPath [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} {hd : 1 ≤ d}
    {σ σ' : SimplexOfDim W.complex (d - 1)} (hfin : weightedDist W hd σ σ' < ⊤) :
    ∃ p : DPath W.complex d hd σ σ',
      (walkWeight W hd p.1 : WithTop ℝ) = weightedDist W hd σ σ' := by
  have hne : (dPathWeights W hd σ σ').Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have htop : weightedDist W hd σ σ' = ⊤ := by
      simp only [weightedDist, hemp, Finset.min_empty]
    exact (lt_irrefl ⊤) (htop ▸ hfin)
  obtain ⟨r, hr⟩ := Finset.min_of_nonempty hne
  have hmem : r ∈ dPathWeights W hd σ σ' := Finset.mem_of_min hr
  obtain ⟨p, rfl⟩ := mem_dPathWeights.mp hmem
  exact ⟨p, hr.symm⟩

/-- `d_w(σ, σ') = ∞` if and only if there is no `d`-path from `σ` to `σ'`. -/
theorem weightedDist_eq_top_iff_isEmpty [Finite ι] {d : ℕ} {W : WeightedDComplex ι d}
    {hd : 1 ≤ d} {σ σ' : SimplexOfDim W.complex (d - 1)} :
    weightedDist W hd σ σ' = ⊤ ↔ IsEmpty (DPath W.complex d hd σ σ') := by
  rw [weightedDist, Finset.min_eq_top, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    refine ⟨fun p => h (walkWeight W hd p.1) (mem_dPathWeights.mpr ⟨p, rfl⟩)⟩
  · intro h r hr
    obtain ⟨p, _⟩ := mem_dPathWeights.mp hr
    exact h.false p

/-- Under nonnegative weights, `d_w(σ, σ') = ∞` iff `σ` and `σ'` are not reachable in
`neighborGraph`. -/
theorem weightedDist_eq_top_iff_not_reachable [Finite ι] {d : ℕ} {W : WeightedDComplex ι d}
    (hw : W.NonnegWeight) {hd : 1 ≤ d} {σ σ' : SimplexOfDim W.complex (d - 1)} :
    weightedDist W hd σ σ' = ⊤ ↔ ¬ (neighborGraph W.complex d hd).Reachable σ σ' := by
  rw [weightedDist_eq_top_iff_isEmpty]
  constructor
  · intro hemp ⟨p⟩
    obtain ⟨q, hqD, _⟩ := exists_dPath_weight_le_of_walk hw p
    exact hemp.false ⟨q, hqD⟩
  · intro hnr
    exact ⟨fun p => hnr ⟨p.1⟩⟩

/-- Under nonnegative weights, every weighted distance is nonnegative (`0 ≤ d_w(σ, σ')`). -/
theorem weightedDist_nonneg [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} (σ σ' : SimplexOfDim W.complex (d - 1)) :
    (0 : WithTop ℝ) ≤ weightedDist W hd σ σ' := by
  by_cases htop : weightedDist W hd σ σ' = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨p, hp⟩ := exists_shortest_dPath (lt_top_iff_ne_top.mpr htop)
    rw [← hp]
    exact WithTop.coe_le_coe.mpr (walkWeight_nonneg hw p.1)

/-- Under nonnegative weights, the weighted distance from any `(d - 1)`-simplex to itself is `0`. -/
theorem weightedDist_self [Finite ι] {d : ℕ} {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {hd : 1 ≤ d} (σ : SimplexOfDim W.complex (d - 1)) :
    weightedDist W hd σ σ = 0 := by
  refine le_antisymm ?_ (weightedDist_nonneg hw σ σ)
  simpa only [walkWeight_nil, WithTop.coe_zero] using
    weightedDist_le_dPath (W := W) (hd := hd) ⟨.nil, isDPath_nil σ⟩

/-- Weighted distance is symmetric: `d_w(σ, σ') = d_w(σ', σ)`. -/
theorem weightedDist_symm [Finite ι] {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    (σ σ' : SimplexOfDim W.complex (d - 1)) :
    weightedDist W hd σ σ' = weightedDist W hd σ' σ := by
  unfold weightedDist
  congr 1
  ext r
  simp only [mem_dPathWeights]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨⟨p.reverse, hp.reverse⟩, walkWeight_reverse W hd p⟩
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨⟨p.reverse, hp.reverse⟩, walkWeight_reverse W hd p⟩

/-- Extending by a single neighbor step gives `d_w(σ₀, σ₂) ≤ d_w(σ₀, σ₁) + w(σ₁ ∪ σ₂)`. -/
theorem weightedDist_le_add_neighbor [Finite ι] {d : ℕ} {W : WeightedDComplex ι d}
    (hw : W.NonnegWeight) {hd : 1 ≤ d} {σ₀ σ₁ σ₂ : SimplexOfDim W.complex (d - 1)}
    (h : IsNeighbor W.complex d σ₁ σ₂) :
    weightedDist W hd σ₀ σ₂ ≤
      weightedDist W hd σ₀ σ₁ + (W.weight h.toDSimplex : ℝ) := by
  by_cases htop : weightedDist W hd σ₀ σ₁ = ⊤
  · rw [htop, WithTop.top_add]
    exact le_top
  · obtain ⟨p, hp⟩ := exists_shortest_dPath (lt_top_iff_ne_top.mpr htop)
    rw [← hp, ← WithTop.coe_add]
    have hadj : (neighborGraph W.complex d hd).Adj σ₁ σ₂ := neighborGraph_adj.mpr h
    have hle := weightedDist_le_walk hw (p.1.append (.cons hadj .nil))
    simpa only [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero] using hle

/-- Triangle inequality for weighted distance under nonnegative weights. -/
theorem weightedDist_triangle [Finite ι] {d : ℕ} {W : WeightedDComplex ι d}
    (hw : W.NonnegWeight) {hd : 1 ≤ d} (σ₁ σ₂ σ₃ : SimplexOfDim W.complex (d - 1)) :
    weightedDist W hd σ₁ σ₃ ≤ weightedDist W hd σ₁ σ₂ + weightedDist W hd σ₂ σ₃ := by
  by_cases h1 : weightedDist W hd σ₁ σ₂ = ⊤
  · rw [h1, WithTop.top_add]; exact le_top
  · by_cases h2 : weightedDist W hd σ₂ σ₃ = ⊤
    · rw [h2, WithTop.add_top]; exact le_top
    · obtain ⟨p₁, hp₁⟩ := exists_shortest_dPath (lt_top_iff_ne_top.mpr h1)
      obtain ⟨p₂, hp₂⟩ := exists_shortest_dPath (lt_top_iff_ne_top.mpr h2)
      rw [← hp₁, ← hp₂, ← WithTop.coe_add]
      simpa only [walkWeight_append] using weightedDist_le_walk hw (p₁.1.append p₂.1)

end WalkWeightAndDistance

end Papers.arxiv_2506_12921
