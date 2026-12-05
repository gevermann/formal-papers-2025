module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Nodup
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Directed Graphs, Shortest-Path Distances, Linearizations, and Bottleneck Vertices

Foundational graph-theoretic definitions and results for the formalization of
*Simpler Universally Optimal Dijkstra* (`arXiv:2504.17327`).

We work over Mathlib's canonical `Digraph V` carrier with positive real edge weights
`w : V → V → ℝ`, defining directed walks, shortest-path distances, distance orderings
(linearizations `ℓ(G, s)`), unweighted BFS levels, bottleneck vertices, and bottleneck paths.

## Main definitions

* `Papers.arxiv_2504_17327.DirWalk`: directed walks in a `Digraph V` with length, weight,
  support, and simple-path predicate.
* `Papers.arxiv_2504_17327.IsPosWeight`: positivity of edge weights on edges of `G`.
* `Papers.arxiv_2504_17327.spDist`: shortest-path distance from `s` to `v` in `(G, w)`.
* `Papers.arxiv_2504_17327.IsDistOrder`, `IsLinearization`, `numLinearizations`:
  distance orderings and the linearization count `ℓ(G, s)` (Section 4 of `main.tex`).
* `Papers.arxiv_2504_17327.hopDist`, `bfsLevel`, `bfsDepth`, `IsBottleneckVertex`,
  `nonBottleneckCount`: BFS levels, bottleneck vertices, and non-bottleneck count `n̄`
  (Appendix A of `main.tex`).

## Main results

* `Papers.arxiv_2504_17327.exists_shortest_walk`: on a finite digraph with positive weights,
  every reachable distance is attained by a simple directed path.
* `Papers.arxiv_2504_17327.spDist_eq_rank_of_arborescence`: telescoping tree-weight
  construction assigning exact prescribed distances along any spanning arborescence.
* `Papers.arxiv_2504_17327.bottleneck_spDist_eq_add`: for consecutive bottleneck vertices
  `u, v`, `spDist G w s v = spDist G w s u + w u v` for every positive weighting `w`
  (distance part of the Observation at `main.tex:526-529`).
-/

public section

namespace Papers.arxiv_2504_17327

universe u

section Walks

variable {V : Type u} (G : Digraph V)

/-- A directed walk from `u` to `v` in a `Digraph V`. -/
inductive DirWalk : V → V → Type u
  | nil {u : V} : DirWalk u u
  | cons {u v x : V} (h : G.Adj u v) (p : DirWalk v x) : DirWalk u x

namespace DirWalk

variable {G}

/-- Number of edges in a directed walk. -/
def length : ∀ {u v : V}, DirWalk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

@[simp]
theorem length_nil {u : V} : (DirWalk.nil (G := G) (u := u)).length = 0 := by rfl

@[simp]
theorem length_cons {u v x : V} (h : G.Adj u v) (p : DirWalk G v x) :
    (DirWalk.cons h p).length = p.length + 1 := by rfl

/-- Total weight of a directed walk under edge-weight function `w`. -/
def weight (w : V → V → ℝ) : ∀ {u v : V}, DirWalk G u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w u v + p.weight w

@[simp]
theorem weight_nil (w : V → V → ℝ) {u : V} :
    (DirWalk.nil (G := G) (u := u)).weight w = 0 := by rfl

@[simp]
theorem weight_cons (w : V → V → ℝ) {u v x : V} (h : G.Adj u v) (p : DirWalk G v x) :
    (DirWalk.cons h p).weight w = w u v + p.weight w := by rfl

/-- List of vertices visited by a directed walk, from start to end. -/
def support : ∀ {u v : V}, DirWalk G u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

@[simp]
theorem support_nil {u : V} : (DirWalk.nil (G := G) (u := u)).support = [u] := by rfl

@[simp]
theorem support_cons {u v x : V} (h : G.Adj u v) (p : DirWalk G v x) :
    (DirWalk.cons h p).support = u :: p.support := by rfl

/-- Length of `support` is one more than walk length. -/
@[simp]
theorem length_support {u v : V} (p : DirWalk G u v) : p.support.length = p.length + 1 := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- The start vertex lies in the support of a walk. -/
theorem start_mem_support {u v : V} (p : DirWalk G u v) : u ∈ p.support := by
  cases p <;> simp

/-- The end vertex lies in the support of a walk. -/
theorem end_mem_support {u v : V} (p : DirWalk G u v) : v ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Concatenation of two directed walks. -/
def append : ∀ {u v x : V}, DirWalk G u v → DirWalk G v x → DirWalk G u x
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

@[simp]
theorem append_nil {u v : V} (p : DirWalk G u v) : p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

theorem append_assoc {a b c d : V} (p : DirWalk G a b) (q : DirWalk G b c)
    (r : DirWalk G c d) : p.append (q.append r) = (p.append q).append r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

@[simp]
theorem length_append {u v x : V} (p : DirWalk G u v) (q : DirWalk G v x) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | cons _ _ ih => simp [append, ih, Nat.add_right_comm]

@[simp]
theorem weight_append (w : V → V → ℝ) {u v x : V} (p : DirWalk G u v) (q : DirWalk G v x) :
    (p.append q).weight w = p.weight w + q.weight w := by
  induction p with
  | nil => simp [append]
  | cons _ _ ih => simp [append, ih, add_assoc]

/-- Appending a single edge to the end of a walk. -/
def snoc {u v x : V} (p : DirWalk G u v) (h : G.Adj v x) : DirWalk G u x :=
  p.append (.cons h .nil)

@[simp]
theorem length_snoc {u v x : V} (p : DirWalk G u v) (h : G.Adj v x) :
    (p.snoc h).length = p.length + 1 := by
  simp [snoc]

@[simp]
theorem weight_snoc (w : V → V → ℝ) {u v x : V} (p : DirWalk G u v) (h : G.Adj v x) :
    (p.snoc h).weight w = p.weight w + w v x := by
  simp [snoc]

/-- A directed walk is a simple path if its vertex support has no duplicates. -/
def IsPath {u v : V} (p : DirWalk G u v) : Prop :=
  p.support.Nodup

/-- Two directed walks with the same endpoints and vertex support are equal. -/
theorem eq_of_support_eq {u v : V} :
    ∀ {p q : DirWalk G u v}, p.support = q.support → p = q
  | .nil, .nil, _ => rfl
  | .nil, .cons _ q, h => by
    have hlen := congrArg List.length h
    simp at hlen
  | .cons _ p, .nil, h => by
    have hlen := congrArg List.length h
    simp at hlen
  | .cons (v := v₁) h₁ p₁, .cons (v := v₂) h₂ p₂, h => by
    have htail : p₁.support = p₂.support := by
      simp only [support_cons, List.cons.injEq] at h
      exact h.2
    have hv : v₁ = v₂ := by
      cases p₁ <;> cases p₂ <;> simp_all
    subst hv
    have hp : p₁ = p₂ := eq_of_support_eq htail
    subst hp
    rfl

/-- Splitting a walk at any vertex `x` appearing in its support. -/
theorem split_at_mem {u v x : V} (p : DirWalk G u v) (hx : x ∈ p.support) :
    ∃ (p₁ : DirWalk G u x) (p₂ : DirWalk G x v),
      p₁.append p₂ = p ∧ p₁.length + p₂.length = p.length := by
  induction p with
  | @nil a =>
    have hxa : x = a := by simpa using hx
    subst hxa
    exact ⟨.nil, .nil, rfl, by simp⟩
  | @cons a b c hab p ih =>
    simp only [support_cons, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨.nil, .cons hab p, rfl, by simp⟩
    · obtain ⟨p₁, p₂, happ, hlen⟩ := ih hmem
      refine ⟨.cons hab p₁, p₂, ?_, ?_⟩
      · simp [append, happ]
      · simp only [length_cons]
        omega

/-- Every walk from `u` to `v` has a simple subpath whose length is at most the original length
and whose weight (under any nonnegative edge weighting) is at most the original weight. -/
theorem exists_isPath_le {w : V → V → ℝ} (hw : ∀ a b, G.Adj a b → 0 ≤ w a b)
    {u v : V} (p : DirWalk G u v) :
    ∃ q : DirWalk G u v, q.IsPath ∧ q.length ≤ p.length ∧ q.weight w ≤ p.weight w := by
  suffices ∀ k : ℕ, ∀ {u v : V} (p : DirWalk G u v), p.length ≤ k →
      ∃ q : DirWalk G u v, q.IsPath ∧ q.length ≤ p.length ∧ q.weight w ≤ p.weight w from
    this p.length p le_rfl
  intro k
  induction k with
  | zero =>
    intro u v p hp
    cases p with
    | nil => exact ⟨.nil, by simp [IsPath], le_rfl, le_rfl⟩
    | cons _ _ => simp at hp
  | succ k ih =>
    intro u v p hp
    cases p with
    | nil => exact ⟨.nil, by simp [IsPath], le_rfl, le_rfl⟩
    | @cons _ b _ hab p =>
      have hplen : p.length ≤ k := by simpa using hp
      obtain ⟨q, hq_path, hq_len, hq_w⟩ := ih p hplen
      by_cases hu : u ∈ q.support
      · obtain ⟨q₁, q₂, happ, hlen⟩ := split_at_mem q hu
        have hq₂_path : q₂.IsPath := by
          have hsub : q₂.support.Sublist (q₁.append q₂).support := by
            clear * -
            induction q₁ with
            | nil => exact List.Sublist.refl _
            | cons _ _ ih₁ => exact List.Sublist.cons _ (ih₁ q₂)
          rw [happ] at hsub
          exact hq_path.sublist hsub
        have hq₁_nonneg : 0 ≤ q₁.weight w := by
          clear * - hw
          induction q₁ with
          | nil => simp
          | cons h _ ih₁ => exact add_nonneg (hw _ _ h) ih₁
        have hab_nonneg : 0 ≤ w u b := hw u b hab
        have hq_eq : q₁.weight w + q₂.weight w = q.weight w := by
          rw [← weight_append, happ]
        refine ⟨q₂, hq₂_path, ?_, ?_⟩
        · simp only [length_cons]
          omega
        · simp only [weight_cons]
          linarith
      · refine ⟨.cons hab q, ?_, ?_, ?_⟩
        · exact List.nodup_cons.mpr ⟨hu, hq_path⟩
        · simp only [length_cons]
          omega
        · simp only [weight_cons]
          linarith

/-- Nonnegativity of walk weight under nonnegative edge weights. -/
theorem weight_nonneg {w : V → V → ℝ} (hw : ∀ a b, G.Adj a b → 0 ≤ w a b)
    {u v : V} (p : DirWalk G u v) : 0 ≤ p.weight w := by
  induction p with
  | nil => simp
  | cons h _ ih => exact add_nonneg (hw _ _ h) ih

/-- Positivity of walk weight for any walk between distinct vertices under positive weights. -/
theorem weight_pos_of_ne {w : V → V → ℝ} (hw : ∀ a b, G.Adj a b → 0 < w a b)
    {u v : V} (huv : u ≠ v) (p : DirWalk G u v) : 0 < p.weight w := by
  cases p with
  | nil => exact (huv rfl).elim
  | cons h q =>
    have h1 : 0 < w _ _ := hw _ _ h
    have h2 : 0 ≤ q.weight w := weight_nonneg (fun a b hab ↦ (hw a b hab).le) q
    simp only [weight_cons]
    linarith

/-- Telescoping lower bound: if `r b - r a ≤ w a b` on every edge, then `r v - r u ≤ p.weight w`. -/
theorem sub_le_weight {w : V → V → ℝ} {r : V → ℝ}
    (hr : ∀ a b, G.Adj a b → r b - r a ≤ w a b)
    {u v : V} (p : DirWalk G u v) : r v - r u ≤ p.weight w := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have he := hr _ _ h
    simp only [weight_cons]
    linarith

end DirWalk

/-- Positive edge weighting on a digraph `G`. -/
def IsPosWeight (w : V → V → ℝ) : Prop :=
  ∀ u v, G.Adj u v → 0 < w u v

theorem IsPosWeight.pos {w : V → V → ℝ} (hw : IsPosWeight G w) {u v : V} (h : G.Adj u v) :
    0 < w u v := by exact hw u v h

theorem IsPosWeight.mk {w : V → V → ℝ} (h : ∀ u v, G.Adj u v → 0 < w u v) :
    IsPosWeight G w := by exact h

/-- Reachability from `u` to `v` in `G`. -/
def Reachable (u v : V) : Prop :=
  Nonempty (DirWalk G u v)

theorem Reachable.of_walk {u v : V} (p : DirWalk G u v) : Reachable G u v := by exact ⟨p⟩

theorem Reachable.nonempty {u v : V} (h : Reachable G u v) : Nonempty (DirWalk G u v) := by exact h

/-- Standing assumption (`main.tex:182`): every vertex of `G` is reachable from `s`. -/
def AllReachable (s : V) : Prop :=
  ∀ v : V, Reachable G s v

theorem AllReachable.to_reachable {s : V} (h : AllReachable G s) (v : V) :
    Reachable G s v := by exact h v

theorem AllReachable.mk {s : V} (h : ∀ v, Reachable G s v) : AllReachable G s := by exact h

/-- Shortest-path distance from `u` to `v` in `(G, w)` (in `ℝ`, defined via `sInf` of walk
weights; attains the exact finite minimum on finite graphs whenever `Reachable G u v` and
`IsPosWeight G w`). -/
noncomputable def spDist (w : V → V → ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ p : DirWalk G u v, p.weight w = r}

/-- Peeling off the last edge of any walk of nonzero length. -/
private theorem walk_snoc_decomp_of_length_ne_zero {u v : V} (p : DirWalk G u v)
    (hlen : p.length ≠ 0) :
    ∃ (x : V) (q : DirWalk G u x) (hxv : G.Adj x v),
      q.snoc hxv = p ∧ q.length + 1 = p.length := by
  induction p with
  | nil => simp at hlen
  | @cons a b c hab p ih =>
    cases p with
    | nil => exact ⟨a, .nil, hab, rfl, by simp⟩
    | cons h₂ p₂ =>
      obtain ⟨x, q, hxc, hq, hql⟩ := ih (by simp)
      refine ⟨x, .cons hab q, hxc, ?_, ?_⟩
      · simp [DirWalk.snoc, DirWalk.append, ← hq]
      · simp only [DirWalk.length_cons] at hql ⊢
        omega

/-- Peeling off the last edge of any walk between distinct vertices. -/
private theorem walk_snoc_decomp {u v : V} (p : DirWalk G u v) (huv : u ≠ v) :
    ∃ (x : V) (q : DirWalk G u x) (hxv : G.Adj x v),
      q.snoc hxv = p ∧ q.length + 1 = p.length := by
  apply walk_snoc_decomp_of_length_ne_zero G p
  cases p with
  | nil => exact (huv rfl).elim
  | cons _ _ => simp

end Walks

section FiniteDistances

variable {V : Type u} (G : Digraph V)

/-- Every simple path in a finite digraph has length strictly less than `Fintype.card V`. -/
theorem DirWalk.length_lt_card_of_isPath [Fintype V] {u v : V} {p : DirWalk G u v}
    (hp : p.IsPath) : p.length < Fintype.card V := by
  have hle : p.support.length ≤ Fintype.card V := hp.length_le_card
  rw [DirWalk.length_support] at hle
  omega

/-- The set of weights of simple paths from `u` to `v` in a finite digraph is finite. -/
theorem finite_isPath_weights [Finite V] (w : V → V → ℝ) (u v : V) :
    {r : ℝ | ∃ p : DirWalk G u v, p.IsPath ∧ p.weight w = r}.Finite := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : List V → ℝ := fun L ↦
    if h : ∃ p : DirWalk G u v, p.support = L then (Classical.choose h).weight w else 0
  have hsub : {r : ℝ | ∃ p : DirWalk G u v, p.IsPath ∧ p.weight w = r} ⊆
      f '' {L : List V | L.length ≤ Fintype.card V} := by
    rintro r ⟨p, hp, rfl⟩
    refine ⟨p.support, hp.length_le_card, ?_⟩
    have hex : ∃ q : DirWalk G u v, q.support = p.support := ⟨p, rfl⟩
    have hval : f p.support = (Classical.choose hex).weight w := by
      simp only [f, hex, ↓reduceDIte]
    rw [hval, DirWalk.eq_of_support_eq (Classical.choose_spec hex)]
  have hfin_lists : ({L : List V | L.length ≤ Fintype.card V}).Finite := by
    have hfin_k : ∀ k : ℕ, ({L : List V | L.length = k}).Finite := fun k ↦ by
      refine Set.Finite.of_finite_image (f := fun (L : List V) ↦
        if h : L.length = k then (fun i : Fin k ↦ L[i.1]'(h.symm ▸ i.2)) else fun _ ↦ u) ?_ ?_
      · exact Set.toFinite _
      · intro L₁ hL₁ L₂ hL₂ heq
        simp only [Set.mem_ofPred_eq] at hL₁ hL₂
        simp only [hL₁, hL₂, ↓reduceDIte] at heq
        apply List.ext_getElem (hL₁.trans hL₂.symm)
        intro i hi₁ hi₂
        exact congrFun heq ⟨i, hL₁ ▸ hi₁⟩
    have hunion : {L : List V | L.length ≤ Fintype.card V} =
        ⋃ k ∈ Set.Iic (Fintype.card V), {L : List V | L.length = k} := by
      ext L
      simp
    rw [hunion]
    exact (Set.finite_Iic (Fintype.card V)).biUnion (fun k _ ↦ hfin_k k)
  exact (hfin_lists.image f).subset hsub

/-- On a finite digraph with positive edge weights, the shortest-path distance to any reachable
vertex is attained by a simple directed path. -/
theorem exists_shortest_walk [Finite V] {w : V → V → ℝ} (hw : IsPosWeight G w) {u v : V}
    (hreach : Reachable G u v) :
    ∃ p : DirWalk G u v, p.IsPath ∧ p.weight w = spDist G w u v := by
  have hnn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab ↦ (hw a b hab).le
  let S_path : Set ℝ := {r : ℝ | ∃ p : DirWalk G u v, p.IsPath ∧ p.weight w = r}
  let S_all : Set ℝ := {r : ℝ | ∃ p : DirWalk G u v, p.weight w = r}
  have hne_path : S_path.Nonempty := by
    obtain ⟨p⟩ := hreach
    obtain ⟨q, hq, _, _⟩ := DirWalk.exists_isPath_le hnn p
    exact ⟨q.weight w, q, hq, rfl⟩
  have hfin_path : S_path.Finite := finite_isPath_weights G w u v
  obtain ⟨m, hm_mem, hm_le⟩ := hfin_path.exists_minimalFor id S_path hne_path
  have hm_le_all : ∀ r ∈ S_all, m ≤ r := by
    rintro r ⟨p, rfl⟩
    obtain ⟨q, hq, _, hqw⟩ := DirWalk.exists_isPath_le hnn p
    have hmq : m ≤ q.weight w := by
      by_contra hlt
      push Not at hlt
      have hle' : m ≤ q.weight w := hm_le ⟨q, hq, rfl⟩ hlt.le
      linarith
    exact hmq.trans hqw
  have hdist_eq : spDist G w u v = m := by
    unfold spDist
    apply le_antisymm
    · obtain ⟨q, _, rfl⟩ := hm_mem
      exact csInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact DirWalk.weight_nonneg hnn p⟩ ⟨q, rfl⟩
    · exact le_csInf ⟨m, by obtain ⟨q, _, rfl⟩ := hm_mem; exact ⟨q, rfl⟩⟩ hm_le_all
  obtain ⟨q, hq, hqw⟩ := hm_mem
  exact ⟨q, hq, hqw.trans hdist_eq.symm⟩

/-- Every walk has weight at least the shortest-path distance. -/
theorem spDist_le_weight {w : V → V → ℝ} (hw : IsPosWeight G w) {u v : V} (p : DirWalk G u v) :
    spDist G w u v ≤ p.weight w := by
  have hnn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab ↦ (hw a b hab).le
  exact csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact DirWalk.weight_nonneg hnn q⟩ ⟨p, rfl⟩

/-- Distance from any vertex to itself is `0`. -/
theorem spDist_self {w : V → V → ℝ} (hw : IsPosWeight G w) (u : V) :
    spDist G w u u = 0 := by
  have hnn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab ↦ (hw a b hab).le
  apply le_antisymm
  · exact (spDist_le_weight G hw (.nil (u := u))).trans_eq (by simp)
  · exact le_csInf ⟨0, .nil, rfl⟩ (by rintro _ ⟨p, rfl⟩; exact DirWalk.weight_nonneg hnn p)

/-- Shortest-path distances are nonnegative. -/
theorem spDist_nonneg [Finite V] {w : V → V → ℝ} (hw : IsPosWeight G w) {u v : V}
    (hreach : Reachable G u v) : 0 ≤ spDist G w u v := by
  obtain ⟨p, _, hp⟩ := exists_shortest_walk G hw hreach
  rw [← hp]
  exact DirWalk.weight_nonneg (fun a b hab ↦ (hw a b hab).le) p

/-- Shortest-path distance between distinct reachable vertices is strictly positive. -/
theorem spDist_pos_of_ne [Finite V] {w : V → V → ℝ} (hw : IsPosWeight G w) {u v : V}
    (hreach : Reachable G u v) (huv : u ≠ v) : 0 < spDist G w u v := by
  obtain ⟨p, _, hp⟩ := exists_shortest_walk G hw hreach
  rw [← hp]
  exact DirWalk.weight_pos_of_ne hw huv p

/-- Triangle inequality along a single directed edge. -/
theorem spDist_triangle [Finite V] {w : V → V → ℝ} (hw : IsPosWeight G w) {s u v : V}
    (hreach : Reachable G s u) (huv : G.Adj u v) :
    spDist G w s v ≤ spDist G w s u + w u v := by
  obtain ⟨p, _, hp⟩ := exists_shortest_walk G hw hreach
  have hle := spDist_le_weight G hw (p.snoc huv)
  rw [DirWalk.weight_snoc, hp] at hle
  exact hle

/-- Triangle inequality along an arbitrary directed walk. -/
theorem spDist_le_spDist_add_weight [Finite V] {w : V → V → ℝ} (hw : IsPosWeight G w) {s u v : V}
    (hreach : Reachable G s u) (q : DirWalk G u v) :
    spDist G w s v ≤ spDist G w s u + q.weight w := by
  obtain ⟨p, _, hp⟩ := exists_shortest_walk G hw hreach
  have hle := spDist_le_weight G hw (p.append q)
  rw [DirWalk.weight_append, hp] at hle
  exact hle

/-- Every reachable vertex `v ≠ s` has an in-neighbor `u` achieving
`spDist s v = spDist s u + w u v`. -/
theorem exists_pred_spDist_eq [Finite V] {w : V → V → ℝ} (hw : IsPosWeight G w) {s v : V}
    (hreach : Reachable G s v) (hvs : v ≠ s) :
    ∃ u : V, Reachable G s u ∧ G.Adj u v ∧ spDist G w s v = spDist G w s u + w u v := by
  obtain ⟨p, _, hp⟩ := exists_shortest_walk G hw hreach
  obtain ⟨u, q, huv, hsnoc, _⟩ := walk_snoc_decomp G p hvs.symm
  have hru : Reachable G s u := ⟨q⟩
  refine ⟨u, hru, huv, le_antisymm (spDist_triangle G hw hru huv) ?_⟩
  have hqu : spDist G w s u ≤ q.weight w := spDist_le_weight G hw q
  have hpw : p.weight w = q.weight w + w u v := by
    rw [← hsnoc, DirWalk.weight_snoc]
  linarith

/-- Telescoping arborescence weighting lemma: given a spanning parent map `par` rooted at `s`
and a rank function `r : V → ℝ` with `r s = 0`, `0 ≤ r v`, and `r (par v) < r v` for all `v ≠ s`,
assigning weight `r v - r u` to tree edges and any `M > max r` to non-tree edges produces a
positive weighting whose exact shortest-path distances equal `r`. -/
theorem spDist_eq_rank_of_arborescence [Finite V] {s : V}
    (par : {v : V // v ≠ s} → V)
    (hpar : ∀ v : {v : V // v ≠ s}, G.Adj (par v) v.1)
    (r : V → ℝ) (hrs : r s = 0) (hr_nonneg : ∀ v, 0 ≤ r v)
    (hr_lt : ∀ v : {v : V // v ≠ s}, r (par v) < r v.1)
    (M : ℝ) (hM : ∀ v, r v < M) :
    ∃ w' : V → V → ℝ,
      IsPosWeight G w' ∧
      (∀ v : {v : V // v ≠ s}, w' (par v) v.1 = r v.1 - r (par v)) ∧
      (∀ a b : V, (∀ hb : b ≠ s, par ⟨b, hb⟩ ≠ a) → w' a b = M) ∧
      ∀ v : V, spDist G w' s v = r v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let w' : V → V → ℝ := fun u v ↦
    if h : ∃ hv : v ≠ s, par ⟨v, hv⟩ = u then r v - r u else M
  have hM_pos : 0 < M := by linarith [hr_nonneg s, hM s]
  have hw'_pos : IsPosWeight G w' := by
    intro a b _
    by_cases h : ∃ hb : b ≠ s, par ⟨b, hb⟩ = a
    · simp only [w', h, ↓reduceDIte]
      obtain ⟨hb, rfl⟩ := h
      linarith [hr_lt ⟨b, hb⟩]
    · simp only [w', h, ↓reduceDIte]
      exact hM_pos
  have hedge_le : ∀ a b, G.Adj a b → r b - r a ≤ w' a b := by
    intro a b _
    by_cases h : ∃ hb : b ≠ s, par ⟨b, hb⟩ = a
    · simp only [w', h, ↓reduceDIte]
      exact le_rfl
    · simp only [w', h, ↓reduceDIte]
      linarith [hr_nonneg a, hM b]
  have hwalk_eq : ∀ v : V, ∃ p : DirWalk G s v, p.weight w' = r v := by
    suffices ∀ k : ℕ, ∀ v : V,
        (Finset.univ.filter fun u : V ↦ r u < r v).card ≤ k →
        ∃ p : DirWalk G s v, p.weight w' = r v by
      intro v
      exact this (Fintype.card V) v (Finset.card_le_univ _)
    intro k
    induction k with
    | zero =>
      intro v hv
      by_cases hvs : v = s
      · subst hvs
        exact ⟨.nil, by simp [hrs]⟩
      · exfalso
        have hmem : par ⟨v, hvs⟩ ∈ Finset.univ.filter (fun u : V ↦ r u < r v) := by
          simp [hr_lt ⟨v, hvs⟩]
        have hpos : 0 < (Finset.univ.filter fun u : V ↦ r u < r v).card :=
          Finset.card_pos.mpr ⟨_, hmem⟩
        omega
    | succ k ih =>
      intro v hv
      by_cases hvs : v = s
      · subst hvs
        exact ⟨.nil, by simp [hrs]⟩
      · let u := par ⟨v, hvs⟩
        have hru : r u < r v := hr_lt ⟨v, hvs⟩
        have hsub : (Finset.univ.filter fun x : V ↦ r x < r u) ⊂
            (Finset.univ.filter fun x : V ↦ r x < r v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.trans hru
          · intro heq
            have hu_mem : u ∈ Finset.univ.filter (fun x : V ↦ r x < r v) := by simp [hru]
            rw [← heq] at hu_mem
            simp at hu_mem
        have hcard : (Finset.univ.filter fun x : V ↦ r x < r u).card ≤ k := by
          have := Finset.card_lt_card hsub
          omega
        obtain ⟨p, hp⟩ := ih u hcard
        refine ⟨p.snoc (hpar ⟨v, hvs⟩), ?_⟩
        rw [DirWalk.weight_snoc, hp]
        have hex : ∃ hv' : v ≠ s, par ⟨v, hv'⟩ = u := ⟨hvs, rfl⟩
        simp only [w', hex, ↓reduceDIte]
        ring
  refine ⟨w', hw'_pos, ?_, ?_, fun v ↦ le_antisymm ?_ ?_⟩
  · intro v
    simp only [w']
    split_ifs with h
    · rfl
    · exfalso
      exact h ⟨v.2, trivial⟩
  · intro a b hne
    have hnot : ¬ ∃ hb : b ≠ s, par ⟨b, hb⟩ = a := by
      rintro ⟨hb, heq⟩
      exact hne hb heq
    simp only [w', hnot, ↓reduceDIte]
  · obtain ⟨p, hp⟩ := hwalk_eq v
    exact (spDist_le_weight G hw'_pos p).trans_eq hp
  · obtain ⟨p, hp⟩ := hwalk_eq v
    refine le_csInf ⟨p.weight w', p, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    have hsub := DirWalk.sub_le_weight hedge_le q
    linarith [hrs]

end FiniteDistances

section Linearizations

variable {V : Type u} (G : Digraph V)

/-- Standing assumption (`main.tex:182`): no two vertices are equidistant from `s`. -/
def HasDistinctDists (w : V → V → ℝ) (s : V) : Prop :=
  Function.Injective (fun v : V ↦ spDist G w s v)

theorem HasDistinctDists.injective {w : V → V → ℝ} {s : V} (h : HasDistinctDists G w s) :
    Function.Injective (fun v : V ↦ spDist G w s v) := by exact h

theorem HasDistinctDists.mk {w : V → V → ℝ} {s : V}
    (h : Function.Injective (fun v : V ↦ spDist G w s v)) : HasDistinctDists G w s := by exact h

variable [Fintype V] [DecidableEq V]

/-- A bijection `L : Fin n ≃ {v : V // v ≠ s}` is the distance ordering of `(G, s, w)` if
distances from `s` are strictly increasing along `L`. -/
def IsDistOrder (w : V → V → ℝ) (s : V)
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) : Prop :=
  StrictMono (fun i ↦ spDist G w s (L i).1)

theorem IsDistOrder.strictMono {w : V → V → ℝ} {s : V}
    {L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}}
    (h : IsDistOrder G w s L) : StrictMono (fun i ↦ spDist G w s (L i).1) := by exact h

theorem IsDistOrder.mk {w : V → V → ℝ} {s : V}
    {L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}}
    (h : StrictMono (fun i ↦ spDist G w s (L i).1)) : IsDistOrder G w s L := by exact h

/-- Any strictly monotone function on `Fin n` is at least the identity. -/
private theorem fin_le_of_strictMono {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ k : Fin n, k ≤ f k := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  | succ m ih =>
    have hlt : f ⟨m, Nat.lt_of_succ_lt hk⟩ < f ⟨m + 1, hk⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have hle : m ≤ (f ⟨m, Nat.lt_of_succ_lt hk⟩).1 := ih (Nat.lt_of_succ_lt hk)
    exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt))

/-- Uniqueness of the distance ordering for a fixed weighting. -/
theorem isDistOrder_unique {w : V → V → ℝ} {s : V}
    {L₁ L₂ : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}}
    (h₁ : IsDistOrder G w s L₁) (h₂ : IsDistOrder G w s L₂) : L₁ = L₂ := by
  apply Equiv.ext
  intro i
  have hcomp : StrictMono (L₂.symm ∘ L₁) := by
    intro a b hab
    by_contra hle
    push Not at hle
    have hge : spDist G w s (L₂ (L₂.symm (L₁ b))).1 ≤
        spDist G w s (L₂ (L₂.symm (L₁ a))).1 := h₂.monotone hle
    simp only [Equiv.apply_symm_apply] at hge
    exact (h₁ hab).not_ge hge
  have hsym : StrictMono (L₁.symm ∘ L₂) := by
    intro a b hab
    by_contra hle
    push Not at hle
    have hge := h₁.monotone hle
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hge
    exact (h₂ hab).not_ge hge
  have hle₁ : i ≤ L₂.symm (L₁ i) := fin_le_of_strictMono hcomp i
  have hle₂ : L₂.symm (L₁ i) ≤ i := by
    have h := fin_le_of_strictMono hsym (L₂.symm (L₁ i))
    rw [Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
    exact h
  have heq : L₂.symm (L₁ i) = i := le_antisymm hle₂ hle₁
  have hL := congrArg L₂ heq
  rw [Equiv.apply_symm_apply] at hL
  exact hL

/-- Every positive edge weighting with distinct distances has a unique distance ordering. -/
theorem existsUnique_isDistOrder {w : V → V → ℝ} {s : V}
    (hdist : HasDistinctDists G w s) :
    ∃! L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}, IsDistOrder G w s L := by
  classical
  let f : {v : V // v ≠ s} → ℝ := fun v ↦ spDist G w s v.1
  have hfinj : Function.Injective f := fun a b hab ↦ Subtype.ext (hdist hab)
  let S : Finset ℝ := Finset.univ.image f
  have hScard : S.card = Fintype.card {v : V // v ≠ s} := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  let eS : Fin (Fintype.card {v : V // v ≠ s}) ≃o S := S.orderIsoOfFin hScard
  let invF : S → {v : V // v ≠ s} := fun r ↦
    Classical.choose (Finset.mem_image.mp r.2)
  have hinvF_spec : ∀ r : S, f (invF r) = r.1 := fun r ↦
    (Classical.choose_spec (Finset.mem_image.mp r.2)).2
  have hinvF_inj : Function.Injective invF := by
    intro r₁ r₂ h
    apply Subtype.ext
    rw [← hinvF_spec r₁, ← hinvF_spec r₂, h]
  have hcomp_inj : Function.Injective (invF ∘ eS) := hinvF_inj.comp eS.injective
  let L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} :=
    Equiv.ofBijective (invF ∘ eS) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hcomp_inj, by simp⟩)
  refine ⟨L, ?_, fun L' hL' ↦ isDistOrder_unique G hL' ?_⟩
  · intro i j hij
    change f (invF (eS i)) < f (invF (eS j))
    rw [hinvF_spec, hinvF_spec]
    exact eS.strictMono hij
  · intro i j hij
    change f (invF (eS i)) < f (invF (eS j))
    rw [hinvF_spec, hinvF_spec]
    exact eS.strictMono hij

/-- The unique distance ordering of `(G, s, w)` when distances are distinct. -/
noncomputable def distOrder {w : V → V → ℝ} {s : V} (hdist : HasDistinctDists G w s) :
    Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} :=
  Classical.choose (existsUnique_isDistOrder G hdist)

/-- `distOrder` satisfies `IsDistOrder`. -/
theorem distOrder_spec {w : V → V → ℝ} {s : V} (hdist : HasDistinctDists G w s) :
    IsDistOrder G w s (distOrder G hdist) :=
  (Classical.choose_spec (existsUnique_isDistOrder G hdist)).1

/-- Any bijection satisfying `IsDistOrder` equals `distOrder`. -/
theorem distOrder_eq {w : V → V → ℝ} {s : V} (hdist : HasDistinctDists G w s)
    {L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}}
    (hL : IsDistOrder G w s L) : distOrder G hdist = L :=
  isDistOrder_unique G (distOrder_spec G hdist) hL

/-- A linearization of `(G, s)` (`main.tex:404`): a permutation of `V \ {s}` realized as the
unique shortest-path distance ordering for some positive edge weighting `w'`. -/
def IsLinearization (s : V)
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) : Prop :=
  ∃ w : V → V → ℝ, IsPosWeight G w ∧ HasDistinctDists G w s ∧ IsDistOrder G w s L

theorem isLinearization_iff {s : V}
    {L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}} :
    IsLinearization G s L ↔
      ∃ w : V → V → ℝ, IsPosWeight G w ∧ HasDistinctDists G w s ∧ IsDistOrder G w s L := by
  rfl

/-- A strictly monotone distance ordering on `V \ {s}` under positive weights implies
`HasDistinctDists` on all of `V` (provided `AllReachable G s`). -/
theorem hasDistinctDists_of_isDistOrder {w : V → V → ℝ} {s : V}
    (hw : IsPosWeight G w) (hreach : AllReachable G s)
    {L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}}
    (hL : IsDistOrder G w s L) : HasDistinctDists G w s := by
  intro a b hab
  dsimp only at hab
  by_cases ha : a = s
  · subst ha
    by_contra hb
    have hpos := spDist_pos_of_ne G hw (hreach b) hb
    rw [spDist_self G hw] at hab
    linarith
  · by_cases hb : b = s
    · subst hb
      have hpos := spDist_pos_of_ne G hw (hreach a) (Ne.symm ha)
      rw [spDist_self G hw] at hab
      linarith
    · have h1 : spDist G w s (L (L.symm ⟨a, ha⟩)).1 =
          spDist G w s (L (L.symm ⟨b, hb⟩)).1 := by simpa using hab
      have h2 := hL.injective h1
      have h3 : (⟨a, ha⟩ : {v : V // v ≠ s}) = ⟨b, hb⟩ := L.symm.injective h2
      exact congrArg Subtype.val h3

/-- The finite set of all linearizations of `(G, s)`. -/
noncomputable def linearizations (s : V) :
    Finset (Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) := by
  classical
  exact Finset.univ.filter (IsLinearization G s)

/-- The number `ℓ(G, s)` of distinct linearizations of `(G, s)` (`main.tex:405`). -/
noncomputable def numLinearizations (s : V) : ℕ :=
  (linearizations G s).card

theorem numLinearizations_eq (s : V) :
    numLinearizations G s = (linearizations G s).card := by rfl

theorem mem_linearizations_iff (s : V)
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) :
    L ∈ linearizations G s ↔ IsLinearization G s L := by
  classical
  simp [linearizations]

end Linearizations

section HopDist

variable {V : Type u} (G : Digraph V)

/-- Unweighted BFS hop-distance from `s` to `v` (`main.tex:517-519`). -/
noncomputable def hopDist (s v : V) : ℕ :=
  sInf {k : ℕ | ∃ p : DirWalk G s v, p.length = k}

/-- Every walk from `s` to `v` has length at least `hopDist G s v`. -/
theorem hopDist_le_length {s v : V} (p : DirWalk G s v) :
    hopDist G s v ≤ p.length :=
  Nat.sInf_le ⟨p, rfl⟩

/-- Whenever `v` is reachable from `s`, there is a walk attaining `hopDist G s v`. -/
theorem exists_hopDist_walk {s v : V} (hreach : Reachable G s v) :
    ∃ p : DirWalk G s v, p.length = hopDist G s v := by
  obtain ⟨p⟩ := hreach
  exact Nat.sInf_mem (s := {k : ℕ | ∃ q : DirWalk G s v, q.length = k}) ⟨p.length, p, rfl⟩

/-- The source has hop-distance `0` from itself. -/
theorem hopDist_self (s : V) : hopDist G s s = 0 :=
  Nat.eq_zero_of_le_zero (hopDist_le_length G (.nil (u := s)))

/-- Any vertex at hop-distance `0` from `s` (when reachable) equals `s`. -/
theorem eq_of_hopDist_zero {s v : V} (hreach : Reachable G s v) (h0 : hopDist G s v = 0) :
    v = s := by
  obtain ⟨p, hp⟩ := exists_hopDist_walk G hreach
  rw [h0] at hp
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

/-- Along any edge `(u, v)`, hop-distance increases by at most `1`. -/
theorem hopDist_adj_le {s u v : V} (hreach : Reachable G s u) (huv : G.Adj u v) :
    hopDist G s v ≤ hopDist G s u + 1 := by
  obtain ⟨p, hp⟩ := exists_hopDist_walk G hreach
  have hle := hopDist_le_length G (p.snoc huv)
  rw [DirWalk.length_snoc, hp] at hle
  exact hle

/-- Every reachable vertex `v ≠ s` has an in-neighbor `u` at hop-distance `hopDist s v - 1`. -/
theorem exists_bfs_parent {s v : V} (hreach : Reachable G s v) (hvs : v ≠ s) :
    ∃ u : V, Reachable G s u ∧ G.Adj u v ∧ hopDist G s u + 1 = hopDist G s v := by
  obtain ⟨p, hp⟩ := exists_hopDist_walk G hreach
  obtain ⟨u, q, huv, _, hlen⟩ := walk_snoc_decomp G p hvs.symm
  have hru : Reachable G s u := ⟨q⟩
  have h1 : hopDist G s u ≤ q.length := hopDist_le_length G q
  have h2 : hopDist G s v ≤ hopDist G s u + 1 := hopDist_adj_le G hru huv
  refine ⟨u, hru, huv, ?_⟩
  omega

/-- Discrete intermediate value theorem for BFS levels along a walk from `s`:
for every `k ≤ hopDist G s v`, any walk `p : DirWalk G s v` visits a vertex `x` at hop-distance `k`
and splits as `p₁.append p₂` at `x`. -/
theorem walk_splits_at_hopDist {s v : V} (hreach : AllReachable G s)
    (p : DirWalk G s v) :
    ∀ k ≤ hopDist G s v,
      ∃ (x : V) (p₁ : DirWalk G s x) (p₂ : DirWalk G x v),
        hopDist G s x = k ∧ p₁.append p₂ = p := by
  suffices ∀ n : ℕ, ∀ {v : V} (p : DirWalk G s v), p.length ≤ n →
      ∀ k ≤ hopDist G s v,
        ∃ (x : V) (p₁ : DirWalk G s x) (p₂ : DirWalk G x v),
          hopDist G s x = k ∧ p₁.append p₂ = p by
    exact this p.length p le_rfl
  intro n
  induction n with
  | zero =>
    intro v p hplen k hk
    cases p with
    | nil =>
      have hk0 : k = 0 := by
        rw [hopDist_self] at hk
        omega
      subst hk0
      exact ⟨s, .nil, .nil, hopDist_self G s, rfl⟩
    | cons _ _ => simp at hplen
  | succ n ih =>
    intro v p hplen k hk
    by_cases hkeq : k = hopDist G s v
    · exact ⟨v, p, .nil, hkeq.symm, DirWalk.append_nil p⟩
    · have hklt : k < hopDist G s v := Nat.lt_of_le_of_ne hk hkeq
      have hvs : v ≠ s := by
        intro h
        subst h
        rw [hopDist_self] at hklt
        omega
      obtain ⟨u, q, huv, hsnoc, hqlen⟩ := walk_snoc_decomp G p hvs.symm
      have hstep : hopDist G s v ≤ hopDist G s u + 1 := hopDist_adj_le G (hreach u) huv
      have hku : k ≤ hopDist G s u := by omega
      obtain ⟨x, p₁, p₂, hx, happ⟩ := ih q (by omega) k hku
      refine ⟨x, p₁, p₂.snoc huv, hx, ?_⟩
      change p₁.append (p₂.append (.cons huv .nil)) = p
      rw [DirWalk.append_assoc, happ]
      exact hsnoc

end HopDist

section BFSAndBottlenecks

variable {V : Type u} [Fintype V] (G : Digraph V)

/-- The `k`-th BFS level `L_k = {v ∈ V | hopDist G s v = k}` (`main.tex:518-519`). -/
noncomputable def bfsLevel (s : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ hopDist G s v = k)

theorem mem_bfsLevel_iff (s : V) (k : ℕ) (v : V) :
    v ∈ bfsLevel G s k ↔ hopDist G s v = k := by
  classical
  simp [bfsLevel]

/-- The number `d` of BFS levels (`1 + max_v hopDist G s v`, `main.tex:517`). -/
noncomputable def bfsDepth (s : V) : ℕ :=
  Finset.univ.sup (hopDist G s) + 1

/-- Every vertex has hop-distance strictly less than `bfsDepth G s`. -/
theorem hopDist_lt_bfsDepth (s v : V) : hopDist G s v < bfsDepth G s := by
  unfold bfsDepth
  exact Nat.lt_succ_of_le (Finset.le_sup (f := hopDist G s) (Finset.mem_univ v))

/-- Every BFS level `L_k` for `k < bfsDepth G s` is nonempty. -/
theorem bfsLevel_nonempty {s : V} (hreach : AllReachable G s) {k : ℕ}
    (hk : k < bfsDepth G s) : (bfsLevel G s k).Nonempty := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := ⟨s, Finset.mem_univ s⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ hne (hopDist G s)
  have hkv : k ≤ hopDist G s v := by
    unfold bfsDepth at hk
    omega
  obtain ⟨p⟩ := hreach v
  obtain ⟨x, _, _, hx, _⟩ := walk_splits_at_hopDist G hreach p k hkv
  exact ⟨x, by simp [bfsLevel, hx]⟩

/-- Level `0` consists solely of the source vertex `s`. -/
theorem bfsLevel_zero {s : V} (hreach : AllReachable G s) :
    bfsLevel G s 0 = {s} := by
  classical
  ext v
  simp only [bfsLevel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨eq_of_hopDist_zero G (hreach v), fun h ↦ h ▸ hopDist_self G s⟩

/-- A vertex `v` is a bottleneck vertex if its BFS level has cardinality `1` (`main.tex:520`). -/
def IsBottleneckVertex (s v : V) : Prop :=
  (bfsLevel G s (hopDist G s v)).card = 1

theorem isBottleneckVertex_iff (s v : V) :
    IsBottleneckVertex G s v ↔ (bfsLevel G s (hopDist G s v)).card = 1 := by
  rfl

/-- Uniqueness characterization of a bottleneck vertex: it is the only vertex at its BFS level. -/
theorem eq_of_isBottleneckVertex {s u x : V} (hb : IsBottleneckVertex G s u)
    (hx : hopDist G s x = hopDist G s u) : x = u := by
  classical
  have hmem_u : u ∈ bfsLevel G s (hopDist G s u) := by simp [bfsLevel]
  have hmem_x : x ∈ bfsLevel G s (hopDist G s u) := by simp [bfsLevel, hx]
  exact Finset.card_le_one.mp hb.le x hmem_x u hmem_u

/-- Every walk from `s` to a vertex `v` with `hopDist G s u ≤ hopDist G s v` passes through any
bottleneck vertex `u`. -/
theorem walk_passes_through_bottleneck {s u v : V} (hreach : AllReachable G s)
    (hb : IsBottleneckVertex G s u) (huv : hopDist G s u ≤ hopDist G s v)
    (p : DirWalk G s v) :
    ∃ (p₁ : DirWalk G s u) (p₂ : DirWalk G u v), p₁.append p₂ = p := by
  obtain ⟨x, p₁, p₂, hx, happ⟩ := walk_splits_at_hopDist G hreach p (hopDist G s u) huv
  have hxu : x = u := eq_of_isBottleneckVertex G hb hx
  subst hxu
  exact ⟨p₁, p₂, happ⟩

/-- Distance monotonicity through a bottleneck vertex: if `u` is a bottleneck vertex and
`hopDist G s u ≤ hopDist G s v`, then `spDist G w s u ≤ spDist G w s v`. -/
theorem bottleneck_spDist_le {w : V → V → ℝ} (hw : IsPosWeight G w) {s u v : V}
    (hreach : AllReachable G s) (hb : IsBottleneckVertex G s u)
    (huv : hopDist G s u ≤ hopDist G s v) :
    spDist G w s u ≤ spDist G w s v := by
  obtain ⟨p, _, hp⟩ := exists_shortest_walk G hw (hreach v)
  obtain ⟨p₁, p₂, happ⟩ := walk_passes_through_bottleneck G hreach hb huv p
  have h1 : spDist G w s u ≤ p₁.weight w := spDist_le_weight G hw p₁
  have h2 : 0 ≤ p₂.weight w := DirWalk.weight_nonneg (fun a b hab ↦ (hw a b hab).le) p₂
  have h3 : p₁.weight w + p₂.weight w = spDist G w s v := by
    rw [← DirWalk.weight_append, happ, hp]
  linarith

/-- Strict distance inequality from a bottleneck vertex `u` to any distinct vertex `v` at level
`≥ hopDist G s u`. -/
theorem bottleneck_spDist_lt {w : V → V → ℝ} (hw : IsPosWeight G w) {s u v : V}
    (hreach : AllReachable G s) (hb : IsBottleneckVertex G s u)
    (huv : hopDist G s u ≤ hopDist G s v) (hne : u ≠ v) :
    spDist G w s u < spDist G w s v := by
  obtain ⟨p, _, hp⟩ := exists_shortest_walk G hw (hreach v)
  obtain ⟨p₁, p₂, happ⟩ := walk_passes_through_bottleneck G hreach hb huv p
  have h1 : spDist G w s u ≤ p₁.weight w := spDist_le_weight G hw p₁
  have h2 : 0 < p₂.weight w := DirWalk.weight_pos_of_ne hw hne p₂
  have h3 : p₁.weight w + p₂.weight w = spDist G w s v := by
    rw [← DirWalk.weight_append, happ, hp]
  linarith

/-- Consecutive bottleneck vertices `u, v` (with `hopDist G s v = hopDist G s u + 1`) are joined
by an edge `(u, v)`. -/
theorem bottleneck_consecutive_adj {s u v : V} (hreach : AllReachable G s)
    (hbu : IsBottleneckVertex G s u) (hstep : hopDist G s v = hopDist G s u + 1) :
    G.Adj u v := by
  have hvs : v ≠ s := by
    intro h
    subst h
    rw [hopDist_self] at hstep
    omega
  obtain ⟨x, _, hxv, hxstep⟩ := exists_bfs_parent G (hreach v) hvs
  have hxu : x = u := eq_of_isBottleneckVertex G hbu (by omega)
  exact hxu ▸ hxv

/-- Distance identity for consecutive bottleneck vertices (`main.tex:526-529`):
for every positive edge weighting `w`, `spDist G w s v = spDist G w s u + w u v`. -/
theorem bottleneck_spDist_eq_add {w : V → V → ℝ} (hw : IsPosWeight G w) {s u v : V}
    (hreach : AllReachable G s) (hbu : IsBottleneckVertex G s u)
    (hbv : IsBottleneckVertex G s v) (hstep : hopDist G s v = hopDist G s u + 1) :
    spDist G w s v = spDist G w s u + w u v := by
  have huv : G.Adj u v := bottleneck_consecutive_adj G hreach hbu hstep
  apply le_antisymm (spDist_triangle G hw (hreach u) huv)
  have hvs : v ≠ s := by
    intro h
    subst h
    rw [hopDist_self] at hstep
    omega
  obtain ⟨x, _, hxv, hdist_eq⟩ := exists_pred_spDist_eq G hw (hreach v) hvs
  have hxu_or_ge : hopDist G s x = hopDist G s u ∨ hopDist G s v ≤ hopDist G s x := by
    have h1 := hopDist_adj_le G (hreach x) hxv
    omega
  rcases hxu_or_ge with hxeq | hxge
  · have hxu : x = u := eq_of_isBottleneckVertex G hbu hxeq
    subst hxu
    exact hdist_eq.ge
  · exfalso
    have hdx : spDist G w s v ≤ spDist G w s x := bottleneck_spDist_le G hw hreach hbv hxge
    have hwx : 0 < w x v := hw x v hxv
    linarith

/-- The number `n̄` of non-bottleneck vertices (`main.tex:614`). -/
noncomputable def nonBottleneckCount (s : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : V ↦ ¬ IsBottleneckVertex G s v)).card

/-- Partition sum over BFS levels: `∑_{k < d} |L_k| = |V|`. -/
theorem sum_card_bfsLevel (s : V) :
    ∑ k ∈ Finset.range (bfsDepth G s), (bfsLevel G s k).card = Fintype.card V := by
  classical
  have hcard : ∀ k ∈ Finset.range (bfsDepth G s),
      (bfsLevel G s k).card = ∑ v : V, if hopDist G s v = k then 1 else 0 := by
    intro k _
    rw [bfsLevel, Finset.card_filter]
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  have hinner : ∀ v : V,
      (∑ k ∈ Finset.range (bfsDepth G s), if hopDist G s v = k then 1 else 0) = 1 := by
    intro v
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, hopDist_lt_bfsDepth G s v]
  simp [hinner]

/-- Non-bottleneck vertex count bounds (`main.tex:620`):
`|V| - d ≤ n̄ ≤ 2 * (|V| - d)`. -/
theorem nonBottleneckCount_bounds {s : V} (hreach : AllReachable G s) :
    Fintype.card V - bfsDepth G s ≤ nonBottleneckCount G s ∧
      nonBottleneckCount G s ≤ 2 * (Fintype.card V - bfsDepth G s) := by
  classical
  have hsum_all : ∑ k ∈ Finset.range (bfsDepth G s), (bfsLevel G s k).card = Fintype.card V :=
    sum_card_bfsLevel G s
  have hge1 : ∀ k ∈ Finset.range (bfsDepth G s), 1 ≤ (bfsLevel G s k).card := by
    intro k hk
    exact Finset.card_pos.mpr (bfsLevel_nonempty G hreach (Finset.mem_range.mp hk))
  have hnb_sum : nonBottleneckCount G s =
      ∑ k ∈ Finset.range (bfsDepth G s),
        if (bfsLevel G s k).card = 1 then 0 else (bfsLevel G s k).card := by
    unfold nonBottleneckCount
    have hfilt : (Finset.univ.filter (fun v : V ↦ ¬ IsBottleneckVertex G s v)).card =
        ∑ v : V, if ¬ IsBottleneckVertex G s v then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hfilt]
    have hsplit : ∀ v : V,
        (if ¬ IsBottleneckVertex G s v then (1 : ℕ) else 0) =
          ∑ k ∈ Finset.range (bfsDepth G s),
            if hopDist G s v = k ∧ (bfsLevel G s k).card ≠ 1 then 1 else 0 := by
      intro v
      have hmem : hopDist G s v ∈ Finset.range (bfsDepth G s) :=
        Finset.mem_range.mpr (hopDist_lt_bfsDepth G s v)
      rw [Finset.sum_eq_single (hopDist G s v)]
      · by_cases h1 : (bfsLevel G s (hopDist G s v)).card = 1 <;>
          simp [IsBottleneckVertex, h1]
      · intro k _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot hmem).elim
    rw [Finset.sum_congr rfl (fun v _ ↦ hsplit v), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : (bfsLevel G s k).card = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
      rw [bfsLevel, Finset.card_filter]
  have hdiff : Fintype.card V - bfsDepth G s =
      ∑ k ∈ Finset.range (bfsDepth G s), ((bfsLevel G s k).card - 1) := by
    have hadd : (∑ k ∈ Finset.range (bfsDepth G s), ((bfsLevel G s k).card - 1)) +
        bfsDepth G s = Fintype.card V := by
      calc (∑ k ∈ Finset.range (bfsDepth G s), ((bfsLevel G s k).card - 1)) + bfsDepth G s
          = ∑ k ∈ Finset.range (bfsDepth G s), (((bfsLevel G s k).card - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        _ = ∑ k ∈ Finset.range (bfsDepth G s), (bfsLevel G s k).card := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have := hge1 k hk
            omega
        _ = Fintype.card V := hsum_all
    omega
  rw [hnb_sum, hdiff]
  constructor
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    have := hge1 k hk
    split_ifs <;> omega
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have := hge1 k hk
    split_ifs <;> omega

/-- Every finite digraph where `s` reaches all vertices has at least one linearization. -/
theorem numLinearizations_pos [DecidableEq V] {s : V} (hreach : AllReachable G s) :
    0 < numLinearizations G s := by
  classical
  let par : {v : V // v ≠ s} → V := fun v ↦
    Classical.choose (exists_bfs_parent G (hreach v.1) v.2)
  have hpar_adj : ∀ v : {v : V // v ≠ s}, G.Adj (par v) v.1 := fun v ↦
    (Classical.choose_spec (exists_bfs_parent G (hreach v.1) v.2)).2.1
  have hpar_hop : ∀ v : {v : V // v ≠ s}, hopDist G s (par v) + 1 = hopDist G s v.1 := fun v ↦
    (Classical.choose_spec (exists_bfs_parent G (hreach v.1) v.2)).2.2
  let e₀ : {v : V // v ≠ s} ≃ Fin (Fintype.card {v : V // v ≠ s}) := Fintype.equivFin _
  let key : {v : V // v ≠ s} → ℕ := fun v ↦
    hopDist G s v.1 * (Fintype.card {v : V // v ≠ s} + 1) + (e₀ v).1 + 1
  have hkey_inj : Function.Injective key := by
    intro a b hab
    dsimp only [key] at hab
    have ha_lt : (e₀ a).1 < Fintype.card {v : V // v ≠ s} + 1 := Nat.lt_succ_of_lt (e₀ a).2
    have hb_lt : (e₀ b).1 < Fintype.card {v : V // v ≠ s} + 1 := Nat.lt_succ_of_lt (e₀ b).2
    have hab' : hopDist G s a.1 * (Fintype.card {v : V // v ≠ s} + 1) + (e₀ a).1 =
        hopDist G s b.1 * (Fintype.card {v : V // v ≠ s} + 1) + (e₀ b).1 := by omega
    have hmod : (e₀ a).1 = (e₀ b).1 := by
      have h1 := congrArg (· % (Fintype.card {v : V // v ≠ s} + 1)) hab'
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h1
      exact h1
    exact e₀.injective (Fin.ext hmod)
  let r : V → ℝ := fun v ↦ if hv : v = s then 0 else (key ⟨v, hv⟩ : ℝ)
  have hrs : r s = 0 := by simp [r]
  have hr_nn : ∀ v, 0 ≤ r v := by
    intro v
    by_cases hv : v = s
    · simp [r, hv]
    · simp only [r, hv, ↓reduceDIte]
      exact Nat.cast_nonneg _
  have hr_lt : ∀ v : {v : V // v ≠ s}, r (par v) < r v.1 := by
    intro v
    simp only [r, v.2, ↓reduceDIte]
    by_cases hp : par v = s
    · simp only [hp, ↓reduceDIte]
      have : 0 < key v := by simp [key]
      exact_mod_cast this
    · simp only [hp, ↓reduceDIte]
      have hhop : hopDist G s (par v) + 1 = hopDist G s v.1 := hpar_hop v
      have hlt : key ⟨par v, hp⟩ < key v := by
        simp only [key]
        have h1 : (e₀ ⟨par v, hp⟩).1 < Fintype.card {v : V // v ≠ s} := (e₀ ⟨par v, hp⟩).2
        have h2 : hopDist G s (par v) * (Fintype.card {v : V // v ≠ s} + 1) +
            (Fintype.card {v : V // v ≠ s} + 1) =
            hopDist G s v.1 * (Fintype.card {v : V // v ≠ s} + 1) := by
          rw [← hhop, Nat.add_mul, one_mul]
        omega
      exact_mod_cast hlt
  let M : ℝ := (Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ r) + 1
  have hM : ∀ v, r v < M := fun v ↦
    lt_add_of_le_of_pos (Finset.le_sup' r (Finset.mem_univ v)) zero_lt_one
  obtain ⟨w', hw'_pos, _, _, hw'_dist⟩ :=
    spDist_eq_rank_of_arborescence G par hpar_adj r hrs hr_nn hr_lt M hM
  have hdist_inj : HasDistinctDists G w' s := by
    intro a b hab
    dsimp only at hab
    rw [hw'_dist a, hw'_dist b] at hab
    by_cases ha : a = s
    · by_cases hb : b = s
      · exact ha.trans hb.symm
      · exfalso
        simp only [r, ha, hb, ↓reduceDIte] at hab
        have hpos : (0 : ℝ) < (key ⟨b, hb⟩ : ℝ) := by
          exact_mod_cast (by simp [key] : 0 < key ⟨b, hb⟩)
        linarith
    · by_cases hb : b = s
      · exfalso
        simp only [r, ha, hb, ↓reduceDIte] at hab
        have hpos : (0 : ℝ) < (key ⟨a, ha⟩ : ℝ) := by
          exact_mod_cast (by simp [key] : 0 < key ⟨a, ha⟩)
        linarith
      · simp only [r, ha, hb, ↓reduceDIte] at hab
        have hnat : key ⟨a, ha⟩ = key ⟨b, hb⟩ := by exact_mod_cast hab
        exact congrArg Subtype.val (hkey_inj hnat)
  exact Finset.card_pos.mpr ⟨distOrder G hdist_inj,
    (mem_linearizations_iff G s _).mpr ⟨w', hw'_pos, hdist_inj, distOrder_spec G hdist_inj⟩⟩

end BFSAndBottlenecks

end Papers.arxiv_2504_17327
