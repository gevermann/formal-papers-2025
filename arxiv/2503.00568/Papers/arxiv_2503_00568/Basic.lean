module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Bertram
   Ludäscher, Shawn Bowers, "Logica-TGD: Transforming Graph Databases Logically",
   arXiv:2503.00568, https://arxiv.org/abs/2503.00568. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.FixedPoints
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Basic Graph Transformations in Logica-TGD (§3 Intro, §3.1, §3.2)

This module formalizes the first three graph-transformation programs from Section 3 of
*Logica-TGD: Transforming Graph Databases Logically* (`arXiv:2503.00568`):

1. **Two-hop graph extension** (`main.tex:380-383`): extending a directed graph `G` with all
   two-step paths while preserving existing edges.
2. **Message passing with sink retention** (§3.1, `main.tex:397-405`): synchronous propagation of
   messages along directed edges with retention at sink vertices (`Relation.Normal G.Adj`).
3. **Shortest-path distances via `Min=` aggregation** (§3.2, `main.tex:420-425`): computing minimum
   hop distances in `ℕ∞` from a designated start node via the triangle-inequality relaxation rule.

## Main definitions

* `Papers.arxiv_2503_00568.twoHop`: two-hop graph extension `E2` of a digraph `G`.
* `Papers.arxiv_2503_00568.msgStep` and `msgState`: monotone message-passing operator and its
  `k`-step iterates.
* `Papers.arxiv_2503_00568.digraphDist`: shortest-path hop distance in `ℕ∞` from a start vertex.
* `Papers.arxiv_2503_00568.distStep`: monotone `Min=` distance-relaxation operator on `V → ℕ∞`.

## Main results

* `Papers.arxiv_2503_00568.transGen_twoHop_eq`: two-hop extension preserves transitive closure.
* `Papers.arxiv_2503_00568.mem_msgState_iff`: exact `k`-step characterization of message passing
  in terms of `Relation.RelatesInSteps`, `Relation.RelatesWithinSteps`, and `Relation.Normal`.
* `Papers.arxiv_2503_00568.msgState_eq_reachable_sinks_of_acyclic`: on a finite acyclic graph,
  message passing converges in at most `|V|` rounds to the reachable sink vertices.
* `Papers.arxiv_2503_00568.isFixedPt_distStep_iff`: `digraphDist G start` is the unique fixed
  point of `distStep G start` on any directed graph (finite or infinite).
* `Papers.arxiv_2503_00568.iterate_card_distStep_top_eq_digraphDist`: on a finite graph,
  iterating `distStep G start` `|V|` times from `⊤` yields `digraphDist G start`.
-/

public section

namespace Papers.arxiv_2503_00568

section TwoHop

variable {V : Type*}

/-- Two-hop graph extension `E2` (`main.tex:380-383`): retains all edges of `G` and adds edges
between vertices connected by a directed path of length two. -/
def twoHop (G : Digraph V) : Digraph V where
  Adj x z := G.Adj x z ∨ ∃ y, G.Adj x y ∧ G.Adj y z

/-- Adjacency characterization of `twoHop`. -/
theorem twoHop_adj_iff (G : Digraph V) (x z : V) :
    (twoHop G).Adj x z ↔ G.Adj x z ∨ ∃ y, G.Adj x y ∧ G.Adj y z := by
  rfl

/-- Edge-preservation rule (`main.tex:382`, `389`): `G` is a subgraph of `twoHop G`. -/
theorem le_twoHop (G : Digraph V) : G ≤ twoHop G := by
  intro _ _ h
  exact Or.inl h

/-- Monotonicity of `twoHop` with respect to the subgraph order. -/
@[gcongr]
theorem twoHop_mono {G H : Digraph V} (h : G ≤ H) : twoHop G ≤ twoHop H := by
  intro x z hxz
  rcases hxz with hxz | ⟨y, hxy, hyz⟩
  · exact Or.inl (h hxz)
  · exact Or.inr ⟨y, h hxy, h hyz⟩

/-- Exact step-count characterization of `twoHop` using `Relation.RelatesInSteps`. -/
theorem twoHop_adj_iff_relatesInSteps (G : Digraph V) (x z : V) :
    (twoHop G).Adj x z ↔
      Relation.RelatesInSteps G.Adj x z 1 ∨ Relation.RelatesInSteps G.Adj x z 2 := by
  constructor
  · rintro (h | ⟨y, hxy, hyz⟩)
    · exact Or.inl (.single h)
    · exact Or.inr (.tail _ _ _ 1 (.single hxy) hyz)
  · rintro (h | h)
    · rw [Relation.RelatesInSteps.succ_iff] at h
      rcases h with ⟨y, hy, hyz⟩
      rw [Relation.RelatesInSteps.zero_iff] at hy
      exact Or.inl (hy ▸ hyz)
    · rw [Relation.RelatesInSteps.succ_iff] at h
      rcases h with ⟨y, hxy, hyz⟩
      rw [Relation.RelatesInSteps.succ_iff] at hxy
      rcases hxy with ⟨w, hxw, hwy⟩
      rw [Relation.RelatesInSteps.zero_iff] at hxw
      exact Or.inr ⟨y, hxw ▸ hwy, hyz⟩

/-- Every edge of `twoHop G` lies in the transitive closure of `G`. -/
theorem transGen_of_twoHop_adj {G : Digraph V} {x z : V} (h : (twoHop G).Adj x z) :
    Relation.TransGen G.Adj x z := by
  rcases h with hxz | ⟨y, hxy, hyz⟩
  · exact .single hxz
  · exact .tail (.single hxy) hyz

/-- The two-hop extension preserves the transitive closure (`main.tex:380-383`). -/
theorem transGen_twoHop_eq (G : Digraph V) :
    Relation.TransGen (twoHop G).Adj = Relation.TransGen G.Adj := by
  funext x z
  apply propext
  constructor
  · intro h
    induction h with
    | single hxy => exact transGen_of_twoHop_adj hxy
    | tail _ hyz ih => exact ih.trans (transGen_of_twoHop_adj hyz)
  · intro h
    induction h with
    | single hxy => exact .single (le_twoHop G hxy)
    | tail _ hyz ih => exact ih.tail (le_twoHop G hyz)

/-- The two-hop extension preserves reflexive-transitive reachability. -/
theorem reflTransGen_twoHop_eq (G : Digraph V) :
    Relation.ReflTransGen (twoHop G).Adj = Relation.ReflTransGen G.Adj := by
  funext x z
  apply propext
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hyz ih => exact ih.trans (transGen_of_twoHop_adj hyz).to_reflTransGen
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hyz ih => exact ih.tail (le_twoHop G hyz)

/-- The two-hop extension fixes `G` if and only if `G.Adj` is already transitive. -/
theorem twoHop_eq_self_iff (G : Digraph V) : twoHop G = G ↔ IsTrans V G.Adj := by
  constructor
  · intro h
    refine ⟨fun x y z hxy hyz => ?_⟩
    have h2 : (twoHop G).Adj x z := Or.inr ⟨y, hxy, hyz⟩
    rwa [h] at h2
  · intro h
    ext x z
    constructor
    · rintro (hxz | ⟨y, hxy, hyz⟩)
      · exact hxz
      · exact h.trans x y z hxy hyz
    · exact Or.inl

end TwoHop

section MessagePassing

variable {V : Type*}

/-- One synchronous message-passing step (`main.tex:401-404`): a vertex `y` holds the message at
the next round iff it receives it along an incoming edge from a currently active vertex, or it
already holds the message and has no outgoing edges (`Relation.Normal G.Adj y`). -/
def msgStep (G : Digraph V) : Set V →o Set V where
  toFun M := {y | (∃ x ∈ M, G.Adj x y) ∨ (y ∈ M ∧ Relation.Normal G.Adj y)}
  monotone' _ _ hM _ hy := by
    rcases hy with ⟨x, hx, hxy⟩ | ⟨hy, hnorm⟩
    · exact Or.inl ⟨x, hM hx, hxy⟩
    · exact Or.inr ⟨hM hy, hnorm⟩

/-- Membership characterization for one step of `msgStep`. -/
theorem mem_msgStep_iff (G : Digraph V) (M : Set V) (y : V) :
    y ∈ msgStep G M ↔ (∃ x ∈ M, G.Adj x y) ∨ (y ∈ M ∧ Relation.Normal G.Adj y) := by
  rfl

/-- State of the message relation `M` after `k` synchronous steps starting from `M₀`
(`main.tex:398-405`). -/
def msgState (G : Digraph V) (M₀ : Set V) (k : ℕ) : Set V :=
  ((msgStep G)^[k]) M₀

/-- Initial message state equals `M₀` (`main.tex:400`). -/
@[simp]
theorem msgState_zero (G : Digraph V) (M₀ : Set V) : msgState G M₀ 0 = M₀ := by
  rfl

/-- Step recurrence for `msgState`. -/
@[simp]
theorem msgState_succ (G : Digraph V) (M₀ : Set V) (k : ℕ) :
    msgState G M₀ (k + 1) = msgStep G (msgState G M₀ k) := by
  exact Function.iterate_succ_apply' (msgStep G) k M₀

/-- Monotonicity of `msgState` in the initial message set. -/
@[gcongr]
theorem msgState_mono {G : Digraph V} {M₁ M₂ : Set V} (hM : M₁ ⊆ M₂) (k : ℕ) :
    msgState G M₁ k ⊆ msgState G M₂ k := by
  exact (msgStep G).monotone.iterate k hM

/-- Exact `k`-step characterization of Logica message passing (§3.1, `main.tex:397-411`): a vertex
`y` holds the message after `k` steps iff it is reachable from `M₀` in exactly `k` steps, or it is
a sink (`Relation.Normal G.Adj y`) reachable from `M₀` in at most `k` steps. -/
theorem mem_msgState_iff (G : Digraph V) (M₀ : Set V) (k : ℕ) (y : V) :
    y ∈ msgState G M₀ k ↔
      (∃ s ∈ M₀, Relation.RelatesInSteps G.Adj s y k) ∨
        (Relation.Normal G.Adj y ∧ ∃ s ∈ M₀, Relation.RelatesWithinSteps G.Adj s y k) := by
  induction k generalizing y with
  | zero =>
    simp only [msgState_zero, Relation.RelatesInSteps.zero_iff,
      Relation.RelatesWithinSteps.zero_iff]
    constructor
    · intro hy
      exact Or.inl ⟨y, hy, rfl⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨_, s, hs, rfl⟩) <;> exact hs
  | succ k ih =>
    rw [msgState_succ, mem_msgStep_iff]
    constructor
    · rintro (⟨x, hx, hxy⟩ | ⟨hy, hnorm⟩)
      · rw [ih] at hx
        rcases hx with ⟨s, hs, hstep⟩ | ⟨hnorm_x, _⟩
        · exact Or.inl ⟨s, hs, .tail s x y k hstep hxy⟩
        · exact False.elim (hnorm_x ⟨y, hxy⟩)
      · rw [ih] at hy
        rcases hy with ⟨s, hs, hstep⟩ | ⟨_, s, hs, hwithin⟩
        · exact Or.inr ⟨hnorm, s, hs, ⟨k, Nat.le_succ k, hstep⟩⟩
        · exact Or.inr
            ⟨hnorm, s, hs, Relation.RelatesWithinSteps.mono (Nat.le_succ k) hwithin⟩
    · rintro (⟨s, hs, hstep⟩ | ⟨hnorm, s, hs, m, hm, hstep⟩)
      · rw [Relation.RelatesInSteps.succ_iff] at hstep
        rcases hstep with ⟨x, hkx, hxy⟩
        exact Or.inl ⟨x, (ih x).2 (Or.inl ⟨s, hs, hkx⟩), hxy⟩
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · rw [Relation.RelatesInSteps.succ_iff] at hstep
          rcases hstep with ⟨x, hkx, hxy⟩
          exact Or.inl ⟨x, (ih x).2 (Or.inl ⟨s, hs, hkx⟩), hxy⟩
        · exact Or.inr
            ⟨(ih y).2 (Or.inr ⟨hnorm, s, hs, m, Nat.lt_succ_iff.mp hlt, hstep⟩), hnorm⟩

/-- Soundness of message passing: every active vertex at round `k` is reachable from `M₀`. -/
theorem msgState_subset_reachable (G : Digraph V) (M₀ : Set V) (k : ℕ) :
    msgState G M₀ k ⊆ {y | ∃ s ∈ M₀, Relation.ReflTransGen G.Adj s y} := by
  intro y hy
  rw [mem_msgState_iff] at hy
  rcases hy with ⟨s, hs, hstep⟩ | ⟨_, s, hs, _, _, hstep⟩
  · exact ⟨s, hs, hstep.reflTransGen⟩
  · exact ⟨s, hs, hstep.reflTransGen⟩

/-- Sink retention (`main.tex:404`, `411`): once a sink receives the message, it keeps it at all
subsequent rounds. -/
theorem mem_msgState_of_normal_le {G : Digraph V} {M₀ : Set V} {k m : ℕ} {y : V}
    (hkm : k ≤ m) (hnorm : Relation.Normal G.Adj y) (hy : y ∈ msgState G M₀ k) :
    y ∈ msgState G M₀ m := by
  rw [mem_msgState_iff] at hy ⊢
  rcases hy with ⟨s, hs, hstep⟩ | ⟨_, s, hs, hwithin⟩
  · exact Or.inr ⟨hnorm, s, hs, k, hkm, hstep⟩
  · exact Or.inr ⟨hnorm, s, hs, Relation.RelatesWithinSteps.mono hkm hwithin⟩

/-- Conservation of message existence: if `M₀` is nonempty, then at least one vertex holds the
message at every step `k`. -/
theorem msgState_nonempty (G : Digraph V) {M₀ : Set V} (hM₀ : M₀.Nonempty) (k : ℕ) :
    (msgState G M₀ k).Nonempty := by
  induction k with
  | zero => exact hM₀
  | succ k ih =>
    rcases ih with ⟨x, hx⟩
    by_cases hred : ∃ y, G.Adj x y
    · rcases hred with ⟨y, hxy⟩
      exact ⟨y, by rw [msgState_succ, mem_msgStep_iff]; exact Or.inl ⟨x, hx, hxy⟩⟩
    · exact ⟨x, by rw [msgState_succ, mem_msgStep_iff]; exact Or.inr ⟨hx, hred⟩⟩

private theorem not_relatesInSteps_of_acyclic_ge_card [Fintype V] {G : Digraph V}
    (hacyc : Relation.Acyclic G.Adj) {k : ℕ} (hk : Fintype.card V ≤ k) (s y : V) :
    ¬ Relation.RelatesInSteps G.Adj s y k := by
  intro hstep
  obtain ⟨f, hflt, hmono⟩ := Relation.Acyclic.exists_rank hacyc Finset.univ
    (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hle : f s + k ≤ f y := by
    clear hk hflt
    induction hstep with
    | refl => omega
    | tail b c n _ hbc ih =>
      have hlt := hmono b c hbc
      omega
  have hfy : f y < Fintype.card V := by
    simpa only [Finset.card_univ] using hflt y (Finset.mem_univ y)
  omega

/-- Finite DAG convergence of message passing (§3.1): on a finite acyclic graph, after at least
`Fintype.card V` rounds, `msgState G M₀ k` equals the exact set of reachable sink vertices. -/
theorem msgState_eq_reachable_sinks_of_acyclic [Fintype V] {G : Digraph V}
    (hacyc : Relation.Acyclic G.Adj) (M₀ : Set V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    msgState G M₀ k =
      {y | Relation.Normal G.Adj y ∧ ∃ s ∈ M₀, Relation.ReflTransGen G.Adj s y} := by
  ext y
  rw [mem_msgState_iff]
  constructor
  · rintro (⟨s, _, hstep⟩ | ⟨hnorm, s, hs, _, _, hstep⟩)
    · exact False.elim (not_relatesInSteps_of_acyclic_ge_card hacyc hk s y hstep)
    · exact ⟨hnorm, s, hs, hstep.reflTransGen⟩
  · rintro ⟨hnorm, s, hs, hreach⟩
    obtain ⟨n, hstep, hlt⟩ := hreach.relatesInSteps_lt_encard
    have hcard : ({x | Relation.ReflTransGen G.Adj s x} : Set V).encard ≤ Fintype.card V := by
      calc ({x | Relation.ReflTransGen G.Adj s x} : Set V).encard
          ≤ (Set.univ : Set V).encard := Set.encard_le_encard (Set.subset_univ _)
        _ = Fintype.card V := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    have hn_lt : (n : ℕ∞) < (Fintype.card V : ℕ∞) := lt_of_lt_of_le hlt hcard
    have hn : n ≤ k := le_trans (le_of_lt (Nat.cast_lt.mp hn_lt)) hk
    exact Or.inr ⟨hnorm, s, hs, n, hn, hstep⟩

/-- On a finite acyclic graph, the converged message state at `k = Fintype.card V` is a fixed point
of `msgStep G`. -/
theorem isFixedPt_msgStep_of_acyclic [Fintype V] {G : Digraph V}
    (hacyc : Relation.Acyclic G.Adj) (M₀ : Set V) :
    Function.IsFixedPt (msgStep G) (msgState G M₀ (Fintype.card V)) := by
  change msgStep G (msgState G M₀ (Fintype.card V)) = msgState G M₀ (Fintype.card V)
  rw [← msgState_succ, msgState_eq_reachable_sinks_of_acyclic hacyc M₀ (Nat.le_succ _),
    msgState_eq_reachable_sinks_of_acyclic hacyc M₀ le_rfl]

end MessagePassing

section GraphDistances

variable {V : Type*}

/-- Shortest directed hop distance in `ℕ∞` from `start` to `y` in `G` (`⊤` if unreachable). -/
noncomputable def digraphDist (G : Digraph V) (start y : V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Relation.RelatesInSteps G.Adj start y n), (n : ℕ∞)

/-- Monotone `Min=` distance-relaxation operator from §3.2 (`main.tex:421-425`):
`D(Start()) Min= 0` and `D(y) Min= D(x) + 1 :- E(x, y)`. -/
noncomputable def distStep (G : Digraph V) (start : V) : (V → ℕ∞) →o (V → ℕ∞) where
  toFun d y := (⨅ (_ : y = start), (0 : ℕ∞)) ⊓ ⨅ (x : V) (_ : G.Adj x y), (d x + 1)
  monotone' d₁ d₂ hd y := by
    refine inf_le_inf_left _ ?_
    refine le_iInf fun x => le_iInf fun hxy => ?_
    exact (iInf₂_le x hxy).trans (add_le_add_left (hd x) 1)

/-- Pointwise evaluation formula for `distStep`. -/
theorem distStep_apply [DecidableEq V] (G : Digraph V) (start : V) (d : V → ℕ∞) (y : V) :
    distStep G start d y =
      (if y = start then (0 : ℕ∞) else ⊤) ⊓ ⨅ (x : V) (_ : G.Adj x y), (d x + 1) := by
  change (⨅ (_ : y = start), (0 : ℕ∞)) ⊓ _ = _
  by_cases h : y = start <;> simp [h]

/-- Any `n`-step path from `start` to `y` upper-bounds `digraphDist G start y`. -/
theorem digraphDist_le_of_relatesInSteps {G : Digraph V} {start y : V} {n : ℕ}
    (h : Relation.RelatesInSteps G.Adj start y n) :
    digraphDist G start y ≤ (n : ℕ∞) := by
  exact iInf₂_le n h

/-- Distance from `start` to itself is `0` (`main.tex:422`). -/
@[simp]
theorem digraphDist_self (G : Digraph V) (start : V) : digraphDist G start start = 0 := by
  exact le_antisymm (digraphDist_le_of_relatesInSteps (.refl start)) zero_le

/-- Triangle inequality along any directed edge (`main.tex:424`). -/
theorem digraphDist_triangle {G : Digraph V} {start x y : V} (hxy : G.Adj x y) :
    digraphDist G start y ≤ digraphDist G start x + 1 := by
  unfold digraphDist
  rw [ENat.iInf_add]
  refine le_iInf fun n => ?_
  rw [ENat.iInf_add]
  refine le_iInf fun hstep => ?_
  exact iInf₂_le (n + 1) (.tail start x y n hstep hxy)

/-- `digraphDist G start y = ⊤` if and only if `y` is unreachable from `start`. -/
theorem digraphDist_eq_top_iff (G : Digraph V) (start y : V) :
    digraphDist G start y = ⊤ ↔ ¬ Relation.ReflTransGen G.Adj start y := by
  constructor
  · intro htop hreach
    obtain ⟨n, hstep⟩ := hreach.relatesInSteps
    have hle : (⊤ : ℕ∞) ≤ (n : ℕ∞) := htop ▸ digraphDist_le_of_relatesInSteps hstep
    exact (ENat.natCast_lt_top n).not_ge hle
  · intro hunreach
    unfold digraphDist
    rw [eq_top_iff]
    refine le_iInf fun n => le_iInf fun hstep => ?_
    exact False.elim (hunreach hstep.reflTransGen)

/-- Whenever `digraphDist G start y` equals a finite `n : ℕ`, a path of length `n` exists. -/
theorem exists_relatesInSteps_of_digraphDist_eq {G : Digraph V} {start y : V} {n : ℕ}
    (h : digraphDist G start y = (n : ℕ∞)) :
    Relation.RelatesInSteps G.Adj start y n := by
  by_contra hnot
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ digraphDist G start y := by
    refine le_iInf fun m => le_iInf fun hstep => ?_
    have hm_ge : (n : ℕ∞) ≤ (m : ℕ∞) := h ▸ digraphDist_le_of_relatesInSteps hstep
    have hm_nat : n ≤ m := Nat.cast_le.mp hm_ge
    have hne : m ≠ n := fun hmn => hnot (hmn ▸ hstep)
    exact Nat.cast_le.mpr (by omega)
  rw [h] at hle
  have : n + 1 ≤ n := Nat.cast_le.mp hle
  omega

/-- Every post-fixpoint `d ≤ distStep G start d` is bounded above by `digraphDist`. -/
theorem le_digraphDist_of_le_distStep {G : Digraph V} {start : V} {d : V → ℕ∞}
    (hd : d ≤ distStep G start d) :
    d ≤ digraphDist G start := by
  classical
  intro y
  refine le_iInf fun n => le_iInf fun hstep => ?_
  induction hstep with
  | refl =>
    have h0 := hd start
    rw [distStep_apply] at h0
    simpa only [↓reduceIte, Nat.cast_zero] using h0.trans inf_le_left
  | tail x z m _ hxz ih =>
    have hz := hd z
    rw [distStep_apply] at hz
    have hle : d z ≤ d x + 1 := hz.trans (inf_le_right.trans (iInf₂_le x hxz))
    exact hle.trans (add_le_add_left ih 1)

/-- `digraphDist G start` is a fixed point of `distStep G start` (§3.2, `main.tex:421-425`). -/
theorem isFixedPt_distStep_digraphDist (G : Digraph V) (start : V) :
    Function.IsFixedPt (distStep G start) (digraphDist G start) := by
  classical
  funext y
  apply le_antisymm
  · refine le_iInf fun n => le_iInf fun hstep => ?_
    cases hstep with
    | refl =>
      rw [distStep_apply]
      simpa only [↓reduceIte, Nat.cast_zero] using
        (inf_le_left : _ ≤ (if start = start then (0 : ℕ∞) else ⊤))
    | tail x _ m hxm hxy =>
      rw [distStep_apply]
      exact inf_le_right.trans
        ((iInf₂_le x hxy).trans (add_le_add_left (digraphDist_le_of_relatesInSteps hxm) 1))
  · rw [distStep_apply]
    refine le_inf ?_ (le_iInf fun x => le_iInf fun hxy => digraphDist_triangle hxy)
    split_ifs with h
    · subst h; simp
    · exact le_top

/-- Exact uniqueness of fixed points (§3.2, `main.tex:421-425`): on ANY directed graph (finite or
infinite, possibly cyclic), `digraphDist G start` is the unique fixed point of `distStep G start`.
-/
theorem isFixedPt_distStep_iff (G : Digraph V) (start : V) (d : V → ℕ∞) :
    Function.IsFixedPt (distStep G start) d ↔ d = digraphDist G start := by
  classical
  constructor
  · intro hfix
    have hle : d ≤ digraphDist G start :=
      le_digraphDist_of_le_distStep (le_of_eq hfix.symm)
    apply le_antisymm hle
    by_contra hnot
    have hex : ∃ m : ℕ, ∃ y : V, d y = (m : ℕ∞) ∧ (m : ℕ∞) < digraphDist G start y := by
      have hne : ¬ ∀ y, digraphDist G start y ≤ d y := hnot
      push Not at hne
      rcases hne with ⟨y, hy⟩
      have hne_top : d y ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hy le_top)
      refine ⟨(d y).toNat, y, (ENat.natCast_toNat hne_top).symm, ?_⟩
      rwa [ENat.natCast_toNat hne_top]
    obtain ⟨y, hdy, hlt⟩ := Nat.find_spec hex
    have hm₀_min : ∀ m < Nat.find hex, ∀ x : V, d x = (m : ℕ∞) → digraphDist G start x ≤ d x := by
      intro m hm x hdx
      by_contra hgt
      push Not at hgt
      exact Nat.find_min hex hm ⟨x, hdx, hdx ▸ hgt⟩
    set m₀ : ℕ := Nat.find hex
    have hy_eq : distStep G start d y = (m₀ : ℕ∞) := by
      rw [hfix, hdy]
    rw [distStep_apply] at hy_eq
    cases hm₀ : m₀ with
    | zero =>
      rw [hm₀] at hy_eq hlt
      by_cases hys : y = start
      · subst hys
        simp at hlt
      · simp only [hys, ↓reduceIte, top_inf_eq, Nat.cast_zero] at hy_eq
        have hone : (1 : ℕ∞) ≤ ⨅ (x : V) (_ : G.Adj x y), (d x + 1) :=
          le_iInf fun x => le_iInf fun _ => le_add_self
        rw [hy_eq] at hone
        have : (1 : ℕ) ≤ 0 := Nat.cast_le.mp hone
        omega
    | succ k =>
      rw [hm₀] at hy_eq hlt hdy hm₀_min
      have hys : y ≠ start := by
        intro hys
        have hzero : distStep G start d y ≤ 0 := by
          rw [distStep_apply, hys]
          simpa only [↓reduceIte] using
            (inf_le_left : _ ≤ (if start = start then (0 : ℕ∞) else ⊤))
        rw [hfix, hdy] at hzero
        have : k + 1 ≤ 0 := Nat.cast_le.mp hzero
        omega
      simp only [hys, ↓reduceIte, top_inf_eq] at hy_eq
      have hex_pred : ∃ x : V, G.Adj x y ∧ d x ≤ (k : ℕ∞) := by
        by_contra hno
        push Not at hno
        have hge : ((k + 2 : ℕ) : ℕ∞) ≤ ⨅ (x : V) (_ : G.Adj x y), (d x + 1) := by
          refine le_iInf fun x => le_iInf fun hxy => ?_
          have hkx : (k : ℕ∞) < d x := hno x hxy
          cases hdx : d x with
          | top => exact le_top
          | coe n =>
            rw [hdx] at hkx
            have hkn : k < n := Nat.cast_lt.mp hkx
            exact_mod_cast (by omega : k + 2 ≤ n + 1)
        rw [hy_eq] at hge
        have : k + 2 ≤ k + 1 := Nat.cast_le.mp hge
        omega
      rcases hex_pred with ⟨x, hxy, hdx_le⟩
      have hdx_ne_top : d x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hdx_le (ENat.natCast_lt_top k))
      have hdx_nat : (d x).toNat < k + 1 := by
        have hle_k : (d x).toNat ≤ k := by
          rw [← ENat.natCast_toNat hdx_ne_top] at hdx_le
          exact Nat.cast_le.mp hdx_le
        omega
      have hdist_x : digraphDist G start x ≤ d x :=
        hm₀_min (d x).toNat hdx_nat x (ENat.natCast_toNat hdx_ne_top).symm
      have hdist_y : digraphDist G start y ≤ ((k + 1 : ℕ) : ℕ∞) := by
        calc digraphDist G start y
            ≤ digraphDist G start x + 1 := digraphDist_triangle hxy
          _ ≤ d x + 1 := add_le_add_left hdist_x 1
          _ ≤ (k : ℕ∞) + 1 := add_le_add_left hdx_le 1
          _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast
      exact (not_le_of_gt hlt) hdist_y
  · rintro rfl
    exact isFixedPt_distStep_digraphDist G start

/-- The greatest fixed point of `distStep G start` equals `digraphDist G start`. -/
theorem gfp_distStep_eq_digraphDist (G : Digraph V) (start : V) :
    (distStep G start).gfp = digraphDist G start :=
  (isFixedPt_distStep_iff G start _).mp (distStep G start).isFixedPt_gfp

/-- The least fixed point of `distStep G start` also equals `digraphDist G start`. -/
theorem lfp_distStep_eq_digraphDist (G : Digraph V) (start : V) :
    (distStep G start).lfp = digraphDist G start :=
  (isFixedPt_distStep_iff G start _).mp (distStep G start).isFixedPt_lfp

/-- Exact bounded-step formula for iterating `distStep G start` from `⊤` (`main.tex:421-425`):
after `k + 1` iterations, the value at `y` is the minimum hop distance over paths of length `≤ k`.
-/
theorem iterate_distStep_top_eq (G : Digraph V) (start : V) (k : ℕ) (y : V) :
    (((distStep G start)^[k + 1]) ⊤) y =
      ⨅ (n : ℕ) (_ : n ≤ k) (_ : Relation.RelatesInSteps G.Adj start y n), (n : ℕ∞) := by
  classical
  induction k generalizing y with
  | zero =>
    rw [Function.iterate_one, distStep_apply]
    have hinf_top : (⨅ (x : V) (_ : G.Adj x y), ((⊤ : V → ℕ∞) x + 1)) = ⊤ := by
      rw [eq_top_iff]
      refine le_iInf fun x => le_iInf fun _ => ?_
      change (⊤ : ℕ∞) ≤ ⊤ + 1
      simp
    rw [hinf_top, inf_top_eq]
    apply le_antisymm
    · refine le_iInf fun n => le_iInf fun hn => le_iInf fun hstep => ?_
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      rw [Relation.RelatesInSteps.zero_iff] at hstep
      subst hstep
      simp
    · split_ifs with h
      · subst h
        exact iInf_le_of_le 0 (iInf_le_of_le le_rfl
          (iInf_le_of_le (Relation.RelatesInSteps.refl _) (by simp)))
      · exact le_top
  | succ k ih =>
    rw [Function.iterate_succ_apply', distStep_apply]
    apply le_antisymm
    · refine le_iInf fun n => le_iInf fun hn => le_iInf fun hstep => ?_
      cases hstep with
      | refl =>
        simpa only [↓reduceIte, Nat.cast_zero] using
          (inf_le_left : _ ≤ (if start = start then (0 : ℕ∞) else ⊤))
      | tail x _ m hxm hxy =>
        have hmk : m ≤ k := Nat.le_of_succ_le_succ hn
        have hxle : (((distStep G start)^[k + 1]) ⊤) x ≤ (m : ℕ∞) := by
          rw [ih x]
          exact iInf_le_of_le m (iInf_le_of_le hmk (iInf_le_of_le hxm le_rfl))
        exact inf_le_right.trans ((iInf₂_le x hxy).trans (add_le_add_left hxle 1))
    · refine le_inf ?_ ?_
      · split_ifs with h
        · subst h
          exact iInf_le_of_le 0 (iInf_le_of_le (Nat.zero_le _)
            (iInf_le_of_le (Relation.RelatesInSteps.refl _) (by simp)))
        · exact le_top
      · refine le_iInf fun x => le_iInf fun hxy => ?_
        rw [ih x, ENat.iInf_add]
        refine le_iInf fun m => ?_
        rw [ENat.iInf_add]
        refine le_iInf fun hm => ?_
        rw [ENat.iInf_add]
        refine le_iInf fun hxm => ?_
        exact iInf_le_of_le (m + 1) (iInf_le_of_le (Nat.succ_le_succ hm)
          (iInf_le_of_le (Relation.RelatesInSteps.tail start x y m hxm hxy) (by norm_cast)))

/-- Finite convergence of Logica distance computation (§3.2): on a finite graph, `Fintype.card V`
iterations of `distStep G start` starting from `⊤` compute `digraphDist G start` exactly. -/
theorem iterate_card_distStep_top_eq_digraphDist [Fintype V] (G : Digraph V) (start : V) :
    ((distStep G start)^[Fintype.card V]) ⊤ = digraphDist G start := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨start⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hk]
  funext y
  rw [iterate_distStep_top_eq]
  apply le_antisymm
  · refine le_iInf fun n => le_iInf fun hstep => ?_
    obtain ⟨m, hm_step, hm_lt⟩ := hstep.reflTransGen.relatesInSteps_lt_encard
    have hcard : ({x | Relation.ReflTransGen G.Adj start x} : Set V).encard ≤ Fintype.card V := by
      calc ({x | Relation.ReflTransGen G.Adj start x} : Set V).encard
          ≤ (Set.univ : Set V).encard := Set.encard_le_encard (Set.subset_univ _)
        _ = Fintype.card V := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    have hm_lt_card : (m : ℕ∞) < (Fintype.card V : ℕ∞) := lt_of_lt_of_le hm_lt hcard
    have hmk : m ≤ k := by
      have hm_nat : m < Fintype.card V := Nat.cast_lt.mp hm_lt_card
      omega
    have hle_m : (⨅ (n : ℕ) (_ : n ≤ k) (_ : Relation.RelatesInSteps G.Adj start y n), (n : ℕ∞)) ≤
        (m : ℕ∞) := (iInf₂_le m hmk).trans (iInf_le _ hm_step)
    by_cases hmn : m ≤ n
    · exact hle_m.trans (Nat.cast_le.mpr hmn)
    · have hnk : n ≤ k := by omega
      exact (iInf₂_le n hnk).trans (iInf_le _ hstep)
  · refine le_iInf fun n => le_iInf fun _ => le_iInf fun hstep => ?_
    exact digraphDist_le_of_relatesInSteps hstep

end GraphDistances

section Witnesses

/-- Concrete 4-vertex DAG (`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`) witnessing non-vacuous message
passing, two-hop extension, and distance computation. -/
def diamondDag : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

private theorem diamondDag_acyclic : Relation.Acyclic diamondDag.Adj := by
  refine Relation.acyclic_of_rank (f := fun v : Fin 4 => v.val) ?_
  intro a b hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Non-degenerate witness for §3 Intro, §3.1, and §3.2 on the 4-vertex diamond DAG:
`twoHop` adds `(0, 3)`, message passing converges to the unique sink `{3}`, and `digraphDist`
assigns distance `2` from `0` to `3`. -/
theorem witness_basic_diamondDag :
    Relation.Acyclic diamondDag.Adj ∧
      (twoHop diamondDag).Adj 0 3 ∧
      msgState diamondDag {0} 4 = {3} ∧
      digraphDist diamondDag 0 3 = 2 := by
  refine ⟨diamondDag_acyclic, ?_, ?_, ?_⟩
  · exact Or.inr ⟨1, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · rw [msgState_eq_reachable_sinks_of_acyclic diamondDag_acyclic {0} (by decide)]
    ext y
    fin_cases y
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.zero_eta, Fin.isValue]
      constructor
      · rintro ⟨hnorm, _⟩
        exact False.elim (hnorm ⟨1, Or.inl ⟨rfl, rfl⟩⟩)
      · intro h; exact False.elim (by cases h)
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.mk_one, Fin.isValue]
      constructor
      · rintro ⟨hnorm, _⟩
        exact False.elim (hnorm ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
      · intro h; exact False.elim (by cases h)
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.reduceFinMk, Fin.isValue]
      constructor
      · rintro ⟨hnorm, _⟩
        exact False.elim (hnorm ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
      · intro h; exact False.elim (by cases h)
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.reduceFinMk, Fin.isValue, iff_true]
      refine ⟨?_, 0, rfl,
        .tail (.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      rintro ⟨z, hz⟩
      rcases hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · apply le_antisymm
    · exact digraphDist_le_of_relatesInSteps
        (.tail 0 1 3 1 (.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · refine le_iInf fun n => le_iInf fun hstep => ?_
      cases n with
      | zero =>
        rw [Relation.RelatesInSteps.zero_iff] at hstep
        exact absurd hstep (by decide)
      | succ m =>
        cases m with
        | zero =>
          rw [Relation.RelatesInSteps.succ_iff] at hstep
          rcases hstep with ⟨x, hx, hx3⟩
          rw [Relation.RelatesInSteps.zero_iff] at hx
          subst hx
          rcases hx3 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        | succ k =>
          exact_mod_cast (by omega : 2 ≤ k + 2)

end Witnesses

end Papers.arxiv_2503_00568
