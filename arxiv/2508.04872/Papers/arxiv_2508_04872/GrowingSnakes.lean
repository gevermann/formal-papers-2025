module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunny Atalig, Marek Chrobak, "A Refutation
   of Elmasry's $\tilde{O}(m \sqrt{n})$-Time Algorithm for Single-Source Shortest Paths",
   arXiv:2508.04872, https://arxiv.org/abs/2508.04872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04872.Defs
import Mathlib.Tactic.Linarith

/-!
# Counter-Example for the Growing Snakes Lemma and Unneutralized-Edge Structure

Formalization of Section 2 (`main.tex:582-624`) and the general unneutralized-edge observations of
Section 3 (`main.tex:647-670`) of Atalig and Chrobak (`arXiv:2508.04872`).

## Main definitions

* `Papers.arxiv_2508_04872.Lemma6Vertex`: the 14 vertices `a, b, c, d, e, f, g` and
  `a', b', c', d', e', f', g'` of the Figure 1 counterexample (`main.tex:588-624`).
* `Papers.arxiv_2508_04872.lemma6Graph`: the 14-vertex, 16-edge weighted DAG refuting the
  inductive step of Elmasry's Growing Snakes Lemma (Lemma 6).

## Main results

* `lemma6Graph_negPotential` and `lemma6Graph_elmasryPotential`: exact values of `η⁻` and `η` on
  all 14 vertices (including `η⁻(d) = -9`, `η(d) = -12`, `η(g') = -13`, `η(f') = -14`).
* `lemma6Graph_snake_length_eq_two` and `lemma6Graph_six_snakes_before`: before one iteration, all
  snakes of `lemma6Graph` have length `2` (precisely the 6 snakes of `main.tex:602-610`).
* `lemma6Graph_snake_e_f'_g'_after_step` and `growing_snakes_counterexample`: after one iteration
  of Elmasry's algorithm, `e → f' → g'` is a snake of length `2`, so the minimum snake length
  does not increase (`main.tex:612-623`).
* `unneutralized_edge_nbp_decomp`: any realizing nbp-walk `P : x ⇝ u` for an unneutralized
  negative edge `u → v` has negative weight and decomposes as `x ⇝ y → z ⇝ p → q ⇝ u` with
  `ℓ(y, z) < 0`, `ℓ(p, q) > 0`, zero-weight `x ⇝ y` and `q ⇝ u`, and nbp `z ⇝ p`
  (`main.tex:651-658`).
* `unneutralized_edge_zero_suffix`: sharp repair of `main.tex:659-660` — every edge on any
  non-negative suffix of `P` (in particular from the last negative edge onward, including `p → q`
  and `q ⇝ u`) attains zero reduced weight.
* `not_all_edges_zero_on_realizing_nbp`: counterexample witness showing that earlier edges of `P`
  (`c' → d` with reduced weight `3` and `d → e` with reduced weight `-3` on `lemma6Graph`) need
  not attain zero reduced weight (`main.tex:659-660`).
-/

public section

namespace Papers.arxiv_2508_04872

open TauCeti WeightedDigraph

/-- The 14 vertices of the Section 2 Growing Snakes counterexample (`main.tex:596-623`). -/
inductive Lemma6Vertex : Type
  | a | b | c | d | e | f | g
  | a' | b' | c' | d' | e' | f' | g'
  deriving DecidableEq

namespace Lemma6Vertex

/-- Enumeration of `Lemma6Vertex` into `Fin 14`. -/
def toFin : Lemma6Vertex → Fin 14
  | a => 0 | b => 1 | c => 2 | d => 3 | e => 4 | f => 5 | g => 6
  | a' => 7 | b' => 8 | c' => 9 | d' => 10 | e' => 11 | f' => 12 | g' => 13

/-- Inverse enumeration from `Fin 14` to `Lemma6Vertex`. -/
def ofFin : Fin 14 → Lemma6Vertex
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e
  | ⟨5, _⟩ => f | ⟨6, _⟩ => g | ⟨7, _⟩ => a' | ⟨8, _⟩ => b' | ⟨9, _⟩ => c'
  | ⟨10, _⟩ => d' | ⟨11, _⟩ => e' | ⟨12, _⟩ => f' | ⟨13, _⟩ => g'

instance : Fintype Lemma6Vertex :=
  Fintype.ofEquiv (Fin 14)
    { toFun := ofFin
      invFun := toFin
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }

/-- Layer index `0..6` of a vertex in `lemma6Graph`. -/
def layer : Lemma6Vertex → ℕ
  | a | a' => 0
  | b | b' => 1
  | c | c' => 2
  | d | d' => 3
  | e | e' => 4
  | f | f' => 5
  | g | g' => 6

end Lemma6Vertex

open Lemma6Vertex in
/-- Boolean adjacency predicate for the 14-vertex, 16-edge Section 2 counterexample graph
(`main.tex:588-624, 639-640`). -/
@[expose]
def lemma6AdjBool : Lemma6Vertex → Lemma6Vertex → Bool
  | a, b | a', b' => true
  | b, c | b', c' => true
  | c, d | c, d' | c', d | c', d' => true
  | d, e | d', e' => true
  | e, f | e, f' | e', f | e', f' => true
  | f, g | f', g' => true
  | _, _ => false

/-- Adjacency relation for the 14-vertex, 16-edge Section 2 counterexample graph
(`main.tex:588-624, 639-640`). -/
@[expose]
def lemma6Adj (u v : Lemma6Vertex) : Prop :=
  lemma6AdjBool u v = true

/-- Decidability of directed adjacency in the Section 2 counterexample graph. -/
local instance instDecidableRelLemma6Adj : DecidableRel lemma6Adj :=
  fun u v ↦ inferInstanceAs (Decidable (lemma6AdjBool u v = true))

open Lemma6Vertex in
/-- Edge weights for the Section 2 counterexample graph, uniquely determined by the path lengths,
potentials, snakes, and vertical-flip property (`main.tex:599-623, 639-640`). -/
@[expose]
def lemma6Weight : Lemma6Vertex → Lemma6Vertex → ℤ
  | a, b | a', b' => 0
  | b, c => -18
  | b', c' => -9
  | c, d => 6
  | c, d' => 3
  | c', d | c', d' => 0
  | d, e => -6
  | d', e' => -3
  | e, f => 2
  | e, f' => 1
  | e', f | e', f' => 0
  | f, g => -2
  | f', g' => -1
  | _, _ => 0

/-- The weighted DAG of Section 2 (`main.tex:588-624`), refuting Elmasry's Lemma 6. -/
@[expose]
def lemma6Graph : WeightedDigraph Lemma6Vertex where
  Adj := lemma6Adj
  weight := lemma6Weight

/-- Decidability of directed adjacency in `lemma6Graph`. -/
local instance instDecidableRelLemma6GraphAdj : DecidableRel lemma6Graph.Adj :=
  instDecidableRelLemma6Adj

theorem lemma6Graph_adj_iff (u v : Lemma6Vertex) :
    lemma6Graph.Adj u v ↔ lemma6Adj u v := Iff.rfl

theorem lemma6Graph_weight_eq (u v : Lemma6Vertex) :
    lemma6Graph.weight u v = lemma6Weight u v := rfl

/-- `lemma6Graph` is acyclic (layered by `Lemma6Vertex.layer`). -/
theorem lemma6Graph_isAcyclic : lemma6Graph.IsAcyclic :=
  IsAcyclic.of_rank Lemma6Vertex.layer (by decide)

/-- `lemma6Graph` has no negative cycles. -/
theorem lemma6Graph_noNegCycle : lemma6Graph.NoNegCycle :=
  NoNegCycle.of_isAcyclic lemma6Graph_isAcyclic

open Lemma6Vertex in
/-- Exact first-phase potential `η⁻` on `lemma6Graph`. -/
def lemma6NegPot : Lemma6Vertex → ℤ
  | a | a' | b | b' => 0
  | c => -18
  | c' | d | d' => -9
  | e => -15
  | e' | f | f' => -12
  | g => -14
  | g' => -13

open Lemma6Vertex in
/-- Exact Elmasry potential `η` on `lemma6Graph` (`main.tex:597-620`). -/
def lemma6ElmasryPot : Lemma6Vertex → ℤ
  | a | a' | b | b' => 0
  | c => -18
  | c' => -9
  | d => -12
  | d' => -15
  | e => -15
  | e' => -12
  | f => -13
  | f' => -14
  | g => -14
  | g' => -13

/-- Exact values of the first-phase potential `η⁻` on every vertex of `lemma6Graph`
(in particular `η⁻(d) = -9`, `main.tex:599-600`). -/
theorem lemma6Graph_negPotential (v : Lemma6Vertex) :
    lemma6Graph.negPotential v = lemma6NegPot v := by
  have hle : ∀ w, lemma6NegPot w ≤ lemma6Graph.negPotential w :=
    le_negPotential_of_edges lemma6Graph_noNegCycle lemma6NegPot
      (by decide) (by decide)
  have hge : ∀ w, lemma6Graph.negPotential w ≤ lemma6NegPot w := by
    have h0 : ∀ w, lemma6Graph.negPotential w ≤ 0 := negPotential_nonpos lemma6Graph_noNegCycle
    have hstep : ∀ u w, lemma6Adj u w → lemma6Weight u w ≤ 0 →
        lemma6Graph.negPotential w ≤ lemma6Graph.negPotential u + lemma6Weight u w :=
      fun u w h1 h2 ↦ negPotential_le_add_of_nonpos lemma6Graph_noNegCycle h1 h2
    have ha : lemma6Graph.negPotential .a ≤ 0 := h0 .a
    have ha' : lemma6Graph.negPotential .a' ≤ 0 := h0 .a'
    have hb : lemma6Graph.negPotential .b ≤ 0 := h0 .b
    have hb' : lemma6Graph.negPotential .b' ≤ 0 := h0 .b'
    have hc : lemma6Graph.negPotential .c ≤ -18 := by
      have h := hstep .b .c rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hc' : lemma6Graph.negPotential .c' ≤ -9 := by
      have h := hstep .b' .c' rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hd : lemma6Graph.negPotential .d ≤ -9 := by
      have h := hstep .c' .d rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hd' : lemma6Graph.negPotential .d' ≤ -9 := by
      have h := hstep .c' .d' rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have he : lemma6Graph.negPotential .e ≤ -15 := by
      have h := hstep .d .e rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have he' : lemma6Graph.negPotential .e' ≤ -12 := by
      have h := hstep .d' .e' rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hf : lemma6Graph.negPotential .f ≤ -12 := by
      have h := hstep .e' .f rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hf' : lemma6Graph.negPotential .f' ≤ -12 := by
      have h := hstep .e' .f' rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hg : lemma6Graph.negPotential .g ≤ -14 := by
      have h := hstep .f .g rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hg' : lemma6Graph.negPotential .g' ≤ -13 := by
      have h := hstep .f' .g' rfl (by decide); dsimp [lemma6Weight] at h; linarith
    intro w; cases w <;> assumption
  exact le_antisymm (hge v) (hle v)

/-- Exact values of Elmasry's potential `η` on every vertex of `lemma6Graph`
(including `η(d) = -12`, `η(g') = -13`, `η(f') = -14`, `main.tex:599-620`). -/
theorem lemma6Graph_elmasryPotential (v : Lemma6Vertex) :
    lemma6Graph.elmasryPotential v = lemma6ElmasryPot v := by
  have hle : ∀ w, lemma6ElmasryPot w ≤ lemma6Graph.elmasryPotential w :=
    le_elmasryPotential_of_edges lemma6Graph_noNegCycle lemma6ElmasryPot
      (fun w ↦ by rw [lemma6Graph_negPotential]; revert w; decide)
      (by decide)
  have hge : ∀ w, lemma6Graph.elmasryPotential w ≤ lemma6ElmasryPot w := by
    have hnp : ∀ w, lemma6Graph.elmasryPotential w ≤ lemma6NegPot w := fun w ↦ by
      rw [← lemma6Graph_negPotential]
      exact elmasryPotential_le_negPotential lemma6Graph_noNegCycle w
    have hstep : ∀ u w, lemma6Adj u w → 0 ≤ lemma6Weight u w →
        lemma6Graph.elmasryPotential w ≤ lemma6Graph.elmasryPotential u + lemma6Weight u w :=
      fun u w h1 h2 ↦ elmasryPotential_le_add_of_nonneg lemma6Graph_noNegCycle h1 h2
    have hc : lemma6Graph.elmasryPotential .c ≤ -18 := hnp .c
    have he : lemma6Graph.elmasryPotential .e ≤ -15 := hnp .e
    have hd : lemma6Graph.elmasryPotential .d ≤ -12 := by
      have h := hstep .c .d rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hd' : lemma6Graph.elmasryPotential .d' ≤ -15 := by
      have h := hstep .c .d' rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hf : lemma6Graph.elmasryPotential .f ≤ -13 := by
      have h := hstep .e .f rfl (by decide); dsimp [lemma6Weight] at h; linarith
    have hf' : lemma6Graph.elmasryPotential .f' ≤ -14 := by
      have h := hstep .e .f' rfl (by decide); dsimp [lemma6Weight] at h; linarith
    intro w
    cases w
    · exact hnp .a
    · exact hnp .b
    · exact hc
    · exact hd
    · exact he
    · exact hf
    · exact hnp .g
    · exact hnp .a'
    · exact hnp .b'
    · exact hnp .c'
    · exact hd'
    · exact hnp .e'
    · exact hf'
    · exact hnp .g'
  exact le_antisymm (hge v) (hle v)

/-- Closed-form reduced weights of `lemma6Graph.elmasryStep` on every pair of vertices. -/
theorem lemma6Graph_elmasryStep_weight (u v : Lemma6Vertex) :
    lemma6Graph.elmasryStep.weight u v =
      lemma6Weight u v + lemma6ElmasryPot u - lemma6ElmasryPot v := by
  rw [elmasryStep_weight, lemma6Graph_weight_eq, lemma6Graph_elmasryPotential,
    lemma6Graph_elmasryPotential]

/-- The 2-edge walk `u → w → v` in a weighted digraph `G`. -/
def twoEdgeWalk {V : Type*} (G : WeightedDigraph V) {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) : G.Walk u v :=
  ((ArrowWalk.nil u).cons (PLift.up h1)).cons (PLift.up h2)

theorem twoEdgeWalk_length {V : Type*} (G : WeightedDigraph V) {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) :
    (twoEdgeWalk G h1 h2).length = 2 := by
  simp [twoEdgeWalk, ArrowWalk.length, ArrowWalk.nil, ArrowWalk.cons]

theorem twoEdgeWalk_vertices {V : Type*} (G : WeightedDigraph V) {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) :
    (twoEdgeWalk G h1 h2).vertices = [u, w, v] := by
  simp [twoEdgeWalk]

/-- No two consecutive zero-weight edges precede a negative edge in `lemma6Graph`. -/
private theorem lemma6_no_two_zero_before_neg {y x w v : Lemma6Vertex}
    (h0 : lemma6Adj y x) (hwt0 : lemma6Weight y x = 0)
    (h1 : lemma6Adj x w) (hwt1 : lemma6Weight x w = 0)
    (h2 : lemma6Adj w v) (hneg : lemma6Weight w v < 0) : False := by
  have hw : ∀ v1 v2 : Lemma6Vertex, lemma6Adj v1 v2 → lemma6Weight v1 v2 < 0 →
      v1 = .b ∨ v1 = .b' ∨ v1 = .d ∨ v1 = .d' ∨ v1 = .f ∨ v1 = .f' := by decide
  have hx : ∀ v1 v2 : Lemma6Vertex, lemma6Adj v1 v2 → lemma6Weight v1 v2 = 0 →
      (v2 = .b ∨ v2 = .b' ∨ v2 = .d ∨ v2 = .d' ∨ v2 = .f ∨ v2 = .f') →
      v1 = .a ∨ v1 = .a' ∨ v1 = .c' ∨ v1 = .e' := by decide
  have hy : ∀ v1 v2 : Lemma6Vertex, lemma6Adj v1 v2 → lemma6Weight v1 v2 = 0 →
      (v2 = .a ∨ v2 = .a' ∨ v2 = .c' ∨ v2 = .e') → False := by decide
  exact hy y x h0 hwt0 (hx x w h1 hwt1 (hw w v h2 hneg))

/-- In `lemma6Graph`, every snake has length exactly `2` (`main.tex:602-610`). -/
theorem lemma6Graph_snake_length_eq_two {u v : Lemma6Vertex} {p : lemma6Graph.Walk u v}
    (hp : lemma6Graph.IsSnake p) : p.length = 2 := by
  rw [isSnake_iff_no_incoming_zero_of_isAcyclic lemma6Graph_isAcyclic, isSnakeCandidate_iff] at hp
  obtain ⟨⟨_, w, tail, e, rfl, htail, hneg⟩, hno⟩ := hp
  have he_adj : lemma6Adj w v := e.down
  have hneg' : lemma6Weight w v < 0 := hneg
  have htail_len : tail.length = 1 := by
    cases tail with
    | nil =>
      have hex : ∀ v1 v2 : Lemma6Vertex, lemma6Adj v1 v2 → lemma6Weight v1 v2 < 0 →
          ∃ v3 : Lemma6Vertex, lemma6Adj v3 v1 ∧ lemma6Weight v3 v1 = 0 := by decide
      obtain ⟨v3, hv1, hv2⟩ := hex u v he_adj hneg'
      exact absurd hv2 (hno v3 hv1)
    | @cons x _ tail' e1 =>
      have h1 : lemma6Adj x w := e1.down
      have hwt1 : lemma6Weight x w = 0 := ((isZeroWalk_cons_iff tail' e1).1 htail).2
      have htail'_zero : lemma6Graph.IsZeroWalk tail' := ((isZeroWalk_cons_iff tail' e1).1 htail).1
      cases tail' with
      | nil => rfl
      | @cons y _ tail'' e0 =>
        have h0 : lemma6Adj y x := e0.down
        have hwt0 : lemma6Weight y x = 0 := ((isZeroWalk_cons_iff tail'' e0).1 htail'_zero).2
        exact False.elim (lemma6_no_two_zero_before_neg h0 hwt0 h1 hwt1 he_adj hneg')
  have hlen : (tail.cons e).length = tail.length + 1 :=
    @Quiver.Path.length_cons Lemma6Vertex ⟨lemma6Graph.toDigraph.AdjHom⟩ _ _ _ tail e
  omega

/-- All 6 snakes before the iteration in `lemma6Graph` (`main.tex:602-610`):
`a → b → c`, `a' → b' → c'`, `c' → d → e`, `c' → d' → e'`, `e' → f → g`, `e' → f' → g'`. -/
theorem lemma6Graph_six_snakes_before :
    lemma6Graph.IsSnake (twoEdgeWalk lemma6Graph (u := .a) (w := .b) (v := .c) rfl rfl) ∧
    lemma6Graph.IsSnake (twoEdgeWalk lemma6Graph (u := .a') (w := .b') (v := .c') rfl rfl) ∧
    lemma6Graph.IsSnake (twoEdgeWalk lemma6Graph (u := .c') (w := .d) (v := .e) rfl rfl) ∧
    lemma6Graph.IsSnake (twoEdgeWalk lemma6Graph (u := .c') (w := .d') (v := .e') rfl rfl) ∧
    lemma6Graph.IsSnake (twoEdgeWalk lemma6Graph (u := .e') (w := .f) (v := .g) rfl rfl) ∧
    lemma6Graph.IsSnake (twoEdgeWalk lemma6Graph (u := .e') (w := .f') (v := .g') rfl rfl) := by
  have mk_snake : ∀ (u w v : Lemma6Vertex) (h1 : lemma6Graph.Adj u w) (h2 : lemma6Graph.Adj w v),
      u ≠ w → u ≠ v → w ≠ v →
      lemma6Graph.weight u w = 0 → lemma6Graph.weight w v < 0 →
      (∀ u' : Lemma6Vertex, lemma6Graph.Adj u' u → lemma6Graph.weight u' u ≠ 0) →
      lemma6Graph.IsSnake (twoEdgeWalk lemma6Graph h1 h2) := by
    intro u w v h1 h2 huw huv hwv hw1 hw2 hno
    rw [isSnake_iff_no_incoming_zero_of_isAcyclic lemma6Graph_isAcyclic, isSnakeCandidate_iff]
    refine ⟨⟨?_, w, (ArrowWalk.nil u).cons (PLift.up h1), PLift.up h2, rfl, ?_, hw2⟩, hno⟩
    · rw [ArrowWalk.isPath_def, twoEdgeWalk_vertices]
      simp [huw, huv, hwv]
    · rw [isZeroWalk_cons_iff]
      exact ⟨isZeroWalk_nil lemma6Graph u, hw1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mk_snake .a .b .c rfl rfl (by decide) (by decide) (by decide)
      rfl (by decide) (by decide)
  · exact mk_snake .a' .b' .c' rfl rfl (by decide) (by decide) (by decide)
      rfl (by decide) (by decide)
  · exact mk_snake .c' .d .e rfl rfl (by decide) (by decide) (by decide)
      rfl (by decide) (by decide)
  · exact mk_snake .c' .d' .e' rfl rfl (by decide) (by decide) (by decide)
      rfl (by decide) (by decide)
  · exact mk_snake .e' .f .g rfl rfl (by decide) (by decide) (by decide)
      rfl (by decide) (by decide)
  · exact mk_snake .e' .f' .g' rfl rfl (by decide) (by decide) (by decide)
      rfl (by decide) (by decide)

/-- Every snake of `lemma6Graph` is one of the 6 snakes listed in `main.tex:602-610`. -/
theorem lemma6Graph_snake_vertices_mem {u v : Lemma6Vertex} {p : lemma6Graph.Walk u v}
    (hp : lemma6Graph.IsSnake p) :
    p.vertices ∈ [[.a, .b, .c], [.a', .b', .c'], [.c', .d, .e], [.c', .d', .e'],
      [.e', .f, .g], [.e', .f', .g']] := by
  have hlen : p.length = 2 := lemma6Graph_snake_length_eq_two hp
  rw [isSnake_iff_no_incoming_zero_of_isAcyclic lemma6Graph_isAcyclic, isSnakeCandidate_iff] at hp
  obtain ⟨⟨_, w, tail, e, rfl, htail, hneg⟩, _⟩ := hp
  have htl : tail.length = 1 := by
    have : (tail.cons e).length = tail.length + 1 :=
      @Quiver.Path.length_cons Lemma6Vertex ⟨lemma6Graph.toDigraph.AdjHom⟩ _ _ _ tail e
    omega
  cases tail with
  | nil => simp [ArrowWalk.length] at htl
  | @cons x _ tail' e1 =>
    cases tail' with
    | cons _ _ =>
      simp [ArrowWalk.length] at htl
    | nil =>
      have h1 : lemma6Adj u w := e1.down
      have h2 : lemma6Adj w v := e.down
      have hw1 : lemma6Weight u w = 0 := ((isZeroWalk_cons_iff (ArrowWalk.nil u) e1).1 htail).2
      have hw2 : lemma6Weight w v < 0 := hneg
      have hv : (((ArrowWalk.nil u).cons e1).cons e).vertices = [u, w, v] := by simp
      rw [hv]
      have hclass : ∀ v1 v2 v3 : Lemma6Vertex, lemma6Adj v1 v2 → lemma6Weight v1 v2 = 0 →
          lemma6Adj v2 v3 → lemma6Weight v2 v3 < 0 →
          [v1, v2, v3] ∈ ([[.a, .b, .c], [.a', .b', .c'], [.c', .d, .e], [.c', .d', .e'],
            [.e', .f, .g], [.e', .f', .g']] : List (List Lemma6Vertex)) := by
        intro v1 v2 v3 h1' hw1' h2' hw2'
        have hbc : ∀ x y : Lemma6Vertex, lemma6Adj x y → lemma6Weight x y < 0 →
            (x = .b ∧ y = .c) ∨ (x = .b' ∧ y = .c') ∨ (x = .d ∧ y = .e) ∨
            (x = .d' ∧ y = .e') ∨ (x = .f ∧ y = .g) ∨ (x = .f' ∧ y = .g') := by decide
        have hab : ∀ x y : Lemma6Vertex, lemma6Adj x y → lemma6Weight x y = 0 →
            (x = .a ∧ y = .b) ∨ (x = .a' ∧ y = .b') ∨ (x = .c' ∧ y = .d) ∨
            (x = .c' ∧ y = .d') ∨ (x = .e' ∧ y = .f) ∨ (x = .e' ∧ y = .f') := by decide
        rcases hbc v2 v3 h2' hw2' with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hab v1 _ h1' hw1' with
          ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        simp_all
      exact hclass u w v h1 hw1 h2 hw2

/-- After one iteration of Elmasry's algorithm on `lemma6Graph`, the path `e → f' → g'` is still
a snake of length `2` (`main.tex:612-623`). -/
theorem lemma6Graph_snake_e_f'_g'_after_step :
    let p : lemma6Graph.elmasryStep.Walk .e .g' :=
      twoEdgeWalk lemma6Graph.elmasryStep (u := .e) (w := .f') (v := .g') rfl rfl
    lemma6Graph.elmasryStep.IsSnake p ∧ p.length = 2 := by
  intro p
  have hacyc : lemma6Graph.elmasryStep.IsAcyclic := lemma6Graph_isAcyclic.elmasryStep
  refine ⟨?_, twoEdgeWalk_length _ _ _⟩
  rw [isSnake_iff_no_incoming_zero_of_isAcyclic hacyc, isSnakeCandidate_iff]
  refine ⟨⟨?_, .f', (ArrowWalk.nil Lemma6Vertex.e).cons
    (PLift.up (rfl : lemma6Graph.elmasryStep.Adj .e .f')),
    PLift.up (rfl : lemma6Graph.elmasryStep.Adj .f' .g'), rfl, ?_, ?_⟩, ?_⟩
  · rw [ArrowWalk.isPath_def]
    simp [p, twoEdgeWalk]
  · rw [isZeroWalk_cons_iff]
    refine ⟨isZeroWalk_nil lemma6Graph.elmasryStep .e, ?_⟩
    rw [lemma6Graph_elmasryStep_weight]
    decide
  · rw [lemma6Graph_elmasryStep_weight]
    decide
  · intro u' hu'
    have hu'' : lemma6Adj u' .e := hu'
    clear hu'
    rw [lemma6Graph_elmasryStep_weight]
    revert u' hu''
    decide

/-- **Section 2 Counterexample to the Growing Snakes Lemma** (`main.tex:582-624`):
`lemma6Graph` is a finite acyclic weighted digraph in which every snake has length `2`, yet after
one iteration of Elmasry's algorithm (`lemma6Graph.elmasryStep`) there remains a snake of length
`2` (namely `e → f' → g'`). Hence the minimum snake length does not strictly increase. -/
theorem growing_snakes_counterexample :
    lemma6Graph.IsAcyclic ∧
    (∀ ⦃u v : Lemma6Vertex⦄ (p : lemma6Graph.Walk u v), lemma6Graph.IsSnake p → p.length = 2) ∧
    (∃ (u v : Lemma6Vertex) (p : lemma6Graph.elmasryStep.Walk u v),
      lemma6Graph.elmasryStep.IsSnake p ∧ p.length = 2) :=
  ⟨lemma6Graph_isAcyclic, fun _ _ _ hp ↦ lemma6Graph_snake_length_eq_two hp,
    .e, .g', twoEdgeWalk lemma6Graph.elmasryStep (u := .e) (w := .f') (v := .g') rfl rfl,
    lemma6Graph_snake_e_f'_g'_after_step⟩

/-- Explicit realizing nbp-path `a' → b' → c' → d' → e' → f' → g'` of weight `-13 = η(g')`
(`main.tex:616-617`). -/
def lemma6PathToG' : lemma6Graph.Walk .a' .g' :=
  let p1 : lemma6Graph.Walk .a' .b' := (ArrowWalk.nil Lemma6Vertex.a').cons (PLift.up rfl)
  let p2 : lemma6Graph.Walk .a' .c' := p1.cons (PLift.up rfl)
  let p3 : lemma6Graph.Walk .a' .d' := p2.cons (PLift.up rfl)
  let p4 : lemma6Graph.Walk .a' .e' := p3.cons (PLift.up rfl)
  let p5 : lemma6Graph.Walk .a' .f' := p4.cons (PLift.up rfl)
  p5.cons (PLift.up rfl)

/-- Explicit realizing nbp-path `a' → b' → c' → d → e → f'` of weight `-14 = η(f')`
(`main.tex:618-619`). -/
def lemma6PathToF' : lemma6Graph.Walk .a' .f' :=
  let p1 : lemma6Graph.Walk .a' .b' := (ArrowWalk.nil Lemma6Vertex.a').cons (PLift.up rfl)
  let p2 : lemma6Graph.Walk .a' .c' := p1.cons (PLift.up rfl)
  let p3 : lemma6Graph.Walk .a' .d := p2.cons (PLift.up rfl)
  let p4 : lemma6Graph.Walk .a' .e := p3.cons (PLift.up rfl)
  p4.cons (PLift.up rfl)

theorem lemma6PathToG'_spec :
    lemma6Graph.IsNbp lemma6PathToG' ∧
    lemma6Graph.walkWeight lemma6PathToG' = -13 ∧
    lemma6Graph.walkWeight lemma6PathToG' = lemma6Graph.elmasryPotential .g' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isNbp_iff]
    simp only [lemma6PathToG', walkWeights_cons, walkWeights_nil, lemma6Graph_weight_eq,
      lemma6Weight]
    decide
  · simp [lemma6PathToG', lemma6Graph_weight_eq, lemma6Weight]
  · rw [lemma6Graph_elmasryPotential]
    simp [lemma6PathToG', lemma6Graph_weight_eq, lemma6Weight, lemma6ElmasryPot]

theorem lemma6PathToF'_spec :
    lemma6Graph.IsNbp lemma6PathToF' ∧
    lemma6Graph.walkWeight lemma6PathToF' = -14 ∧
    lemma6Graph.walkWeight lemma6PathToF' = lemma6Graph.elmasryPotential .f' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isNbp_iff]
    simp only [lemma6PathToF', walkWeights_cons, walkWeights_nil, lemma6Graph_weight_eq,
      lemma6Weight]
    decide
  · simp [lemma6PathToF', lemma6Graph_weight_eq, lemma6Weight]
  · rw [lemma6Graph_elmasryPotential]
    simp [lemma6PathToF', lemma6Graph_weight_eq, lemma6Weight, lemma6ElmasryPot]

/-! ### Section 3 General Observations on Unneutralized Negative Edges (`main.tex:647-670`) -/

section UnneutralizedStructure

variable {V : Type*}

/-- Split a walk containing at least one negative edge at its **first** negative edge. -/
private theorem exists_first_neg_split {G : WeightedDigraph V} {x u : V} (p : G.Walk x u)
    (hneg : ∃ w ∈ G.walkWeights p, w < 0) :
    ∃ (y z : V) (p₁ : G.Walk x y) (e : G.toDigraph.AdjHom y z) (p₂ : G.Walk z u),
      p = p₁.comp (((ArrowWalk.nil y).cons e).comp p₂) ∧
      G.IsNonNegWalk p₁ ∧ G.weight y z < 0 := by
  induction p using Walk.induction with
  | nil => simp at hneg
  | @cons a b p e ih =>
    by_cases hpre : ∃ w ∈ G.walkWeights p, w < 0
    · obtain ⟨y, z, p₁, e₁, p₂, rfl, h1, hlt⟩ := ih hpre
      refine ⟨y, z, p₁, e₁, p₂.cons e, ?_, h1, hlt⟩
      simp only [ArrowWalk.comp, ArrowWalk.cons, Quiver.Path.comp_cons]
    · push Not at hpre
      have he : G.weight a b < 0 := by
        obtain ⟨w, hw, hlt⟩ := hneg
        rw [walkWeights_cons, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact absurd hlt (not_lt.mpr (hpre w hw))
        · exact hlt
      refine ⟨a, b, p, e, ArrowWalk.nil b, ?_, isNonNegWalk_iff.2 hpre, he⟩
      simp [ArrowWalk.comp, ArrowWalk.nil, ArrowWalk.cons]

/-- Split a walk containing at least one positive edge at its **last** positive edge. -/
private theorem exists_last_pos_split {G : WeightedDigraph V} {x u : V} (p : G.Walk x u)
    (hpos : ∃ w ∈ G.walkWeights p, 0 < w) :
    ∃ (a b : V) (p₁ : G.Walk x a) (e : G.toDigraph.AdjHom a b) (p₂ : G.Walk b u),
      p = p₁.comp (((ArrowWalk.nil a).cons e).comp p₂) ∧
      0 < G.weight a b ∧ G.IsNonPosWalk p₂ := by
  induction p using Walk.induction with
  | nil => simp at hpos
  | @cons a b p e ih =>
    by_cases he : 0 < G.weight a b
    · refine ⟨a, b, p, e, ArrowWalk.nil b, ?_, he, isNonPosWalk_nil G b⟩
      simp [ArrowWalk.comp, ArrowWalk.nil, ArrowWalk.cons]
    · have hpre : ∃ w ∈ G.walkWeights p, 0 < w := by
        obtain ⟨w, hw, hgt⟩ := hpos
        rw [walkWeights_cons, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact ⟨w, hw, hgt⟩
        · exact absurd hgt he
      obtain ⟨c, d, p₁, e₁, p₂, rfl, hgt, h2⟩ := ih hpre
      refine ⟨c, d, p₁, e₁, p₂.cons e, ?_, hgt, (isNonPosWalk_cons_iff p₂ e).2 ⟨h2, by omega⟩⟩
      simp only [ArrowWalk.comp, ArrowWalk.cons, Quiver.Path.comp_cons]

/-- **Structure of realizing nbp-walks for unneutralized negative edges** (`main.tex:651-658`):
If a negative edge `u → v` is not neutralized by Elmasry's potential (`ℓ_η(u, v) < 0`), then
`η(u) < 0` and every realizing nbp-walk `P : x ⇝ u` decomposes as
`x ⇝ y → z ⇝ p → q ⇝ u` where `ℓ(y, z) < 0`, `ℓ(p, q) > 0`, `x ⇝ y` and `q ⇝ u` have only
zero-weight edges, and `z ⇝ p` is an nbp-walk. -/
theorem unneutralized_edge_nbp_decomp [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {u v : V} (huv : G.Adj u v) (hneg : G.weight u v < 0)
    (hstill : G.elmasryStep.weight u v < 0) :
    G.elmasryPotential u < 0 ∧
      ∀ ⦃x : V⦄ (P : G.Walk x u), G.IsNbp P → G.walkWeight P = G.elmasryPotential u →
        ∃ (y z p q : V) (eyz : G.toDigraph.AdjHom y z) (epq : G.toDigraph.AdjHom p q)
          (Pxy : G.Walk x y) (Pzp : G.Walk z p) (Pqu : G.Walk q u),
          P = Pxy.comp (((ArrowWalk.nil y).cons eyz).comp
            (Pzp.comp (((ArrowWalk.nil p).cons epq).comp Pqu))) ∧
          G.weight y z < 0 ∧ 0 < G.weight p q ∧
          G.IsZeroWalk Pxy ∧ G.IsNbp Pzp ∧ G.IsZeroWalk Pqu := by
  rw [elmasryStep_weight] at hstill
  have hη_neg : G.elmasryPotential u < 0 := by
    have hle0 := elmasryPotential_nonpos hG u
    have hsingle : G.elmasryPotential v ≤ G.weight u v := by
      simpa using elmasryPotential_le hG (G.edgeWalk huv) (isNbp_edgeWalk G huv)
    omega
  refine ⟨hη_neg, fun x P hP hPwt ↦ ?_⟩
  have hex_neg : ∃ w ∈ G.walkWeights P, w < 0 := by
    by_contra h
    push Not at h
    have hnn : 0 ≤ G.walkWeight P := IsNonNegWalk.walkWeight_nonneg (isNonNegWalk_iff.2 h)
    omega
  have hex_pos : ∃ w ∈ G.walkWeights P, 0 < w := by
    by_contra h
    push Not at h
    have hnp : G.IsNonPosWalk P := isNonPosWalk_iff.2 h
    have hnbp' : G.IsNbp (P.cons (PLift.up huv)) :=
      (isNbp_cons_of_neg_iff P (PLift.up huv) hneg).2 hnp
    have hle := elmasryPotential_le hG (P.cons (PLift.up huv)) hnbp'
    rw [walkWeight_cons, hPwt] at hle
    omega
  obtain ⟨y, z, Pxy, eyz, Pzu, rfl, hxy_nn, hyz_neg⟩ := exists_first_neg_split P hex_neg
  have hxy_zero : G.IsZeroWalk Pxy := by
    rw [isZeroWalk_iff]
    intro w hw
    have hnn : 0 ≤ w := isNonNegWalk_iff.1 hxy_nn w hw
    have hnp : w ≤ 0 := by
      have hpair := (isNbp_comp_iff.1 hP).2.2
      have hmem : G.weight y z ∈ G.walkWeights (((ArrowWalk.nil y).cons eyz).comp Pzu) := by
        simp [walkWeights_comp, walkWeights_cons]
      have := hpair w hw (G.weight y z) hmem
      omega
    omega
  have hzu_pos : ∃ w ∈ G.walkWeights Pzu, 0 < w := by
    obtain ⟨w, hw, hgt⟩ := hex_pos
    simp only [walkWeights_comp, walkWeights_cons, walkWeights_nil, List.nil_append,
      List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | (rfl | hw)
    · have := isZeroWalk_iff.1 hxy_zero w hw; omega
    · omega
    · exact ⟨w, hw, hgt⟩
  obtain ⟨p, q, Pzp, epq, Pqu, rfl, hpq_pos, hqu_np⟩ := exists_last_pos_split Pzu hzu_pos
  have hzu_nbp : G.IsNbp (Pzp.comp (((ArrowWalk.nil p).cons epq).comp Pqu)) :=
    hP.of_comp_right.of_comp_right
  have hqu_zero : G.IsZeroWalk Pqu := by
    rw [isZeroWalk_iff]
    intro w hw
    have hnp : w ≤ 0 := isNonPosWalk_iff.1 hqu_np w hw
    have hnn : 0 ≤ w := by
      have hpqu : G.IsNbp (((ArrowWalk.nil p).cons epq).comp Pqu) := hzu_nbp.of_comp_right
      exact (isNbp_comp_iff.1 hpqu).2.2 (G.weight p q) (by simp) w hw hpq_pos
    omega
  exact ⟨y, z, p, q, eyz, epq, Pxy, Pzp, Pqu, rfl, hyz_neg, hpq_pos,
    hxy_zero, hzu_nbp.of_comp_left, hqu_zero⟩

/-- **Sharp zero-reduced-weight suffix theorem** (repairing `main.tex:659-660`):
For any realizing nbp-walk `P = P₁ · P₂` of `η(u)` whose suffix `P₂` uses only non-negative
edges (in particular, from the endpoint of the last negative edge onward, including `p → q` and
`q ⇝ u`), every edge of `P₂` attains zero reduced weight in `G.elmasryStep`. -/
theorem unneutralized_edge_zero_suffix [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {x w u : V} (P₁ : G.Walk x w) (P₂ : G.Walk w u)
    (hnbp : G.IsNbp (P₁.comp P₂)) (hnn : G.IsNonNegWalk P₂)
    (hreal : G.walkWeight (P₁.comp P₂) = G.elmasryPotential u) :
    G.elmasryStep.IsZeroWalk P₂ := by
  induction P₂ using Walk.induction with
  | nil => exact isZeroWalk_nil G.elmasryStep w
  | @cons a b Q e ih =>
    have hcomp : P₁.comp (Q.cons e) = (P₁.comp Q).cons e :=
      @Quiver.Path.comp_cons V ⟨G.toDigraph.AdjHom⟩ _ _ _ _ P₁ Q e
    have ⟨hQnn, henn⟩ := (isNonNegWalk_cons_iff Q e).1 hnn
    have hP1Q_nbp : G.IsNbp (P₁.comp Q) := by
      have hsub : (P₁.comp Q).arrows.Sublist ((P₁.comp Q).cons e).arrows := by
        rw [ArrowWalk.arrows_cons]
        exact List.sublist_append_left _ _
      exact (hcomp ▸ hnbp).of_sublist hsub
    have ha_le : G.elmasryPotential a ≤ G.walkWeight (P₁.comp Q) :=
      elmasryPotential_le hG (P₁.comp Q) hP1Q_nbp
    have hb_le : G.elmasryPotential b ≤ G.elmasryPotential a + G.weight a b :=
      elmasryPotential_le_add_of_nonneg hG e.down henn
    have hb_eq : G.walkWeight (P₁.comp Q) + G.weight a b = G.elmasryPotential b := by
      rw [hcomp, walkWeight_cons] at hreal
      exact hreal
    have ha_eq : G.walkWeight (P₁.comp Q) = G.elmasryPotential a := by omega
    have hzero_e : G.elmasryStep.weight a b = 0 := by
      rw [elmasryStep_weight]
      omega
    have hQ_zero : G.elmasryStep.IsZeroWalk Q := ih hP1Q_nbp hQnn ha_eq
    change G.elmasryStep.IsZeroWalk (ArrowWalk.cons (Q := G.elmasryStep.toDigraph.AdjHom) Q e)
    exact (isZeroWalk_cons_iff (G := G.elmasryStep) Q e).2 ⟨hQ_zero, hzero_e⟩

/-- **Formalization note witness for `main.tex:659-660`**:
On `lemma6Graph` (a finite acyclic weighted digraph), for the unneutralized negative edge
`f' → g'` and the realizing nbp-path `P = a' → b' → c' → d → e → f'` of `η(f') = -14`, not all
edges along `P` attain zero reduced weight: `c' → d` and `d → e` lie on `P` yet have reduced
weights `3 ≠ 0` and `-3 ≠ 0`. -/
theorem not_all_edges_zero_on_realizing_nbp :
    lemma6Graph.Adj .f' .g' ∧
    lemma6Graph.weight .f' .g' < 0 ∧
    lemma6Graph.elmasryStep.weight .f' .g' < 0 ∧
    lemma6Graph.IsNbp lemma6PathToF' ∧
    lemma6Graph.walkWeight lemma6PathToF' = lemma6Graph.elmasryPotential .f' ∧
    lemma6Graph.elmasryStep.weight .c' .d = 3 ∧
    lemma6Graph.elmasryStep.weight .d .e = -3 ∧
    ¬ lemma6Graph.elmasryStep.IsZeroWalk lemma6PathToF' := by
  refine ⟨rfl, by decide, ?_, lemma6PathToF'_spec.1, lemma6PathToF'_spec.2.2, ?_, ?_, ?_⟩
  · rw [lemma6Graph_elmasryStep_weight]; decide
  · rw [lemma6Graph_elmasryStep_weight]; decide
  · rw [lemma6Graph_elmasryStep_weight]; decide
  · intro hzero
    have hmem : lemma6Graph.elmasryStep.weight .c' .d ∈
        lemma6Graph.elmasryStep.walkWeights lemma6PathToF' := by
      let p1 : lemma6Graph.elmasryStep.Walk .a' .b' :=
        (ArrowWalk.nil Lemma6Vertex.a').cons (PLift.up rfl)
      let p2 : lemma6Graph.elmasryStep.Walk .a' .c' := p1.cons (PLift.up rfl)
      let p3 : lemma6Graph.elmasryStep.Walk .a' .d := p2.cons (PLift.up rfl)
      let p4 : lemma6Graph.elmasryStep.Walk .a' .e := p3.cons (PLift.up rfl)
      let p5 : lemma6Graph.elmasryStep.Walk .a' .f' := p4.cons (PLift.up rfl)
      change lemma6Graph.elmasryStep.weight .c' .d ∈ lemma6Graph.elmasryStep.walkWeights p5
      simp [p5, p4, p3, p2, p1]
    have h0 := isZeroWalk_iff.1 hzero _ hmem
    rw [lemma6Graph_elmasryStep_weight] at h0
    revert h0; decide

end UnneutralizedStructure

end Papers.arxiv_2508_04872
