module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonggang Jiang, Yaowei Long, Thatchaphol
   Saranurak, Benyu Wang, "Approximating Directed Minimum Cut and Arborescence Packing via
   Directed Expander Hierarchies", arXiv:2512.05300, https://arxiv.org/abs/2512.05300. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05300.PackingFlow

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Arborescence Packing via Directed Expander Hierarchies (Section 5.2 & Theorem 1.2)

Formalizes the level-by-level edge-coloring algorithm and invariant proofs of Section 5.2 of
`arXiv:2512.05300` (`main.tex:468–640`), Theorem 5.2 (`thm:ArboPackingDetailed`), and Theorem 1.2
(`thm:pack`):

* Extraction of a congestion-`γ` `k`-arborescence packing from a `k`-edge-coloring satisfying
  Properties 1–2 (`exists_arborescencePacking_of_coloring`, via `Digraph.outParentDigraph` and
  `Digraph.isOutArborescence_outParentDigraph_iff`).
* Level-`i` invariants (`LevelInvariants`), Base Case `i = 0`, Ending Case `i = L`, and level
  transition `i - 1 → i` (Step 1 breakpoint allocation, Step 2 `packingFlow_dichotomy`, Step 3
  chain demands + Lemma 5.4 `totalChainDemand_spec` + expander routing).
* Theorem 5.2 (`arborescencePacking_detailed`, conditional on `DirectedExpanderRoutingProp κ`)
  and Theorem 1.2 (`arborescencePacking_or_smallCut` and its unconditional corollary
  `arborescencePacking_or_smallCut_unconditional` discharging `conj:ExpanderRouting` via
  `directedExpanderRouting_holds_log`).
* Explicit unconditional non-degenerate joint witness (`witness_arborescencePacking_nonvacuous`).

## Main definitions

* `LevelInvariants`: the three level-`i` edge/vertex color invariants (`main.tex:508–512`).
* `packingCongestionBound`: explicit congestion bound `⌊5 L² (κ / φ) + L + 1⌋`.

## Main results

* `exists_arborescencePacking_of_coloring`: coloring-to-arborescence-packing extraction
  (`main.tex:481–486`).
* `totalChainDemand_spec`: Lemma 5.4 (`lemma:RepsectingDemand`, `main.tex:595–601`) plus total
  demand size bound `|D_i| ≤ i · |E(G)|`.
* `arborescencePacking_detailed`: Theorem 5.2 (`thm:ArboPackingDetailed`, `main.tex:471–479`).
* `arborescencePacking_or_smallCut` and `arborescencePacking_or_smallCut_unconditional`:
  Theorem 1.2 (`thm:pack`, `main.tex:223–231`).
* `witness_arborescencePacking_nonvacuous`: non-degenerate `Fin 4` joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2512_05300

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Coloring-to-Arborescence Extraction (`main.tex:481–486`) -/

section ColoringToArborescence

variable {V : Type*}

/-- Reachability from `s` in `H` in at most `d` hops. -/
private def ReachIn (H : Digraph V) (s : V) : ℕ → V → Prop
  | 0, v => v = s
  | d + 1, v => ReachIn H s d v ∨ ∃ u, ReachIn H s d u ∧ H.Adj u v

private theorem reflTransGen_iff_exists_reachIn {H : Digraph V} {s v : V} :
    Relation.ReflTransGen H.Adj s v ↔ ∃ d, ReachIn H s d v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hab ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d + 1, Or.inr ⟨_, hd, hab⟩⟩
  · rintro ⟨d, hd⟩
    induction d generalizing v with
    | zero => exact hd ▸ .refl
    | succ d ih =>
      rcases hd with h1 | ⟨u, hu, huv⟩
      · exact ih h1
      · exact (ih hu).tail huv

/-- Every digraph `H` in which root `s` reaches all vertices contains a spanning out-arborescence
rooted at `s` (shortest-hop BFS tree via `Digraph.isOutArborescence_outParentDigraph_iff`). -/
theorem exists_outArborescence_of_reachable (H : Digraph V) (s : V)
    (hreach : ∀ v, Relation.ReflTransGen H.Adj s v) :
    ∃ T : Digraph V, T ≤ H ∧ T.IsOutArborescence s := by
  classical
  have hex : ∀ v : V, ∃ d, ReachIn H s d v := fun v ↦
    reflTransGen_iff_exists_reachIn.mp (hreach v)
  let dist : V → ℕ := fun v ↦ Nat.find (hex v)
  have hdist_spec : ∀ v, ReachIn H s (dist v) v := fun v ↦ Nat.find_spec (hex v)
  have hdist_min : ∀ v d, ReachIn H s d v → dist v ≤ d := fun v d h ↦ Nat.find_min' (hex v) h
  have hparent_ex : ∀ v : V, v ≠ s → ∃ u : V, H.Adj u v ∧ dist u < dist v := by
    intro v hvs
    have hpos : 0 < dist v := by
      by_contra h0
      have hz : dist v = 0 := Nat.eq_zero_of_not_pos h0
      have := hdist_spec v
      rw [hz] at this
      exact hvs this
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hspec := hdist_spec v
    rw [hd] at hspec
    rcases hspec with hprev | ⟨u, hu, huv⟩
    · have := hdist_min v d hprev
      omega
    · exact ⟨u, huv, lt_of_le_of_lt (hdist_min u d hu) (by omega)⟩
  let p : V → V := fun v ↦ if h : v = s then s else (hparent_ex v h).choose
  refine ⟨Digraph.outParentDigraph s p, ?_, ?_⟩
  · intro u v huv
    rw [Digraph.outParentDigraph_adj] at huv
    obtain ⟨hvs, rfl⟩ := huv
    simp only [p, hvs, ↓reduceDIte]
    exact (hparent_ex v hvs).choose_spec.1
  · rw [Digraph.isOutArborescence_outParentDigraph_iff]
    intro v
    have haux : ∀ d (x : V), dist x ≤ d → ∃ n, p^[n] x = s := by
      intro d
      induction d with
      | zero =>
        intro x hx
        have hx0 : dist x = 0 := Nat.eq_zero_of_le_zero hx
        have hxs : x = s := by have := hdist_spec x; rwa [hx0] at this
        exact ⟨0, hxs⟩
      | succ d ih =>
        intro x hx
        by_cases hxs : x = s
        · exact ⟨0, hxs⟩
        · have hlt : dist (p x) < dist x := by
            simp only [p, hxs, ↓reduceDIte]
            exact (hparent_ex x hxs).choose_spec.2
          obtain ⟨n, hn⟩ := ih (p x) (by omega)
          exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
    exact haux (dist v) v le_rfl

/-- **Properties 1–2 imply a `k`-arborescence packing (`main.tex:481–486`)**: given edge-colors
`Γ : V × V → Finset (Fin k)` such that for each `c : Fin k`, `s` reaches every vertex along
`c`-colored arcs of `G`, and every arc carries at most `γ` colors, there exists a
`k`-arborescence packing rooted at `s` in `G` with congestion at most `γ`. -/
theorem exists_arborescencePacking_of_coloring (G : Digraph V) (s : V) (k γ : ℕ)
    (Γ : V × V → Finset (Fin k))
    (hreach : ∀ c : Fin k, ∀ v : V,
      Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c ∈ Γ (a, b)) s v)
    (hcong : ∀ a b : V, G.Adj a b → (Γ (a, b)).card ≤ γ) :
    ∃ Ts : Fin k → Digraph V, IsArborescencePacking G s k γ Ts := by
  have hex : ∀ c : Fin k, ∃ T : Digraph V,
      T ≤ ⟨fun a b ↦ G.Adj a b ∧ c ∈ Γ (a, b)⟩ ∧ T.IsOutArborescence s := fun c ↦
    exists_outArborescence_of_reachable ⟨fun a b ↦ G.Adj a b ∧ c ∈ Γ (a, b)⟩ s (hreach c)
  choose Ts hTs_sub hTs_arb using hex
  refine ⟨Ts, fun c _ _ h ↦ (hTs_sub c h).1, hTs_arb, fun a b ↦ ?_⟩
  by_cases hab : G.Adj a b
  · exact ⟨Γ (a, b), hcong a b hab, fun c hc ↦ (hTs_sub c hc).2⟩
  · refine ⟨∅, by simp, fun c hc ↦ absurd (hTs_sub c hc).1 hab⟩

end ColoringToArborescence

/-! ### Finite Color Partition and Distribution Helpers -/

section ColorHelpers

/-- Partition any finset `S` with `|S| ≤ a + b + c` into three subsets of sizes at most
`a`, `b`, and `c` (`main.tex:544–547`). -/
private theorem exists_color_partition_three {α : Type*} [DecidableEq α]
    (S : Finset α) {a b c : ℕ} (hcard : S.card ≤ a + b + c) :
    ∃ X Y Z : Finset α,
      X ∪ Y ∪ Z = S ∧ X.card ≤ a ∧ Y.card ≤ b ∧ Z.card ≤ c := by
  suffices h : ∃ X Y Z : Finset α,
      X ∪ Y ∪ Z = S ∧ X.card + Y.card + Z.card = S.card ∧
      X.card ≤ a ∧ Y.card ≤ b ∧ Z.card ≤ c by
    obtain ⟨X, Y, Z, hun, _, hX, hY, hZ⟩ := h
    exact ⟨X, Y, Z, hun, hX, hY, hZ⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, ∅, ∅, by simp, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx] at hcard ⊢
    obtain ⟨X, Y, Z, hunion, hsum, hX, hY, hZ⟩ := ih (by omega)
    have hxX : x ∉ X := fun h ↦ hx (hunion ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hxY : x ∉ Y := fun h ↦ hx (hunion ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hxZ : x ∉ Z := fun h ↦ hx (hunion ▸ Finset.mem_union_right _ h)
    by_cases hXa : X.card < a
    · refine ⟨insert x X, Y, Z, by rw [← hunion]; ext y; simp,
        by rw [Finset.card_insert_of_notMem hxX]; omega,
        by rw [Finset.card_insert_of_notMem hxX]; omega, hY, hZ⟩
    · by_cases hYb : Y.card < b
      · refine ⟨X, insert x Y, Z, by rw [← hunion]; ext y; simp,
          by rw [Finset.card_insert_of_notMem hxY]; omega, hX,
          by rw [Finset.card_insert_of_notMem hxY]; omega, hZ⟩
      · have hZc : Z.card < c := by omega
        refine ⟨X, Y, insert x Z, by rw [← hunion]; ext y; simp,
          by rw [Finset.card_insert_of_notMem hxZ]; omega, hX, hY,
          by rw [Finset.card_insert_of_notMem hxZ]; omega⟩

/-- Distribute a finset of colors `C` over a finset of targets `E` with `|C| ≤ |E| · cap` so
every target receives at most `cap` colors and every color in `C` is assigned to some target in
`E` (`main.tex:522,550`). -/
private theorem exists_color_distribution {α β : Type*}
    (C : Finset α) (E : Finset β) (cap : ℕ) (hcard : C.card ≤ E.card * cap) :
    ∃ assign : β → Finset α,
      (∀ e, (assign e).card ≤ cap) ∧
      (∀ e ∉ E, assign e = ∅) ∧
      (∀ c ∈ C, ∃ e ∈ E, c ∈ assign e) := by
  classical
  induction E using Finset.induction_on generalizing C with
  | empty =>
    simp only [Finset.card_empty, zero_mul, Nat.le_zero, Finset.card_eq_zero] at hcard
    subst hcard
    exact ⟨fun _ ↦ ∅, fun _ ↦ by simp, fun _ _ ↦ rfl, fun c hc ↦ by simp at hc⟩
  | insert e₀ E' he₀ ih =>
    rw [Finset.card_insert_of_notMem he₀, Nat.add_mul, one_mul] at hcard
    let take := min cap C.card
    obtain ⟨T, hTC, hTcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right cap C.card)
    have hrem : (C \ T).card ≤ E'.card * cap := by
      rw [Finset.card_sdiff_of_subset hTC, hTcard]
      omega
    obtain ⟨assign', hcap', hout', hcov'⟩ := ih (C \ T) hrem
    let assign : β → Finset α := fun e ↦ if e = e₀ then T else assign' e
    refine ⟨assign, fun e ↦ ?_, fun e he ↦ ?_, fun c hc ↦ ?_⟩
    · dsimp only [assign]; split_ifs
      · rw [hTcard]; exact Nat.min_le_left _ _
      · exact hcap' e
    · have hne : e ≠ e₀ := fun h ↦ he (h ▸ Finset.mem_insert_self e₀ E')
      have hnot' : e ∉ E' := fun h ↦ he (Finset.mem_insert_of_mem h)
      simp [assign, hne, hout' e hnot']
    · by_cases hcT : c ∈ T
      · exact ⟨e₀, Finset.mem_insert_self e₀ E', by simp [assign, hcT]⟩
      · obtain ⟨e, heE', hce⟩ := hcov' c (Finset.mem_sdiff.mpr ⟨hc, hcT⟩)
        have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ heE')
        exact ⟨e, Finset.mem_insert_of_mem heE', by simp [assign, hne, hce]⟩

end ColorHelpers

/-! ### Level-`i` Invariants, Base Case, Ending Case, and Step 1–3 (`main.tex:494–640`) -/

section LevelAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three level-`i` color assignment invariants (`main.tex:508–512`):
1. Every non-source vertex `v` is reachable from some `c`-colored vertex in `C_{i, v}` via
   `c`-colored arcs.
2. Every non-source vertex `v` has `|Γ_i(v)| ≤ Δ_i(v) · (i + 1)`.
3. Every arc `e ∈ E(G)` has `|Γ_i(e)| ≤ 5 i² · (κ / φ)`. -/
structure LevelInvariants (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    (s : V) {L : ℕ} (H : ExpanderHierarchy (WeightedDigraph.unweighted G hloop) L)
    (φ κ_val : ℝ) (k i : ℕ)
    (ΓE : V × V → Finset (Fin k)) (ΓV : V → Finset (Fin k)) : Prop where
  /-- Invariant 1: intra-SCC reachability from a `c`-colored vertex in `C_{i, v}`. -/
  reach : ∀ v : V, v ≠ s → ∀ c : Fin k,
    ∃ u ∈ H.levelSCC i v, c ∈ ΓV u ∧
      Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c ∈ ΓE (a, b)) u v
  /-- Invariant 2: vertex color budget bounded by `Δ_i(v) · (i + 1)`. -/
  vert_card : ∀ v : V, v ≠ s →
    (ΓV v).card ≤ criticalInDeg (WeightedDigraph.unweighted G hloop) H i v * (i + 1)
  /-- Invariant 3: edge color congestion bounded by `5 i² · (κ / φ)`. -/
  edge_card : ∀ a b : V, G.Adj a b →
    ((ΓE (a, b)).card : ℝ) ≤ 5 * (i : ℝ) ^ 2 * (κ_val / φ)

/-- **Base Case (`i = 0`, `main.tex:515–517`)**: either some non-source vertex `v` has in-degree
`< k` (certifying a small cut `(V \ {v}, {v})`), or `(ΓE₀ = ∅, ΓV₀ = [k])` satisfies all
level-`0` invariants. -/
theorem baseCase_invariants_or_smallCut (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (s : V) {L : ℕ}
    (H : ExpanderHierarchy (WeightedDigraph.unweighted G hloop) L) (φ κ_val : ℝ) (k : ℕ) :
    (∃ S : Finset V, s ∈ S ∧ S ≠ Finset.univ ∧
        (WeightedDigraph.unweighted G hloop).outCutSize S < k) ∨
    (∃ ΓE ΓV, LevelInvariants G hloop s H φ κ_val k 0 ΓE ΓV) := by
  let Gw := WeightedDigraph.unweighted G hloop
  by_cases hsmall : ∃ v : V, v ≠ s ∧ criticalInDeg Gw H 0 v < k
  · left
    obtain ⟨v, hvs, hlt⟩ := hsmall
    refine ⟨({v} : Finset V)ᶜ, by simp [hvs.symm], ?_, ?_⟩
    · intro hEq
      have : v ∈ ({v} : Finset V)ᶜ := hEq ▸ Finset.mem_univ v
      simp at this
    · rw [Gw.outCutSize_eq_inCutSize_compl, compl_compl]
      have hcard_eq : Gw.inCutSize {v} = (Gw.inEdges {v}).card := by
        rw [Gw.inCutSize_eq]
        exact WeightedDigraph.unweighted_edgeWeight_eq_card G hloop
          (fun e he ↦ (Gw.mem_edgeFinset e).mpr ((Gw.mem_inEdges {v} e).mp he).1)
      have hset_eq : Gw.inEdges {v} = criticalInEdges Gw H 0 v := by
        rw [criticalInEdges_zero]
        ext e
        simp only [WeightedDigraph.mem_inEdges, WeightedDigraph.mem_inEdgesAt,
          WeightedDigraph.mem_edgeFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, _, h2⟩; exact ⟨hadj, h2⟩
        · rintro ⟨hadj, h2⟩
          refine ⟨hadj, fun h1 ↦ hloop v ?_, h2⟩
          simpa [Gw, h1, h2] using hadj
      rw [hcard_eq, hset_eq, ← criticalInDeg_eq]
      exact hlt
  · right
    push Not at hsmall
    refine ⟨fun _ ↦ ∅, fun _ ↦ Finset.univ, ?_, ?_, ?_⟩
    · intro v _ c
      refine ⟨v, ?_, Finset.mem_univ c, .refl⟩
      rw [H.levelSCC_zero v]; exact Finset.mem_singleton_self v
    · intro v hvs
      simpa using hsmall v hvs
    · intro a b _
      simp

/-- **Ending Case (`i = L`, `main.tex:519–527`)**: from level-`L` invariants (when `s` has no
incoming edges), distributing each `Γ_L(v)` over the inter-SCC incoming edges `K_L(v)` produces
a final edge-coloring satisfying Properties 1–2 with congestion at most
`⌊5 L² (κ / φ) + L + 1⌋`. -/
theorem endingCase_coloring_of_topInvariants (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) {s : V} (hs_noIn : ∀ u, ¬ G.Adj u s) {L : ℕ}
    (H : ExpanderHierarchy (WeightedDigraph.unweighted G hloop) L)
    {φ κ_val : ℝ} {k : ℕ}
    {ΓE : V × V → Finset (Fin k)} {ΓV : V → Finset (Fin k)}
    (hinv : LevelInvariants G hloop s H φ κ_val k L ΓE ΓV) :
    ∃ Γ : V × V → Finset (Fin k),
      (∀ c : Fin k, ∀ v : V,
        Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c ∈ Γ (a, b)) s v) ∧
      (∀ a b : V, G.Adj a b →
        ((Γ (a, b)).card : ℝ) ≤ 5 * (L : ℝ) ^ 2 * (κ_val / φ) + (L : ℝ) + 1) := by
  let Gw := WeightedDigraph.unweighted G hloop
  have hdist : ∀ v : V, ∃ assign : V × V → Finset (Fin k),
      (∀ e, (assign e).card ≤ L + 1) ∧
      (∀ e ∉ criticalInEdges Gw H L v, assign e = ∅) ∧
      (v ≠ s → ∀ c ∈ ΓV v, ∃ e ∈ criticalInEdges Gw H L v, c ∈ assign e) := by
    intro v
    by_cases hvs : v = s
    · exact ⟨fun _ ↦ ∅, fun _ ↦ by simp, fun _ _ ↦ rfl, fun h ↦ absurd hvs h⟩
    · have hcard : (ΓV v).card ≤ (criticalInEdges Gw H L v).card * (L + 1) := by
        rw [← criticalInDeg_eq]; exact hinv.vert_card v hvs
      obtain ⟨assign, hcap, hout, hcov⟩ :=
        exists_color_distribution (ΓV v) (criticalInEdges Gw H L v) (L + 1) hcard
      exact ⟨assign, hcap, hout, fun _ ↦ hcov⟩
  choose assign hcap hout hcov using hdist
  let Γ : V × V → Finset (Fin k) := fun e ↦ ΓE e ∪ assign e.2 e
  refine ⟨Γ, ?_, ?_⟩
  · -- Property 1: strong induction along a topological SCC order of G
    obtain ⟨ord, hord⟩ := exists_topologicalSCCOrder G
    have hind : ∀ (idx : ℕ) (hidx : idx < ord.length), ∀ v ∈ ord[idx], ∀ c : Fin k,
        Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c ∈ Γ (a, b)) s v := by
      intro idx
      induction idx using Nat.strongRecOn with
      | ind idx ih =>
        intro hidx v hv c
        by_cases hvs : v = s
        · subst hvs; exact .refl
        · obtain ⟨u, hu_scc, hu_col, hreach_uv⟩ := hinv.reach v hvs c
          have hord_eq : ord[idx] = sccOf G v := by
            have hm : ord[idx] ∈ sccs G := (hord.mem_iff _).mp (List.getElem_mem hidx)
            exact (sccOf_eq_of_mem_sccs hm hv).symm
          have hu_in_scc : u ∈ sccOf G v := by
            have : H.levelSCC L v = sccOf G v := by rw [H.levelSCC_top]; simp
            rwa [this] at hu_scc
          have hus : u ≠ s := by
            intro h
            have hsing : sccOf G s = {s} := sccOf_eq_singleton_of_no_inEdges G hs_noIn
            have hvs_eq : sccOf G v = sccOf G s :=
              (sccOf_eq_iff G v s).mpr ((mem_sccOf_iff G v s).mp (h ▸ hu_in_scc))
            have hv_mem : v ∈ ({s} : Finset V) := hsing ▸ hvs_eq ▸ self_mem_sccOf G v
            exact hvs (Finset.mem_singleton.mp hv_mem)
          obtain ⟨e, heK, hce⟩ := hcov u hus c hu_col
          rw [criticalInEdges_top] at heK
          simp only [Finset.mem_filter, WeightedDigraph.mem_edgeFinset, Gw,
            WeightedDigraph.unweighted_digraph] at heK
          obtain ⟨hadj_e, he2, he1_not⟩ := heK
          have hw_mem : sccOf G e.1 ∈ ord := (hord.mem_iff _).mpr (sccOf_mem_sccs G e.1)
          obtain ⟨idx', hidx', hidx'_eq⟩ := List.mem_iff_getElem.mp hw_mem
          have hle : idx' ≤ idx := hord.le_of_adj hidx' hidx
            (hidx'_eq.symm ▸ self_mem_sccOf G e.1) (hord_eq.symm ▸ (he2.symm ▸ hu_in_scc)) hadj_e
          have hne : idx' ≠ idx := by
            intro hEq
            have h1 : sccOf G e.1 = sccOf G v := by
              rw [← hidx'_eq, ← hord_eq]; congr 1
            have h2 : sccOf G u = sccOf G v :=
              (sccOf_eq_iff G u v).mpr (sameSCC_symm ((mem_sccOf_iff G v u).mp hu_in_scc))
            exact he1_not (h2.symm ▸ h1 ▸ self_mem_sccOf G e.1)
          have hreach_sw := ih idx' (Nat.lt_of_le_of_ne hle hne) hidx' e.1
            (hidx'_eq.symm ▸ self_mem_sccOf G e.1) c
          have hstep_wu : G.Adj e.1 u ∧ c ∈ Γ (e.1, u) := by
            refine ⟨he2 ▸ hadj_e, Finset.mem_union_right _ ?_⟩
            have he_eq : (e.1, u) = e := Prod.ext rfl he2.symm
            simpa [he_eq] using hce
          have hreach_uv' : Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c ∈ Γ (a, b)) u v :=
            Relation.ReflTransGen.mono
              (fun _ _ h ↦ ⟨h.1, Finset.mem_union_left _ h.2⟩) _ _ hreach_uv
          exact (hreach_sw.tail hstep_wu).trans hreach_uv'
    intro c v
    have hm : sccOf G v ∈ ord := (hord.mem_iff _).mpr (sccOf_mem_sccs G v)
    obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hm
    exact hind idx hidx v (hidx_eq.symm ▸ self_mem_sccOf G v) c
  · intro a b hab
    have hcard_le : (Γ (a, b)).card ≤ (ΓE (a, b)).card + (assign b (a, b)).card :=
      Finset.card_union_le _ _
    have h1 := hinv.edge_card a b hab
    have h2 : ((assign b (a, b)).card : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hcap b (a, b)
    have h3 : ((Γ (a, b)).card : ℝ) ≤ ((ΓE (a, b)).card : ℝ) + ((assign b (a, b)).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith

/-! ### Chain Demand Construction & Lemma 5.4 (`lemma:RepsectingDemand`, `main.tex:587–601`) -/

/-- Chain demand pairs `pathArcs (leader :: bps)` for one SCC `C` and one color `c`
(`main.tex:591`). -/
def chainDemandPairs (leader : V) (bps : List V) : List (V × V) :=
  pathArcs (leader :: bps)

omit [Fintype V] in
/-- Endpoint multiplicity bound for a single chain demand `pathArcs (leader :: bps)` when `bps`
is duplicate-free: any vertex `v` appears at most `(if v = leader then 1 else 0) +
(if v ∈ bps then 2 else 0)` times as an endpoint across all pairs of the chain. -/
private theorem chainDemandPairs_degree_bound (leader : V) {bps : List V} (hnodup : bps.Nodup)
    (v : V) :
    (chainDemandPairs leader bps).countP (fun e ↦ decide (e.1 = v)) +
      (chainDemandPairs leader bps).countP (fun e ↦ decide (e.2 = v)) ≤
      (if v = leader then 1 else 0) + (if v ∈ bps then 2 else 0) := by
  have hsnd_map : ∀ (w : V) (l : List V), (pathArcs (w :: l)).map Prod.snd = l := by
    intro w l
    induction l generalizing w with
    | nil => rfl
    | cons b bs ih => simp only [pathArcs_cons_cons, List.map_cons, ih b]
  have hfst_nd : ∀ (l' : List V), l'.Nodup →
      (pathArcs l').countP (fun e ↦ decide (e.1 = v)) ≤ if v ∈ l' then 1 else 0 := by
    intro l' hl'
    induction l' with
    | nil => simp [pathArcs]
    | cons x xs ih' =>
      cases xs with
      | nil => simp [pathArcs]
      | cons y ys =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hl'
        simp only [pathArcs_cons_cons, List.countP_cons]
        have hrec := ih' hxs_nd
        by_cases hxv : x = v
        · subst hxv
          simp only [hx_not, ↓reduceIte, decide_true, List.mem_cons, true_or] at hrec ⊢
          omega
        · have hvx : v ≠ x := Ne.symm hxv
          simp only [hxv, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hvx,
            false_or, Nat.add_zero]
          simpa using hrec
  have hfst : (pathArcs (leader :: bps)).countP (fun e ↦ decide (e.1 = v)) ≤
      (if v = leader then 1 else 0) + (if v ∈ bps then 1 else 0) := by
    cases bps with
    | nil => simp [pathArcs]
    | cons b bs =>
      have h1 : (pathArcs (leader :: b :: bs)).countP (fun e ↦ decide (e.1 = v)) =
          (if leader = v then 1 else 0) +
            (pathArcs (b :: bs)).countP (fun e ↦ decide (e.1 = v)) := by
        simp only [pathArcs_cons_cons, List.countP_cons]
        by_cases h : leader = v <;> simp [h, Nat.add_comm]
      have h2 := hfst_nd (b :: bs) hnodup
      rw [h1]
      by_cases hvl : v = leader
      · subst hvl; simp only [↓reduceIte] at h2 ⊢; omega
      · have hlv : leader ≠ v := Ne.symm hvl
        simp only [hvl, hlv, ↓reduceIte] at h2 ⊢; omega
  have hcount_nd : ∀ (l : List V), l.Nodup →
      l.countP (fun x ↦ decide (x = v)) ≤ if v ∈ l then 1 else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hl
      simp only [List.countP_cons]
      have hrec := ih hxs_nd
      by_cases hxv : x = v
      · subst hxv
        simp only [hx_not, ↓reduceIte, decide_true, List.mem_cons, true_or] at hrec ⊢
        omega
      · have hvx : v ≠ x := Ne.symm hxv
        simp only [hxv, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hvx,
          false_or, Nat.add_zero]
        exact hrec
  have hsnd_le : (pathArcs (leader :: bps)).countP (fun e ↦ decide (e.2 = v)) ≤
      if v ∈ bps then 1 else 0 := by
    have hmap_cnt : (pathArcs (leader :: bps)).countP (fun e ↦ decide (e.2 = v)) =
        bps.countP (fun x ↦ decide (x = v)) := by
      conv_rhs => rw [← hsnd_map leader bps]
      rw [List.countP_map]
      rfl
    rw [hmap_cnt]
    exact hcount_nd bps hnodup
  unfold chainDemandPairs
  by_cases hv : v ∈ bps <;> simp only [hv, ↓reduceIte] at hfst hsnd_le ⊢ <;> omega

omit [Fintype V] [DecidableEq V] in
/-- Reachability along a chain: every vertex `u ∈ bps` is reachable from `leader` using only
edges in `chainDemandPairs leader bps`. -/
private theorem chainDemandPairs_reach {leader : V} {bps : List V} {u : V} (hu : u ∈ bps) :
    Relation.ReflTransGen (fun a b ↦ (a, b) ∈ chainDemandPairs leader bps) leader u := by
  induction bps generalizing leader with
  | nil => simp at hu
  | cons b bs ih =>
    have hstep : (leader, b) ∈ chainDemandPairs leader (b :: bs) := by
      simp [chainDemandPairs, pathArcs]
    rcases List.mem_cons.mp hu with rfl | hbs
    · exact Relation.ReflTransGen.single hstep
    · have hrec := ih (leader := b) hbs
      refine Relation.ReflTransGen.head hstep ?_
      refine Relation.ReflTransGen.mono (fun x y hxy ↦ ?_) _ _ hrec
      simp only [chainDemandPairs, pathArcs_cons_cons, List.mem_cons]
      exact Or.inr hxy

/-- **Lemma 5.4 (`lemma:RepsectingDemand`, `main.tex:595–601`)**: aggregating chain demands over
all SCCs `C ∈ [G \ E_{>i}]` and all colors `c ∈ Z_C` produces an integral demand `D_i` that is:
1. `[G \ E_{>i}]`-component-constrained,
2. `(3 i · deg^-_{E_i})`-respecting, and
3. bounded in total size by `|D_i| ≤ i · |E(G)|` (and `≤ 3 i · |E(G)|`),
together with an exact bijective index mapping each pair of each chain to a demand copy in `D_i`. -/
theorem totalChainDemand_spec (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    {L : ℕ} (H : ExpanderHierarchy (WeightedDigraph.unweighted G hloop) L)
    (k_lvl : Fin L) {k : ℕ} (Z : V → Finset (Fin k))
    (hZ_card : ∀ v : V,
      (Z v).card ≤ (k_lvl.1 + 1) * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card)
    (leader : ∀ C ∈ sccs (deleteEdges G (H.aboveEdges (k_lvl.1 + 1))),
      ∀ c ∈ C.biUnion Z, { w : V // w ∈ C })
    (hleader_cap : ∀ C (hC : C ∈ sccs (deleteEdges G (H.aboveEdges (k_lvl.1 + 1)))) (v : V),
      ((C.biUnion Z).attach.filter fun c ↦ (leader C hC c.1 c.2).1 = v).card ≤
        (k_lvl.1 + 1) * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card) :
    ∃ (D : IntegralDemand V)
      (copyOf : ∀ (C : Finset V) (hC : C ∈ sccs (deleteEdges G (H.aboveEdges (k_lvl.1 + 1))))
        (c : Fin k) (hc : c ∈ C.biUnion Z) (a b : V),
        (a, b) ∈ chainDemandPairs (leader C hC c hc).1 ((C.filter fun v ↦ c ∈ Z v).toList) →
        Fin (D.mult a b)),
      D.IsComponentConstrained G (H.aboveEdges (k_lvl.1 + 1)) ∧
      D.IsRespecting (fun v ↦ (3 * (k_lvl.1 + 1) : ℝ) *
        ((WeightedDigraph.unweighted G hloop).inDeg (H.level k_lvl) v : ℝ)) ∧
      D.size ≤ (k_lvl.1 + 1) * (WeightedDigraph.unweighted G hloop).edgeFinset.card ∧
      ∀ a b : V, ∀ (C₁ hC₁ c₁ hc₁ h₁) (C₂ hC₂ c₂ hc₂ h₂),
        copyOf C₁ hC₁ c₁ hc₁ a b h₁ = copyOf C₂ hC₂ c₂ hc₂ a b h₂ →
        C₁ = C₂ ∧ c₁ = c₂ := by
  classical
  let Gw := WeightedDigraph.unweighted G hloop
  let i := k_lvl.1 + 1
  let comps := sccs (deleteEdges G (H.aboveEdges i))
  let bpsList (C : Finset V) (c : Fin k) : List V := (C.filter fun v ↦ c ∈ Z v).toList
  have hbps_nd : ∀ C c, (bpsList C c).Nodup := fun C c ↦ Finset.nodup_toList _
  have hbps_mem : ∀ C c v, v ∈ bpsList C c ↔ v ∈ C ∧ c ∈ Z v := fun C c v ↦ by
    simp [bpsList]
  -- Pair index type: (C ∈ comps, c ∈ C.biUnion Z)
  let ChainIdx := Σ C : { C // C ∈ comps }, { c : Fin k // c ∈ C.1.biUnion Z }
  let chainOf (idx : ChainIdx) : List (V × V) :=
    chainDemandPairs (leader idx.1.1 idx.1.2 idx.2.1 idx.2.2).1 (bpsList idx.1.1 idx.2.1)
  -- For any fixed (a, b), collect all chain indices whose chain contains (a, b)
  let hits (a b : V) : Finset ChainIdx :=
    Finset.univ.filter fun idx ↦ (a, b) ∈ chainOf idx
  let D : IntegralDemand V := ⟨fun a b ↦ (hits a b).card⟩
  have hsnd_of : ∀ idx : ChainIdx, (chainOf idx).map Prod.snd = bpsList idx.1.1 idx.2.1 := by
    intro idx
    have h : ∀ (w : V) (l : List V), (pathArcs (w :: l)).map Prod.snd = l := by
      intro w l; induction l generalizing w with
      | nil => rfl
      | cons b bs ih => simp [pathArcs, ih b]
    exact h _ _
  have hchain_nd : ∀ idx : ChainIdx, (chainOf idx).Nodup := fun idx ↦
    List.Nodup.of_map Prod.snd (hsnd_of idx ▸ hbps_nd idx.1.1 idx.2.1)
  let copyOf : ∀ C hC c hc a b,
      (a, b) ∈ chainDemandPairs (leader C hC c hc).1 (bpsList C c) → Fin (D.mult a b) :=
    fun C hC c hc a b hab ↦
      (hits a b).equivFin ⟨⟨⟨C, hC⟩, ⟨c, hc⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  refine ⟨D, copyOf, ?_, ?_, ?_, ?_⟩
  · -- Component-constrained
    rw [IntegralDemand.isComponentConstrained_iff]
    intro a b hnot
    change (hits a b).card = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hidx
    have hab : (a, b) ∈ chainOf idx := (Finset.mem_filter.mp hidx).2
    have hverts_in : ∀ e ∈ chainOf idx, e.1 ∈ idx.1.1 ∧ e.2 ∈ idx.1.1 := by
      intro e he
      have haux : ∀ (w : V) (l : List V), w ∈ idx.1.1 → (∀ x ∈ l, x ∈ idx.1.1) →
          e ∈ pathArcs (w :: l) → e.1 ∈ idx.1.1 ∧ e.2 ∈ idx.1.1 := by
        intro w l hw hl
        induction l generalizing w with
        | nil => simp [pathArcs]
        | cons y ys ih =>
          simp only [pathArcs_cons_cons, List.mem_cons]
          rintro (rfl | hrest)
          · exact ⟨hw, hl y List.mem_cons_self⟩
          · exact ih y (hl y List.mem_cons_self) (fun x hx ↦ hl x (List.mem_cons_of_mem y hx)) hrest
      exact haux _ _ (leader idx.1.1 idx.1.2 idx.2.1 idx.2.2).2
        (fun x hx ↦ ((hbps_mem _ _ x).mp hx).1) he
    obtain ⟨haC, hbC⟩ := hverts_in (a, b) hab
    have hEq := sccOf_eq_of_mem_sccs idx.1.2 haC
    exact hnot ((mem_sccOf_iff _ a b).mp (hEq.symm ▸ hbC))
  · -- (3 i · deg^-_{E_i})-respecting
    rw [IntegralDemand.isRespecting_iff]
    intro v
    -- Rewrite ∑ u, (D.mult u v + D.mult v u) via counting endpoints in all chains
    have hsum_nat : (∑ u : V, (D.mult u v + D.mult v u)) ≤
        3 * i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card := by
      have hswap : (∑ u : V, (D.mult u v + D.mult v u)) =
          ∑ idx : ChainIdx,
            ((chainOf idx).countP (fun e ↦ decide (e.1 = v)) +
             (chainOf idx).countP (fun e ↦ decide (e.2 = v))) := by
        have h1 : ∀ a b : V, D.mult a b =
            ∑ idx : ChainIdx, if (a, b) ∈ chainOf idx then 1 else 0 := fun a b ↦ by
          change (hits a b).card = _
          rw [Finset.card_filter]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        conv_lhs =>
          arg 2
          rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hcnt : ∀ (l : List (V × V)), l.Nodup →
            (∑ u : V, if (v, u) ∈ l then 1 else 0) = l.countP (fun e ↦ decide (e.1 = v)) ∧
            (∑ u : V, if (u, v) ∈ l then 1 else 0) = l.countP (fun e ↦ decide (e.2 = v)) := by
          intro l hl
          have hcp : ∀ (p : V × V → Bool),
              l.countP p = (l.toFinset.filter fun e ↦ p e = true).card := fun p ↦ by
            rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
            congr 1; ext e; simp
          rw [hcp, hcp, ← Finset.card_filter, ← Finset.card_filter]
          refine ⟨Finset.card_bij (fun u _ ↦ (v, u))
            (fun _ hu ↦ Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2, by simp⟩)
            (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (fun e he ↦ ?_),
            Finset.card_bij (fun u _ ↦ (u, v))
            (fun _ hu ↦ Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2, by simp⟩)
            (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) (fun e he ↦ ?_)⟩
          · obtain ⟨hel, he1⟩ := Finset.mem_filter.mp he
            have h1 : e.1 = v := by simpa using he1
            exact ⟨e.2, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [← h1] using List.mem_toFinset.mp hel⟩,
              Prod.ext h1.symm rfl⟩
          · obtain ⟨hel, he2⟩ := Finset.mem_filter.mp he
            have h2 : e.2 = v := by simpa using he2
            exact ⟨e.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [← h2] using List.mem_toFinset.mp hel⟩,
              Prod.ext rfl h2.symm⟩
        obtain ⟨hc1, hc2⟩ := hcnt (chainOf idx) (hchain_nd idx)
        rw [hc1, hc2, add_comm]
      rw [hswap]
      -- Bound each chain via chainDemandPairs_degree_bound and restrict to C_v = sccOf v
      have hbound : ∑ idx : ChainIdx,
            ((chainOf idx).countP (fun e ↦ decide (e.1 = v)) +
             (chainOf idx).countP (fun e ↦ decide (e.2 = v))) ≤
          ∑ idx : ChainIdx,
            ((if v = (leader idx.1.1 idx.1.2 idx.2.1 idx.2.2).1 then 1 else 0) +
             (if v ∈ bpsList idx.1.1 idx.2.1 then 2 else 0)) :=
        Finset.sum_le_sum fun idx _ ↦
          chainDemandPairs_degree_bound _ (hbps_nd idx.1.1 idx.2.1) v
      let Cv : { C // C ∈ comps } := ⟨sccOf (deleteEdges G (H.aboveEdges i)) v, sccOf_mem_sccs _ v⟩
      have hsig : (∑ idx : ChainIdx,
            ((if v = (leader idx.1.1 idx.1.2 idx.2.1 idx.2.2).1 then 1 else 0) +
             (if v ∈ bpsList idx.1.1 idx.2.1 then 2 else 0))) =
          ∑ c : { c : Fin k // c ∈ Cv.1.biUnion Z },
            ((if v = (leader Cv.1 Cv.2 c.1 c.2).1 then 1 else 0) +
             (if v ∈ bpsList Cv.1 c.1 then 2 else 0)) := by
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single Cv]
        · intro C _ hne
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hvNot : v ∉ C.1 := fun hvC ↦ hne (Subtype.ext (sccOf_eq_of_mem_sccs C.2 hvC).symm)
          have h1 : v ≠ (leader C.1 C.2 c.1 c.2).1 := fun h ↦
            hvNot (h ▸ (leader C.1 C.2 c.1 c.2).2)
          have h2 : v ∉ bpsList C.1 c.1 := fun h ↦ hvNot ((hbps_mem _ _ _).mp h).1
          simp [h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlead_sum : (∑ c : { c : Fin k // c ∈ Cv.1.biUnion Z },
            if v = (leader Cv.1 Cv.2 c.1 c.2).1 then 1 else 0) ≤
          i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card := by
        have h1 : (∑ c : { c : Fin k // c ∈ Cv.1.biUnion Z },
              if v = (leader Cv.1 Cv.2 c.1 c.2).1 then 1 else 0) =
            ((Cv.1.biUnion Z).attach.filter fun c ↦ (leader Cv.1 Cv.2 c.1 c.2).1 = v).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases h : (leader Cv.1 Cv.2 c.1 c.2).1 = v
          · simp [h]
          · simp [h, Ne.symm h]
        rw [h1]
        exact hleader_cap Cv.1 Cv.2 v
      have hbp_sum : (∑ c : { c : Fin k // c ∈ Cv.1.biUnion Z },
            if v ∈ bpsList Cv.1 c.1 then 2 else 0) ≤ 2 * (Z v).card := by
        have hvCv : v ∈ Cv.1 := self_mem_sccOf _ v
        have hrew : (∑ c : { c : Fin k // c ∈ Cv.1.biUnion Z },
              if v ∈ bpsList Cv.1 c.1 then 2 else 0) =
            2 * ((Cv.1.biUnion Z).filter fun c ↦ c ∈ Z v).card := by
          rw [Finset.card_filter, Finset.mul_sum,
            ← Finset.sum_coe_sort (Cv.1.biUnion Z) (fun c ↦ 2 * if c ∈ Z v then 1 else 0)]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [hbps_mem, hvCv, true_and]
          split_ifs <;> simp
        rw [hrew]
        exact Nat.mul_le_mul_left 2 (Finset.card_le_card fun c hc ↦ (Finset.mem_filter.mp hc).2)
      conv_rhs at hsig => rw [Finset.sum_add_distrib]
      have hZ : (Z v).card ≤ i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card := hZ_card v
      have h3i : 3 * i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card =
          i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card +
            2 * (i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card) := by ring
      omega
    have hinDeg_eq : Gw.inDeg (H.level k_lvl) v =
        (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card := by
      rw [Gw.inDeg_eq]
      exact WeightedDigraph.unweighted_edgeWeight_eq_card G hloop
        (fun e he ↦ H.level_subset k_lvl ((WeightedDigraph.mem_inEdgesAt _ _ e).mp he).1)
    rw [hinDeg_eq]
    have hcast : (∑ u : V, ((D.mult u v : ℝ) + (D.mult v u : ℝ))) =
        ((∑ u : V, (D.mult u v + D.mult v u) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    have h3 : ((3 * i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card : ℕ) : ℝ) =
        (3 * (k_lvl.1 + 1) : ℝ) * ((WeightedDigraph.inEdgesAt (H.level k_lvl) v).card : ℝ) := by
      simp only [i]; push_cast; ring
    rw [← h3]
    exact_mod_cast hsum_nat
  · -- Total size bound |D| ≤ i · |E(G)|
    rw [D.size_eq]
    have h1 : (∑ u : V, ∑ v : V, D.mult u v) = ∑ idx : ChainIdx, (chainOf idx).length := by
      have hm : ∀ a b : V, D.mult a b = ∑ idx : ChainIdx, if (a, b) ∈ chainOf idx then 1 else 0 :=
        fun a b ↦ by change (hits a b).card = _; rw [Finset.card_filter]
      simp_rw [hm]
      calc (∑ u : V, ∑ v : V, ∑ idx : ChainIdx, if (u, v) ∈ chainOf idx then 1 else 0)
          = ∑ u : V, ∑ idx : ChainIdx, ∑ v : V, if (u, v) ∈ chainOf idx then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ idx : ChainIdx, ∑ u : V, ∑ v : V, if (u, v) ∈ chainOf idx then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ idx : ChainIdx, (chainOf idx).length := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            have hnodup := hchain_nd idx
            rw [← Finset.sum_product']
            have hcard_l : (chainOf idx).toFinset.card = (chainOf idx).length :=
              List.toFinset_card_of_nodup hnodup
            rw [← hcard_l, ← Finset.card_filter]
            congr 1; ext e; simp
    have hlen : ∀ idx : ChainIdx, (chainOf idx).length =
        (idx.1.1.filter fun v ↦ idx.2.1 ∈ Z v).card := fun idx ↦ by
      rw [← List.length_map Prod.snd, hsnd_of idx, Finset.length_toList]
    rw [h1]
    have hsum_le : (∑ idx : ChainIdx, (chainOf idx).length) ≤ ∑ v : V, (Z v).card := by
      have h2 : (∑ idx : ChainIdx, (chainOf idx).length) =
          ∑ C : { C // C ∈ comps }, ∑ c : { c : Fin k // c ∈ C.1.biUnion Z },
            ∑ v ∈ C.1, if c.1 ∈ Z v then 1 else 0 := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hlen ⟨C, c⟩, Finset.card_filter]
      rw [h2]
      have hperC : ∀ C : { C // C ∈ comps },
          (∑ c : { c : Fin k // c ∈ C.1.biUnion Z }, ∑ v ∈ C.1, if c.1 ∈ Z v then 1 else 0) ≤
          ∑ v ∈ C.1, (Z v).card := by
        intro C
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [Finset.sum_coe_sort (C.1.biUnion Z) (fun c ↦ if c ∈ Z v then 1 else 0),
          ← Finset.card_filter]
        exact Finset.card_le_card fun c hc ↦ (Finset.mem_filter.mp hc).2
      calc (∑ C : { C // C ∈ comps },
              ∑ c : { c : Fin k // c ∈ C.1.biUnion Z }, ∑ v ∈ C.1, if c.1 ∈ Z v then 1 else 0)
          ≤ ∑ C : { C // C ∈ comps }, ∑ v ∈ C.1, (Z v).card :=
            Finset.sum_le_sum fun C _ ↦ hperC C
        _ = ∑ C ∈ comps, ∑ v ∈ C, (Z v).card :=
            Finset.sum_coe_sort comps (fun C ↦ ∑ v ∈ C, (Z v).card)
        _ = ∑ v : V, (Z v).card := by
            have hbi : comps.biUnion id = Finset.univ := by
              ext v
              simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
              exact ⟨sccOf _ v, sccOf_mem_sccs _ v, self_mem_sccOf _ v⟩
            have hdisj : Set.PairwiseDisjoint (comps : Set (Finset V)) id := by
              intro C₁ hC₁ C₂ hC₂ hne
              obtain ⟨u, rfl⟩ := (mem_sccs_iff _ C₁).mp (Finset.mem_coe.mp hC₁)
              obtain ⟨w, rfl⟩ := (mem_sccs_iff _ C₂).mp (Finset.mem_coe.mp hC₂)
              exact sccOf_disjoint_of_ne _ hne
            have hsum_bi := Finset.sum_biUnion hdisj (f := fun v ↦ (Z v).card)
            rw [hbi] at hsum_bi
            exact hsum_bi.symm
    have hZ_sum : ∑ v : V, (Z v).card ≤ i * Gw.edgeFinset.card := by
      calc ∑ v : V, (Z v).card
          ≤ ∑ v : V, i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card :=
            Finset.sum_le_sum fun v _ ↦ hZ_card v
        _ = i * ∑ v : V, (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card :=
            (Finset.mul_sum _ _ _).symm
        _ = i * (H.level k_lvl).card := by
            congr 1
            have hsum_in := Gw.sum_inDeg_univ (H.level k_lvl)
            rw [WeightedDigraph.unweighted_edgeWeight_eq_card G hloop
              (H.level_subset k_lvl)] at hsum_in
            rw [← hsum_in]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Gw.inDeg_eq]
            exact (WeightedDigraph.unweighted_edgeWeight_eq_card G hloop
              (fun e he ↦ H.level_subset k_lvl
                ((WeightedDigraph.mem_inEdgesAt _ _ e).mp he).1)).symm
        _ ≤ i * Gw.edgeFinset.card :=
            Nat.mul_le_mul_left i (Finset.card_le_card (H.level_subset k_lvl))
    exact hsum_le.trans hZ_sum
  · -- Injectivity of copyOf
    intro a b C₁ hC₁ c₁ hc₁ h₁ C₂ hC₂ c₂ hc₂ h₂ hEq
    have hsub := ((hits a b).equivFin.injective hEq)
    have h1 := Subtype.mk.inj hsub
    have hCeq : C₁ = C₂ := congrArg (fun x : ChainIdx ↦ x.1.1) h1
    have hceq : c₁ = c₂ := congrArg (fun x : ChainIdx ↦ x.2.1) h1
    exact ⟨hCeq, hceq⟩

end LevelAlgorithm

section LevelStep

/-- **Inductive Level Transition (`i - 1 → i`, Steps 1–3, `main.tex:530–640`)**: given level
`k_lvl : Fin L` (`i = k_lvl + 1`), level-`k_lvl` invariants, and `DirectedExpanderRoutingProp κ`
with `1 ≤ κ(n) / φ`, either Step 2 finds a small cut `(S, V \ S)` with `|E^+(S)| < k`, or
Steps 1–3 produce color assignments satisfying `LevelInvariants` at level `k_lvl + 1`. -/
theorem levelStep_invariants_or_smallCut.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    {s : V} (hs_noIn : ∀ u, ¬ G.Adj u s) {L : ℕ}
    (H : ExpanderHierarchy (WeightedDigraph.unweighted G hloop) L)
    {φ : ℝ} (hexp : H.IsExpanding φ) (hφ_le : φ ≤ 1)
    {κ : ℕ → ℝ} (hrout : DirectedExpanderRoutingProp.{u} κ)
    (hκφ : 1 ≤ κ (Fintype.card V) / φ)
    {k : ℕ} (k_lvl : Fin L)
    {ΓE_prev : V × V → Finset (Fin k)} {ΓV_prev : V → Finset (Fin k)}
    (hinv : LevelInvariants G hloop s H φ (κ (Fintype.card V)) k k_lvl.1 ΓE_prev ΓV_prev) :
    (∃ S : Finset V, s ∈ S ∧ S ≠ Finset.univ ∧
        (WeightedDigraph.unweighted G hloop).outCutSize S < k) ∨
    (∃ ΓE ΓV, LevelInvariants G hloop s H φ (κ (Fintype.card V)) k (k_lvl.1 + 1) ΓE ΓV) := by
  classical
  let Gw := WeightedDigraph.unweighted G hloop
  have hGeq : Gw.digraph = G := WeightedDigraph.unweighted_digraph G hloop
  have hnoInGw : ∀ u, ¬ Gw.digraph.Adj u s := by simpa [hGeq] using hs_noIn
  let i := k_lvl.1 + 1
  let κ_val := κ (Fintype.card V)
  have hφ_pos : 0 < φ := hexp.phi_pos
  -- Step 1: Partition K_{i-1}(v) into E_X, E_Y, E_Z
  let E_X (v : V) : Finset (V × V) := criticalInEdges Gw H i v
  let E_Y (v : V) : Finset (V × V) :=
    Gw.edgeFinset.filter fun e ↦
      e.2 = v ∧ e.1 ∈ H.levelSCC i v ∧ e.1 ∉ H.levelSCC k_lvl.1 v ∧ e ∉ H.aboveEdges k_lvl.1
  let E_Z (v : V) : Finset (V × V) :=
    WeightedDigraph.inEdgesAt (H.level k_lvl) v \ (E_X v ∪ E_Y v)
  have hpart_card : ∀ v : V,
      criticalInDeg Gw H k_lvl.1 v ≤ (E_X v).card + (E_Y v).card + (E_Z v).card := by
    intro v
    rw [criticalInDeg_eq]
    have hcov : criticalInEdges Gw H k_lvl.1 v ⊆ E_X v ∪ E_Y v ∪ E_Z v := by
      intro e he
      rw [mem_criticalInEdges] at he
      obtain ⟨hadj, he2, hcase⟩ := he
      by_cases hX : e ∈ E_X v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hX)
      · by_cases hY : e ∈ E_Y v
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hY)
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
          · have hnotX : e.1 ∈ H.levelSCC i v ∧ e ∉ H.aboveEdges i := by
              by_contra h
              push Not at h
              apply hX
              rw [mem_criticalInEdges]
              by_cases h1 : e.1 ∈ H.levelSCC i v
              · exact ⟨hadj, he2, Or.inr (h h1)⟩
              · exact ⟨hadj, he2, Or.inl h1⟩
            have habove : e ∈ H.aboveEdges k_lvl.1 := by
              by_contra hnot
              rcases hcase with hnscc | hab
              · exact hY (Finset.mem_filter.mpr
                  ⟨(Gw.mem_edgeFinset e).mpr hadj, he2, hnotX.1, hnscc, hnot⟩)
              · exact hnot hab
            rw [H.aboveEdges_eq_level_union k_lvl, Finset.mem_union] at habove
            have he_lvl : e ∈ H.level k_lvl := habove.resolve_right hnotX.2
            exact (WeightedDigraph.mem_inEdgesAt _ _ _).mpr ⟨he_lvl, he2⟩
          · simp [hX, hY]
    exact (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- Partition ΓV_prev v into X v, Y v, Z v (empty for v = s)
  have hXYZ_ex : ∀ v : V, ∃ X Y Z : Finset (Fin k),
      (v ≠ s → X ∪ Y ∪ Z = ΓV_prev v) ∧
      (v = s → X = ∅ ∧ Y = ∅ ∧ Z = ∅) ∧
      X.card ≤ criticalInDeg Gw H i v * i ∧
      Y.card ≤ (E_Y v).card * i ∧
      Z.card ≤ (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card * i := by
    intro v
    by_cases hvs : v = s
    · exact ⟨∅, ∅, ∅, fun h ↦ absurd hvs h, fun _ ↦ ⟨rfl, rfl, rfl⟩,
        by simp, by simp, by simp⟩
    · have hcard : (ΓV_prev v).card ≤ (E_X v).card * i + (E_Y v).card * i + (E_Z v).card * i := by
        have h1 := hinv.vert_card v hvs
        have h2 := hpart_card v
        have h3 : criticalInDeg Gw H k_lvl.1 v * i ≤
            ((E_X v).card + (E_Y v).card + (E_Z v).card) * i := Nat.mul_le_mul_right i h2
        calc (ΓV_prev v).card ≤ criticalInDeg Gw H k_lvl.1 v * i := h1
          _ ≤ ((E_X v).card + (E_Y v).card + (E_Z v).card) * i := h3
          _ = (E_X v).card * i + (E_Y v).card * i + (E_Z v).card * i := by ring
      obtain ⟨X, Y, Z, hun, hX, hY, hZ⟩ := exists_color_partition_three (ΓV_prev v) hcard
      refine ⟨X, Y, Z, fun _ ↦ hun, fun h ↦ absurd h hvs, ?_, hY, ?_⟩
      · rwa [criticalInDeg_eq]
      · exact hZ.trans (Nat.mul_le_mul_right i (Finset.card_le_card Finset.sdiff_subset))
  choose X Y Z hXYZ_un hXYZ_s hX_card hY_card hZ_card using hXYZ_ex
  -- Distribute Y v over E_Y v
  have hYdist_ex : ∀ v : V, ∃ assignY : V × V → Finset (Fin k),
      (∀ e, (assignY e).card ≤ i) ∧
      (∀ e ∉ E_Y v, assignY e = ∅) ∧
      (∀ c ∈ Y v, ∃ e ∈ E_Y v, c ∈ assignY e) := fun v ↦
    exists_color_distribution (Y v) (E_Y v) i (hY_card v)
  choose assignY hYcap hYout hYcov using hYdist_ex
  -- Step 2: Apply Lemma 5.3 (packingFlow_dichotomy) to every SCC C ∈ [G \ E_{>i}]
  let comps := sccs (deleteEdges G (H.aboveEdges i))
  by_cases hcutCase : ∃ C ∈ comps, ∃ Cstar ⊆ C, Cstar.Nonempty ∧ Gw.inCutSize Cstar < k ∧ s ∉ C
  · left
    obtain ⟨C, _, Cstar, hsub, hne, hlt, hsC⟩ := hcutCase
    have hsCstar : s ∉ Cstar := fun h ↦ hsC (hsub h)
    refine ⟨Cstarᶜ, Finset.mem_compl.mpr hsCstar, ?_, ?_⟩
    · intro hEq
      obtain ⟨v, hv⟩ := hne
      have : v ∈ Cstarᶜ := hEq ▸ Finset.mem_univ v
      exact (Finset.mem_compl.mp this) hv
    · rw [Gw.outCutSize_eq_inCutSize_compl, compl_compl]
      exact hlt
  · right
    -- Every SCC C enters the Flow Case of Lemma 5.3
    have hflow_all : ∀ C ∈ comps,
        ∃ paths : Fin (C.biUnion Z).card → SimplePath (Gw.induced C).digraph,
          (∀ a b, a ≠ b → ∀ e,
            e ∈ pathArcs (paths a).vertices → e ∉ pathArcs (paths b).vertices) ∧
          (∀ u : { x : V // x ∈ C },
            (Finset.univ.filter fun a ↦ (paths a).start = u).card ≤ criticalInDeg Gw H i u.1) ∧
          (∀ v : { x : V // x ∈ C },
            (Finset.univ.filter fun a ↦ (paths a).finish = v).card ≤
              i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v.1).card) := by
      intro C hC
      by_cases hsC : s ∈ C
      · have hsing : sccOf (deleteEdges G (H.aboveEdges i)) s = {s} := by
          simpa [H.levelSCC_eq, hGeq] using H.levelSCC_source_eq_singleton hnoInGw i
        have hC_eq : C = {s} := (sccOf_eq_of_mem_sccs hC hsC).symm.trans hsing
        have hZC : C.biUnion Z = ∅ := by simp [hC_eq, (hXYZ_s s rfl).2.2]
        have hcard0 : (C.biUnion Z).card = 0 := by rw [hZC, Finset.card_empty]
        refine ⟨fun a ↦ Fin.elim0 (hcard0 ▸ a), fun a ↦ Fin.elim0 (hcard0 ▸ a),
          fun _ ↦ by simp [hcard0], fun _ ↦ by simp [hcard0]⟩
      · have hZk : (C.biUnion Z).card ≤ k := by
          simpa using Finset.card_le_card (Finset.subset_univ (C.biUnion Z))
        have hZsnk : (C.biUnion Z).card ≤
            ∑ v ∈ C, i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card := by
          calc (C.biUnion Z).card
              ≤ ∑ v ∈ C, (Z v).card := Finset.card_biUnion_le
            _ ≤ ∑ v ∈ C, (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card * i :=
                Finset.sum_le_sum fun v _ ↦ hZ_card v
            _ = ∑ v ∈ C, i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card :=
                Finset.sum_congr rfl fun v _ ↦ Nat.mul_comm _ _
        rcases packingFlow_dichotomy G hloop H k_lvl hC hZk hZsnk with
            ⟨Cstar, hsub, hne, hlt⟩ | hflow
        · exact absurd ⟨C, hC, Cstar, hsub, hne, hlt, hsC⟩ hcutCase
        · exact hflow
    choose flowPaths hfp_disj hfp_src hfp_snk using hflow_all
    -- Index flowPaths by c ∈ C.biUnion Z via equivFin
    let pathOf (C : Finset V) (hC : C ∈ comps) (c : Fin k) (hc : c ∈ C.biUnion Z) :
        SimplePath (Gw.induced C).digraph :=
      flowPaths C hC ((C.biUnion Z).equivFin ⟨c, hc⟩)
    let leader (C : Finset V) (hC : C ∈ comps) (c : Fin k) (hc : c ∈ C.biUnion Z) :
        { w : V // w ∈ C } :=
      (pathOf C hC c hc).finish
    -- Verify leader capacity bound
    have hleader_cap : ∀ C (hC : C ∈ comps) (v : V),
        ((C.biUnion Z).attach.filter fun c ↦ (leader C hC c.1 c.2).1 = v).card ≤
          i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card := by
      intro C hC v
      by_cases hvC : v ∈ C
      · have h1 := hfp_snk C hC ⟨v, hvC⟩
        have hbij : ((C.biUnion Z).attach.filter fun c ↦ (leader C hC c.1 c.2).1 = v).card =
            (Finset.univ.filter fun a : Fin (C.biUnion Z).card ↦
              (flowPaths C hC a).finish = ⟨v, hvC⟩).card := by
          refine Finset.card_bij (fun c _ ↦ (C.biUnion Z).equivFin c) ?_ ?_ ?_
          · intro c hc
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
            exact (Finset.mem_filter.mp hc).2
          · intro c₁ _ c₂ _ h; exact (C.biUnion Z).equivFin.injective h
          · intro a ha
            refine ⟨(C.biUnion Z).equivFin.symm a,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩,
              Equiv.apply_symm_apply _ a⟩
            have hfin := (Finset.mem_filter.mp ha).2
            simpa [leader, pathOf] using congrArg Subtype.val hfin
        rw [hbij]; exact h1
      · have hemp : ((C.biUnion Z).attach.filter fun c ↦ (leader C hC c.1 c.2).1 = v) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hEq := (Finset.mem_filter.mp hc).2
          exact hvC (hEq ▸ (leader C hC c.1 c.2).2)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    -- Step 3: Build total chain demand D_i via Lemma 5.4 and route it via hrout
    have hZ_card' : ∀ v : V,
        (Z v).card ≤ i * (WeightedDigraph.inEdgesAt (H.level k_lvl) v).card := fun v ↦ by
      simpa [Nat.mul_comm] using hZ_card v
    obtain ⟨D_i, copyOf, hDi_cc, hDi_resp, _, hcopy_inj⟩ :=
      totalChainDemand_spec G hloop H k_lvl Z hZ_card' leader hleader_cap
    have hα_ge : (1 : ℝ) ≤ 3 * (i : ℝ) := by
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_pos k_lvl.1
      linarith
    have hDi_resp' : D_i.IsRespecting
        (fun v ↦ (3 * (i : ℝ)) * (Gw.inDeg (H.level k_lvl) v : ℝ)) := by
      simpa [i] using hDi_resp
    obtain ⟨R_i, hRi_cong⟩ := hrout.route G hloop (H.level k_lvl) (H.aboveEdges i) φ (3 * (i : ℝ))
      hφ_pos hφ_le hα_ge (hexp.level_expanding k_lvl) D_i hDi_cc hDi_resp'
    -- Assemble ΓV_new and ΓE_new
    have hlevelSCC_mem : ∀ v : V, H.levelSCC i v ∈ comps := fun v ↦ by
      rw [H.levelSCC_eq, hGeq]; exact sccOf_mem_sccs _ v
    let startColors (v : V) : Finset (Fin k) :=
      let Cv := H.levelSCC i v
      (Cv.biUnion Z).filter fun c ↦
        ∃ hc : c ∈ Cv.biUnion Z, (pathOf Cv (hlevelSCC_mem v) c hc).start.1 = v
    let ΓV_new (v : V) : Finset (Fin k) := X v ∪ startColors v
    let flowEdgeColors (e : V × V) : Finset (Fin k) :=
      Finset.univ.filter fun c : Fin k ↦
        ∃ (C : Finset V) (hC : C ∈ comps) (hc : c ∈ C.biUnion Z),
          e ∈ pathArcs (pathOf C hC c hc).liftInduced.vertices
    let routeEdgeColors (e : V × V) : Finset (Fin k) :=
      Finset.univ.filter fun c : Fin k ↦
        ∃ (C : Finset V) (hC : C ∈ comps) (hc : c ∈ C.biUnion Z) (a b : V)
          (hab : (a, b) ∈ chainDemandPairs (leader C hC c hc).1
            ((C.filter fun v ↦ c ∈ Z v).toList)),
          e ∈ pathArcs (R_i.path a b (copyOf C hC c hc a b hab)).vertices
    let ΓE_new (e : V × V) : Finset (Fin k) :=
      ΓE_prev e ∪ assignY e.2 e ∪ flowEdgeColors e ∪ routeEdgeColors e
    refine ⟨ΓE_new, ΓV_new, ?_, ?_, ?_⟩
    · -- Invariant 1: strong induction on topological order of [G \ E_{>i-1}]
      obtain ⟨ord, hord⟩ := exists_topologicalSCCOrder (deleteEdges G (H.aboveEdges k_lvl.1))
      have hind : ∀ (idx : ℕ) (hidx : idx < ord.length), ∀ v ∈ ord[idx], v ≠ s → ∀ c : Fin k,
          ∃ w ∈ H.levelSCC i v, c ∈ ΓV_new w ∧
            Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c ∈ ΓE_new (a, b)) w v := by
        intro idx
        induction idx using Nat.strongRecOn with
        | ind idx ih =>
          intro hidx v hv hvs c
          obtain ⟨u, hu_prev, hu_col, hreach_uv⟩ := hinv.reach v hvs c
          have hreach_uv_new : Relation.ReflTransGen
              (fun a b ↦ G.Adj a b ∧ c ∈ ΓE_new (a, b)) u v :=
            Relation.ReflTransGen.mono
              (fun _ _ h ↦ ⟨h.1, Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ h.2))⟩) _ _ hreach_uv
          have hu_in_Ci : u ∈ H.levelSCC i v :=
            H.levelSCC_subset_of_le (Nat.le_succ k_lvl.1) v hu_prev
          have hCi_eq : H.levelSCC i u = H.levelSCC i v := by
            rw [H.levelSCC_eq, H.levelSCC_eq, sccOf_eq_iff]
            exact sameSCC_symm ((mem_sccOf_iff _ v u).mp (H.levelSCC_eq i v ▸ hu_in_Ci))
          have hus : u ≠ s := by
            intro h
            have hv_mem : v ∈ H.levelSCC i v := H.levelSCC_eq i v ▸ self_mem_sccOf _ v
            rw [← hCi_eq, h, H.levelSCC_source_eq_singleton hnoInGw i] at hv_mem
            exact hvs (Finset.mem_singleton.mp hv_mem)
          have hmem_un : c ∈ X u ∪ Y u ∪ Z u := (hXYZ_un u hus).symm ▸ hu_col
          rcases Finset.mem_union.mp hmem_un with hXY | hZ
          · rcases Finset.mem_union.mp hXY with hX | hY
            · -- Case c ∈ X u
              exact ⟨u, hu_in_Ci, Finset.mem_union_left _ hX, hreach_uv_new⟩
            · -- Case c ∈ Y u
              obtain ⟨e, heEY, hceY⟩ := hYcov u c hY
              simp only [E_Y, Finset.mem_filter, WeightedDigraph.mem_edgeFinset, Gw,
                WeightedDigraph.unweighted_digraph] at heEY
              obtain ⟨hadj_e, rfl, he1_Ci, he1_notPrev, he_notAbove⟩ := heEY
              have he1_in_Civ : e.1 ∈ H.levelSCC i v := hCi_eq ▸ he1_Ci
              have he1_ns : e.1 ≠ s := by
                intro h
                have hEq2 : H.levelSCC i e.1 = H.levelSCC i v := by
                  rw [H.levelSCC_eq, H.levelSCC_eq, sccOf_eq_iff]
                  exact sameSCC_symm ((mem_sccOf_iff _ v e.1).mp (H.levelSCC_eq i v ▸ he1_in_Civ))
                have hv_mem : v ∈ H.levelSCC i v := H.levelSCC_eq i v ▸ self_mem_sccOf _ v
                rw [← hEq2, h, H.levelSCC_source_eq_singleton hnoInGw i] at hv_mem
                exact hvs (Finset.mem_singleton.mp hv_mem)
              -- e.1 lies in a strictly earlier SCC of [G \ E_{>i-1}]
              have hord_eq : ord[idx] = H.levelSCC k_lvl.1 v := by
                have hm : ord[idx] ∈ sccs (deleteEdges G (H.aboveEdges k_lvl.1)) :=
                  (hord.mem_iff _).mp (List.getElem_mem hidx)
                rw [H.levelSCC_eq, hGeq]
                exact (sccOf_eq_of_mem_sccs hm hv).symm
              have hprev_eq : H.levelSCC k_lvl.1 e.2 = H.levelSCC k_lvl.1 v := by
                rw [H.levelSCC_eq, H.levelSCC_eq, sccOf_eq_iff]
                exact sameSCC_symm ((mem_sccOf_iff _ v e.2).mp (H.levelSCC_eq k_lvl.1 v ▸ hu_prev))
              have he1_mem_ord : H.levelSCC k_lvl.1 e.1 ∈ ord := by
                rw [hord.mem_iff, H.levelSCC_eq, hGeq]; exact sccOf_mem_sccs _ e.1
              obtain ⟨idx', hidx', hidx'_eq⟩ := List.mem_iff_getElem.mp he1_mem_ord
              have hadj_del : (deleteEdges G (H.aboveEdges k_lvl.1)).Adj e.1 e.2 :=
                (deleteEdges_adj _ _ _ _).mpr ⟨hadj_e, he_notAbove⟩
              have hle : idx' ≤ idx := hord.le_of_adj hidx' hidx
                (hidx'_eq.symm ▸ (H.levelSCC_eq k_lvl.1 e.1 ▸ self_mem_sccOf _ e.1))
                (hord_eq.symm ▸ hu_prev) hadj_del
              have hne : idx' ≠ idx := by
                intro hEq
                have h1 : H.levelSCC k_lvl.1 e.1 = H.levelSCC k_lvl.1 v := by
                  rw [← hidx'_eq, ← hord_eq]; congr 1
                exact he1_notPrev
                  (hprev_eq ▸ h1 ▸ (H.levelSCC_eq k_lvl.1 e.1 ▸ self_mem_sccOf _ e.1))
              obtain ⟨w, hw_Ci1, hw_col, hreach_we1⟩ := ih idx' (Nat.lt_of_le_of_ne hle hne) hidx'
                e.1 (hidx'_eq.symm ▸ (H.levelSCC_eq k_lvl.1 e.1 ▸ self_mem_sccOf _ e.1)) he1_ns c
              have hCi1_eq : H.levelSCC i e.1 = H.levelSCC i v := by
                rw [H.levelSCC_eq, H.levelSCC_eq, sccOf_eq_iff]
                exact sameSCC_symm ((mem_sccOf_iff _ v e.1).mp (H.levelSCC_eq i v ▸ he1_in_Civ))
              have hstep_e : G.Adj e.1 e.2 ∧ c ∈ ΓE_new (e.1, e.2) :=
                ⟨hadj_e, Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ hceY))⟩
              exact ⟨w, hCi1_eq ▸ hw_Ci1, hw_col, (hreach_we1.tail hstep_e).trans hreach_uv_new⟩
          · -- Case c ∈ Z u: start(P) ↝ leader(P) along flow path, leader(P) ↝ u along chain
            let Cv := H.levelSCC i v
            have hCv : Cv ∈ comps := hlevelSCC_mem v
            have hc_ZC : c ∈ Cv.biUnion Z := Finset.mem_biUnion.mpr ⟨u, hu_in_Ci, hZ⟩
            let p := pathOf Cv hCv c hc_ZC
            let w0 := p.start.1
            have hw0_in : w0 ∈ Cv := p.start.2
            have hw0_col : c ∈ ΓV_new w0 := by
              refine Finset.mem_union_right _ ?_
              have hCv_w0 : H.levelSCC i w0 = Cv := by
                rw [H.levelSCC_eq, hGeq]
                exact sccOf_eq_of_mem_sccs hCv hw0_in
              simp only [startColors, Finset.mem_filter]
              refine ⟨hCv_w0.symm ▸ hc_ZC, hCv_w0.symm ▸ hc_ZC, ?_⟩
              have hpi : ∀ (C' : Finset V) (hC' : C' ∈ comps) (hEq : C' = Cv)
                  (hc' : c ∈ C'.biUnion Z),
                  (pathOf C' hC' c hc').start.1 = (pathOf Cv hCv c hc_ZC).start.1 := by
                rintro _ _ rfl _; rfl
              exact hpi (H.levelSCC i w0) _ hCv_w0 _
            -- Reachability w0 ↝ leader along p.liftInduced
            have hreach_flow : Relation.ReflTransGen
                (fun a b ↦ G.Adj a b ∧ c ∈ ΓE_new (a, b)) w0 (leader Cv hCv c hc_ZC).1 := by
              have h1 := reflTransGen_of_pathArcs (r := fun a b ↦ G.Adj a b ∧ c ∈ ΓE_new (a, b))
                (p := p.liftInduced.vertices) p.liftInduced.head?_eq_some_start
                p.liftInduced.getLast?_eq_some_finish
                (fun e he ↦ ⟨hGeq ▸ p.liftInduced.adj e he,
                  Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ c, Cv, hCv, hc_ZC, he⟩))⟩)
              simpa [w0, leader, p.liftInduced_start, p.liftInduced_finish] using h1
            -- Reachability leader ↝ u along chain routing paths
            have hu_bps : u ∈ (Cv.filter fun x ↦ c ∈ Z x).toList := by
              simp [Cv, hu_in_Ci, hZ]
            have hchain := chainDemandPairs_reach (leader := (leader Cv hCv c hc_ZC).1) hu_bps
            have hreach_lift : ∀ x y : V,
                Relation.ReflTransGen
                  (fun a b ↦ (a, b) ∈ chainDemandPairs (leader Cv hCv c hc_ZC).1
                    ((Cv.filter fun z ↦ c ∈ Z z).toList)) x y →
                Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c ∈ ΓE_new (a, b)) x y := by
              intro x y hxy
              induction hxy with
              | refl => exact .refl
              | @tail a b _ hab ih_c =>
                let rp := R_i.path a b (copyOf Cv hCv c hc_ZC a b hab)
                have hrp : Relation.ReflTransGen
                    (fun x y ↦ G.Adj x y ∧ c ∈ ΓE_new (x, y)) a b := by
                  have h1 := reflTransGen_of_pathArcs
                    (r := fun x y ↦ G.Adj x y ∧ c ∈ ΓE_new (x, y))
                    (p := rp.vertices) rp.head?_eq_some_start rp.getLast?_eq_some_finish
                    (fun e he ↦ ⟨rp.adj e he, Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ c, Cv, hCv, hc_ZC, a, b, hab, he⟩)⟩)
                  simpa [rp, R_i.start_eq, R_i.finish_eq] using h1
                exact ih_c.trans hrp
            have hreach_chain := hreach_lift _ _ hchain
            exact ⟨w0, hw0_in, hw0_col, (hreach_flow.trans hreach_chain).trans hreach_uv_new⟩
      intro v hvs c
      have hm : H.levelSCC k_lvl.1 v ∈ ord := by
        rw [hord.mem_iff, H.levelSCC_eq, hGeq]; exact sccOf_mem_sccs _ v
      obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hm
      exact hind idx hidx v (hidx_eq.symm ▸ (H.levelSCC_eq k_lvl.1 v ▸ self_mem_sccOf _ v)) hvs c
    · -- Invariant 2: |ΓV_new v| ≤ |X v| + |startColors v| ≤ Δ_i(v) * i + Δ_i(v) = Δ_i(v) * (i + 1)
      intro v _
      have hcard_un : (ΓV_new v).card ≤ (X v).card + (startColors v).card :=
        Finset.card_union_le _ _
      have hstart_le : (startColors v).card ≤ criticalInDeg Gw H i v := by
        let Cv := H.levelSCC i v
        have hCv : Cv ∈ comps := hlevelSCC_mem v
        have hvCv : v ∈ Cv := by dsimp only [Cv]; rw [H.levelSCC_eq]; exact self_mem_sccOf _ v
        have h1 := hfp_src Cv hCv ⟨v, hvCv⟩
        have hle : (startColors v).card ≤
            (Finset.univ.filter fun a : Fin (Cv.biUnion Z).card ↦
              (flowPaths Cv hCv a).start = ⟨v, hvCv⟩).card := by
          let f_map : { c : Fin k // c ∈ startColors v } → Fin (Cv.biUnion Z).card :=
            fun c ↦ (Cv.biUnion Z).equivFin ⟨c.1, (Finset.mem_filter.mp c.2).1⟩
          have hf_inj : Function.Injective f_map := fun a b h ↦
            Subtype.ext (congrArg (Subtype.val : { c : Fin k // c ∈ Cv.biUnion Z } → Fin k)
              ((Cv.biUnion Z).equivFin.injective h))
          calc (startColors v).card
              = (Finset.univ : Finset { c : Fin k // c ∈ startColors v }).card := by
                rw [Finset.card_univ, Fintype.card_coe]
            _ = (Finset.univ.image f_map).card := (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ (Finset.univ.filter fun a : Fin (Cv.biUnion Z).card ↦
                  (flowPaths Cv hCv a).start = ⟨v, hvCv⟩).card := by
                refine Finset.card_le_card fun a ha ↦ ?_
                obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
                obtain ⟨hc, hstart⟩ := (Finset.mem_filter.mp c.2).2
                exact hstart
        exact hle.trans h1
      have hXc := hX_card v
      calc (ΓV_new v).card ≤ (X v).card + (startColors v).card := hcard_un
        _ ≤ criticalInDeg Gw H i v * i + criticalInDeg Gw H i v := Nat.add_le_add hXc hstart_le
        _ = criticalInDeg Gw H i v * (i + 1) := by ring
    · -- Invariant 3: |ΓE_new e| ≤ 5(i-1)²(κ/φ) + i + 1 + 3i(κ/φ) ≤ 5 i² (κ/φ)
      intro a b hab
      have hcard_un : (ΓE_new (a, b)).card ≤
          (ΓE_prev (a, b)).card + (assignY b (a, b)).card +
            (flowEdgeColors (a, b)).card + (routeEdgeColors (a, b)).card := by
        calc (ΓE_new (a, b)).card
            ≤ (ΓE_prev (a, b) ∪ assignY b (a, b) ∪ flowEdgeColors (a, b)).card +
                (routeEdgeColors (a, b)).card := Finset.card_union_le _ _
          _ ≤ (ΓE_prev (a, b) ∪ assignY b (a, b)).card + (flowEdgeColors (a, b)).card +
                (routeEdgeColors (a, b)).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      -- flowEdgeColors (a, b) has card ≤ 1 (edge-disjoint paths inside unique SCC containing a, b)
      have hflow_le1 : (flowEdgeColors (a, b)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
        obtain ⟨C₁, hC₁, hc₁Z, he₁⟩ := (Finset.mem_filter.mp hc₁).2
        obtain ⟨C₂, hC₂, hc₂Z, he₂⟩ := (Finset.mem_filter.mp hc₂).2
        obtain ⟨ha₁, hb₁, he₁'⟩ := ((pathOf C₁ hC₁ c₁ hc₁Z).mem_pathArcs_liftInduced a b).mp he₁
        obtain ⟨ha₂, hb₂, he₂'⟩ := ((pathOf C₂ hC₂ c₂ hc₂Z).mem_pathArcs_liftInduced a b).mp he₂
        have hCeq : C₁ = C₂ :=
          (sccOf_eq_of_mem_sccs hC₁ ha₁).symm.trans (sccOf_eq_of_mem_sccs hC₂ ha₂)
        subst hCeq
        by_contra hne
        have hidx_ne : (C₁.biUnion Z).equivFin ⟨c₁, hc₁Z⟩ ≠ (C₁.biUnion Z).equivFin ⟨c₂, hc₂Z⟩ :=
          fun h ↦ hne (congrArg Subtype.val ((C₁.biUnion Z).equivFin.injective h))
        exact hfp_disj C₁ hC₁ _ _ hidx_ne (⟨a, ha₁⟩, ⟨b, hb₁⟩) he₁' he₂'
      -- routeEdgeColors (a, b) has card ≤ R_i.edgeLoad a b
      have hroute_le : (routeEdgeColors (a, b)).card ≤ R_i.edgeLoad a b := by
        let Slot := Σ uv : V × V, Fin (D_i.mult uv.1 uv.2)
        let activeSlots : Finset Slot :=
          Finset.univ.filter fun sl ↦ (a, b) ∈ pathArcs (R_i.path sl.1.1 sl.1.2 sl.2).vertices
        have hactive_eq : activeSlots.card = R_i.edgeLoad a b := by
          rw [R_i.edgeLoad_eq, Finset.card_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.card_filter]
        rw [← hactive_eq]
        -- Map each c ∈ routeEdgeColors (a, b) injectively into activeSlots via copyOf
        have hex_slot : ∀ c ∈ routeEdgeColors (a, b),
            ∃ (C : Finset V) (hC : C ∈ comps) (hc : c ∈ C.biUnion Z) (u v : V)
              (huv : (u, v) ∈ chainDemandPairs (leader C hC c hc).1
                ((C.filter fun x ↦ c ∈ Z x).toList)),
              (a, b) ∈ pathArcs (R_i.path u v (copyOf C hC c hc u v huv)).vertices :=
          fun c hc ↦ (Finset.mem_filter.mp hc).2
        let f_slot : { c : Fin k // c ∈ routeEdgeColors (a, b) } → Slot := fun c ↦
          let h1 := hex_slot c.1 c.2
          let h4 := h1.choose_spec.choose_spec.choose_spec
          ⟨(h4.choose, h4.choose_spec.choose),
            copyOf h1.choose h1.choose_spec.choose c.1 h1.choose_spec.choose_spec.choose
              h4.choose h4.choose_spec.choose h4.choose_spec.choose_spec.choose⟩
        have hf_inj : Function.Injective f_slot := by
          rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
          have huvEq : (f_slot ⟨c₁, hc₁⟩).1 = (f_slot ⟨c₂, hc₂⟩).1 := congrArg Sigma.fst hEq
          have hpair : ∀ {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
              {x₁ : Fin (D_i.mult u₁ v₁)} {x₂ : Fin (D_i.mult u₂ v₂)},
              (⟨(u₁, v₁), x₁⟩ : Slot) = ⟨(u₂, v₂), x₂⟩ →
              ∀ C₁ hC₁ hc₁Z huv₁ C₂ hC₂ hc₂Z huv₂,
                x₁ = copyOf C₁ hC₁ c₁ hc₁Z u₁ v₁ huv₁ →
                x₂ = copyOf C₂ hC₂ c₂ hc₂Z u₂ v₂ huv₂ → c₁ = c₂ := by
            rintro u v _ _ rfl rfl _ _ hS C₁ hC₁ hc₁Z huv₁ C₂ hC₂ hc₂Z huv₂ rfl rfl
            exact (hcopy_inj u v C₁ hC₁ c₁ hc₁Z huv₁ C₂ hC₂ c₂ hc₂Z huv₂
              (eq_of_heq (Sigma.mk.inj hS).2)).2
          exact Subtype.ext (hpair (congrArg Prod.fst huvEq) (congrArg Prod.snd huvEq) hEq
            _ _ _ _ _ _ _ _ rfl rfl)
        calc (routeEdgeColors (a, b)).card
            = (Finset.univ : Finset { c : Fin k // c ∈ routeEdgeColors (a, b) }).card := by
              rw [Finset.card_univ, Fintype.card_coe]
          _ = (Finset.univ.image f_slot).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ activeSlots.card := by
              refine Finset.card_le_card fun sl hsl ↦ ?_
              obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hsl
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hex_slot c.1 c.2).choose_spec.choose_spec.choose_spec
                  |>.choose_spec.choose_spec.choose_spec⟩
      have h1 := hinv.edge_card a b hab
      have h2 : ((assignY b (a, b)).card : ℝ) ≤ (i : ℝ) := by exact_mod_cast hYcap b (a, b)
      have h3 : ((flowEdgeColors (a, b)).card : ℝ) ≤ 1 := by exact_mod_cast hflow_le1
      have h4 : ((routeEdgeColors (a, b)).card : ℝ) ≤ 3 * (i : ℝ) * (κ_val / φ) := by
        have hc := (IntegralRouting.hasCongestion_iff R_i _).mp hRi_cong a b hab
        have hr : ((routeEdgeColors (a, b)).card : ℝ) ≤ (R_i.edgeLoad a b : ℝ) :=
          Nat.cast_le.mpr hroute_le
        have hrew : κ_val * (3 * (i : ℝ)) / φ = 3 * (i : ℝ) * (κ_val / φ) := by ring
        linarith
      have hcard_real : ((ΓE_new (a, b)).card : ℝ) ≤
          ((ΓE_prev (a, b)).card : ℝ) + ((assignY b (a, b)).card : ℝ) +
          ((flowEdgeColors (a, b)).card : ℝ) + ((routeEdgeColors (a, b)).card : ℝ) := by
        exact_mod_cast hcard_un
      have hi_cast : (i : ℝ) = (k_lvl.1 : ℝ) + 1 := by simp [i]
      have hk_nn : (0 : ℝ) ≤ (k_lvl.1 : ℝ) := Nat.cast_nonneg _
      have hκφ' : 1 ≤ κ_val / φ := hκφ
      push_cast
      nlinarith

end LevelStep

/-! ### Theorem 5.2 (`thm:ArboPackingDetailed`) and Theorem 1.2 (`thm:pack`) -/

section MainPackingTheorems

/-- Explicit congestion bound `⌊5 L² (κ / φ) + L + 1⌋` achieved by Theorem 5.2 for an `L`-level
`φ`-expanding hierarchy and expander-routing overhead `κ`. -/
noncomputable def packingCongestionBound (L : ℕ) (φ κ_val : ℝ) : ℕ :=
  Nat.floor (5 * (L : ℝ) ^ 2 * (κ_val / φ) + (L : ℝ) + 1)

/-- **Theorem 5.2 (`thm:ArboPackingDetailed`, `main.tex:471–479`)**: given a loopless digraph
`G = (V, E)` on `n` vertices, source `s`, parameter `k : ℕ`, and `DirectedExpanderRoutingProp κ`
with `1 ≤ κ(n)`, there exists either:
* a `k`-arborescence packing rooted at `s` with congestion at most
  `packingCongestionBound (⌊log₂(n²)⌋ + 1) (edPhi n 1) (κ n)` (`= O(κ(n) · log⁴ n)`), certifying
  `k ≤ γ · λ_s(G)`, or
* a cut `(S, V \ S)` with `s ∈ S ⊊ V` and `|E^+(S)| < k`, certifying that no edge-disjoint
  `k`-arborescence packing exists in `G`. -/
theorem arborescencePacking_detailed.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    (s : V) (k : ℕ) {κ : ℕ → ℝ} (hrout : DirectedExpanderRoutingProp.{u} κ)
    (hκ_ge1 : 1 ≤ κ (Fintype.card V)) :
    (∃ Ts : Fin k → Digraph V,
        IsArborescencePacking G s k
          (packingCongestionBound (Nat.log 2 (Fintype.card V * Fintype.card V) + 1)
            (edPhi (Fintype.card V) 1) (κ (Fintype.card V))) Ts) ∨
    (∃ S : Finset V, s ∈ S ∧ S ≠ Finset.univ ∧
        (WeightedDigraph.unweighted G hloop).outCutSize S < k ∧
        ¬ ∃ Ts : Fin k → Digraph V, IsArborescencePacking G s k 1 Ts) := by
  classical
  -- Delete incoming edges to s without affecting outCutSize S (for s ∈ S) or arborescence packings
  let G' : Digraph V := ⟨fun u v ↦ G.Adj u v ∧ v ≠ s⟩
  have hloop' : ∀ v, ¬ G'.Adj v v := fun v h ↦ hloop v h.1
  have hnoIn' : ∀ u, ¬ G'.Adj u s := fun _ h ↦ h.2 rfl
  have hG'_le : G' ≤ G := fun _ _ h ↦ h.1
  have houtCut_eq : ∀ S : Finset V, s ∈ S →
      (WeightedDigraph.unweighted G' hloop').outCutSize S =
        (WeightedDigraph.unweighted G hloop).outCutSize S := by
    intro S hsS
    rw [WeightedDigraph.outCutSize_eq, WeightedDigraph.outCutSize_eq,
      WeightedDigraph.unweighted_edgeWeight_eq_card G' hloop'
        (fun e he ↦ (WeightedDigraph.mem_edgeFinset _ e).mpr
          ((WeightedDigraph.mem_outEdges _ S e).mp he).1),
      WeightedDigraph.unweighted_edgeWeight_eq_card G hloop
        (fun e he ↦ (WeightedDigraph.mem_edgeFinset _ e).mpr
          ((WeightedDigraph.mem_outEdges _ S e).mp he).1)]
    congr 1; ext e
    simp only [WeightedDigraph.mem_outEdges, WeightedDigraph.unweighted_digraph, G']
    exact ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun hs ↦ h3 (hs ▸ hsS)⟩, h2, h3⟩⟩
  -- Construct expander hierarchy H of G' with L ≤ ⌊log₂(n²)⌋ + 1 and φ = edPhi n 1 ≤ 1
  obtain ⟨L, H, _, hL_le, hexp⟩ := exists_expanderHierarchy_unweighted G' hloop'
  let φ := edPhi (Fintype.card V) 1
  have hφ_pos : 0 < φ := edPhi_pos (Fintype.card V) 1
  have hφ_le1 : φ ≤ 1 := by
    dsimp only [φ]
    rw [edPhi_eq, edPsi_eq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (1 : ℝ)) :=
      Real.log_le_log (by norm_num) (by nlinarith [sq_nonneg (Fintype.card V : ℝ)])
    have hlog_n : 0 ≤ Real.log (1 + (Fintype.card V : ℝ)) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _])
    have hpsi_le :
        Real.log 2 / (4 * Real.log (2 + 2 * (Fintype.card V : ℝ) ^ 2 * (1 : ℝ))) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    rw [div_le_one (by linarith)]
    linarith
  have hκφ : 1 ≤ κ (Fintype.card V) / φ := by
    rw [le_div_iff₀ hφ_pos]; linarith
  -- Iterate levels 0 → 1 → ... → L
  have hiter : ∀ m ≤ L,
      (∃ S : Finset V, s ∈ S ∧ S ≠ Finset.univ ∧
          (WeightedDigraph.unweighted G' hloop').outCutSize S < k) ∨
      (∃ ΓE ΓV, LevelInvariants G' hloop' s H φ (κ (Fintype.card V)) k m ΓE ΓV) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact baseCase_invariants_or_smallCut G' hloop' s H φ (κ (Fintype.card V)) k
    | succ m ih =>
      intro hm
      rcases ih (by omega) with hcut | ⟨ΓE, ΓV, hinv⟩
      · exact Or.inl hcut
      · exact levelStep_invariants_or_smallCut G' hloop' hnoIn' H hexp hφ_le1 hrout hκφ
          ⟨m, hm⟩ hinv
  rcases hiter L le_rfl with ⟨S, hsS, hproper, hsmall⟩ | ⟨ΓE, ΓV, hinv⟩
  · right
    rw [houtCut_eq S hsS] at hsmall
    exact ⟨S, hsS, hproper, hsmall,
      not_exists_unit_arborescencePacking_of_small_cut hloop hsS hproper hsmall⟩
  · left
    obtain ⟨Γ, hreach, hcong⟩ := endingCase_coloring_of_topInvariants G' hloop' hnoIn' H hinv
    let γ_max := packingCongestionBound (Nat.log 2 (Fintype.card V * Fintype.card V) + 1)
      φ (κ (Fintype.card V))
    have hcong_nat : ∀ a b : V, G'.Adj a b → (Γ (a, b)).card ≤ γ_max := by
      intro a b hab
      have h1 := hcong a b hab
      have hL_real : (L : ℝ) ≤ ((Nat.log 2 (Fintype.card V * Fintype.card V) + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hL_le
      have hratio_nn : 0 ≤ κ (Fintype.card V) / φ := by linarith
      have hsq : (L : ℝ) ^ 2 ≤
          ((Nat.log 2 (Fintype.card V * Fintype.card V) + 1 : ℕ) : ℝ) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (L : ℝ) from Nat.cast_nonneg L]
      have hbound : ((Γ (a, b)).card : ℝ) ≤
          5 * ((Nat.log 2 (Fintype.card V * Fintype.card V) + 1 : ℕ) : ℝ) ^ 2 *
            (κ (Fintype.card V) / φ) +
          ((Nat.log 2 (Fintype.card V * Fintype.card V) + 1 : ℕ) : ℝ) + 1 := by
        nlinarith
      exact Nat.le_floor hbound
    obtain ⟨Ts, hpack'⟩ := exists_arborescencePacking_of_coloring G' s k γ_max Γ hreach hcong_nat
    exact ⟨Ts, fun i _ _ h ↦ hG'_le (hpack'.subdigraph i h), hpack'.isOutArb, hpack'.congestion⟩

/-- **Theorem 1.2 (`thm:pack`, conditional on `conj:ExpanderRouting`, `main.tex:223–231`)**:
assuming `DirectedExpanderRoutingProp κ` with `1 ≤ κ(n)`, either `G` admits a `k`-arborescence
packing with congestion `γ = packingCongestionBound (⌊log₂(n²)⌋ + 1) (edPhi n 1) (κ n)` (which
certifies `k ≤ γ · λ_s(G)` when `n ≥ 2`), or `G` has a cut `s ∈ S ⊊ V` with `|E^+(S)| < k`
certifying that no edge-disjoint `k`-arborescence packing exists. -/
theorem arborescencePacking_or_smallCut.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    (s : V) (hcard : 2 ≤ Fintype.card V) (k : ℕ)
    {κ : ℕ → ℝ} (hrout : DirectedExpanderRoutingProp.{u} κ)
    (hκ_ge1 : 1 ≤ κ (Fintype.card V)) :
    (∃ Ts : Fin k → Digraph V,
        IsArborescencePacking G s k
          (packingCongestionBound (Nat.log 2 (Fintype.card V * Fintype.card V) + 1)
            (edPhi (Fintype.card V) 1) (κ (Fintype.card V))) Ts ∧
        k ≤ packingCongestionBound (Nat.log 2 (Fintype.card V * Fintype.card V) + 1)
          (edPhi (Fintype.card V) 1) (κ (Fintype.card V)) *
          (WeightedDigraph.unweighted G hloop).rootedMinCut s) ∨
    (∃ S : Finset V, s ∈ S ∧ S ≠ Finset.univ ∧
        (WeightedDigraph.unweighted G hloop).outCutSize S < k ∧
        ¬ ∃ Ts : Fin k → Digraph V, IsArborescencePacking G s k 1 Ts) := by
  rcases arborescencePacking_detailed G hloop s k hrout hκ_ge1 with ⟨Ts, hpack⟩ | hcut
  · exact Or.inl ⟨Ts, hpack, rootedMinCut_mul_congestion_ge hloop hpack hcard⟩
  · exact Or.inr hcut

/-- **Theorem 1.2 (`thm:pack`, unconditional combinatorial corollary under standard Lean axioms)**:
discharging `DirectedExpanderRoutingProp` via `directedExpanderRouting_holds_log`, every loopless
digraph `G` on `n ≥ 2` vertices admits either a `k`-arborescence packing with congestion
`γ = packingCongestionBound (⌊log₂(n²)⌋ + 1) (edPhi n 1) (2 + 2 · ln(n² + 1))` (`= O(log⁵ n)`)
certifying `k ≤ γ · λ_s(G)`, or a cut `(S, V \ S)` with `|E^+(S)| < k` certifying non-existence of
an edge-disjoint `k`-arborescence packing. -/
theorem arborescencePacking_or_smallCut_unconditional.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    (s : V) (hcard : 2 ≤ Fintype.card V) (k : ℕ) :
    (∃ Ts : Fin k → Digraph V,
        IsArborescencePacking G s k
          (packingCongestionBound (Nat.log 2 (Fintype.card V * Fintype.card V) + 1)
            (edPhi (Fintype.card V) 1) (2 + 2 * Real.log ((Fintype.card V : ℝ) ^ 2 + 1))) Ts ∧
        k ≤ packingCongestionBound (Nat.log 2 (Fintype.card V * Fintype.card V) + 1)
          (edPhi (Fintype.card V) 1) (2 + 2 * Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) *
          (WeightedDigraph.unweighted G hloop).rootedMinCut s) ∨
    (∃ S : Finset V, s ∈ S ∧ S ≠ Finset.univ ∧
        (WeightedDigraph.unweighted G hloop).outCutSize S < k ∧
        ¬ ∃ Ts : Fin k → Digraph V, IsArborescencePacking G s k 1 Ts) := by
  have hκ1 : 1 ≤ 2 + 2 * Real.log ((Fintype.card V : ℝ) ^ 2 + 1) := by
    have hlog : 0 ≤ Real.log ((Fintype.card V : ℝ) ^ 2 + 1) :=
      Real.log_nonneg (by nlinarith [sq_nonneg (Fintype.card V : ℝ)])
    linarith
  exact arborescencePacking_or_smallCut G hloop s hcard k directedExpanderRouting_holds_log hκ1

end MainPackingTheorems

/-! ### Unconditional Non-Degenerate Joint Witness -/

section NonVacuityWitness

/-- Unconditional non-degenerate joint non-vacuity witness on `K₄` (`Fin 4`, `s = 0`, `k = 2`):
every proper cut separating `0` has `|E^+(S)| ≥ 3 > 2`, so
`arborescencePacking_or_smallCut_unconditional` takes the packing branch and produces a genuine
`2`-arborescence packing rooted at `0`. -/
theorem witness_arborescencePacking_nonvacuous :
    ∃ Ts : Fin 2 → Digraph (Fin 4),
      IsArborescencePacking ⟨fun u v : Fin 4 ↦ u ≠ v⟩ 0 2
        (packingCongestionBound (Nat.log 2 (Fintype.card (Fin 4) * Fintype.card (Fin 4)) + 1)
          (edPhi (Fintype.card (Fin 4)) 1)
          (2 + 2 * Real.log ((Fintype.card (Fin 4) : ℝ) ^ 2 + 1))) Ts := by
  let K4 : Digraph (Fin 4) := ⟨fun u v ↦ u ≠ v⟩
  have : DecidableRel K4.Adj := fun u v ↦ by dsimp only [K4]; infer_instance
  have hloop4 : ∀ v : Fin 4, ¬ K4.Adj v v := fun _ h ↦ h rfl
  have h := arborescencePacking_or_smallCut_unconditional K4 hloop4 0 (by decide) 2
  rcases h with ⟨Ts, hpack, _⟩ | ⟨S, hs, hproper, hsmall, _⟩
  · exact ⟨Ts, hpack⟩
  · exfalso
    let Gw4 := WeightedDigraph.unweighted K4 hloop4
    have hcard_eq : Gw4.outCutSize S = (Gw4.outEdges S).card := by
      rw [Gw4.outCutSize_eq]
      exact WeightedDigraph.unweighted_edgeWeight_eq_card K4 hloop4
        (fun e he ↦ (Gw4.mem_edgeFinset e).mpr ((Gw4.mem_outEdges S e).mp he).1)
    rw [show (WeightedDigraph.unweighted K4 hloop4).outCutSize S =
      (Gw4.outEdges S).card from hcard_eq] at hsmall
    -- Every proper S ∋ 0 in K₄ has |S| ≥ 1 and |Sᶜ| ≥ 1, so |E^+(S)| = |S| * |Sᶜ| ≥ 3
    have hprod : (Gw4.outEdges S).card = S.card * Sᶜ.card := by
      have hEq : Gw4.outEdges S = S ×ˢ Sᶜ := by
        ext ⟨u, v⟩
        simp only [Gw4, WeightedDigraph.mem_outEdges, WeightedDigraph.unweighted_digraph,
          K4, Finset.mem_product, Finset.mem_compl]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (h ▸ h1), h1, h2⟩⟩
      rw [hEq, Finset.card_product]
    rw [hprod] at hsmall
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, hs⟩
    have hSc_pos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr
      (by rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hproper)
    have hsum : S.card + Sᶜ.card = 4 := by
      have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; exact this
    nlinarith

end NonVacuityWitness

end Papers.arxiv_2512_05300
