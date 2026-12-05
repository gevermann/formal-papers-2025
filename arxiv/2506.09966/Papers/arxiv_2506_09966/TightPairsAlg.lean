module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Balcázar, "Tight Paths and Tight
   Pairs in Weighted Directed Graphs", arXiv:2506.09966, https://arxiv.org/abs/2506.09966.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2506_09966.Correspondence

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-First Algorithms for Tight Pairs in Vertex-Weighted Graphs (Section 4)

This module formalizes Section 4 ("Tight pairs revisited") of José Luis Balcázar,
*Tight Paths and Tight Pairs in Weighted Directed Graphs* (`arXiv:2506.09966`), including
Algorithm 3 (`\label{a:tightpairsnaive}`, `main.tex` L1049–1085), Algorithm 4
(`\label{a:tightpairs}`, `main.tex` L1106–1142), and their correctness theorem (Subsection 4.1,
Theorem 20, `main.tex` L1177–1199).

Both algorithms terminate unconditionally on any finite strictly vertex-weighted directed graph
via a well-founded rank potential derived from the strict weight ordering, requiring no fuel.

## Main definitions

* `Papers.arxiv_2506_09966.TightPairsNaiveState`, `tightPairsNaiveStep`, `tightPairsNaiveRun`,
  `tightPairsNaiveAlg`, `tightPairsNaiveAllAlg`: Algorithm 3 (`\label{a:tightpairsnaive}`,
  `main.tex` L1049–1085) storing `(vertex, distance)` pairs on the stack.
* `Papers.arxiv_2506_09966.TightPairsState`, `tightPairsStep`, `tightPairsRun`,
  `tightPairsAlg`, `tightPairsAllAlg`: Algorithm 4 (`\label{a:tightpairs}`, `main.tex`
  L1106–1142) computing path distances on the fly as `w(v) - w(root)`.

## Main results

* `Papers.arxiv_2506_09966.tightPairsNaiveAlg_correct` and `tightPairsNaiveAllAlg_correct`:
  correctness of Algorithm 3 (`main.tex` L1172–1180).
* `Papers.arxiv_2506_09966.tightPairsAlg_correct` and `tightPairsAllAlg_correct`: Theorem 20
  (`main.tex` L1177–1199), correctness of Algorithm 4.
-/

public section

namespace Papers.arxiv_2506_09966

open Relation

/-! ### Acyclic rank termination measure -/

section RankPotential

private noncomputable def vertexRank {V : Type*} [Fintype V]
    (G : VertexWeightedDigraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u ↦ G.weight v < G.weight u).card

private theorem vertexRank_lt_of_adj {V : Type*} [Fintype V] (G : VertexWeightedDigraph V)
    {v u : V} (h : G.Adj v u) : vertexRank G u < vertexRank G v := by
  classical
  unfold vertexRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.weight_strictMono h⟩, ?_⟩
    simp
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, (G.weight_strictMono h).trans hw.2⟩

private noncomputable def rankPotential {V : Type*} [Fintype V]
    (M : ℕ) (G : VertexWeightedDigraph V) (stack : List V) : ℕ :=
  (stack.map fun v ↦ (M + 1) ^ vertexRank G v).sum

private theorem list_sum_le_length_mul_nat {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have ht : t.sum ≤ t.length * B := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem rankPotential_push_lt {V : Type*} [Fintype V] (G : VertexWeightedDigraph V)
    {M : ℕ} {v : V} {pushed rest : List V} (hlen : pushed.length ≤ M)
    (hadj : ∀ u ∈ pushed, G.Adj v u) :
    rankPotential M G (pushed.reverse ++ rest) < rankPotential M G (v :: rest) := by
  have hlhs : rankPotential M G (pushed.reverse ++ rest) =
      rankPotential M G pushed + rankPotential M G rest := by
    simp [rankPotential, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
  have hrhs : rankPotential M G (v :: rest) =
      (M + 1) ^ vertexRank G v + rankPotential M G rest := by
    simp [rankPotential]
  rw [hlhs, hrhs]
  suffices hlt : rankPotential M G pushed < (M + 1) ^ vertexRank G v by omega
  cases hp : pushed with
  | nil =>
    simp [rankPotential]
  | cons u₀ us =>
    have hlt₀ : vertexRank G u₀ < vertexRank G v :=
      vertexRank_lt_of_adj G (hadj u₀ (by rw [hp]; exact List.mem_cons_self ..))
    set b := vertexRank G v - 1
    have hb : vertexRank G v = b + 1 := by omega
    have hbound : ∀ x ∈ (u₀ :: us).map (fun u ↦ (M + 1) ^ vertexRank G u), x ≤ (M + 1) ^ b := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have hlt_u : vertexRank G u < vertexRank G v := vertexRank_lt_of_adj G (hadj u (hp ▸ hu))
      exact Nat.pow_le_pow_right (Nat.succ_pos M) (by omega)
    have hsum : rankPotential M G (u₀ :: us) ≤ (u₀ :: us).length * (M + 1) ^ b := by
      simpa [rankPotential, List.length_map] using list_sum_le_length_mul_nat hbound
    have hlen' : (u₀ :: us).length ≤ M := hp ▸ hlen
    calc
      rankPotential M G (u₀ :: us) ≤ (u₀ :: us).length * (M + 1) ^ b := hsum
      _ ≤ M * (M + 1) ^ b := Nat.mul_le_mul_right _ hlen'
      _ < (M + 1) * (M + 1) ^ b :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M) (Nat.pow_pos (Nat.succ_pos M))
      _ = (M + 1) ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = (M + 1) ^ vertexRank G v := by rw [hb]

/-- Reachability along `G.Adj` from `root` to `v` with `w(v) - w(root) ≤ γ` stays inside any
seen set `S` containing `root` and closed under `≤ γ`-bounded outgoing edges. -/
private theorem mem_seen_of_reachable_le {V : Type*} (G : VertexWeightedDigraph V)
    {root : V} {γ : ℝ} {S : Finset V} (hroot : root ∈ S)
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → G.weight y - G.weight root ≤ γ → y ∈ S)
    {v : V} (hreach : ReflTransGen G.Adj root v) (hle : G.weight v - G.weight root ≤ γ) :
    v ∈ S := by
  induction hreach with
  | refl => exact hroot
  | @tail x y hrx hxy ih =>
    have hwy : G.weight x ≤ G.weight y := (G.weight_strictMono hxy).le
    have hx_mem : x ∈ S := ih (by linarith)
    exact hclosed x hx_mem y hxy hle

end RankPotential

/-! ### Algorithm 3 (`a:tightpairsnaive`, `main.tex` L1049–1085) -/

/-- State of the `while` loop in Algorithm 3 (`main.tex` L1059–1078). -/
@[ext]
structure TightPairsNaiveState (V : Type*) where
  /-- Stack of `(vertex, distanceFromRoot)` entries awaiting expansion. -/
  stack : List (V × ℝ)
  /-- Set `S` of seen (popped) vertices. -/
  seen : Finset V
  /-- Accumulated set `R` of tight pairs starting at the root. -/
  results : Finset (V × V)

section TightPairsNaiveAlgorithm

/-- Initial state of Algorithm 3 (`main.tex` L1059–1060). -/
def tightPairsNaiveInit {V : Type*} (root : V) : TightPairsNaiveState V :=
  ⟨[(root, 0)], ∅, ∅⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One iteration of the `while` loop of Algorithm 3 (`main.tex` L1062–1078). -/
noncomputable def tightPairsNaiveStep (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPairsNaiveState V) :
    TightPairsNaiveState V := by
  classical
  exact match st.stack with
  | [] => st
  | (v, d) :: rest =>
    let seen' := insert v st.seen
    let extSuccs := verts.filter fun u ↦ G.Adj v u ∧ d + G.toWeightedDigraph.cost v u ≤ γ
    let mayextend := !extSuccs.isEmpty
    let toPush := (extSuccs.filter fun u ↦ u ∉ seen').map
      fun u ↦ (u, d + G.toWeightedDigraph.cost v u)
    let results' :=
      if !mayextend ∧ (γ : WithTop ℝ) < G.toWeightedDigraph.minPredCost root + (d : WithTop ℝ) then
        insert (root, v) st.results
      else st.results
    ⟨toPush.reverse ++ rest, seen', results'⟩

private theorem rankPotential_tightPairsNaiveStep_lt (G : VertexWeightedDigraph V)
    [DecidableRel G.Adj] (root : V) (γ : ℝ) (verts : List V)
    (st : TightPairsNaiveState V) (hne : st.stack ≠ []) :
    rankPotential verts.length G ((tightPairsNaiveStep G root γ verts st).stack.map Prod.fst) <
      rankPotential verts.length G (st.stack.map Prod.fst) := by
  classical
  cases hstack : st.stack with
  | nil => exact absurd hstack hne
  | cons head rest =>
    rcases head with ⟨v, d⟩
    simp only [tightPairsNaiveStep, hstack]
    set seen' := insert v st.seen
    set extSuccs := verts.filter fun u ↦ G.Adj v u ∧ d + G.toWeightedDigraph.cost v u ≤ γ
    set toPushV := extSuccs.filter fun u ↦ u ∉ seen'
    set toPush := toPushV.map fun u ↦ (u, d + G.toWeightedDigraph.cost v u)
    have hmap : (toPush.reverse ++ rest).map Prod.fst = toPushV.reverse ++ rest.map Prod.fst := by
      simp [toPush, List.map_append, List.map_reverse, Function.comp_def]
    rw [hmap, List.map_cons]
    apply rankPotential_push_lt G
    · exact (List.length_filter_le ..).trans (List.length_filter_le ..)
    · intro u hu
      have hu_ext : u ∈ extSuccs := (List.mem_filter.mp hu).1
      exact ((List.mem_filter.mp hu_ext).2 |> of_decide_eq_true).1

/-- Well-founded execution of the `while` loop of Algorithm 3 (`main.tex` L1062–1078). -/
noncomputable def tightPairsNaiveRun (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPairsNaiveState V) :
    TightPairsNaiveState V :=
  if st.stack = [] then st
  else tightPairsNaiveRun G root γ verts (tightPairsNaiveStep G root γ verts st)
termination_by rankPotential verts.length G (st.stack.map Prod.fst)
decreasing_by exact rankPotential_tightPairsNaiveStep_lt G root γ verts st (by assumption)

/-- **Algorithm 3 (`a:tightpairsnaive`, `main.tex` L1049–1085)**: Set `R` of tight pairs starting
at `root` computed via DFS with distances stored on the stack. -/
noncomputable def tightPairsNaiveAlg (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) : Finset (V × V) :=
  (tightPairsNaiveRun G root γ verts (tightPairsNaiveInit root)).results

/-- Running Algorithm 3 from every vertex as root yields all tight pairs in `G`. -/
noncomputable def tightPairsNaiveAllAlg (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (γ : ℝ) (verts : List V) : Finset (V × V) :=
  Finset.univ.biUnion fun root ↦ tightPairsNaiveAlg G root γ verts

private theorem tightPairsNaiveRun_invariant (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) {P : TightPairsNaiveState V → Prop}
    (hstep : ∀ st, st.stack ≠ [] → P st → P (tightPairsNaiveStep G root γ verts st)) :
    ∀ st, P st →
      P (tightPairsNaiveRun G root γ verts st) ∧
        (tightPairsNaiveRun G root γ verts st).stack = [] := by
  intro st hst
  induction hpot : rankPotential verts.length G (st.stack.map Prod.fst)
      using Nat.strong_induction_on generalizing st with
  | _ n ih =>
    rw [tightPairsNaiveRun]
    split_ifs with hempty
    · exact ⟨hst, hempty⟩
    · have hlt := rankPotential_tightPairsNaiveStep_lt G root γ verts st hempty
      rw [hpot] at hlt
      exact ih _ hlt _ (hstep st hempty hst) rfl

/-- Loop invariant for Algorithm 3 (`main.tex` §4.1). -/
def TightPairsNaiveInv (G : VertexWeightedDigraph V) (root : V) (γ : ℝ)
    (st : TightPairsNaiveState V) : Prop :=
  (∀ e ∈ st.stack, ReflTransGen G.Adj root e.1 ∧
      e.2 = G.weight e.1 - G.weight root ∧ e.2 ≤ γ) ∧
  (∀ v ∈ st.seen, ReflTransGen G.Adj root v ∧ G.weight v - G.weight root ≤ γ) ∧
  (root ∈ st.seen ∨ root ∈ st.stack.map Prod.fst) ∧
  (∀ v ∈ st.seen, ∀ u, G.Adj v u → G.weight u - G.weight root ≤ γ →
      u ∈ st.seen ∨ u ∈ st.stack.map Prod.fst) ∧
  (∀ p ∈ st.results, p.1 = root ∧ G.IsTightPair γ root p.2) ∧
  (∀ v ∈ st.seen, G.IsTightPair γ root v → (root, v) ∈ st.results)

omit [Fintype V] [DecidableEq V] in
private theorem tightPairsNaiveInv_init (G : VertexWeightedDigraph V) (root : V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    TightPairsNaiveInv G root γ (tightPairsNaiveInit root) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [tightPairsNaiveInit, List.mem_singleton] at he
    rw [he]
    exact ⟨ReflTransGen.refl, by ring, hγ⟩
  · intro v hv; simp [tightPairsNaiveInit] at hv
  · exact Or.inr (by simp [tightPairsNaiveInit])
  · intro v hv; simp [tightPairsNaiveInit] at hv
  · intro p hp; simp [tightPairsNaiveInit] at hp
  · intro v hv; simp [tightPairsNaiveInit] at hv

private theorem tightPairsNaiveInv_step (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) {verts : List V} (hverts : ∀ u : V, u ∈ verts)
    (st : TightPairsNaiveState V) (hne : st.stack ≠ [])
    (hinv : TightPairsNaiveInv G root γ st) :
    TightPairsNaiveInv G root γ (tightPairsNaiveStep G root γ verts st) := by
  classical
  cases hstack : st.stack with
  | nil => exact absurd hstack hne
  | cons head rest =>
    rcases head with ⟨v, d⟩
    rcases hinv with ⟨hstk, hseen, hroot, hfront, hsound, hcomp⟩
    have hv_spec : ReflTransGen G.Adj root v ∧ d = G.weight v - G.weight root ∧ d ≤ γ :=
      hstk (v, d) (by rw [hstack]; exact List.mem_cons_self ..)
    obtain ⟨hv_reach, hd_eq, hv_le⟩ := hv_spec
    set seen' := insert v st.seen
    set extSuccs := verts.filter fun u ↦ G.Adj v u ∧ d + G.toWeightedDigraph.cost v u ≤ γ
    set toPushV := extSuccs.filter fun u ↦ u ∉ seen'
    set toPush := toPushV.map fun u ↦ (u, d + G.toWeightedDigraph.cost v u)
    set st' := tightPairsNaiveStep G root γ verts st
    have hst'_stack : st'.stack = toPush.reverse ++ rest := by
      simp only [st', tightPairsNaiveStep, hstack, seen', extSuccs, toPushV, toPush]
    have hst'_seen : st'.seen = seen' := by
      simp only [st', tightPairsNaiveStep, hstack, seen']
    have hst'_res : st'.results =
        if !(!extSuccs.isEmpty) ∧
            (γ : WithTop ℝ) < G.toWeightedDigraph.minPredCost root + (d : WithTop ℝ) then
          insert (root, v) st.results
        else st.results := by
      simp only [st', tightPairsNaiveStep, hstack, extSuccs]
    have hmap_stack : st'.stack.map Prod.fst = toPushV.reverse ++ rest.map Prod.fst := by
      rw [hst'_stack]
      simp [toPush, List.map_append, List.map_reverse, Function.comp_def]
    have hcost_simp : ∀ u : V, d + G.toWeightedDigraph.cost v u = G.weight u - G.weight root := by
      intro u
      rw [hd_eq, VertexWeightedDigraph.toWeightedDigraph_cost]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [hst'_stack, List.mem_append, List.mem_reverse] at he
      rcases he with hnew | hrest
      · rw [List.mem_map] at hnew
        obtain ⟨u, hu, rfl⟩ := hnew
        have hu_ext : u ∈ extSuccs := (List.mem_filter.mp hu).1
        have hu_prop : G.Adj v u ∧ d + G.toWeightedDigraph.cost v u ≤ γ :=
          (List.mem_filter.mp hu_ext).2 |> of_decide_eq_true
        exact ⟨ReflTransGen.tail hv_reach hu_prop.1, hcost_simp u, hu_prop.2⟩
      · exact hstk e (by rw [hstack]; exact List.mem_cons_of_mem _ hrest)
    · intro x hx
      rw [hst'_seen, Finset.mem_insert] at hx
      rcases hx with rfl | hold
      · exact ⟨hv_reach, hd_eq ▸ hv_le⟩
      · exact hseen x hold
    · rw [hst'_seen, hmap_stack]
      rcases hroot with hr_seen | hr_stk
      · exact Or.inl (Finset.mem_insert_of_mem hr_seen)
      · rw [hstack, List.map_cons, List.mem_cons] at hr_stk
        rcases hr_stk with rfl | hr_rest
        · exact Or.inl (Finset.mem_insert_self ..)
        · exact Or.inr (List.mem_append_right _ hr_rest)
    · intro x hx u hxu hule
      rw [hst'_seen, Finset.mem_insert] at hx
      rw [hst'_seen, hmap_stack]
      rcases hx with rfl | hold
      · by_cases hu_seen : u ∈ seen'
        · exact Or.inl hu_seen
        · right
          apply List.mem_append_left
          rw [List.mem_reverse]
          refine List.mem_filter.mpr ⟨?_, decide_eq_true hu_seen⟩
          refine List.mem_filter.mpr ⟨hverts u, decide_eq_true ⟨hxu, ?_⟩⟩
          rw [hcost_simp u]
          exact hule
      · rcases hfront x hold u hxu hule with hu_old | hu_stk
        · exact Or.inl (Finset.mem_insert_of_mem hu_old)
        · rw [hstack, List.map_cons, List.mem_cons] at hu_stk
          rcases hu_stk with rfl | hu_rest
          · exact Or.inl (Finset.mem_insert_self ..)
          · exact Or.inr (List.mem_append_right _ hu_rest)
    · intro p hp
      rw [hst'_res] at hp
      split_ifs at hp with hcond
      · rw [Finset.mem_insert] at hp
        rcases hp with rfl | hold
        · refine ⟨rfl, (G.isTightPair_iff γ root v).mpr ⟨hv_reach, hd_eq ▸ hv_le, ?_, ?_⟩⟩
          · intro u₀ hu₀
            have hpred :=
              (G.toWeightedDigraph.lt_minPredCost_add_iff root d γ).mp hcond.2 u₀ hu₀
            rw [VertexWeightedDigraph.toWeightedDigraph_cost, hd_eq] at hpred
            linarith
          · intro v₁ hv₁
            by_contra hle
            push Not at hle
            have hv₁_mem : v₁ ∈ extSuccs :=
              List.mem_filter.mpr
                ⟨hverts v₁, decide_eq_true ⟨hv₁, by rw [hcost_simp v₁]; exact hle⟩⟩
            have hnil : extSuccs = [] := List.isEmpty_iff.mp (by simpa using hcond.1)
            rw [hnil] at hv₁_mem
            exact List.not_mem_nil hv₁_mem
        · exact hsound p hold
      · exact hsound p hp
    · intro x hx htight
      rw [hst'_seen, Finset.mem_insert] at hx
      rw [hst'_res]
      rcases hx with rfl | hold
      · obtain ⟨_, _, hleft, hright⟩ := (G.isTightPair_iff γ root x).mp htight
        have hempty : extSuccs.isEmpty = true := by
          rw [List.isEmpty_iff]
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro u hu
          have hprop : G.Adj x u ∧ d + G.toWeightedDigraph.cost x u ≤ γ :=
            (List.mem_filter.mp hu).2 |> of_decide_eq_true
          have h1 := hright u hprop.1
          rw [hcost_simp u] at hprop
          linarith
        have hd0 : (γ : WithTop ℝ) < G.toWeightedDigraph.minPredCost root + (d : WithTop ℝ) := by
          rw [G.toWeightedDigraph.lt_minPredCost_add_iff]
          intro u₀ hu₀
          rw [VertexWeightedDigraph.toWeightedDigraph_cost, hd_eq]
          linarith [hleft u₀ hu₀]
        split_ifs with hcond
        · exact Finset.mem_insert_self ..
        · exact absurd ⟨by simp [hempty], hd0⟩ hcond
      · have hold_res : (root, x) ∈ st.results := hcomp x hold htight
        split_ifs
        · exact Finset.mem_insert_of_mem hold_res
        · exact hold_res

/-- **Correctness of Algorithm 3 (`a:tightpairsnaive`, `main.tex` L1049–1085, L1172–1180)**:
For any threshold `γ ≥ 0` and vertex enumeration `verts` covering `V`, Algorithm 3 outputs
exactly the tight pairs in `G` whose first component is `root`. -/
theorem tightPairsNaiveAlg_correct (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) {γ : ℝ} (hγ : 0 ≤ γ) {verts : List V} (hverts : ∀ u : V, u ∈ verts)
    (p : V × V) :
    p ∈ tightPairsNaiveAlg G root γ verts ↔ p.1 = root ∧ G.IsTightPair γ root p.2 := by
  obtain ⟨⟨-, -, hroot, hfront, hsound, hcomp⟩, hempty⟩ :=
    tightPairsNaiveRun_invariant G root γ verts (tightPairsNaiveInv_step G root γ hverts)
      (tightPairsNaiveInit root) (tightPairsNaiveInv_init G root hγ)
  set fin := tightPairsNaiveRun G root γ verts (tightPairsNaiveInit root)
  constructor
  · exact hsound p
  · rintro ⟨hp1, htight⟩
    obtain ⟨hreach, hle, -, -⟩ := (G.isTightPair_iff γ root p.2).mp htight
    have hroot_seen : root ∈ fin.seen := by
      rcases hroot with h | h
      · exact h
      · simp [fin, hempty] at h
    have hclosed : ∀ x ∈ fin.seen, ∀ y, G.Adj x y → G.weight y - G.weight root ≤ γ →
        y ∈ fin.seen := by
      intro x hx y hxy hyle
      rcases hfront x hx y hxy hyle with h | h
      · exact h
      · simp [fin, hempty] at h
    have hp2_seen : p.2 ∈ fin.seen :=
      mem_seen_of_reachable_le G hroot_seen hclosed hreach hle
    have hres : (root, p.2) ∈ fin.results := hcomp p.2 hp2_seen htight
    cases p
    simp only at hp1
    subst hp1
    exact hres

/-- Running Algorithm 3 from every vertex as root yields the exact set of all tight pairs in `G`
for threshold `γ ≥ 0`. -/
theorem tightPairsNaiveAllAlg_correct (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    {γ : ℝ} (hγ : 0 ≤ γ) {verts : List V} (hverts : ∀ u : V, u ∈ verts) (p : V × V) :
    p ∈ tightPairsNaiveAllAlg G γ verts ↔ G.IsTightPair γ p.1 p.2 := by
  simp only [tightPairsNaiveAllAlg, Finset.mem_biUnion, Finset.mem_univ, true_and,
    tightPairsNaiveAlg_correct G _ hγ hverts]
  constructor
  · rintro ⟨r, hr, htight⟩
    exact hr ▸ htight
  · intro htight
    exact ⟨p.1, rfl, htight⟩

end TightPairsNaiveAlgorithm

/-! ### Algorithm 4 (`a:tightpairs`, `main.tex` L1106–1142) -/

/-- State of the `while` loop in Algorithm 4 (`main.tex` L1116–1135). -/
@[ext]
structure TightPairsState (V : Type*) where
  /-- Stack of vertices awaiting expansion (no distances stored). -/
  stack : List V
  /-- Set `S` of seen (popped) vertices. -/
  seen : Finset V
  /-- Accumulated set `R` of tight pairs starting at the root. -/
  results : Finset (V × V)

section TightPairsAlgorithm

/-- Initial state of Algorithm 4 (`main.tex` L1116–1117). -/
def tightPairsInit {V : Type*} (root : V) : TightPairsState V :=
  ⟨[root], ∅, ∅⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One iteration of the `while` loop of Algorithm 4 (`main.tex` L1119–1135). -/
noncomputable def tightPairsStep (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPairsState V) : TightPairsState V := by
  classical
  exact match st.stack with
  | [] => st
  | v :: rest =>
    let seen' := insert v st.seen
    let extSuccs := verts.filter fun u ↦ G.Adj v u ∧ G.weight u - G.weight root ≤ γ
    let mayextend := !extSuccs.isEmpty
    let toPush := extSuccs.filter fun u ↦ u ∉ seen'
    let results' :=
      if !mayextend ∧
          (γ : WithTop ℝ) <
            G.toWeightedDigraph.minPredCost root +
              ((G.weight v - G.weight root : ℝ) : WithTop ℝ) then
        insert (root, v) st.results
      else st.results
    ⟨toPush.reverse ++ rest, seen', results'⟩

private theorem rankPotential_tightPairsStep_lt (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPairsState V) (hne : st.stack ≠ []) :
    rankPotential verts.length G (tightPairsStep G root γ verts st).stack <
      rankPotential verts.length G st.stack := by
  classical
  cases hstack : st.stack with
  | nil => exact absurd hstack hne
  | cons v rest =>
    simp only [tightPairsStep, hstack]
    set seen' := insert v st.seen
    set extSuccs := verts.filter fun u ↦ G.Adj v u ∧ G.weight u - G.weight root ≤ γ
    set toPush := extSuccs.filter fun u ↦ u ∉ seen'
    apply rankPotential_push_lt G
    · exact (List.length_filter_le ..).trans (List.length_filter_le ..)
    · intro u hu
      have hu_ext : u ∈ extSuccs := (List.mem_filter.mp hu).1
      exact ((List.mem_filter.mp hu_ext).2 |> of_decide_eq_true).1

/-- Well-founded execution of the `while` loop of Algorithm 4 (`main.tex` L1119–1135). -/
noncomputable def tightPairsRun (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPairsState V) : TightPairsState V :=
  if st.stack = [] then st
  else tightPairsRun G root γ verts (tightPairsStep G root γ verts st)
termination_by rankPotential verts.length G st.stack
decreasing_by exact rankPotential_tightPairsStep_lt G root γ verts st (by assumption)

/-- **Algorithm 4 (`a:tightpairs`, `main.tex` L1106–1142)**: Set `R` of tight pairs starting at
`root` computed via vertex-weight DFS without storing distances on the stack. -/
noncomputable def tightPairsAlg (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) : Finset (V × V) :=
  (tightPairsRun G root γ verts (tightPairsInit root)).results

/-- Running Algorithm 4 from every vertex as root yields all tight pairs in `G` (`main.tex`
L1203–1204). -/
noncomputable def tightPairsAllAlg (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (γ : ℝ) (verts : List V) : Finset (V × V) :=
  Finset.univ.biUnion fun root ↦ tightPairsAlg G root γ verts

private theorem tightPairsRun_invariant (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) {P : TightPairsState V → Prop}
    (hstep : ∀ st, st.stack ≠ [] → P st → P (tightPairsStep G root γ verts st)) :
    ∀ st, P st →
      P (tightPairsRun G root γ verts st) ∧ (tightPairsRun G root γ verts st).stack = [] := by
  intro st hst
  induction hpot : rankPotential verts.length G st.stack
      using Nat.strong_induction_on generalizing st with
  | _ n ih =>
    rw [tightPairsRun]
    split_ifs with hempty
    · exact ⟨hst, hempty⟩
    · have hlt := rankPotential_tightPairsStep_lt G root γ verts st hempty
      rw [hpot] at hlt
      exact ih _ hlt _ (hstep st hempty hst) rfl

/-- Loop invariant for Algorithm 4 (`main.tex` §4.1). -/
def TightPairsInv (G : VertexWeightedDigraph V) (root : V) (γ : ℝ)
    (st : TightPairsState V) : Prop :=
  (∀ v ∈ st.stack, ReflTransGen G.Adj root v ∧ G.weight v - G.weight root ≤ γ) ∧
  (∀ v ∈ st.seen, ReflTransGen G.Adj root v ∧ G.weight v - G.weight root ≤ γ) ∧
  (root ∈ st.seen ∨ root ∈ st.stack) ∧
  (∀ v ∈ st.seen, ∀ u, G.Adj v u → G.weight u - G.weight root ≤ γ →
      u ∈ st.seen ∨ u ∈ st.stack) ∧
  (∀ p ∈ st.results, p.1 = root ∧ G.IsTightPair γ root p.2) ∧
  (∀ v ∈ st.seen, G.IsTightPair γ root v → (root, v) ∈ st.results)

omit [Fintype V] [DecidableEq V] in
private theorem tightPairsInv_init (G : VertexWeightedDigraph V) (root : V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    TightPairsInv G root γ (tightPairsInit root) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simp only [tightPairsInit, List.mem_singleton] at hv
    rw [hv]
    exact ⟨ReflTransGen.refl, by linarith⟩
  · intro v hv; simp [tightPairsInit] at hv
  · exact Or.inr (by simp [tightPairsInit])
  · intro v hv; simp [tightPairsInit] at hv
  · intro p hp; simp [tightPairsInit] at hp
  · intro v hv; simp [tightPairsInit] at hv

private theorem tightPairsInv_step (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) {verts : List V} (hverts : ∀ u : V, u ∈ verts)
    (st : TightPairsState V) (hne : st.stack ≠ []) (hinv : TightPairsInv G root γ st) :
    TightPairsInv G root γ (tightPairsStep G root γ verts st) := by
  classical
  cases hstack : st.stack with
  | nil => exact absurd hstack hne
  | cons v rest =>
    rcases hinv with ⟨hstk, hseen, hroot, hfront, hsound, hcomp⟩
    obtain ⟨hv_reach, hv_le⟩ := hstk v (by rw [hstack]; exact List.mem_cons_self ..)
    set seen' := insert v st.seen
    set extSuccs := verts.filter fun u ↦ G.Adj v u ∧ G.weight u - G.weight root ≤ γ
    set toPush := extSuccs.filter fun u ↦ u ∉ seen'
    set st' := tightPairsStep G root γ verts st
    have hst'_stack : st'.stack = toPush.reverse ++ rest := by
      simp only [st', tightPairsStep, hstack, seen', extSuccs, toPush]
    have hst'_seen : st'.seen = seen' := by
      simp only [st', tightPairsStep, hstack, seen']
    have hst'_res : st'.results =
        if !(!extSuccs.isEmpty) ∧
            (γ : WithTop ℝ) <
              G.toWeightedDigraph.minPredCost root +
                ((G.weight v - G.weight root : ℝ) : WithTop ℝ) then
          insert (root, v) st.results
        else st.results := by
      simp only [st', tightPairsStep, hstack, extSuccs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [hst'_stack, List.mem_append, List.mem_reverse] at hu
      rcases hu with hnew | hrest
      · have hu_ext : u ∈ extSuccs := (List.mem_filter.mp hnew).1
        have hu_prop : G.Adj v u ∧ G.weight u - G.weight root ≤ γ :=
          (List.mem_filter.mp hu_ext).2 |> of_decide_eq_true
        exact ⟨ReflTransGen.tail hv_reach hu_prop.1, hu_prop.2⟩
      · exact hstk u (by rw [hstack]; exact List.mem_cons_of_mem _ hrest)
    · intro x hx
      rw [hst'_seen, Finset.mem_insert] at hx
      rcases hx with rfl | hold
      · exact ⟨hv_reach, hv_le⟩
      · exact hseen x hold
    · rw [hst'_seen, hst'_stack]
      rcases hroot with hr_seen | hr_stk
      · exact Or.inl (Finset.mem_insert_of_mem hr_seen)
      · rw [hstack, List.mem_cons] at hr_stk
        rcases hr_stk with rfl | hr_rest
        · exact Or.inl (Finset.mem_insert_self ..)
        · exact Or.inr (List.mem_append_right _ hr_rest)
    · intro x hx u hxu hule
      rw [hst'_seen, Finset.mem_insert] at hx
      rw [hst'_seen, hst'_stack]
      rcases hx with rfl | hold
      · by_cases hu_seen : u ∈ seen'
        · exact Or.inl hu_seen
        · right
          apply List.mem_append_left
          rw [List.mem_reverse]
          exact List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨hverts u, decide_eq_true ⟨hxu, hule⟩⟩, decide_eq_true hu_seen⟩
      · rcases hfront x hold u hxu hule with hu_old | hu_stk
        · exact Or.inl (Finset.mem_insert_of_mem hu_old)
        · rw [hstack, List.mem_cons] at hu_stk
          rcases hu_stk with rfl | hu_rest
          · exact Or.inl (Finset.mem_insert_self ..)
          · exact Or.inr (List.mem_append_right _ hu_rest)
    · intro p hp
      rw [hst'_res] at hp
      split_ifs at hp with hcond
      · rw [Finset.mem_insert] at hp
        rcases hp with rfl | hold
        · refine ⟨rfl, (G.isTightPair_iff γ root v).mpr ⟨hv_reach, hv_le, ?_, ?_⟩⟩
          · intro u₀ hu₀
            have hpred :=
              (G.toWeightedDigraph.lt_minPredCost_add_iff root
                (G.weight v - G.weight root) γ).mp hcond.2 u₀ hu₀
            rw [VertexWeightedDigraph.toWeightedDigraph_cost] at hpred
            linarith
          · intro v₁ hv₁
            by_contra hle
            push Not at hle
            have hv₁_mem : v₁ ∈ extSuccs :=
              List.mem_filter.mpr ⟨hverts v₁, decide_eq_true ⟨hv₁, hle⟩⟩
            have hnil : extSuccs = [] := List.isEmpty_iff.mp (by simpa using hcond.1)
            rw [hnil] at hv₁_mem
            exact List.not_mem_nil hv₁_mem
        · exact hsound p hold
      · exact hsound p hp
    · intro x hx htight
      rw [hst'_seen, Finset.mem_insert] at hx
      rw [hst'_res]
      rcases hx with rfl | hold
      · obtain ⟨_, _, hleft, hright⟩ := (G.isTightPair_iff γ root x).mp htight
        have hempty : extSuccs.isEmpty = true := by
          rw [List.isEmpty_iff]
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro u hu
          have hprop : G.Adj x u ∧ G.weight u - G.weight root ≤ γ :=
            (List.mem_filter.mp hu).2 |> of_decide_eq_true
          linarith [hright u hprop.1]
        have hd0 : (γ : WithTop ℝ) <
            G.toWeightedDigraph.minPredCost root +
              ((G.weight x - G.weight root : ℝ) : WithTop ℝ) := by
          rw [G.toWeightedDigraph.lt_minPredCost_add_iff]
          intro u₀ hu₀
          rw [VertexWeightedDigraph.toWeightedDigraph_cost]
          linarith [hleft u₀ hu₀]
        split_ifs with hcond
        · exact Finset.mem_insert_self ..
        · exact absurd ⟨by simp [hempty], hd0⟩ hcond
      · have hold_res : (root, x) ∈ st.results := hcomp x hold htight
        split_ifs
        · exact Finset.mem_insert_of_mem hold_res
        · exact hold_res

/-- **Theorem 20 (`main.tex` L1177–1199)**: At the end of Algorithm 4 (`a:tightpairs`), `R`
contains exactly the tight pairs in `G` for threshold `γ ≥ 0` whose first element is `root`. -/
theorem tightPairsAlg_correct (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    (root : V) {γ : ℝ} (hγ : 0 ≤ γ) {verts : List V} (hverts : ∀ u : V, u ∈ verts)
    (p : V × V) :
    p ∈ tightPairsAlg G root γ verts ↔ p.1 = root ∧ G.IsTightPair γ root p.2 := by
  obtain ⟨⟨-, -, hroot, hfront, hsound, hcomp⟩, hempty⟩ :=
    tightPairsRun_invariant G root γ verts (tightPairsInv_step G root γ hverts)
      (tightPairsInit root) (tightPairsInv_init G root hγ)
  set fin := tightPairsRun G root γ verts (tightPairsInit root)
  constructor
  · exact hsound p
  · rintro ⟨hp1, htight⟩
    obtain ⟨hreach, hle, -, -⟩ := (G.isTightPair_iff γ root p.2).mp htight
    have hroot_seen : root ∈ fin.seen := by
      rcases hroot with h | h
      · exact h
      · simp [fin, hempty] at h
    have hclosed : ∀ x ∈ fin.seen, ∀ y, G.Adj x y → G.weight y - G.weight root ≤ γ →
        y ∈ fin.seen := by
      intro x hx y hxy hyle
      rcases hfront x hx y hxy hyle with h | h
      · exact h
      · simp [fin, hempty] at h
    have hp2_seen : p.2 ∈ fin.seen :=
      mem_seen_of_reachable_le G hroot_seen hclosed hreach hle
    have hres : (root, p.2) ∈ fin.results := hcomp p.2 hp2_seen htight
    cases p
    simp only at hp1
    subst hp1
    exact hres

/-- Running Algorithm 4 from every vertex as root yields the exact set of all tight pairs in `G`
for threshold `γ ≥ 0` (`main.tex` L1203–1204). -/
theorem tightPairsAllAlg_correct (G : VertexWeightedDigraph V) [DecidableRel G.Adj]
    {γ : ℝ} (hγ : 0 ≤ γ) {verts : List V} (hverts : ∀ u : V, u ∈ verts) (p : V × V) :
    p ∈ tightPairsAllAlg G γ verts ↔ G.IsTightPair γ p.1 p.2 := by
  simp only [tightPairsAllAlg, Finset.mem_biUnion, Finset.mem_univ, true_and,
    tightPairsAlg_correct G _ hγ hverts]
  constructor
  · rintro ⟨r, hr, htight⟩
    exact hr ▸ htight
  · intro htight
    exact ⟨p.1, rfl, htight⟩

end TightPairsAlgorithm

end Papers.arxiv_2506_09966
