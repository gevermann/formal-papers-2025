module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Erdős-Gallai Theorems for Paths and Cycles", arXiv:2504.01501,
   https://arxiv.org/abs/2504.01501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01501.Defs

import Mathlib.Data.List.Chain
import Mathlib.Logic.Relation

/-!
# Path Transforms, Terminal Sets, and Twin Vertices

This module formalizes the path-transform machinery from Section 2.2.1 and Lemma 2.7 of Section
2.2.2 of `arXiv:2504.01501`: simple transforms (`IsSimpleTransform`, `TransformRel`), terminal sets
`L(G, P, v₀)`, `L⁰(G, P, v₀)`, `L*(G, P, v₀)`, twins `tw(v)`, modified path families `𝒯_v`,
exterior neighbors `S_v`, and `vertexCycleWeight_twinVertex` (pivot vertices and Section 2.2.2
invariance lemmas live in `Papers/arxiv_2504_01501/Pivots.lean`).

## Main declarations

- `Papers.arxiv_2504_01501.IsGraphPath`, `Papers.arxiv_2504_01501.IsLongestStartPath`:
  list-backed simple paths and longest paths starting at `v₀`.
- `Papers.arxiv_2504_01501.simpleTransformList`, `Papers.arxiv_2504_01501.IsSimpleTransform`,
  `Papers.arxiv_2504_01501.TransformRel`: Pósa-type path rotation transforms and reachability.
- `Papers.arxiv_2504_01501.terminalSet`, `Papers.arxiv_2504_01501.twinTerminalSet`,
  `Papers.arxiv_2504_01501.extTerminalSet`, `Papers.arxiv_2504_01501.twinVertex`,
  `Papers.arxiv_2504_01501.isTerminalPath`, `Papers.arxiv_2504_01501.extNeighbors`:
  terminal sets `L`, `L⁰`, `L*`, twin maps, path families `𝒯_v`, and exterior neighborhoods `S_v`.
- `Papers.arxiv_2504_01501.vertexCycleWeight_twinVertex`: equal cycle weights for twin vertices.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.01501`):
- Section 2.2.1, Definition 2.3 and Remark 2.4 (`st_inv`): `simpleTransformList`,
  `IsSimpleTransform`, `IsSimpleTransform.symm`.
- Section 2.2.1, Definition 2.5, Remark 2.6, and unnumbered Notation (items 1–6): `TransformRel`,
  `TransformRel.symm`, `terminalSet`, `twinTerminalSet`, `extTerminalSet`, `twinVertex`,
  `isTerminalPath`, `extNeighbors`.
- Section 2.2.2, Lemma 2.7 (`same_c(v)_twins`): `vertexCycleWeight_twinVertex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_01501

open Finset SimpleGraph

@[expose] public section

section GraphPaths

variable {V : Type*}

/-- A list-backed simple path in `G`: a nonempty duplicate-free vertex list whose consecutive
entries are adjacent in `G`. -/
def IsGraphPath (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj

/-- Definitional characterization of `IsGraphPath`. -/
lemma isGraphPath_def (G : SimpleGraph V) (L : List V) :
    IsGraphPath G L = (L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj) := rfl

/-- Construct a `SimpleGraph.Walk` from a nonempty `IsChain G.Adj` list. -/
def walkOfChain (G : SimpleGraph V) :
    ∀ (L : List V) (hL : L ≠ []) (_hchain : L.IsChain G.Adj),
      G.Walk (L.head hL) (L.getLast hL)
  | [], hL, _ => absurd rfl hL
  | [_], _, _ => .nil
  | _ :: b :: rest, _, hchain =>
    Walk.cons (List.isChain_cons_cons.mp hchain).1
      (walkOfChain G (b :: rest) (List.cons_ne_nil b rest) (List.isChain_cons_cons.mp hchain).2)

/-- The support of `walkOfChain G L hL hchain` is `L`. -/
@[simp]
theorem support_walkOfChain (G : SimpleGraph V) :
    ∀ (L : List V) (hL : L ≠ []) (hchain : L.IsChain G.Adj),
      (walkOfChain G L hL hchain).support = L
  | [], hL, _ => absurd rfl hL
  | [_], _, _ => rfl
  | a :: b :: rest, _, hchain =>
    congrArg (a :: ·)
      (support_walkOfChain G (b :: rest) (List.cons_ne_nil b rest)
        (List.isChain_cons_cons.mp hchain).2)

/-- The length of `walkOfChain G L hL hchain` is `L.length - 1`. -/
@[simp]
theorem length_walkOfChain (G : SimpleGraph V) (L : List V) (hL : L ≠ [])
    (hchain : L.IsChain G.Adj) :
    (walkOfChain G L hL hchain).length = L.length - 1 := by
  have h := Walk.length_support (walkOfChain G L hL hchain)
  rw [support_walkOfChain] at h
  omega

/-- Every `IsGraphPath` yields a `SimpleGraph.Walk.IsPath`. -/
theorem IsGraphPath.isPath_walkOfChain {G : SimpleGraph V} {L : List V} (hP : IsGraphPath G L) :
    (walkOfChain G L hP.1 hP.2.2).IsPath := by
  apply Walk.IsPath.mk'
  rw [support_walkOfChain]
  exact hP.2.1

/-- Any `IsGraphPath` containing `v` bounds `vertexPathWeight G v` from below by `L.length - 1`. -/
theorem IsGraphPath.length_sub_one_le_vertexPathWeight [Fintype V] {G : SimpleGraph V} {L : List V}
    (hP : IsGraphPath G L) {v : V} (hv : v ∈ L) :
    L.length - 1 ≤ vertexPathWeight G v := by
  have hv' : v ∈ (walkOfChain G L hP.1 hP.2.2).support := by rwa [support_walkOfChain]
  have hle := le_vertexPathWeight hP.isPath_walkOfChain hv'
  rwa [length_walkOfChain] at hle

/-- Closing an `IsGraphPath` of length `≥ 3` via an edge between its endpoints produces a cycle
of length `L.length`, bounding `vertexCycleWeight G v` from below for all `v ∈ L`. -/
theorem IsGraphPath.length_le_vertexCycleWeight_of_adj [Fintype V] {G : SimpleGraph V} {L : List V}
    (hP : IsGraphPath G L) (h3 : 3 ≤ L.length)
    (hadj : G.Adj (L.getLast hP.1) (L.head hP.1)) {v : V} (hv : v ∈ L) :
    L.length ≤ vertexCycleWeight G v := by
  let w := walkOfChain G L hP.1 hP.2.2
  let c : G.Walk (L.getLast hP.1) (L.getLast hP.1) := Walk.cons hadj w
  have hc : c.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by
      simpa [c] using hP.isPath_walkOfChain, by simp [c, w, length_walkOfChain]; omega⟩
  have hv' : v ∈ c.support := by
    simp only [c, w, Walk.support_cons, support_walkOfChain, List.mem_cons]
    exact Or.inr hv
  have hle := le_vertexCycleWeight hc hv'
  simp only [c, w, Walk.length_cons, length_walkOfChain] at hle
  omega

/-- The support of any `Walk.IsPath` is an `IsGraphPath`. -/
theorem isGraphPath_support {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : IsGraphPath G p.support := by
  refine ⟨p.support_ne_nil, hp.support_nodup, ?_⟩
  induction p with
  | nil => exact List.isChain_singleton _
  | cons hadj q ih =>
    rw [Walk.support_cons]
    cases q with
    | nil => exact List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩
    | cons hadj2 q' =>
      rw [Walk.support_cons] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨hadj, ih hp.of_cons⟩

/-- Reversing an `IsGraphPath` preserves `IsGraphPath`. -/
theorem IsGraphPath.reverse {G : SimpleGraph V} {L : List V} (hP : IsGraphPath G L) :
    IsGraphPath G L.reverse := by
  refine ⟨by simp [hP.1], List.nodup_reverse.mpr hP.2.1, ?_⟩
  rw [List.isChain_reverse]
  exact hP.2.2.imp fun _ _ h ↦ h.symm

/-- Taking a nonempty prefix of an `IsGraphPath` preserves `IsGraphPath`. -/
theorem IsGraphPath.take {G : SimpleGraph V} {L : List V} (hP : IsGraphPath G L)
    {m : ℕ} (hm : 1 ≤ m) : IsGraphPath G (L.take m) := by
  refine ⟨by intro h; have := congrArg List.length h; simp [hP.1] at this; omega,
    hP.2.1.take, hP.2.2.take m⟩

/-- Dropping a proper prefix of an `IsGraphPath` preserves `IsGraphPath`. -/
theorem IsGraphPath.drop {G : SimpleGraph V} {L : List V} (hP : IsGraphPath G L)
    {m : ℕ} (hm : m < L.length) : IsGraphPath G (L.drop m) := by
  refine ⟨by intro h; have := congrArg List.length h; simp at this; omega,
    hP.2.1.drop, hP.2.2.drop m⟩

/-- A longest `v₀`-path `P` in `G`. -/
def IsLongestStartPath (G : SimpleGraph V) (v₀ : V) (P : List V) : Prop :=
  IsGraphPath G P ∧ P.head? = some v₀ ∧
    ∀ Q : List V, IsGraphPath G Q → Q.head? = some v₀ → Q.length ≤ P.length

/-- Every finite simple graph admits a longest `v₀`-path for each vertex `v₀`. -/
theorem exists_isLongestStartPath [Finite V] (G : SimpleGraph V) (v₀ : V) :
    ∃ P : List V, IsLongestStartPath G v₀ P := by
  classical
  have := Fintype.ofFinite V
  let lengths : Finset ℕ := (Finset.Icc 1 (Fintype.card V)).filter fun m ↦
    ∃ Q : List V, IsGraphPath G Q ∧ Q.head? = some v₀ ∧ Q.length = m
  have h1 : 1 ∈ lengths := by
    simp only [lengths, mem_filter, mem_Icc]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    exact ⟨⟨le_rfl, hpos⟩, [v₀], ⟨by simp, List.nodup_singleton v₀, List.isChain_singleton v₀⟩,
      rfl, rfl⟩
  have hmem := Finset.max'_mem lengths ⟨1, h1⟩
  simp only [lengths, mem_filter, mem_Icc] at hmem
  obtain ⟨_, P, hP, hhead, hlen⟩ := hmem
  refine ⟨P, hP, hhead, fun Q hQ hQhead ↦ ?_⟩
  have hQ_le : Q.length ≤ Fintype.card V := hQ.2.1.length_le_card
  have hQ_pos : 1 ≤ Q.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hQ.1)
  have hQ_in : Q.length ∈ lengths := by
    simp only [lengths, mem_filter, mem_Icc]
    exact ⟨⟨hQ_pos, hQ_le⟩, Q, hQ, hQhead, rfl⟩
  rw [hlen]
  exact Finset.le_max' lengths Q.length hQ_in

/-- Every neighbor of the terminal vertex of a longest `v₀`-path lies on the path. -/
theorem IsLongestStartPath.mem_of_adj_getLast {G : SimpleGraph V} {v₀ : V} {P : List V}
    (hP : IsLongestStartPath G v₀ P) {y : V} (hadj : G.Adj (P.getLast hP.1.1) y) :
    y ∈ P := by
  by_contra hy
  have hchain : (P ++ [y]).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hP.1.2.2, List.isChain_singleton y, fun x hx z hz ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast hP.1.1, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hz
    subst hx hz
    exact hadj
  have hnodup : (P ++ [y]).Nodup :=
    List.nodup_append.mpr ⟨hP.1.2.1, List.nodup_singleton y, fun x hx z hz ↦ by
      rw [List.mem_singleton] at hz; subst hz; exact fun hxy ↦ hy (hxy ▸ hx)⟩
  have hhead : (P ++ [y]).head? = some v₀ := by
    rw [List.head?_append_of_ne_nil _ hP.1.1]
    exact hP.2.1
  have hle := hP.2.2 (P ++ [y]) ⟨List.append_ne_nil_of_left_ne_nil hP.1.1 _, hnodup, hchain⟩ hhead
  simp at hle

/-- First-hitting simple path from `a ∉ S` to a neighbor `y ∈ S` along any walk entering `S`. -/
private lemma exists_isPath_to_set {G : SimpleGraph V} {S : Set V} {a b : V}
    (W : G.Walk a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ (x y : V) (q : G.Walk a x),
      q.IsPath ∧ (∀ z ∈ q.support, z ∉ S) ∧ G.Adj x y ∧ y ∈ S := by
  classical
  induction W with
  | nil => exact absurd hb ha
  | @cons u w z hadj q ih =>
    by_cases hw : w ∈ S
    · exact ⟨u, w, .nil, .nil, by simp [ha], hadj, hw⟩
    · obtain ⟨x, y, r, hr, hrS, hxy, hy⟩ := ih hw hb
      by_cases hu : u ∈ r.support
      · exact ⟨x, y, r.dropUntil u hu, hr.dropUntil hu,
          fun s hs ↦ hrS s (Walk.support_dropUntil_subset_support _ _ hs), hxy, hy⟩
      · refine ⟨x, y, Walk.cons hadj r, hr.cons hu, fun s hs ↦ ?_, hxy, hy⟩
        simp only [Walk.support_cons, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact ha
        · exact hrS s hs

/-- In a finite graph, if `P` is a nontrivial longest `v₀`-path (`2 ≤ P.length`) and `v` is
reachable from `v₀`, then `vertexCycleWeight G v ≤ P.length`. -/
theorem IsLongestStartPath.vertexCycleWeight_le_length [Fintype V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V}
    (hreach : G.Reachable v₀ v) :
    vertexCycleWeight G v ≤ P.length := by
  classical
  by_cases h2 : vertexCycleWeight G v = 2
  · omega
  · have hgt : 2 < vertexCycleWeight G v := by have := two_le_vertexCycleWeight G v; omega
    obtain ⟨u, c, hc, hv, hclen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt
    by_cases hv₀_c : v₀ ∈ c.support
    · obtain ⟨w, q, hq, hqlen, _⟩ := hc.exists_isPath_from_mem_support hv₀_c
      have hhead : q.support.head? = some v₀ := by
        cases q <;> simp
      have hle := hP.2.2 q.support (isGraphPath_support hq) hhead
      rw [Walk.length_support, hqlen, hclen] at hle
      omega
    · obtain ⟨W⟩ := hreach
      obtain ⟨x, y, S, hS, hS_disj, hxy, hy⟩ :=
        exists_isPath_to_set (S := {z | z ∈ c.support}) W hv₀_c hv
      obtain ⟨z, r, hr, hrlen, hrsupp⟩ := hc.exists_isPath_from_mem_support hy
      have hR_path : IsGraphPath G (Walk.cons hxy r).support :=
        isGraphPath_support (hr.cons (h := hxy) fun hxR ↦
          hS_disj x S.end_mem_support ((hrsupp _).mp hxR))
      cases S with
      | nil =>
        have hheadR : (Walk.cons hxy r).support.head? = some v₀ := by simp
        have hle := hP.2.2 (Walk.cons hxy r).support hR_path hheadR
        rw [Walk.length_support, Walk.length_cons, hrlen, hclen] at hle
        omega
      | @cons _ w _ hadj_s S' =>
        have hS_path := isGraphPath_support hS
        let L : List V := (Walk.cons hadj_s S').support.dropLast ++ (Walk.cons hxy r).support
        have hsp_eq : (Walk.cons hadj_s S').support =
            (Walk.cons hadj_s S').support.dropLast ++ [x] := by
          have hlast_x : (Walk.cons hadj_s S').support.getLast
              (Walk.support_ne_nil _) = x := Walk.getLast_support _
          calc (Walk.cons hadj_s S').support
              = (Walk.cons hadj_s S').support.dropLast ++
                  [(Walk.cons hadj_s S').support.getLast (Walk.support_ne_nil _)] :=
                (List.dropLast_append_getLast (Walk.support_ne_nil _)).symm
            _ = (Walk.cons hadj_s S').support.dropLast ++ [x] := by rw [hlast_x]
        have hdrop_ne : (Walk.cons hadj_s S').support.dropLast ≠ [] := by
          intro h
          have := congrArg List.length h
          simp [Walk.length_support] at this
        have hchainL : L.IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hS_path.2.2.dropLast, hR_path.2.2, fun a ha b hb ↦ ?_⟩
          rw [Walk.support_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst hb
          have hch := hS_path.2.2
          rw [hsp_eq, List.isChain_append] at hch
          exact hch.2.2 a ha x (by simp)
        have hnodupL : L.Nodup := by
          rw [List.nodup_append]
          refine ⟨hS_path.2.1.sublist (List.dropLast_sublist _), hR_path.2.1, fun a ha b hb ↦ ?_⟩
          have ha_S : a ∈ (Walk.cons hadj_s S').support := List.dropLast_subset _ ha
          simp only [Walk.support_cons, List.mem_cons] at hb
          rcases hb with rfl | hb
          · intro hax
            subst hax
            have hnd := hS_path.2.1
            rw [hsp_eq, List.nodup_append] at hnd
            exact hnd.2.2 a ha a (by simp) rfl
          · intro hab
            subst hab
            exact hS_disj a ha_S ((hrsupp a).mp hb)
        have hheadL : L.head? = some v₀ := by
          simp only [L]
          rw [List.head?_append_of_ne_nil _ hdrop_ne]
          have hheadS : (Walk.cons hadj_s S').support.head? = some v₀ := by simp
          rw [hsp_eq, List.head?_append_of_ne_nil _ hdrop_ne] at hheadS
          exact hheadS
        have hlenL : L.length = S'.length + r.length + 3 := by
          simp only [L, List.length_append, List.length_dropLast, Walk.length_support,
            Walk.length_cons]
          omega
        have hle := hP.2.2 L ⟨List.append_ne_nil_of_left_ne_nil hdrop_ne _, hnodupL, hchainL⟩ hheadL
        rw [hlenL, hrlen, hclen] at hle
        omega

end GraphPaths

/-! ### Simple Transforms and Transform Reachability -/

section SimpleTransforms

variable {V : Type*}

/-- Given a path `P = [v₀, ..., v_k]` and an index `j ≤ k - 2`, the simple transform reverses the
suffix strictly after `v_j`, producing `[v₀, ..., v_j, v_k, v_{k-1}, ..., v_{j+1}]`. -/
def simpleTransformList (P : List V) (j : ℕ) : List V :=
  P.take (j + 1) ++ (P.drop (j + 1)).reverse

/-- Definitional unfolding of `simpleTransformList`. -/
theorem simpleTransformList_def (P : List V) (j : ℕ) :
    simpleTransformList P j = P.take (j + 1) ++ (P.drop (j + 1)).reverse := rfl

/-- Length is invariant under `simpleTransformList`. -/
@[simp]
theorem length_simpleTransformList (P : List V) (j : ℕ) :
    (simpleTransformList P j).length = P.length := by
  simp only [simpleTransformList, List.length_append, List.length_take, List.length_reverse,
    List.length_drop]
  omega

/-- Membership is invariant under `simpleTransformList`. -/
@[simp]
theorem mem_simpleTransformList_iff (P : List V) (j : ℕ) (x : V) :
    x ∈ simpleTransformList P j ↔ x ∈ P := by
  simp only [simpleTransformList, List.mem_append, List.mem_reverse]
  conv_rhs => rw [← List.take_append_drop (j + 1) P]
  simp only [List.mem_append]

/-- `simpleTransformList` preserves `head?`. -/
@[simp]
theorem head?_simpleTransformList (P : List V) (j : ℕ) :
    (simpleTransformList P j).head? = P.head? := by
  cases P with
  | nil => rfl
  | cons a t => simp [simpleTransformList]

/-- `simpleTransformList` preserves `Nodup`. -/
theorem nodup_simpleTransformList {P : List V} (hnd : P.Nodup) (j : ℕ) :
    (simpleTransformList P j).Nodup := by
  have hsplit : (P.take (j + 1) ++ P.drop (j + 1)).Nodup := by
    rwa [List.take_append_drop]
  rw [List.nodup_append] at hsplit
  simp only [simpleTransformList, List.nodup_append, List.nodup_reverse, List.mem_reverse]
  exact ⟨hsplit.1, hsplit.2.1, hsplit.2.2⟩

/-- `simpleTransformList` preserves `IsGraphPath` when the terminal vertex is adjacent to `P[j]`. -/
theorem isGraphPath_simpleTransformList {G : SimpleGraph V} {P : List V} (hP : IsGraphPath G P)
    {j : ℕ} (hj : j + 2 < P.length) (hadj : G.Adj P[P.length - 1] P[j]) :
    IsGraphPath G (simpleTransformList P j) := by
  have hne : simpleTransformList P j ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [length_simpleTransformList, List.length_nil] at this
    omega
  refine ⟨hne, nodup_simpleTransformList hP.2.1 j, ?_⟩
  simp only [simpleTransformList]
  rw [List.isChain_append]
  have h1 : (P.take (j + 1)).IsChain G.Adj := hP.2.2.take (j + 1)
  have h2 : (P.drop (j + 1)).reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    exact (hP.2.2.drop (j + 1)).imp fun _ _ h ↦ h.symm
  refine ⟨h1, h2, fun x hx z hz ↦ ?_⟩
  have htake_ne : P.take (j + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take, List.length_nil, Nat.min_eq_left (by omega)] at this
    omega
  have hdrop_ne : P.drop (j + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_drop, List.length_nil] at this
    omega
  have hx_eq : x = P[j] := by
    rw [List.getLast?_eq_some_getLast htake_ne, Option.mem_def, Option.some.injEq] at hx
    rw [← hx, List.getLast_eq_getElem]
    simp only [List.length_take, Nat.min_eq_left (by omega : j + 1 ≤ P.length),
      Nat.add_sub_cancel, List.getElem_take]
  have hz_eq : z = P[P.length - 1] := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hdrop_ne, Option.mem_def,
      Option.some.injEq] at hz
    rw [← hz, List.getLast_eq_getElem]
    simp only [List.length_drop, List.getElem_drop]
    congr 1
    omega
  rw [hx_eq, hz_eq]
  exact hadj.symm

/-- Prefix invariance under `simpleTransformList`: elements at indices `≤ j` are unchanged. -/
theorem take_simpleTransformList_of_le (P : List V) {j m : ℕ} (hj : j + 1 ≤ P.length)
    (hm : m ≤ j + 1) :
    (simpleTransformList P j).take m = P.take m := by
  simp only [simpleTransformList]
  rw [List.take_append_of_le_length (by
    rw [List.length_take, Nat.min_eq_left hj]; exact hm), List.take_take, Nat.min_eq_left hm]

/-- Predicate asserting that `P'` is obtained from the graph path `P` by a single simple transform
in `G`. -/
def IsSimpleTransform (G : SimpleGraph V) (P P' : List V) : Prop :=
  IsGraphPath G P ∧ ∃ (j : ℕ) (hj : j + 2 < P.length),
    G.Adj P[P.length - 1] P[j] ∧ P' = simpleTransformList P j

/-- The simple-transform relation `IsSimpleTransform G` is symmetric. -/
theorem IsSimpleTransform.symm {G : SimpleGraph V} {P P' : List V}
    (h : IsSimpleTransform G P P') : IsSimpleTransform G P' P := by
  obtain ⟨hP, j, hj, hadj, rfl⟩ := h
  let Q := simpleTransformList P j
  have hQ_len : Q.length = P.length := length_simpleTransformList P j
  refine ⟨isGraphPath_simpleTransformList hP hj hadj, j,
    by rw [hQ_len]; omega, ?_, ?_⟩
  · have hlast : Q[Q.length - 1]'(by omega) = P[j + 1] := by
      simp only [Q, simpleTransformList]
      rw [List.getElem_append_right (by
        simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop,
          Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
        omega)]
      simp only [List.length_append, List.length_take,
        Nat.min_eq_left (by omega : j + 1 ≤ P.length),
        List.getElem_reverse, List.length_reverse, List.length_drop, List.getElem_drop]
      congr 1
      omega
    have hj_elem : Q[j]'(by omega) = P[j] := by
      simp only [Q, simpleTransformList]
      rw [List.getElem_append_left (by
        rw [List.length_take, Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
        omega), List.getElem_take]
    rw [hlast, hj_elem]
    exact ((List.isChain_iff_getElem.mp hP.2.2) j (by omega)).symm
  · simp only [simpleTransformList]
    have hlen_take : (P.take (j + 1)).length = j + 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have htake : (P.take (j + 1) ++ (P.drop (j + 1)).reverse).take (j + 1) = P.take (j + 1) := by
      rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
    have hdrop : (P.take (j + 1) ++ (P.drop (j + 1)).reverse).drop (j + 1) =
        (P.drop (j + 1)).reverse := by
      rw [List.drop_append_of_le_length (by omega), List.drop_take, Nat.sub_self, List.take_zero,
        List.nil_append]
    rw [htake, hdrop, List.reverse_reverse, List.take_append_drop]

/-- `IsSimpleTransform` preserves `IsLongestStartPath G v₀`. -/
theorem IsSimpleTransform.isLongestStartPath {G : SimpleGraph V} {v₀ : V} {P P' : List V}
    (hP : IsLongestStartPath G v₀ P) (htr : IsSimpleTransform G P P') :
    IsLongestStartPath G v₀ P' := by
  obtain ⟨_, j, hj, hadj, rfl⟩ := htr
  refine ⟨isGraphPath_simpleTransformList hP.1 hj hadj, by simpa using hP.2.1,
    fun Q hQ hQhead ↦ ?_⟩
  simpa using hP.2.2 Q hQ hQhead

/-- Transform reachability `P' ∈ 𝒯(G, P, v₀)` via finite sequences of simple transforms. -/
def TransformRel (G : SimpleGraph V) (P P' : List V) : Prop :=
  Relation.ReflTransGen (IsSimpleTransform G) P P'

/-- The transform reachability relation `TransformRel G` is symmetric. -/
theorem TransformRel.symm {G : SimpleGraph V} {P P' : List V} (h : TransformRel G P P') :
    TransformRel G P' P := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- `TransformRel` preserves `IsLongestStartPath G v₀`. -/
theorem TransformRel.isLongestStartPath {G : SimpleGraph V} {v₀ : V} {P P' : List V}
    (hP : IsLongestStartPath G v₀ P) (h : TransformRel G P P') :
    IsLongestStartPath G v₀ P' := by
  induction h with
  | refl => exact hP
  | tail _ hstep ih => exact IsSimpleTransform.isLongestStartPath ih hstep

/-- `TransformRel` preserves list length. -/
theorem TransformRel.length_eq {G : SimpleGraph V} {P P' : List V} (h : TransformRel G P P') :
    P'.length = P.length := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨_, j, _, _, rfl⟩ := hstep
    simp [ih]

/-- `TransformRel` preserves `head?`. -/
theorem TransformRel.head?_eq {G : SimpleGraph V} {P P' : List V} (h : TransformRel G P P') :
    P'.head? = P.head? := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨_, j, _, _, rfl⟩ := hstep
    simp [ih]

/-- `TransformRel` preserves vertex membership. -/
theorem TransformRel.mem_iff {G : SimpleGraph V} {P P' : List V} (h : TransformRel G P P')
    (x : V) : x ∈ P' ↔ x ∈ P := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨_, j, _, _, rfl⟩ := hstep
    simp [ih]

end SimpleTransforms

/-! ### Terminal Sets `L`, `L⁰`, `L*`, Twins, and Cycle Weight Invariance -/

section TerminalSetsAndPivots

variable {V : Type*}

/-- The finset `L(G, P, v₀)` of terminal vertices of transform-reachable paths from `P`. -/
noncomputable def terminalSet [Fintype V] (G : SimpleGraph V) (P : List V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ P', TransformRel G P P' ∧ P'.getLast? = some v

/-- Membership characterization of `terminalSet G P`. -/
theorem mem_terminalSet_iff [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) :
    v ∈ terminalSet G P ↔ ∃ P', TransformRel G P P' ∧ P'.getLast? = some v := by
  classical
  simp [terminalSet]

/-- The terminal vertex of `P` belongs to `terminalSet G P`. -/
theorem getLast_mem_terminalSet [Fintype V] (G : SimpleGraph V) {P : List V} (hP : P ≠ []) :
    P.getLast hP ∈ terminalSet G P := by
  classical
  simp only [terminalSet, mem_filter, mem_univ, true_and]
  exact ⟨P, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP⟩

/-- Every element of `terminalSet G P` lies in `P`. -/
theorem mem_of_mem_terminalSet [Fintype V] {G : SimpleGraph V} {P : List V} {v : V}
    (hv : v ∈ terminalSet G P) : v ∈ P := by
  classical
  simp only [terminalSet, mem_filter, mem_univ, true_and] at hv
  obtain ⟨P', htr, hlast⟩ := hv
  have hvP' : v ∈ P' := List.mem_of_getLast? hlast
  exact (htr.mem_iff v).mp hvP'

/-- The finset `L⁰(G, P, v₀)` of vertices outside `P` sharing the exact neighborhood of some
vertex in `L(G, P, v₀)`. -/
noncomputable def twinTerminalSet [Fintype V] (G : SimpleGraph V) (P : List V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    v ∉ P ∧ ∃ v' ∈ terminalSet G P, G.neighborSet v = G.neighborSet v'

/-- Membership characterization of `twinTerminalSet G P`. -/
theorem mem_twinTerminalSet_iff [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) :
    v ∈ twinTerminalSet G P ↔
      v ∉ P ∧ ∃ v' ∈ terminalSet G P, G.neighborSet v = G.neighborSet v' := by
  classical
  simp [twinTerminalSet]

/-- The extended terminal set `L*(G, P, v₀) = L(G, P, v₀) ∪ L⁰(G, P, v₀)`. -/
noncomputable def extTerminalSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : List V) :
    Finset V :=
  terminalSet G P ∪ twinTerminalSet G P

/-- Definitional unfolding of `extTerminalSet`. -/
theorem extTerminalSet_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : List V) :
    extTerminalSet G P = terminalSet G P ∪ twinTerminalSet G P := rfl

/-- `extTerminalSet G P` is always nonempty when `P ≠ []`. -/
theorem extTerminalSet_nonempty [Fintype V] [DecidableEq V] (G : SimpleGraph V) {P : List V}
    (hP : P ≠ []) : (extTerminalSet G P).Nonempty :=
  ⟨P.getLast hP, Finset.mem_union_left _ (getLast_mem_terminalSet G hP)⟩

/-- `L(G, P, v₀)` and `L⁰(G, P, v₀)` are disjoint. -/
theorem disjoint_terminalSet_twinTerminalSet [Fintype V] (G : SimpleGraph V) (P : List V) :
    Disjoint (terminalSet G P) (twinTerminalSet G P) := by
  classical
  rw [Finset.disjoint_left]
  intro v hvL hv0
  simp only [twinTerminalSet, mem_filter] at hv0
  exact hv0.2.1 (mem_of_mem_terminalSet hvL)

/-- A fixed twin `tw(v) ∈ L(G, P, v₀)` sharing the neighborhood of `v` for `v ∈ L⁰(G, P, v₀)`. -/
noncomputable def twinVertex [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) : V := by
  classical
  exact if hv : v ∈ twinTerminalSet G P then
    ((mem_filter.mp hv).2.2).choose
  else v

/-- Specification of `twinVertex` on `twinTerminalSet G P`. -/
theorem twinVertex_spec [Fintype V] {G : SimpleGraph V} {P : List V} {v : V}
    (hv : v ∈ twinTerminalSet G P) :
    twinVertex G P v ∈ terminalSet G P ∧ G.neighborSet v = G.neighborSet (twinVertex G P v) := by
  classical
  simp only [twinVertex, hv, ↓reduceDIte]
  exact ((mem_filter.mp hv).2.2).choose_spec

/-- Membership of a path `Q` in the modified terminal-path family `𝒯_v` for `v ∈ L*(G, P, v₀)`. -/
noncomputable def isTerminalPath [Fintype V] (G : SimpleGraph V) (P : List V) (v : V)
    (Q : List V) : Prop :=
  (v ∈ terminalSet G P ∧ TransformRel G P Q ∧ Q.getLast? = some v) ∨
    (v ∈ twinTerminalSet G P ∧ ∃ Q₀, TransformRel G P Q₀ ∧
      Q₀.getLast? = some (twinVertex G P v) ∧ Q = Q₀.dropLast ++ [v])

/-- Every `v ∈ extTerminalSet G P` admits at least one path `Q` with `isTerminalPath G P v Q`. -/
theorem exists_isTerminalPath [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : List V} {v : V}
    (hv : v ∈ extTerminalSet G P) : ∃ Q : List V, isTerminalPath G P v Q := by
  classical
  rw [extTerminalSet, mem_union] at hv
  rcases hv with hvL | hv0
  · have hvL' := hvL
    simp only [terminalSet, mem_filter, mem_univ, true_and] at hvL'
    obtain ⟨Q, htr, hlast⟩ := hvL'
    exact ⟨Q, Or.inl ⟨hvL, htr, hlast⟩⟩
  · obtain ⟨htw_mem, _⟩ := twinVertex_spec hv0
    simp only [terminalSet, mem_filter, mem_univ, true_and] at htw_mem
    obtain ⟨Q₀, htr, hlast⟩ := htw_mem
    exact ⟨Q₀.dropLast ++ [v], Or.inr ⟨hv0, Q₀, htr, hlast, rfl⟩⟩

/-- Every `Q` in `𝒯_v` (`v ∈ L*(G, P, v₀)`) is a longest `v₀`-path of the same length as `P`
ending at `v`. -/
theorem isLongestStartPath_of_isTerminalPath [Fintype V] {G : SimpleGraph V} {v₀ : V} {P : List V}
    (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V} {Q : List V}
    (hQ : isTerminalPath G P v Q) :
    IsLongestStartPath G v₀ Q ∧ Q.length = P.length ∧ Q.getLast? = some v := by
  rcases hQ with ⟨_, htr, hlast⟩ | ⟨hv0, Q₀, htr, hlast₀, rfl⟩
  · exact ⟨htr.isLongestStartPath hP, htr.length_eq, hlast⟩
  · have hQ₀ := htr.isLongestStartPath hP
    have hlen₀ : Q₀.length = P.length := htr.length_eq
    have hv_not_P : v ∉ P := by
      classical
      simp only [twinTerminalSet, mem_filter] at hv0
      exact hv0.2.1
    have hv_not_Q₀ : v ∉ Q₀ := fun h ↦ hv_not_P ((htr.mem_iff v).mp h)
    have hdrop_ne : Q₀.dropLast ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hlast_eq : Q₀.getLast hQ₀.1.1 = twinVertex G P v := by
      have := List.getLast?_eq_some_getLast hQ₀.1.1
      rw [hlast₀, Option.some.injEq] at this
      exact this.symm
    have hQ₀_split : Q₀ = Q₀.dropLast ++ [twinVertex G P v] := by
      rw [← hlast_eq]
      exact (List.dropLast_append_getLast hQ₀.1.1).symm
    have hchain : (Q₀.dropLast ++ [v]).IsChain G.Adj := by
      have hchain₀ := hQ₀.1.2.2
      rw [hQ₀_split, List.isChain_append] at hchain₀
      rw [List.isChain_append]
      refine ⟨hchain₀.1, List.isChain_singleton v, fun x hx z hz ↦ ?_⟩
      have hadj_tw : G.Adj x (twinVertex G P v) := hchain₀.2.2 x hx (twinVertex G P v) (by simp)
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hz
      subst hz
      have hnb : twinVertex G P v ∈ G.neighborSet x := hadj_tw
      rw [G.mem_neighborSet, G.adj_comm, ← G.mem_neighborSet, ← (twinVertex_spec hv0).2,
        G.mem_neighborSet, G.adj_comm] at hnb
      exact hnb
    have hnodup : (Q₀.dropLast ++ [v]).Nodup :=
      List.nodup_append.mpr ⟨hQ₀.1.2.1.sublist (List.dropLast_sublist Q₀), List.nodup_singleton v,
        fun x hx z hz ↦ by
          rw [List.mem_singleton] at hz; subst hz
          exact fun hxv ↦ hv_not_Q₀ (hxv ▸ List.dropLast_subset Q₀ hx)⟩
    have hhead : (Q₀.dropLast ++ [v]).head? = some v₀ := by
      rw [List.head?_append_of_ne_nil _ hdrop_ne]
      have hhead₀ : Q₀.head? = some v₀ := hQ₀.2.1
      rw [hQ₀_split, List.head?_append_of_ne_nil _ hdrop_ne] at hhead₀
      exact hhead₀
    have hlen_new : (Q₀.dropLast ++ [v]).length = P.length := by
      simp [hlen₀]
      omega
    refine ⟨⟨⟨List.append_ne_nil_of_left_ne_nil hdrop_ne _, hnodup, hchain⟩, hhead,
      fun R hR hRhead ↦ hlen_new ▸ hP.2.2 R hR hRhead⟩, hlen_new, by simp⟩

/-- The set `S_v = N(v) \ L(G, P, v₀)` of neighbors of `v` outside the terminal set. -/
noncomputable def extNeighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List V) (v : V) : Finset V := by
  classical
  exact G.neighborFinset v \ terminalSet G P

/-- For `v ∈ extTerminalSet G P`, `v` has no neighbors in `twinTerminalSet G P`, so
`G.neighborFinset v \ extTerminalSet G P = extNeighbors G P v`. -/
theorem sdiff_extTerminalSet_eq_extNeighbors [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∈ extTerminalSet G P) :
    G.neighborFinset v \ extTerminalSet G P = extNeighbors G P v := by
  classical
  obtain ⟨Q, hQ⟩ := exists_isTerminalPath hv
  obtain ⟨hQ_long, _, hQ_last⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  have hv_last : Q.getLast hQ_long.1.1 = v := by
    have := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [hQ_last, Option.some.injEq] at this
    exact this.symm
  have hQ_sub : ∀ x ∈ Q, x ∈ P ∨ x = v := by
    intro x hx
    rcases hQ with ⟨_, htr, _⟩ | ⟨_, Q₀, htr, _, rfl⟩
    · exact Or.inl ((htr.mem_iff x).mp hx)
    · rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inl ((htr.mem_iff x).mp (List.dropLast_subset Q₀ hx))
      · exact Or.inr rfl
  ext y
  simp only [extTerminalSet, extNeighbors, mem_sdiff, mem_union, not_or, mem_neighborFinset]
  refine ⟨fun ⟨hadj, hyL, _⟩ ↦ ⟨hadj, hyL⟩, fun ⟨hadj, hyL⟩ ↦ ⟨hadj, hyL, fun hy0 ↦ ?_⟩⟩
  have hy_in_Q : y ∈ Q := hQ_long.mem_of_adj_getLast (hv_last.symm ▸ hadj)
  simp only [twinTerminalSet, mem_filter] at hy0
  rcases hQ_sub y hy_in_Q with hyP | rfl
  · exact hy0.2.1 hyP
  · exact G.loopless.irrefl _ hadj

/-- Every twin vertex `v ∈ L⁰(G, P, v₀)` has the same cycle weight as its twin `tw(v)`. -/
theorem vertexCycleWeight_twinVertex [Fintype V] {G : SimpleGraph V} {P : List V} {v : V}
    (hv : v ∈ twinTerminalSet G P) :
    vertexCycleWeight G v = vertexCycleWeight G (twinVertex G P v) := by
  classical
  obtain ⟨htwL, hnb⟩ := twinVertex_spec hv
  have hv_not_P : v ∉ P := (mem_filter.mp hv).2.1
  have htw_in_P : twinVertex G P v ∈ P := mem_of_mem_terminalSet htwL
  have hv_ne_tw : v ≠ twinVertex G P v := fun h ↦ hv_not_P (h ▸ htw_in_P)
  have hadj_iff : ∀ z : V, G.Adj v z ↔ G.Adj (twinVertex G P v) z := fun z ↦ by
    rw [← G.mem_neighborSet, hnb, G.mem_neighborSet]
  have transfer (a b : V) (hab : a ≠ b) (hnb_ab : ∀ z, G.Adj a z ↔ G.Adj b z) :
      vertexCycleWeight G a ≤ vertexCycleWeight G b := by
    by_cases ha2 : vertexCycleWeight G a = 2
    · rw [ha2]; exact two_le_vertexCycleWeight G b
    · have hgt : 2 < vertexCycleWeight G a := by have := two_le_vertexCycleWeight G a; omega
      obtain ⟨u, c, hc, ha_c, hclen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt
      by_cases hb_c : b ∈ c.support
      · exact hclen ▸ le_vertexCycleWeight hc hb_c
      · let c' := c.rotate a ha_c
        have hc' : c'.IsCycle := hc.rotate ha_c
        have hlen_c : c'.length = c.length := Walk.length_rotate c a ha_c
        cases hc'_eq : c' with
        | nil => exact absurd hc'_eq hc'.ne_nil
        | cons hadj1 p =>
          rename_i y
          rw [hc'_eq, Walk.length_cons] at hlen_c
          have h3 := hc.three_le_length
          have hp_path : p.IsPath := by
            have hc'' : (Walk.cons hadj1 p).IsCycle := hc'_eq ▸ hc'
            simpa using (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc'').1
          have hb_p : b ∉ p.support := by
            intro hbp
            apply hb_c
            rw [← Walk.mem_support_rotate_iff c a ha_c]
            change b ∈ c'.support
            rw [hc'_eq, Walk.support_cons]
            exact List.mem_cons_of_mem a hbp
          cases hp_rev : p.reverse with
          | nil =>
            have : p.reverse.length = 0 := by rw [hp_rev]; rfl
            rw [Walk.length_reverse] at this
            omega
          | cons hadj_aw q =>
            rename_i w
            have hq_path : q.IsPath := by
              have hrev_path : p.reverse.IsPath := hp_path.reverse
              rw [hp_rev] at hrev_path
              exact hrev_path.of_cons
            have hadj_b_y : G.Adj b y := (hnb_ab y).mp hadj1
            have hadj_w_b : G.Adj w b := ((hnb_ab w).mp hadj_aw).symm
            let hbq_walk : G.Walk b w := Walk.cons hadj_b_y q.reverse
            have hbq_path : hbq_walk.IsPath := by
              refine hq_path.reverse.cons (h := hadj_b_y) fun hb_q ↦ hb_p ?_
              rw [Walk.support_reverse, List.mem_reverse] at hb_q
              have hb_rev : b ∈ p.reverse.support := by
                rw [hp_rev, Walk.support_cons]
                exact List.mem_cons_of_mem a hb_q
              rwa [Walk.support_reverse, List.mem_reverse] at hb_rev
            have hbq_gp := isGraphPath_support hbq_path
            have hlen_q : q.length + 1 = p.length := by
              have := congrArg Walk.length hp_rev
              rw [Walk.length_reverse, Walk.length_cons] at this
              omega
            have hle := hbq_gp.length_le_vertexCycleWeight_of_adj (by
              simp only [hbq_walk, Walk.length_support, Walk.length_cons, Walk.length_reverse]
              omega) (by
              have hlast : hbq_walk.support.getLast hbq_walk.support_ne_nil = w :=
                Walk.getLast_support hbq_walk
              rw [hlast]
              exact hadj_w_b) hbq_walk.start_mem_support
            simp only [hbq_walk, Walk.length_support, Walk.length_cons, Walk.length_reverse] at hle
            omega
  exact le_antisymm (transfer v _ hv_ne_tw hadj_iff)
    (transfer _ v hv_ne_tw.symm fun z ↦ (hadj_iff z).symm)

end TerminalSetsAndPivots

end

end Papers.arxiv_2504_01501
