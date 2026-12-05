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

/-
Source paper attribution (adapted work):
Title: Vertex-Based Localization of Erdos-Gallai Theorems for Paths and Cycles
Authors: Rajat Adak, L. Sunil Chandran
Source: arXiv:2504.01501, https://arxiv.org/abs/2504.01501
Copyright: Copyright (c) 2025 Rajat Adak, L. Sunil Chandran (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
         https://creativecommons.org/licenses/by/4.0/
         Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided "as is" without warranties or conditions of any kind
                     (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from arXiv:2504.01501.
Non-endorsement: The original authors and licensors do not endorse this adapted work.
-/

public import Papers.arxiv_2504_01501.CycleBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2.2 Inequality and Tightness Characterization (Sections 2.2.3 & 2.2.4)

This module formalizes the global cycle-weight inequality of Theorem 2.2 (`main inequation`) and
the preprocessing tightness lemmas of Section 2.2.4 of Adak and Chandran (`arXiv:2504.01501`):

- `two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub` and
  `card_edgeFinset_le_sum_vertexCycleWeight_sub_div_two` (Equation (13), `main inequation`);
- `eq_conditions_of_cycleBound_eq`: the three tightness equations (16)–(18) (`c = l + s`, `eq:9`,
  and `c_i(v) = c(v)`) for extremal graphs;
- `connected_of_cycleBound_eq` (Lemma 2.14, `connected`): every extremal graph is connected;
- `two_le_card_terminalSet_of_minDegree_ge_two` (Remark 2.15, `|L| > 1`): when `δ(G) ≥ 2`,
  `|L(G, P, u)| ≥ 2`.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section CycleBoundAndTightness

variable {V : Type*}

/-- Every vertex `u` with `0 < G.degree u` admits a longest `u`-path of length at least `2`. -/
theorem exists_isLongestStartPath_two_le_of_degree_pos [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} (hu : 0 < G.degree u) :
    ∃ P : List V, IsLongestStartPath G u P ∧ 2 ≤ P.length := by
  obtain ⟨P, hP⟩ := exists_isLongestStartPath G u
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree u ▸ hu)
  rw [mem_neighborFinset] at hw
  have hne : u ≠ w := G.ne_of_adj hw
  have hgp : IsGraphPath G [u, w] := ⟨by simp, by simp [hne], by simp [hw]⟩
  have hle := hP.2.2 [u, w] hgp rfl
  simp only [List.length_cons, List.length_nil] at hle
  exact ⟨P, hP, hle⟩

/-- Helper comparing `∑ x ∈ univ.erase w', vertexCycleWeight (G.induce S) x`
with `∑ v ∈ univ.erase (w' : V) \ L, vertexCycleWeight G v` for `S = Lᶜ`. -/
private theorem sum_vertexCycleWeight_induce_erase_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset V) (S : Set V) [Fintype S]
    (hS : ∀ v : V, v ∈ S ↔ v ∉ L) (w' : S) :
    ∑ x ∈ Finset.univ.erase w', vertexCycleWeight (G.induce S) x ≤
      ∑ v ∈ Finset.univ.erase (w' : V) \ L, vertexCycleWeight G v := by
  have hle : ∑ x ∈ Finset.univ.erase w', vertexCycleWeight (G.induce S) x ≤
      ∑ x ∈ Finset.univ.erase w', vertexCycleWeight G (x : V) :=
    Finset.sum_le_sum fun x _ ↦ vertexCycleWeight_induce_le G S x
  refine hle.trans_eq ?_
  refine Finset.sum_bij
    (fun (x : S) (_ : x ∈ Finset.univ.erase w') ↦ (x : V))
    (fun x hx ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff] at hx ⊢
      exact ⟨fun h ↦ hx (Subtype.ext h), (hS x).mp x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hv
      exact ⟨⟨v, (hS v).mpr hv.2⟩, by simp [Subtype.ext_iff, hv.1], rfl⟩)
    (fun _ _ ↦ rfl)

/-- Helper comparing `∑ x ∈ univ.erase w', vertexCycleWeight (G.induce S) x`
with `∑ v ∈ univ.erase w, vertexCycleWeight G v` for `S = {w}ᶜ`. -/
private theorem sum_vertexCycleWeight_induce_ne_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V) (S : Set V) [Fintype S]
    (hS : ∀ v : V, v ∈ S ↔ v ≠ w) (w' : S) :
    ∑ x ∈ Finset.univ.erase w', vertexCycleWeight (G.induce S) x ≤
      ∑ v ∈ Finset.univ.erase w, vertexCycleWeight G v := by
  have h1 : ∑ x ∈ Finset.univ.erase w', vertexCycleWeight (G.induce S) x ≤
      ∑ x : S, vertexCycleWeight (G.induce S) x :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : ∑ x : S, vertexCycleWeight (G.induce S) x ≤
      ∑ x : S, vertexCycleWeight G (x : V) :=
    Finset.sum_le_sum fun x _ ↦ vertexCycleWeight_induce_le G S x
  refine (h1.trans h2).trans_eq ?_
  refine Finset.sum_bij
    (fun (x : S) (_ : x ∈ Finset.univ) ↦ (x : V))
    (fun x _ ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact (hS x).mp x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
      exact ⟨⟨v, (hS v).mpr hv⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end CycleBoundAndTightness

section CycleBoundInduction

/-- Well-founded recursion helper for the vertex-localized cycle inequality across induced
subgraphs. -/
private theorem two_mul_card_edgeFinset_le_aux {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) :
    2 * H.edgeFinset.card ≤ ∑ v ∈ Finset.univ.erase w, vertexCycleWeight H v := by
  by_cases hw_deg : 0 < H.degree w
  · obtain ⟨P, hP, hP2⟩ := exists_isLongestStartPath_two_le_of_degree_pos H hw_deg
    have hstep : ∀ (L : Finset W), w ∉ L → L.Nonempty →
        2 * (incidentEdges H L).card ≤ ∑ v ∈ L, vertexCycleWeight H v →
        2 * H.edgeFinset.card ≤ ∑ v ∈ Finset.univ.erase w, vertexCycleWeight H v := by
      intro L hw_not_L hL_ne hloc
      have _hcard' : Fintype.card {v : W | v ∉ L} < Fintype.card W := by
        obtain ⟨x, hxL⟩ := hL_ne
        exact Fintype.card_subtype_lt (p := fun v ↦ v ∉ L) (x := x) (by simp [hxL])
      have hIH := two_mul_card_edgeFinset_le_aux (H.induce {v : W | v ∉ L}) ⟨w, hw_not_L⟩
      have hmono := sum_vertexCycleWeight_induce_erase_le H L {v : W | v ∉ L}
        (fun _ ↦ Iff.rfl) ⟨w, hw_not_L⟩
      have hL_sub : L ⊆ Finset.univ.erase w := by
        intro v hv
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun h ↦ hw_not_L (h ▸ hv)
      have hsum_split : ∑ v ∈ Finset.univ.erase w, vertexCycleWeight H v =
          (∑ v ∈ L, vertexCycleWeight H v) +
            ∑ v ∈ Finset.univ.erase w \ L, vertexCycleWeight H v := by
        rw [← Finset.sum_sdiff hL_sub, Nat.add_comm]
      have hpart := card_edgeFinset_eq_card_incidentEdges_add_induce H L
      calc 2 * H.edgeFinset.card
          = 2 * ((incidentEdges H L).card + (H.induce {v : W | v ∉ L}).edgeFinset.card) := by
            rw [hpart]
        _ = 2 * (incidentEdges H L).card + 2 * (H.induce {v : W | v ∉ L}).edgeFinset.card := by
            ring
        _ ≤ (∑ v ∈ L, vertexCycleWeight H v) +
              ∑ x ∈ Finset.univ.erase (⟨w, hw_not_L⟩ : {v : W | v ∉ L}),
                vertexCycleWeight (H.induce {v : W | v ∉ L}) x :=
            Nat.add_le_add hloc hIH
        _ ≤ (∑ v ∈ L, vertexCycleWeight H v) +
              ∑ v ∈ Finset.univ.erase w \ L, vertexCycleWeight H v :=
            Nat.add_le_add_left hmono _
        _ = ∑ v ∈ Finset.univ.erase w, vertexCycleWeight H v := hsum_split.symm
    exact hstep (extTerminalSet H P) (start_not_mem_extTerminalSet hP hP2)
      (extTerminalSet_nonempty H hP.1.1)
      (two_mul_card_incidentEdges_extTerminalSet_le hP hP2).1
  · have hw_zero : H.degree w = 0 := by omega
    by_cases hE_empty : H.edgeFinset = ∅
    · simp [hE_empty]
    · have hE_ne : H.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_empty
      have hinc_zero : (incidentEdges H {w}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [mem_incidentEdges_iff, mem_edgeFinset, Finset.mem_singleton,
          exists_eq_left] at he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at he
          rcases he.2 with rfl | rfl
          · have : b ∈ H.neighborFinset w := (SimpleGraph.mem_neighborFinset H w b).mpr he.1
            have hpos : 0 < H.degree w := by
              rw [← H.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b, this⟩
            omega
          · have : a ∈ H.neighborFinset w := (SimpleGraph.mem_neighborFinset H w a).mpr he.1.symm
            have hpos : 0 < H.degree w := by
              rw [← H.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨a, this⟩
            omega
      have hpart := card_edgeFinset_eq_card_incidentEdges_add_induce H {w}
      have hH'_nonempty : Nonempty {v : W | v ∉ ({w} : Finset W)} := by
        obtain ⟨e, he⟩ := hE_ne
        induction e using Sym2.ind with
        | _ a b =>
          by_cases haw : a = w
          · subst haw
            have hb_mem : b ∈ H.neighborFinset a :=
              (SimpleGraph.mem_neighborFinset H a b).mpr (by simpa using he)
            have hpos : 0 < H.degree a := by
              rw [← H.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b, hb_mem⟩
            omega
          · exact ⟨⟨a, by simp [haw]⟩⟩
      obtain ⟨w'⟩ := hH'_nonempty
      have _hcard' : Fintype.card {v : W | v ∉ ({w} : Finset W)} < Fintype.card W :=
        Fintype.card_subtype_lt (x := w) (by simp)
      have hIH := two_mul_card_edgeFinset_le_aux (H.induce {v : W | v ∉ ({w} : Finset W)}) w'
      have hsum_le := sum_vertexCycleWeight_induce_ne_le H w {v : W | v ∉ ({w} : Finset W)}
        (fun v ↦ by simp) w'
      calc 2 * H.edgeFinset.card
          = 2 * ((incidentEdges H {w}).card +
              (H.induce {v : W | v ∉ ({w} : Finset W)}).edgeFinset.card) := by
            rw [hpart]
        _ = 2 * (H.induce {v : W | v ∉ ({w} : Finset W)}).edgeFinset.card := by
            rw [hinc_zero]; ring
        _ ≤ ∑ x ∈ Finset.univ.erase w',
              vertexCycleWeight (H.induce {v : W | v ∉ ({w} : Finset W)}) x := hIH
        _ ≤ ∑ v ∈ Finset.univ.erase w, vertexCycleWeight H v := hsum_le
termination_by Fintype.card W
decreasing_by
  all_goals exact _hcard'

end CycleBoundInduction

section CycleTightnessSection

variable {V : Type*}

/-- Doubled integer form of the vertex-localized cycle inequality: for every finite simple graph
`G` and every vertex `u : V`, `2 * |E(G)| ≤ ∑ v ∈ univ.erase u, c(v)`. -/
theorem two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    2 * G.edgeFinset.card ≤ ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v :=
  two_mul_card_edgeFinset_le_aux G u

/-- Real-valued vertex-localized cycle inequality: for every finite simple graph `G` and every
vertex `u : V`, `|E(G)| ≤ (∑ v, c(v) / 2) - c(u) / 2`. -/
theorem card_edgeFinset_le_sum_vertexCycleWeight_sub_div_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.edgeFinset.card : ℝ) ≤
      (∑ v : V, (vertexCycleWeight G v : ℝ) / 2) - (vertexCycleWeight G u : ℝ) / 2 := by
  classical
  have hint := two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub G u
  have hreal : (2 : ℝ) * (G.edgeFinset.card : ℝ) ≤
      ∑ v ∈ Finset.univ.erase u, (vertexCycleWeight G v : ℝ) := by
    exact_mod_cast hint
  have hsum : (∑ v : V, (vertexCycleWeight G v : ℝ)) =
      (∑ v ∈ Finset.univ.erase u, (vertexCycleWeight G v : ℝ)) +
        (vertexCycleWeight G u : ℝ) :=
    (Finset.sum_erase_add Finset.univ (fun v ↦ (vertexCycleWeight G v : ℝ))
      (Finset.mem_univ u)).symm
  have hdiv : (∑ v : V, (vertexCycleWeight G v : ℝ) / 2) =
      (∑ v : V, (vertexCycleWeight G v : ℝ)) / 2 := by
    rw [Finset.sum_div]
  linarith

/-- Necessary tightness conditions when `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)` and `P` is a
longest `u`-path with `2 ≤ P.length`:
1. For every `v ∈ L*(G, P, u)`, `c(v) = |L(G, P, u)| + |S_v|` and `d(v) = |L(G, P, u)|`;
2. The induced subgraph `G₁ = G \ L*(G, P, u)` attains equality at `u`;
3. For every `v ∈ V(G₁) \ {u}`, `c_{G₁}(v) = c_G(v)`. -/
theorem eq_conditions_of_cycleBound_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length) :
    (∀ v ∈ extTerminalSet G P,
      vertexCycleWeight G v = (terminalSet G P).card + (extNeighbors G P v).card ∧
        G.degree v = (terminalSet G P).card) ∧
    (2 * (G.induce {v : V | v ∉ extTerminalSet G P}).edgeFinset.card =
      ∑ x ∈ Finset.univ.erase (⟨u, start_not_mem_extTerminalSet hP hP2⟩ :
        {v : V | v ∉ extTerminalSet G P}),
        vertexCycleWeight (G.induce {v : V | v ∉ extTerminalSet G P}) x) ∧
    (∀ (v : V) (hv : v ∉ extTerminalSet G P), v ≠ u →
      vertexCycleWeight (G.induce {w : V | w ∉ extTerminalSet G P}) ⟨v, hv⟩ =
        vertexCycleWeight G v) := by
  have hu_not_L : u ∉ extTerminalSet G P := start_not_mem_extTerminalSet hP hP2
  let G₁ := G.induce {v : V | v ∉ extTerminalSet G P}
  let u₁ : {v : V | v ∉ extTerminalSet G P} := ⟨u, hu_not_L⟩
  have hpart := card_edgeFinset_eq_card_incidentEdges_add_induce G (extTerminalSet G P)
  have hloc := two_mul_card_incidentEdges_extTerminalSet_le hP hP2
  have hIH : 2 * G₁.edgeFinset.card ≤ ∑ x ∈ Finset.univ.erase u₁, vertexCycleWeight G₁ x :=
    two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub G₁ u₁
  have hmono_le : ∀ x ∈ Finset.univ.erase u₁,
      vertexCycleWeight G₁ x ≤ vertexCycleWeight G (x : V) := fun x _ ↦
    vertexCycleWeight_induce_le G {v : V | v ∉ extTerminalSet G P} x
  have hbij_eq : ∑ x ∈ Finset.univ.erase u₁, vertexCycleWeight G (x : V) =
      ∑ v ∈ Finset.univ.erase u \ extTerminalSet G P, vertexCycleWeight G v := by
    refine Finset.sum_bij
      (fun (x : {v : V | v ∉ extTerminalSet G P}) (_ : x ∈ Finset.univ.erase u₁) ↦ (x : V))
      (fun x hx ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff] at hx ⊢
        exact ⟨fun h ↦ hx (Subtype.ext h), x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hv
        exact ⟨⟨v, hv.2⟩, by simp [Subtype.ext_iff, u₁, hv.1], rfl⟩)
      (fun _ _ ↦ rfl)
  have hL_sub : extTerminalSet G P ⊆ Finset.univ.erase u := by
    intro v hv
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h ↦ hu_not_L (h ▸ hv)
  have hsum_split : ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v =
      (∑ v ∈ extTerminalSet G P, vertexCycleWeight G v) +
        ∑ v ∈ Finset.univ.erase u \ extTerminalSet G P, vertexCycleWeight G v := by
    rw [← Finset.sum_sdiff hL_sub, Nat.add_comm]
  set A₁ := 2 * (incidentEdges G (extTerminalSet G P)).card
  set B₁ := ∑ v ∈ extTerminalSet G P, vertexCycleWeight G v
  set A₂ := 2 * G₁.edgeFinset.card
  set B₂ := ∑ x ∈ Finset.univ.erase u₁, vertexCycleWeight G₁ x
  set B₂' := ∑ x ∈ Finset.univ.erase u₁, vertexCycleWeight G (x : V)
  have hA_sum : A₁ + A₂ = B₁ + B₂' := by
    have h1 : A₁ + A₂ = 2 * G.edgeFinset.card := by
      simp only [A₁, A₂, G₁]; rw [hpart]; ring
    rw [h1, heq, hsum_split, hbij_eq]
  have hle₁ : A₁ ≤ B₁ := hloc.1
  have hle₂ : A₂ ≤ B₂ := hIH
  have hle₃ : B₂ ≤ B₂' := Finset.sum_le_sum hmono_le
  have hloc_eq : A₁ = B₁ := by omega
  have hG₁_eq : A₂ = B₂ := by omega
  have hmono_eq : B₂ = B₂' := by omega
  refine ⟨(hloc.2).mp hloc_eq, hG₁_eq, fun v hv hvu ↦ ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le hmono_le] at hmono_eq
  exact hmono_eq ⟨v, hv⟩ (by simp [Subtype.ext_iff, u₁, hvu])

/-- Splitting a trail in `G ⊔ fromEdgeSet {s(v₁, v₂)}` at an occurrence of `s(v₁, v₂)` yields
paths in `G` from the endpoints of the walk to `{v₁, v₂}`. -/
private theorem reachable_split_of_mem_edges_sup_single {G : SimpleGraph V} {v₁ v₂ : V}
    {x z : V} (w : (G ⊔ SimpleGraph.fromEdgeSet {s(v₁, v₂)}).Walk x z)
    (hnd : w.edges.Nodup) (hmem : s(v₁, v₂) ∈ w.edges) :
    (G.Reachable x v₁ ∧ G.Reachable v₂ z) ∨ (G.Reachable x v₂ ∧ G.Reachable v₁ z) := by
  induction w with
  | nil => simp at hmem
  | @cons a b d hadj r ihr =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at hmem
    by_cases heq : s(a, b) = s(v₁, v₂)
    · have hnot_r : s(v₁, v₂) ∉ r.edges := fun h ↦ hnd.1 (by convert h using 1)
      clear hnd hmem hadj ihr
      rw [Sym2.eq_iff] at heq
      have hreach_r : G.Reachable b d := by
        clear heq
        induction r with
        | nil => exact Reachable.refl _
        | @cons p q t hadj_pq s ihs =>
          rw [Walk.edges_cons, List.mem_cons, not_or] at hnot_r
          have hadj_G : G.Adj p q := by
            have h_e : s(p, q) ∈ (G ⊔ SimpleGraph.fromEdgeSet {s(v₁, v₂)}).edgeSet := hadj_pq
            simp only [edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
              Set.mem_singleton_iff] at h_e
            exact h_e.resolve_right fun h ↦ hnot_r.1 h.1.symm
          exact (Adj.reachable hadj_G).trans (ihs hnot_r.2)
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Reachable.refl _, hreach_r⟩
      · exact Or.inr ⟨Reachable.refl _, hreach_r⟩
    · have hadj_G : G.Adj a b := by
        have h_e : s(a, b) ∈ (G ⊔ SimpleGraph.fromEdgeSet {s(v₁, v₂)}).edgeSet := hadj
        simp only [edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
          Set.mem_singleton_iff] at h_e
        exact h_e.resolve_right fun h ↦ heq h.1
      have hmem_r : s(v₁, v₂) ∈ r.edges := hmem.resolve_left (Ne.symm heq)
      rcases ihr hnd.2 hmem_r with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(Adj.reachable hadj_G).trans h1, h2⟩
      · exact Or.inr ⟨(Adj.reachable hadj_G).trans h1, h2⟩

/-- Every finite simple graph attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)` is
connected. -/
theorem connected_of_cycleBound_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v) :
    G.Connected := by
  classical
  have hne : Nonempty V := ⟨u⟩
  refine ⟨fun v₁ v₂ ↦ ?_⟩
  by_contra hnot
  let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(v₁, v₂)}
  have hv₁_ne_v₂ : v₁ ≠ v₂ := fun h ↦ hnot (h ▸ Reachable.refl v₁)
  have hle_G' : G ≤ G' := le_sup_left
  have hcw_eq : ∀ v : V, vertexCycleWeight G' v = vertexCycleWeight G v := by
    intro v
    apply le_antisymm _ (vertexCycleWeight_mono_of_le hle_G' v)
    by_cases hv2 : vertexCycleWeight G' v = 2
    · rw [hv2]; exact two_le_vertexCycleWeight G v
    · have hgt : 2 < vertexCycleWeight G' v := by have := two_le_vertexCycleWeight G' v; omega
      obtain ⟨a, c, hc, hv_c, hclen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt
      have h_in_G : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
        intro e he
        have he' := c.edges_subset_edgeSet he
        simp only [G', edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
          Set.mem_singleton_iff] at he'
        rcases he' with heG | ⟨rfl, _⟩
        · exact heG
        · exfalso
          rcases reachable_split_of_mem_edges_sup_single c hc.edges_nodup he with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hnot (h2.trans h1).symm
          · exact hnot (h2.trans h1)
      let cG : G.Walk a a := c.transfer G h_in_G
      have hcG : cG.IsCycle := hc.transfer h_in_G
      have hv_cG : v ∈ cG.support := by
        dsimp only [cG]
        rwa [Walk.support_transfer]
      have hlen_cG : cG.length = c.length := Walk.length_transfer c h_in_G
      exact hclen ▸ hlen_cG ▸ le_vertexCycleWeight hcG hv_cG
  have hE_G' : G'.edgeFinset = insert s(v₁, v₂) G.edgeFinset := by
    ext e
    simp only [G', edgeFinset, Set.mem_toFinset, edgeSet_sup, Set.mem_union,
      edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_insert]
    constructor
    · rintro (heG | ⟨rfl, _⟩)
      · exact Or.inr heG
      · exact Or.inl rfl
    · rintro (rfl | heG)
      · exact Or.inr ⟨rfl, by simpa using hv₁_ne_v₂⟩
      · exact Or.inl heG
  have hnot_mem_E : s(v₁, v₂) ∉ G.edgeFinset := by
    rw [mem_edgeFinset]
    intro hadj
    exact hnot (Adj.reachable hadj)
  have hbound' := two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub G' u
  rw [Subsingleton.elim G'.fintypeEdgeSet _, hE_G',
    Finset.card_insert_of_notMem hnot_mem_E] at hbound'
  simp only [hcw_eq] at hbound'
  omega

/-- When `δ(G) ≥ 2` and `P` is a longest `u`-path with `2 ≤ P.length`, `|L(G, P, u)| ≥ 2`. -/
theorem two_le_card_terminalSet_of_minDegree_ge_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {u : V} {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length) :
    2 ≤ (terminalSet G P).card := by
  classical
  set v := P.getLast hP.1.1
  have hvL : v ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hdeg_v : 2 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg v
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hdeg_v
  rw [mem_neighborFinset] at hx hy
  have hx_P : x ∈ P := hP.mem_of_adj_getLast hx
  have hy_P : y ∈ P := hP.mem_of_adj_getLast hy
  obtain ⟨ix, hix_lt, hix_eq⟩ := List.getElem_of_mem hx_P
  obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.getElem_of_mem hy_P
  have hv_eq : P[P.length - 1]'(by omega) = v := (List.getLast_eq_getElem hP.1.1).symm
  have hix_ne_last : ix ≠ P.length - 1 := by
    intro h
    have : x = v := by rw [← hix_eq, ← hv_eq]; congr 1
    exact G.loopless.irrefl v (this ▸ hx)
  have hiy_ne_last : iy ≠ P.length - 1 := by
    intro h
    have : y = v := by rw [← hiy_eq, ← hv_eq]; congr 1
    exact G.loopless.irrefl v (this ▸ hy)
  have hix_ne_iy : ix ≠ iy := fun h ↦ hxy (by rw [← hix_eq, ← hiy_eq]; congr 1)
  have hex_j : ∃ (j : ℕ) (hj : j + 2 < P.length), G.Adj P[P.length - 1] P[j] := by
    by_cases hix2 : ix + 2 < P.length
    · exact ⟨ix, hix2, by rw [hv_eq, hix_eq]; exact hx⟩
    · exact ⟨iy, by omega, by rw [hv_eq, hiy_eq]; exact hy⟩
  obtain ⟨j, hj, hadj_j⟩ := hex_j
  let P' := simpleTransformList P j
  have hstep : IsSimpleTransform G P P' := ⟨hP.1, j, hj, hadj_j, rfl⟩
  have hP'_ne : P' ≠ [] := (isGraphPath_simpleTransformList hP.1 hj hadj_j).1
  let w := P'.getLast hP'_ne
  have hwL : w ∈ terminalSet G P :=
    (mem_terminalSet_iff G P w).mpr
      ⟨P', Relation.ReflTransGen.single hstep, List.getLast?_eq_some_getLast hP'_ne⟩
  have hw_eq : w = P[j + 1]'(by omega) := by
    simp only [w, P', simpleTransformList_def]
    rw [List.getLast_eq_getElem, List.getElem_append_right (by
      simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop,
        Nat.min_eq_left (by omega : j + 1 ≤ P.length)]
      omega)]
    simp only [List.length_append, List.length_take, Nat.min_eq_left (by omega : j + 1 ≤ P.length),
      List.getElem_reverse, List.length_reverse, List.length_drop, List.getElem_drop]
    congr 1
    omega
  have hw_ne_v : w ≠ v := by
    rw [hw_eq, ← hv_eq]
    intro heq
    have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
      (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩) (by simpa using heq)
    have hfin := Fin.mk.inj hidx
    omega
  exact Finset.one_lt_card.mpr ⟨w, hwL, v, hvL, hw_ne_v⟩

end CycleTightnessSection

end

end Papers.arxiv_2504_01501
