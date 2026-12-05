module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Elvin, Hajrudin Fejzić, and
   Youngsu Kim, "On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three",
   arXiv:2511.09391v1 (wegner2025.tex), https://arxiv.org/abs/2511.09391.
   Original paper copyright (c) 2025 Gabriel Elvin, Hajrudin Fejzić, and Youngsu Kim, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2511_09391.Basic
public import Papers.arxiv_2511_09391.InsideOutside

import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
import Papers.arxiv_2511_09391.CubicReductions
import Papers.arxiv_2511_09391.CycleExtension

/-!
# Wegner's 8-Coloring Theorem for Subcubic Planar Graphs

Completes the formalization of Gabriel Elvin, Hajrudin Fejzić, and Youngsu Kim,
*On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three* (`arXiv:2511.09391v1`,
`wegner2025.tex`). Combining the cubic and triangle reductions (`CubicReductions`), the
Inside-Outside Lemma and theta-triad Jordan separation (`InsideOutside`), and the `4`-cycle and
`5`-cycle recoloring extensions (`CycleExtension`), this module proves Wegner's `8`-coloring
theorem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_09391.colorable_eight_of_separating_short_cycle`: any separating cycle of
  length `3`, `4`, or `5` in a finite cubic planar graph yields an `8`-coloring of `G.graphPower 2`
  under the strong-induction hypothesis via the Inside-Outside Lemma.
* `Papers.arxiv_2511_09391.fourCycle_external_neighbors_or_colorable`,
  `Papers.arxiv_2511_09391.fiveCycle_external_neighbors_or_colorable`: for an empty-interior
  `4`-cycle or `5`-cycle in a finite cubic triangle-free planar graph, either the external
  neighbors are pairwise distinct and non-adjacent across diagonals or `G.graphPower 2` is
  `8`-colorable.
* `Papers.arxiv_2511_09391.colorable_graphPower_two_eight`,
  `Papers.arxiv_2511_09391.wegner_eight_coloring_theorem`,
  `Papers.arxiv_2511_09391.chromaticNumber_graphPower_two_le_eight`,
  `Papers.arxiv_2511_09391.wegner_eight_coloring_fintype_degree`: every finite subcubic
  topologically planar graph admits a distance-2 coloring with at most `8` colors.
* `Papers.arxiv_2511_09391.exists_subcubic_planar_graph_witness`: non-vacuity and sharpness
  witnessed by `wegnerSevenGraph`.

## Source correspondence

* `wegner2025.tex` (`arXiv:2511.09391v1`), Section 1 (lines 233–266, Figure `\ref{5cycle}`):
  `colorable_eight_of_separating_short_cycle`, `fourCycle_external_neighbors_or_colorable`,
  `fiveCycle_external_neighbors_or_colorable`.
* `wegner2025.tex` (`arXiv:2511.09391v1`), Section 1 Theorem (lines 97–99):
  `colorable_graphPower_two_eight`, `wegner_eight_coloring_theorem`,
  `chromaticNumber_graphPower_two_le_eight`, `wegner_eight_coloring_fintype_degree`,
  `exists_subcubic_planar_graph_witness`.
-/

public section

namespace Papers.arxiv_2511_09391

open Complex Function Set SimpleGraph TauCeti Topology

universe u

/-! ### 1. Cycle Parametrization, External Neighbors, and Separation Elimination -/

section CycleSeparation

private lemma natCard_coe_lt_of_notMem {V : Type*} [Finite V] {S : Set V} {v : V} (hv : v ∉ S) :
    Nat.card S < Nat.card V := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ V]
  exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ hv (h ▸ Set.mem_univ v))
    (Set.toFinite Set.univ)

private lemma ncard_neighborSet_induce_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) (S : Set V) (w : S) :
    ((G.induce S).neighborSet w).ncard ≤ 3 := by
  have hsub : Subtype.val '' (G.induce S).neighborSet w ⊆ G.neighborSet w.1 := by
    rintro _ ⟨x, hx, rfl⟩; exact hx
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hdeg w.1)

/-- If a finite cubic planar graph `G` has a cycle `C'` of length `3`, `4`, or `5` whose drawing
separates two vertices `u` and `w`, then `G.graphPower 2` is `8`-colorable under the
strong-induction hypothesis. -/
theorem colorable_eight_of_separating_short_cycle {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) (hcub : ∀ v : V, (G.neighborSet v).ncard = 3)
    (hih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → H.IsTopologicallyPlanar →
        (∀ w : W, (H.neighborSet w).ncard ≤ 3) → (H.graphPower 2).Colorable 8)
    {a : V} {C' : G.Walk a a} (hC' : C'.IsCycle)
    (hlen : C'.length = 3 ∨ C'.length = 4 ∨ C'.length = 5)
    (hsep : ∃ u w : V,
      TauCeti.JordanSeparates (Set.range (SimpleGraph.walkPath γ C')) (ν u) (ν w)) :
    (G.graphPower 2).Colorable 8 := by
  obtain ⟨u, w, hsep_uw⟩ := hsep
  rw [TauCeti.jordanSeparates_iff] at hsep_uw
  obtain ⟨v_in, v_out, hv_in, hv_out⟩ :
      ∃ v_in v_out : V, v_in ∈ cycleInsideVerts ν γ C' ∧ v_out ∈ cycleOutsideVerts ν γ C' :=
    hsep_uw.elim
      (fun h ↦ ⟨u, w, mem_cycleInsideVerts_iff.mpr h.1, mem_cycleOutsideVerts_iff.mpr h.2⟩)
      (fun h ↦ ⟨w, u, mem_cycleInsideVerts_iff.mpr h.2, mem_cycleOutsideVerts_iff.mpr h.1⟩)
  let S_in : Set V := {v : V | v ∈ C'.support} ∪ cycleInsideVerts ν γ C'
  let S_out : Set V := {v : V | v ∈ C'.support} ∪ cycleOutsideVerts ν γ C'
  have hv_out_not : v_out ∉ S_in := by
    rintro (hsupp | hin)
    · have hmem := (mem_range_walkPath_vertex_iff_of_isCycle hD hC' v_out).mpr hsupp
      exact Set.disjoint_left.mp (TauCeti.disjoint_self_jordanOutside _) hmem
        (mem_cycleOutsideVerts_iff.mp hv_out)
    · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _)
        (mem_cycleInsideVerts_iff.mp hin) (mem_cycleOutsideVerts_iff.mp hv_out)
  have hv_in_not : v_in ∉ S_out := by
    rintro (hsupp | hout)
    · have hmem := (mem_range_walkPath_vertex_iff_of_isCycle hD hC' v_in).mpr hsupp
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _)
        (mem_cycleInsideVerts_iff.mp hv_in) hmem
    · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _)
        (mem_cycleInsideVerts_iff.mp hv_in) (mem_cycleOutsideVerts_iff.mp hout)
  have hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3 := fun v ↦ (hcub v).le
  have hcol_in : IsDistTwoColorable (G.induce S_in) 8 :=
    isDistTwoColorable_iff_colorable_graphPower_two.mpr <|
      hih (natCard_coe_lt_of_notMem hv_out_not) (hD.isTopologicallyPlanar.induce S_in)
        (ncard_neighborSet_induce_le hdeg S_in)
  have hcol_out : IsDistTwoColorable (G.induce S_out) 8 :=
    isDistTwoColorable_iff_colorable_graphPower_two.mpr <|
      hih (natCard_coe_lt_of_notMem hv_in_not) (hD.isTopologicallyPlanar.induce S_out)
        (ncard_neighborSet_induce_le hdeg S_out)
  exact isDistTwoColorable_iff_colorable_graphPower_two.mp
    (insideOutside_lemma hD hcub hC' hlen hcol_in hcol_out)

private lemma not_triangle_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) : False := by
  classical
  refine hcf {a, b, c} ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (huv rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (huv rfl).elim
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc.ne]
    · simp [hab.ne, hac.ne]

private lemma mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (e : Sym2 V),
      e ∈ p.edges ↔ ∃ i < p.length, e = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, e => by simp
  | _, _, .cons h q, e => by
    rw [Walk.edges_cons, List.mem_cons, mem_edges_iff_exists_getVert q e]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl (by simp)
      | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, by simp⟩

private lemma getVert_succ_eq_cycle_param {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} {k : ℕ} [NeZero k] (hc_len : c.length = k)
    {x : Fin k → V} (hx_eq : ∀ i : Fin k, x i = c.getVert i.1) (i : Fin k) :
    c.getVert (i.1 + 1) = x (i + 1) := by
  by_cases hlt : i.1 + 1 < k
  · have h1k : 1 < k := by omega
    have hval : (i + 1).1 = i.1 + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt h1k, Nat.mod_eq_of_lt hlt]
    rw [hx_eq (i + 1), hval]
  · have heq : i.1 + 1 = k := by omega
    have hval : (i + 1 : Fin k) = 0 := by
      ext; simp [Fin.val_add, heq]
    rw [hval, hx_eq 0, Fin.val_zero, Walk.getVert_zero, heq, ← hc_len, Walk.getVert_length]

private lemma cycle_param_properties {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) {k : ℕ} [NeZero k] (hc_len : c.length = k)
    (hk : ∀ i j : Fin k, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → j = i + 1 + 1 ∨ i = j + 1 + 1)
    {x : Fin k → V} (hx_eq : ∀ i : Fin k, x i = c.getVert i.1) :
    Function.Injective x ∧
      (∀ i j : Fin k, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ e, e ∈ c.edges ↔ ∃ i : Fin k, e = s(x i, x (i + 1))) := by
  have hSC := ChenYuPlanar.IsSimpleCycle.of_isCycle hc
  have hlen_dl : c.support.dropLast.length = k := by
    rw [List.length_dropLast, Walk.length_support, hc_len]; omega
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hi : i.1 < c.support.dropLast.length := by omega
    have hj : j.1 < c.support.dropLast.length := by omega
    have hget : c.support.dropLast[i.1]'hi = c.support.dropLast[j.1]'hj := by
      rw [List.getElem_dropLast, List.getElem_dropLast,
        ← Walk.getVert_eq_support_getElem c (by omega),
        ← Walk.getVert_eq_support_getElem c (by omega), ← hx_eq i, ← hx_eq j, hij]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hSC.1).mp hget)
  have hx_succ : ∀ i : Fin k, G.Adj (x i) (x (i + 1)) := by
    intro i
    rw [hx_eq i, ← getVert_succ_eq_cycle_param hc_len hx_eq i]
    exact c.adj_getVert_succ (by omega)
  have hx_adj : ∀ i j : Fin k, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1 := by
    intro i j
    refine ⟨fun hadj ↦ ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have hne : i ≠ j := fun h ↦ hadj.ne (congrArg x h)
      rcases hk i j hne hnot.1 hnot.2 with rfl | rfl
      · exact not_triangle_of_cliqueFree hcf (hx_succ i) (hx_succ (i + 1)) hadj
      · exact not_triangle_of_cliqueFree hcf (hx_succ j) (hx_succ (j + 1)) hadj.symm
    · rintro (rfl | rfl)
      · exact hx_succ i
      · exact (hx_succ j).symm
  have hx_edges : ∀ e, e ∈ c.edges ↔ ∃ i : Fin k, e = s(x i, x (i + 1)) := by
    intro e
    rw [mem_edges_iff_exists_getVert]
    refine ⟨fun ⟨i, hi, he⟩ ↦ ?_, fun ⟨i, he⟩ ↦ ?_⟩
    · refine ⟨⟨i, hc_len ▸ hi⟩, ?_⟩
      rw [he, ← hx_eq ⟨i, hc_len ▸ hi⟩, getVert_succ_eq_cycle_param hc_len hx_eq ⟨i, hc_len ▸ hi⟩]
    · refine ⟨i.1, by omega, ?_⟩
      rw [he, hx_eq i, ← getVert_succ_eq_cycle_param hc_len hx_eq i]
  exact ⟨hx_inj, hx_adj, hx_edges⟩

private lemma exists_external_neighbors {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcub : ∀ v : V, (G.neighborSet v).ncard = 3) {k : ℕ} [NeZero k] {x : Fin k → V}
    (hx_adj : ∀ i j : Fin k, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1) :
    ∃ y : Fin k → V, (∀ i : Fin k, G.Adj (x i) (y i)) ∧ (∀ i j : Fin k, y i ≠ x j) := by
  have hex : ∀ i : Fin k, ∃ w : V, G.Adj (x i) w ∧ w ≠ x (i - 1) ∧ w ≠ x (i + 1) := by
    intro i
    by_contra hno
    push Not at hno
    have hsub : G.neighborSet (x i) ⊆ ({x (i - 1), x (i + 1)} : Set V) := by
      intro w hw
      by_cases h1 : w = x (i - 1)
      · exact Or.inl h1
      · exact Or.inr (hno w hw h1)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair : ({x (i - 1), x (i + 1)} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    have h3 := hcub (x i)
    omega
  choose y hy_adj hy_prev hy_next using hex
  refine ⟨y, hy_adj, fun i j hij ↦ ?_⟩
  have hadj : G.Adj (x i) (x j) := hij ▸ hy_adj i
  rcases (hx_adj i j).mp hadj with rfl | hji
  · exact hy_next i hij
  · have hj : j = i - 1 := eq_sub_of_add_eq hji.symm
    exact hy_prev i (hj ▸ hij)

private lemma mem_range_walkPath_iff_edges_of_not_nil {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil) {z : ℂ} :
    z ∈ Set.range (SimpleGraph.walkPath γ p) ↔
      ∃ (a b : V) (hab : G.Adj a b), s(a, b) ∈ p.edges ∧ z ∈ Set.range (γ hab) := by
  rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD p]
  refine ⟨?_, fun h ↦ Or.inr h⟩
  rintro (rfl | h)
  · cases p with
    | nil => exact (hp Walk.Nil.nil).elim
    | @cons _ w _ hadj q =>
      exact ⟨u, w, hadj, by simp, 0, (γ hadj).source⟩
  · exact h

private lemma range_walkPath_union_eq_of_edges {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u₀ a b : V} {c : G.Walk u₀ u₀} {P₁ P₂ : G.Walk a b}
    (hc_ne : ¬ c.Nil) (hP₁_ne : ¬ P₁.Nil) (hP₂_ne : ¬ P₂.Nil)
    (hcov : ∀ e, e ∈ c.edges ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges) :
    Set.range (SimpleGraph.walkPath γ P₁) ∪ Set.range (SimpleGraph.walkPath γ P₂) =
      Set.range (SimpleGraph.walkPath γ c) := by
  ext z
  simp only [Set.mem_union, mem_range_walkPath_iff_edges_of_not_nil hD hP₁_ne,
    mem_range_walkPath_iff_edges_of_not_nil hD hP₂_ne,
    mem_range_walkPath_iff_edges_of_not_nil hD hc_ne, hcov]
  constructor
  · rintro (⟨x, y, hxy, h1, hz⟩ | ⟨x, y, hxy, h2, hz⟩)
    · exact ⟨x, y, hxy, Or.inl h1, hz⟩
    · exact ⟨x, y, hxy, Or.inr h2, hz⟩
  · rintro ⟨x, y, hxy, h1 | h2, hz⟩
    · exact Or.inl ⟨x, y, hxy, h1, hz⟩
    · exact Or.inr ⟨x, y, hxy, h2, hz⟩

private lemma isCycle_append_reverse_of_paths {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) {P₂ P₃ : G.Walk a b} (hP₂ : P₂.IsPath) (hP₃ : P₃.IsPath)
    (hV₂₃ : ∀ v ∈ P₂.support, v ∈ P₃.support → v = a ∨ v = b)
    (hE₂₃ : ∀ e ∈ P₂.edges, e ∉ P₃.edges) :
    (P₂.append P₃.reverse).IsCycle := by
  have hP₂_ne : ¬ P₂.Nil := fun h ↦ hab (Walk.Nil.eq h)
  have hP₃_ne : ¬ P₃.Nil := fun h ↦ hab (Walk.Nil.eq h)
  have htrail : (P₂.append P₃.reverse).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, Walk.edges_reverse, List.nodup_append]
    refine ⟨hP₂.isTrail.edges_nodup, List.nodup_reverse.mpr hP₃.isTrail.edges_nodup, ?_⟩
    intro e he₂ e' he₃ heq
    subst heq
    exact hE₂₃ e he₂ (List.mem_reverse.mp he₃)
  refine ⟨⟨htrail, ?_⟩, ?_⟩
  · cases P₂ with
    | nil => exact (hP₂_ne Walk.Nil.nil).elim
    | cons _ _ => simp
  · have htail_eq : (P₂.append P₃.reverse).support.tail =
        P₂.support.tail ++ P₃.reverse.support.tail := by
      rw [Walk.support_append]
      cases h : P₂.support with
      | nil => exact absurd h (Walk.support_ne_nil P₂)
      | cons hd tl => rfl
    rw [htail_eq, List.nodup_append]
    have hP₂_nodup : P₂.support.Nodup := hP₂.support_nodup
    have hP₃_nodup : P₃.reverse.support.Nodup := by
      rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hP₃.support_nodup
    refine ⟨hP₂_nodup.tail, hP₃_nodup.tail, fun v hv₂ v' hv₃ heq ↦ ?_⟩
    subst heq
    have ha_not : a ∉ P₂.support.tail := by
      have hcons : P₂.support = a :: P₂.support.tail := by
        cases P₂ with
        | nil => exact (hP₂_ne Walk.Nil.nil).elim
        | cons _ _ => rfl
      rw [hcons, List.nodup_cons] at hP₂_nodup
      exact hP₂_nodup.1
    have hb_not : b ∉ P₃.reverse.support.tail := by
      have hcons : P₃.reverse.support = b :: P₃.reverse.support.tail := by
        cases hrev : P₃.reverse with
        | nil =>
          have : P₃ = .nil := by
            simpa using congrArg Walk.reverse hrev
          exact (hP₃_ne (this ▸ Walk.Nil.nil)).elim
        | cons _ _ => rfl
      rw [hcons, List.nodup_cons] at hP₃_nodup
      exact hP₃_nodup.1
    have hv₂' : v ∈ P₂.support := List.mem_of_mem_tail hv₂
    have hv₃' : v ∈ P₃.support := by
      have := List.mem_of_mem_tail hv₃
      rwa [Walk.support_reverse, List.mem_reverse] at this
    rcases hV₂₃ v hv₂' hv₃' with rfl | rfl
    · exact ha_not hv₂
    · exact hb_not hv₃

private lemma colorable_eight_of_thetaPaths {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) (hcub : ∀ v : V, (G.neighborSet v).ncard = 3)
    (hih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → H.IsTopologicallyPlanar →
        (∀ w : W, (H.neighborSet w).ncard ≤ 3) → (H.graphPower 2).Colorable 8)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc_ne : ¬ c.Nil) (hempty : cycleInsideVerts ν γ c = ∅)
    {a b : V} (hab : a ≠ b) {P₁ P₂ P₃ : G.Walk a b} (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hP₃ : P₃.IsPath)
    (hV₁₂ : ∀ v ∈ P₁.support, v ∈ P₂.support → v = a ∨ v = b)
    (hV₂₃ : ∀ v ∈ P₂.support, v ∈ P₃.support → v = a ∨ v = b)
    (hV₁₃ : ∀ v ∈ P₁.support, v ∈ P₃.support → v = a ∨ v = b)
    (hE₁₂ : ∀ e ∈ P₁.edges, e ∉ P₂.edges)
    (hE₂₃ : ∀ e ∈ P₂.edges, e ∉ P₃.edges)
    (hE₁₃ : ∀ e ∈ P₁.edges, e ∉ P₃.edges)
    (hcov : ∀ e, e ∈ c.edges ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges)
    (hlen : P₂.length + P₃.length = 3 ∨ P₂.length + P₃.length = 4 ∨ P₂.length + P₃.length = 5)
    {z u v w : V} (hz_mem : z ∈ P₃.support) (hza : z ≠ a) (hzb : z ≠ b)
    (hu_mem : u ∈ P₁.support) (hua : u ≠ a) (hub : u ≠ b)
    (hv_mem : v ∈ P₂.support) (hva : v ≠ a) (hvb : v ≠ b)
    (hvw : G.Adj v w) (hw_not : w ∉ P₁.support ∧ w ∉ P₂.support ∧ w ∉ P₃.support) :
    (G.graphPower 2).Colorable 8 := by
  have hP₁_ne : ¬ P₁.Nil := fun h ↦ hab (Walk.Nil.eq h)
  have hP₂_ne : ¬ P₂.Nil := fun h ↦ hab (Walk.Nil.eq h)
  have hrange : Set.range (SimpleGraph.walkPath γ P₁) ∪ Set.range (SimpleGraph.walkPath γ P₂) =
      Set.range (SimpleGraph.walkPath γ c) :=
    range_walkPath_union_eq_of_edges hD hc_ne hP₁_ne hP₂_ne hcov
  have hempty' : ∀ x : V, ν x ∉ TauCeti.jordanInside
      (Set.range (SimpleGraph.walkPath γ P₁) ∪ Set.range (SimpleGraph.walkPath γ P₂)) := by
    intro x hx
    rw [hrange] at hx
    have hmem : x ∈ cycleInsideVerts ν γ c := mem_cycleInsideVerts_iff.mpr hx
    rw [hempty] at hmem
    exact hmem
  have hsep := jordanSeparates_of_thetaPaths hD hab hP₁ hP₂ hP₃
    hV₁₂ hV₂₃ hV₁₃ hE₁₂ hE₂₃ hE₁₃ hempty'
    hz_mem hza hzb hu_mem hua hub hv_mem hva hvb hvw hw_not
  rw [← range_walkPath_append_reverse hD P₂ P₃] at hsep
  have hC'_cyc : (P₂.append P₃.reverse).IsCycle :=
    isCycle_append_reverse_of_paths hab hP₂ hP₃ hV₂₃ hE₂₃
  have hC'_len : (P₂.append P₃.reverse).length = 3 ∨
      (P₂.append P₃.reverse).length = 4 ∨ (P₂.append P₃.reverse).length = 5 := by
    simpa [Walk.length_append, Walk.length_reverse] using hlen
  exact colorable_eight_of_separating_short_cycle hD hcub hih hC'_cyc hC'_len ⟨u, w, hsep⟩

/-- **4-Cycle External Neighbor Structure**: for an empty-interior `4`-cycle `c` in a finite cubic
triangle-free planar graph `G` with external neighbors `y`, either the external neighbors are
pairwise distinct with `¬ G.Adj (y 0) (y 2)`, or `G.graphPower 2` is `8`-colorable under the
strong-induction hypothesis. -/
theorem fourCycle_external_neighbors_or_colorable {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) (hcub : ∀ v : V, (G.neighborSet v).ncard = 3)
    (hcf : G.CliqueFree 3)
    (hih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → H.IsTopologicallyPlanar →
        (∀ w : W, (H.neighborSet w).ncard ≤ 3) → (H.graphPower 2).Colorable 8)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hc_len : c.length = 4)
    (hempty : cycleInsideVerts ν γ c = ∅) {x y : Fin 4 → V}
    (hx_eq : ∀ i : Fin 4, x i = c.getVert i.1)
    (hy_adj : ∀ i : Fin 4, G.Adj (x i) (y i)) (hy_disj : ∀ i j : Fin 4, y i ≠ x j) :
    (Function.Injective y ∧ ¬ G.Adj (y 0) (y 2)) ∨ (G.graphPower 2).Colorable 8 := by
  obtain ⟨hx_inj, hx_adj, hx_edges⟩ := cycle_param_properties hcf hc hc_len (by decide) hx_eq
  have hx_succ : ∀ i : Fin 4, G.Adj (x i) (x (i + 1)) := fun i ↦ (hx_adj i (i + 1)).mpr (Or.inl rfl)
  have hc_ne : ¬ c.Nil := hc.not_nil
  have hfour_theta : ∀ (i : Fin 4) (P₃ : G.Walk (x i) (x (i + 2))),
      P₃.IsPath → P₃.length = 2 ∨ P₃.length = 3 →
      (∀ v ∈ P₃.support, v = x i ∨ v = x (i + 2) ∨ ∀ j : Fin 4, v ≠ x j) →
      (∃ z ∈ P₃.support, z ≠ x i ∧ z ≠ x (i + 2)) →
      y (i + 3) ∉ P₃.support →
      (G.graphPower 2).Colorable 8 := by
    intro i P₃ hP₃ hP₃_len hP₃_vert ⟨z, hz_mem, hza, hzb⟩ hy3_not
    have hstep1 : G.Adj (x (i + 1)) (x (i + 2)) := by
      have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      exact this ▸ hx_succ (i + 1)
    have hstep2 : G.Adj (x i) (x (i + 3)) :=
      (hx_adj i (i + 3)).mpr (Or.inr (by fin_cases i <;> decide))
    have hstep3 : G.Adj (x (i + 3)) (x (i + 2)) :=
      (hx_adj (i + 3) (i + 2)).mpr (Or.inr (by fin_cases i <;> decide))
    let P₁ : G.Walk (x i) (x (i + 2)) := .cons (hx_succ i) (.cons hstep1 .nil)
    let P₂ : G.Walk (x i) (x (i + 2)) := .cons hstep2 (.cons hstep3 .nil)
    have hi01 : i ≠ i + 1 := by fin_cases i <;> decide
    have hi02 : i ≠ i + 2 := by fin_cases i <;> decide
    have hi03 : i ≠ i + 3 := by fin_cases i <;> decide
    have hi12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have hi13 : i + 1 ≠ i + 3 := by fin_cases i <;> decide
    have hi23 : i + 2 ≠ i + 3 := by fin_cases i <;> decide
    have hV_disj : ∀ (q : Fin 4), q ≠ i → q ≠ i + 2 → x q ∉ P₃.support := by
      intro q hqi hq2 hmem
      rcases hP₃_vert (x q) hmem with h | h | h
      · exact hqi (hx_inj h)
      · exact hq2 (hx_inj h)
      · exact h q rfl
    refine colorable_eight_of_thetaPaths hD hcub hih hc_ne hempty (hx_inj.ne hi02)
      (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (z := z) (u := x (i + 1)) (v := x (i + 3)) (w := y (i + 3))
      hz_mem hza hzb
      (by simp [P₁]) (hx_inj.ne hi01.symm) (hx_inj.ne hi12)
      (by simp [P₂]) (hx_inj.ne hi03.symm) (hx_inj.ne hi23.symm)
      (hy_adj (i + 3)) ⟨by simp [P₁, hy_disj], by simp [P₂, hy_disj], hy3_not⟩
    · simp [P₁, Walk.isPath_def, hx_inj.eq_iff, hi01, hi02, hi12]
    · simp [P₂, Walk.isPath_def, hx_inj.eq_iff, hi03, hi02, hi23.symm]
    · exact hP₃
    · intro v hv1 hv2
      simp only [P₁, P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd (hx_inj h) hi13 | exact absurd (hx_inj h) hi01.symm |
          exact absurd (hx_inj h) hi12
    · intro v hv2 hv3
      simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv2
      rcases hv2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hV_disj (i + 3) hi03.symm hi23.symm hv3).elim
      · exact Or.inr rfl
    · intro v hv1 hv3
      simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv1
      rcases hv1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hV_disj (i + 1) hi01.symm hi12 hv3).elim
      · exact Or.inr rfl
    · intro e he1 he2
      simp only [P₁, P₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
        simp only [Sym2.eq_iff, hx_inj.eq_iff] at h <;> fin_cases i <;> simp at h
    · intro e he2 he3
      simp only [P₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl
      · exact hV_disj (i + 3) hi03.symm hi23.symm (Walk.snd_mem_support_of_mem_edges P₃ he3)
      · exact hV_disj (i + 3) hi03.symm hi23.symm (Walk.fst_mem_support_of_mem_edges P₃ he3)
    · intro e he1 he3
      simp only [P₁, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he1
      rcases he1 with rfl | rfl
      · exact hV_disj (i + 1) hi01.symm hi12 (Walk.snd_mem_support_of_mem_edges P₃ he3)
      · exact hV_disj (i + 1) hi01.symm hi12 (Walk.fst_mem_support_of_mem_edges P₃ he3)
    · intro e
      rw [hx_edges]
      simp only [P₁, P₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, ?_⟩
      · have hcases : r = i ∨ r = i + 1 ∨ r = i + 2 ∨ r = i + 3 := by
          fin_cases i <;> fin_cases r <;> decide
        rcases hcases with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl hr)
        · exact Or.inl (Or.inr (by
            have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
            rwa [this] at hr))
        · exact Or.inr (Or.inr (by
            have : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
            rw [this, Sym2.eq_swap] at hr; exact hr))
        · exact Or.inr (Or.inl (by
            have : i + 3 + 1 = i := by fin_cases i <;> decide
            rw [this, Sym2.eq_swap] at hr; exact hr))
      · rintro ((rfl | rfl) | (rfl | rfl))
        · exact ⟨i, rfl⟩
        · exact ⟨i + 1, by
            have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
            rw [this]⟩
        · exact ⟨i + 3, by
            have : i + 3 + 1 = i := by fin_cases i <;> decide
            rw [this, Sym2.eq_swap]⟩
        · exact ⟨i + 2, by
            have : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
            rw [this, Sym2.eq_swap]⟩
    · rcases hP₃_len with h2 | h3
      · exact Or.inr (Or.inl (by simp [P₂, h2]))
      · exact Or.inr (Or.inr (by simp [P₂, h3]))
  by_cases hy_inj : Function.Injective y
  · by_cases hadj02 : G.Adj (y 0) (y 2)
    · right
      let P₃ : G.Walk (x 0) (x 2) :=
        .cons (hy_adj 0) (.cons hadj02 (.cons (hy_adj 2).symm .nil))
      refine hfour_theta 0 P₃ ?_ (Or.inr rfl) ?_ ⟨y 0, by simp [P₃], hy_disj 0 0, hy_disj 0 2⟩ ?_
      · simp [P₃, Walk.isPath_def, hx_inj.eq_iff, hy_inj.eq_iff, hy_disj,
          fun a b ↦ (hy_disj a b).symm]
      · intro v hv
        simp only [P₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hy_disj 0))
        · exact Or.inr (Or.inr (hy_disj 2))
        · exact Or.inr (Or.inl rfl)
      · simp [P₃, hy_disj, hy_inj.eq_iff]
    · exact Or.inl ⟨hy_inj, hadj02⟩
  · right
    simp only [Function.Injective, not_forall] at hy_inj
    obtain ⟨i, j, hyij, hne⟩ := hy_inj
    have hnot_adj_ij : j ≠ i + 1 ∧ i ≠ j + 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact not_triangle_of_cliqueFree hcf (hx_succ i)
          (by rw [← h, hyij]; exact hy_adj j) (hy_adj i)
      · exact not_triangle_of_cliqueFree hcf (hx_succ j)
          (by rw [← h, ← hyij]; exact hy_adj i) (hy_adj j)
    have hj_eq : j = i + 2 :=
      (by decide : ∀ a b : Fin 4, a ≠ b → b ≠ a + 1 ∧ a ≠ b + 1 → b = a + 2) i j hne hnot_adj_ij
    have hyi2 : y (i + 2) = y i := hj_eq ▸ hyij.symm
    have hy3_ne : y (i + 3) ≠ y i := by
      intro h
      have h31 : i + 3 + 1 = i := by fin_cases i <;> decide
      exact not_triangle_of_cliqueFree hcf (h31 ▸ hx_succ (i + 3))
        (hy_adj i) (h ▸ hy_adj (i + 3))
    have hstep : G.Adj (y i) (x (i + 2)) := (hyi2 ▸ hy_adj (i + 2)).symm
    let P₃ : G.Walk (x i) (x (i + 2)) := .cons (hy_adj i) (.cons hstep .nil)
    have hi02 : i ≠ i + 2 := by fin_cases i <;> decide
    refine hfour_theta i P₃ ?_ (Or.inl rfl) ?_ ⟨y i, by simp [P₃], hy_disj i i,
      hy_disj i (i + 2)⟩ ?_
    · simp [P₃, Walk.isPath_def, hx_inj.eq_iff, hi02, hy_disj, fun a b ↦ (hy_disj a b).symm]
    · intro v hv
      simp only [P₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hy_disj i))
      · exact Or.inr (Or.inl rfl)
    · simp [P₃, hy_disj, hy3_ne]

/-- **5-Cycle External Neighbor Structure**: for an empty-interior `5`-cycle `c` in a finite cubic
triangle-free planar graph `G` with external neighbors `y`, either the external neighbors are
pairwise distinct with `∀ i : Fin 5, ¬ G.Adj (y i) (y (i + 3))`, or `G.graphPower 2` is
`8`-colorable under the strong-induction hypothesis. -/
theorem fiveCycle_external_neighbors_or_colorable {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) (hcub : ∀ v : V, (G.neighborSet v).ncard = 3)
    (hcf : G.CliqueFree 3)
    (hih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → H.IsTopologicallyPlanar →
        (∀ w : W, (H.neighborSet w).ncard ≤ 3) → (H.graphPower 2).Colorable 8)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hc_len : c.length = 5)
    (hempty : cycleInsideVerts ν γ c = ∅) {x y : Fin 5 → V}
    (hx_eq : ∀ i : Fin 5, x i = c.getVert i.1)
    (hy_adj : ∀ i : Fin 5, G.Adj (x i) (y i)) (hy_disj : ∀ i j : Fin 5, y i ≠ x j) :
    (Function.Injective y ∧ ∀ i : Fin 5, ¬ G.Adj (y i) (y (i + 3))) ∨
      (G.graphPower 2).Colorable 8 := by
  obtain ⟨hx_inj, hx_adj, hx_edges⟩ := cycle_param_properties hcf hc hc_len (by decide) hx_eq
  have hx_succ : ∀ i : Fin 5, G.Adj (x i) (x (i + 1)) := fun i ↦ (hx_adj i (i + 1)).mpr (Or.inl rfl)
  have hc_ne : ¬ c.Nil := hc.not_nil
  have hfive_theta : ∀ (i : Fin 5) (P₃ : G.Walk (x i) (x (i + 3))),
      P₃.IsPath → P₃.length = 2 ∨ P₃.length = 3 →
      (∀ v ∈ P₃.support, v = x i ∨ v = x (i + 3) ∨ ∀ j : Fin 5, v ≠ x j) →
      (∃ z ∈ P₃.support, z ≠ x i ∧ z ≠ x (i + 3)) →
      y (i + 4) ∉ P₃.support →
      (G.graphPower 2).Colorable 8 := by
    intro i P₃ hP₃ hP₃_len hP₃_vert ⟨z, hz_mem, hza, hzb⟩ hy4_not
    have hstep1 : G.Adj (x (i + 1)) (x (i + 2)) := by
      have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      exact this ▸ hx_succ (i + 1)
    have hstep2 : G.Adj (x (i + 2)) (x (i + 3)) := by
      have : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      exact this ▸ hx_succ (i + 2)
    have hstep3 : G.Adj (x i) (x (i + 4)) :=
      (hx_adj i (i + 4)).mpr (Or.inr (by fin_cases i <;> decide))
    have hstep4 : G.Adj (x (i + 4)) (x (i + 3)) :=
      (hx_adj (i + 4) (i + 3)).mpr (Or.inr (by fin_cases i <;> decide))
    let P₁ : G.Walk (x i) (x (i + 3)) := .cons (hx_succ i) (.cons hstep1 (.cons hstep2 .nil))
    let P₂ : G.Walk (x i) (x (i + 3)) := .cons hstep3 (.cons hstep4 .nil)
    have hi01 : i ≠ i + 1 := by fin_cases i <;> decide
    have hi02 : i ≠ i + 2 := by fin_cases i <;> decide
    have hi03 : i ≠ i + 3 := by fin_cases i <;> decide
    have hi04 : i ≠ i + 4 := by fin_cases i <;> decide
    have hi12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have hi13 : i + 1 ≠ i + 3 := by fin_cases i <;> decide
    have hi14 : i + 1 ≠ i + 4 := by fin_cases i <;> decide
    have hi23 : i + 2 ≠ i + 3 := by fin_cases i <;> decide
    have hi24 : i + 2 ≠ i + 4 := by fin_cases i <;> decide
    have hi34 : i + 3 ≠ i + 4 := by fin_cases i <;> decide
    have hV_disj : ∀ (q : Fin 5), q ≠ i → q ≠ i + 3 → x q ∉ P₃.support := by
      intro q hqi hq3 hmem
      rcases hP₃_vert (x q) hmem with h | h | h
      · exact hqi (hx_inj h)
      · exact hq3 (hx_inj h)
      · exact h q rfl
    refine colorable_eight_of_thetaPaths hD hcub hih hc_ne hempty (hx_inj.ne hi03)
      (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (z := z) (u := x (i + 1)) (v := x (i + 4)) (w := y (i + 4))
      hz_mem hza hzb
      (by simp [P₁]) (hx_inj.ne hi01.symm) (hx_inj.ne hi13)
      (by simp [P₂]) (hx_inj.ne hi04.symm) (hx_inj.ne hi34.symm)
      (hy_adj (i + 4)) ⟨by simp [P₁, hy_disj], by simp [P₂, hy_disj], hy4_not⟩
    · simp [P₁, Walk.isPath_def, hx_inj.eq_iff, hi01, hi02, hi03, hi12, hi13, hi23]
    · simp [P₂, Walk.isPath_def, hx_inj.eq_iff, hi04, hi03, hi34.symm]
    · exact hP₃
    · intro v hv1 hv2
      simp only [P₁, P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl | rfl <;> rcases hv2 with h | h | h <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd (hx_inj h) hi14 | exact absurd (hx_inj h) hi24 |
          exact absurd (hx_inj h) hi01.symm | exact absurd (hx_inj h) hi02.symm |
          exact absurd (hx_inj h) hi13 | exact absurd (hx_inj h) hi23
    · intro v hv2 hv3
      simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv2
      rcases hv2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hV_disj (i + 4) hi04.symm hi34.symm hv3).elim
      · exact Or.inr rfl
    · intro v hv1 hv3
      simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv1
      rcases hv1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hV_disj (i + 1) hi01.symm hi13 hv3).elim
      · exact (hV_disj (i + 2) hi02.symm hi23 hv3).elim
      · exact Or.inr rfl
    · intro e he1 he2
      simp only [P₁, P₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he1 he2
      rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h <;>
        simp only [Sym2.eq_iff, hx_inj.eq_iff] at h <;> fin_cases i <;> simp at h
    · intro e he2 he3
      simp only [P₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl
      · exact hV_disj (i + 4) hi04.symm hi34.symm (Walk.snd_mem_support_of_mem_edges P₃ he3)
      · exact hV_disj (i + 4) hi04.symm hi34.symm (Walk.fst_mem_support_of_mem_edges P₃ he3)
    · intro e he1 he3
      simp only [P₁, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he1
      rcases he1 with rfl | rfl | rfl
      · exact hV_disj (i + 1) hi01.symm hi13 (Walk.snd_mem_support_of_mem_edges P₃ he3)
      · exact hV_disj (i + 1) hi01.symm hi13 (Walk.fst_mem_support_of_mem_edges P₃ he3)
      · exact hV_disj (i + 2) hi02.symm hi23 (Walk.fst_mem_support_of_mem_edges P₃ he3)
    · intro e
      rw [hx_edges]
      simp only [P₁, P₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, ?_⟩
      · have hcases : r = i ∨ r = i + 1 ∨ r = i + 2 ∨ r = i + 3 ∨ r = i + 4 := by
          fin_cases i <;> fin_cases r <;> decide
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl hr)
        · exact Or.inl (Or.inr (Or.inl (by
            have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
            rwa [this] at hr)))
        · exact Or.inl (Or.inr (Or.inr (by
            have : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
            rwa [this] at hr)))
        · exact Or.inr (Or.inr (by
            have : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
            rw [this, Sym2.eq_swap] at hr; exact hr))
        · exact Or.inr (Or.inl (by
            have : i + 4 + 1 = i := by fin_cases i <;> decide
            rw [this, Sym2.eq_swap] at hr; exact hr))
      · rintro ((rfl | rfl | rfl) | (rfl | rfl))
        · exact ⟨i, rfl⟩
        · exact ⟨i + 1, by
            have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
            rw [this]⟩
        · exact ⟨i + 2, by
            have : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
            rw [this]⟩
        · exact ⟨i + 4, by
            have : i + 4 + 1 = i := by fin_cases i <;> decide
            rw [this, Sym2.eq_swap]⟩
        · exact ⟨i + 3, by
            have : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
            rw [this, Sym2.eq_swap]⟩
    · rcases hP₃_len with h2 | h3
      · exact Or.inr (Or.inl (by simp [P₂, h2]))
      · exact Or.inr (Or.inr (by simp [P₂, h3]))
  by_cases hy_inj : Function.Injective y
  · by_cases hdiag : ∀ i : Fin 5, ¬ G.Adj (y i) (y (i + 3))
    · exact Or.inl ⟨hy_inj, hdiag⟩
    · right
      push Not at hdiag
      obtain ⟨i, hadj⟩ := hdiag
      let P₃ : G.Walk (x i) (x (i + 3)) :=
        .cons (hy_adj i) (.cons hadj (.cons (hy_adj (i + 3)).symm .nil))
      have hi03 : i ≠ i + 3 := by fin_cases i <;> decide
      have hi40 : i + 4 ≠ i := by fin_cases i <;> decide
      have hi43 : i + 4 ≠ i + 3 := by fin_cases i <;> decide
      refine hfive_theta i P₃ ?_ (Or.inr rfl) ?_ ⟨y i, by simp [P₃], hy_disj i i,
        hy_disj i (i + 3)⟩ ?_
      · simp [P₃, Walk.isPath_def, hx_inj.eq_iff, hy_inj.eq_iff, hi03, hy_disj,
          fun a b ↦ (hy_disj a b).symm]
      · intro v hv
        simp only [P₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hy_disj i))
        · exact Or.inr (Or.inr (hy_disj (i + 3)))
        · exact Or.inr (Or.inl rfl)
      · simp [P₃, hy_disj, hy_inj.eq_iff, hi40, hi43]
  · right
    simp only [Function.Injective, not_forall] at hy_inj
    obtain ⟨i, j, hyij, hne⟩ := hy_inj
    have hnot_adj_ij : j ≠ i + 1 ∧ i ≠ j + 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact not_triangle_of_cliqueFree hcf (hx_succ i)
          (by rw [← h, hyij]; exact hy_adj j) (hy_adj i)
      · exact not_triangle_of_cliqueFree hcf (hx_succ j)
          (by rw [← h, ← hyij]; exact hy_adj i) (hy_adj j)
    have hex_i : ∃ r : Fin 5, y r = y (r + 3) := by
      have hcases : j = i + 3 ∨ i = j + 3 :=
        (by decide : ∀ a b : Fin 5, a ≠ b → b ≠ a + 1 ∧ a ≠ b + 1 → b = a + 3 ∨ a = b + 3)
          i j hne hnot_adj_ij
      exact hcases.elim (fun h ↦ ⟨i, h ▸ hyij⟩) (fun h ↦ ⟨j, h ▸ hyij.symm⟩)
    obtain ⟨r, hyr⟩ := hex_i
    have hy4_ne : y (r + 4) ≠ y r := by
      intro h
      have h41 : r + 4 + 1 = r := by fin_cases r <;> decide
      exact not_triangle_of_cliqueFree hcf (h41 ▸ hx_succ (r + 4))
        (hy_adj r) (h ▸ hy_adj (r + 4))
    have hstep : G.Adj (y r) (x (r + 3)) := (hyr.symm ▸ hy_adj (r + 3)).symm
    let P₃ : G.Walk (x r) (x (r + 3)) := .cons (hy_adj r) (.cons hstep .nil)
    have hr03 : r ≠ r + 3 := by fin_cases r <;> decide
    refine hfive_theta r P₃ ?_ (Or.inl rfl) ?_ ⟨y r, by simp [P₃], hy_disj r r,
      hy_disj r (r + 3)⟩ ?_
    · simp [P₃, Walk.isPath_def, hx_inj.eq_iff, hr03, hy_disj, fun a b ↦ (hy_disj a b).symm]
    · intro v hv
      simp only [P₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hy_disj r))
      · exact Or.inr (Or.inl rfl)
    · simp [P₃, hy_disj, hy4_ne]

end CycleSeparation

/-! ### 2. Wegner's 8-Coloring Theorem and Corollaries -/

section MainTheorem

private lemma colorable_graphPower_two_eight_aux (n : ℕ) :
    ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsTopologicallyPlanar →
        (∀ v : V, (G.neighborSet v).ncard ≤ 3) → (G.graphPower 2).Colorable 8 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG hdeg
    have hih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
        Nat.card W < Nat.card V → H.IsTopologicallyPlanar →
          (∀ w : W, (H.neighborSet w).ncard ≤ 3) → (H.graphPower 2).Colorable 8 :=
      fun hlt ↦ ih _ (hcard ▸ hlt) rfl
    by_cases hemptyV : IsEmpty V
    · exact ⟨Coloring.mk isEmptyElim fun {v} ↦ isEmptyElim v⟩
    have : Nonempty V := not_isEmpty_iff.mp hemptyV
    by_cases hconn : G.Connected
    · by_cases hle1 : ∃ v : V, (G.neighborSet v).ncard ≤ 1
      · obtain ⟨v, hv⟩ := hle1
        have hlt : Nat.card ({v}ᶜ : Set V) < Nat.card V :=
          natCard_coe_lt_of_notMem (by simp : v ∉ ({v}ᶜ : Set V))
        exact colorable_graphPower_two_of_ncard_neighborSet_le_one hdeg hv (by omega)
          (hih hlt (hG.induce _) (ncard_neighborSet_induce_le hdeg _))
      · by_cases heq2 : ∃ v : V, (G.neighborSet v).ncard = 2
        · obtain ⟨v, hv⟩ := heq2
          obtain ⟨G', hG'_plan, hG'_deg, hG'_ext⟩ :=
            exists_planar_subcubic_colorable_of_ncard_neighborSet_eq_two
              hG hdeg hv (m := 8) (by omega)
          have hlt : Nat.card ({v}ᶜ : Set V) < Nat.card V :=
            natCard_coe_lt_of_notMem (by simp : v ∉ ({v}ᶜ : Set V))
          exact hG'_ext (hih hlt hG'_plan hG'_deg)
        · have hcub : ∀ v : V, (G.neighborSet v).ncard = 3 := by
            intro v
            have h3 := hdeg v
            have h1 : ¬ (G.neighborSet v).ncard ≤ 1 := fun h ↦ hle1 ⟨v, h⟩
            have h2 : (G.neighborSet v).ncard ≠ 2 := fun h ↦ heq2 ⟨v, h⟩
            omega
          by_cases hcf : G.CliqueFree 3
          · obtain ⟨u₀, c, hc, hc_len, _⟩ :=
              exists_min_isCycle_four_or_five_of_cubic_of_cliqueFree hG hcub hcf
            obtain ⟨ν₀, γ₀, hD₀⟩ := isTopologicallyPlanar_iff.mp hG
            by_cases hside : cycleInsideVerts ν₀ γ₀ c = ∅ ∨ cycleOutsideVerts ν₀ γ₀ c = ∅
            · obtain ⟨ν, γ, hD, hempty⟩ :=
                exists_planarDrawing_empty_inside_of_empty_or_empty hD₀ hc hside
              rcases hc_len with hlen4 | hlen5
              · let x : Fin 4 → V := fun i ↦ c.getVert i.1
                obtain ⟨hx_inj, hx_adj, _⟩ :=
                  cycle_param_properties hcf hc hlen4 (by decide) (fun _ ↦ rfl)
                obtain ⟨y, hy_adj, hy_disj⟩ := exists_external_neighbors hcub hx_adj
                rcases fourCycle_external_neighbors_or_colorable hD hcub hcf hih hc hlen4 hempty
                    (fun _ ↦ rfl) hy_adj hy_disj with ⟨hy_inj, hnadj02⟩ | hcol
                · have hlt : Nat.card ({v : V | v ∉ Set.range x} : Set V) < Nat.card V :=
                    natCard_coe_lt_of_notMem (show x 0 ∉ {v : V | v ∉ Set.range x} by simp)
                  exact colorable_eight_of_fourCycleReducedGraph hdeg hx_inj hx_adj hy_inj
                    hy_disj hy_adj hnadj02 <|
                    hih hlt
                      (isTopologicallyPlanar_fourCycleReducedGraph hD.isTopologicallyPlanar
                        hx_inj hx_adj hy_adj)
                      (ncard_neighborSet_fourCycleReducedGraph_le_three hdeg hy_adj)
                · exact hcol
              · let x : Fin 5 → V := fun i ↦ c.getVert i.1
                obtain ⟨hx_inj, hx_adj, _⟩ :=
                  cycle_param_properties hcf hc hlen5 (by decide) (fun _ ↦ rfl)
                obtain ⟨y, hy_adj, hy_disj⟩ := exists_external_neighbors hcub hx_adj
                rcases fiveCycle_external_neighbors_or_colorable hD hcub hcf hih hc hlen5 hempty
                    (fun _ ↦ rfl) hy_adj hy_disj with ⟨hy_inj, hdiag⟩ | hcol
                · have hlt : Nat.card ({v : V | v ∉ Set.range x} : Set V) < Nat.card V :=
                    natCard_coe_lt_of_notMem (show x 0 ∉ {v : V | v ∉ Set.range x} by simp)
                  exact colorable_eight_of_fiveCycleReducedGraph hdeg hx_inj hx_adj hy_inj
                    hy_disj hy_adj hdiag <|
                    hih hlt
                      (isTopologicallyPlanar_fiveCycleReducedGraph hD.isTopologicallyPlanar
                        hx_inj hx_adj hy_adj)
                      (ncard_neighborSet_fiveCycleReducedGraph_le_three hdeg hy_adj)
                · exact hcol
            · push Not at hside
              obtain ⟨v_in, hv_in⟩ := hside.1
              obtain ⟨v_out, hv_out⟩ := hside.2
              exact colorable_eight_of_separating_short_cycle hD₀ hcub hih hc (Or.inr hc_len)
                ⟨v_in, v_out, TauCeti.jordanSeparates_iff.mpr
                  (Or.inl ⟨mem_cycleInsideVerts_iff.mp hv_in, mem_cycleOutsideVerts_iff.mp hv_out⟩)⟩
          · classical
            simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hcf
            obtain ⟨t, ht_cl, ht_card⟩ := hcf
            obtain ⟨v, u, w, hvu_ne, hvw_ne, huw_ne, rfl⟩ := Finset.card_eq_three.mp ht_card
            have hvu : G.Adj v u := ht_cl (by simp) (by simp) hvu_ne
            have hvw : G.Adj v w := ht_cl (by simp) (by simp) hvw_ne
            have huw : G.Adj u w := ht_cl (by simp) (by simp) huw_ne
            obtain ⟨G', hG'_plan, hG'_deg, hG'_ext⟩ :=
              exists_planar_subcubic_colorable_of_triangle hG hdeg hvu hvw huw (m := 8) le_rfl
            have hlt : Nat.card ({v}ᶜ : Set V) < Nat.card V :=
              natCard_coe_lt_of_notMem (by simp : v ∉ ({v}ᶜ : Set V))
            exact hG'_ext (hih hlt hG'_plan hG'_deg)
    · exact colorable_graphPower_two_of_not_connected hconn fun S hS ↦
        hih hS (hG.induce S) (ncard_neighborSet_induce_le hdeg S)

/-- **Wegner's 8-Coloring Theorem (graph-square formulation)**: every finite topologically planar
graph of maximum degree at most `3` has an `8`-colorable square `G.graphPower 2`. -/
theorem colorable_graphPower_two_eight {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) :
    (G.graphPower 2).Colorable 8 :=
  colorable_graphPower_two_eight_aux (Nat.card V) rfl hG hdeg

/-- **Wegner's 8-Coloring Theorem**: every finite topologically planar graph in which no vertex has
more than three neighbors admits a distance-2 coloring using at most `8` colors. -/
theorem wegner_eight_coloring_theorem {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) :
    IsDistTwoColorable G 8 :=
  isDistTwoColorable_iff_colorable_graphPower_two.mpr (colorable_graphPower_two_eight hG hdeg)

/-- **Chromatic-number formulation**: the chromatic number of `G.graphPower 2` is at most `8` for
every finite subcubic topologically planar graph `G`. -/
theorem chromaticNumber_graphPower_two_le_eight {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) :
    (G.graphPower 2).chromaticNumber ≤ 8 :=
  (colorable_graphPower_two_eight hG hdeg).chromaticNumber_le

/-- **Fintype degree formulation**: every finite topologically planar graph with `G.degree v ≤ 3`
for all `v` admits a distance-2 `8`-coloring. -/
theorem wegner_eight_coloring_fintype_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar) (hdeg : ∀ v : V, G.degree v ≤ 3) :
    IsDistTwoColorable G 8 := by
  refine wegner_eight_coloring_theorem hG fun v ↦ ?_
  rw [← coe_neighborFinset, Set.ncard_coe_finset]
  exact hdeg v

/-- Non-vacuity and lower-bound witness: there exists a finite topologically planar graph of
maximum degree at most `3` that is distance-2 `8`-colorable (by `wegner_eight_coloring_theorem`)
and not distance-2 `6`-colorable (namely `wegnerSevenGraph`). -/
theorem exists_subcubic_planar_graph_witness :
    ∃ G : SimpleGraph (Fin 7), G.IsTopologicallyPlanar ∧
      (∀ v : Fin 7, (G.neighborSet v).ncard ≤ 3) ∧
      IsDistTwoColorable G 8 ∧ ¬ IsDistTwoColorable G 6 :=
  ⟨wegnerSevenGraph, isTopologicallyPlanar_wegnerSevenGraph,
    ncard_neighborSet_wegnerSevenGraph_le_three,
    wegner_eight_coloring_theorem isTopologicallyPlanar_wegnerSevenGraph
      ncard_neighborSet_wegnerSevenGraph_le_three,
    not_isDistTwoColorable_six_wegnerSevenGraph⟩

end MainTheorem

end Papers.arxiv_2511_09391

end
