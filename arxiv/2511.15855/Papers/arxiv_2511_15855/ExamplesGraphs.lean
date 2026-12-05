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

public import Papers.arxiv_2511_15855.Defs
public import Papers.arxiv_2511_15855.CoarseGeometry
public import Papers.arxiv_2511_15855.GraphPaths
public import Papers.arxiv_2511_15855.HammingObstacles
public import Papers.arxiv_2511_15855.PathMetric
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Concrete Graph Examples (Examples 1 and 2) for `arXiv:2511.15855`

This module constructs and analyzes Examples 1 and 2 of V. Manuilov, *Paths in graphs: bounded
geometry and property A* (`arXiv:2511.15855`), under standard Lean axioms:

1. **General multigraph & controlled-cycle utilities**:
   * `graphOfEnds`: multigraph constructor from endpoint functions `src dst : E → V`.
   * `cycle_edge_inc_card_eq_zero_or_two`, `mem_cycle_of_incidence_pair`,
     `cycle_no_cross_cut_vertex`, `isCycleEdgeFinset_eq_of_subset`: structural cycle lemmas.
   * `hasControlledCycles_of_cycle_max_weight`: general equivalence-relation criterion for
     `HasControlledCycles` via a cycle-maximum edge weight.
2. **Example 1 (Section 3, pp. 4–5)**: the bi-infinite ladder graph `ladderGraph`, explicit
   simple paths `ladderPathGamma`, `ladderPathDelta`, `ladderPathEps` showing transitivity of
   $\sim_4$ fails, and `not_hasControlledCycles_ladderGraph`. (Note: the paper text on p. 5 writes
   "length 8" for the perimeter cycle $\gamma \Delta \varepsilon$, whose actual length is $6$.)
3. **Example 2 (Section 3, pp. 5–6)**: the graphs $\Gamma_{\mathbf{k}, l}$ (`gammaKL`),
   including looplessness, connectedness, uniformly bounded degree ($\le 2l$), exact cycle
   classification (`gammaKL_cycle_characterization`), the cactus characterization
   `gammaKL_isCactusGraph_iff`, controlled cycles (`gammaKL_hasControlledCycles`), and cycle-count
   helpers for Example 6 (`gammaKL_exists_path_intersecting_many_cycles`,
   `gammaKL_cycles_le_finite`, `gammaKL_cycles_le_bound`).

Examples 3, 4 (with Remark 8), and 5–7 are formalized in `ExamplesThetaChain.lean`,
`ExamplesFanGraph.lean`, and `ExamplesNowak.lean`.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

/-! ## Section 0: Multigraph Construction and Cycle-Structure Helpers -/

section GraphHelpers

variable {V E : Type*}

/-- Multigraph with full vertex set `Set.univ`, full edge set `Set.univ`, and each edge `e`
joining `src e` and `dst e`. -/
def graphOfEnds (src dst : E → V) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = src e ∧ y = dst e) ∨ (x = dst e ∧ y = src e)
  isLink_symm := fun _ _ ↦
    ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun _ ↦ ⟨src e, dst e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

@[simp]
theorem graphOfEnds_vertexSet (src dst : E → V) :
    (graphOfEnds src dst).vertexSet = Set.univ := by rfl

@[simp]
theorem graphOfEnds_edgeSet (src dst : E → V) :
    (graphOfEnds src dst).edgeSet = Set.univ := by rfl

@[simp]
theorem graphOfEnds_isLink (src dst : E → V) (e : E) (x y : V) :
    (graphOfEnds src dst).IsLink e x y ↔ (x = src e ∧ y = dst e) ∨ (x = dst e ∧ y = src e) := by
  rfl

theorem graphOfEnds_isLink_fwd (src dst : E → V) (e : E) :
    (graphOfEnds src dst).IsLink e (src e) (dst e) :=
  (graphOfEnds_isLink src dst e _ _).mpr (Or.inl ⟨rfl, rfl⟩)

theorem graphOfEnds_isLink_rev (src dst : E → V) (e : E) :
    (graphOfEnds src dst).IsLink e (dst e) (src e) :=
  (graphOfEnds_isLink src dst e _ _).mpr (Or.inr ⟨rfl, rfl⟩)

@[simp]
theorem graphOfEnds_inc (src dst : E → V) (e : E) (x : V) :
    (graphOfEnds src dst).Inc e x ↔ x = src e ∨ x = dst e := by
  constructor
  · rintro ⟨y, h⟩
    rw [graphOfEnds_isLink] at h
    rcases h with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (rfl | rfl)
    · exact ⟨dst e, graphOfEnds_isLink_fwd src dst e⟩
    · exact ⟨src e, graphOfEnds_isLink_rev src dst e⟩

theorem graphOfEnds_loopless {src dst : E → V} (hne : ∀ e, src e ≠ dst e) :
    (graphOfEnds src dst).Loopless := by
  refine ⟨fun e x h ↦ ?_⟩
  change (graphOfEnds src dst).IsLink e x x at h
  rw [graphOfEnds_isLink] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne e (h1.symm.trans h2)
  · exact hne e (h2.symm.trans h1)

theorem graphOfEnds_connected {src dst : E → V} (v₀ : V)
    (hreach : ∀ v : V, (graphOfEnds src dst).Reachable v₀ v) :
    (graphOfEnds src dst).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨v₀, Set.mem_univ v₀⟩, fun x y _ _ ↦ (hreach x).symm.trans (hreach y)⟩

/-- In a loopless graph, if the incidence set of a vertex `x` is contained in a finset `F` of
cardinality at most `D`, then `G.eDegree x ≤ D`. -/
theorem eDegree_le_of_incidenceSet_subset {G : Graph V E} [G.Loopless] {x : V}
    {F : Finset E} {D : ℕ} (hsub : G.incidenceSet x ⊆ (F : Set E)) (hcard : F.card ≤ D) :
    G.eDegree x ≤ (D : ℕ∞) := by
  rw [G.eDegree_eq_encard_incidenceSet]
  calc
    (G.incidenceSet x).encard ≤ (F : Set E).encard := Set.encard_le_encard hsub
    _ = (F.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard F
    _ ≤ (D : ℕ∞) := Nat.cast_le.mpr hcard

/-- In a loopless graph, every vertex is incident to either `0` or `2` edges of any cycle `C`. -/
theorem cycle_edge_inc_card_eq_zero_or_two [DecidableEq E] {G : Graph V E} [G.Loopless]
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (w : V) [DecidablePred (G.Inc · w)] :
    (C.filter fun e ↦ G.Inc e w).card = 0 ∨ (C.filter fun e ↦ G.Inc e w).card = 2 := by
  classical
  rw [isCycleEdgeFinset_iff] at hC
  obtain ⟨u, _, c, hc, rfl⟩ := hC
  by_cases hw : w ∈ c.support
  · right
    obtain ⟨c', hc', hedge, _⟩ := cycle_rotate c hc hw
    rw [← hedge]
    cases c' with
    | nil => exact absurd rfl hc'.ne_nil
    | @cons _ x _ e₁ h₁ p =>
      have hcr := (Graph.Walk.cons_isCycle_iff e₁ h₁ p).mp hc'
      have hpr_path : p.reverse.IsPath := (Graph.Walk.isPath_reverse p).mpr hcr.1
      cases hprev : p.reverse with
      | nil =>
        have hlen0 : p.length = 0 := by
          rw [← Graph.Walk.length_reverse, hprev, Graph.Walk.length_nil]
        exact absurd (Graph.Walk.eq_of_length_eq_zero hlen0).symm h₁.ne
      | @cons _ y _ e₂ h₂ q =>
        rw [hprev] at hpr_path
        have hw_not_q : w ∉ q.support := ((Graph.Walk.isPath_cons e₂ h₂ q).mp hpr_path).2
        have he₂_in_p : e₂ ∈ p.edges := by
          have : e₂ ∈ p.reverse.edges := by simp [hprev]
          simpa using this
        have hne12 : e₁ ≠ e₂ := fun hEq ↦ hcr.2 (hEq ▸ he₂_in_p)
        have hfilt : ((walkEdgeFinset (Graph.Walk.cons e₁ h₁ p)).filter fun e ↦ G.Inc e w) =
            {e₁, e₂} := by
          ext e
          simp only [Finset.mem_filter, mem_walkEdgeFinset_iff, Graph.Walk.edges_cons,
            List.mem_cons, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hep, hinc⟩
            · exact Or.inl rfl
            · have hepr : e ∈ p.reverse.edges := by simpa using hep
              rw [hprev, Graph.Walk.edges_cons, List.mem_cons] at hepr
              rcases hepr with rfl | heq
              · exact Or.inr rfl
              · exact absurd (q.mem_support_of_isLink_of_mem_edges hinc.isLink_other heq) hw_not_q
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h₁.inc_left⟩
            · exact ⟨Or.inr he₂_in_p, h₂.inc_left⟩
        rw [hfilt, Finset.card_pair hne12]
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hinc
    exact hw (c.mem_support_of_isLink_of_mem_edges hinc.isLink_other (mem_walkEdgeFinset_iff.mp he))

/-- If a vertex `v` is incident to at most two edges `e₁, e₂` within a cycle `C`, and `e₁ ∈ C` is
incident to `v`, then `e₂ ∈ C` as well. -/
theorem mem_cycle_of_incidence_pair [DecidableEq E] {G : Graph V E} [G.Loopless]
    {C : Finset E} (hC : IsCycleEdgeFinset G C) {v : V} {e₁ e₂ : E}
    (hinc : ∀ e ∈ C, G.Inc e v → e = e₁ ∨ e = e₂) (h1 : G.Inc e₁ v) (he1 : e₁ ∈ C) :
    e₂ ∈ C := by
  classical
  have hpos : 0 < (C.filter (fun e ↦ G.Inc e v)).card :=
    Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he1, h1⟩⟩
  have hcard2 : (C.filter (fun e ↦ G.Inc e v)).card = 2 :=
    (cycle_edge_inc_card_eq_zero_or_two hC v).resolve_left (by omega)
  obtain ⟨e', he', hne⟩ :=
    Finset.exists_mem_ne (by omega : 1 < (C.filter (fun e ↦ G.Inc e v)).card) e₁
  obtain ⟨he'C, he'inc⟩ := Finset.mem_filter.mp he'
  rcases hinc e' he'C he'inc with rfl | rfl
  · exact absurd rfl hne
  · exact he'C

/-- Cut-vertex separation for cycles: if `side : V → Bool` is constant across every edge avoiding a
cut vertex `v₀`, then all vertices other than `v₀` on any cycle share the same `side`. -/
theorem cycle_no_cross_cut_vertex {G : Graph V E} [G.Loopless]
    {v₀ : V} {side : V → Bool}
    (hside : ∀ e x y, G.IsLink e x y → x ≠ v₀ → y ≠ v₀ → side x = side y)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ c.support) (hw₂ : w₂ ∈ c.support)
    (hne₁ : w₁ ≠ v₀) (hne₂ : w₂ ≠ v₀) :
    side w₁ = side w₂ := by
  classical
  have walk_const : ∀ {a b : V} (q : G.Walk a b), v₀ ∉ q.support →
      ∀ x ∈ q.support, side x = side a := by
    intro a b q
    induction q with
    | nil =>
      intro _ x hx
      simp only [Graph.Walk.support_nil, List.mem_singleton] at hx
      subst hx; rfl
    | @cons a y b e h q' ih =>
      intro hnot x hx
      have ha_ne : a ≠ v₀ := fun hEq ↦ hnot (by simp [hEq])
      have hy_ne : y ≠ v₀ := fun hEq ↦ hnot (by simp [← hEq, q'.start_mem_support])
      have hnot' : v₀ ∉ q'.support := fun hm ↦ hnot (by simp [hm])
      have hay : side a = side y := hside e a y h ha_ne hy_ne
      simp only [Graph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hxq'
      · rfl
      · exact (ih hnot' x hxq').trans hay.symm
  by_cases hv₀ : v₀ ∈ c.support
  · obtain ⟨c', hc', _, hsup⟩ := cycle_rotate c hc hv₀
    have hw₁' : w₁ ∈ c'.support := (hsup w₁).mpr hw₁
    have hw₂' : w₂ ∈ c'.support := (hsup w₂).mpr hw₂
    cases c' with
    | nil => exact absurd rfl hc'.ne_nil
    | @cons _ x _ e₁ h₁ p =>
      have hp : p.IsPath := ((Graph.Walk.cons_isCycle_iff e₁ h₁ p).mp hc').1
      have hpr_path : p.reverse.IsPath := (Graph.Walk.isPath_reverse p).mpr hp
      cases hprev : p.reverse with
      | nil =>
        have hlen0 : p.length = 0 := by
          rw [← Graph.Walk.length_reverse, hprev, Graph.Walk.length_nil]
        exact absurd (Graph.Walk.eq_of_length_eq_zero hlen0).symm h₁.ne
      | @cons _ y _ e₂ h₂ q =>
        rw [hprev] at hpr_path
        have hnot_q : v₀ ∉ q.support := ((Graph.Walk.isPath_cons e₂ h₂ q).mp hpr_path).2
        have mem_q : ∀ w ∈ (Graph.Walk.cons e₁ h₁ p).support, w ≠ v₀ → w ∈ q.support := by
          intro w hw hne
          rw [Graph.Walk.support_cons, List.mem_cons] at hw
          have hwpr : w ∈ p.reverse.support := by simpa using hw.resolve_left hne
          rw [hprev, Graph.Walk.support_cons, List.mem_cons] at hwpr
          exact hwpr.resolve_left hne
        exact (walk_const q hnot_q w₁ (mem_q w₁ hw₁' hne₁)).trans
          (walk_const q hnot_q w₂ (mem_q w₂ hw₂' hne₂)).symm
  · exact (walk_const c hv₀ w₁ hw₁).trans (walk_const c hv₀ w₂ hw₂).symm

/-- Two cycle edge finsets in a loopless graph with one contained in the other must be equal. -/
theorem isCycleEdgeFinset_eq_of_subset [DecidableEq E] {G : Graph V E} [G.Loopless]
    {C C' : Finset E} (hC : IsCycleEdgeFinset G C) (hC' : IsCycleEdgeFinset G C')
    (hsub : C ⊆ C') : C = C' := by
  apply Finset.Subset.antisymm hsub
  intro e heC'
  by_contra he_not_C
  rw [isCycleEdgeFinset_iff] at hC'
  obtain ⟨u, _, c', hc', rfl⟩ := hC'
  have he_mem : e ∈ c'.edges := mem_walkEdgeFinset_iff.mp heC'
  obtain ⟨a, b, hlink, q, r, hc'_eq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he_mem
  let p : G.Walk b a := r.append q
  have hp : p.IsPath := by
    cases q with
    | nil =>
      rw [Graph.Walk.nil_append] at hc'_eq
      rw [hc'_eq] at hc'
      simpa [p] using ((Graph.Walk.cons_isCycle_iff e hlink r).mp hc').1
    | @cons _ w _ e₀ h₀ q' =>
      have hsup_c' : c'.support.tail = q'.support.dropLast ++ a :: r.support := by
        rw [hc'_eq, Graph.Walk.support_append_eq_support_dropLast_append,
          Graph.Walk.support_cons, Graph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil q'.support_ne_nil, List.cons_append, List.tail_cons]
      have hsup_p : p.support = r.support ++ (q'.support.dropLast ++ [a]) := by
        have hr_eq : r.support.dropLast ++ [u] = r.support := by
          simpa only [r.getLast_support] using List.dropLast_append_getLast r.support_ne_nil
        have hq'_eq : q'.support.dropLast ++ [a] = q'.support := by
          simpa only [q'.getLast_support] using List.dropLast_append_getLast q'.support_ne_nil
        rw [Graph.Walk.support_append_eq_support_dropLast_append, Graph.Walk.support_cons]
        calc
          r.support.dropLast ++ (u :: q'.support)
              = (r.support.dropLast ++ [u]) ++ q'.support := by simp [List.append_assoc]
          _ = r.support ++ (q'.support.dropLast ++ [a]) := by rw [hr_eq, hq'_eq]
      have hperm : p.support.Perm c'.support.tail := by
        rw [hsup_p, hsup_c']
        exact List.perm_append_comm.trans (List.Perm.of_eq (by simp [List.append_assoc]))
      exact (Graph.Walk.isPath_def p).mpr (hperm.nodup_iff.mpr hc'.support_tail_nodup)
  have hC_sub_p : C ⊆ walkEdgeFinset p := by
    intro x hxC
    have hx_c' : x ∈ c'.edges := mem_walkEdgeFinset_iff.mp (hsub hxC)
    rw [hc'_eq, Graph.Walk.edges_append, Graph.Walk.edges_cons, List.mem_append,
      List.mem_cons] at hx_c'
    have hne : x ≠ e := fun hEq ↦ he_not_C (hEq ▸ hxC)
    rw [mem_walkEdgeFinset_iff]
    simp only [p, Graph.Walk.edges_append, List.mem_append]
    rcases hx_c' with hxq | rfl | hxr
    · exact Or.inr hxq
    · exact absurd rfl hne
    · exact Or.inl hxr
  exact not_cycle_subset_isPath hp hC hC_sub_p

/-- General controlled-cycles criterion: if a connected loopless graph admits an edge weight
`w : E → ℕ` whose maximum on every cycle `C` equals `C.card`, then `γ ∼_n δ` holds if and only
if `γ` and `δ` agree on every edge of weight `> n`, so `G` has controlled cycles. -/
theorem hasControlledCycles_of_cycle_max_weight [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hconn : G.Connected) (w : E → ℕ)
    (hw : ∀ C : Finset E, IsCycleEdgeFinset G C →
      (∀ e ∈ C, w e ≤ C.card) ∧ ∃ e ∈ C, w e = C.card) :
    HasControlledCycles G := by
  have hiff : ∀ {u v : V} (n : ℕ) (γ δ : EndpointSimplePath G u v),
      PathEquivAtLevel G n γ δ ↔
        ∀ e : E, n < w e → (e ∈ γ.edgeFinset ↔ e ∈ δ.edgeFinset) := by
    intro u v n γ δ
    constructor
    · intro heq e hwe
      by_contra hne
      have hmem_sd : e ∈ γ.edgeFinset ∆ δ.edgeFinset := by rw [Finset.mem_symmDiff]; tauto
      obtain ⟨𝒞, h𝒞_cyc, _, h𝒞_uni⟩ := endpoint_symmDiff_decomp_cycles γ δ
      rw [← h𝒞_uni, Finset.mem_biUnion] at hmem_sd
      obtain ⟨C, hCmem, heC⟩ := hmem_sd
      have hC : IsCycleEdgeFinset G C := h𝒞_cyc C hCmem
      have hCsub : C ⊆ γ.edgeFinset ∆ δ.edgeFinset := fun x hx ↦
        h𝒞_uni ▸ Finset.mem_biUnion.mpr ⟨C, hCmem, hx⟩
      have hdiv := (pathsDivergeOnCycle_iff_subset_symmDiff γ δ hC).mpr hCsub
      exact notDivergeAbove_iff.mp (pathEquivAtLevel_iff.mp heq) C hC
        (lt_of_lt_of_le hwe ((hw C hC).1 e heC)) hdiv
    · intro hagree
      rw [pathEquivAtLevel_iff, notDivergeAbove_iff]
      intro C hC hcard hdiv
      have hsub := (pathsDivergeOnCycle_iff_subset_symmDiff γ δ hC).mp hdiv
      obtain ⟨e, heC, hwe⟩ := (hw C hC).2
      have hmem := Finset.mem_symmDiff.mp (hsub heC)
      have ha := hagree e (hwe.symm ▸ hcard)
      tauto
  rw [hasControlledCycles_iff]
  refine ⟨hconn, fun u v n ↦ ⟨?_, ?_, ?_⟩⟩
  · intro γ; exact (hiff n γ γ).mpr (fun _ _ ↦ Iff.rfl)
  · intro γ δ h; exact (hiff n δ γ).mpr (fun e hwe ↦ ((hiff n γ δ).mp h e hwe).symm)
  · intro γ δ η h1 h2
    exact (hiff n γ η).mpr (fun e hwe ↦
      ((hiff n γ δ).mp h1 e hwe).trans ((hiff n δ η).mp h2 e hwe))

end GraphHelpers

/-! ## Section 1: Example 1 — The Bi-Infinite Ladder Graph -/

section Example1Ladder

/-- Source endpoint of an edge in the bi-infinite ladder graph (Section 3, Example 1, p. 5).
`Sum.inl (i, b)` is the horizontal edge joining `(i, b)` and `(i + 1, b)`; `Sum.inr i` is the
vertical rung joining `(i, false)` and `(i, true)`. -/
def ladderSrc : (ℤ × Bool) ⊕ ℤ → ℤ × Bool
  | Sum.inl (i, b) => (i, b)
  | Sum.inr i => (i, false)

/-- Target endpoint of an edge in the bi-infinite ladder graph (Section 3, Example 1, p. 5). -/
def ladderDst : (ℤ × Bool) ⊕ ℤ → ℤ × Bool
  | Sum.inl (i, b) => (i + 1, b)
  | Sum.inr i => (i, true)

/-- **Example 1** (Section 3, pp. 4–5): the bi-infinite ladder graph with vertex set `ℤ × Bool`
and horizontal rail edges `Sum.inl (i, b)` plus vertical rungs `Sum.inr i`. -/
def ladderGraph : Graph (ℤ × Bool) ((ℤ × Bool) ⊕ ℤ) :=
  graphOfEnds ladderSrc ladderDst

@[simp]
theorem ladderGraph_isLink (e : (ℤ × Bool) ⊕ ℤ) (x y : ℤ × Bool) :
    ladderGraph.IsLink e x y ↔
      (x = ladderSrc e ∧ y = ladderDst e) ∨ (x = ladderDst e ∧ y = ladderSrc e) := by
  rfl

instance ladderGraph_loopless : ladderGraph.Loopless := by
  refine graphOfEnds_loopless ?_
  rintro (⟨i, b⟩ | i) h
  · have hi : i = i + 1 := congrArg Prod.fst h; omega
  · exact Bool.false_ne_true (congrArg Prod.snd h)

/-- The bi-infinite ladder graph `ladderGraph` is connected. -/
theorem ladderGraph_connected : ladderGraph.Connected := by
  refine graphOfEnds_connected (0, false) ?_
  have hbot : ∀ i : ℤ, ladderGraph.Reachable (0, false) (i, false) := by
    intro i
    refine Int.induction_on i (Graph.Reachable.refl (Set.mem_univ _)) ?_ ?_
    · intro k hk
      have hlink : ladderGraph.IsLink (Sum.inl (k, false)) (k, false) (k + 1, false) :=
        graphOfEnds_isLink_fwd ladderSrc ladderDst (Sum.inl (k, false))
      exact hk.trans hlink.reachable
    · intro k hk
      have hlink : ladderGraph.IsLink (Sum.inl (-(k : ℤ) - 1, false))
          (-(k : ℤ), false) (-(k : ℤ) - 1, false) := by
        rw [ladderGraph_isLink]; right; simp [ladderSrc, ladderDst]
      exact hk.trans hlink.reachable
  rintro ⟨i, b⟩
  cases b
  · exact hbot i
  · have hrung : ladderGraph.IsLink (Sum.inr i) (i, false) (i, true) :=
      graphOfEnds_isLink_fwd ladderSrc ladderDst (Sum.inr i)
    exact (hbot i).trans hrung.reachable

private lemma ladder_isLink_horiz (i : ℤ) (b : Bool) :
    ladderGraph.IsLink (Sum.inl (i, b)) (i, b) (i + 1, b) :=
  (ladderGraph_isLink _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

private lemma ladder_isLink_rung (i : ℤ) :
    ladderGraph.IsLink (Sum.inr i) (i, false) (i, true) :=
  (ladderGraph_isLink _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Simple path $\gamma = (e_1, e_2, e_5)$ from `(0, true)` to `(2, false)` in `ladderGraph`
(Example 1, p. 5). -/
def ladderPathGamma : EndpointSimplePath ladderGraph (0, true) (2, false) :=
  ⟨Graph.Walk.cons (Sum.inl (0, true)) (ladder_isLink_horiz 0 true)
    (Graph.Walk.cons (Sum.inl (1, true)) (ladder_isLink_horiz 1 true)
      (Graph.Walk.cons (Sum.inr 2) (ladder_isLink_rung 2).symm Graph.Walk.nil)),
    by
      rw [Graph.Walk.isPath_def]
      simp only [Graph.Walk.support_cons, Graph.Walk.support_nil]
      decide⟩

/-- Simple path $\delta = (e_1, e_4, e_7)$ from `(0, true)` to `(2, false)` in `ladderGraph`
(Example 1, p. 5). -/
def ladderPathDelta : EndpointSimplePath ladderGraph (0, true) (2, false) :=
  ⟨Graph.Walk.cons (Sum.inl (0, true)) (ladder_isLink_horiz 0 true)
    (Graph.Walk.cons (Sum.inr 1) (ladder_isLink_rung 1).symm
      (Graph.Walk.cons (Sum.inl (1, false)) (ladder_isLink_horiz 1 false) Graph.Walk.nil)),
    by
      rw [Graph.Walk.isPath_def]
      simp only [Graph.Walk.support_cons, Graph.Walk.support_nil]
      decide⟩

/-- Simple path $\varepsilon = (e_3, e_6, e_7)$ from `(0, true)` to `(2, false)` in `ladderGraph`
(Example 1, p. 5). -/
def ladderPathEps : EndpointSimplePath ladderGraph (0, true) (2, false) :=
  ⟨Graph.Walk.cons (Sum.inr 0) (ladder_isLink_rung 0).symm
    (Graph.Walk.cons (Sum.inl (0, false)) (ladder_isLink_horiz 0 false)
      (Graph.Walk.cons (Sum.inl (1, false)) (ladder_isLink_horiz 1 false) Graph.Walk.nil)),
    by
      rw [Graph.Walk.isPath_def]
      simp only [Graph.Walk.support_cons, Graph.Walk.support_nil]
      decide⟩

/-- $\gamma$ and $\delta$ do not diverge on any cycle of length $> 4$ ($\gamma \sim_4 \delta$),
since $|\gamma \Delta \delta| = 4$ (Example 1, p. 5). -/
theorem ladderPathGamma_equiv_delta :
    PathEquivAtLevel ladderGraph 4 ladderPathGamma ladderPathDelta := by
  rw [pathEquivAtLevel_iff, notDivergeAbove_iff]
  intro C hC hcard hdiv
  have hsub := (pathsDivergeOnCycle_iff_subset_symmDiff ladderPathGamma ladderPathDelta hC).mp hdiv
  have hγ : ladderPathGamma.edgeFinset = {Sum.inl (0, true), Sum.inl (1, true), Sum.inr 2} := by
    ext e; simp [ladderPathGamma, EndpointSimplePath.mem_edgeFinset_iff]
  have hδ : ladderPathDelta.edgeFinset = {Sum.inl (0, true), Sum.inr 1, Sum.inl (1, false)} := by
    ext e; simp [ladderPathDelta, EndpointSimplePath.mem_edgeFinset_iff]
  have hsd : (ladderPathGamma.edgeFinset ∆ ladderPathDelta.edgeFinset).card = 4 := by
    rw [hγ, hδ]; decide
  have hle : C.card ≤ 4 := hsd ▸ Finset.card_le_card hsub
  omega

/-- $\delta$ and $\varepsilon$ do not diverge on any cycle of length $> 4$
($\delta \sim_4 \varepsilon$), since $|\delta \Delta \varepsilon| = 4$ (Example 1, p. 5). -/
theorem ladderPathDelta_equiv_eps :
    PathEquivAtLevel ladderGraph 4 ladderPathDelta ladderPathEps := by
  rw [pathEquivAtLevel_iff, notDivergeAbove_iff]
  intro C hC hcard hdiv
  have hsub := (pathsDivergeOnCycle_iff_subset_symmDiff ladderPathDelta ladderPathEps hC).mp hdiv
  have hδ : ladderPathDelta.edgeFinset = {Sum.inl (0, true), Sum.inr 1, Sum.inl (1, false)} := by
    ext e; simp [ladderPathDelta, EndpointSimplePath.mem_edgeFinset_iff]
  have hε : ladderPathEps.edgeFinset = {Sum.inr 0, Sum.inl (0, false), Sum.inl (1, false)} := by
    ext e; simp [ladderPathEps, EndpointSimplePath.mem_edgeFinset_iff]
  have hsd : (ladderPathDelta.edgeFinset ∆ ladderPathEps.edgeFinset).card = 4 := by
    rw [hδ, hε]; decide
  have hle : C.card ≤ 4 := hsd ▸ Finset.card_le_card hsub
  omega

/-- $\gamma$ and $\varepsilon$ diverge on the perimeter cycle
$\gamma \Delta \varepsilon = \{e_1, e_2, e_5, e_7, e_6, e_3\}$ of length $6 > 4$, so
$\gamma \nsim_4 \varepsilon$ (Example 1, p. 5; note that the paper text writes "length 8" where the
actual cycle length is $6$). -/
theorem not_ladderPathGamma_equiv_eps :
    ¬ PathEquivAtLevel ladderGraph 4 ladderPathGamma ladderPathEps := by
  let c : ladderGraph.Walk (0, true) (0, true) :=
    Graph.Walk.cons (Sum.inl (0, true)) (ladder_isLink_horiz 0 true)
      (Graph.Walk.cons (Sum.inl (1, true)) (ladder_isLink_horiz 1 true)
        (Graph.Walk.cons (Sum.inr 2) (ladder_isLink_rung 2).symm
          (Graph.Walk.cons (Sum.inl (1, false)) (ladder_isLink_horiz 1 false).symm
            (Graph.Walk.cons (Sum.inl (0, false)) (ladder_isLink_horiz 0 false).symm
              (Graph.Walk.cons (Sum.inr 0) (ladder_isLink_rung 0) Graph.Walk.nil)))))
  have hc : c.IsCycle := by
    rw [Graph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hlen := congrArg Graph.Walk.length h
      simp [c] at hlen
    · simp only [c, Graph.Walk.edges_cons, Graph.Walk.edges_nil]; decide
    · simp only [c, Graph.Walk.support_cons, Graph.Walk.support_nil, List.tail_cons]; decide
  have hC : IsCycleEdgeFinset ladderGraph (walkEdgeFinset c) :=
    isCycleEdgeFinset_iff.mpr ⟨(0, true), Set.mem_univ _, c, hc, rfl⟩
  have hcard : 4 < (walkEdgeFinset c).card := by
    rw [card_walkEdgeFinset_of_isCycle hc]; simp [c]
  have hγ : ladderPathGamma.edgeFinset = {Sum.inl (0, true), Sum.inl (1, true), Sum.inr 2} := by
    ext e; simp [ladderPathGamma, EndpointSimplePath.mem_edgeFinset_iff]
  have hε : ladderPathEps.edgeFinset = {Sum.inr 0, Sum.inl (0, false), Sum.inl (1, false)} := by
    ext e; simp [ladderPathEps, EndpointSimplePath.mem_edgeFinset_iff]
  have hc_edges : walkEdgeFinset c =
      {Sum.inl (0, true), Sum.inl (1, true), Sum.inr 2, Sum.inl (1, false), Sum.inl (0, false),
        Sum.inr 0} := by
    ext e; simp [c, mem_walkEdgeFinset_iff]
  have hsub : walkEdgeFinset c ⊆ ladderPathGamma.edgeFinset ∆ ladderPathEps.edgeFinset := by
    rw [hc_edges, hγ, hε]; decide
  have hdiv := (pathsDivergeOnCycle_iff_subset_symmDiff ladderPathGamma ladderPathEps hC).mpr hsub
  intro heq
  exact notDivergeAbove_iff.mp (pathEquivAtLevel_iff.mp heq) (walkEdgeFinset c) hC hcard hdiv

/-- **Example 1** (Section 3, pp. 4–5): the bi-infinite ladder graph `ladderGraph` is not a graph
with controlled cycles, because $\sim_4$ fails transitivity on
`ladderPathGamma`, `ladderPathDelta`, `ladderPathEps`. -/
theorem not_hasControlledCycles_ladderGraph : ¬ HasControlledCycles ladderGraph := by
  intro hcc
  have heq : Equivalence (@PathEquivAtLevel _ _ _ ladderGraph 4 (0, true) (2, false)) :=
    (hasControlledCycles_iff.mp hcc).2 (0, true) (2, false) 4
  exact not_ladderPathGamma_equiv_eps
    (heq.trans ladderPathGamma_equiv_delta ladderPathDelta_equiv_eps)

end Example1Ladder

/-! ## Section 2: Example 2 — The Graphs $\Gamma_{\mathbf{k}, l}$ -/

section Example2GammaKL

/-- Vertices of $\Gamma_{\mathbf{k}, l}$ (Section 3, Example 2, pp. 5–6):
cut vertices `cut i` at $(k_i, 0)$, and internal vertices `inner i j m` along the $j$-th parallel
branch ($j \in \mathrm{Fin}\ l$) between `cut i` and `cut (i + 1)`. -/
inductive GammaKLVert (k : ℕ → ℕ) (l : ℕ)
  | cut (i : ℕ)
  | inner (i : ℕ) (j : Fin l) (m : Fin (k (i + 1) - k i - 1))
  deriving DecidableEq

/-- Edges of $\Gamma_{\mathbf{k}, l}$ (Section 3, Example 2, pp. 5–6):
`step i j m` is the $m$-th edge along branch `j` in block `i`, connecting step `m` to step
`m + 1` between `cut i` and `cut (i + 1)`. -/
inductive GammaKLEdge (k : ℕ → ℕ) (l : ℕ)
  | step (i : ℕ) (j : Fin l) (m : Fin (k (i + 1) - k i))
  deriving DecidableEq

instance instCountableGammaKLVert (k : ℕ → ℕ) (l : ℕ) : Countable (GammaKLVert k l) := by
  let f : GammaKLVert k l → ℕ ⊕ (ℕ × ℕ × ℕ) := fun v ↦ match v with
    | .cut i => Sum.inl i
    | .inner i j m => Sum.inr (i, j.1, m.1)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
    · exact congrArg GammaKLVert.cut h
    · rcases h with ⟨rfl, hj, hm⟩
      congr 1
      · exact Fin.ext hj
      · exact Fin.ext hm
  exact hf.countable

instance instCountableGammaKLEdge (k : ℕ → ℕ) (l : ℕ) : Countable (GammaKLEdge k l) := by
  let f : GammaKLEdge k l → ℕ × ℕ × ℕ := fun e ↦ match e with
    | .step i j m => (i, j.1, m.1)
  have hf : Function.Injective f := by
    rintro ⟨i₁, j₁, m₁⟩ ⟨i₂, j₂, m₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hj, hm⟩
    congr 1
    · exact Fin.ext hj
    · exact Fin.ext hm
  exact hf.countable

/-- The $m$-th vertex along branch `j` of block `i` in $\Gamma_{\mathbf{k}, l}$
($0 \le m \le k_{i+1} - k_i$): `cut i` at $m = 0$, `inner i j ⟨m - 1, _⟩` for
$1 \le m < k_{i+1} - k_i$, and `cut (i + 1)` at $m \ge k_{i+1} - k_i$. -/
def gammaKLBranchVert (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l) : ℕ → GammaKLVert k l
  | 0 => .cut i
  | m + 1 =>
    if _hlt : m + 1 < k (i + 1) - k i then .inner i j ⟨m, by omega⟩
    else .cut (i + 1)

@[simp]
theorem gammaKLBranchVert_zero (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l) :
    gammaKLBranchVert k l i j 0 = .cut i := by rfl

theorem gammaKLBranchVert_inner (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l) {m : ℕ}
    (hlt : m + 1 < k (i + 1) - k i) :
    gammaKLBranchVert k l i j (m + 1) = .inner i j ⟨m, by omega⟩ := by
  simp [gammaKLBranchVert, hlt]

theorem gammaKLBranchVert_end (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (hlen : 0 < k (i + 1) - k i) :
    gammaKLBranchVert k l i j (k (i + 1) - k i) = .cut (i + 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  rw [hd]
  simp only [gammaKLBranchVert, dite_eq_right_iff]
  intro hlt
  omega

/-- Source endpoint of an edge in $\Gamma_{\mathbf{k}, l}$. -/
def gammaKLSrc (k : ℕ → ℕ) (l : ℕ) : GammaKLEdge k l → GammaKLVert k l
  | .step i j m => gammaKLBranchVert k l i j m.1

/-- Target endpoint of an edge in $\Gamma_{\mathbf{k}, l}$. -/
def gammaKLDst (k : ℕ → ℕ) (l : ℕ) : GammaKLEdge k l → GammaKLVert k l
  | .step i j m => gammaKLBranchVert k l i j (m.1 + 1)

/-- **Example 2** (Section 3, pp. 5–6): the graph $\Gamma_{\mathbf{k}, l}$
consisting of a chain of blocks between cut vertices `cut i` and `cut (i + 1)` joined by `l`
internally disjoint parallel paths of length `k (i + 1) - k i`. -/
def gammaKL (k : ℕ → ℕ) (l : ℕ) : Graph (GammaKLVert k l) (GammaKLEdge k l) :=
  graphOfEnds (gammaKLSrc k l) (gammaKLDst k l)

@[simp]
theorem gammaKL_isLink (k : ℕ → ℕ) (l : ℕ) (e : GammaKLEdge k l) (x y : GammaKLVert k l) :
    (gammaKL k l).IsLink e x y ↔
      (x = gammaKLSrc k l e ∧ y = gammaKLDst k l e) ∨
        (x = gammaKLDst k l e ∧ y = gammaKLSrc k l e) := by rfl

@[simp]
theorem gammaKL_inc (k : ℕ → ℕ) (l : ℕ) (e : GammaKLEdge k l) (x : GammaKLVert k l) :
    (gammaKL k l).Inc e x ↔ x = gammaKLSrc k l e ∨ x = gammaKLDst k l e :=
  graphOfEnds_inc (gammaKLSrc k l) (gammaKLDst k l) e x

theorem gammaKL_isLink_step (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (m : Fin (k (i + 1) - k i)) :
    (gammaKL k l).IsLink (.step i j m)
      (gammaKLBranchVert k l i j m.1) (gammaKLBranchVert k l i j (m.1 + 1)) :=
  (gammaKL_isLink k l _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

private lemma gammaKLBranchVert_inj (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    {t₁ t₂ : ℕ} (h₁ : t₁ ≤ k (i + 1) - k i) (h₂ : t₂ ≤ k (i + 1) - k i)
    (heq : gammaKLBranchVert k l i j t₁ = gammaKLBranchVert k l i j t₂) : t₁ = t₂ := by
  cases t₁ with
  | zero =>
    cases t₂ with
    | zero => rfl
    | succ t₂ =>
      simp only [gammaKLBranchVert] at heq
      by_cases h : t₂ + 1 < k (i + 1) - k i <;> simp [h] at heq
  | succ t₁ =>
    cases t₂ with
    | zero =>
      simp only [gammaKLBranchVert] at heq
      by_cases h : t₁ + 1 < k (i + 1) - k i <;> simp [h] at heq
    | succ t₂ =>
      simp only [gammaKLBranchVert] at heq
      by_cases ha : t₁ + 1 < k (i + 1) - k i <;> by_cases hb : t₂ + 1 < k (i + 1) - k i <;>
        simp only [ha, hb, ↓reduceDIte] at heq
      · cases heq; rfl
      · cases heq
      · cases heq
      · omega

instance gammaKL_loopless (k : ℕ → ℕ) (l : ℕ) : (gammaKL k l).Loopless := by
  refine graphOfEnds_loopless ?_
  rintro ⟨i, j, m⟩ h
  have h' : gammaKLBranchVert k l i j m.1 = gammaKLBranchVert k l i j (m.1 + 1) := h
  have := gammaKLBranchVert_inj k l i j (by omega) (by omega) h'
  omega

/-- Partial walk along branch `j` of block `i` from `cut i` to step `m`
($m \le k_{i+1} - k_i$). -/
def gammaKLBranchPrefix (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l) :
    ∀ m : ℕ, m ≤ k (i + 1) - k i →
      (gammaKL k l).Walk (gammaKLBranchVert k l i j 0) (gammaKLBranchVert k l i j m)
  | 0, _ => Graph.Walk.nil
  | m + 1, hm =>
    (gammaKLBranchPrefix k l i j m (by omega)).append
      (Graph.Walk.cons (.step i j ⟨m, by omega⟩)
        (gammaKL_isLink_step k l i j ⟨m, by omega⟩) Graph.Walk.nil)

private lemma gammaKLBranchPrefix_edges (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (m : ℕ) (hm : m ≤ k (i + 1) - k i) (e : GammaKLEdge k l) :
    e ∈ (gammaKLBranchPrefix k l i j m hm).edges ↔
      ∃ t : Fin (k (i + 1) - k i), t.1 < m ∧ e = .step i j t := by
  induction m with
  | zero => simp [gammaKLBranchPrefix]
  | succ m ih =>
    simp only [gammaKLBranchPrefix, Graph.Walk.edges_append, Graph.Walk.edges_cons,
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

private lemma gammaKLBranchPrefix_support (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (m : ℕ) (hm : m ≤ k (i + 1) - k i) (v : GammaKLVert k l) :
    v ∈ (gammaKLBranchPrefix k l i j m hm).support ↔
      ∃ t ≤ m, v = gammaKLBranchVert k l i j t := by
  induction m with
  | zero => simp [gammaKLBranchPrefix]
  | succ m ih =>
    simp only [gammaKLBranchPrefix, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨m + 1, le_rfl, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htm : t ≤ m
      · exact Or.inl ⟨t, htm, rfl⟩
      · exact Or.inr (by congr 1; omega)

private lemma gammaKLBranchPrefix_isPath (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (m : ℕ) (hm : m ≤ k (i + 1) - k i) :
    (gammaKLBranchPrefix k l i j m hm).IsPath := by
  induction m with
  | zero => simp [gammaKLBranchPrefix]
  | succ m ih =>
    rw [Graph.Walk.isPath_def]
    simp only [gammaKLBranchPrefix, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.nodup_append, List.nodup_singleton,
      List.mem_singleton, true_and]
    refine ⟨(Graph.Walk.isPath_def _).mp (ih (by omega)), ?_⟩
    intro v hv w hw hEq
    subst hw hEq
    obtain ⟨t, ht, hvt⟩ := (gammaKLBranchPrefix_support k l i j m (by omega) _).mp hv
    have := gammaKLBranchVert_inj k l i j hm (by omega) hvt
    omega

/-- Full simple path along branch `j` of block `i` from `cut i` to `cut (i + 1)` in
$\Gamma_{\mathbf{k}, l}$. -/
def gammaKLBranchWalk (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (hlen : 0 < k (i + 1) - k i) : (gammaKL k l).Walk (.cut i) (.cut (i + 1)) :=
  (gammaKLBranchPrefix k l i j (k (i + 1) - k i) le_rfl).copy
    (gammaKLBranchVert_zero k l i j) (gammaKLBranchVert_end k l i j hlen)

/-- Finset of all edges on branch `j` of block `i` in $\Gamma_{\mathbf{k}, l}$. -/
def gammaKLBranchEdges (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l) : Finset (GammaKLEdge k l) :=
  Finset.univ.image (fun m : Fin (k (i + 1) - k i) ↦ GammaKLEdge.step i j m)

@[simp]
theorem mem_gammaKLBranchEdges_iff (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (e : GammaKLEdge k l) :
    e ∈ gammaKLBranchEdges k l i j ↔ ∃ m, e = .step i j m := by
  simp only [gammaKLBranchEdges, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem card_gammaKLBranchEdges (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l) :
    (gammaKLBranchEdges k l i j).card = k (i + 1) - k i := by
  rw [gammaKLBranchEdges, Finset.card_image_of_injective]
  · simp
  · intro m₁ m₂ h; cases h; rfl

theorem gammaKLBranchWalk_isPath (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (hlen : 0 < k (i + 1) - k i) : (gammaKLBranchWalk k l i j hlen).IsPath := by
  rw [gammaKLBranchWalk, Graph.Walk.isPath_copy]
  exact gammaKLBranchPrefix_isPath k l i j (k (i + 1) - k i) le_rfl

theorem gammaKLBranchWalk_edgeFinset (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (hlen : 0 < k (i + 1) - k i) :
    walkEdgeFinset (gammaKLBranchWalk k l i j hlen) = gammaKLBranchEdges k l i j := by
  ext e
  rw [mem_walkEdgeFinset_iff, gammaKLBranchWalk, Graph.Walk.edges_copy,
    gammaKLBranchPrefix_edges, mem_gammaKLBranchEdges_iff]
  exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, t.2, ht⟩⟩

theorem gammaKLBranchWalk_support (k : ℕ → ℕ) (l : ℕ) (i : ℕ) (j : Fin l)
    (hlen : 0 < k (i + 1) - k i) (v : GammaKLVert k l) :
    v ∈ (gammaKLBranchWalk k l i j hlen).support ↔
      v = .cut i ∨ v = .cut (i + 1) ∨ ∃ m, v = .inner i j m := by
  rw [gammaKLBranchWalk, Graph.Walk.support_copy, gammaKLBranchPrefix_support]
  constructor
  · rintro ⟨t, ht, rfl⟩
    cases t with
    | zero => exact Or.inl rfl
    | succ t =>
      by_cases hlt : t + 1 < k (i + 1) - k i
      · exact Or.inr (Or.inr ⟨⟨t, by omega⟩, gammaKLBranchVert_inner k l i j hlt⟩)
      · have hteq : t + 1 = k (i + 1) - k i := by omega
        exact Or.inr (Or.inl (by rw [hteq]; exact gammaKLBranchVert_end k l i j hlen))
  · rintro (rfl | rfl | ⟨m, rfl⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨k (i + 1) - k i, le_rfl, (gammaKLBranchVert_end k l i j hlen).symm⟩
    · exact ⟨m.1 + 1, by omega, (gammaKLBranchVert_inner k l i j (by omega)).symm⟩

/-- The graph $\Gamma_{\mathbf{k}, l}$ is connected whenever `k` is strictly monotone and
`2 ≤ l`. -/
theorem gammaKL_connected {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k) (hl : 2 ≤ l) :
    (gammaKL k l).Connected := by
  let j0 : Fin l := ⟨0, by omega⟩
  have hcut : ∀ i : ℕ, (gammaKL k l).Reachable (.cut 0) (.cut i) := by
    intro i
    induction i with
    | zero => exact Graph.Reachable.refl (Set.mem_univ _)
    | succ i ih =>
      have hlen : 0 < k (i + 1) - k i := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self i))
      exact ih.trans ((gammaKLBranchWalk k l i j0 hlen).reachable (Set.mem_univ _))
  refine graphOfEnds_connected (.cut 0) ?_
  rintro (i | ⟨i, j, m⟩)
  · exact hcut i
  · have hvert : gammaKLBranchVert k l i j (m.1 + 1) = .inner i j m :=
      gammaKLBranchVert_inner k l i j (by omega)
    have hwalk : (gammaKL k l).Walk (.cut i) (.inner i j m) :=
      hvert ▸ gammaKLBranchPrefix k l i j (m.1 + 1) (by omega)
    exact (hcut i).trans (hwalk.reachable (Set.mem_univ _))

private lemma gammaKL_branchVert_eq_cut_iff (k : ℕ → ℕ) (l : ℕ) (a : ℕ) (j : Fin l) (m : ℕ)
    (c : ℕ) :
    gammaKLBranchVert k l a j m = .cut c ↔
      (m = 0 ∧ a = c) ∨ (0 < m ∧ ¬ m < k (a + 1) - k a ∧ a + 1 = c) := by
  cases m with
  | zero => simp [gammaKLBranchVert]
  | succ m =>
    simp only [gammaKLBranchVert, Nat.succ_ne_zero, false_and, false_or, Nat.succ_pos, true_and]
    split_ifs with hlt <;> simp [hlt]

private lemma gammaKL_branchVert_eq_inner_iff (k : ℕ → ℕ) (l : ℕ) (a : ℕ) (j : Fin l) (m : ℕ)
    (i : ℕ) (j' : Fin l) (t : Fin (k (i + 1) - k i - 1)) :
    gammaKLBranchVert k l a j m = .inner i j' t ↔
      ∃ _hlt : m < k (a + 1) - k a, 0 < m ∧ a = i ∧ j = j' ∧ m - 1 = t.1 := by
  cases m with
  | zero => simp [gammaKLBranchVert]
  | succ m =>
    simp only [gammaKLBranchVert]
    split_ifs with hlt
    · constructor
      · intro h; cases h; exact ⟨hlt, Nat.succ_pos _, rfl, rfl, rfl⟩
      · rintro ⟨_, _, rfl, rfl, hm⟩; congr 1; exact Fin.ext hm
    · constructor
      · intro h; cases h
      · rintro ⟨hlt', _⟩; exact absurd hlt' hlt

/-- Every vertex of $\Gamma_{\mathbf{k}, l}$ has extended degree at most $2l$, so
$\Gamma_{\mathbf{k}, l}$ has uniformly bounded degree. -/
theorem gammaKL_hasUniformlyBoundedDegree {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k)
    (hl : 2 ≤ l) : HasUniformlyBoundedDegree (gammaKL k l) := by
  rw [hasUniformlyBoundedDegree_iff]
  refine ⟨2 * l, fun v _ ↦ ?_⟩
  cases v with
  | cut i =>
    have hlen_i : 0 < k (i + 1) - k i := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self i))
    cases i with
    | zero =>
      let F : Finset (GammaKLEdge k l) :=
        Finset.univ.image (fun j : Fin l ↦ GammaKLEdge.step 0 j ⟨0, hlen_i⟩)
      refine eDegree_le_of_incidenceSet_subset (F := F) ?_ ?_
      · rintro ⟨a, j, m⟩ hinc
        rw [Graph.mem_incidenceSet, gammaKL_inc] at hinc
        simp only [gammaKLSrc, gammaKLDst, eq_comm (a := GammaKLVert.cut 0),
          gammaKL_branchVert_eq_cut_iff] at hinc
        have ha : a = 0 ∧ m.1 = 0 := by omega
        rcases ha with ⟨rfl, hm⟩
        have hm0 : m = ⟨0, hlen_i⟩ := Fin.ext hm
        subst hm0
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      · exact Finset.card_image_le.trans (by simp; omega)
    | succ i =>
      have hlen_prev : 0 < k (i + 1) - k i := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self i))
      let F₁ : Finset (GammaKLEdge k l) :=
        Finset.univ.image (fun j : Fin l ↦ GammaKLEdge.step i j ⟨k (i + 1) - k i - 1, by omega⟩)
      let F₂ : Finset (GammaKLEdge k l) :=
        Finset.univ.image (fun j : Fin l ↦ GammaKLEdge.step (i + 1) j ⟨0, hlen_i⟩)
      refine eDegree_le_of_incidenceSet_subset (F := F₁ ∪ F₂) ?_ ?_
      · rintro ⟨a, j, m⟩ hinc
        rw [Graph.mem_incidenceSet, gammaKL_inc] at hinc
        simp only [gammaKLSrc, gammaKLDst, eq_comm (a := GammaKLVert.cut (i + 1)),
          gammaKL_branchVert_eq_cut_iff] at hinc
        simp only [Finset.mem_coe, Finset.mem_union, F₁, F₂, Finset.mem_image, Finset.mem_univ,
          true_and]
        rcases hinc with (⟨hm0, ha⟩ | ⟨_, hge, _⟩) | (⟨h0, _⟩ | ⟨_, hge, ha⟩)
        · subst ha
          exact Or.inr ⟨j, by congr 1; exact Fin.ext hm0.symm⟩
        · exact absurd m.2 hge
        · omega
        · have ha' : a = i := by omega
          subst ha'
          have hmlt := m.2
          exact Or.inl ⟨j, by congr 1; exact Fin.ext (by dsimp; omega)⟩
      · calc
          (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
          _ ≤ l + l := add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp))
          _ = 2 * l := by omega
  | inner i j m =>
    let e₁ : GammaKLEdge k l := .step i j ⟨m.1, by omega⟩
    let e₂ : GammaKLEdge k l := .step i j ⟨m.1 + 1, by omega⟩
    refine eDegree_le_of_incidenceSet_subset (F := {e₁, e₂}) ?_ ?_
    · rintro ⟨a, j', t⟩ hinc
      rw [Graph.mem_incidenceSet, gammaKL_inc] at hinc
      simp only [gammaKLSrc, gammaKLDst, eq_comm (a := GammaKLVert.inner i j m),
        gammaKL_branchVert_eq_inner_iff] at hinc
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, e₁, e₂]
      rcases hinc with ⟨_, _, rfl, rfl, ht⟩ | ⟨_, _, rfl, rfl, ht⟩
      · exact Or.inr (by congr 1; exact Fin.ext (by dsimp; omega))
      · exact Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))
    · exact (Finset.card_le_two).trans (by omega)

private lemma gammaKL_disjoint_branchEdges (k : ℕ → ℕ) (l : ℕ) (i : ℕ)
    {j₁ j₂ : Fin l} (hne : j₁ ≠ j₂) :
    Disjoint (gammaKLBranchEdges k l i j₁) (gammaKLBranchEdges k l i j₂) := by
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  rw [mem_gammaKLBranchEdges_iff] at h₁ h₂
  rcases h₁ with ⟨_, rfl⟩
  rcases h₂ with ⟨_, h⟩
  cases h
  exact hne rfl

private lemma gammaKL_isCycle_walk_two_branches {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k) (i : ℕ)
    {j₁ j₂ : Fin l} (hne : j₁ ≠ j₂) :
    let hlen : 0 < k (i + 1) - k i := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self i))
    ((gammaKLBranchWalk k l i j₁ hlen).append
      (gammaKLBranchWalk k l i j₂ hlen).reverse).IsCycle := by
  intro hlen
  refine isCycle_append_reverse_of_internallyDisjoint (by intro h; cases h)
    (gammaKLBranchWalk_isPath k l i j₁ hlen) (gammaKLBranchWalk_isPath k l i j₂ hlen) ?_ ?_
  · rw [Graph.Walk.internallyDisjoint_def]
    intro v hv₁ hv₂
    rw [gammaKLBranchWalk_support] at hv₁ hv₂
    rcases hv₁ with rfl | rfl | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hv₂ with h | h | ⟨_, h⟩ <;> cases h
      exact absurd rfl hne
  · intro e he₁ he₂
    have hm₁ : e ∈ gammaKLBranchEdges k l i j₁ := by
      rw [← gammaKLBranchWalk_edgeFinset k l i j₁ hlen, mem_walkEdgeFinset_iff]; exact he₁
    have hm₂ : e ∈ gammaKLBranchEdges k l i j₂ := by
      rw [← gammaKLBranchWalk_edgeFinset k l i j₂ hlen, mem_walkEdgeFinset_iff]; exact he₂
    exact Finset.disjoint_left.mp (gammaKL_disjoint_branchEdges k l i hne) hm₁ hm₂

/-- Any two distinct branches `j₁ ≠ j₂` in block `i` of $\Gamma_{\mathbf{k}, l}$ form a cycle
of length `2 * (k (i + 1) - k i)`. -/
theorem gammaKL_isCycle_two_branches {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k) (i : ℕ)
    {j₁ j₂ : Fin l} (hne : j₁ ≠ j₂) :
    IsCycleEdgeFinset (gammaKL k l)
      (gammaKLBranchEdges k l i j₁ ∪ gammaKLBranchEdges k l i j₂) := by
  have hlen : 0 < k (i + 1) - k i := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self i))
  refine isCycleEdgeFinset_iff.mpr ⟨.cut i, Set.mem_univ _,
    (gammaKLBranchWalk k l i j₁ hlen).append (gammaKLBranchWalk k l i j₂ hlen).reverse,
    gammaKL_isCycle_walk_two_branches hk i hne, ?_⟩
  rw [walkEdgeFinset_append, walkEdgeFinset_reverse, gammaKLBranchWalk_edgeFinset,
    gammaKLBranchWalk_edgeFinset]

private lemma gammaKL_side_const (k : ℕ → ℕ) (l : ℕ) (t : ℕ) :
    let side : GammaKLVert k l → Bool := fun v ↦ match v with
      | .cut a => decide (a < t)
      | .inner a _ _ => decide (a < t)
    ∀ e x y, (gammaKL k l).IsLink e x y → x ≠ .cut t → y ≠ .cut t → side x = side y := by
  intro side e x y hlink hx hy
  rcases e with ⟨a, j, m⟩
  have hmem : ∀ z, z = gammaKLBranchVert k l a j m.1 ∨ z = gammaKLBranchVert k l a j (m.1 + 1) →
      z ≠ .cut t → side z = decide (a < t) := by
    intro z hz hzne
    rcases hz with rfl | rfl
    · cases hm : m.1 with
      | zero => simp [gammaKLBranchVert, side]
      | succ d =>
        simp only [gammaKLBranchVert]
        split_ifs <;> simp [side]
        omega
    · simp only [gammaKLBranchVert] at hzne ⊢
      split_ifs at hzne ⊢
      · simp [side]
      · simp only [side, decide_eq_decide]
        have : a + 1 ≠ t := fun hEq ↦ hzne (congrArg GammaKLVert.cut hEq)
        omega
  rw [gammaKL_isLink] at hlink
  rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hmem _ (Or.inl rfl) hx).trans (hmem _ (Or.inr rfl) hy).symm
  · exact (hmem _ (Or.inr rfl) hx).trans (hmem _ (Or.inl rfl) hy).symm

/-- Exact cycle classification for $\Gamma_{\mathbf{k}, l}$: every cycle `C` lies in a unique
block `i`, consists of the union of two distinct branches `j₁ ≠ j₂` of block `i`, and has length
`C.card = 2 * (k (i + 1) - k i)`. -/
theorem gammaKL_cycle_characterization {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k)
    {C : Finset (GammaKLEdge k l)} (hC : IsCycleEdgeFinset (gammaKL k l) C) :
    ∃ (i : ℕ) (j₁ j₂ : Fin l), j₁ ≠ j₂ ∧
      C = gammaKLBranchEdges k l i j₁ ∪ gammaKLBranchEdges k l i j₂ ∧
      C.card = 2 * (k (i + 1) - k i) := by
  classical
  have hCcard : 2 ≤ C.card := two_le_card_of_isCycleEdgeFinset hC
  obtain ⟨e₀, he₀C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  rcases e₀ with ⟨i, j₀, m₀⟩
  obtain ⟨u, _, c, hc, rfl⟩ := isCycleEdgeFinset_iff.mp hC
  have hsame_block : ∀ (a : ℕ) (j : Fin l) (m' : Fin (k (a + 1) - k a)),
      GammaKLEdge.step a j m' ∈ walkEdgeFinset c → a = i := by
    intro a j m' hmem'
    let side : ℕ → GammaKLVert k l → Bool := fun t v ↦ match v with
      | .cut b => decide (b < t)
      | .inner b _ _ => decide (b < t)
    have hlink0 := gammaKL_isLink_step k l i j₀ m₀
    have hlink' := gammaKL_isLink_step k l a j m'
    have h0_src := c.mem_support_of_isLink_of_mem_edges hlink0 (mem_walkEdgeFinset_iff.mp he₀C)
    have h0_dst := c.mem_support_of_isLink_of_mem_edges hlink0.symm (mem_walkEdgeFinset_iff.mp he₀C)
    have h'_src := c.mem_support_of_isLink_of_mem_edges hlink' (mem_walkEdgeFinset_iff.mp hmem')
    have h'_dst :=
      c.mem_support_of_isLink_of_mem_edges hlink'.symm (mem_walkEdgeFinset_iff.mp hmem')
    have hsrc_ne : ∀ (b : ℕ) (jb : Fin l) (mb : Fin (k (b + 1) - k b)) (t : ℕ), b < t →
        gammaKLBranchVert k l b jb mb.1 ≠ .cut t ∧
          side t (gammaKLBranchVert k l b jb mb.1) = true := by
      intro b jb mb t hbt
      cases hm : mb.1 with
      | zero =>
        simp only [gammaKLBranchVert, ne_eq, GammaKLVert.cut.injEq, side, decide_eq_true_eq]
        exact ⟨by omega, hbt⟩
      | succ d =>
        have hlt : d + 1 < k (b + 1) - k b := by omega
        simp [gammaKLBranchVert, hlt, side, hbt]
    have hdst_ne : ∀ (b : ℕ) (jb : Fin l) (mb : Fin (k (b + 1) - k b)) (t : ℕ), t ≤ b →
        gammaKLBranchVert k l b jb (mb.1 + 1) ≠ .cut t ∧
          side t (gammaKLBranchVert k l b jb (mb.1 + 1)) = false := by
      intro b jb mb t htb
      simp only [gammaKLBranchVert]
      split_ifs
      · refine ⟨(fun h ↦ by cases h), ?_⟩
        simp only [side, decide_eq_false_iff_not]; omega
      · refine ⟨(fun h ↦ by cases h; omega), ?_⟩
        simp only [side, decide_eq_false_iff_not]; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hne_a, hsa⟩ := hsrc_ne a j m' i hlt
      obtain ⟨hne_i, hsi⟩ := hdst_ne i j₀ m₀ i le_rfl
      have heq := cycle_no_cross_cut_vertex (gammaKL_side_const k l i) hc h'_src h0_dst hne_a hne_i
      exact Bool.false_ne_true (hsi.symm.trans (heq.symm.trans hsa))
    · obtain ⟨hne_i, hsi⟩ := hsrc_ne i j₀ m₀ a hgt
      obtain ⟨hne_a, hsa⟩ := hdst_ne a j m' a le_rfl
      have heq := cycle_no_cross_cut_vertex (gammaKL_side_const k l a) hc h0_src h'_dst hne_i hne_a
      exact Bool.false_ne_true (hsa.symm.trans (heq.symm.trans hsi))
  have hinner_pair : ∀ (j : Fin l) (m : Fin (k (i + 1) - k i - 1)) (e : GammaKLEdge k l),
      (gammaKL k l).Inc e (.inner i j m) →
      e = .step i j ⟨m.1, by omega⟩ ∨ e = .step i j ⟨m.1 + 1, by omega⟩ := by
    intro j m ⟨a, j', t⟩ hinc
    rw [gammaKL_inc] at hinc
    simp only [gammaKLSrc, gammaKLDst, eq_comm (a := GammaKLVert.inner i j m),
      gammaKL_branchVert_eq_inner_iff] at hinc
    rcases hinc with ⟨_, _, rfl, rfl, ht⟩ | ⟨_, _, rfl, rfl, ht⟩
    · exact Or.inr (by congr 1; exact Fin.ext (by dsimp; omega))
    · exact Or.inl (by congr 1; exact Fin.ext (by dsimp; omega))
  have hstep_up : ∀ (j : Fin l) (m : ℕ) (hm : m + 1 < k (i + 1) - k i),
      GammaKLEdge.step i j ⟨m, by omega⟩ ∈ walkEdgeFinset c →
      GammaKLEdge.step i j ⟨m + 1, hm⟩ ∈ walkEdgeFinset c := by
    intro j m hm hmem
    have hinc1 : (gammaKL k l).Inc (.step i j ⟨m, by omega⟩) (.inner i j ⟨m, by omega⟩) := by
      rw [gammaKL_inc]; right; exact (gammaKLBranchVert_inner k l i j hm).symm
    exact mem_cycle_of_incidence_pair hC (v := .inner i j ⟨m, by omega⟩)
      (fun e _ he ↦ hinner_pair j ⟨m, by omega⟩ e he) hinc1 hmem
  have hstep_down : ∀ (j : Fin l) (m : ℕ) (hm : m + 1 < k (i + 1) - k i),
      GammaKLEdge.step i j ⟨m + 1, hm⟩ ∈ walkEdgeFinset c →
      GammaKLEdge.step i j ⟨m, by omega⟩ ∈ walkEdgeFinset c := by
    intro j m hm hmem
    have hinc2 : (gammaKL k l).Inc (.step i j ⟨m + 1, hm⟩) (.inner i j ⟨m, by omega⟩) := by
      rw [gammaKL_inc]; left; exact (gammaKLBranchVert_inner k l i j hm).symm
    exact mem_cycle_of_incidence_pair hC (v := .inner i j ⟨m, by omega⟩)
      (fun e _ he ↦ (hinner_pair j ⟨m, by omega⟩ e he).symm) hinc2 hmem
  have hlen : 0 < k (i + 1) - k i := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self i))
  have hbranch_all : ∀ (j : Fin l) (t : Fin (k (i + 1) - k i)),
      GammaKLEdge.step i j t ∈ walkEdgeFinset c →
      ∀ s : Fin (k (i + 1) - k i), GammaKLEdge.step i j s ∈ walkEdgeFinset c := by
    intro j t ht
    have h0 : GammaKLEdge.step i j ⟨0, hlen⟩ ∈ walkEdgeFinset c := by
      suffices h : ∀ m (hm : m < k (i + 1) - k i),
          GammaKLEdge.step i j ⟨m, hm⟩ ∈ walkEdgeFinset c →
          GammaKLEdge.step i j ⟨0, hlen⟩ ∈ walkEdgeFinset c from h t.1 t.2 ht
      intro m
      induction m with
      | zero => intro _ hm; exact hm
      | succ m ih => intro hm hmem; exact ih (by omega) (hstep_down j m hm hmem)
    intro s
    suffices h : ∀ m (hm : m < k (i + 1) - k i),
        GammaKLEdge.step i j ⟨m, hm⟩ ∈ walkEdgeFinset c from h s.1 s.2
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih => intro hm; exact hstep_up j m hm (ih (by omega))
  let J : Finset (Fin l) :=
    Finset.univ.filter (fun j : Fin l ↦ GammaKLEdge.step i j ⟨0, hlen⟩ ∈ walkEdgeFinset c)
  have hJ_nonempty : J.Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hbranch_all j₀ m₀ he₀C ⟨0, hlen⟩⟩⟩
  have hcut_inc : ((walkEdgeFinset c).filter fun e ↦ (gammaKL k l).Inc e (.cut i)) =
      J.image (fun j : Fin l ↦ GammaKLEdge.step i j ⟨0, hlen⟩) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, J, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heC, hinc⟩
      rcases e with ⟨a, j, t⟩
      have ha : a = i := hsame_block a j t heC
      subst ha
      rw [gammaKL_inc] at hinc
      simp only [gammaKLSrc, gammaKLDst, eq_comm (a := GammaKLVert.cut a),
        gammaKL_branchVert_eq_cut_iff] at hinc
      have ht0 : t.1 = 0 := by omega
      have hteq : t = ⟨0, hlen⟩ := Fin.ext ht0
      subst hteq
      exact ⟨j, heC, rfl⟩
    · rintro ⟨j, hjC, rfl⟩
      exact ⟨hjC, (gammaKL_inc k l _ _).mpr (Or.inl rfl)⟩
  have hJ_card_eq :
      J.card = ((walkEdgeFinset c).filter fun e ↦ (gammaKL k l).Inc e (.cut i)).card := by
    rw [hcut_inc, Finset.card_image_of_injective]
    intro j₁ j₂ h; cases h; rfl
  have hJ_card : J.card = 2 := by
    have hpos : 0 < J.card := Finset.card_pos.mpr hJ_nonempty
    rcases cycle_edge_inc_card_eq_zero_or_two hC (.cut i) with h0 | h2 <;> omega
  obtain ⟨j₁, j₂, hne, hJeq⟩ := Finset.card_eq_two.mp hJ_card
  have hCeq : walkEdgeFinset c =
      gammaKLBranchEdges k l i j₁ ∪ gammaKLBranchEdges k l i j₂ := by
    ext e
    simp only [Finset.mem_union, mem_gammaKLBranchEdges_iff]
    constructor
    · intro heC
      rcases e with ⟨a, j, t⟩
      have ha : a = i := hsame_block a j t heC
      subst ha
      have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbranch_all j t heC ⟨0, hlen⟩⟩
      rw [hJeq, Finset.mem_insert, Finset.mem_singleton] at hjJ
      rcases hjJ with rfl | rfl
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · have hj₁ : j₁ ∈ J := by rw [hJeq]; simp
        exact hbranch_all j₁ ⟨0, hlen⟩ (Finset.mem_filter.mp hj₁).2 t
      · have hj₂ : j₂ ∈ J := by rw [hJeq]; simp
        exact hbranch_all j₂ ⟨0, hlen⟩ (Finset.mem_filter.mp hj₂).2 t
  refine ⟨i, j₁, j₂, hne, hCeq, ?_⟩
  rw [hCeq, Finset.card_union_of_disjoint (gammaKL_disjoint_branchEdges k l i hne),
    card_gammaKLBranchEdges, card_gammaKLBranchEdges]
  omega

/-- **Example 2** (Section 3, p. 6): $\Gamma_{\mathbf{k}, l}$ is a cactus graph if and only if
$l = 2$. -/
theorem gammaKL_isCactusGraph_iff {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k) (hl : 2 ≤ l) :
    IsCactusGraph (gammaKL k l) ↔ l = 2 := by
  rw [isCactusGraph_iff]
  constructor
  · rintro ⟨_, hcac⟩
    by_contra hne2
    have hl3 : 3 ≤ l := by omega
    have hlen : 0 < k 1 - k 0 := Nat.sub_pos_of_lt (hk Nat.zero_lt_one)
    let j₀ : Fin l := ⟨0, by omega⟩
    let j₁ : Fin l := ⟨1, by omega⟩
    let j₂ : Fin l := ⟨2, by omega⟩
    have hne01 : j₀ ≠ j₁ := by intro h; have := congrArg Fin.val h; simp [j₀, j₁] at this
    have hne02 : j₀ ≠ j₂ := by intro h; have := congrArg Fin.val h; simp [j₀, j₂] at this
    have hne12 : j₁ ≠ j₂ := by intro h; have := congrArg Fin.val h; simp [j₁, j₂] at this
    let c₁ := (gammaKLBranchWalk k l 0 j₀ hlen).append (gammaKLBranchWalk k l 0 j₁ hlen).reverse
    let c₂ := (gammaKLBranchWalk k l 0 j₀ hlen).append (gammaKLBranchWalk k l 0 j₂ hlen).reverse
    have hne_edges : walkEdgeFinset c₁ ≠ walkEdgeFinset c₂ := by
      intro hEq
      have hmem : GammaKLEdge.step 0 j₁ ⟨0, hlen⟩ ∈ walkEdgeFinset c₁ := by
        rw [walkEdgeFinset_append, walkEdgeFinset_reverse, gammaKLBranchWalk_edgeFinset,
          gammaKLBranchWalk_edgeFinset]
        exact Finset.mem_union_right _ (by simp)
      rw [hEq, walkEdgeFinset_append, walkEdgeFinset_reverse, gammaKLBranchWalk_edgeFinset,
        gammaKLBranchWalk_edgeFinset, Finset.mem_union, mem_gammaKLBranchEdges_iff,
        mem_gammaKLBranchEdges_iff] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
      · exact hne01 (by injection h with _ hj; exact hj.symm)
      · exact hne12 (by injection h with _ hj)
    have hsub := hcac c₁ c₂ (gammaKL_isCycle_walk_two_branches hk 0 hne01)
      (gammaKL_isCycle_walk_two_branches hk 0 hne02) hne_edges
    have h0_mem : GammaKLVert.cut 0 ∈ {w | w ∈ c₁.support} ∩ {w | w ∈ c₂.support} :=
      ⟨c₁.start_mem_support, c₂.start_mem_support⟩
    have h1_mem : GammaKLVert.cut 1 ∈ {w | w ∈ c₁.support} ∩ {w | w ∈ c₂.support} := by
      have hp0 : GammaKLVert.cut 1 ∈ (gammaKLBranchWalk k l 0 j₀ hlen).support :=
        (gammaKLBranchWalk k l 0 j₀ hlen).end_mem_support
      exact ⟨by simp [c₁, Graph.Walk.support_append, hp0],
        by simp [c₂, Graph.Walk.support_append, hp0]⟩
    have h01 : (GammaKLVert.cut 0 : GammaKLVert k l) = .cut 1 := hsub h0_mem h1_mem
    cases h01
  · rintro rfl
    refine ⟨gammaKL_connected hk le_rfl, fun u₁ u₂ c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
    obtain ⟨i₁, a₁, b₁, hab₁, hEq₁, _⟩ := gammaKL_cycle_characterization hk
      (isCycleEdgeFinset_iff.mpr ⟨u₁, Set.mem_univ _, c₁, hc₁, rfl⟩)
    obtain ⟨i₂, a₂, b₂, hab₂, hEq₂, _⟩ := gammaKL_cycle_characterization hk
      (isCycleEdgeFinset_iff.mpr ⟨u₂, Set.mem_univ _, c₂, hc₂, rfl⟩)
    have hi_ne : i₁ ≠ i₂ := by
      intro hi; subst hi; apply hne; rw [hEq₁, hEq₂]
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        first | exact absurd rfl hab₁ | exact absurd rfl hab₂ | rfl | exact Finset.union_comm _ _
    have hbv : ∀ (i : ℕ) (j : Fin 2) (t : ℕ),
        gammaKLBranchVert k 2 i j t = .cut i ∨ gammaKLBranchVert k 2 i j t = .cut (i + 1) ∨
          ∃ m, gammaKLBranchVert k 2 i j t = .inner i j m := by
      intro i j t
      cases t with
      | zero => exact Or.inl rfl
      | succ t =>
        simp only [gammaKLBranchVert]
        split_ifs
        · exact Or.inr (Or.inr ⟨_, rfl⟩)
        · exact Or.inr (Or.inl rfl)
    have hsup_block : ∀ {u : GammaKLVert k 2} {c : (gammaKL k 2).Walk u u} (hc : c.IsCycle)
        {i : ℕ} {a b : Fin 2},
        walkEdgeFinset c = gammaKLBranchEdges k 2 i a ∪ gammaKLBranchEdges k 2 i b →
        ∀ w ∈ c.support, w = .cut i ∨ w = .cut (i + 1) ∨ ∃ j m, w = .inner i j m := by
      intro u c hc i a b hEq w hw
      obtain ⟨c', hc', hedge', _⟩ := cycle_rotate c hc hw
      cases c' with
      | nil => exact absurd rfl hc'.ne_nil
      | cons e' h' r' =>
        have he' : e' ∈ walkEdgeFinset c := by
          rw [← hedge']; exact mem_walkEdgeFinset_iff.mpr (by simp)
        rw [hEq, Finset.mem_union, mem_gammaKLBranchEdges_iff, mem_gammaKLBranchEdges_iff] at he'
        have hinc := (gammaKL_inc k 2 e' w).mp h'.inc_left
        have hbv' : ∀ (j : Fin 2) (t : ℕ),
            gammaKLBranchVert k 2 i j t = .cut i ∨ gammaKLBranchVert k 2 i j t = .cut (i + 1) ∨
              ∃ j' m, gammaKLBranchVert k 2 i j t = .inner i j' m := by
          intro j t
          rcases hbv i j t with h | h | ⟨m, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨j, m, h⟩)
        rcases he' with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases hinc with rfl | rfl
        · exact hbv' a m.1
        · exact hbv' a (m.1 + 1)
        · exact hbv' b m.1
        · exact hbv' b (m.1 + 1)
    intro x hx y hy
    have hmatch : ∀ w : GammaKLVert k 2,
        (w = GammaKLVert.cut i₁ ∨ w = GammaKLVert.cut (i₁ + 1) ∨
          ∃ j m, w = GammaKLVert.inner i₁ j m) →
        (w = GammaKLVert.cut i₂ ∨ w = GammaKLVert.cut (i₂ + 1) ∨
          ∃ j m, w = GammaKLVert.inner i₂ j m) →
        (i₁ + 1 = i₂ ∧ w = GammaKLVert.cut i₂) ∨
          (i₂ + 1 = i₁ ∧ w = GammaKLVert.cut i₁) := by
      intro w h1 h2
      rcases h1 with rfl | rfl | ⟨_, _, rfl⟩ <;> rcases h2 with h | h | ⟨_, _, h⟩ <;>
        simp only [GammaKLVert.cut.injEq, GammaKLVert.inner.injEq, reduceCtorEq] at h
      · exact absurd h hi_ne
      · exact Or.inr ⟨h.symm, rfl⟩
      · exact Or.inl ⟨h, congrArg GammaKLVert.cut h⟩
      · exact absurd (by omega : i₁ = i₂) hi_ne
      · exact absurd h.1 hi_ne
    rcases hmatch x (hsup_block hc₁ hEq₁ x hx.1) (hsup_block hc₂ hEq₂ x hx.2) with
        ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      rcases hmatch y (hsup_block hc₁ hEq₁ y hy.1) (hsup_block hc₂ hEq₂ y hy.2) with
        ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
      first | rfl | omega

/-- **Example 2** (Section 3, p. 6): $\Gamma_{\mathbf{k}, l}$ is a graph with controlled cycles
for every strictly monotone sequence `k` and every `l ≥ 2`. -/
theorem gammaKL_hasControlledCycles {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k) (hl : 2 ≤ l) :
    HasControlledCycles (gammaKL k l) := by
  let w : GammaKLEdge k l → ℕ := fun e ↦ match e with | .step i _ _ => 2 * (k (i + 1) - k i)
  refine hasControlledCycles_of_cycle_max_weight (gammaKL_connected hk hl) w ?_
  intro C hC
  obtain ⟨i, j₁, j₂, _, hEq, hcard⟩ := gammaKL_cycle_characterization hk hC
  refine ⟨?_, ?_⟩
  · intro e he
    rw [hEq, Finset.mem_union, mem_gammaKLBranchEdges_iff, mem_gammaKLBranchEdges_iff] at he
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [w, hcard]
  · have hlen : 0 < k (i + 1) - k i := Nat.sub_pos_of_lt (hk (Nat.lt_succ_self i))
    exact ⟨.step i j₁ ⟨0, hlen⟩, hEq ▸ Finset.mem_union_left _ (by simp), by simp [w, hcard]⟩

/-- Link lemma for the unit-step edges of $\Gamma_{\mathrm{id}, l}$. -/
theorem gammaKL_isLink_id (l : ℕ) (m : ℕ) (j : Fin l) :
    (gammaKL id l).IsLink (.step m j ⟨0, by simp⟩) (.cut m) (.cut (m + 1)) := by
  rw [gammaKL_isLink]
  left
  simp [gammaKLSrc, gammaKLDst, gammaKLBranchVert]

/-- Simple path in $\Gamma_{\mathrm{id}, l}$ from `cut 0` to `cut m` following branch `0` at every
step (helper for Example 6). -/
def gammaKLIdZeroWalk (l : ℕ) (hl : 2 ≤ l) :
    ∀ m : ℕ, (gammaKL id l).Walk (.cut 0) (.cut m)
  | 0 => Graph.Walk.nil
  | m + 1 =>
    (gammaKLIdZeroWalk l hl m).append
      (Graph.Walk.cons (.step m ⟨0, by omega⟩ ⟨0, by simp⟩)
        (gammaKL_isLink_id l m ⟨0, by omega⟩) Graph.Walk.nil)

private lemma gammaKLIdZeroWalk_support (l : ℕ) (hl : 2 ≤ l) (m : ℕ)
    (v : GammaKLVert id l) :
    v ∈ (gammaKLIdZeroWalk l hl m).support ↔ ∃ t ≤ m, v = .cut t := by
  induction m with
  | zero => simp [gammaKLIdZeroWalk]
  | succ m ih =>
    simp only [gammaKLIdZeroWalk, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨m + 1, le_rfl, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htm : t ≤ m
      · exact Or.inl ⟨t, htm, rfl⟩
      · exact Or.inr (by congr 1; omega)

private lemma gammaKLIdZeroWalk_isPath (l : ℕ) (hl : 2 ≤ l) (m : ℕ) :
    (gammaKLIdZeroWalk l hl m).IsPath := by
  induction m with
  | zero => simp [gammaKLIdZeroWalk]
  | succ m ih =>
    rw [Graph.Walk.isPath_def]
    simp only [gammaKLIdZeroWalk, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.nodup_append, List.nodup_singleton,
      List.mem_singleton, true_and]
    refine ⟨(Graph.Walk.isPath_def _).mp ih, ?_⟩
    intro v hv w hw hEq
    subst hw hEq
    obtain ⟨t, ht, hvt⟩ := (gammaKLIdZeroWalk_support l hl m _).mp hv
    cases hvt
    omega

private lemma gammaKLIdZeroWalk_mem_edges (l : ℕ) (hl : 2 ≤ l) (m i : ℕ) (hi : i < m) :
    GammaKLEdge.step i ⟨0, by omega⟩ ⟨0, by simp⟩ ∈ (gammaKLIdZeroWalk l hl m).edges := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [gammaKLIdZeroWalk, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.mem_append, List.mem_singleton]
    by_cases him : i < m
    · exact Or.inl (ih him)
    · have hEq : i = m := by omega
      subst hEq
      exact Or.inr rfl

/-- Helper for Example 6 (Section 5, p. 11): in $\Gamma_{\mathrm{id}, l}$ ($k_i = i$, $l \ge 2$),
for every $m \in \mathbb{N}$ there is a simple path from `cut 0` to `cut m` intersecting at least
$m$ cycles of length $\le 2$ (in fact, of length $2$). -/
theorem gammaKL_exists_path_intersecting_many_cycles {l : ℕ} (hl : 2 ≤ l) (m : ℕ) :
    ∃ γ : EndpointSimplePath (gammaKL id l) (.cut 0) (.cut m),
      {C : Finset (GammaKLEdge id l) |
        IsCycleEdgeFinset (gammaKL id l) C ∧ C.card ≤ 2 ∧
        PathIntersectsCycle γ.edgeFinset C}.Finite ∧
      m ≤ {C : Finset (GammaKLEdge id l) |
        IsCycleEdgeFinset (gammaKL id l) C ∧ C.card ≤ 2 ∧
        PathIntersectsCycle γ.edgeFinset C}.ncard := by
  let γ : EndpointSimplePath (gammaKL id l) (.cut 0) (.cut m) :=
    ⟨gammaKLIdZeroWalk l hl m, gammaKLIdZeroWalk_isPath l hl m⟩
  let S : Set (Finset (GammaKLEdge id l)) :=
    {C | IsCycleEdgeFinset (gammaKL id l) C ∧ C.card ≤ 2 ∧ PathIntersectsCycle γ.edgeFinset C}
  have hSfin : S.Finite := by
    let blockOf : GammaKLEdge id l → ℕ := fun e ↦ match e with | .step i _ _ => i
    let B : Finset ℕ := γ.edgeFinset.image blockOf
    let allCycs : Finset (Finset (GammaKLEdge id l)) :=
      (B ×ˢ ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l)))).image
        (fun t ↦ gammaKLBranchEdges id l t.1 t.2.1 ∪ gammaKLBranchEdges id l t.1 t.2.2)
    refine (Finset.finite_toSet allCycs).subset ?_
    rintro C ⟨hC, _, hne⟩
    obtain ⟨i, j₁, j₂, _, hEq, _⟩ := gammaKL_cycle_characterization strictMono_id hC
    obtain ⟨e, he⟩ := pathIntersectsCycle_iff.mp hne
    obtain ⟨heγ, heC⟩ := Finset.mem_inter.mp he
    rw [hEq, Finset.mem_union, mem_gammaKLBranchEdges_iff, mem_gammaKLBranchEdges_iff] at heC
    have hiB : i ∈ B := by
      rcases heC with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Finset.mem_image.mpr ⟨_, heγ, rfl⟩
    rw [Finset.mem_coe, hEq]
    exact Finset.mem_image.mpr ⟨(i, (j₁, j₂)),
      Finset.mem_product.mpr ⟨hiB, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
      rfl⟩
  let f : ℕ → Finset (GammaKLEdge id l) := fun i ↦
    gammaKLBranchEdges id l i ⟨0, by omega⟩ ∪ gammaKLBranchEdges id l i ⟨1, by omega⟩
  have hfinj : Function.Injective f := by
    intro i₁ i₂ hEq
    have hmem : GammaKLEdge.step i₁ ⟨0, by omega⟩ ⟨0, by simp⟩ ∈ f i₁ :=
      Finset.mem_union_left _ (by simp)
    rw [hEq, Finset.mem_union, mem_gammaKLBranchEdges_iff, mem_gammaKLBranchEdges_iff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; rfl
  have hfsub : ((Finset.range m).image f : Set (Finset (GammaKLEdge id l))) ⊆ S := by
    intro C hC
    rw [Finset.mem_coe, Finset.mem_image] at hC
    obtain ⟨i, hi, rfl⟩ := hC
    rw [Finset.mem_range] at hi
    have hne01 : (⟨0, by omega⟩ : Fin l) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    refine ⟨gammaKL_isCycle_two_branches strictMono_id i hne01, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (gammaKL_disjoint_branchEdges id l i hne01),
        card_gammaKLBranchEdges, card_gammaKLBranchEdges]
      simp
    · rw [pathIntersectsCycle_iff]
      refine ⟨.step i ⟨0, by omega⟩ ⟨0, by simp⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (EndpointSimplePath.mem_edgeFinset_iff γ _).mpr
          (gammaKLIdZeroWalk_mem_edges l hl m i hi)
      · exact Finset.mem_union_left _ (by simp)
  refine ⟨γ, hSfin, ?_⟩
  calc
    m = (Finset.range m).card := (Finset.card_range m).symm
    _ = ((Finset.range m).image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ = (((Finset.range m).image f : Set (Finset (GammaKLEdge id l)))).ncard :=
      (Set.ncard_coe_finset _).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hfsub hSfin

/-- Helper for Example 6 (Section 5, p. 11): when $k_{i+1} - k_i \to \infty$ (for instance
$k_i = i^2$), $\Gamma_{\mathbf{k}, l}$ has only finitely many cycles of length $\le n$ in the
entire graph. -/
theorem gammaKL_cycles_le_finite {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k)
    (htend : Filter.Tendsto (fun i ↦ k (i + 1) - k i) Filter.atTop Filter.atTop) (n : ℕ) :
    {C : Finset (GammaKLEdge k l) | IsCycleEdgeFinset (gammaKL k l) C ∧ C.card ≤ n}.Finite := by
  have hev := (Filter.tendsto_atTop.mp htend) (n + 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let allCycs : Finset (Finset (GammaKLEdge k l)) :=
    ((Finset.range N) ×ˢ ((Finset.univ : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin l)))).image
      (fun t ↦ gammaKLBranchEdges k l t.1 t.2.1 ∪ gammaKLBranchEdges k l t.1 t.2.2)
  refine (Finset.finite_toSet allCycs).subset ?_
  rintro C ⟨hC, hle⟩
  obtain ⟨i, j₁, j₂, _, hEq, hcard⟩ := gammaKL_cycle_characterization hk hC
  have hiN : i < N := by
    by_contra hge; push Not at hge; have := hN i hge; omega
  rw [Finset.mem_coe, hEq]
  exact Finset.mem_image.mpr ⟨(i, (j₁, j₂)),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hiN,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
    rfl⟩

/-- Uniform cycle-intersection bound for $\Gamma_{\mathbf{k}, l}$ when
$k_{i+1} - k_i \to \infty$ (helper for Example 6). -/
theorem gammaKL_cycles_le_bound {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k)
    (htend : Filter.Tendsto (fun i ↦ k (i + 1) - k i) Filter.atTop Filter.atTop) (n : ℕ) :
    ∃ m : ℕ, ∀ (v : (gammaKL k l).vertexSet)
      (γ : EndpointSimplePath (gammaKL k l) (.cut 0) v.1),
      {C : Finset (GammaKLEdge k l) |
        IsCycleEdgeFinset (gammaKL k l) C ∧ C.card ≤ n ∧
        PathIntersectsCycle γ.edgeFinset C}.Finite ∧
      {C : Finset (GammaKLEdge k l) |
        IsCycleEdgeFinset (gammaKL k l) C ∧ C.card ≤ n ∧
        PathIntersectsCycle γ.edgeFinset C}.ncard ≤ m := by
  have hfin := gammaKL_cycles_le_finite (l := l) hk htend n
  refine ⟨{C : Finset (GammaKLEdge k l) |
    IsCycleEdgeFinset (gammaKL k l) C ∧ C.card ≤ n}.ncard, fun v γ ↦ ?_⟩
  have hsub : {C : Finset (GammaKLEdge k l) |
      IsCycleEdgeFinset (gammaKL k l) C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C} ⊆
      {C : Finset (GammaKLEdge k l) | IsCycleEdgeFinset (gammaKL k l) C ∧ C.card ≤ n} :=
    fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ⟨hfin.subset hsub, Set.ncard_le_ncard hsub hfin⟩

end Example2GammaKL

end Papers.arxiv_2511_15855
