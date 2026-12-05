module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Bhanja, Asaf Petruschka,
   "Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity", arXiv:2506.23215,
   https://arxiv.org/abs/2506.23215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2506_23215.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forest Degree Bounds, Pruned Steiner Forests, and Edge-by-Path Replacement

This module provides completely unconditional graph-theoretic foundations under standard Lean
axioms used by both the Duan–Pettie Steiner forest decomposition (`DuanPettieDecomp.lean`) and
the Appendix A warm-up labeling scheme (`WarmUp.lean`).

## Main results

- `tree_high_degree_count_mul_le` and `tree_high_degree_count_le`: Appendix A Fact
  (`main.tex:703-706`), showing every tree on at least 2 vertices with `ℓ` leaves has at most
  `(ℓ - 2) / (r - 2)` vertices of degree at least `r ≥ 3`.
- `pruned_forest_high_degree_bounds`: Property 3 of `thm:Decomp` (`main.tex:471`) for any pruned
  Steiner forest.
- `exists_pruned_steinerForest_le` and `exists_pruned_steinerForest`: every Steiner forest can be
  pruned so all degree-1 vertices lie in `U`, and every finite graph admits a pruned Steiner forest.
- `exists_bridge_path` and `acyclic_replace_edge_by_path`: bridge-path extraction and acyclicity-
  and degree-preserving edge-by-path replacement in forests.
-/

public section

namespace Papers.arxiv_2506_23215

open SimpleGraph

section DegreeBounds

variable {V : Type*}

/-- Fundamental degree-sum identity for any finite acyclic graph (forest):
`∑ v, T.degree v + 2 * |Comp(T)| = 2 * |V|`. -/
theorem sum_degrees_add_two_mul_card_cc [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsAcyclic) :
    (∑ v : V, T.degree v) + 2 * Nat.card T.ConnectedComponent = 2 * Fintype.card V := by
  classical
  have hdeg : ∑ v : V, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hcc : T.edgeSet.ncard + Nat.card T.ConnectedComponent = Nat.card V :=
    hT.ncard_edgeSet_add_card_connectedComponent
  have hedge : T.edgeSet.ncard = T.edgeFinset.card := by
    rw [← Set.ncard_coe_finset T.edgeFinset, coe_edgeFinset]
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  omega

/-- Appendix Fact (`main.tex:703-706`, integer form): for `r ≥ 3`, any tree `T` on at least 2
vertices with `ℓ` leaves has `(r - 2) * q + 2 ≤ ℓ`, where `q` is the number of vertices of
degree at least `r`. -/
theorem tree_high_degree_count_mul_le [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {r : ℕ} (hr : 3 ≤ r) :
    (r - 2) * (Finset.univ.filter fun v ↦ r ≤ T.degree v).card + 2 ≤
      (Finset.univ.filter fun v ↦ T.degree v = 1).card := by
  classical
  have hpos : ∀ v : V, 1 ≤ T.degree v := by
    intro v
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact (hvw rfl).elim
    | @cons _ b _ hadj _ =>
      exact Finset.card_pos.mpr ⟨b, (T.mem_neighborFinset v b).mpr hadj⟩
  have hsum_eq : ∑ v : V, T.degree v + 2 = 2 * Fintype.card V := by
    have hdeg := T.sum_degrees_eq_twice_card_edges
    have hedge := hT.card_edgeFinset
    omega
  set L := Finset.univ.filter fun v ↦ T.degree v = 1
  set Q := Finset.univ.filter fun v ↦ r ≤ T.degree v
  set M := Finset.univ.filter fun v ↦ 2 ≤ T.degree v ∧ T.degree v < r
  have hLM : Disjoint L M := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hLQ : Disjoint L Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hMQ : Disjoint M Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : L ∪ M ∪ Q = Finset.univ := by
    ext v
    simp only [L, M, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hv := hpos v
    omega
  have hcard_split : Fintype.card V = L.card + M.card + Q.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hLQ, hMQ⟩), Finset.card_union_of_disjoint hLM]
  have hsum_split : ∑ v : V, T.degree v =
      (∑ v ∈ L, T.degree v) + (∑ v ∈ M, T.degree v) + (∑ v ∈ Q, T.degree v) := by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hLQ, hMQ⟩),
      Finset.sum_union hLM]
  have hL : ∑ v ∈ L, T.degree v = L.card := by
    calc ∑ v ∈ L, T.degree v = ∑ _ ∈ L, 1 := Finset.sum_congr rfl fun v hv ↦
            (Finset.mem_filter.mp hv).2
      _ = L.card := by simp
  have hM : 2 * M.card ≤ ∑ v ∈ M, T.degree v := by
    calc 2 * M.card = ∑ _ ∈ M, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ M, T.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2.1
  have hQ : r * Q.card ≤ ∑ v ∈ Q, T.degree v := by
    calc r * Q.card = ∑ _ ∈ Q, r := by simp [mul_comm]
      _ ≤ ∑ v ∈ Q, T.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hQ' : (r - 2) * Q.card + 2 * Q.card = r * Q.card := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- Appendix Fact (`main.tex:703-706`, real-valued form): for `r ≥ 3`, any tree `T` on at least 2
vertices with `ℓ` leaves has at most `(ℓ - 2) / (r - 2)` vertices of degree at least `r`. -/
theorem tree_high_degree_count_le [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {r : ℕ} (hr : 3 ≤ r) :
    ((Finset.univ.filter fun v ↦ r ≤ T.degree v).card : ℝ) ≤
      (((Finset.univ.filter fun v ↦ T.degree v = 1).card : ℝ) - 2) / ((r : ℝ) - 2) := by
  have hnat := tree_high_degree_count_mul_le T hT hcard hr
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [le_div_iff₀ hr2]
  have hcast : (((r - 2) * (Finset.univ.filter fun v ↦ r ≤ T.degree v).card + 2 : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun v ↦ T.degree v = 1).card : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [Nat.cast_sub (by omega : 2 ≤ r)] at hcast
  push_cast at hcast
  linarith

/-- High-degree cardinality bounds for any pruned acyclic forest (`thm:Decomp` Property 3,
`main.tex:471`): if every leaf of `T` lies in `U`, `r ≥ 3`, `U` is nonempty, and every `b ∈ B`
has `T.degree b ≥ r`, then `(r - 2) * |B| < |U|` and `(r - 1) * |B ∩ U| < |U|`. -/
theorem pruned_forest_high_degree_bounds [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (U B : Finset V) {r : ℕ} (hr : 3 ≤ r)
    (hleaves : ∀ v, T.degree v = 1 → v ∈ U)
    (hB : ∀ b ∈ B, r ≤ T.degree b)
    (hU : U.Nonempty) :
    (r - 2) * B.card < U.card ∧ (r - 1) * (B ∩ U).card < U.card := by
  classical
  by_cases hBempty : B = ∅
  · subst hBempty
    simp [Finset.card_pos.mpr hU]
  have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBempty
  set I₀ := Finset.univ.filter fun v ↦ T.degree v = 0
  set L := Finset.univ.filter fun v ↦ T.degree v = 1
  set V₂ := Finset.univ.filter fun v ↦ 2 ≤ T.degree v
  have hIL : Disjoint I₀ L := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hIV : Disjoint I₀ V₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hLV : Disjoint L V₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : I₀ ∪ L ∪ V₂ = Finset.univ := by
    ext v
    simp only [I₀, L, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hcard_split : Fintype.card V = I₀.card + L.card + V₂.card := by
    rw [← Finset.card_univ, ← hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hIV, hLV⟩),
      Finset.card_union_of_disjoint hIL]
  have hsum_split : ∑ v : V, T.degree v =
      (∑ v ∈ I₀, T.degree v) + (∑ v ∈ L, T.degree v) + (∑ v ∈ V₂, T.degree v) := by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hIV, hLV⟩),
      Finset.sum_union hIL]
  have hI₀_sum : ∑ v ∈ I₀, T.degree v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hL_sum : ∑ v ∈ L, T.degree v = L.card := by
    calc ∑ v ∈ L, T.degree v = ∑ _ ∈ L, 1 := Finset.sum_congr rfl fun v hv ↦
            (Finset.mem_filter.mp hv).2
      _ = L.card := by simp
  have hBV₂ : B ⊆ V₂ := fun b hb ↦ by
    simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hB b hb
    omega
  have hV₂_sum : 2 * V₂.card + (r - 2) * B.card ≤ ∑ v ∈ V₂, T.degree v := by
    rw [← Finset.sum_sdiff hBV₂]
    have h1 : r * B.card ≤ ∑ v ∈ B, T.degree v := by
      calc r * B.card = ∑ _ ∈ B, r := by simp [mul_comm]
        _ ≤ ∑ v ∈ B, T.degree v := Finset.sum_le_sum hB
    have h2 : 2 * (V₂ \ B).card ≤ ∑ v ∈ V₂ \ B, T.degree v := by
      calc 2 * (V₂ \ B).card = ∑ _ ∈ V₂ \ B, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V₂ \ B, T.degree v := Finset.sum_le_sum fun v hv ↦
            (Finset.mem_filter.mp (Finset.sdiff_subset hv)).2
    have hcard_sdiff : (V₂ \ B).card + B.card = V₂.card := Finset.card_sdiff_add_card_eq_card hBV₂
    have hrB : (r - 2) * B.card + 2 * B.card = r * B.card := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hiso_eq : ∀ {u w : V}, T.degree u = 0 → T.Reachable u w → u = w := by
    intro u w hu ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ b _ hadj _ =>
      have : 0 < T.degree u := Finset.card_pos.mpr ⟨b, (T.mem_neighborFinset u b).mpr hadj⟩
      omega
  obtain ⟨b₀, hb₀⟩ := hBne
  have hcc_ge : I₀.card + 1 ≤ Nat.card T.ConnectedComponent := by
    have : Fintype T.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hinj : Set.InjOn T.connectedComponentMk (I₀ : Set V) := by
      intro x hx y hy hxy
      have hr' : T.Reachable x y := ConnectedComponent.exact hxy
      exact hiso_eq (Finset.mem_filter.mp hx).2 hr'
    have hnotmem : T.connectedComponentMk b₀ ∉ I₀.image T.connectedComponentMk := by
      intro hm
      obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hm
      have hr' : T.Reachable x b₀ := ConnectedComponent.exact hxb
      have heq := hiso_eq (Finset.mem_filter.mp hx).2 hr'
      subst heq
      have := hB x hb₀
      have := (Finset.mem_filter.mp hx).2
      omega
    have hcard_ins : (insert (T.connectedComponentMk b₀)
        (I₀.image T.connectedComponentMk)).card = I₀.card + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj]
    rw [← hcard_ins]
    exact Finset.card_le_univ _
  have hdeg_id := sum_degrees_add_two_mul_card_cc T hT
  have hcore : (r - 2) * B.card + 2 ≤ L.card := by omega
  have hLU : L ⊆ U := fun v hv ↦ hleaves v (Finset.mem_filter.mp hv).2
  have hdisj : Disjoint L (B ∩ U) := by
    rw [Finset.disjoint_left]
    intro v hvL hvBU
    have h1 := (Finset.mem_filter.mp hvL).2
    have h2 := hB v (Finset.mem_inter.mp hvBU).1
    omega
  have hsubU : L ∪ (B ∩ U) ⊆ U := Finset.union_subset hLU Finset.inter_subset_right
  have hLU_card : L.card + (B ∩ U).card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsubU
  have hBU_le_B : (B ∩ U).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
  refine ⟨by omega, ?_⟩
  have hmul : (r - 2) * (B ∩ U).card ≤ (r - 2) * B.card := Nat.mul_le_mul_left (r - 2) hBU_le_B
  have hstep : (r - 1) * (B ∩ U).card = (r - 2) * (B ∩ U).card + (B ∩ U).card := by
    have : r - 1 = (r - 2) + 1 := by omega
    rw [this, add_mul, one_mul]
  omega

end DegreeBounds

/-! ### Pruned Steiner Forests and Tree-Path Operations -/

section PrunedForest

variable {V : Type*}

/-- A pruned Steiner forest for `U` in `G` is a Steiner forest whose degree-1 vertices are all
terminals in `U`. -/
def IsPrunedSteinerForest [Fintype V] (G : SimpleGraph V) (U : Finset V) (T : SimpleGraph V)
    [DecidableRel T.Adj] : Prop :=
  IsSteinerForest G U T ∧ ∀ v, T.degree v = 1 → v ∈ U

/-- Semantic characterization of `IsPrunedSteinerForest`. -/
theorem isPrunedSteinerForest_iff [Fintype V] {G T : SimpleGraph V} [DecidableRel T.Adj]
    {U : Finset V} :
    IsPrunedSteinerForest G U T ↔ IsSteinerForest G U T ∧ ∀ v, T.degree v = 1 → v ∈ U := by
  rfl

/-- Vertices active in a Steiner forest `T`: terminals together with all vertices of positive
degree in `T`. -/
def activeVerts [Fintype V] [DecidableEq V] (U : Finset V) (T : SimpleGraph V)
    [DecidableRel T.Adj] : Finset V :=
  U ∪ Finset.univ.filter fun v ↦ 0 < T.degree v

/-- Membership characterization for `activeVerts`. -/
theorem mem_activeVerts_iff [Fintype V] [DecidableEq V] {U : Finset V} {T : SimpleGraph V}
    [DecidableRel T.Adj] {v : V} :
    v ∈ activeVerts U T ↔ v ∈ U ∨ 0 < T.degree v := by
  simp [activeVerts]

/-- An internal vertex of a simple path in `T` has degree at least 2. -/
theorem two_le_degree_of_mem_path_internal [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {u v x : V} {p : T.Walk u v} (hp : p.IsPath) (hx : x ∈ p.support)
    (hxu : x ≠ u) (hxv : x ≠ v) : 2 ≤ T.degree x := by
  classical
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | @cons a b c hadj q ih =>
    rw [Walk.cons_isPath_iff] at hp
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact (hxu rfl).elim
    · by_cases hxb : x = b
      · subst hxb
        cases q with
        | nil => exact (hxv rfl).elim
        | @cons _ d _ hadj2 r =>
          have had : a ≠ d := by
            intro h
            subst h
            exact hp.2 (by simp)
          have hsub : ({a, d} : Finset V) ⊆ T.neighborFinset x := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [T.mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact hadj.symm
            · exact hadj2
          have hcard : ({a, d} : Finset V).card = 2 := Finset.card_pair had
          calc 2 = ({a, d} : Finset V).card := hcard.symm
            _ ≤ (T.neighborFinset x).card := Finset.card_le_card hsub
      · exact ih hp.1 hxq hxb hxv

/-- Every Steiner forest contains a pruned Steiner forest as a subgraph. -/
theorem exists_pruned_steinerForest_le [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (T : SimpleGraph V) (hT : IsSteinerForest G U T) :
    ∃ (T' : SimpleGraph V) (_ : DecidableRel T'.Adj),
      T' ≤ T ∧ IsPrunedSteinerForest G U T' := by
  classical
  have hmain : ∀ m : ℕ, ∀ (T : SimpleGraph V) [DecidableRel T.Adj],
      T.edgeFinset.card ≤ m → IsSteinerForest G U T →
      ∃ (T' : SimpleGraph V) (_ : DecidableRel T'.Adj),
        T' ≤ T ∧ IsPrunedSteinerForest G U T' := by
    intro m
    induction m with
    | zero =>
      intro T _ hcard hT
      refine ⟨T, inferInstance, le_rfl, hT, fun v hv ↦ ?_⟩
      have h0 : T.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero hcard
      have hsum : ∑ w : V, T.degree w = 0 := by
        rw [T.sum_degrees_eq_twice_card_edges, h0]
      have hdv : T.degree v = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
      omega
    | succ m ih =>
      intro T _ hcard hT
      by_cases hall : ∀ v, T.degree v = 1 → v ∈ U
      · exact ⟨T, inferInstance, le_rfl, hT, hall⟩
      · push Not at hall
        obtain ⟨v, hvdeg, hvU⟩ := hall
        have hpos : (T.neighborFinset v).Nonempty :=
          Finset.card_pos.mp (by rw [← SimpleGraph.degree]; omega)
        obtain ⟨w, hw⟩ := hpos
        have hvw : T.Adj v w := (T.mem_neighborFinset v w).mp hw
        let T₁ : SimpleGraph V := T.deleteEdges {s(v, w)}
        have hT₁le : T₁ ≤ T := deleteEdges_le {s(v, w)}
        have hmem_e : s(v, w) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hvw
        have hT₁_lt : T₁.edgeFinset.card < T.edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨s(v, w), hmem_e, ?_⟩
            simp [T₁]
          · intro e he
            exact T.mem_edgeFinset.mpr (edgeSet_mono hT₁le (T₁.mem_edgeFinset.mp he))
        obtain ⟨hTG, hTacyc, hTreach⟩ := isSteinerForest_iff.mp hT
        have hT₁_sf : IsSteinerForest G U T₁ := by
          rw [isSteinerForest_iff]
          refine ⟨hT₁le.trans hTG, hTacyc.anti hT₁le, fun u₁ hu₁ u₂ hu₂ hr ↦ ?_⟩
          obtain ⟨p, hp⟩ := (hTreach u₁ hu₁ u₂ hu₂ hr).exists_isPath
          have hv_not_mem : v ∉ p.support := by
            intro hvp
            have hvu₁ : v ≠ u₁ := fun h ↦ hvU (h ▸ hu₁)
            have hvu₂ : v ≠ u₂ := fun h ↦ hvU (h ▸ hu₂)
            have h2 := two_le_degree_of_mem_path_internal hp hvp hvu₁ hvu₂
            omega
          have hpe : ∀ e ∈ p.edges, e ∉ ({s(v, w)} : Set (Sym2 V)) := by
            intro e he hes
            rw [Set.mem_singleton_iff] at hes
            subst hes
            exact hv_not_mem (Walk.fst_mem_support_of_mem_edges p he)
          exact ⟨p.transfer T₁ (fun e he ↦ by
            rw [edgeSet_deleteEdges]
            exact ⟨p.edges_subset_edgeSet he, hpe e he⟩)⟩
        obtain ⟨T', inst', hle', hpr'⟩ := ih T₁ (by omega) hT₁_sf
        exact ⟨T', inst', hle'.trans hT₁le, hpr'⟩
  exact hmain T.edgeFinset.card T le_rfl hT

/-- Every finite graph admits a pruned Steiner forest for any terminal set `U`. -/
theorem exists_pruned_steinerForest [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), IsPrunedSteinerForest G U T := by
  classical
  obtain ⟨F, hFG, hFacyc, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hsf : IsSteinerForest G U F :=
    isSteinerForest_iff.mpr ⟨hFG, hFacyc, fun u₁ _ u₂ _ hr ↦ by rw [hFreach]; exact hr⟩
  obtain ⟨T, instT, _, hpr⟩ := exists_pruned_steinerForest_le G U F hsf
  exact ⟨T, instT, hpr⟩

/-- Every vertex in `activeVerts U T` of a pruned Steiner forest is `T`-reachable from some
terminal in `U`. -/
theorem exists_terminal_reachable_of_mem_activeVerts [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel T.Adj] {U : Finset V} (hT : IsPrunedSteinerForest G U T)
    {v : V} (hv : v ∈ activeVerts U T) :
    ∃ u ∈ U, T.Reachable v u := by
  classical
  obtain ⟨hT_sf, hTleaves⟩ := isPrunedSteinerForest_iff.mp hT
  obtain ⟨_, hTacyc, _⟩ := isSteinerForest_iff.mp hT_sf
  simp only [activeVerts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with hvU | hvdeg
  · exact ⟨v, hvU, Reachable.refl v⟩
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp hvdeg
    have hvw : T.Adj v w := (T.mem_neighborFinset v w).mp hw
    let c := T.connectedComponentMk v
    have htree : c.toSimpleGraph.IsTree := hTacyc.isTree_connectedComponent c
    have hv_in : v ∈ c.supp := rfl
    have hw_in : w ∈ c.supp := ConnectedComponent.sound hvw.symm.reachable
    have hnt : Nontrivial c.supp := ⟨⟨⟨v, hv_in⟩, ⟨w, hw_in⟩, fun h ↦
      T.ne_of_adj hvw (congrArg Subtype.val h)⟩⟩
    obtain ⟨⟨ℓ, hℓc⟩, hℓdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
    have hdeg_eq : T.degree ℓ = c.toSimpleGraph.degree ⟨ℓ, hℓc⟩ := by
      have hcard : (T.neighborFinset ℓ).card =
          (c.toSimpleGraph.neighborFinset ⟨ℓ, hℓc⟩).card := by
        apply Finset.card_bij (fun z hz ↦ ⟨z, by
          have hadj : T.Adj ℓ z := (T.mem_neighborFinset ℓ z).mp hz
          exact ConnectedComponent.sound (hadj.symm.reachable.trans
            (ConnectedComponent.exact hℓc))⟩)
        · intro z hz
          rw [SimpleGraph.mem_neighborFinset]
          exact (T.mem_neighborFinset ℓ z).mp hz
        · intro _ _ _ _ h
          exact congrArg Subtype.val h
        · intro ⟨z, hz⟩ hzn
          refine ⟨z, (T.mem_neighborFinset ℓ z).mpr ?_, rfl⟩
          exact (c.toSimpleGraph.mem_neighborFinset ⟨ℓ, hℓc⟩ ⟨z, hz⟩).mp hzn
      exact hcard
    have hℓU : ℓ ∈ U := hTleaves ℓ (hdeg_eq.trans hℓdeg)
    exact ⟨ℓ, hℓU, (ConnectedComponent.exact hℓc).symm⟩

/-- Any two vertices in `activeVerts U T` that are `G`-reachable are already `T`-reachable. -/
theorem reachable_of_mem_activeVerts [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {U : Finset V} (hT : IsPrunedSteinerForest G U T) {x y : V}
    (hx : x ∈ activeVerts U T) (hy : y ∈ activeVerts U T) (hr : G.Reachable x y) :
    T.Reachable x y := by
  obtain ⟨hTG, _, hTreach⟩ := isSteinerForest_iff.mp (isPrunedSteinerForest_iff.mp hT).1
  obtain ⟨ux, huxU, hrx⟩ := exists_terminal_reachable_of_mem_activeVerts hT hx
  obtain ⟨uy, huyU, hry⟩ := exists_terminal_reachable_of_mem_activeVerts hT hy
  have hGu : G.Reachable ux uy :=
    ((hrx.symm.mono hTG).trans hr).trans (hry.mono hTG)
  exact hrx.trans ((hTreach ux huxU uy huyU hGu).trans hry.symm)

/-- Noncomputable choice of the unique simple path between `x` and `y` in an acyclic graph `T`. -/
noncomputable def acyclicPath {T : SimpleGraph V} (_hT : T.IsAcyclic) {x y : V}
    (hr : T.Reachable x y) : T.Walk x y :=
  Classical.choose hr.exists_isPath

/-- `acyclicPath` is a simple path. -/
theorem acyclicPath_isPath {T : SimpleGraph V} (hT : T.IsAcyclic) {x y : V}
    (hr : T.Reachable x y) : (acyclicPath hT hr).IsPath :=
  Classical.choose_spec hr.exists_isPath

/-- Uniqueness of simple paths in an acyclic graph: any path equals `acyclicPath`. -/
theorem acyclicPath_eq {T : SimpleGraph V} (hT : T.IsAcyclic) {x y : V}
    (hr : T.Reachable x y) {p : T.Walk x y} (hp : p.IsPath) :
    p = acyclicPath hT hr := by
  have hsub : Subsingleton (T.Path x y) := hT.subsingleton_path x y
  have h : (⟨p, hp⟩ : T.Path x y) = ⟨acyclicPath hT hr, acyclicPath_isPath hT hr⟩ :=
    Subsingleton.elim _ _
  exact congrArg Subtype.val h

/-- In an acyclic graph `T`, `x` and `y` are reachable avoiding `B` iff the unique path between
them avoids `B`. -/
theorem reachableAvoid_iff_acyclicPath {T : SimpleGraph V} (hT : T.IsAcyclic)
    {B : Finset V} {x y : V} (hr : T.Reachable x y) :
    ReachableAvoid T B x y ↔ ∀ z ∈ (acyclicPath hT hr).support, z ∉ B := by
  constructor
  · intro h z hz
    obtain ⟨p, hp, hpB⟩ := h.exists_isPath
    rw [← acyclicPath_eq hT hr hp] at hz
    exact hpB z hz
  · intro h
    exact reachableAvoid_iff.mpr ⟨acyclicPath hT hr, h⟩

/-- In an acyclic graph, if `w` lies strictly inside the unique path from `x` to `y`, then `w`
separates `x` and `y` and every pair `(a, c)` in their respective components of `T - {w}` has
`w` strictly on its unique `T`-path. -/
theorem mem_acyclicPath_of_split {T : SimpleGraph V} (hT : T.IsAcyclic)
    {w x y a c : V} (hxy : T.Reachable x y) (hw : w ∈ (acyclicPath hT hxy).support)
    (hxa : ReachableAvoid T {w} x a) (hyc : ReachableAvoid T {w} y c) :
    ∃ hac : T.Reachable a c, w ∈ (acyclicPath hT hac).support ∧ w ≠ a ∧ w ≠ c := by
  have hac : T.Reachable a c :=
    (hxa.symm.reachable.trans hxy).trans hyc.reachable
  have hwa : w ≠ a := fun h ↦ hxa.not_mem_right (by simp [h])
  have hwc : w ≠ c := fun h ↦ hyc.not_mem_right (by simp [h])
  refine ⟨hac, ?_, hwa, hwc⟩
  by_contra hnot
  have hrac : ReachableAvoid T {w} a c := by
    rw [reachableAvoid_iff_acyclicPath hT hac]
    intro z hz hzw
    rw [Finset.mem_singleton] at hzw
    exact hnot (hzw ▸ hz)
  have hrxy : ReachableAvoid T {w} x y := (hxa.trans hrac).trans hyc.symm
  rw [reachableAvoid_iff_acyclicPath hT hxy] at hrxy
  exact hrxy w hw (Finset.mem_singleton_self w)

/-- Internal vertices of a walk `Q` (support excluding its endpoints). -/
def pathInternal [DecidableEq V] {G : SimpleGraph V} {x y : V} (Q : G.Walk x y) : Finset V :=
  Q.support.toFinset.filter fun z ↦ z ≠ x ∧ z ≠ y

/-- Membership characterization for `pathInternal`. -/
theorem mem_pathInternal_iff [DecidableEq V] {G : SimpleGraph V} {x y z : V} (Q : G.Walk x y) :
    z ∈ pathInternal Q ↔ z ∈ Q.support ∧ z ≠ x ∧ z ≠ y := by
  simp [pathInternal]

/-- Any walk `p` in `G - B` between vertices `u₁, u₂ ∈ A` that are not reachable in `T - B`
contains a simple subpath `Q` whose endpoints lie in `A \ B` in different components of `T - B`
and whose internal vertices all lie outside `A ∪ B`. -/
theorem exists_bridge_path {G T : SimpleGraph V}
    {A B : Finset V} {u₁ u₂ : V} (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A)
    (hG : ReachableAvoid G B u₁ u₂) (hT : ¬ ReachableAvoid T B u₁ u₂) :
    ∃ (x y : V) (Q : G.Walk x y),
      x ∈ A ∧ y ∈ A ∧ Q.IsPath ∧ (∀ z ∈ Q.support, z ∉ B) ∧
      (∀ z ∈ Q.support, z ≠ x → z ≠ y → z ∉ A) ∧ ¬ ReachableAvoid T B x y := by
  classical
  have hmain : ∀ m : ℕ, ∀ {u₁ u₂ : V} (p : G.Walk u₁ u₂),
      p.length ≤ m → p.IsPath → u₁ ∈ A → u₂ ∈ A →
      (∀ z ∈ p.support, z ∉ B) → ¬ ReachableAvoid T B u₁ u₂ →
      ∃ (x y : V) (Q : G.Walk x y),
        x ∈ A ∧ y ∈ A ∧ Q.IsPath ∧ (∀ z ∈ Q.support, z ∉ B) ∧
        (∀ z ∈ Q.support, z ≠ x → z ≠ y → z ∉ A) ∧ ¬ ReachableAvoid T B x y := by
    intro m
    induction m with
    | zero =>
      intro u₁ u₂ p hlen _ _ _ hpB hnr
      cases p with
      | nil => exact (hnr (ReachableAvoid.refl (hpB u₁ (by simp)))).elim
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro u₁ u₂ p hlen hp hu₁ hu₂ hpB hnr
      by_cases hint : ∀ z ∈ p.support, z ≠ u₁ → z ≠ u₂ → z ∉ A
      · exact ⟨u₁, u₂, p, hu₁, hu₂, hp, hpB, hint, hnr⟩
      · push Not at hint
        obtain ⟨z, hzp, hzu₁, hzu₂, hzA⟩ := hint
        let p₁ := p.takeUntil z hzp
        let p₂ := p.dropUntil z hzp
        have hp₁_path : p₁.IsPath := hp.takeUntil hzp
        have hp₂_path : p₂.IsPath := hp.dropUntil hzp
        have hp₁_len : p₁.length + p₂.length = p.length := by
          have hts := congrArg Walk.length (Walk.take_spec p hzp)
          rwa [Walk.length_append] at hts
        have hp₁_pos : 0 < p₁.length := by
          by_contra h0
          have : p₁.Nil := Walk.length_eq_zero_iff.mp (by omega)
          exact hzu₁ ((Walk.nil_takeUntil p hzp).mp this).symm
        have hp₂_pos : 0 < p₂.length := by
          by_contra h0
          have hnil : p₂.Nil := Walk.length_eq_zero_iff.mp (by omega)
          exact hzu₂ hnil.eq
        have hp₁_B : ∀ w ∈ p₁.support, w ∉ B :=
          fun w hw ↦ hpB w (Walk.support_takeUntil_subset_support p hzp hw)
        have hp₂_B : ∀ w ∈ p₂.support, w ∉ B :=
          fun w hw ↦ hpB w (Walk.support_dropUntil_subset_support p hzp hw)
        by_cases hr₁ : ReachableAvoid T B u₁ z
        · have hnr₂ : ¬ ReachableAvoid T B z u₂ := fun hr₂ ↦ hnr (hr₁.trans hr₂)
          exact ih p₂ (by omega) hp₂_path hzA hu₂ hp₂_B hnr₂
        · exact ih p₁ (by omega) hp₁_path hu₁ hzA hp₁_B hr₁
  obtain ⟨p, hp, hpB⟩ := hG.exists_isPath
  exact hmain p.length p le_rfl hp hu₁ hu₂ hpB hT

/-! ### Edge-by-Path Replacement in Acyclic Graphs -/

/-- Replacing one edge `s(w, x₀)` of an acyclic graph `T₀` by a simple path `Q` between `a` and
`c` (whose internal vertices are isolated in `T₀`) preserves acyclicity and connectivity while
updating vertex degrees cleanly. -/
theorem acyclic_replace_edge_by_path [Fintype V] [DecidableEq V]
    {G T₀ : SimpleGraph V} [DecidableRel T₀.Adj]
    (hT₀G : T₀ ≤ G) (hT₀ : T₀.IsAcyclic)
    {w x₀ a c : V} (hwx₀ : T₀.Adj w x₀) (hwc : w ≠ c)
    (ha_reach : (T₀.deleteEdges {s(w, x₀)}).Reachable x₀ a)
    (hc_reach : (T₀.deleteEdges {s(w, x₀)}).Reachable w c)
    {Q : G.Walk a c} (hQpath : Q.IsPath)
    (hQiso : ∀ z ∈ pathInternal Q, T₀.degree z = 0) :
    let T₁ := T₀.deleteEdges {s(w, x₀)} ⊔ SimpleGraph.fromEdgeSet (Q.edges.toFinset : Set (Sym2 V))
    T₁ ≤ G ∧ T₁.IsAcyclic ∧
      (∀ u v, u ∉ pathInternal Q → v ∉ pathInternal Q → (T₁.Reachable u v ↔ T₀.Reachable u v)) ∧
      (∀ [DecidableRel T₁.Adj],
        T₁.degree w = T₀.degree w - 1 ∧
        T₁.degree a ≤ T₀.degree a + 1 ∧
        T₁.degree c ≤ T₀.degree c + 1 ∧
        T₁.degree x₀ ≤ T₀.degree x₀ ∧
        (∀ z ∈ pathInternal Q, T₁.degree z = 2) ∧
        (∀ v, v ≠ w → v ≠ x₀ → v ≠ a → v ≠ c → v ∉ pathInternal Q →
          T₁.degree v = T₀.degree v)) := by
  classical
  set Tdel := T₀.deleteEdges {s(w, x₀)}
  set E_Q : Set (Sym2 V) := (Q.edges.toFinset : Set (Sym2 V))
  set T₁ := Tdel ⊔ SimpleGraph.fromEdgeSet E_Q
  have hTdel_acyc : Tdel.IsAcyclic := hT₀.anti (deleteEdges_le _)
  have hnot_wx₀ : ¬ Tdel.Reachable w x₀ := by
    intro hr
    obtain ⟨p, hp⟩ := hr.exists_isPath
    let f : Tdel →g T₀ := Hom.ofLE (deleteEdges_le _)
    have hp₀_path : (p.map f).IsPath := hp.map (fun _ _ h ↦ h)
    have h1_path : (Walk.cons hwx₀ Walk.nil).IsPath := by
      simp [Walk.cons_isPath_iff, T₀.ne_of_adj hwx₀]
    have heq : p.map f = Walk.cons hwx₀ Walk.nil :=
      congrArg Subtype.val ((hT₀.subsingleton_path w x₀).elim ⟨_, hp₀_path⟩ ⟨_, h1_path⟩)
    have hmem : s(w, x₀) ∈ (p.map f).edges := by rw [heq]; simp [f]
    rw [Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he, heq'⟩ := hmem
    have heTdel := p.edges_subset_edgeSet he
    simp only [Tdel, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at heTdel
    have hmap : Sym2.map f e = e := by cases e using Sym2.ind with | _ u v => rfl
    rw [hmap] at heq'
    exact heTdel.2 heq'
  have hnot_ac : ¬ Tdel.Reachable a c := fun hac ↦
    hnot_wx₀ ((hc_reach.trans hac.symm).trans ha_reach.symm)
  have hac_ne : a ≠ c := fun h ↦ hnot_ac (h ▸ Reachable.refl a)
  have hw_not_int : w ∉ pathInternal Q := by
    intro h
    have h0 := hQiso w h
    have hpos : 0 < T₀.degree w := Finset.card_pos.mpr ⟨x₀, (T₀.mem_neighborFinset w x₀).mpr hwx₀⟩
    omega
  have hx₀_not_int : x₀ ∉ pathInternal Q := by
    intro h
    have h0 := hQiso x₀ h
    have hpos : 0 < T₀.degree x₀ :=
      Finset.card_pos.mpr ⟨w, (T₀.mem_neighborFinset x₀ w).mpr hwx₀.symm⟩
    omega
  have ha_ne_w : a ≠ w := fun h ↦ hnot_wx₀ (h ▸ ha_reach.symm)
  have hc_ne_x₀ : c ≠ x₀ := fun h ↦ hnot_wx₀ (h ▸ hc_reach)
  have hQ_le_G : SimpleGraph.fromEdgeSet E_Q ≤ G := by
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    have he : s(u, v) ∈ Q.edges := List.mem_toFinset.mp huv.1
    exact G.mem_edgeSet.mp (Q.edges_subset_edgeSet he)
  have hT₁G : T₁ ≤ G := sup_le ((deleteEdges_le _).trans hT₀G) hQ_le_G
  have hadd_path : ∀ {u v : V} (R : G.Walk u v) (hR : R.IsPath) (H : SimpleGraph V),
      H.IsAcyclic → ¬ H.Reachable u v →
      (∀ z ∈ R.support, z ≠ u → z ≠ v → ∀ y, ¬ H.Adj z y) →
      (H ⊔ SimpleGraph.fromEdgeSet (R.edges.toFinset : Set (Sym2 V))).IsAcyclic := by
    intro u v R
    induction R with
    | @nil u =>
      intro _ H hH _ _
      have hbot : SimpleGraph.fromEdgeSet
          ((Walk.nil : G.Walk u u).edges.toFinset : Set (Sym2 V)) = ⊥ := by
        ext x y; simp
      rw [hbot, sup_bot_eq]
      exact hH
    | @cons u b v hadj R ih =>
      intro hR H hH hnot_uv hiso
      rw [Walk.cons_isPath_iff] at hR
      have hub : u ≠ b := G.ne_of_adj hadj
      have hsub_eq : H ⊔ SimpleGraph.fromEdgeSet
          ((Walk.cons hadj R).edges.toFinset : Set (Sym2 V)) =
          (H ⊔ SimpleGraph.edge u b) ⊔
            SimpleGraph.fromEdgeSet (R.edges.toFinset : Set (Sym2 V)) := by
        ext x y
        simp only [sup_adj, fromEdgeSet_adj, edge_adj, Walk.edges_cons, List.toFinset_cons,
          Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset, Sym2.eq_iff]
        tauto
      rw [hsub_eq]
      by_cases hbv : b = v
      · subst hbv
        cases R with
        | nil =>
          have hbot : SimpleGraph.fromEdgeSet
              ((Walk.nil : G.Walk b b).edges.toFinset : Set (Sym2 V)) = ⊥ := by
            ext x y; simp
          rw [hbot, sup_bot_eq]
          exact hH.sup_edge_of_not_reachable hnot_uv
        | @cons _ c _ _ R' =>
          have hnd := List.nodup_cons.mp hR.1.support_nodup
          exact (hnd.1 R'.end_mem_support).elim
      · have hb_iso : ∀ y, ¬ H.Adj b y := hiso b (by simp) hub.symm hbv
        have hnot_ub : ¬ H.Reachable u b := by
          rintro ⟨p⟩
          cases p with
          | nil => exact hub rfl
          | @cons _ d _ hd p' =>
            have hrev := (Walk.cons hd p').reverse
            cases hrev with
            | nil => exact hub rfl
            | @cons _ e _ he _ => exact hb_iso e he
        have hH'_acyc : (H ⊔ SimpleGraph.edge u b).IsAcyclic :=
          hH.sup_edge_of_not_reachable hnot_ub
        have hnot_bv : ¬ (H ⊔ SimpleGraph.edge u b).Reachable b v := by
          intro hr
          obtain ⟨p, hp⟩ := hr.exists_isPath
          cases p with
          | nil => exact hbv rfl
          | @cons _ d _ hd q =>
            rw [Walk.cons_isPath_iff] at hp
            have hdu : d = u := by
              simp only [sup_adj, edge_adj] at hd
              rcases hd with hdH | ⟨h1 | h2, _⟩
              · exact (hb_iso d hdH).elim
              · exact (hub h1.1.symm).elim
              · exact h2.2
            subst d
            have hqH : H.Reachable u v := by
              refine ⟨q.transfer H (fun e he ↦ ?_)⟩
              have he' := q.edges_subset_edgeSet he
              simp only [edgeSet_sup, Set.mem_union] at he'
              rcases he' with h1 | h2
              · exact h1
              · rw [edgeSet_edge, Set.mem_sdiff, Set.mem_singleton_iff] at h2
                rcases h2 with ⟨rfl, _⟩
                exact (hp.2 (Walk.snd_mem_support_of_mem_edges q he)).elim
            exact hnot_uv hqH
        apply ih hR.1 (H ⊔ SimpleGraph.edge u b) hH'_acyc hnot_bv
        intro z hz hzb hzv y hy
        have hzu : z ≠ u := fun h ↦ hR.2 (h ▸ hz)
        simp only [sup_adj, edge_adj] at hy
        rcases hy with hyH | ⟨h1 | h2, _⟩
        · exact hiso z (by simp [hz]) hzu hzv y hyH
        · exact hzu h1.1
        · exact hzb h2.1
  have hT₁_acyc : T₁.IsAcyclic := by
    refine hadd_path Q hQpath Tdel hTdel_acyc hnot_ac (fun z hz hza hzc y hy ↦ ?_)
    have h0 := hQiso z ((mem_pathInternal_iff Q).mpr ⟨hz, hza, hzc⟩)
    have hpos : 0 < T₀.degree z :=
      Finset.card_pos.mpr ⟨y, (T₀.mem_neighborFinset z y).mpr (deleteEdges_le _ hy)⟩
    omega
  have hQ_reach : T₁.Reachable a c := by
    refine ⟨Q.transfer T₁ (fun e he ↦ ?_)⟩
    simp only [T₁, edgeSet_sup, Set.mem_union]
    right
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff]
    refine ⟨List.mem_toFinset.mpr he, ?_⟩
    exact G.not_isDiag_of_mem_edgeSet (Q.edges_subset_edgeSet he)
  have hTdel_le_T₁ : Tdel ≤ T₁ := le_sup_left
  have hwx₀_T₁ : T₁.Reachable w x₀ :=
    ((hc_reach.mono hTdel_le_T₁).trans hQ_reach.symm).trans (ha_reach.symm.mono hTdel_le_T₁)
  have hT₀_le_reach : ∀ u v, T₀.Reachable u v → T₁.Reachable u v := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      by_cases he : s(x, y) = s(w, x₀)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwx₀_T₁.trans ih
        · exact hwx₀_T₁.symm.trans ih
      · have hxy' : T₁.Adj x y := hTdel_le_T₁ (deleteEdges_adj.mpr ⟨hxy, by simp [he]⟩)
        exact hxy'.reachable.trans ih
  have hreach_iff : ∀ u v, u ∉ pathInternal Q → v ∉ pathInternal Q →
      (T₁.Reachable u v ↔ T₀.Reachable u v) := by
    intro u v hu hv
    constructor
    · intro ⟨p⟩
      have hac₀ : T₀.Reachable a c :=
        ((ha_reach.symm.mono (deleteEdges_le _)).trans hwx₀.symm.reachable).trans
          (hc_reach.mono (deleteEdges_le _))
      let φ : V → V := fun z ↦ if z ∈ pathInternal Q then a else z
      have hφ_adj : ∀ {x y : V}, T₁.Adj x y → T₀.Reachable (φ x) (φ y) := by
        intro x y hxy
        simp only [T₁, E_Q, sup_adj, fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset] at hxy
        rcases hxy with hdel | ⟨heQ, _⟩
        · have hx_not : x ∉ pathInternal Q := by
            intro hx
            have h0 := hQiso x hx
            have hpos : 0 < T₀.degree x :=
              Finset.card_pos.mpr ⟨y, (T₀.mem_neighborFinset x y).mpr (deleteEdges_le _ hdel)⟩
            omega
          have hy_not : y ∉ pathInternal Q := by
            intro hy
            have h0 := hQiso y hy
            have hpos : 0 < T₀.degree y :=
              Finset.card_pos.mpr ⟨x, (T₀.mem_neighborFinset y x).mpr (deleteEdges_le _ hdel).symm⟩
            omega
          simp only [φ, hx_not, hy_not, ↓reduceIte]
          exact (deleteEdges_le _ hdel).reachable
        · have hxm : x ∈ Q.support := Walk.fst_mem_support_of_mem_edges Q heQ
          have hym : y ∈ Q.support := Walk.snd_mem_support_of_mem_edges Q heQ
          have hφ_ac : ∀ z ∈ Q.support, T₀.Reachable (φ z) a := by
            intro z hz
            by_cases hza : z = a
            · subst z
              simp [φ]
            · by_cases hzc : z = c
              · subst z
                have hc_not : c ∉ pathInternal Q := by simp [pathInternal]
                simp only [φ, hc_not, ↓reduceIte]
                exact hac₀.symm
              · have hzint : z ∈ pathInternal Q := (mem_pathInternal_iff Q).mpr ⟨hz, hza, hzc⟩
                simp [φ, hzint]
          exact (hφ_ac x hxm).trans (hφ_ac y hym).symm
      have hφ_walk : ∀ {x y : V} (r : T₁.Walk x y), T₀.Reachable (φ x) (φ y) := by
        intro x y r
        induction r with
        | nil => exact Reachable.refl _
        | cons hxy _ ih => exact (hφ_adj hxy).trans ih
      have hres := hφ_walk p
      simpa [φ, hu, hv] using hres
    · exact hT₀_le_reach u v
  have hQ_deg : ∀ (v : V),
      let Hq := SimpleGraph.fromEdgeSet E_Q
      ∀ [DecidableRel Hq.Adj],
        (v = a → Hq.degree v = 1) ∧
        (v = c → Hq.degree v = 1) ∧
        (v ∈ pathInternal Q → Hq.degree v = 2) ∧
        (v ∉ Q.support → Hq.degree v = 0) := by
    have hpath_deg : ∀ {u v : V} (R : G.Walk u v) (hR : R.IsPath) (huv : u ≠ v) (z : V),
        let HR := SimpleGraph.fromEdgeSet (R.edges.toFinset : Set (Sym2 V))
        ∀ [DecidableRel HR.Adj],
          (z = u → HR.degree z = 1) ∧
          (z = v → HR.degree z = 1) ∧
          (z ∈ R.support → z ≠ u → z ≠ v → HR.degree z = 2) ∧
          (z ∉ R.support → HR.degree z = 0) := by
      intro u v R
      induction R with
      | nil => intro _ huv; exact (huv rfl).elim
      | @cons u b v hadj R ih =>
        intro hR huv z HR _
        rw [Walk.cons_isPath_iff] at hR
        have hub : u ≠ b := G.ne_of_adj hadj
        by_cases hbv : b = v
        · subst hbv
          cases R with
          | nil =>
            have hHR : ∀ x y, HR.Adj x y ↔ (x = u ∧ y = b) ∨ (x = b ∧ y = u) := by
              intro x y
              simp only [HR, fromEdgeSet_adj, Walk.edges_cons, Walk.edges_nil, List.toFinset_cons,
                List.toFinset_nil, insert_empty_eq, Finset.coe_singleton, Set.mem_singleton_iff,
                Sym2.eq_iff]
              constructor
              · exact fun h ↦ h.1
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨Or.inl ⟨rfl, rfl⟩, hub⟩
                · exact ⟨Or.inr ⟨rfl, rfl⟩, hub.symm⟩
            refine ⟨?_, ?_, fun hz hzu hzb ↦ ?_, fun hnot ↦ ?_⟩
            · intro hzu; subst z
              have hnf : HR.neighborFinset u = {b} := by
                ext y
                simp only [SimpleGraph.mem_neighborFinset, hHR, Finset.mem_singleton]
                exact ⟨fun h ↦ h.elim And.right (fun h' ↦ (hub h'.1).elim),
                  fun h ↦ Or.inl ⟨trivial, h⟩⟩
              rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]; simp
            · intro hzb; subst z
              have hnf : HR.neighborFinset b = {u} := by
                ext y
                simp only [SimpleGraph.mem_neighborFinset, hHR, Finset.mem_singleton]
                exact ⟨fun h ↦ h.elim (fun h' ↦ (hub h'.1.symm).elim) And.right,
                  fun h ↦ Or.inr ⟨trivial, h⟩⟩
              rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]; simp
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              rcases hz with rfl | rfl
              · exact (hzu rfl).elim
              · exact (hzb rfl).elim
            · have hnf : HR.neighborFinset z = ∅ := by
                ext y
                simp only [SimpleGraph.mem_neighborFinset, hHR, Finset.notMem_empty, iff_false,
                  not_or, not_and]
                refine ⟨fun h _ ↦ hnot (by simp [h]), fun h _ ↦ hnot (by simp [h])⟩
              rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]; simp
          | @cons _ c _ _ R' =>
            have hnd := List.nodup_cons.mp hR.1.support_nodup
            exact (hnd.1 R'.end_mem_support).elim
        · let HR' := SimpleGraph.fromEdgeSet (R.edges.toFinset : Set (Sym2 V))
          have hih := ih hR.1 hbv z
          have hHR_adj : ∀ x y, HR.Adj x y ↔ HR'.Adj x y ∨ (x = u ∧ y = b) ∨ (x = b ∧ y = u) := by
            intro x y
            simp only [HR, HR', fromEdgeSet_adj, Walk.edges_cons, List.toFinset_cons,
              Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset,
              Sym2.eq_iff]
            constructor
            · rintro ⟨h1 | h2, hne⟩
              · exact Or.inr h1
              · exact Or.inl ⟨h2, hne⟩
            · rintro (⟨h2, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨Or.inr h2, hne⟩
              · exact ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), hub⟩
              · exact ⟨Or.inl (Or.inr ⟨rfl, rfl⟩), hub.symm⟩
          have hu_not_R : u ∉ R.support := hR.2
          have hbu_not_HR' : ¬ HR'.Adj b u := by
            intro h
            rw [fromEdgeSet_adj] at h
            exact hu_not_R (Walk.snd_mem_support_of_mem_edges R (List.mem_toFinset.mp h.1))
          refine ⟨?_, ?_, fun hz hzu hzv ↦ ?_, fun hnot ↦ ?_⟩
          · intro hzu; subst z
            have hnf : HR.neighborFinset u = {b} := by
              ext y
              simp only [SimpleGraph.mem_neighborFinset, hHR_adj, Finset.mem_singleton]
              constructor
              · rintro (h' | ⟨_, rfl⟩ | ⟨h, _⟩)
                · rw [fromEdgeSet_adj] at h'
                  exact (hu_not_R (Walk.fst_mem_support_of_mem_edges R
                    (List.mem_toFinset.mp h'.1))).elim
                · rfl
                · exact (hub h).elim
              · rintro rfl; exact Or.inr (Or.inl ⟨trivial, rfl⟩)
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]; simp
          · intro hzv; subst z
            have hnf : HR.neighborFinset v = HR'.neighborFinset v := by
              ext y
              simp only [SimpleGraph.mem_neighborFinset, hHR_adj]
              constructor
              · rintro (h' | ⟨h, _⟩ | ⟨h, _⟩)
                · exact h'
                · exact (huv h.symm).elim
                · exact (hbv h.symm).elim
              · exact Or.inl
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
              SimpleGraph.card_neighborFinset_eq_degree]
            exact hih.2.1 rfl
          · simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hzR
            · exact (hzu rfl).elim
            · by_cases hzb : z = b
              · subst z
                have hnf : HR.neighborFinset b = insert u (HR'.neighborFinset b) := by
                  ext y
                  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hHR_adj]
                  constructor
                  · rintro (h' | ⟨h, _⟩ | ⟨_, rfl⟩)
                    · exact Or.inr h'
                    · exact (hub h.symm).elim
                    · exact Or.inl rfl
                  · rintro (rfl | h')
                    · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
                    · exact Or.inl h'
                have hu_not : u ∉ HR'.neighborFinset b := by
                  rw [SimpleGraph.mem_neighborFinset]
                  exact hbu_not_HR'
                have hdeg1 := hih.1 rfl
                rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
                  Finset.card_insert_of_notMem hu_not, SimpleGraph.card_neighborFinset_eq_degree,
                  hdeg1]
              · have hnf : HR.neighborFinset z = HR'.neighborFinset z := by
                  ext y
                  simp only [SimpleGraph.mem_neighborFinset, hHR_adj]
                  constructor
                  · rintro (h' | ⟨h, _⟩ | ⟨h, _⟩)
                    · exact h'
                    · exact (hzu h).elim
                    · exact (hzb h).elim
                  · exact Or.inl
                rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
                  SimpleGraph.card_neighborFinset_eq_degree]
                exact hih.2.2.1 hzR hzb hzv
          · have hz_not_R : z ∉ R.support := fun h ↦ hnot (by simp [h])
            have hzu : z ≠ u := fun h ↦ hnot (by simp [h])
            have hzb : z ≠ b := fun h ↦ hnot (by simp [h])
            have hnf : HR.neighborFinset z = HR'.neighborFinset z := by
              ext y
              simp only [SimpleGraph.mem_neighborFinset, hHR_adj]
              constructor
              · rintro (h' | ⟨h, _⟩ | ⟨h, _⟩)
                · exact h'
                · exact (hzu h).elim
                · exact (hzb h).elim
              · exact Or.inl
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
              SimpleGraph.card_neighborFinset_eq_degree]
            exact hih.2.2.2 hz_not_R
    intro v Hq _
    have h := hpath_deg Q hQpath hac_ne v
    exact ⟨h.1, h.2.1, fun hv ↦ h.2.2.1 ((mem_pathInternal_iff Q).mp hv).1
      ((mem_pathInternal_iff Q).mp hv).2.1 ((mem_pathInternal_iff Q).mp hv).2.2, h.2.2.2⟩
  refine ⟨hT₁G, hT₁_acyc, hreach_iff, ?_⟩
  · intro _
    set Hq := SimpleGraph.fromEdgeSet E_Q
    have hnf_sup : ∀ v : V, T₁.neighborFinset v = Tdel.neighborFinset v ∪ Hq.neighborFinset v := by
      intro v
      ext y
      simp [SimpleGraph.mem_neighborFinset, T₁, Hq]
    have hTdel_deg_w : Tdel.degree w = T₀.degree w - 1 := by
      have hnf : Tdel.neighborFinset w = (T₀.neighborFinset w).erase x₀ := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Tdel, deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hadj, hne⟩
          refine ⟨fun h ↦ hne (Or.inl ⟨trivial, h⟩), hadj⟩
        · rintro ⟨hne, hadj⟩
          refine ⟨hadj, ?_⟩
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hne h
          · exact T₀.ne_of_adj hwx₀ h
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        Finset.card_erase_of_mem ((T₀.mem_neighborFinset w x₀).mpr hwx₀),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hTdel_deg_x₀ : Tdel.degree x₀ = T₀.degree x₀ - 1 := by
      have hnf : Tdel.neighborFinset x₀ = (T₀.neighborFinset x₀).erase w := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Tdel, deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hadj, hne⟩
          refine ⟨fun h ↦ hne (Or.inr ⟨trivial, h⟩), hadj⟩
        · rintro ⟨hne, hadj⟩
          refine ⟨hadj, ?_⟩
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact T₀.ne_of_adj hwx₀ h.symm
          · exact hne h
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        Finset.card_erase_of_mem ((T₀.mem_neighborFinset x₀ w).mpr hwx₀.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hTdel_deg_other : ∀ v, v ≠ w → v ≠ x₀ → Tdel.degree v = T₀.degree v := by
      intro v hvw hvx
      have hnf : Tdel.neighborFinset v = T₀.neighborFinset v := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Tdel, deleteEdges_adj, Set.mem_singleton_iff,
          Sym2.eq_iff]
        constructor
        · exact fun h ↦ h.1
        · intro hadj
          refine ⟨hadj, ?_⟩
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hvw h
          · exact hvx h
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        SimpleGraph.card_neighborFinset_eq_degree]
    have hTdel_le_deg : ∀ v, Tdel.degree v ≤ T₀.degree v := fun v ↦
      Finset.card_le_card fun y hy ↦ (T₀.mem_neighborFinset v y).mpr
        (deleteEdges_le _ ((Tdel.mem_neighborFinset v y).mp hy))
    have hdeg_le_add : ∀ v, T₁.degree v ≤ Tdel.degree v + Hq.degree v := by
      intro v
      rw [SimpleGraph.degree, hnf_sup]
      exact Finset.card_union_le _ _
    have hdeg_eq_of_hq0 : ∀ v, Hq.degree v = 0 → T₁.degree v = Tdel.degree v := by
      intro v h0
      have hq_empty : Hq.neighborFinset v = ∅ := Finset.card_eq_zero.mp h0
      rw [SimpleGraph.degree, hnf_sup, hq_empty, Finset.union_empty]
      rfl
    have hdeg_eq_of_tdel0 : ∀ v, Tdel.degree v = 0 → T₁.degree v = Hq.degree v := by
      intro v h0
      have hd_empty : Tdel.neighborFinset v = ∅ := Finset.card_eq_zero.mp h0
      rw [SimpleGraph.degree, hnf_sup, hd_empty, Finset.empty_union]
      rfl
    have hw_not_Q : w ∉ Q.support := fun h ↦
      hw_not_int ((mem_pathInternal_iff Q).mpr ⟨h, ha_ne_w.symm, hwc⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdeg_eq_of_hq0 w ((hQ_deg w).2.2.2 hw_not_Q), hTdel_deg_w]
    · have hle := hdeg_le_add a
      have h1 := (hQ_deg a).1 rfl
      have h2 := hTdel_le_deg a
      omega
    · have hle := hdeg_le_add c
      have h1 := (hQ_deg c).2.1 rfl
      have h2 := hTdel_le_deg c
      omega
    · have hle := hdeg_le_add x₀
      have hpos : 1 ≤ T₀.degree x₀ :=
        Finset.card_pos.mpr ⟨w, (T₀.mem_neighborFinset x₀ w).mpr hwx₀.symm⟩
      by_cases hx₀a : x₀ = a
      · have h1 : Hq.degree x₀ = 1 := (hQ_deg x₀).1 hx₀a
        omega
      · have hx₀_not_Q : x₀ ∉ Q.support := fun h ↦
          hx₀_not_int ((mem_pathInternal_iff Q).mpr ⟨h, hx₀a, hc_ne_x₀.symm⟩)
        have h1 : Hq.degree x₀ = 0 := (hQ_deg x₀).2.2.2 hx₀_not_Q
        omega
    · intro z hz
      have h0 : Tdel.degree z = 0 := Nat.eq_zero_of_le_zero ((hTdel_le_deg z).trans (hQiso z hz).le)
      rw [hdeg_eq_of_tdel0 z h0]
      exact (hQ_deg z).2.2.1 hz
    · intro v hvw hvx hva hvc hvint
      have hv_not_Q : v ∉ Q.support := fun h ↦
        hvint ((mem_pathInternal_iff Q).mpr ⟨h, hva, hvc⟩)
      rw [hdeg_eq_of_hq0 v ((hQ_deg v).2.2.2 hv_not_Q), hTdel_deg_other v hvw hvx]

end PrunedForest

end Papers.arxiv_2506_23215

end
