module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.FundamentalCycle

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lipton–Tarjan Planar Separator Theorem

This module proves the Lipton–Tarjan planar separator theorem (`Theorem partitionthm1`,
`prelims.tex:153-156`) with the exact constant `2 √2 √n`, unconditionally under standard Lean
axioms, via BFS spanning trees, connected-ball edge contraction, level-cutting, and
`fundamental_cycle_separator`.

## Main results

* `isPlanarGraph_contractConnectedSet`: contracting a connected vertex subset of a planar graph
  into one of its vertices preserves planarity.
* `liptonTarjan_separator`: the Lipton–Tarjan planar separator theorem (`|C| ≤ 2 √2 √n`).
-/

public section

namespace Papers.arxiv_2509_11322

open Finset

/-! ### 3. BFS Spanning Trees and Connected-Set Contraction -/

/-- Every connected finite graph has a BFS spanning tree preserving all distances from a given
root `r₀`. -/
private lemma exists_bfs_tree_of_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (r₀ : Fin n) :
    ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧ ∀ v : Fin n, T.dist r₀ v = G.dist r₀ v := by
  classical
  have hex_par : ∀ v : Fin n, v ≠ r₀ →
      ∃ p : Fin n, G.Adj p v ∧ G.dist r₀ p + 1 = G.dist r₀ v := by
    intro v hv
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist r₀ v
    cases hw_rev : w.reverse with
    | nil => exact absurd rfl hv
    | @cons _ p _ hvp q =>
      have hlen_w : w.length = q.length + 1 := by
        have := congrArg SimpleGraph.Walk.length hw_rev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
        exact this
      have hp_le : G.dist r₀ p ≤ q.length := by
        simpa [SimpleGraph.Walk.length_reverse] using SimpleGraph.dist_le q.reverse
      have hv_le : G.dist r₀ v ≤ G.dist r₀ p + 1 := by
        obtain ⟨wp, hwp⟩ := hconn.exists_walk_length_eq_dist r₀ p
        have := SimpleGraph.dist_le (wp.concat hvp.symm)
        rw [SimpleGraph.Walk.length_concat, hwp] at this
        exact this
      exact ⟨p, hvp.symm, by omega⟩
  let par (v : Fin n) : Fin n := if h : v ≠ r₀ then (hex_par v h).choose else r₀
  have hpar_adj : ∀ v : Fin n, v ≠ r₀ → G.Adj (par v) v := fun v hv => by
    simp only [par, dite_eq_left hv]; exact (hex_par v hv).choose_spec.1
  have hpar_dist : ∀ v : Fin n, v ≠ r₀ → G.dist r₀ (par v) + 1 = G.dist r₀ v := fun v hv => by
    simp only [par, dite_eq_left hv]; exact (hex_par v hv).choose_spec.2
  let T : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => u ≠ r₀ ∧ par u = v
  have hTG : T ≤ G := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hpar_adj u hu).symm
    · exact hpar_adj v hv
  have hT_walk : ∀ (k : ℕ) (v : Fin n), G.dist r₀ v = k →
      ∃ w : T.Walk r₀ v, w.length = k := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hvr : v = r₀ := ((hconn r₀ v).dist_eq_zero_iff.mp hv).symm
      subst hvr
      exact ⟨.nil, rfl⟩
    | succ k ih =>
      intro v hv
      have hne : v ≠ r₀ := fun h => by subst h; simp at hv
      have hp_dist : G.dist r₀ (par v) = k := by have := hpar_dist v hne; omega
      obtain ⟨wp, hwp⟩ := ih (par v) hp_dist
      have hadjT : T.Adj (par v) v := by
        rw [SimpleGraph.fromRel_adj]
        exact ⟨G.ne_of_adj (hpar_adj v hne), Or.inr ⟨hne, rfl⟩⟩
      exact ⟨wp.concat hadjT, by rw [SimpleGraph.Walk.length_concat, hwp]⟩
  have hT_conn : T.Connected := by
    have : Nonempty (Fin n) := ⟨r₀⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨wu, _⟩ := hT_walk (G.dist r₀ u) u rfl
    obtain ⟨wv, _⟩ := hT_walk (G.dist r₀ v) v rfl
    exact ⟨wu.reverse.append wv⟩
  have hT_edges_le : T.edgeFinset.card ≤ n - 1 := by
    have hsub : T.edgeFinset ⊆ (Finset.univ.erase r₀).image fun u => s(u, par u) := by
      intro e he
      obtain ⟨⟨u, v⟩, heq⟩ := Quot.exists_rep e
      change s(u, v) = e at heq
      subst heq
      have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rw [SimpleGraph.fromRel_adj] at huv
      rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, Sym2.eq_swap⟩
    calc T.edgeFinset.card ≤ ((Finset.univ.erase r₀).image fun u => s(u, par u)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase r₀).card := Finset.card_image_le
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
  have hT_ge : n ≤ T.edgeFinset.card + 1 := by
    have h := hT_conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card] at h
    exact h
  have hT_tree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, ← SimpleGraph.edgeFinset_card]
    have hn_pos : 1 ≤ n := by have := r₀.isLt; omega
    exact ⟨hT_conn, by omega⟩
  refine ⟨T, hTG, hT_tree, fun v => le_antisymm ?_ ?_⟩
  · obtain ⟨w, hw⟩ := hT_walk (G.dist r₀ v) v rfl
    exact hw ▸ SimpleGraph.dist_le w
  · obtain ⟨w, hw⟩ := hT_conn.exists_walk_length_eq_dist r₀ v
    simpa [hw] using SimpleGraph.dist_le (w.mapLe hTG)

/-- Contracting a connected vertex subset `S` of a planar graph `G` into a designated vertex
`r₀ ∈ S` (making `S \ {r₀}` isolated and redirecting all `S`-incident edges to `r₀`) preserves
planarity. -/
theorem isPlanarGraph_contractConnectedSet {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (r₀ : Fin n) (hr₀ : r₀ ∈ S)
    (hSconn : (G.induce (S : Set (Fin n))).Connected) (hG : IsPlanarGraph G) :
    IsPlanarGraph (SimpleGraph.fromRel fun a b : Fin n =>
      a ∉ S.erase r₀ ∧ b ∉ S.erase r₀ ∧
      (G.Adj a b ∨ (a = r₀ ∧ ∃ s ∈ S, G.Adj s b) ∨ (b = r₀ ∧ ∃ s ∈ S, G.Adj a s))) := by
  classical
  suffices ∀ (k : ℕ) (H : SimpleGraph (Fin n)) (T : Finset (Fin n)),
      r₀ ∈ T → (T.erase r₀).card = k → (H.induce (T : Set (Fin n))).Connected →
      IsPlanarGraph H →
      IsPlanarGraph (SimpleGraph.fromRel fun a b : Fin n =>
        a ∉ T.erase r₀ ∧ b ∉ T.erase r₀ ∧
        (H.Adj a b ∨ (a = r₀ ∧ ∃ s ∈ T, H.Adj s b) ∨ (b = r₀ ∧ ∃ s ∈ T, H.Adj a s))) from
    this (S.erase r₀).card G S hr₀ rfl hSconn hG
  intro k
  induction k with
  | zero =>
    intro H T hrT hk _ hH
    have hTeq : T = {r₀} := by
      have hemp : T.erase r₀ = ∅ := Finset.card_eq_zero.mp hk
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have : x ∈ T.erase r₀ := Finset.mem_erase.mpr ⟨hne, hx⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · rintro rfl; exact hrT
    refine isPlanarGraph_mono ?_ hH
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with ⟨_, _, h1 | ⟨rfl, s, hs, h2⟩ | ⟨rfl, s, hs, h3⟩⟩ |
        ⟨_, _, h1 | ⟨rfl, s, hs, h2⟩ | ⟨rfl, s, hs, h3⟩⟩
    · exact h1
    · rw [hTeq, Finset.mem_singleton] at hs; subst hs; exact h2
    · rw [hTeq, Finset.mem_singleton] at hs; subst hs; exact h3
    · exact h1.symm
    · rw [hTeq, Finset.mem_singleton] at hs; subst hs; exact h2.symm
    · rw [hTeq, Finset.mem_singleton] at hs; subst hs; exact h3.symm
  | succ k ih =>
    intro H T hrT hk hTconn hH
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase r₀).card)
    obtain ⟨hw_ne, hw_T⟩ := Finset.mem_erase.mp hw
    obtain ⟨p⟩ := hTconn ⟨r₀, hrT⟩ ⟨w, hw_T⟩
    have hex_adj : ∃ u ∈ T.erase r₀, H.Adj u r₀ := by
      cases p with
      | nil => exact absurd rfl hw_ne.symm
      | @cons _ z _ hrz _ =>
        exact ⟨z.val, Finset.mem_erase.mpr
          ⟨fun h => (H.ne_of_adj hrz) h.symm, z.property⟩, hrz.symm⟩
    obtain ⟨u, hu_er, hur⟩ := hex_adj
    obtain ⟨hu_ne, hu_T⟩ := Finset.mem_erase.mp hu_er
    let H' : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b =>
      a ≠ u ∧ b ≠ u ∧ (H.Adj a b ∨ (a = r₀ ∧ H.Adj u b) ∨ (b = r₀ ∧ H.Adj a u))
    have hH'_pl : IsPlanarGraph H' := isPlanarGraph_contractEdge H u r₀ hur hH
    let T' : Finset (Fin n) := T.erase u
    have hrT' : r₀ ∈ T' := Finset.mem_erase.mpr ⟨hu_ne.symm, hrT⟩
    have hcard_T' : (T'.erase r₀).card = k := by
      have : T'.erase r₀ = (T.erase r₀).erase u := Finset.erase_right_comm
      rw [this, Finset.card_erase_of_mem hu_er, hk]
      rfl
    have hT'_conn : (H'.induce (T' : Set (Fin n))).Connected := by
      have : Nonempty {x : Fin n // x ∈ T'} := ⟨⟨r₀, hrT'⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have haT : a.val ∈ T := Finset.mem_of_mem_erase a.property
      have hbT : b.val ∈ T := Finset.mem_of_mem_erase b.property
      obtain ⟨q⟩ := hTconn ⟨a.val, haT⟩ ⟨b.val, hbT⟩
      let proj : {x : Fin n // x ∈ T} → {x : Fin n // x ∈ T'} := fun x =>
        if h : x.val = u then ⟨r₀, hrT'⟩
        else ⟨x.val, Finset.mem_erase.mpr ⟨h, x.property⟩⟩
      have hproj_reach : ∀ {x y : {x : Fin n // x ∈ T}},
          (H.induce (T : Set (Fin n))).Walk x y →
          (H'.induce (T' : Set (Fin n))).Reachable (proj x) (proj y) := by
        intro x y walk
        induction walk with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ihw =>
          have hstep : (H'.induce (T' : Set (Fin n))).Reachable (proj x) (proj y) := by
            by_cases hpx : proj x = proj y
            · rw [hpx]
            · refine SimpleGraph.Adj.reachable ?_
              change H'.Adj (proj x).val (proj y).val
              rw [SimpleGraph.fromRel_adj]
              have hne : (proj x).val ≠ (proj y).val := fun h => hpx (Subtype.ext h)
              have hpxu : (proj x).val ≠ u := (Finset.mem_erase.mp (proj x).property).1
              have hpyu : (proj y).val ≠ u := (Finset.mem_erase.mp (proj y).property).1
              refine ⟨hne, Or.inl ⟨hpxu, hpyu, ?_⟩⟩
              by_cases hxu : x.val = u <;> by_cases hyu : y.val = u
              · exact absurd (hxu.trans hyu.symm) (H.ne_of_adj hxy)
              · simp only [proj, dite_eq_left hxu, dite_eq_right hyu]
                exact Or.inr (Or.inl ⟨trivial, hxu ▸ hxy⟩)
              · simp only [proj, dite_eq_right hxu, dite_eq_left hyu]
                exact Or.inr (Or.inr ⟨trivial, hyu ▸ hxy⟩)
              · simp only [proj, dite_eq_right hxu, dite_eq_right hyu]
                exact Or.inl hxy
          exact hstep.trans ihw
      have hpa : proj ⟨a.val, haT⟩ = a := by
        have hau : a.val ≠ u := (Finset.mem_erase.mp a.property).1
        simp [proj, hau]
      have hpb : proj ⟨b.val, hbT⟩ = b := by
        have hbu : b.val ≠ u := (Finset.mem_erase.mp b.property).1
        simp [proj, hbu]
      rw [← hpa, ← hpb]
      exact hproj_reach q
    have hIH := ih H' T' hrT' hcard_T' hT'_conn hH'_pl
    refine isPlanarGraph_mono ?_ hIH
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab ⊢
    refine ⟨hab.1, ?_⟩
    have hdir : ∀ x y : Fin n, x ≠ y → x ∉ T.erase r₀ → y ∉ T.erase r₀ →
        (H.Adj x y ∨ (x = r₀ ∧ ∃ s ∈ T, H.Adj s y) ∨ (y = r₀ ∧ ∃ s ∈ T, H.Adj x s)) →
        x ∉ T'.erase r₀ ∧ y ∉ T'.erase r₀ ∧
        (H'.Adj x y ∨ (x = r₀ ∧ ∃ s ∈ T', H'.Adj s y) ∨ (y = r₀ ∧ ∃ s ∈ T', H'.Adj x s)) := by
      intro x y hxy hxT hyT hdisj
      have hxu : x ≠ u := fun h => hxT (h ▸ hu_er)
      have hyu : y ≠ u := fun h => hyT (h ▸ hu_er)
      have hxT' : x ∉ T'.erase r₀ := fun h =>
        hxT (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
          Finset.mem_of_mem_erase (Finset.mem_erase.mp h).2⟩)
      have hyT' : y ∉ T'.erase r₀ := fun h =>
        hyT (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
          Finset.mem_of_mem_erase (Finset.mem_erase.mp h).2⟩)
      refine ⟨hxT', hyT', ?_⟩
      rcases hdisj with h1 | ⟨rfl, s, hsT, hsy⟩ | ⟨rfl, s, hsT, hxs⟩
      · exact Or.inl ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hxy, Or.inl ⟨hxu, hyu, Or.inl h1⟩⟩)
      · by_cases hsu : s = u
        · subst hsu
          exact Or.inl ((SimpleGraph.fromRel_adj _ _ _).mpr
            ⟨hxy, Or.inl ⟨hxu, hyu, Or.inr (Or.inl ⟨rfl, hsy⟩)⟩⟩)
        · refine Or.inr (Or.inl ⟨rfl, s, Finset.mem_erase.mpr ⟨hsu, hsT⟩, ?_⟩)
          exact (SimpleGraph.fromRel_adj _ _ _).mpr
            ⟨H.ne_of_adj hsy, Or.inl ⟨hsu, hyu, Or.inl hsy⟩⟩
      · by_cases hsu : s = u
        · subst hsu
          exact Or.inl ((SimpleGraph.fromRel_adj _ _ _).mpr
            ⟨hxy, Or.inl ⟨hxu, hyu, Or.inr (Or.inr ⟨rfl, hxs⟩)⟩⟩)
        · refine Or.inr (Or.inr ⟨rfl, s, Finset.mem_erase.mpr ⟨hsu, hsT⟩, ?_⟩)
          exact (SimpleGraph.fromRel_adj _ _ _).mpr
            ⟨H.ne_of_adj hxs, Or.inl ⟨hxu, hsu, Or.inl hxs⟩⟩
    rcases hab.2 with ⟨hx, hy, h⟩ | ⟨hy, hx, h⟩
    · exact Or.inl (hdir a b hab.1 hx hy h)
    · exact Or.inr (hdir b a hab.1.symm hy hx h)

/-! ### 4. BFS Level-Cutting Arithmetic and the Full Lipton–Tarjan Theorem -/

/-- For any positive integer `k` and nonnegative counts `c : ℕ → ℕ` summing over `0..t` to at most
`k` (where `t = ⌊√k⌋`), some `j ≤ t` satisfies `c j + 2 * j ≤ 2 √k`. -/
private lemma exists_small_level_cut (k : ℕ) (hk : 1 ≤ k) (c : ℕ → ℕ)
    (hsum : ∑ j ∈ Finset.range (Nat.floor (Real.sqrt k) + 1), c j ≤ k) :
    ∃ j ≤ Nat.floor (Real.sqrt k), (c j : ℝ) + 2 * (j : ℝ) ≤ 2 * Real.sqrt k := by
  let t := Nat.floor (Real.sqrt k)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hk
  have ht_pos : 1 ≤ t := Nat.le_floor (by simpa using hsq_ge1)
  have ht_le : (t : ℝ) ≤ Real.sqrt k := Nat.floor_le (Real.sqrt_nonneg _)
  have hlt_t1 : Real.sqrt k < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  by_contra hall
  push Not at hall
  have hsum_gt : ∑ j ∈ Finset.range (t + 1), (2 * Real.sqrt k - 2 * (j : ℝ)) <
      ∑ j ∈ Finset.range (t + 1), (c j : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩ fun j hj => ?_
    have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    linarith [hall j hj_le]
  have hsum_arith : ∑ j ∈ Finset.range (t + 1), (2 * Real.sqrt k - 2 * (j : ℝ)) =
      ((t : ℝ) + 1) * (2 * Real.sqrt k - (t : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hnat : (∑ j ∈ Finset.range (t + 1), j) * 2 = t * (t + 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two (t + 1)
    have hreal : 2 * (∑ j ∈ Finset.range (t + 1), (j : ℝ)) = (t : ℝ) * ((t : ℝ) + 1) := by
      have : ((∑ j ∈ Finset.range (t + 1), j) * 2 : ℕ) = t * (t + 1) := hnat
      have hcast : (((∑ j ∈ Finset.range (t + 1), j) * 2 : ℕ) : ℝ) = ((t * (t + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast this
      push_cast at hcast
      linarith
    push_cast
    linarith
  have hquad : (k : ℝ) < ((t : ℝ) + 1) * (2 * Real.sqrt k - (t : ℝ)) := by
    let δ := Real.sqrt k - (t : ℝ)
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr ht_le
    have hδ1 : δ < 1 := by dsimp [δ]; linarith
    have hk_eq : (k : ℝ) = ((t : ℝ) + δ) ^ 2 := by
      have : (t : ℝ) + δ = Real.sqrt k := by dsimp [δ]; ring
      rw [this, Real.sq_sqrt (by positivity)]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    have hid : ((t : ℝ) + 1) * (2 * ((t : ℝ) + δ) - (t : ℝ)) - ((t : ℝ) + δ) ^ 2 =
        (t : ℝ) + δ * (2 - δ) := by ring
    have hsqrt_eq : Real.sqrt k = (t : ℝ) + δ := by dsimp [δ]; ring
    rw [hsqrt_eq, hk_eq]
    nlinarith
  have hsum_le_k : (∑ j ∈ Finset.range (t + 1), (c j : ℝ)) ≤ (k : ℝ) := by
    exact_mod_cast hsum
  linarith

private lemma two_sqrt_add_le (k n : ℕ) (hk : k ≤ n) :
    2 * Real.sqrt k + 2 * Real.sqrt (n - k : ℕ) ≤ 2 * Real.sqrt 2 * Real.sqrt n := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hnk0 : (0 : ℝ) ≤ (n - k : ℕ) := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hadd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hk
  have hsq : (Real.sqrt k + Real.sqrt (n - k : ℕ)) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt n) ^ 2 := by
    have h1 : (Real.sqrt k + Real.sqrt (n - k : ℕ)) ^ 2 =
        (k : ℝ) + ((n - k : ℕ) : ℝ) + 2 * Real.sqrt k * Real.sqrt (n - k : ℕ) := by
      rw [add_sq, Real.sq_sqrt hk0, Real.sq_sqrt hnk0]; ring
    have h2 : (Real.sqrt 2 * Real.sqrt n) ^ 2 = 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn0]
    have h3 : (Real.sqrt k - Real.sqrt (n - k : ℕ)) ^ 2 ≥ 0 := sq_nonneg _
    have h4 : (Real.sqrt k - Real.sqrt (n - k : ℕ)) ^ 2 =
        (k : ℝ) + ((n - k : ℕ) : ℝ) - 2 * Real.sqrt k * Real.sqrt (n - k : ℕ) := by
      rw [sub_sq, Real.sq_sqrt hk0, Real.sq_sqrt hnk0]; ring
    linarith
  have hle : Real.sqrt k + Real.sqrt (n - k : ℕ) ≤ Real.sqrt 2 * Real.sqrt n :=
    le_of_sq_le_sq hsq (by positivity)
  linarith

/-- Connected `n ≥ 9` case of Lipton–Tarjan with all vertex weights `< 1 / 3`. -/
private lemma liptonTarjan_connected {n : ℕ} (hn : 9 ≤ n) (G : SimpleGraph (Fin n))
    (hG : IsPlanarGraph G) (hconn : G.Connected)
    (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) (hW : ∑ v, w v ≤ 1) (hmax : ∀ v, w v < 1 / 3) :
    ∃ A B C : Finset (Fin n),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
      (∑ v ∈ A, w v) ≤ 2 / 3 ∧ (∑ v ∈ B, w v) ≤ 2 / 3 ∧
      (C.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt n ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  by_cases htot : ∑ v, w v ≤ 1 / 2
  · refine ⟨Finset.univ, ∅, ∅, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
      Finset.disjoint_empty_right _, by simp, by linarith, by simp; norm_num,
      by rw [Finset.card_empty, Nat.cast_zero]; positivity,
      fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  push Not at htot
  let r₀ : Fin n := ⟨0, by omega⟩
  let lvl : Fin n → ℕ := fun v => G.dist r₀ v
  have hadj_lvl : ∀ u v : Fin n, G.Adj u v → lvl v ≤ lvl u + 1 := by
    intro u v huv
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r₀ u
    have := SimpleGraph.dist_le (p.concat huv)
    rw [SimpleGraph.Walk.length_concat, hp] at this
    exact this
  let L : ℕ → Finset (Fin n) := fun i => Finset.univ.filter fun v => lvl v = i
  let P : ℕ → Finset (Fin n) := fun l => Finset.univ.filter fun v => lvl v ≤ l
  let Q : ℕ → Finset (Fin n) := fun l => Finset.univ.filter fun v => l < lvl v
  have hex_med : ∃ l : ℕ, 1 / 2 < ∑ v ∈ P l, w v := by
    refine ⟨Finset.univ.sup lvl, ?_⟩
    have hP_all : P (Finset.univ.sup lvl) = Finset.univ := by
      ext v; simp [P, Finset.le_sup (Finset.mem_univ v)]
    rw [hP_all]; exact htot
  let l₁ : ℕ := Nat.find hex_med
  have hl₁_gt : 1 / 2 < ∑ v ∈ P l₁, w v := Nat.find_spec hex_med
  have hl₁_pos : 1 ≤ l₁ := by
    by_contra h0
    have hl0 : l₁ = 0 := by omega
    have hP0 : P 0 = {r₀} := by
      ext v
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.le_zero, lvl]
      rw [(hconn r₀ v).dist_eq_zero_iff, eq_comm]
    rw [hl0, hP0, Finset.sum_singleton] at hl₁_gt
    linarith [hmax r₀]
  have hP_prev : ∑ v ∈ P (l₁ - 1), w v ≤ 1 / 2 := by
    have hmin := Nat.find_min hex_med (by omega : l₁ - 1 < l₁)
    linarith
  have hQ_lt : ∑ v ∈ Q l₁, w v < 1 / 2 := by
    have hdisj : Disjoint (P l₁) (Q l₁) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : P l₁ ∪ Q l₁ = Finset.univ := by
      ext v
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum : (∑ v ∈ P l₁, w v) + (∑ v ∈ Q l₁, w v) = ∑ v, w v := by
      rw [← Finset.sum_union hdisj, hunion]
    linarith
  let k : ℕ := (P l₁).card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨r₀,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [lvl]⟩⟩
  have hk_le : k ≤ n := by
    calc k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n
  have hQ_card : (Q l₁).card = n - k := by
    have hdisj : Disjoint (P l₁) (Q l₁) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : P l₁ ∪ Q l₁ = Finset.univ := by
      ext v
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  -- Choose right cut `l₂ > l₁` with `|L l₂| + 2 * (l₂ - l₁ - 1) ≤ 2 √(n - k)`.
  have hex_r : ∃ l₂ : ℕ, l₁ < l₂ ∧
      ((L l₂).card : ℝ) + 2 * ((l₂ - l₁ - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n - k : ℕ) := by
    by_cases hnk : n - k = 0
    · have hQ_emp : Q l₁ = ∅ := Finset.card_eq_zero.mp (hQ_card.trans hnk)
      have hL_emp : L (l₁ + 1) = ∅ := by
        ext v; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h
        have : v ∈ Q l₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [hQ_emp] at this; exact Finset.notMem_empty _ this
      refine ⟨l₁ + 1, by omega, ?_⟩
      simp [hL_emp, hnk]
    · have hnk_pos : 1 ≤ n - k := by omega
      have hsum_r : ∑ j ∈ Finset.range (Nat.floor (Real.sqrt (n - k : ℕ)) + 1),
          (L (l₁ + 1 + j)).card ≤ n - k := by
        rw [← hQ_card, ← Finset.card_biUnion]
        · refine Finset.card_le_card fun v hv => ?_
          obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
          have := (Finset.mem_filter.mp hvj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro a _ b _ hab
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (by omega)
      obtain ⟨j, _, hj⟩ := exists_small_level_cut (n - k) hnk_pos (fun j => (L (l₁ + 1 + j)).card)
        hsum_r
      refine ⟨l₁ + 1 + j, by omega, ?_⟩
      have hsub : l₁ + 1 + j - l₁ - 1 = j := by omega
      rw [hsub]; exact hj
  obtain ⟨l₂, hl₂_gt, hl₂_bd⟩ := hex_r
  -- Choose left cut `l₀ : Option ℕ` (`none` if `l₁ < ⌊√k⌋`, else `some l` with `l ≤ l₁`).
  have hex_l : ∃ l₀ : Option ℕ,
      (match l₀ with
        | none => (2 * (l₁ : ℝ) + 1) ≤ 2 * Real.sqrt k
        | some l => l ≤ l₁ ∧ ((L l).card : ℝ) + 2 * ((l₁ - l : ℕ) : ℝ) ≤ 2 * Real.sqrt k) := by
    let t := Nat.floor (Real.sqrt k)
    by_cases hlt : l₁ < t
    · refine ⟨none, ?_⟩
      have ht_le : (t : ℝ) ≤ Real.sqrt k := Nat.floor_le (Real.sqrt_nonneg _)
      have hl1_le : (l₁ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hlt
      linarith
    · push Not at hlt
      have hsum_l : ∑ j ∈ Finset.range (t + 1), (L (l₁ - j)).card ≤ k := by
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun v hv => ?_
          obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
          have := (Finset.mem_filter.mp hvj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro a ha b hb hab
          have ha' : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hb' : b ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (by omega)
      obtain ⟨j, hj_le, hj_bd⟩ := exists_small_level_cut k hk_pos (fun j => (L (l₁ - j)).card)
        hsum_l
      refine ⟨some (l₁ - j), by omega, ?_⟩
      have hsub : l₁ - (l₁ - j) = j := by omega
      rw [hsub]; exact hj_bd
  obtain ⟨l₀, hl₀_spec⟩ := hex_l
  -- Define `C_lo`, `Low`, `Mid`, `High`, `C_hi`.
  let C_lo : Finset (Fin n) := match l₀ with | none => ∅ | some l => L l
  let Low : Finset (Fin n) := match l₀ with
    | none => ∅
    | some l => Finset.univ.filter fun v => lvl v < l
  let Mid : Finset (Fin n) := match l₀ with
    | none => Finset.univ.filter fun v => lvl v < l₂
    | some l => Finset.univ.filter fun v => l < lvl v ∧ lvl v < l₂
  let C_hi : Finset (Fin n) := L l₂
  let High : Finset (Fin n) := Finset.univ.filter fun v => l₂ < lvl v
  have hLow_le : ∑ v ∈ Low, w v ≤ 1 / 2 := by
    cases l₀ with
    | none => simp [Low]
    | some l =>
      have hl_le : l ≤ l₁ := hl₀_spec.1
      have hsub : Low ⊆ P (l₁ - 1) := fun v hv => by
        have := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v).trans hP_prev
  have hHigh_le : ∑ v ∈ High, w v ≤ 1 / 2 := by
    have hsub : High ⊆ Q l₁ := fun v hv => by
      have := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v).trans hQ_lt.le)
  have hno_Low_Mid : ∀ u ∈ Low, ∀ v ∈ Mid, ¬ G.Adj u v := by
    cases l₀ with
    | none => intro _ h; exact absurd h (Finset.notMem_empty _)
    | some l =>
      intro u hu v hv huv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have := hadj_lvl u v huv
      omega
  have hno_Low_High : ∀ u ∈ Low, ∀ v ∈ High, ¬ G.Adj u v := by
    cases l₀ with
    | none => intro _ h; exact absurd h (Finset.notMem_empty _)
    | some l =>
      intro u hu v hv huv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have hl_le : l ≤ l₁ := hl₀_spec.1
      have := hadj_lvl u v huv
      omega
  have hno_Mid_High : ∀ u ∈ Mid, ∀ v ∈ High, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' : lvl u < l₂ := by
      cases l₀ with
      | none => exact (Finset.mem_filter.mp hu).2
      | some _ => exact (Finset.mem_filter.mp hu).2.2
    have hv' := (Finset.mem_filter.mp hv).2
    have := hadj_lvl u v huv
    omega
  have hpart5 : ∀ v : Fin n, v ∈ Low ∨ v ∈ C_lo ∨ v ∈ Mid ∨ v ∈ C_hi ∨ v ∈ High := by
    intro v
    cases l₀ with
    | none =>
      simp only [Low, C_lo, Mid, C_hi, High, L, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, false_or]
      omega
    | some l =>
      have hl_le : l ≤ l₁ := hl₀_spec.1
      simp only [Low, C_lo, Mid, C_hi, High, L, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hdisj_LM : Disjoint Low Mid := by
    cases l₀ with
    | none => exact Finset.disjoint_empty_left _
    | some l => exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hdisj_LH : Disjoint Low High := by
    cases l₀ with
    | none => exact Finset.disjoint_empty_left _
    | some l =>
      have hl_le : l ≤ l₁ := hl₀_spec.1
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hdisj_MH : Disjoint Mid High := by
    cases l₀ with
    | none => exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    | some l => exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hdisj_cut : Disjoint (Low ∪ Mid ∪ High) (C_lo ∪ C_hi) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · cases l₀ with
        | none => exact Finset.disjoint_empty_right _
        | some l => exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      · cases l₀ with
        | none => exact Finset.disjoint_empty_left _
        | some l =>
          have hl_le : l ≤ l₁ := hl₀_spec.1
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · cases l₀ with
        | none => exact Finset.disjoint_empty_right _
        | some l => exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      · cases l₀ with
        | none => exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        | some l => exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · cases l₀ with
        | none => exact Finset.disjoint_empty_right _
        | some l =>
          have hl_le : l ≤ l₁ := hl₀_spec.1
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hcut_card : ((C_lo ∪ C_hi).card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt n := by
    have hcl : (C_lo.card : ℝ) ≤ 2 * Real.sqrt k := by
      cases l₀ with
      | none => simp [C_lo]
      | some l =>
        have h1 := hl₀_spec.2
        have h2 : (0 : ℝ) ≤ 2 * ((l₁ - l : ℕ) : ℝ) := by positivity
        linarith
    have hch : (C_hi.card : ℝ) ≤ 2 * Real.sqrt (n - k : ℕ) := by
      have h2 : (0 : ℝ) ≤ 2 * ((l₂ - l₁ - 1 : ℕ) : ℝ) := by positivity
      linarith
    have hun : ((C_lo ∪ C_hi).card : ℝ) ≤ (C_lo.card : ℝ) + (C_hi.card : ℝ) := by
      exact_mod_cast Finset.card_union_le C_lo C_hi
    linarith [two_sqrt_add_le k n hk_le]
  -- Case 1: `w(Mid) ≤ 2 / 3` — pack the three disconnected regions `{Low, Mid, High}` directly!
  by_cases hMid_le : ∑ v ∈ Mid, w v ≤ 2 / 3
  · let parts : Fin 3 → Finset (Fin n) := ![Low, Mid, High]
    let pw : Fin 3 → ℝ := fun i => ∑ v ∈ parts i, w v
    have hpw_nn : ∀ i, 0 ≤ pw i := fun i => Finset.sum_nonneg fun v _ => hw v
    have hpw_le : ∀ i, pw i ≤ 2 / 3 := by
      intro i; fin_cases i
      · exact hLow_le.trans (by norm_num)
      · exact hMid_le
      · exact hHigh_le.trans (by norm_num)
    have hpw_sum : ∑ i : Fin 3, pw i ≤ 1 := by
      rw [Fin.sum_univ_three]
      change (∑ v ∈ Low, w v) + (∑ v ∈ Mid, w v) + (∑ v ∈ High, w v) ≤ 1
      rw [← Finset.sum_union hdisj_LM,
        ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_LH, hdisj_MH⟩)]
      exact (Finset.sum_le_univ_sum_of_nonneg hw).trans hW
    obtain ⟨I, hI_le, hIc_le⟩ :=
      greedy_two_bin_packing pw hpw_nn 1 hpw_sum (by simpa using hpw_le)
    simp only [mul_one] at hI_le hIc_le
    let A := I.biUnion parts
    let B := (Finset.univ \ I).biUnion parts
    let C := C_lo ∪ C_hi
    have hparts_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (parts i) (parts j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · exact hdisj_LM
      · exact hdisj_LH
      · exact hdisj_LM.symm
      · exact hdisj_MH
      · exact hdisj_LH.symm
      · exact hdisj_MH.symm
    have hparts_no : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ parts i, ∀ v ∈ parts j, ¬ G.Adj u v := by
      intro i j hij u hu v hv hab
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · exact hno_Low_Mid u hu v hv hab
      · exact hno_Low_High u hu v hv hab
      · exact hno_Low_Mid v hv u hu hab.symm
      · exact hno_Mid_High u hu v hv hab
      · exact hno_Low_High v hv u hu hab.symm
      · exact hno_Mid_High v hv u hu hab.symm
    have hA_sub : A ⊆ Low ∪ Mid ∪ High := by
      intro v hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      fin_cases i <;> simp_all [parts]
    have hB_sub : B ⊆ Low ∪ Mid ∪ High := by
      intro v hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      fin_cases i <;> simp_all [parts]
    refine ⟨A, B, C, ?_, Disjoint.mono_left hA_sub hdisj_cut, Disjoint.mono_left hB_sub hdisj_cut,
      ?_, ?_, ?_, hcut_card, ?_⟩
    · refine Finset.disjoint_left.mpr fun v hvA hvB => ?_
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvA
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvB
      have hij : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
      exact Finset.disjoint_left.mp (hparts_disj i j hij) hvi hvj
    · ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hpart5 v with hL | hCl | hM | hCh | hH
      · by_cases h0 : (0 : Fin 3) ∈ I
        · exact Or.inl (Or.inl (Finset.mem_biUnion.mpr ⟨0, h0, hL⟩))
        · exact Or.inl (Or.inr (Finset.mem_biUnion.mpr
            ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩, hL⟩))
      · exact Or.inr (Finset.mem_union_left _ hCl)
      · by_cases h1 : (1 : Fin 3) ∈ I
        · exact Or.inl (Or.inl (Finset.mem_biUnion.mpr ⟨1, h1, hM⟩))
        · exact Or.inl (Or.inr (Finset.mem_biUnion.mpr
            ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, hM⟩))
      · exact Or.inr (Finset.mem_union_right _ hCh)
      · by_cases h2 : (2 : Fin 3) ∈ I
        · exact Or.inl (Or.inl (Finset.mem_biUnion.mpr ⟨2, h2, hH⟩))
        · exact Or.inl (Or.inr (Finset.mem_biUnion.mpr
            ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, hH⟩))
    · rw [Finset.sum_biUnion fun i _ j _ hij => hparts_disj i j hij]; exact hI_le
    · rw [Finset.sum_biUnion fun i _ j _ hij => hparts_disj i j hij]; exact hIc_le
    · intro u hu v hv
      obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
      exact hparts_no i j (fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)) u hui v hvj
  -- Case 2: `w(Mid) > 2 / 3` — contract `P l` (if `l₀ = some l`) and apply the Fundamental Cycle
  -- Lemma to `Mid` (with super-root `r₀`).
  push Not at hMid_le
  have hMid_ge3 : 3 ≤ Mid.card := by
    by_contra hlt
    have hcard_le : Mid.card ≤ 2 := by omega
    have hsum_lt : ∑ v ∈ Mid, w v < (Mid.card : ℝ) * (1 / 3) := by
      have hne : Mid.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hMid_le
        linarith
      calc ∑ v ∈ Mid, w v < ∑ _v ∈ Mid, (1 / 3 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne fun v _ => hmax v
        _ = (Mid.card : ℝ) * (1 / 3) := by simp
    have : (Mid.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
    linarith
  have hLH_lt : ∑ v ∈ Low ∪ High, w v < 1 / 3 := by
    have hdisj_M_LH : Disjoint Mid (Low ∪ High) :=
      Finset.disjoint_union_right.mpr ⟨hdisj_LM.symm, hdisj_MH⟩
    have hsum_le : (∑ v ∈ Mid, w v) + (∑ v ∈ Low ∪ High, w v) ≤ 1 := by
      rw [← Finset.sum_union hdisj_M_LH]
      exact (Finset.sum_le_univ_sum_of_nonneg hw).trans hW
    linarith
  -- Helper: from a `(2/3, 2/3)` separator `(AM, BM, CM)` of `G` on `Mid` with small `|CM|`, combine
  -- with `Low ∪ High` and `C_lo ∪ C_hi`.
  have hcombine : ∀ (AM BM CM : Finset (Fin n)),
      Disjoint AM BM → Disjoint AM CM → Disjoint BM CM → AM ∪ BM ∪ CM = Mid →
      (∑ v ∈ AM, w v) ≤ 2 / 3 → (∑ v ∈ BM, w v) ≤ 2 / 3 →
      ((C_lo ∪ C_hi ∪ CM).card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt n →
      (∀ u ∈ AM, ∀ v ∈ BM, ¬ G.Adj u v) →
      ∃ A B C : Finset (Fin n),
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
        (∑ v ∈ A, w v) ≤ 2 / 3 ∧ (∑ v ∈ B, w v) ≤ 2 / 3 ∧
        (C.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt n ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro AM BM CM hABM hACM hBCM hcovM hAM_le hBM_le hC_bd hnoM
    have hAM_sub : AM ⊆ Mid := hcovM ▸ Finset.subset_union_left.trans Finset.subset_union_left
    have hBM_sub : BM ⊆ Mid := hcovM ▸ Finset.subset_union_right.trans Finset.subset_union_left
    have hCM_sub : CM ⊆ Mid := hcovM ▸ Finset.subset_union_right
    have hsum_ABM : (∑ v ∈ AM, w v) + (∑ v ∈ BM, w v) + (∑ v ∈ Low ∪ High, w v) ≤ 1 := by
      have hd1 : Disjoint (AM ∪ BM) (Low ∪ High) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
            ⟨Disjoint.mono_left hAM_sub hdisj_LM.symm, Disjoint.mono_left hAM_sub hdisj_MH⟩,
          Finset.disjoint_union_right.mpr
            ⟨Disjoint.mono_left hBM_sub hdisj_LM.symm, Disjoint.mono_left hBM_sub hdisj_MH⟩⟩
      rw [← Finset.sum_union hABM, ← Finset.sum_union hd1]
      exact (Finset.sum_le_univ_sum_of_nonneg hw).trans hW
    have hpick : ∀ (X Y : Finset (Fin n)), X ⊆ Mid → Y ⊆ Mid →
        Disjoint X Y → Disjoint X CM → Disjoint Y CM → X ∪ Y ∪ CM = Mid →
        (∑ v ∈ X, w v) ≤ (∑ v ∈ Y, w v) → (∑ v ∈ Y, w v) ≤ 2 / 3 →
        (∑ v ∈ X, w v) + (∑ v ∈ Y, w v) + (∑ v ∈ Low ∪ High, w v) ≤ 1 →
        (∀ u ∈ X, ∀ v ∈ Y, ¬ G.Adj u v) →
        ∃ A B C : Finset (Fin n),
          Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
          (∑ v ∈ A, w v) ≤ 2 / 3 ∧ (∑ v ∈ B, w v) ≤ 2 / 3 ∧
          (C.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt n ∧
          ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
      intro X Y hXM hYM hXY hXCM hYCM hcovXY hXleY hY_le htot_sum hnoXY
      let A := X ∪ (Low ∪ High)
      let B := Y
      let C := C_lo ∪ C_hi ∪ CM
      have hdisj_X_LH : Disjoint X (Low ∪ High) :=
        Finset.disjoint_union_right.mpr
          ⟨Disjoint.mono_left hXM hdisj_LM.symm, Disjoint.mono_left hXM hdisj_MH⟩
      have hdisj_Y_LH : Disjoint Y (Low ∪ High) :=
        Finset.disjoint_union_right.mpr
          ⟨Disjoint.mono_left hYM hdisj_LM.symm, Disjoint.mono_left hYM hdisj_MH⟩
      have hdisj_CM_LH : Disjoint CM (Low ∪ High) :=
        Finset.disjoint_union_right.mpr
          ⟨Disjoint.mono_left hCM_sub hdisj_LM.symm, Disjoint.mono_left hCM_sub hdisj_MH⟩
      have hdisj_A_cut : Disjoint A (C_lo ∪ C_hi) := by
        refine Disjoint.mono_left ?_ hdisj_cut
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hXM h1))
        · rcases Finset.mem_union.mp h2 with hL | hH
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
          · exact Finset.mem_union_right _ hH
      have hdisj_B_cut : Disjoint B (C_lo ∪ C_hi) :=
        Disjoint.mono_left (fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ (hYM hv)))
          hdisj_cut
      refine ⟨A, B, C, Finset.disjoint_union_left.mpr ⟨hXY, hdisj_Y_LH.symm⟩,
        Finset.disjoint_union_right.mpr
          ⟨hdisj_A_cut, Finset.disjoint_union_left.mpr ⟨hXCM, hdisj_CM_LH.symm⟩⟩,
        Finset.disjoint_union_right.mpr ⟨hdisj_B_cut, hYCM⟩, ?_, ?_, hY_le, hC_bd, ?_⟩
      · ext v
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, C]
        rcases hpart5 v with hL | hCl | hM | hCh | hH
        · exact Or.inl (Or.inl (Or.inr (Or.inl hL)))
        · exact Or.inr (Or.inl (Or.inl hCl))
        · rw [← hcovXY] at hM
          rcases Finset.mem_union.mp hM with hXYv | hCMv
          · rcases Finset.mem_union.mp hXYv with hXv | hYv
            · exact Or.inl (Or.inl (Or.inl hXv))
            · exact Or.inl (Or.inr hYv)
          · exact Or.inr (Or.inr hCMv)
        · exact Or.inr (Or.inl (Or.inr hCh))
        · exact Or.inl (Or.inl (Or.inr (Or.inr hH)))
      · rw [Finset.sum_union hdisj_X_LH]; linarith
      · intro u hu v hv hab
        rcases Finset.mem_union.mp hu with hXu | hLHu
        · exact hnoXY u hXu v hv hab
        · rcases Finset.mem_union.mp hLHu with hLu | hHu
          · exact hno_Low_Mid u hLu v (hYM hv) hab
          · exact hno_Mid_High v (hYM hv) u hHu hab.symm
    by_cases hle : ∑ v ∈ AM, w v ≤ ∑ v ∈ BM, w v
    · exact hpick AM BM hAM_sub hBM_sub hABM hACM hBCM hcovM hle hBM_le hsum_ABM hnoM
    · exact hpick BM AM hBM_sub hAM_sub hABM.symm hBCM hACM
        (by rw [Finset.union_comm BM AM]; exact hcovM)
        (le_of_not_ge hle) hAM_le (by linarith) (fun u hu v hv hab => hnoM v hv u hu hab.symm)
  -- Now construct the middle graph `G_M` depending on whether `l₀` is `none` or `some l`.
  cases l₀ with
  | none =>
    -- `Mid = {v | lvl v < l₂}`, contains `r₀`, connected with BFS tree of radius `≤ l₂ - 1`.
    have hr0_Mid : r₀ ∈ Mid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [lvl, SimpleGraph.dist_self]
      omega
    let eM : {v : Fin n // v ∈ Mid} ≃ Fin Mid.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let GM : SimpleGraph (Fin Mid.card) := G.comap fun x => (eM.symm x).val
    have hGM_pl : IsPlanarGraph GM :=
      isPlanarGraph_of_emb
        ⟨fun x => (eM.symm x).val, fun a b h => eM.symm.injective (Subtype.ext h)⟩
        (fun _ _ hab => hab) hG
    let rM : Fin Mid.card := eM ⟨r₀, hr0_Mid⟩
    have hGM_dist : ∀ x : Fin Mid.card,
        ∃ p : GM.Walk rM x, p.length = lvl (eM.symm x).val := by
      intro x
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r₀ (eM.symm x).val
      have hp_in_Mid : ∀ u ∈ p.support, u ∈ Mid := by
        intro u hu
        have hlen_u : lvl u ≤ p.length := by
          have h1 : lvl u ≤ (p.takeUntil u hu).length := SimpleGraph.dist_le (p.takeUntil u hu)
          have h2 : (p.takeUntil u hu).length ≤ p.length := by
            have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hu)
            rw [SimpleGraph.Walk.length_append] at this; omega
          exact h1.trans h2
        have hx_lt : lvl (eM.symm x).val < l₂ := (Finset.mem_filter.mp (eM.symm x).property).2
        have hp' : p.length = lvl (eM.symm x).val := hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      let p_ind := p.induce (Mid : Set (Fin n)) hp_in_Mid
      let iso : (G.induce (Mid : Set (Fin n))) →g GM :=
        { toFun := eM
          map_rel' := fun {a b} h => by
            change G.Adj (eM.symm (eM a)).val (eM.symm (eM b)).val
            simp only [Equiv.symm_apply_apply]
            exact h }
      refine ⟨(p_ind.map iso).copy rfl (eM.apply_symm_apply x), ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map,
        SimpleGraph.Walk.length_induce, hp]
    have hGM_conn : GM.Connected := by
      have : Nonempty (Fin Mid.card) := ⟨rM⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨pa, _⟩ := hGM_dist a
      obtain ⟨pb, _⟩ := hGM_dist b
      exact ⟨pa.reverse.append pb⟩
    obtain ⟨TM, hTM_le, hTM_tree, hTM_dist⟩ := exists_bfs_tree_of_connected GM hGM_conn rM
    have hTM_R : ∀ x : Fin Mid.card, TM.dist rM x ≤ l₂ - 1 := by
      intro x
      rw [hTM_dist x]
      obtain ⟨p, hp⟩ := hGM_dist x
      have hx_lt : lvl (eM.symm x).val < l₂ := (Finset.mem_filter.mp (eM.symm x).property).2
      have := SimpleGraph.dist_le p
      omega
    let wM : Fin Mid.card → ℝ := fun x => w (eM.symm x).val
    have hwM_sum : ∑ x : Fin Mid.card, wM x ≤ 1 := by
      have hbi : (∑ x : Fin Mid.card, wM x) = ∑ v ∈ Mid, w v :=
        Finset.sum_bij (fun x _ => (eM.symm x).val) (fun x _ => (eM.symm x).property)
          (fun _ _ _ _ h => eM.symm.injective (Subtype.ext h))
          (fun v hv => ⟨eM ⟨v, hv⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [hbi]
      exact (Finset.sum_le_univ_sum_of_nonneg hw).trans hW
    obtain ⟨A', B', C', hAB', hAC', hBC', hcov', hA'w, hB'w, hC'_card, _, hno'⟩ :=
      fundamental_cycle_separator hMid_ge3 GM hGM_pl hGM_conn TM hTM_le hTM_tree rM (l₂ - 1) hTM_R
        wM (fun x => hw _) hwM_sum (fun x => hmax _)
    let f_img : Fin Mid.card → Fin n := fun x => (eM.symm x).val
    have hf_inj : Function.Injective f_img := fun a b h => eM.symm.injective (Subtype.ext h)
    have hdisj_img : ∀ X Y : Finset (Fin Mid.card), Disjoint X Y →
        Disjoint (X.image f_img) (Y.image f_img) := fun X Y hXY =>
      Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp hXY ha (hf_inj hab.symm ▸ hb)
    have hsum_img : ∀ X : Finset (Fin Mid.card), ∑ v ∈ X.image f_img, w v = ∑ x ∈ X, wM x :=
      fun X => Finset.sum_image fun _ _ _ _ h => hf_inj h
    refine hcombine (A'.image f_img) (B'.image f_img) (C'.image f_img)
      (hdisj_img _ _ hAB') (hdisj_img _ _ hAC') (hdisj_img _ _ hBC') ?_
      (by rw [hsum_img]; exact hA'w) (by rw [hsum_img]; exact hB'w) ?_ ?_
    · ext v
      simp only [Finset.mem_union, Finset.mem_image, f_img]
      constructor
      · rintro ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) <;> exact (eM.symm x).property
      · intro hv
        have hm : eM ⟨v, hv⟩ ∈ A' ∪ B' ∪ C' := by rw [hcov']; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hm with h1 | h3
        · rcases Finset.mem_union.mp h1 with h1' | h2'
          · exact Or.inl (Or.inl ⟨eM ⟨v, hv⟩, h1', by simp⟩)
          · exact Or.inl (Or.inr ⟨eM ⟨v, hv⟩, h2', by simp⟩)
        · exact Or.inr ⟨eM ⟨v, hv⟩, h3, by simp⟩
    · have hl0_bd : 2 * (l₁ : ℝ) + 1 ≤ 2 * Real.sqrt k := hl₀_spec
      have hC_un : (C_lo ∪ C_hi ∪ C'.image f_img).card ≤ C_hi.card + C'.card := by
        change (∅ ∪ C_hi ∪ C'.image f_img).card ≤ C_hi.card + C'.card
        rw [Finset.empty_union]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      have hcast_un : ((C_lo ∪ C_hi ∪ C'.image f_img).card : ℝ) ≤
          (C_hi.card : ℝ) + (C'.card : ℝ) := by exact_mod_cast hC_un
      have hC'_real : (C'.card : ℝ) ≤ 2 * ((l₂ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hC'_card
      have hl2_eq : ((l₂ - 1 : ℕ) : ℝ) = (l₁ : ℝ) + ((l₂ - l₁ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : l₂ - 1 = l₁ + (l₂ - l₁ - 1))
      linarith [two_sqrt_add_le k n hk_le]
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact hno' a ha b hb huv
  | some l =>
    -- Contract the connected ball `P l` into `r₀`, then induce on `insert r₀ Mid`.
    have hl_le : l ≤ l₁ := hl₀_spec.1
    have hl_bd : ((L l).card : ℝ) + 2 * ((l₁ - l : ℕ) : ℝ) ≤ 2 * Real.sqrt k := hl₀_spec.2
    have hr0_Pl : r₀ ∈ P l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [lvl]⟩
    have hPl_conn : (G.induce (P l : Set (Fin n))).Connected := by
      have : Nonempty {v : Fin n // v ∈ P l} := ⟨⟨r₀, hr0_Pl⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hreach_r : ∀ x : {v : Fin n // v ∈ P l},
          (G.induce (P l : Set (Fin n))).Reachable ⟨r₀, hr0_Pl⟩ x := by
        intro x
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r₀ x.val
        have hp_in : ∀ u ∈ p.support, u ∈ P l := by
          intro u hu
          have h1 : lvl u ≤ (p.takeUntil u hu).length := SimpleGraph.dist_le (p.takeUntil u hu)
          have h2 : (p.takeUntil u hu).length ≤ p.length := by
            have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hu)
            rw [SimpleGraph.Walk.length_append] at this; omega
          have hx : lvl x.val ≤ l := (Finset.mem_filter.mp x.property).2
          have hp' : p.length = lvl x.val := hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact ⟨p.induce (P l : Set (Fin n)) hp_in⟩
      exact (hreach_r a).symm.trans (hreach_r b)
    let Gc : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b =>
      a ∉ (P l).erase r₀ ∧ b ∉ (P l).erase r₀ ∧
      (G.Adj a b ∨ (a = r₀ ∧ ∃ s ∈ P l, G.Adj s b) ∨ (b = r₀ ∧ ∃ s ∈ P l, G.Adj a s))
    have hGc_pl : IsPlanarGraph Gc :=
      isPlanarGraph_contractConnectedSet G (P l) r₀ hr0_Pl hPl_conn hG
    let M0 : Finset (Fin n) := insert r₀ Mid
    have hr0_not_Mid : r₀ ∉ Mid := by
      intro h
      have h1 := (Finset.mem_filter.mp h).2.1
      have h0 : lvl r₀ = 0 := SimpleGraph.dist_self
      omega
    have hM0_ge3 : 3 ≤ M0.card := by
      rw [Finset.card_insert_of_notMem hr0_not_Mid]; omega
    let eM : {v : Fin n // v ∈ M0} ≃ Fin M0.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let GM : SimpleGraph (Fin M0.card) := Gc.comap fun x => (eM.symm x).val
    have hGM_pl : IsPlanarGraph GM :=
      isPlanarGraph_of_emb
        ⟨fun x => (eM.symm x).val, fun a b h => eM.symm.injective (Subtype.ext h)⟩
        (fun _ _ hab => hab) hGc_pl
    let rM : Fin M0.card := eM ⟨r₀, Finset.mem_insert_self _ _⟩
    -- Every `v ∈ Mid` has a `GM`-walk from `rM` of length `lvl v - l ≤ l₂ - l - 1`.
    have hGM_dist : ∀ x : Fin M0.card,
        ∃ p : GM.Walk rM x, p.length ≤ l₂ - l - 1 := by
      intro x
      have hM_walk : ∀ (d : ℕ) (v : Fin n) (hv : v ∈ M0), lvl v = l + d →
          ∃ p : GM.Walk rM (eM ⟨v, hv⟩), p.length ≤ d := by
        intro d
        induction d with
        | zero =>
          intro v hv hlv
          rcases Finset.mem_insert.mp hv with rfl | hvM
          · exact ⟨.nil, Nat.le_refl _⟩
          · have hgt := (Finset.mem_filter.mp hvM).2.1
            omega
        | succ d ih =>
          intro v hv hlv
          have hv_ne : v ≠ r₀ := fun h => by
            subst h; simp only [lvl, SimpleGraph.dist_self] at hlv; omega
          have hv_Mid : v ∈ Mid := (Finset.mem_insert.mp hv).resolve_left hv_ne
          have hv_notPl : v ∉ (P l).erase r₀ := by
            intro h
            have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
            omega
          obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist r₀ v
          have hq' : q.length = lvl v := hq
          cases hqr : q.reverse with
          | nil => exact absurd rfl hv_ne
          | @cons _ u _ hvu q' =>
            have hlu : lvl u = l + d := by
              have hlen_q : q.length = q'.length + 1 := by
                have := congrArg SimpleGraph.Walk.length hqr
                simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
                exact this
              have hu_le : lvl u ≤ q'.length := by
                simpa [SimpleGraph.Walk.length_reverse, lvl] using SimpleGraph.dist_le q'.reverse
              have hv_le := hadj_lvl u v hvu.symm
              omega
            by_cases hd0 : d = 0
            · subst hd0
              have hu_Pl : u ∈ P l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              have hadj_Gc : Gc.Adj r₀ v := by
                rw [SimpleGraph.fromRel_adj]
                exact ⟨hv_ne.symm, Or.inl ⟨Finset.notMem_erase _ _, hv_notPl,
                  Or.inr (Or.inl ⟨rfl, u, hu_Pl, hvu.symm⟩)⟩⟩
              have hadj_GM : GM.Adj rM (eM ⟨v, hv⟩) := by
                change Gc.Adj (eM.symm rM).val (eM.symm (eM ⟨v, hv⟩)).val
                simpa only [rM, Equiv.symm_apply_apply] using hadj_Gc
              exact ⟨SimpleGraph.Walk.cons hadj_GM .nil, le_rfl⟩
            · have hv_lt : lvl v < l₂ := (Finset.mem_filter.mp hv_Mid).2.2
              have hu_Mid : u ∈ Mid :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              have hu_M0 : u ∈ M0 := Finset.mem_insert_of_mem hu_Mid
              have hu_notPl : u ∉ (P l).erase r₀ := by
                intro h
                have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
                omega
              obtain ⟨pu, hpu⟩ := ih u hu_M0 hlu
              have hadj_Gc : Gc.Adj u v := by
                rw [SimpleGraph.fromRel_adj]
                exact ⟨G.ne_of_adj hvu.symm, Or.inl ⟨hu_notPl, hv_notPl, Or.inl hvu.symm⟩⟩
              have hadj_GM : GM.Adj (eM ⟨u, hu_M0⟩) (eM ⟨v, hv⟩) := by
                change Gc.Adj (eM.symm (eM ⟨u, hu_M0⟩)).val (eM.symm (eM ⟨v, hv⟩)).val
                simpa only [Equiv.symm_apply_apply] using hadj_Gc
              exact ⟨pu.concat hadj_GM, by rw [SimpleGraph.Walk.length_concat]; omega⟩
      by_cases hxr : eM.symm x = ⟨r₀, Finset.mem_insert_self _ _⟩
      · have hxeq : x = rM := by rw [← eM.apply_symm_apply x, hxr]
        subst hxeq
        exact ⟨.nil, Nat.zero_le _⟩
      · have hx_Mid : (eM.symm x).val ∈ Mid :=
          (Finset.mem_insert.mp (eM.symm x).property).resolve_left
            fun h => hxr (Subtype.ext h)
        have hxl : l < lvl (eM.symm x).val ∧ lvl (eM.symm x).val < l₂ :=
          (Finset.mem_filter.mp hx_Mid).2
        obtain ⟨p, hp⟩ := hM_walk (lvl (eM.symm x).val - l) (eM.symm x).val (eM.symm x).property
          (by omega)
        exact ⟨p.copy rfl (eM.apply_symm_apply x), by rw [SimpleGraph.Walk.length_copy]; omega⟩
    have hGM_conn : GM.Connected := by
      have : Nonempty (Fin M0.card) := ⟨rM⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨pa, _⟩ := hGM_dist a
      obtain ⟨pb, _⟩ := hGM_dist b
      exact ⟨pa.reverse.append pb⟩
    obtain ⟨TM, hTM_le, hTM_tree, hTM_dist⟩ := exists_bfs_tree_of_connected GM hGM_conn rM
    have hTM_R : ∀ x : Fin M0.card, TM.dist rM x ≤ l₂ - l - 1 := by
      intro x
      rw [hTM_dist x]
      obtain ⟨p, hp⟩ := hGM_dist x
      exact (SimpleGraph.dist_le p).trans hp
    -- Weight `0` on `rM` and `w v` on `v ∈ Mid`.
    let wM : Fin M0.card → ℝ := fun x => if x = rM then 0 else w (eM.symm x).val
    have hwM_nn : ∀ x, 0 ≤ wM x := fun x => by dsimp [wM]; split_ifs <;> [norm_num; exact hw _]
    have hwM_max : ∀ x, wM x < 1 / 3 := fun x => by
      dsimp [wM]; split_ifs <;> [norm_num; exact hmax _]
    have hwM_sum : ∑ x : Fin M0.card, wM x ≤ 1 := by
      have hbi : (∑ x ∈ Finset.univ.erase rM, wM x) = ∑ v ∈ Mid, w v :=
        Finset.sum_bij (fun x _ => (eM.symm x).val)
          (fun x hx => (Finset.mem_insert.mp (eM.symm x).property).resolve_left fun h =>
            (Finset.ne_of_mem_erase hx) (by
              have : eM.symm x = ⟨r₀, Finset.mem_insert_self _ _⟩ := Subtype.ext h
              rw [← eM.apply_symm_apply x, this]))
          (fun _ _ _ _ h => eM.symm.injective (Subtype.ext h))
          (fun v hv => ⟨eM ⟨v, Finset.mem_insert_of_mem hv⟩,
            Finset.mem_erase.mpr ⟨fun h => by
              have hv0 : v = r₀ := by
                simpa [rM] using congrArg (fun z => (eM.symm z).val) h
              exact hr0_not_Mid (hv0 ▸ hv), Finset.mem_univ _⟩, by simp⟩)
          (fun x hx => by simp only [wM, ite_eq_right (Finset.ne_of_mem_erase hx)])
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rM), hbi]
      have hr0_w : wM rM = 0 := by simp [wM]
      rw [hr0_w, zero_add]
      exact (Finset.sum_le_univ_sum_of_nonneg hw).trans hW
    obtain ⟨A', B', C', hAB', hAC', hBC', hcov', hA'w, hB'w, _, hC'_er, hno'⟩ :=
      fundamental_cycle_separator hM0_ge3 GM hGM_pl hGM_conn TM hTM_le hTM_tree rM (l₂ - l - 1)
        hTM_R wM hwM_nn hwM_sum hwM_max
    let f_img : Fin M0.card → Fin n := fun x => (eM.symm x).val
    have hf_inj : Function.Injective f_img := fun a b h => eM.symm.injective (Subtype.ext h)
    have hdisj_img : ∀ X Y : Finset (Fin M0.card), Disjoint X Y →
        Disjoint (X.image f_img) (Y.image f_img) := fun X Y hXY =>
      Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp hXY ha (hf_inj hab.symm ▸ hb)
    have hsum_er : ∀ X : Finset (Fin M0.card),
        ∑ v ∈ (X.erase rM).image f_img, w v = ∑ x ∈ X, wM x := by
      intro X
      rw [Finset.sum_image fun _ _ _ _ h => hf_inj h]
      by_cases hr : rM ∈ X
      · rw [← Finset.add_sum_erase _ _ hr]
        have h0 : wM rM = 0 := by simp [wM]
        rw [h0, zero_add]
        exact Finset.sum_congr rfl fun x hx => by
          simp only [wM, ite_eq_right (Finset.ne_of_mem_erase hx), f_img]
      · rw [Finset.erase_eq_of_notMem hr]
        exact Finset.sum_congr rfl fun x hx => by
          have hne : x ≠ rM := fun h => hr (h ▸ hx)
          simp only [wM, ite_eq_right hne, f_img]
    refine hcombine ((A'.erase rM).image f_img) ((B'.erase rM).image f_img)
      ((C'.erase rM).image f_img)
      (hdisj_img _ _ (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hAB'))
      (hdisj_img _ _ (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hAC'))
      (hdisj_img _ _ (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hBC'))
      ?_ (by rw [hsum_er]; exact hA'w) (by rw [hsum_er]; exact hB'w) ?_ ?_
    · ext v
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, f_img]
      constructor
      · rintro ((⟨x, ⟨hxne, _⟩, rfl⟩ | ⟨x, ⟨hxne, _⟩, rfl⟩) | ⟨x, ⟨hxne, _⟩, rfl⟩)
        all_goals
          exact (Finset.mem_insert.mp (eM.symm x).property).resolve_left fun h =>
            hxne (by
              have : eM.symm x = ⟨r₀, Finset.mem_insert_self _ _⟩ := Subtype.ext h
              rw [← eM.apply_symm_apply x, this])
      · intro hv
        let x := eM ⟨v, Finset.mem_insert_of_mem hv⟩
        have hxne : x ≠ rM := fun h => by
          have hv0 : v = r₀ := by
            simpa [x, rM] using congrArg (fun z => (eM.symm z).val) h
          exact hr0_not_Mid (hv0 ▸ hv)
        have hm : x ∈ A' ∪ B' ∪ C' := by rw [hcov']; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hm with h1 | h3
        · rcases Finset.mem_union.mp h1 with h1' | h2'
          · exact Or.inl (Or.inl ⟨x, ⟨hxne, h1'⟩, by simp [x]⟩)
          · exact Or.inl (Or.inr ⟨x, ⟨hxne, h2'⟩, by simp [x]⟩)
        · exact Or.inr ⟨x, ⟨hxne, h3⟩, by simp [x]⟩
    · have hC_un : (C_lo ∪ C_hi ∪ (C'.erase rM).image f_img).card ≤
          C_lo.card + C_hi.card + (C'.erase rM).card :=
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le))
      have hcast_un : ((C_lo ∪ C_hi ∪ (C'.erase rM).image f_img).card : ℝ) ≤
          (C_lo.card : ℝ) + (C_hi.card : ℝ) + ((C'.erase rM).card : ℝ) := by exact_mod_cast hC_un
      have hC'_real : ((C'.erase rM).card : ℝ) ≤ 2 * ((l₂ - l - 1 : ℕ) : ℝ) := by
        exact_mod_cast hC'_er
      have hsplit_len : ((l₂ - l - 1 : ℕ) : ℝ) =
          ((l₁ - l : ℕ) : ℝ) + ((l₂ - l₁ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : l₂ - l - 1 = (l₁ - l) + (l₂ - l₁ - 1))
      have hClo_card : (C_lo.card : ℝ) = ((L l).card : ℝ) := rfl
      linarith [two_sqrt_add_le k n hk_le]
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hane, haA⟩ := Finset.mem_erase.mp ha
      obtain ⟨hbne, hbB⟩ := Finset.mem_erase.mp hb
      have haMid : (eM.symm a).val ∈ Mid :=
        (Finset.mem_insert.mp (eM.symm a).property).resolve_left fun h => hane (by
          have : eM.symm a = ⟨r₀, Finset.mem_insert_self _ _⟩ := Subtype.ext h
          rw [← eM.apply_symm_apply a, this])
      have hbMid : (eM.symm b).val ∈ Mid :=
        (Finset.mem_insert.mp (eM.symm b).property).resolve_left fun h => hbne (by
          have : eM.symm b = ⟨r₀, Finset.mem_insert_self _ _⟩ := Subtype.ext h
          rw [← eM.apply_symm_apply b, this])
      have haNotPl : (eM.symm a).val ∉ (P l).erase r₀ := by
        intro h
        have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
        have h2 := (Finset.mem_filter.mp haMid).2.1
        omega
      have hbNotPl : (eM.symm b).val ∉ (P l).erase r₀ := by
        intro h
        have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
        have h2 := (Finset.mem_filter.mp hbMid).2.1
        omega
      have hadj_Gc : Gc.Adj (eM.symm a).val (eM.symm b).val :=
        (SimpleGraph.fromRel_adj _ _ _).mpr
          ⟨G.ne_of_adj huv, Or.inl ⟨haNotPl, hbNotPl, Or.inl huv⟩⟩
      exact hno' a haA b hbB hadj_Gc

/-- **Lipton–Tarjan Planar Separator Theorem** (`Theorem partitionthm1`, `prelims.tex:153-156`):
every planar graph `G` on `n` vertices with nonnegative vertex weights summing to at most `1`
admits a partition `(A, B, C)` with `w(A) ≤ 2/3`, `w(B) ≤ 2/3`, `|C| ≤ 2 √2 √n`, and no edge
joining `A` to `B` (equivalently every path from `A` to `B` meets `C`). -/
theorem liptonTarjan_separator {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsPlanarGraph G)
    (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) (hW : ∑ v, w v ≤ 1) :
    ∃ A B C : Finset (Fin n),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
      (∑ v ∈ A, w v) ≤ 2 / 3 ∧ (∑ v ∈ B, w v) ≤ 2 / 3 ∧
      (C.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt n ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- Small case: `n ≤ 8` ⇒ `C = Finset.univ` has `n ≤ 2 √2 √n`.
    by_cases hsmall : n ≤ 8
    · refine ⟨∅, ∅, Finset.univ, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
        Finset.disjoint_empty_left _, by simp, by simp; norm_num, by simp; norm_num, ?_,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
      rw [Finset.card_univ, Fintype.card_fin]
      have hsq : ((n : ℝ)) ^ 2 ≤ (2 * Real.sqrt 2 * Real.sqrt n) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        have hn8 : (n : ℝ) ≤ 8 := by exact_mod_cast hsmall
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    push Not at hsmall
    -- Heavy vertex case: `∃ v, 1 / 3 ≤ w v` ⇒ `C = {v}`, `A = univ \ {v}`, `B = ∅`.
    by_cases hheavy : ∃ v : Fin n, 1 / 3 ≤ w v
    · obtain ⟨v, hv⟩ := hheavy
      refine ⟨Finset.univ.erase v, ∅, {v}, Finset.disjoint_empty_right _,
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _),
        Finset.disjoint_empty_left _, ?_, ?_, by simp; norm_num, ?_,
        fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
      · ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.notMem_empty, or_false, Finset.mem_singleton, iff_true]; tauto
      · have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
        linarith
      · rw [Finset.card_singleton, Nat.cast_one]
        have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt 2 * Real.sqrt n) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
          have : (9 : ℝ) ≤ n := by exact_mod_cast hsmall
          linarith
        exact le_of_sq_le_sq hsq (by positivity)
    push Not at hheavy
    -- Connected case: apply `liptonTarjan_connected`.
    by_cases hconn : G.Connected
    · exact liptonTarjan_connected hsmall G hG hconn w hw hW hheavy
    -- Disconnected case: pack components if all have weight `≤ 2/3`, else recurse on the unique
    -- heavy component `c` (`|c| < n`).
    let K := G.ConnectedComponent
    let _ : Fintype K := Fintype.ofFinite K
    let compSet : K → Finset (Fin n) :=
      fun c => Finset.univ.filter fun v => G.connectedComponentMk v = c
    let cw : K → ℝ := fun c => ∑ v ∈ compSet c, w v
    have hcomp_disj : ∀ c₁ c₂ : K, c₁ ≠ c₂ → Disjoint (compSet c₁) (compSet c₂) :=
      fun _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hcomp_sum : ∑ c : K, cw c = ∑ v : Fin n, w v := by
      simp only [cw]
      rw [← Finset.sum_biUnion fun c₁ _ c₂ _ h => hcomp_disj c₁ c₂ h]
      congr 1; ext v; simp [compSet]
    by_cases hall : ∀ c : K, cw c ≤ 2 / 3
    · obtain ⟨I, hI_le, hIc_le⟩ :=
        greedy_two_bin_packing cw (fun c => Finset.sum_nonneg fun v _ => hw v) 1
          (hcomp_sum.symm ▸ hW) (by simpa using hall)
      simp only [mul_one] at hI_le hIc_le
      refine ⟨I.biUnion compSet, (Finset.univ \ I).biUnion compSet, ∅, ?_,
        Finset.disjoint_empty_right _, Finset.disjoint_empty_right _, ?_, ?_, ?_,
        by rw [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
      · refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        obtain ⟨c₁, hc₁, h1⟩ := Finset.mem_biUnion.mp hv1
        obtain ⟨c₂, hc₂, h2⟩ := Finset.mem_biUnion.mp hv2
        have hne : c₁ ≠ c₂ := fun h => (Finset.mem_sdiff.mp hc₂).2 (h ▸ hc₁)
        exact Finset.disjoint_left.mp (hcomp_disj c₁ c₂ hne) h1 h2
      · ext v
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.notMem_empty, or_false, iff_true, compSet, Finset.mem_filter]
        by_cases hv : G.connectedComponentMk v ∈ I
        · exact Or.inl ⟨G.connectedComponentMk v, hv, rfl⟩
        · exact Or.inr ⟨G.connectedComponentMk v, hv, rfl⟩
      · rw [Finset.sum_biUnion fun c₁ _ c₂ _ h => hcomp_disj c₁ c₂ h]; exact hI_le
      · rw [Finset.sum_biUnion fun c₁ _ c₂ _ h => hcomp_disj c₁ c₂ h]; exact hIc_le
      · intro u hu v hv huv
        obtain ⟨c₁, hc₁, hu1⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨c₂, hc₂, hv2⟩ := Finset.mem_biUnion.mp hv
        have heq : c₁ = c₂ :=
          (Finset.mem_filter.mp hu1).2.symm.trans
            ((SimpleGraph.ConnectedComponent.sound huv.reachable).trans
              (Finset.mem_filter.mp hv2).2)
        exact (Finset.mem_sdiff.mp hc₂).2 (heq ▸ hc₁)
    · push Not at hall
      obtain ⟨c, hc_gt⟩ := hall
      let m := (compSet c).card
      have hm_lt : m < n := by
        by_contra hge
        have hge' : n ≤ (compSet c).card := by omega
        have hall_eq : compSet c = Finset.univ :=
          Finset.eq_univ_of_card _ (le_antisymm (by
            simpa [Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ (compSet c)))
            (by simpa [Fintype.card_fin] using hge'))
        apply hconn
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        refine SimpleGraph.Connected.mk fun u v => ?_
        have hu' : u ∈ compSet c := hall_eq ▸ Finset.mem_univ u
        have hv' : v ∈ compSet c := hall_eq ▸ Finset.mem_univ v
        have hu : G.connectedComponentMk u = c := (Finset.mem_filter.mp hu').2
        have hv : G.connectedComponentMk v = c := (Finset.mem_filter.mp hv').2
        exact SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
      let ec : {v : Fin n // v ∈ compSet c} ≃ Fin m :=
        Fintype.equivFinOfCardEq (Fintype.card_coe _)
      let Gc : SimpleGraph (Fin m) := G.comap fun x => (ec.symm x).val
      have hGc_pl : IsPlanarGraph Gc :=
        isPlanarGraph_of_emb
          ⟨fun x => (ec.symm x).val, fun a b h => ec.symm.injective (Subtype.ext h)⟩
          (fun _ _ hab => hab) hG
      let wc : Fin m → ℝ := fun x => w (ec.symm x).val
      have hwc_sum : ∑ x : Fin m, wc x ≤ 1 := by
        have hbi : ∑ x : Fin m, wc x = cw c :=
          Finset.sum_bij (fun x _ => (ec.symm x).val) (fun x _ => (ec.symm x).property)
            (fun _ _ _ _ h => ec.symm.injective (Subtype.ext h))
            (fun v hv => ⟨ec ⟨v, hv⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
        rw [hbi]
        exact (Finset.sum_le_univ_sum_of_nonneg hw).trans hW
      obtain ⟨A', B', C', hAB', hAC', hBC', hcov', hA'w, hB'w, hC'_bd, hno'⟩ :=
        ih m hm_lt Gc hGc_pl wc (fun x => hw _) hwc_sum
      let f_img : Fin m → Fin n := fun x => (ec.symm x).val
      have hf_inj : Function.Injective f_img := fun a b h => ec.symm.injective (Subtype.ext h)
      have hdisj_img : ∀ X Y : Finset (Fin m), Disjoint X Y →
          Disjoint (X.image f_img) (Y.image f_img) := fun X Y hXY =>
        Finset.disjoint_left.mpr fun z h1 h2 => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
          exact Finset.disjoint_left.mp hXY ha (hf_inj hab.symm ▸ hb)
      have hsum_img : ∀ X : Finset (Fin m), ∑ v ∈ X.image f_img, w v = ∑ x ∈ X, wc x :=
        fun X => Finset.sum_image fun _ _ _ _ h => hf_inj h
      let R := Finset.univ \ compSet c
      have hR_lt : ∑ v ∈ R, w v < 1 / 3 := by
        have hsum := Finset.sum_sdiff (Finset.subset_univ (compSet c)) (f := w)
        dsimp [cw] at hc_gt
        linarith
      have hC_final : ((C'.image f_img).card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt n := by
        rw [Finset.card_image_of_injective _ hf_inj]
        calc (C'.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt m := hC'_bd
          _ ≤ 2 * Real.sqrt 2 * Real.sqrt n := by gcongr
      have hmerge : ∀ (X Y : Finset (Fin m)),
          Disjoint X Y → Disjoint X C' → Disjoint Y C' → X ∪ Y ∪ C' = Finset.univ →
          (∑ x ∈ X, wc x) ≤ (∑ x ∈ Y, wc x) → (∑ x ∈ Y, wc x) ≤ 2 / 3 →
          (∀ u ∈ X, ∀ v ∈ Y, ¬ Gc.Adj u v) →
          ∃ A B C : Finset (Fin n),
            Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
            (∑ v ∈ A, w v) ≤ 2 / 3 ∧ (∑ v ∈ B, w v) ≤ 2 / 3 ∧
            (C.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt n ∧
            ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
        intro X Y hXY hXC hYC hcovXY hXleY hY_le hnoXY
        have hsub_c : ∀ Z : Finset (Fin m), Z.image f_img ⊆ compSet c := fun Z v hv => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact (ec.symm x).property
        have hdisj_R : ∀ Z : Finset (Fin m), Disjoint (Z.image f_img) R := fun Z =>
          Disjoint.mono_left (hsub_c Z) Finset.disjoint_sdiff
        have hXY_sum : (∑ x ∈ X, wc x) + (∑ x ∈ Y, wc x) + (∑ v ∈ R, w v) ≤ 1 := by
          have h1 : (∑ x ∈ X, wc x) + (∑ x ∈ Y, wc x) ≤ cw c := by
            rw [← hsum_img X, ← hsum_img Y, ← Finset.sum_union (hdisj_img X Y hXY)]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.union_subset (hsub_c X) (hsub_c Y)) fun v _ _ => hw v
          have h2 := Finset.sum_sdiff (Finset.subset_univ (compSet c)) (f := w)
          dsimp [cw] at h1; linarith
        refine ⟨X.image f_img ∪ R, Y.image f_img, C'.image f_img,
          Finset.disjoint_union_left.mpr ⟨hdisj_img X Y hXY, (hdisj_R Y).symm⟩,
          Finset.disjoint_union_left.mpr ⟨hdisj_img X C' hXC, (hdisj_R C').symm⟩,
          hdisj_img Y C' hYC, ?_, ?_, by rw [hsum_img]; exact hY_le, hC_final, ?_⟩
        · ext v
          simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hv : v ∈ compSet c
          · have hm : ec ⟨v, hv⟩ ∈ X ∪ Y ∪ C' := by rw [hcovXY]; exact Finset.mem_univ _
            rcases Finset.mem_union.mp hm with h1 | h3
            · rcases Finset.mem_union.mp h1 with h1' | h2'
              · exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨_, h1', by simp [f_img]⟩)))
              · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨_, h2', by simp [f_img]⟩))
            · exact Or.inr (Finset.mem_image.mpr ⟨_, h3, by simp [f_img]⟩)
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)))
        · rw [Finset.sum_union (hdisj_R X), hsum_img]; linarith
        · intro u hu v hv hab
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
          rcases Finset.mem_union.mp hu with hXu | hRu
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hXu
            exact hnoXY a ha b hb hab
          · have huc : u ∉ compSet c := (Finset.mem_sdiff.mp hRu).2
            have hbc : G.connectedComponentMk (f_img b) = c :=
              (Finset.mem_filter.mp (ec.symm b).property).2
            have huc' : G.connectedComponentMk u = c :=
              (SimpleGraph.ConnectedComponent.sound hab.reachable).trans hbc
            exact huc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc'⟩)
      by_cases hle : ∑ x ∈ A', wc x ≤ ∑ x ∈ B', wc x
      · exact hmerge A' B' hAB' hAC' hBC' hcov' hle hB'w hno'
      · exact hmerge B' A' hAB'.symm hBC' hAC' (by rw [Finset.union_comm B' A']; exact hcov')
          (le_of_not_ge hle) hA'w (fun u hu v hv hab => hno' v hv u hu hab.symm)

end Papers.arxiv_2509_11322
