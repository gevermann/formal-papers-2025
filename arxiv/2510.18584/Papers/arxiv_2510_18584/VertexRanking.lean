module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18584.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Vertex Rankings and Path Treedepth Lower Bounds

This module proves the vertex-ranking characterization of unweighted treedepth and the exponential
path-length lower bound used in our FPT algorithm for unweighted and weighted treedepth (Theorem 1,
`thm:fpt`, `main.tex:365-373`).

## Main definitions

* `Papers.arxiv_2510_18584.IsVertexRanking`

## Main results

* `Papers.arxiv_2510_18584.treedepth_le_iff_exists_ranking`
* `Papers.arxiv_2510_18584.path_treedepth_lower_bound`

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

/-! ### Vertex ranking characterization of unweighted treedepth -/

/-- A `k`-vertex-ranking of `G`: every walk between two distinct vertices of the same color visits
some vertex of strictly larger color. -/
def IsVertexRanking {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), u ≠ v → c u = c v → ∃ w ∈ p.support, c u < c w

theorem isVertexRanking_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    IsVertexRanking G c ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v), u ≠ v → c u = c v → ∃ w ∈ p.support, c u < c w := by rfl

/-- **Vertex ranking equivalence**: a finite graph `G` has treedepth at most `k` if and only if it
admits a `k`-vertex-ranking `c : V → Fin k`. -/
theorem treedepth_le_iff_exists_ranking {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    treedepth G ≤ k ↔ ∃ c : V → Fin k, IsVertexRanking G c := by
  classical
  constructor
  · intro htd
    rw [treedepth_eq_weightedTreedepth, weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff] at htd
    obtain ⟨T, hT, hdepth⟩ := htd
    have hcard_le : ∀ x : V, (T.closedAncestors x).card ≤ k := by
      intro x
      have h1 := (weightedDepth_le_iff.mp hdepth) x
      rw [pathWeight_eq_sum] at h1
      simpa using h1
    have hcard_pos : ∀ x : V, 1 ≤ (T.closedAncestors x).card := fun x =>
      Finset.card_pos.mpr ⟨x, ForestOrder.mem_closedAncestors.mpr (T.le_refl x)⟩
    let c : V → Fin k := fun x => ⟨k - (T.closedAncestors x).card, by
      have := hcard_pos x; have := hcard_le x; omega⟩
    refine ⟨c, ?_⟩
    rw [isVertexRanking_iff]
    intro u v p huv hcuv
    let S : Set V := {x | x ∈ p.support}
    have hconn : (G.induce S).Connected := by
      refine SimpleGraph.Connected.mk (nonempty := ⟨⟨u, p.start_mem_support⟩⟩) fun a b => ?_
      have hreach_a : (G.induce S).Reachable ⟨u, p.start_mem_support⟩ a := by
        let q := p.takeUntil a.1 a.2
        have hsub : ∀ z ∈ q.support, z ∈ S := fun z hz =>
          p.support_takeUntil_subset_support a.2 hz
        exact ⟨q.induce S hsub⟩
      have hreach_b : (G.induce S).Reachable ⟨u, p.start_mem_support⟩ b := by
        let q := p.takeUntil b.1 b.2
        have hsub : ∀ z ∈ q.support, z ∈ S := fun z hz =>
          p.support_takeUntil_subset_support b.2 hz
        exact ⟨q.induce S hsub⟩
      exact hreach_a.symm.trans hreach_b
    obtain ⟨m, ⟨hmS, hm_min⟩, -⟩ := obs_conn_decomposition hT hconn
    have hmu : T.le m u := hm_min u p.start_mem_support
    have hmv : T.le m v := hm_min v p.end_mem_support
    have hcard_lt : ∀ a b : V, T.le a b → a ≠ b →
        (T.closedAncestors a).card < (T.closedAncestors b).card := by
      intro a b hab hne
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ForestOrder.mem_closedAncestors.mpr
        (T.le_trans x a b (ForestOrder.mem_closedAncestors.mp hx) hab), fun heq => hne ?_⟩
      have hb : b ∈ T.closedAncestors a := heq ▸ ForestOrder.mem_closedAncestors.mpr (T.le_refl b)
      exact T.le_antisymm a b hab (ForestOrder.mem_closedAncestors.mp hb)
    by_cases hmeq : m = u
    · subst hmeq
      have hlt := hcard_lt m v hmv huv
      have h1 := hcard_le m; have h2 := hcard_le v
      have hce : (c m).1 = (c v).1 := congrArg Fin.val hcuv
      dsimp [c] at hce
      omega
    · refine ⟨m, hmS, ?_⟩
      have hlt := hcard_lt m u hmu hmeq
      have h1 := hcard_le m; have h2 := hcard_le u
      change (c u).1 < (c m).1
      dsimp [c]
      omega
  · intro ⟨c, hc⟩
    induction k generalizing V with
    | zero =>
      have : IsEmpty V := ⟨fun v => Fin.elim0 (c v)⟩
      rw [treedepth_eq_weightedTreedepth, weightedTreedepth_of_isEmpty]
    | succ k ih =>
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
      rw [treedepth_eq_weightedTreedepth, weightedTreedepth_eq_sup_connectedComponent]
      refine Finset.sup_le fun C _ => ?_
      let V_C := {v : V // G.connectedComponentMk v = C}
      let G_C := G.induce {v : V | G.connectedComponentMk v = C}
      by_cases hex : ∃ r : V_C, (c r.1).1 = k
      · obtain ⟨r, hrk⟩ := hex
        have hlt_other : ∀ x : V_C, x ≠ r → (c x.1).1 < k := by
          intro x hxr
          have hle : (c x.1).1 ≤ k := Nat.lt_succ_iff.mp (c x.1).2
          by_contra hnot
          have hxk : (c x.1).1 = k := by omega
          have hreach : G.Reachable x.1 r.1 :=
            ConnectedComponent.exact (x.2.trans r.2.symm)
          obtain ⟨p⟩ := hreach
          have hc_eq : c x.1 = c r.1 := Fin.ext (hxk.trans hrk.symm)
          obtain ⟨w, -, hcw⟩ := (isVertexRanking_iff.mp hc) p (Subtype.coe_ne_coe.mpr hxr) hc_eq
          have hw_lt : (c w).1 < k + 1 := (c w).2
          change (c x.1).1 < (c w).1 at hcw
          omega
        let V_sub := {x : V_C // x ≠ r}
        let c' : V_sub → Fin k := fun x => ⟨(c x.1.1).1, hlt_other x.1 x.2⟩
        have hc' : IsVertexRanking (G_C.induce {x : V_C | x ≠ r}) c' := by
          rw [isVertexRanking_iff]
          intro a b p hab hcab
          let f : G_C.induce {x : V_C | x ≠ r} →g G :=
            ⟨fun x => x.1.1, fun hadj => hadj⟩
          have hne : a.1.1 ≠ b.1.1 := fun h => hab (Subtype.ext (Subtype.ext h))
          have hceq : c a.1.1 = c b.1.1 :=
            Fin.ext (show (c a.1.1).1 = (c b.1.1).1 from congrArg (Fin.val : Fin k → ℕ) hcab)
          obtain ⟨w, hw, hcw⟩ := (isVertexRanking_iff.mp hc) (p.map f) hne hceq
          rw [Walk.support_map, List.mem_map] at hw
          obtain ⟨z, hz, rfl⟩ := hw
          exact ⟨z, hz, hcw⟩
        have hsub_le : treedepth (G_C.induce {x : V_C | x ≠ r}) ≤ k := ih _ c' hc'
        rw [treedepth_eq_weightedTreedepth] at hsub_le
        have hdel := weightedTreedepth_le_add_delete G_C (fun _ => 1) r
        have : 1 + weightedTreedepth (G_C.induce {x : V_C | x ≠ r}) (fun _ => 1) ≤ k + 1 := by
          omega
        exact hdel.trans this
      · push Not at hex
        let c' : V_C → Fin k := fun x => ⟨(c x.1).1, by
          have := (c x.1).2; have := hex x; omega⟩
        have hc' : IsVertexRanking G_C c' := by
          rw [isVertexRanking_iff]
          intro a b p hab hcab
          let f : G_C →g G := ⟨fun x => x.1, fun hadj => hadj⟩
          have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          have hceq : c a.1 = c b.1 :=
            Fin.ext (show (c a.1).1 = (c b.1).1 from congrArg (Fin.val : Fin k → ℕ) hcab)
          obtain ⟨w, hw, hcw⟩ := (isVertexRanking_iff.mp hc) (p.map f) hne hceq
          rw [Walk.support_map, List.mem_map] at hw
          obtain ⟨z, hz, rfl⟩ := hw
          exact ⟨z, hz, hcw⟩
        have hle := ih G_C c' hc'
        rw [treedepth_eq_weightedTreedepth] at hle
        exact hle.trans (Nat.le_succ k)

/-! ### Path lower bound on treedepth -/

/-- Any graph containing a simple path on `2^k` vertices has treedepth strictly greater than `k`. -/
theorem path_treedepth_lower_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (f : Fin (2 ^ k) → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ (i : ℕ) (hi : i + 1 < 2 ^ k),
      G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩)) :
    k < treedepth G := by
  classical
  induction k generalizing V with
  | zero =>
    by_contra hle
    push Not at hle
    rw [Nat.le_zero] at hle
    have htd : treedepth G ≤ 0 := hle.le
    rw [treedepth_le_iff_exists_ranking] at htd
    obtain ⟨c, -⟩ := htd
    exact Fin.elim0 (c (f ⟨0, by norm_num⟩))
  | succ k ih =>
    by_contra hle
    push Not at hle
    rw [treedepth_eq_weightedTreedepth, weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff] at hle
    obtain ⟨T, hT, hdepth⟩ := hle
    let S : Set V := Set.range f
    have hconn : (G.induce S).Connected := by
      have hreach0 : ∀ (i : Fin (2 ^ (k + 1))),
          (G.induce S).Reachable ⟨f ⟨0, by positivity⟩, ⟨_, rfl⟩⟩ ⟨f i, ⟨i, rfl⟩⟩ := by
        rintro ⟨i, hi⟩
        induction i with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ j ihj =>
          have hj : j < 2 ^ (k + 1) := Nat.lt_of_succ_lt hi
          exact (ihj hj).trans (SimpleGraph.Adj.reachable (hf_adj j hi))
      refine SimpleGraph.Connected.mk (nonempty := ⟨⟨f ⟨0, by positivity⟩, ⟨_, rfl⟩⟩⟩) fun a b => ?_
      obtain ⟨i, hi⟩ := a.2
      obtain ⟨j, hj⟩ := b.2
      have ha : a = ⟨f i, ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
      have hb : b = ⟨f j, ⟨j, rfl⟩⟩ := Subtype.ext hj.symm
      rw [ha, hb]
      exact (hreach0 i).symm.trans (hreach0 j)
    obtain ⟨m, ⟨hmS, hm_min⟩, -⟩ := obs_conn_decomposition hT hconn
    obtain ⟨mi, rfl⟩ := hmS
    have hsub_le : treedepth (G.induce {v : V | v ∈ S ∧ v ≠ f mi}) ≤ k := by
      rw [treedepth_eq_weightedTreedepth, weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff]
      let emb : {v : V // v ∈ S ∧ v ≠ f mi} ↪ V := Function.Embedding.subtype _
      refine ⟨T.comap emb, IsTreedepthDecomposition.induce _ hT, ?_⟩
      rw [weightedDepth_le_iff]
      intro x
      rw [pathWeight_eq_sum]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      have hanc : ((T.comap emb).closedAncestors x).image Subtype.val ⊂ T.closedAncestors x.1 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro u hu
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
          exact ForestOrder.mem_closedAncestors.mpr
            ((ForestOrder.comap_le T emb).mp (ForestOrder.mem_closedAncestors.mp hz))
        · intro heq
          have hm_mem : f mi ∈ T.closedAncestors x.1 :=
            ForestOrder.mem_closedAncestors.mpr (hm_min x.1 x.2.1)
          rw [← heq] at hm_mem
          obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hm_mem
          exact z.2.2 hz
      have hcard_lt : ((T.comap emb).closedAncestors x).card < (T.closedAncestors x.1).card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact Finset.card_lt_card hanc
      have hx_le : (T.closedAncestors x.1).card ≤ k + 1 := by
        have h1 := (weightedDepth_le_iff.mp hdepth) x.1
        rw [pathWeight_eq_sum] at h1
        simpa using h1
      exact Nat.le_of_lt_succ (by convert hcard_lt.trans_le hx_le)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hmi : mi.1 < 2 ^ k
    · let g : Fin (2 ^ k) → {v : V // v ∈ S ∧ v ≠ f mi} := fun j =>
        ⟨f ⟨mi.1 + 1 + j.1, by omega⟩, ⟨⟨_, rfl⟩, fun h => by
          have hval := congrArg Fin.val (hf_inj h)
          dsimp at hval; omega⟩⟩
      have hg_inj : Function.Injective g := fun a b h => by
        have hval := congrArg Fin.val (hf_inj (congrArg Subtype.val h))
        dsimp [g] at hval
        exact Fin.ext (by omega)
      have hg_adj : ∀ (i : ℕ) (hi : i + 1 < 2 ^ k),
          (G.induce {v : V | v ∈ S ∧ v ≠ f mi}).Adj (g ⟨i, Nat.lt_of_succ_lt hi⟩)
            (g ⟨i + 1, hi⟩) := fun i hi => by
        have h := hf_adj (mi.1 + 1 + i) (by omega)
        simpa [g, Nat.add_assoc] using h
      exact not_lt_of_ge hsub_le (ih _ g hg_inj hg_adj)
    · let g : Fin (2 ^ k) → {v : V // v ∈ S ∧ v ≠ f mi} := fun j =>
        ⟨f ⟨j.1, by omega⟩, ⟨⟨_, rfl⟩, fun h => by
          have hval := congrArg Fin.val (hf_inj h)
          dsimp at hval; omega⟩⟩
      have hg_inj : Function.Injective g := fun a b h => by
        have := congrArg Fin.val (hf_inj (congrArg Subtype.val h))
        exact Fin.ext this
      have hg_adj : ∀ (i : ℕ) (hi : i + 1 < 2 ^ k),
          (G.induce {v : V | v ∈ S ∧ v ≠ f mi}).Adj (g ⟨i, Nat.lt_of_succ_lt hi⟩)
            (g ⟨i + 1, hi⟩) := fun i hi => hf_adj i (by omega)
      exact not_lt_of_ge hsub_le (ih _ g hg_inj hg_adj)


end Papers.arxiv_2510_18584
