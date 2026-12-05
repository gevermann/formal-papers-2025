module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASDPDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness and Time Complexity of the Bottom-Up Dynamic Program for the QPTAS

Proves soundness (`dpCluster_sound`, `dpRootM_sound`) and exact polynomial-in-table-size running
time (`dpRootM_time_le`) for the bottom-up dynamic program `dpCluster1M`, `dpCluster2M`, `dpRootM`
defined in `QPTASDPDefs.lean`.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section SoundnessAndTime

universe u

variable {V : Type u}

/-- Helper: `insert a (insert b C)` is a subtree set whenever `IsCluster2 T S a b C`. -/
theorem IsCluster2.isSubtreeSet_insert2 [DecidableEq V] {T : SimpleGraph V} {S C : Finset V}
    {a b : V} (hC : IsCluster2 T S a b C) : IsSubtreeSet T (insert a (insert b C)) := by
  obtain ⟨_, _, _, hCtree, _, ⟨ua, hua, hadj_a⟩, ⟨ub, hub, hadj_b⟩, _⟩ := isCluster2_iff.mp hC
  set U := insert a (insert b C)
  have huaU : ua ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hua)
  have hubU : ub ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hub)
  have : Nonempty (U : Set V) := ⟨⟨ua, huaU⟩⟩
  refine isSubtreeSet_iff.mpr ⟨⟨ua, huaU⟩, Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hreach : ∀ z (hz : z ∈ U), (T.induce (U : Set V)).Reachable ⟨z, hz⟩ ⟨ua, huaU⟩ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Adj.reachable hadj_a
    · rcases Finset.mem_insert.mp hz' with rfl | hzC
      · obtain ⟨w⟩ := hCtree.connected ⟨ub, hub⟩ ⟨ua, hua⟩
        exact (Adj.reachable (show (T.induce (U : Set V)).Adj ⟨z, hz⟩ ⟨ub, hubU⟩ from hadj_b)).trans
          ⟨w.map (⟨fun p ↦ ⟨p.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p.2)⟩,
            fun h ↦ h⟩ : T.induce (C : Set V) →g T.induce (U : Set V))⟩
      · obtain ⟨w⟩ := hCtree.connected ⟨z, hzC⟩ ⟨ua, hua⟩
        exact ⟨w.map (⟨fun p ↦ ⟨p.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p.2)⟩,
          fun h ↦ h⟩ : T.induce (C : Set V) →g T.induce (U : Set V))⟩
  exact (hreach x hx).trans (hreach y hy).symm

/-- Helper: `{a, b}` is a subtree set whenever `T.Adj a b`. -/
theorem isSubtreeSet_pair [DecidableEq V] {T : SimpleGraph V} {a b : V} (hadj : T.Adj a b) :
    IsSubtreeSet T (insert a (insert b ∅)) := by
  set U := insert a (insert b (∅ : Finset V))
  have haU : a ∈ U := Finset.mem_insert_self a _
  have : Nonempty (U : Set V) := ⟨⟨a, haU⟩⟩
  refine isSubtreeSet_iff.mpr ⟨⟨a, haU⟩, Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hreach : ∀ z (hz : z ∈ U), (T.induce (U : Set V)).Reachable ⟨z, hz⟩ ⟨a, haU⟩ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Reachable.refl _
    · rcases Finset.mem_insert.mp hz' with rfl | hz''
      · exact Adj.reachable hadj.symm
      · simp at hz''
  exact (hreach x hx).trans (hreach y hy).symm

/-- Helper: `Cluster1.Valid` implies `IsCluster1`. -/
theorem Cluster1.Valid.isCluster1 [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {a : V}
    {t : Cluster1 V} (hV : t.Valid T S a) : IsCluster1 T S a t.verts := by
  cases t with
  | leaf u a' => rw [Cluster1.valid_leaf_iff] at hV; exact hV.2
  | merge a' t₁ t₂ => rw [Cluster1.valid_merge_iff] at hV; exact hV.2.2.2.2
  | split a' b mid rest => rw [Cluster1.valid_split_iff] at hV; exact hV.2.1

/-- Helper: `Cluster2.Valid` implies `IsCluster2`. -/
theorem Cluster2.Valid.isCluster2 [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {a b : V}
    {t : Cluster2 V} (hV : t.Valid T S a b) : IsCluster2 T S a b t.verts := by
  cases t with
  | leaf u a' b' => rw [Cluster2.valid_leaf_iff] at hV; exact hV.2.2
  | split a' b' m left right side => rw [Cluster2.valid_split_iff] at hV; exact hV.2.2.1

/-- Helper: in a tree `T`, `IsCluster2 T S a b C` with `C.Nonempty` forbids direct edge `a ~ b`. -/
theorem IsCluster2.not_adj_boundary [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S C : Finset V} {a b : V} (hC : IsCluster2 T S a b C) : ¬ T.Adj a b := by
  obtain ⟨_, _, hab, hCtree, hCsub, ⟨ua, hua, hadj_a⟩, ⟨ub, hub, hadj_b⟩, _⟩ := isCluster2_iff.mp hC
  intro hadj_ab
  have haC : a ∉ C := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub h))).1 rfl
  have hbC : b ∉ C := fun h ↦ (Finset.mem_erase.mp (hCsub h)).1 rfl
  let p := hT.uniquePath ua ub
  have hP_sub : treePathVerts T hT ua ub ⊆ C :=
    treePathVerts_subset_of_isSubtreeSet hT hCtree hua hub
  let w1 : T.Walk a b := Walk.cons hadj_ab Walk.nil
  let w2 : T.Walk a b := Walk.cons hadj_a (p.concat hadj_b.symm)
  have hp1 : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hab]
  have hp2 : w2.IsPath := by
    rw [Walk.isPath_def]
    change (a :: (p.concat hadj_b.symm).support).Nodup
    rw [Walk.support_concat, List.nodup_cons, List.nodup_append]
    refine ⟨?_, (hT.uniquePath_isPath ua ub).support_nodup, List.nodup_singleton b, ?_⟩
    · intro ha_m
      rcases List.mem_append.mp ha_m with h1 | h2
      · exact haC (hP_sub ((mem_treePathVerts_iff hT).mpr h1))
      · exact hab (List.mem_singleton.mp h2)
    · intro x hx y hy heq
      rw [List.mem_singleton.mp hy] at heq; subst heq
      exact hbC (hP_sub ((mem_treePathVerts_iff hT).mpr hx))
  have heq := (hT.uniquePath_eq_of_isPath hp1).trans (hT.uniquePath_eq_of_isPath hp2).symm
  have hlen := congrArg Walk.length heq
  simp only [w1, w2, Walk.length_cons, Walk.length_nil, Walk.length_concat] at hlen
  omega

private theorem dite_some_eq_some {P : Prop} {d : Decidable P} {α : Type*} {f : P → α} {y : α}
    (h : @dite (Option α) P d (fun hp ↦ some (f hp)) (fun _ ↦ none) = some y) :
    ∃ hp : P, f hp = y := by
  cases d with
  | isTrue hp => exact ⟨hp, Option.some.inj h⟩
  | isFalse _ => cases h

private theorem cluster2_verts_split [DecidableEq V] (a b m : V)
    (left right : Option (Cluster2 V)) (side : Option (Cluster1 V)) :
    (Cluster2.split a b m left right side).verts =
      insert m (left.elim ∅ Cluster2.verts ∪ right.elim ∅ Cluster2.verts ∪
        side.elim ∅ Cluster1.verts) := by
  rw [Cluster2.verts_split]; cases left <;> cases right <;> cases side <;> rfl

private theorem cluster1_nodeCount_split (a b : V)
    (mid : Option (Cluster2 V)) (rest : Option (Cluster1 V)) :
    (Cluster1.split a b mid rest).nodeCount =
      mid.elim 0 Cluster2.nodeCount + rest.elim 0 Cluster1.nodeCount + 1 := by
  rw [Cluster1.nodeCount_split]; cases mid <;> cases rest <;> rfl

private theorem cluster2_nodeCount_split (a b m : V)
    (left right : Option (Cluster2 V)) (side : Option (Cluster1 V)) :
    (Cluster2.split a b m left right side).nodeCount =
      left.elim 0 Cluster2.nodeCount + right.elim 0 Cluster2.nodeCount +
        side.elim 0 Cluster1.nodeCount + 1 := by
  rw [Cluster2.nodeCount_split]; cases left <;> cases right <;> cases side <;> rfl

private theorem dpCluster1M_split_time {w : V → ℕ} {K W Δ : ℕ} (hΔ : 1 ≤ Δ)
    (a b : V) (mid : Option (Cluster2 V)) (rest : Option (Cluster1 V)) :
    (dpCluster1M w K W Δ hΔ (.split a b mid rest)).time =
      (mid.elim (dpEmpty2M w K W Δ hΔ a b) (dpCluster2M w K W Δ hΔ)).time +
      (rest.elim (dpEmpty1M w K W Δ hΔ b) (dpCluster1M w K W Δ hΔ)).time +
      (Fintype.card (Profile2 K W Δ) * Fintype.card (Profile1 K W Δ) * (K * K + 1) + 1) := by
  rw [dpCluster1M_split]
  cases mid <;> cases rest <;>
    simp only [Option.elim, TimeM.time_bind, tabulateAllM_time, Fintype.card_prod] <;> ring

private theorem dpCluster2M_split_time {w : V → ℕ} {K W Δ : ℕ} (hΔ : 1 ≤ Δ)
    (a b m : V) (left right : Option (Cluster2 V)) (side : Option (Cluster1 V)) :
    (dpCluster2M w K W Δ hΔ (.split a b m left right side)).time =
      (left.elim (dpEmpty2M w K W Δ hΔ a m) (dpCluster2M w K W Δ hΔ)).time +
      (right.elim (dpEmpty2M w K W Δ hΔ m b) (dpCluster2M w K W Δ hΔ)).time +
      (side.elim (dpEmpty1M w K W Δ hΔ m) (dpCluster1M w K W Δ hΔ)).time +
      (Fintype.card (Profile2 K W Δ) *
        (Fintype.card (Profile2 K W Δ) * Fintype.card (Profile1 K W Δ)) * (K + 1) + 1) +
      (Fintype.card (Profile2 K W Δ) *
        (Fintype.card (Profile2 K W Δ) * Fintype.card (Profile1 K W Δ)) * (K * K + 1) + 1) +
      (Fintype.card (Profile2 K W Δ) *
        (Fintype.card (Profile2 K W Δ) * Fintype.card (Profile1 K W Δ)) * (K * K + 1) + 1) := by
  rw [dpCluster2M_split]
  cases left <;> cases right <;> cases side <;>
    simp only [Option.elim, TimeM.time_bind, tabulateAllM_time, Fintype.card_prod] <;> ring

/-- Helper: Soundness of `dpEmpty1M`. -/
theorem dpEmpty1M_sound [DecidableEq V] {T : SimpleGraph V} {w : V → ℕ} {K W Δ : ℕ}
    (hΔ : 1 ≤ Δ) {a : V} {π : Profile1 K W Δ} {p : Plan1 V K}
    (h : (dpEmpty1M w K W Δ hΔ a).ret π = some p) :
    ValidPlan1 T ∅ a p ∧ Profile1OK w 0 a π p := by
  rcases tabulateAllM_sound (K + 1) _ _ h with h0 | ⟨rA, hfx⟩
  · simp at h0
  · split_ifs at hfx with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hfx
    obtain ⟨rfl, rfl⟩ := hfx
    exact ⟨validPlan1_empty T a, plan1CostOK_empty hc⟩

/-- Helper: Soundness of `dpEmpty2M`. -/
theorem dpEmpty2M_sound [DecidableEq V] {T : SimpleGraph V} {w : V → ℕ} {K W Δ : ℕ}
    (hΔ : 1 ≤ Δ) {a b : V} (hab : a ≠ b) {π : Profile2 K W Δ} {p : Plan2 V K}
    (h : (dpEmpty2M w K W Δ hΔ a b).ret π = some p) :
    ValidPlan2 T ∅ a b p ∧ Profile2OK w 0 a b π p := by
  simp only [dpEmpty2M_eq, TimeM.ret_bind] at h
  rcases tabulateAllM_sound (K + 1) _ _ h with h1 | ⟨⟨rA, rB⟩, hfx⟩
  · rcases tabulateAllM_sound (K + 1) _ _ h1 with h0 | ⟨⟨rA, rB⟩, hfx⟩
    · simp at h0
    · dsimp only at hfx
      split_ifs at hfx with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hfx
      obtain ⟨rfl, rfl⟩ := hfx
      exact ⟨validPlan2_emptyBeforeA T hab rA,
        ⟨rfl, plan2CostOK_emptyBeforeA hc.1 hc.2.2.1 hc.2.2.2⟩⟩
  · dsimp only at hfx
    split_ifs at hfx with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hfx
    obtain ⟨rfl, rfl⟩ := hfx
    exact ⟨validPlan2_swap (validPlan2_emptyBeforeA T hab.symm rB),
      ⟨rfl, plan2CostOK_swap (plan2CostOK_emptyBeforeA hc.1 hc.2.2.2 hc.2.2.1)⟩⟩

/-- Helper: Soundness of `dpLeaf1M`. -/
theorem dpLeaf1M_sound [DecidableEq V] {T : SimpleGraph V} {w : V → ℕ} {K W Δ : ℕ}
    (hΔ : 1 ≤ Δ) {u a : V} (hua : u ≠ a) {π : Profile1 K W Δ} {p : Plan1 V K}
    (h : (dpLeaf1M w K W Δ hΔ u a).ret π = some p) :
    ValidPlan1 T {u} a p ∧ Profile1OK w 0 a π p := by
  simp only [dpLeaf1M_eq, TimeM.ret_bind] at h
  rcases tabulateAllM_sound (K + 1) _ _ h with h1 | ⟨rA, hfx⟩
  · rcases tabulateAllM_sound (K + 1) _ _ h1 with h0 | ⟨⟨rA, r₀, isBig⟩, hfx⟩
    · simp at h0
    · dsimp only at hfx
      obtain ⟨hc, hEq⟩ := dite_some_eq_some hfx
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact ⟨validPlan1_leafBefore T hua r₀ isBig,
        plan1CostOK_leafBefore hc.1 hc.2.1 hc.2.2.1⟩
  · split_ifs at hfx with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hfx
    obtain ⟨rfl, rfl⟩ := hfx
    exact ⟨validPlan1_leafAfter T hua, plan1CostOK_leafAfter hc⟩

/-- Helper: Soundness of `dpLeaf2M`. -/
theorem dpLeaf2M_sound [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {S : Finset V}
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hΔ : 1 ≤ Δ) {u a b : V}
    (hC : IsCluster2 T S a b {u}) {π : Profile2 K W Δ} {p : Plan2 V K}
    (h : (dpLeaf2M w K W Δ hΔ u a b).ret π = some p) :
    ValidPlan2 T {u} a b p ∧ Profile2OK w 0 a b π p := by
  obtain ⟨haS, hbS, hab, hCtree, hCsub, ⟨u1, hu1, hadj_a⟩, ⟨u2, hu2, hadj_b⟩, hbdry⟩ :=
    isCluster2_iff.mp hC
  rw [Finset.mem_singleton] at hu1 hu2; subst u1; subst u2
  have hua : u ≠ a := hadj_a.ne.symm
  have hub : u ≠ b := hadj_b.ne.symm
  have hC_symm : IsCluster2 T S b a {u} := isCluster2_iff.mpr
    ⟨hbS, haS, hab.symm, hCtree, fun x hx ↦ by
      have h1 := hCsub hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase h1)).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h1).1,
          Finset.erase_subset a S (Finset.erase_subset b (S.erase a) h1)⟩⟩,
      ⟨u, Finset.mem_singleton_self u, hadj_b⟩, ⟨u, Finset.mem_singleton_self u, hadj_a⟩,
      fun x hx v hv hadj ↦ by
        rcases hbdry x hx v hv hadj with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h3)⟩
  simp only [dpLeaf2M_eq, TimeM.ret_bind] at h
  rcases tabulateAllM_sound (K + 1) _ _ h with h2 | ⟨⟨rB, πA⟩, hfx⟩
  · rcases tabulateAllM_sound (K + 1) _ _ h2 with h1 | ⟨⟨rA, πB⟩, hfx⟩
    · rcases tabulateAllM_sound (K + 1) _ _ h1 with h0 | ⟨⟨rA, rB, rF⟩, hfx⟩
      · simp at h0
      · dsimp only at hfx
        split_ifs at hfx with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hfx
        obtain ⟨rfl, rfl⟩ := hfx
        exact ⟨validPlan2_leafSplit hT hC rF,
          ⟨rfl, plan2CostOK_leafSplit hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2⟩⟩
    · dsimp only at hfx
      cases hlu : (dpLeaf1M w K W Δ hΔ u b).ret πB with
      | none => rw [hlu] at hfx; simp at hfx
      | some pB =>
        rw [hlu] at hfx
        split_ifs at hfx with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hfx
        obtain ⟨rfl, rfl⟩ := hfx
        obtain ⟨hVpB, hCpB⟩ := dpLeaf1M_sound hΔ hub hlu
        obtain ⟨hpBs, hpBb, _, _, _, _, _⟩ := plan1CostOK_iff.mp hCpB
        have hsm0 : ∀ r : Fin K, (πB.s r).1 = 0 → pB.small r = [] := fun r hr ↦ by
          have h0 := hpBs r; rw [hr] at h0
          cases hls : pB.small r with
          | nil => rfl
          | cons st rest =>
            rw [hls] at h0; rw [stepsWeight_cons] at h0
            have := hw st.q; omega
        refine ⟨validPlan2_leafBeforeA hC rA hVpB, ⟨rfl, plan2CostOK_leafBeforeA hc.1 hc.2.2.1
          hCpB (fun r hr ↦ ⟨hsm0 r (hc.2.2.2.1 r hr).1,
            big_eq_none_of_zero hw ((hpBb r).trans (hc.2.2.2.1 r hr).2)⟩)
          (fun hbig ↦ ⟨hsm0 rA (hc.2.2.2.2 hbig).1,
            big_eq_none_of_zero hw ((hpBb rA).trans (hc.2.2.2.2 hbig).2)⟩)⟩⟩
  · dsimp only at hfx
    cases hlu : (dpLeaf1M w K W Δ hΔ u a).ret πA with
    | none => rw [hlu] at hfx; simp at hfx
    | some pA =>
      rw [hlu] at hfx
      split_ifs at hfx with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hfx
      obtain ⟨rfl, rfl⟩ := hfx
      obtain ⟨hVpA, hCpA⟩ := dpLeaf1M_sound hΔ hua hlu
      obtain ⟨hpAs, hpAb, _, _, _, _, _⟩ := plan1CostOK_iff.mp hCpA
      have hsm0 : ∀ r : Fin K, (πA.s r).1 = 0 → pA.small r = [] := fun r hr ↦ by
        have h0 := hpAs r; rw [hr] at h0
        cases hls : pA.small r with
        | nil => rfl
        | cons st rest =>
          rw [hls] at h0; rw [stepsWeight_cons] at h0
          have := hw st.q; omega
      refine ⟨validPlan2_swap (validPlan2_leafBeforeA hC_symm rB hVpA),
        ⟨rfl, plan2CostOK_swap (plan2CostOK_leafBeforeA hc.1 hc.2.2.1 hCpA
          (fun r hr ↦ ⟨hsm0 r (hc.2.2.2.1 r hr).1,
            big_eq_none_of_zero hw ((hpAb r).trans (hc.2.2.2.1 r hr).2)⟩)
          (fun hbig ↦ ⟨hsm0 rB (hc.2.2.2.2 hbig).1,
            big_eq_none_of_zero hw ((hpAb rB).trans (hc.2.2.2.2 hbig).2)⟩))⟩⟩

/-- Helper: Soundness of `candMerge1`. -/
private theorem candMerge1_sound [DecidableEq V] {T : SimpleGraph V} {S C₁ C₂ : Finset V}
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ h₁ h₂ : ℕ} {a : V}
    (hS : IsSubtreeSet T S)
    (hC₁ : IsCluster1 T S a C₁) (hC₂ : IsCluster1 T S a C₂) (hdisj : Disjoint C₁ C₂)
    {t₁ t₂ : DPTable1 V K W Δ}
    (ht₁ : ∀ π p, t₁ π = some p → ValidPlan1 T C₁ a p ∧ Profile1OK w h₁ a π p)
    (ht₂ : ∀ π p, t₂ π = some p → ValidPlan1 T C₂ a p ∧ Profile1OK w h₂ a π p)
    {x : Profile1 K W Δ × Profile1 K W Δ} {π : Profile1 K W Δ} {p : Plan1 V K}
    (h : candMerge1 t₁ t₂ x = some (π, p)) :
    ValidPlan1 T (C₁ ∪ C₂) a p ∧ Profile1OK w (max h₁ h₂ + 1) a π p := by
  rw [candMerge1_apply] at h
  dsimp only at h
  cases h1 : t₁ x.1 with
  | none => rw [h1] at h; simp at h
  | some p₁ =>
    cases h2 : t₂ x.2 with
    | none => rw [h1, h2] at h; simp at h
    | some p₂ =>
      rw [h1, h2] at h
      split_ifs at h with hc
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hV₁, hC1_ok⟩ := ht₁ x.1 p₁ h1
        obtain ⟨hV₂, hC2_ok⟩ := ht₂ x.2 p₂ h2
        have hC2_ok' : Plan1CostOK w W Δ h₂ a x.1.rA (fun r ↦ (x.2.s r).1)
            (fun r ↦ (x.2.b r).1) p₂ := hc.1 ▸ hC2_ok
        obtain ⟨_, hb₁, _, _, _, _, _⟩ := plan1CostOK_iff.mp hC1_ok
        obtain ⟨_, hb₂, _, _, _, _, _⟩ := plan1CostOK_iff.mp hC2_ok'
        have hbig : ∀ r : Fin K, p₁.big r = none ∨ p₂.big r = none := fun r ↦ by
          rcases hc.2.1 r with hb | hb
          · exact Or.inl (big_eq_none_of_zero hw ((hb₁ r).trans hb))
          · exact Or.inr (big_eq_none_of_zero hw ((hb₂ r).trans hb))
        have hC₁_sub := (isCluster1_iff.mp hC₁).2.2.1
        have hC₂_sub := (isCluster1_iff.mp hC₂).2.2.1
        have ha₁ : a ∉ C₁ := fun ha ↦ (Finset.mem_erase.mp (hC₁_sub ha)).1 rfl
        have ha₂ : a ∉ C₂ := fun ha ↦ (Finset.mem_erase.mp (hC₂_sub ha)).1 rfl
        have hno : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ T.Adj u v := fun u hu v hv hadj ↦ by
          rcases hC₁.adj_boundary hu (Finset.erase_subset a S (hC₂_sub hv)) hadj with hv1 | rfl
          · exact Finset.disjoint_left.mp hdisj hv1 hv
          · exact ha₂ hv
        exact ⟨validPlan1_merge (hC₁.isSubtreeSet_insert hS) (hC₂.isSubtreeSet_insert hS)
          hdisj ha₁ ha₂ hno hbig hV₁ hV₂,
          (plan1CostOK_merge hbig hC1_ok hC2_ok').mono_height (Nat.le_succ _)⟩

/-- Helper: Soundness of `candSplit1`. -/
private theorem candSplit1_sound [DecidableEq V] {T : SimpleGraph V} {M R : Finset V}
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ hM hR : ℕ} {a b : V}
    (hT_M : IsSubtreeSet T (insert a (insert b M))) (hT_R : IsSubtreeSet T (insert b R))
    (hab : a ≠ b) (hbM : b ∉ M) (haR : a ∉ R) (hbR : b ∉ R) (hdisjMR : Disjoint M R)
    (hno_MR : ∀ u ∈ M, ∀ v ∈ R, ¬ T.Adj u v) (hno_aR : ∀ v ∈ R, ¬ T.Adj a v)
    {tM : DPTable2 V K W Δ} {tR : DPTable1 V K W Δ}
    (htM : ∀ π p, tM π = some p → ValidPlan2 T M a b p ∧ Profile2OK w hM a b π p)
    (htR : ∀ π p, tR π = some p → ValidPlan1 T R b p ∧ Profile1OK w hR b π p)
    {x : Profile2 K W Δ × Profile1 K W Δ} {π : Profile1 K W Δ} {p : Plan1 V K}
    (h : candSplit1 w a b tM tR x = some (π, p)) :
    ValidPlan1 T (insert b (M ∪ R)) a p ∧ Profile1OK w (max hM hR + 1) a π p := by
  rw [candSplit1_apply] at h
  dsimp only at h
  cases h1 : tM x.1 with
  | none => rw [h1] at h; simp at h
  | some pM =>
    cases h2 : tR x.2 with
    | none => rw [h1, h2] at h; simp at h
    | some pR =>
      rw [h1, h2] at h
      dsimp only at h
      obtain ⟨hc, hEq⟩ := dite_some_eq_some h
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨hVM, hmodeM, hCM⟩ := htM x.1 pM h1
      obtain ⟨hVR, hCR⟩ := htR x.2 pR h2
      have hCR' : Plan1CostOK w W Δ hR b x.1.rB (fun r ↦ (x.2.s r).1)
          (fun r ↦ (x.2.b r).1) pR := hc.1 ▸ hCR
      obtain ⟨_, _, hpbM, _, _, _, _, _, hpBM, _, _, _, _⟩ := plan2CostOK_iff.mp hCM
      obtain ⟨_, hpbBM, _, _, _, _, _⟩ := plan1CostOK_iff.mp hpBM
      obtain ⟨_, hpbR, _, _, _, _, _⟩ := plan1CostOK_iff.mp hCR'
      have hbig_pre : ∀ r : Fin K, r < x.1.rFork → pM.pre.big r = none ∨ pR.big r = none :=
        fun r hr ↦ (hc.2.1 r hr).imp
          (fun h0 ↦ big_eq_none_of_zero hw ((hpbM r).trans h0))
          (fun h0 ↦ big_eq_none_of_zero hw ((hpbR r).trans h0))
      have hbig_post : ∀ r : Fin K, x.1.rFork ≤ r → pM.postB.big r = none ∨ pR.big r = none :=
        fun r hr ↦ (hc.2.2.1 r hr).imp
          (fun h0 ↦ big_eq_none_of_zero hw ((hpbBM r).trans h0))
          (fun h0 ↦ big_eq_none_of_zero hw ((hpbR r).trans h0))
      have hV := validPlan1_cluster1Split hT_M hT_R hab hbM haR hbR hdisjMR hno_MR hno_aR
        hVM hVR hCM hCR' hbig_pre hbig_post
      have hC := plan1CostOK_cluster1Split hw hCM hCR' hbig_pre hbig_post
        (by simpa [hmodeM] using hc.2.2.2.1)
        (by simpa [hmodeM] using hc.2.2.2.2.1)
        (fun hbig hne ↦ big_eq_none_of_zero hw
          ((hpbR x.1.rFork).trans (hc.2.2.2.2.2.1 hbig (hmodeM ▸ hne))))
        (by simpa [hmodeM] using hc.2.2.2.2.2.2.1)
        (by simpa [hmodeM] using hc.2.2.2.2.2.2.2.1)
      exact ⟨hV, by simpa [profile1OK_iff, mkSmallVec_val, mkBigVec_val, hmodeM] using hC⟩

/-- Helper: Soundness of `candSplit2MFork`. -/
private theorem candSplit2MFork_sound [DecidableEq V] {T : SimpleGraph V} {L R S : Finset V}
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ hL hR hS : ℕ} {a b m : V}
    (hT_L : IsSubtreeSet T (insert a (insert m L)))
    (hT_R : IsSubtreeSet T (insert m (insert b R)))
    (hT_S : IsSubtreeSet T (insert m S))
    (hab : a ≠ b) (hbm : b ≠ m)
    (hmL : m ∉ L) (hbL : b ∉ L) (haR : a ∉ R) (hmR : m ∉ R)
    (haS : a ∉ S) (hmS : m ∉ S) (hbS : b ∉ S)
    (hdisjLR : Disjoint L R) (hdisjLS : Disjoint L S) (hdisjRS : Disjoint R S)
    (hno_LR : ∀ u ∈ L, ∀ v ∈ R, ¬ T.Adj u v) (hno_LS : ∀ u ∈ L, ∀ v ∈ S, ¬ T.Adj u v)
    (hno_RS : ∀ u ∈ R, ∀ v ∈ S, ¬ T.Adj u v)
    (hno_aR : ∀ v ∈ R, ¬ T.Adj a v) (hno_aS : ∀ v ∈ S, ¬ T.Adj a v)
    (hno_bL : ∀ u ∈ L, ¬ T.Adj b u) (hno_bS : ∀ v ∈ S, ¬ T.Adj b v) (hno_ab : ¬ T.Adj a b)
    {tL tR : DPTable2 V K W Δ} {tS : DPTable1 V K W Δ}
    (htL : ∀ π p, tL π = some p → ValidPlan2 T L a m p ∧ Profile2OK w hL a m π p)
    (htR : ∀ π p, tR π = some p → ValidPlan2 T R m b p ∧ Profile2OK w hR m b π p)
    (htS : ∀ π p, tS π = some p → ValidPlan1 T S m p ∧ Profile1OK w hS m π p)
    {x : Profile2 K W Δ × Profile2 K W Δ × Profile1 K W Δ} {π : Profile2 K W Δ} {p : Plan2 V K}
    (h : candSplit2MFork w m tL tR tS x = some (π, p)) :
    ValidPlan2 T (insert m (L ∪ R ∪ S)) a b p ∧ Profile2OK w (max (max hL hR) hS + 1) a b π p := by
  rw [candSplit2MFork_apply] at h
  dsimp only at h
  cases h1 : tL x.1 with
  | none => rw [h1] at h; simp at h
  | some pL =>
    cases h2 : tR x.2.1 with
    | none => rw [h1, h2] at h; simp at h
    | some pR =>
      cases h3 : tS x.2.2 with
      | none => rw [h1, h2, h3] at h; simp at h
      | some pS =>
        rw [h1, h2, h3] at h
        dsimp only at h
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hVL, hmL_eq, hCL⟩ := htL x.1 pL h1
          obtain ⟨hVR, hmR_eq, hCR⟩ := htR x.2.1 pR h2
          obtain ⟨hVS, hCS⟩ := htS x.2.2 pS h3
          obtain ⟨hmodeL, hmodeR, hrFL, hrRA, hrFR, hrSA, _, hLRb, hLRSb, _, _⟩ := hc
          have hCL' : Plan2CostOK w W Δ hL a m x.1.rA x.1.rB x.1.rB x.1.forkW.1
              (fun r ↦ (x.1.preS r).1) (fun r ↦ (x.1.preB r).1)
              (fun r ↦ (x.1.postAS r).1) (fun r ↦ (x.1.postAB r).1)
              (fun r ↦ (x.1.postBS r).1) (fun r ↦ (x.1.postBB r).1) pL := by
            simpa [hrFL] using hCL
          have hCR' : Plan2CostOK w W Δ hR m b x.1.rB x.2.1.rB x.1.rB x.2.1.forkW.1
              (fun r ↦ (x.2.1.preS r).1) (fun r ↦ (x.2.1.preB r).1)
              (fun r ↦ (x.2.1.postAS r).1) (fun r ↦ (x.2.1.postAB r).1)
              (fun r ↦ (x.2.1.postBS r).1) (fun r ↦ (x.2.1.postBB r).1) pR := by
            simpa [hrRA, hrFR] using hCR
          have hCS' : Plan1CostOK w W Δ hS m x.1.rB (fun r ↦ (x.2.2.s r).1)
              (fun r ↦ (x.2.2.b r).1) pS := hrSA ▸ hCS
          obtain ⟨_, _, hpbL, _, _, _, _, _, _, _, _, _, _⟩ := plan2CostOK_iff.mp hCL'
          obtain ⟨_, _, hpbR, _, _, _, _, _, _, _, _, _, _⟩ := plan2CostOK_iff.mp hCR'
          obtain ⟨_, hpbS, _, _, _, _, _⟩ := plan1CostOK_iff.mp hCS'
          have hbig_LR : ∀ r : Fin K, r < x.1.rB → pL.pre.big r = none ∨ pR.pre.big r = none :=
            fun r hr ↦ (hLRb r hr).imp
              (fun h0 ↦ big_eq_none_of_zero hw ((hpbL r).trans h0))
              (fun h0 ↦ big_eq_none_of_zero hw ((hpbR r).trans h0))
          have hbig_LRS : ∀ r : Fin K, r < x.1.rB →
              (pL.pre.big r = none ∧ pR.pre.big r = none) ∨ pS.big r = none :=
            fun r hr ↦ (hLRSb r hr).imp
              (fun ⟨h01, h02⟩ ↦ ⟨big_eq_none_of_zero hw ((hpbL r).trans h01),
                big_eq_none_of_zero hw ((hpbR r).trans h02)⟩)
              (fun h0 ↦ big_eq_none_of_zero hw ((hpbS r).trans h0))
          exact ⟨validPlan2_cluster2Split_mFork hT_L hT_R hT_S hab hbm hmL hbL haR hmR haS hmS hbS
            hdisjLR hdisjLS hdisjRS hno_LR hno_LS hno_RS hno_aR hno_aS hno_bL hno_bS hno_ab
            hVL hVR hVS hCL' hCR' hCS' (hmL_eq.trans hmodeL) (hmR_eq.trans hmodeR)
            hbig_LR hbig_LRS,
            ⟨rfl, plan2CostOK_cluster2Split_mFork hCL' hCR' hCS'
              (hmL_eq.trans hmodeL) (hmR_eq.trans hmodeR) hbig_LR hbig_LRS⟩⟩
        · simp at h

/-- Helper: Soundness of `candSplit2LeftFirst`. -/
private theorem candSplit2LeftFirst_sound [DecidableEq V] {T : SimpleGraph V} {L R S : Finset V}
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ hL hR hS : ℕ} {a b m : V}
    (hT_L : IsSubtreeSet T (insert a (insert m L)))
    (hT_R : IsSubtreeSet T (insert m (insert b R)))
    (hT_S : IsSubtreeSet T (insert m S))
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m)
    (hmL : m ∉ L) (hbL : b ∉ L) (haR : a ∉ R) (hmR : m ∉ R) (hbR : b ∉ R)
    (haS : a ∉ S) (hmS : m ∉ S) (hbS : b ∉ S)
    (hdisjLR : Disjoint L R) (hdisjLS : Disjoint L S) (hdisjRS : Disjoint R S)
    (hno_LR : ∀ u ∈ L, ∀ v ∈ R, ¬ T.Adj u v) (hno_LS : ∀ u ∈ L, ∀ v ∈ S, ¬ T.Adj u v)
    (hno_RS : ∀ u ∈ R, ∀ v ∈ S, ¬ T.Adj u v)
    (hno_aR : ∀ v ∈ R, ¬ T.Adj a v) (hno_aS : ∀ v ∈ S, ¬ T.Adj a v)
    (hno_bL : ∀ u ∈ L, ¬ T.Adj b u) (hno_bS : ∀ v ∈ S, ¬ T.Adj b v) (hno_ab : ¬ T.Adj a b)
    {tL tR : DPTable2 V K W Δ} {tS : DPTable1 V K W Δ}
    (htL : ∀ π p, tL π = some p → ValidPlan2 T L a m p ∧ Profile2OK w hL a m π p)
    (htR : ∀ π p, tR π = some p → ValidPlan2 T R m b p ∧ Profile2OK w hR m b π p)
    (htS : ∀ π p, tS π = some p → ValidPlan1 T S m p ∧ Profile1OK w hS m π p)
    {x : Profile2 K W Δ × Profile2 K W Δ × Profile1 K W Δ} {π : Profile2 K W Δ} {p : Plan2 V K}
    (h : candSplit2LeftFirst w a b m tL tR tS x = some (π, p)) :
    ValidPlan2 T (insert m (L ∪ R ∪ S)) a b p ∧ Profile2OK w (max (max hL hR) hS + 1) a b π p := by
  rw [candSplit2LeftFirst_apply] at h
  dsimp only at h
  cases h1 : tL x.1 with
  | none => rw [h1] at h; simp at h
  | some pL =>
    cases h2 : tR x.2.1 with
    | none => rw [h1, h2] at h; simp at h
    | some pR =>
      cases h3 : tS x.2.2 with
      | none => rw [h1, h2, h3] at h; simp at h
      | some pS =>
        rw [h1, h2, h3] at h
        dsimp only at h
        obtain ⟨hc, hEq⟩ := dite_some_eq_some h
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        obtain ⟨hVL, hmL_eq, hCL⟩ := htL x.1 pL h1
        obtain ⟨hVR, hmR_eq, hCR⟩ := htR x.2.1 pR h2
        obtain ⟨hVS, hCS⟩ := htS x.2.2 pS h3
        obtain ⟨hmL_ne, hrRA, hrSA, hFL_FR, hFL_FR_b, hFL_B, hLS_pre, hLSR_pre, hLS_post,
          hR_post, hR_aft, hltB, hltM, hLSbig_FR, hRprebig_FL, hSbig_FL, hsm_lt, hpref, _⟩ := hc
        have hCR' : Plan2CostOK w W Δ hR m b x.1.rB x.2.1.rB x.2.1.rFork x.2.1.forkW.1
            (fun r ↦ (x.2.1.preS r).1) (fun r ↦ (x.2.1.preB r).1)
            (fun r ↦ (x.2.1.postAS r).1) (fun r ↦ (x.2.1.postAB r).1)
            (fun r ↦ (x.2.1.postBS r).1) (fun r ↦ (x.2.1.postBB r).1) pR := hrRA ▸ hCR
        have hCS' : Plan1CostOK w W Δ hS m x.1.rB (fun r ↦ (x.2.2.s r).1)
            (fun r ↦ (x.2.2.b r).1) pS := hrSA ▸ hCS
        obtain ⟨_, _, hpbL, _, _, _, _, _, hpBL, _, _, _, _⟩ := plan2CostOK_iff.mp hCL
        obtain ⟨_, hpbBL, _, _, _, _, _⟩ := plan1CostOK_iff.mp hpBL
        obtain ⟨_, _, hpbR, _, _, _, _, hpAR, _, _, _, _, _⟩ := plan2CostOK_iff.mp hCR'
        obtain ⟨_, hpbAR, _, _, _, _, _⟩ := plan1CostOK_iff.mp hpAR
        obtain ⟨_, hpbS, _, _, _, _, _⟩ := plan1CostOK_iff.mp hCS'
        have hb_LS_pre : ∀ r < x.1.rFork, pL.pre.big r = none ∨ pS.big r = none := fun r hr ↦
          (hLS_pre r hr).imp (fun h0 ↦ big_eq_none_of_zero hw ((hpbL r).trans h0))
            (fun h0 ↦ big_eq_none_of_zero hw ((hpbS r).trans h0))
        have hb_LSR_pre : ∀ r < x.1.rFork,
            (pL.pre.big r = none ∧ pS.big r = none) ∨ pR.pre.big r = none := fun r hr ↦
          (hLSR_pre r hr).imp
            (fun ⟨h01, h02⟩ ↦ ⟨big_eq_none_of_zero hw ((hpbL r).trans h01),
              big_eq_none_of_zero hw ((hpbS r).trans h02)⟩)
            (fun h0 ↦ big_eq_none_of_zero hw ((hpbR r).trans h0))
        have hb_LS_post : ∀ r, x.1.rFork ≤ r → pL.postB.big r = none ∨ pS.big r = none :=
          fun r hr ↦ (hLS_post r hr).imp
            (fun h0 ↦ big_eq_none_of_zero hw ((hpbBL r).trans h0))
            (fun h0 ↦ big_eq_none_of_zero hw ((hpbS r).trans h0))
        have hb_R_post : ∀ r, x.1.rFork ≤ r → r < x.2.1.rFork →
            pR.pre.big r = none ∨ (pL.postB.big r = none ∧ pS.big r = none) := fun r hr1 hr2 ↦
          (hR_post r hr1 hr2).imp
            (fun h0 ↦ big_eq_none_of_zero hw ((hpbR r).trans h0))
            (fun ⟨h01, h02⟩ ↦ ⟨big_eq_none_of_zero hw ((hpbBL r).trans h01),
              big_eq_none_of_zero hw ((hpbS r).trans h02)⟩)
        have hb_R_aft : ∀ r, x.2.1.rFork ≤ r →
            pR.postA.big r = none ∨ (pL.postB.big r = none ∧ pS.big r = none) := fun r hr ↦
          (hR_aft r hr).imp
            (fun h0 ↦ big_eq_none_of_zero hw ((hpbAR r).trans h0))
            (fun ⟨h01, h02⟩ ↦ ⟨big_eq_none_of_zero hw ((hpbBL r).trans h01),
              big_eq_none_of_zero hw ((hpbS r).trans h02)⟩)
        have hV := validPlan2_cluster2Split_leftFirst hT_L hT_R hT_S hab ham hbm hmL hbL haR
          hmR hbR haS hmS hbS hdisjLR hdisjLS hdisjRS hno_LR hno_LS hno_RS hno_aR hno_aS
          hno_bL hno_bS hno_ab hVL hVR hVS hCL hCR' hCS' (by rwa [hmL_eq])
          hb_LS_pre hb_LSR_pre hb_LS_post hb_R_post hb_R_aft
        have hC := plan2CostOK_cluster2Split_leftFirst hw hCL hCR' hCS' (by rwa [hmL_eq])
          hFL_FR hFL_FR_b hFL_B hb_LS_pre hb_LSR_pre hb_LS_post hb_R_post hb_R_aft
          (by simpa [hmR_eq] using hltB) (by simpa [hmR_eq] using hltM)
          (fun hbig hne ↦ by
            obtain ⟨h01, h02⟩ := hLSbig_FR hbig (hmR_eq ▸ hne)
            exact ⟨big_eq_none_of_zero hw ((hpbBL x.2.1.rFork).trans h01),
              big_eq_none_of_zero hw ((hpbS x.2.1.rFork).trans h02)⟩)
          (fun hbig ↦ big_eq_none_of_zero hw ((hpbR x.1.rFork).trans (hRprebig_FL hbig)))
          (fun hbig ↦ big_eq_none_of_zero hw ((hpbS x.1.rFork).trans (hSbig_FL hbig)))
          (by simpa [hmR_eq] using hsm_lt) (by simpa [hmR_eq] using hpref)
        have hswm : pR.swap.mode = x.2.1.swap.mode := by
          cases hm : pR.mode <;> simp [Plan2.swap_mode, Profile2.swap_mode, ← hmR_eq, hm]
        have hmax_eq : max hL (max hR hS) + 1 = max (max hL hR) hS + 1 := by omega
        exact ⟨hV, ⟨hmL_eq, by simpa [mkSmallVec_val, mkBigVec_val, hswm, hmax_eq] using hC⟩⟩

/-- Helper: geometry facts extracted from `Cluster2.Valid` at a `.split` node. -/
private theorem cluster2_split_geom [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {a b m : V}
    {left right : Option (Cluster2 V)} {side : Option (Cluster1 V)}
    (hV : (Cluster2.split a b m left right side).Valid T S a b) :
    let L := left.elim ∅ Cluster2.verts
    let R := right.elim ∅ Cluster2.verts
    let M := side.elim ∅ Cluster1.verts
    IsSubtreeSet T (insert a (insert m L)) ∧ IsSubtreeSet T (insert m (insert b R)) ∧
    IsSubtreeSet T (insert m M) ∧
    a ≠ b ∧ a ≠ m ∧ b ≠ m ∧
    m ∉ L ∧ b ∉ L ∧ a ∉ R ∧ m ∉ R ∧ b ∉ R ∧ a ∉ M ∧ m ∉ M ∧ b ∉ M ∧
    Disjoint L R ∧ Disjoint L M ∧ Disjoint R M ∧
    (∀ u ∈ L, ∀ v ∈ R, ¬ T.Adj u v) ∧ (∀ u ∈ L, ∀ v ∈ M, ¬ T.Adj u v) ∧
    (∀ u ∈ R, ∀ v ∈ M, ¬ T.Adj u v) ∧
    (∀ v ∈ R, ¬ T.Adj a v) ∧ (∀ v ∈ M, ¬ T.Adj a v) ∧
    (∀ u ∈ L, ¬ T.Adj b u) ∧ (∀ v ∈ M, ¬ T.Adj b v) ∧ ¬ T.Adj a b := by
  rw [Cluster2.valid_split_iff] at hV
  obtain ⟨_, _, hC, hm_in, hL, hR, hM, hdisjLR, hdisjLM, hdisjRM⟩ := hV
  have hab : a ≠ b := (isCluster2_iff.mp hC).2.2.1
  have hmb : m ≠ b := (Finset.mem_erase.mp hm_in).1
  have hma : m ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm_in)).1
  have hnot_ab : ¬ T.Adj a b := hC.not_adj_boundary hT
  have hCsub : (Cluster2.split a b m left right side).verts ⊆ (S.erase a).erase b :=
    (isCluster2_iff.mp hC).2.2.2.2.1
  rw [cluster2_verts_split] at hCsub
  set L := left.elim ∅ Cluster2.verts
  set R := right.elim ∅ Cluster2.verts
  set M := side.elim ∅ Cluster1.verts
  have hdisjLR' : Disjoint L R := by cases left <;> cases right <;> exact hdisjLR
  have hdisjLM' : Disjoint L M := by cases left <;> cases side <;> exact hdisjLM
  have hdisjRM' : Disjoint R M := by cases right <;> cases side <;> exact hdisjRM
  have hLsubS : L ⊆ S := fun x hx ↦ Finset.erase_subset a S (Finset.erase_subset b (S.erase a)
    (hCsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))))
  have hRsubS : R ⊆ S := fun x hx ↦ Finset.erase_subset a S (Finset.erase_subset b (S.erase a)
    (hCsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))))
  have hMsubS : M ⊆ S := fun x hx ↦ Finset.erase_subset a S (Finset.erase_subset b (S.erase a)
    (hCsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))))
  have haL : a ∉ L := fun hx ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))))).1 rfl
  have hbL : b ∉ L := fun hx ↦ (Finset.mem_erase.mp (hCsub
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx))))).1 rfl
  have haR : a ∉ R := fun hx ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))))).1 rfl
  have hbR : b ∉ R := fun hx ↦ (Finset.mem_erase.mp (hCsub
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hx))))).1 rfl
  have haM : a ∉ M := fun hx ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase
    (hCsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))))).1 rfl
  have hbM : b ∉ M := fun hx ↦ (Finset.mem_erase.mp
    (hCsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))).1 rfl
  have hmL : m ∉ L := by cases left with | none => simp [L] | some tL => exact hL.2
  have hmR : m ∉ R := by cases right with | none => simp [R] | some tR => exact hR.2
  have hmM : m ∉ M := by cases side with | none => simp [M] | some tS => exact hM.2
  have hT_L : IsSubtreeSet T (insert a (insert m L)) := by
    cases left with
    | none => exact isSubtreeSet_pair hL
    | some tL => exact (Cluster2.Valid.isCluster2 hL.1).isSubtreeSet_insert2
  have hT_R : IsSubtreeSet T (insert m (insert b R)) := by
    cases right with
    | none => exact isSubtreeSet_pair hR
    | some tR => exact (Cluster2.Valid.isCluster2 hR.1).isSubtreeSet_insert2
  have hT_M : IsSubtreeSet T (insert m M) := by
    cases side with
    | none => exact isSubtreeSet_singleton T m
    | some tS => exact (Cluster1.Valid.isCluster1 hM.1).isSubtreeSet_insert hS
  have hbdL : ∀ u ∈ L, ∀ v ∈ S, T.Adj u v → v ∈ L ∨ v = a ∨ v = m := fun u hu v hv hadj ↦ by
    cases left with
    | none => simp [L] at hu
    | some tL =>
      exact (isCluster2_iff.mp (Cluster2.Valid.isCluster2 hL.1)).2.2.2.2.2.2.2 u hu v hv hadj
  have hbdR : ∀ u ∈ R, ∀ v ∈ S, T.Adj u v → v ∈ R ∨ v = m ∨ v = b := fun u hu v hv hadj ↦ by
    cases right with
    | none => simp [R] at hu
    | some tR =>
      exact (isCluster2_iff.mp (Cluster2.Valid.isCluster2 hR.1)).2.2.2.2.2.2.2 u hu v hv hadj
  have hbdM : ∀ u ∈ M, ∀ v ∈ S, T.Adj u v → v ∈ M ∨ v = m := fun u hu v hv hadj ↦ by
    cases side with
    | none => simp [M] at hu
    | some tS => exact (Cluster1.Valid.isCluster1 hM.1).adj_boundary hu hv hadj
  have haS : a ∈ S := (isCluster2_iff.mp hC).1
  have hbS : b ∈ S := (isCluster2_iff.mp hC).2.1
  refine ⟨hT_L, hT_R, hT_M, hab, hma.symm, hmb.symm, hmL, hbL, haR, hmR, hbR, haM, hmM, hbM,
    hdisjLR', hdisjLM', hdisjRM', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnot_ab⟩
  · intro u hu v hv hadj
    rcases hbdL u hu v (hRsubS hv) hadj with h1 | rfl | rfl
    · exact Finset.disjoint_left.mp hdisjLR' h1 hv
    · exact haR hv
    · exact hmR hv
  · intro u hu v hv hadj
    rcases hbdL u hu v (hMsubS hv) hadj with h1 | rfl | rfl
    · exact Finset.disjoint_left.mp hdisjLM' h1 hv
    · exact haM hv
    · exact hmM hv
  · intro u hu v hv hadj
    rcases hbdR u hu v (hMsubS hv) hadj with h1 | rfl | rfl
    · exact Finset.disjoint_left.mp hdisjRM' h1 hv
    · exact hmM hv
    · exact hbM hv
  · intro v hv hadj
    rcases hbdR v hv a haS hadj.symm with h1 | h2 | h3
    · exact haR h1
    · exact hma h2.symm
    · exact hab h3
  · intro v hv hadj
    rcases hbdM v hv a haS hadj.symm with h1 | h2
    · exact haM h1
    · exact hma h2.symm
  · intro u hu hadj
    rcases hbdL u hu b hbS hadj.symm with h1 | h2 | h3
    · exact hbL h1
    · exact hab h2.symm
    · exact hmb h3.symm
  · intro v hv hadj
    rcases hbdM v hv b hbS hadj.symm with h1 | h2
    · exact hbM h1
    · exact hmb h2.symm

/-- Joint Soundness Theorem for `dpCluster1M` and `dpCluster2M`:
every entry `(π, p)` stored in `dpCluster1M` / `dpCluster2M` is structurally valid and satisfies
`Profile1OK` / `Profile2OK` at the cluster's exact height! -/
theorem dpCluster_sound [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {w : V → ℕ} (hw : ∀ v, 1 ≤ w v)
    {K W Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (∀ (t : Cluster1 V) (a : V), t.Valid T S a →
      ∀ π p, (dpCluster1M w K W Δ hΔ t).ret π = some p →
        ValidPlan1 T t.verts a p ∧ Profile1OK w t.height a π p) ∧
    (∀ (t : Cluster2 V) (a b : V), t.Valid T S a b →
      ∀ π p, (dpCluster2M w K W Δ hΔ t).ret π = some p →
        ValidPlan2 T t.verts a b p ∧ Profile2OK w t.height a b π p) := by
  have hmut :
      ∀ (n : ℕ),
      (∀ (t : Cluster1 V), t.nodeCount ≤ n → ∀ a, t.Valid T S a →
        ∀ π p, (dpCluster1M w K W Δ hΔ t).ret π = some p →
          ValidPlan1 T t.verts a p ∧ Profile1OK w t.height a π p) ∧
      (∀ (t : Cluster2 V), t.nodeCount ≤ n → ∀ a b, t.Valid T S a b →
        ∀ π p, (dpCluster2M w K W Δ hΔ t).ret π = some p →
          ValidPlan2 T t.verts a b p ∧ Profile2OK w t.height a b π p) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro t hle
        cases t with
        | leaf _ _ => rw [Cluster1.nodeCount_leaf] at hle; omega
        | merge _ _ _ => rw [Cluster1.nodeCount_merge] at hle; omega
        | split _ _ _ _ => rw [Cluster1.nodeCount_split] at hle; omega
      · intro t hle
        cases t with
        | leaf _ _ _ => rw [Cluster2.nodeCount_leaf] at hle; omega
        | split _ _ _ _ _ _ => rw [Cluster2.nodeCount_split] at hle; omega
    | succ n ih =>
      constructor
      · intro t hle a hV π p hret
        cases t with
        | leaf u a' =>
          rw [Cluster1.valid_leaf_iff] at hV
          obtain ⟨ha', hC⟩ := hV; subst a'
          have hua : u ≠ a := fun h ↦
            (Finset.mem_erase.mp ((isCluster1_iff.mp hC).2.2.1 (Finset.mem_singleton_self u))).1 h
          exact dpLeaf1M_sound hΔ hua hret
        | merge a' t₁ t₂ =>
          rw [Cluster1.valid_merge_iff] at hV
          obtain ⟨ha', hV₁, hV₂, hdisj, _⟩ := hV; subst a'
          rw [Cluster1.nodeCount_merge] at hle
          rw [dpCluster1M_merge] at hret
          simp only [TimeM.ret_bind] at hret
          rcases tabulateAllM_sound (K + 1) _ _ hret with h0 | ⟨x, hfx⟩
          · simp at h0
          · rw [Cluster1.verts_merge, Cluster1.height_merge]
            exact candMerge1_sound hw hS hV₁.isCluster1 hV₂.isCluster1 hdisj
              (ih.1 t₁ (by omega) a hV₁) (ih.1 t₂ (by omega) a hV₂) hfx
        | split a' b mid rest =>
          rw [Cluster1.valid_split_iff] at hV
          obtain ⟨ha', hC, hb_in, hM, hR, hdisj⟩ := hV; subst a'
          rw [Cluster1.nodeCount_split] at hle
          rw [dpCluster1M_split] at hret
          simp only [TimeM.ret_bind] at hret
          have hab : a ≠ b := (Finset.mem_erase.mp hb_in).1.symm
          set M := match mid with | none => ∅ | some tM => tM.verts
          set R := match rest with | none => ∅ | some tR => tR.verts
          have hT_M : IsSubtreeSet T (insert a (insert b M)) := by
            cases mid with
            | none => exact isSubtreeSet_pair hM
            | some tM => exact (Cluster2.Valid.isCluster2 hM.1).isSubtreeSet_insert2
          have hT_R : IsSubtreeSet T (insert b R) := by
            cases rest with
            | none => exact isSubtreeSet_singleton T b
            | some tR => exact (Cluster1.Valid.isCluster1 hR.1).isSubtreeSet_insert hS
          have hbM : b ∉ M := by cases mid with | none => simp [M] | some tM => exact hM.2
          have hbR : b ∉ R := by cases rest with | none => simp [R] | some tR => exact hR.2
          have hC_sub := (isCluster1_iff.mp hC).2.2.1
          rw [Cluster1.verts_split] at hC_sub
          have haR : a ∉ R := fun ha ↦
            (Finset.mem_erase.mp (hC_sub
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)))).1 rfl
          have hRsubS : R ⊆ S := fun x hx ↦
            Finset.erase_subset a S (hC_sub
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
          have hMsubS : M ⊆ S := fun x hx ↦
            Finset.erase_subset a S (hC_sub
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
          have hno_MR : ∀ u ∈ M, ∀ v ∈ R, ¬ T.Adj u v := fun u hu v hv hadj ↦ by
            cases rest with
            | none => simp [R] at hv
            | some tR =>
              rcases (Cluster1.Valid.isCluster1 hR.1).adj_boundary hv (hMsubS hu) hadj.symm with
                h1 | rfl
              · exact Finset.disjoint_left.mp hdisj hu h1
              · exact hbM hu
          have hno_aR : ∀ v ∈ R, ¬ T.Adj a v := fun v hv hadj ↦ by
            cases rest with
            | none => simp [R] at hv
            | some tR =>
              rcases (Cluster1.Valid.isCluster1 hR.1).adj_boundary hv
                (isCluster1_iff.mp hC).1 hadj.symm with h1 | h2
              · exact haR h1
              · exact hab h2
          have htM : ∀ π' p',
              (match mid with
                | none => dpEmpty2M w K W Δ hΔ a b
                | some tM => dpCluster2M w K W Δ hΔ tM).ret π' = some p' →
              ValidPlan2 T M a b p' ∧
                Profile2OK w (match mid with | none => 0 | some tM => tM.height) a b π' p' := by
            cases mid with
            | none => exact fun π' p' h ↦ dpEmpty2M_sound hΔ hab h
            | some tM => dsimp only at hle ⊢; exact ih.2 tM (by omega) a b hM.1
          have htR : ∀ π' p',
              (match rest with
                | none => dpEmpty1M w K W Δ hΔ b
                | some tR => dpCluster1M w K W Δ hΔ tR).ret π' = some p' →
              ValidPlan1 T R b p' ∧
                Profile1OK w (match rest with | none => 0 | some tR => tR.height) b π' p' := by
            cases rest with
            | none => exact fun π' p' h ↦ dpEmpty1M_sound hΔ h
            | some tR => dsimp only at hle ⊢; exact ih.1 tR (by omega) b hR.1
          rcases tabulateAllM_sound (K * K + 1) _ _ hret with h0 | ⟨x, hfx⟩
          · simp at h0
          · rw [Cluster1.verts_split, Cluster1.height_split]
            exact candSplit1_sound hw hT_M hT_R hab hbM haR hbR hdisj hno_MR hno_aR htM htR hfx
      · intro t hle a b hV π p hret
        cases t with
        | leaf u a' b' =>
          rw [Cluster2.valid_leaf_iff] at hV
          obtain ⟨ha', hb', hC⟩ := hV; subst a'; subst b'
          exact dpLeaf2M_sound hT hw hΔ hC hret
        | split a' b' m left right side =>
          have hV' := hV
          rw [Cluster2.valid_split_iff] at hV'
          obtain ⟨ha', hb', _, _, hL, hR, hM, _, _, _⟩ := hV'; subst a'; subst b'
          obtain ⟨hT_L, hT_R, hT_S, hab, ham, hbm, hmL, hbL, haR, hmR, hbR, haS, hmS, hbS,
            hdisjLR, hdisjLS, hdisjRS, hno_LR, hno_LS, hno_RS, hno_aR, hno_aS, hno_bL, hno_bS,
            hno_ab⟩ := cluster2_split_geom hT hS hV
          rw [Cluster2.nodeCount_split] at hle
          rw [dpCluster2M_split] at hret
          simp only [TimeM.ret_bind] at hret
          set L := left.elim ∅ Cluster2.verts
          set R := right.elim ∅ Cluster2.verts
          set M := side.elim ∅ Cluster1.verts
          set hLh := match left with | none => 0 | some tL => tL.height
          set hRh := match right with | none => 0 | some tR => tR.height
          set hSh := match side with | none => 0 | some tS => tS.height
          have htL : ∀ π' p',
              (match left with
                | none => dpEmpty2M w K W Δ hΔ a m
                | some tL => dpCluster2M w K W Δ hΔ tL).ret π' = some p' →
              ValidPlan2 T L a m p' ∧ Profile2OK w hLh a m π' p' := by
            cases left with
            | none => exact fun π' p' h ↦ dpEmpty2M_sound hΔ ham h
            | some tL => dsimp only at hle ⊢; exact ih.2 tL (by omega) a m hL.1
          have htR : ∀ π' p',
              (match right with
                | none => dpEmpty2M w K W Δ hΔ m b
                | some tR => dpCluster2M w K W Δ hΔ tR).ret π' = some p' →
              ValidPlan2 T R m b p' ∧ Profile2OK w hRh m b π' p' := by
            cases right with
            | none => exact fun π' p' h ↦ dpEmpty2M_sound hΔ hbm.symm h
            | some tR => dsimp only at hle ⊢; exact ih.2 tR (by omega) m b hR.1
          have htS : ∀ π' p',
              (match side with
                | none => dpEmpty1M w K W Δ hΔ m
                | some tS => dpCluster1M w K W Δ hΔ tS).ret π' = some p' →
              ValidPlan1 T M m p' ∧ Profile1OK w hSh m π' p' := by
            cases side with
            | none => exact fun π' p' h ↦ dpEmpty1M_sound hΔ h
            | some tS => dsimp only at hle ⊢; exact ih.1 tS (by omega) m hM.1
          rw [cluster2_verts_split]
          rw [Cluster2.height_split]
          rcases tabulateAllM_sound (K * K + 1) _ _ hret with h2 | ⟨x, hfx⟩
          · rcases tabulateAllM_sound (K * K + 1) _ _ h2 with h1 | ⟨x, hfx⟩
            · rcases tabulateAllM_sound (K + 1) _ _ h1 with h0 | ⟨x, hfx⟩
              · simp at h0
              · exact candSplit2MFork_sound hw hT_L hT_R hT_S hab hbm hmL hbL haR hmR haS hmS hbS
                  hdisjLR hdisjLS hdisjRS hno_LR hno_LS hno_RS hno_aR hno_aS hno_bL hno_bS
                  hno_ab htL htR htS hfx
            · exact candSplit2LeftFirst_sound hw hT_L hT_R hT_S hab ham hbm hmL hbL haR hmR hbR
                haS hmS hbS hdisjLR hdisjLS hdisjRS hno_LR hno_LS hno_RS hno_aR hno_aS hno_bL
                hno_bS hno_ab htL htR htS hfx
          · rw [candSplit2RightFirst_apply] at hfx
            rw [Option.map_eq_some_iff] at hfx
            obtain ⟨⟨π', p'⟩, hlf, hsw⟩ := hfx
            simp only [Prod.mk.injEq] at hsw
            obtain ⟨rfl, rfl⟩ := hsw
            have haL : a ∉ L := by
              have hCsub := (isCluster2_iff.mp (Cluster2.Valid.isCluster2 hV)).2.2.2.2.1
              rw [cluster2_verts_split] at hCsub
              exact fun hx ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase
                (hCsub (Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_union_left _ hx)))))).1 rfl
            have htR_sw : ∀ (π₀ : Profile2 K W Δ) (p₀ : Plan2 V K),
                (match right with
                  | none => dpEmpty2M w K W Δ hΔ m b
                  | some tR => dpCluster2M w K W Δ hΔ tR).ret.swap π₀ = some p₀ →
                ValidPlan2 T R b m p₀ ∧ Profile2OK w hRh b m π₀ p₀ := by
              intro π₀ p₀ h0
              rw [DPTable2.swap_apply] at h0
              rw [Option.map_eq_some_iff] at h0
              obtain ⟨q, hq, rfl⟩ := h0
              obtain ⟨hVq, hCq⟩ := htR π₀.swap q hq
              exact ⟨validPlan2_swap hVq, by simpa [Profile2.swap_swap] using profile2OK_swap hCq⟩
            have htL_sw : ∀ (π₀ : Profile2 K W Δ) (p₀ : Plan2 V K),
                (match left with
                  | none => dpEmpty2M w K W Δ hΔ a m
                  | some tL => dpCluster2M w K W Δ hΔ tL).ret.swap π₀ = some p₀ →
                ValidPlan2 T L m a p₀ ∧ Profile2OK w hLh m a π₀ p₀ := by
              intro π₀ p₀ h0
              rw [DPTable2.swap_apply] at h0
              rw [Option.map_eq_some_iff] at h0
              obtain ⟨q, hq, rfl⟩ := h0
              obtain ⟨hVq, hCq⟩ := htL π₀.swap q hq
              exact ⟨validPlan2_swap hVq, by simpa [Profile2.swap_swap] using profile2OK_swap hCq⟩
            have hT_R_sw : IsSubtreeSet T (insert b (insert m R)) := by
              rwa [Finset.insert_comm b m R]
            have hT_L_sw : IsSubtreeSet T (insert m (insert a L)) := by
              rwa [Finset.insert_comm m a L]
            obtain ⟨hVp', hCp'⟩ := candSplit2LeftFirst_sound hw hT_R_sw hT_L_sw hT_S hab.symm hbm
              ham hmR haR hbL hmL haL hbS hmS haS hdisjLR.symm hdisjRS hdisjLS
              (fun u hu v hv h ↦ hno_LR v hv u hu h.symm) hno_RS hno_LS hno_bL hno_bS hno_aR
              hno_aS (fun h ↦ hno_ab h.symm) htR_sw htL_sw htS hlf
            have hU : insert m (R ∪ L ∪ M) = insert m (L ∪ R ∪ M) := by
              rw [Finset.union_comm R L]
            have hmax : max (max hRh hLh) hSh + 1 = max (max hLh hRh) hSh + 1 := by omega
            exact ⟨hU ▸ validPlan2_swap hVp', hmax ▸ profile2OK_swap hCp'⟩
  exact ⟨fun t a hV ↦ hmut t.nodeCount |>.1 t le_rfl a hV,
    fun t a b hV ↦ hmut t.nodeCount |>.2 t le_rfl a b hV⟩

/-- **Root Soundness Theorem (`dpRootM_sound`)**:
if `dpRootM` returns `some D`, then `D` is a valid decision tree for `T[S]` with
`D.natCost w ≤ W + (4 * CT.height + 3) * Δ`! -/
theorem dpRootM_sound [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {w : V → ℕ} (hw : ∀ v, 1 ≤ w v)
    {K W Δ : ℕ} (hΔ : 1 ≤ Δ) {CT : RootCluster V} (hCT : CT.Valid T S)
    {D : SearchTree V} (hret : (dpRootM w K W Δ hΔ CT).ret = some D) :
    IsDecisionTree T S D ∧ D.natCost w ≤ W + (4 * CT.height + 3) * Δ := by
  rw [dpRootM_eq] at hret
  rw [TimeM.ret_bind] at hret
  obtain ⟨π, hfx⟩ := findFirstAllM_sound (K * K + 1) _ hret
  set tbl :=
    (match CT.rest with
      | none => dpEmpty1M w K W Δ hΔ CT.root
      | some tR => dpCluster1M w K W Δ hΔ tR).ret
  change (match tbl π with
    | none => none
    | some p =>
      if ∀ r : Fin K, r.1 ≤ π.rA.1 →
          (0 < (π.s r).1 ∨ 0 < (π.b r).1 ∨ r = π.rA) →
          (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 < r.1),
            ((π.s j).1 + (π.b j).1)) < (r.1 + 1) * Δ then
        some (p.compile CT.root)
      else none) = some D at hfx
  cases htbl : tbl π with
  | none => rw [htbl] at hfx; simp at hfx
  | some p =>
    rw [htbl] at hfx
    split_ifs at hfx with hpref
    simp only [Option.some.injEq] at hfx; subst hfx
    have hV_and_C : ValidPlan1 T (S.erase CT.root) CT.root p ∧
        Profile1OK w CT.height CT.root π p := by
      obtain ⟨hrootS, _, hrest⟩ := hCT
      cases hr : CT.rest with
      | none =>
        dsimp only [tbl] at htbl
        simp only [hr] at hrest htbl
        have hE : S.erase CT.root = ∅ := by rw [hrest]; simp
        obtain ⟨hV, hC⟩ := dpEmpty1M_sound (T := T) hΔ htbl
        exact ⟨hE ▸ hV, hC.mono_height (Nat.zero_le _)⟩
      | some tR =>
        dsimp only [tbl] at htbl
        simp only [hr] at hrest htbl
        obtain ⟨hV, hC⟩ := (dpCluster_sound hT hS hw hΔ).1 tR CT.root hrest.1 π p htbl
        exact ⟨hrest.2 ▸ hV, hC.mono_height (by simp [RootCluster.height_eq, hr])⟩
    obtain ⟨hV, hC⟩ := hV_and_C
    obtain ⟨hps, hpb, _, _, _, _, _⟩ := plan1CostOK_iff.mp hC
    have hins : insert CT.root (S.erase CT.root) = S := Finset.insert_erase hCT.1
    refine ⟨hins ▸ (validPlan1_iff.mp hV).2, ?_⟩
    have hcomp := Plan1.compile_natCost_le hC 0 0 (Nat.zero_le _) (fun _ h ↦ by omega)
      (fun r ↦ (π.s r).2) (fun r _ hrA hact ↦ by
        have hact' : 0 < (π.s r).1 ∨ 0 < (π.b r).1 ∨ r = π.rA := by
          rcases hact with h1 | h2 | h3
          · left; rw [← hps r]
            cases hls : p.small r with
            | nil => exact absurd hls h1
            | cons st rest => rw [stepsWeight_cons]; have := hw st.q; omega
          · right; left; rw [← hpb r]
            cases hbg : p.big r with
            | none => exact absurd hbg h2
            | some st => dsimp only; have := hw st.q; omega
          · exact Or.inr (Or.inr h3)
        simpa using hpref r hrA hact')
    simpa using hcomp

/-- Coarse upper bound on the tick count of `dpRootM`: bounded by
`8 * CT.nodeCount * (K^2 + 1) * (N₂^2 * N₁ + K^2 + 1)`. -/
theorem dpRootM_time_le {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (CT : RootCluster V) :
    let N₁ := Fintype.card (Profile1 K W Δ)
    let N₂ := Fintype.card (Profile2 K W Δ)
    let perNode := 8 * (K * K + 1) * (N₂ * N₂ * N₁ + K * K + 1)
    (dpRootM w K W Δ hΔ CT).time ≤ CT.nodeCount * perNode := by
  set N₁ := Fintype.card (Profile1 K W Δ)
  set N₂ := Fintype.card (Profile2 K W Δ)
  set perNode := 8 * (K * K + 1) * (N₂ * N₂ * N₁ + K * K + 1)
  have hN1_pos : 1 ≤ N₁ := by
    rw [show N₁ = Fintype.card (Profile1 K W Δ) from rfl, card_profile1]
    exact Nat.mul_pos (Nat.mul_pos hK (pow_pos (by omega) K)) (pow_pos (Nat.succ_pos W) K)
  have hN2_pos : 1 ≤ N₂ := by
    rw [show N₂ = Fintype.card (Profile2 K W Δ) from rfl, card_profile2]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hK 3))
      (Nat.succ_pos W)) (pow_pos (by omega) (3 * K))) (pow_pos (Nat.succ_pos W) (3 * K))
  have hN1_le_N2 : N₁ ≤ N₂ := by
    rw [show N₁ = Fintype.card (Profile1 K W Δ) from rfl,
        show N₂ = Fintype.card (Profile2 K W Δ) from rfl, card_profile1, card_profile2]
    have hK_le : K ≤ 3 * K ^ 3 * (W + 1) := by
      have : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
      nlinarith
    have hD_le : (2 * Δ) ^ K ≤ (2 * Δ) ^ (3 * K) := Nat.pow_le_pow_right (by omega) (by omega)
    have hW_le : (W + 1) ^ K ≤ (W + 1) ^ (3 * K) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul hK_le hD_le) hW_le
  have hE1 : ∀ a, (dpEmpty1M w K W Δ hΔ a).time ≤ K * (K + 1) + 1 := fun a ↦ by
    simp [dpEmpty1M_eq, tabulateAllM_time]
  have hE2 : ∀ a b, (dpEmpty2M w K W Δ hΔ a b).time ≤ 2 * (K * K * (K + 1) + 1) := fun a b ↦ by
    simp only [dpEmpty2M_eq, TimeM.time_bind, tabulateAllM_time, Fintype.card_prod,
      Fintype.card_fin]
    omega
  have hL1 : ∀ u a, (dpLeaf1M w K W Δ hΔ u a).time ≤
      (2 * K * K + K) * (K + 1) + 2 := fun u a ↦ by
    simp only [dpLeaf1M_eq, TimeM.time_bind, tabulateAllM_time, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring_nf; omega
  have hmut : ∀ n,
      (∀ t : Cluster1 V, t.nodeCount ≤ n →
        (dpCluster1M w K W Δ hΔ t).time ≤ t.nodeCount * perNode) ∧
      (∀ t : Cluster2 V, t.nodeCount ≤ n →
        (dpCluster2M w K W Δ hΔ t).time ≤ t.nodeCount * perNode) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun t h ↦ by
          cases t with
          | leaf _ _ => rw [Cluster1.nodeCount_leaf] at h; omega
          | merge _ _ _ => rw [Cluster1.nodeCount_merge] at h; omega
          | split _ _ _ _ => rw [Cluster1.nodeCount_split] at h; omega,
        fun t h ↦ by
          cases t with
          | leaf _ _ _ => rw [Cluster2.nodeCount_leaf] at h; omega
          | split _ _ _ _ _ _ => rw [Cluster2.nodeCount_split] at h; omega⟩
    | succ n ih =>
      have hK_le_K2 : K ≤ K * K := Nat.le_mul_self K
      have hK1_le : K + 1 ≤ K * K + 1 := by omega
      have hprod_pos : 1 ≤ N₂ * N₂ * N₁ := Nat.mul_pos (Nat.mul_pos hN2_pos hN2_pos) hN1_pos
      have hopt1 : ∀ (x : V) (o : Option (Cluster1 V)),
          o.elim 0 Cluster1.nodeCount ≤ n →
          (o.elim (dpEmpty1M w K W Δ hΔ x) (dpCluster1M w K W Δ hΔ)).time ≤
          o.elim 0 Cluster1.nodeCount * perNode + (K * (K + 1) + 1) := by
        intro x o ho
        cases o with
        | none => simpa using hE1 x
        | some t => have := ih.1 t ho; dsimp only [Option.elim] at *; omega
      have hopt2 : ∀ (x y : V) (o : Option (Cluster2 V)),
          o.elim 0 Cluster2.nodeCount ≤ n →
          (o.elim (dpEmpty2M w K W Δ hΔ x y) (dpCluster2M w K W Δ hΔ)).time ≤
          o.elim 0 Cluster2.nodeCount * perNode + 2 * (K * K * (K + 1) + 1) := by
        intro x y o ho
        cases o with
        | none => simpa using hE2 x y
        | some t => have := ih.2 t ho; dsimp only [Option.elim] at *; omega
      constructor
      · intro t hle
        cases t with
        | leaf u a =>
          simp only [dpCluster1M_leaf, Cluster1.nodeCount_leaf, one_mul]
          have := hL1 u a
          have h1 : 2 * K * K + K ≤ 3 * (K * K) := by
            have : 2 * K * K = 2 * (K * K) := by ring
            omega
          have h2 : (2 * K * K + K) * (K + 1) ≤ 3 * (K * K) * (K * K + 1) :=
            Nat.mul_le_mul h1 hK1_le
          dsimp only [perNode]
          nlinarith
        | merge a t₁ t₂ =>
          rw [Cluster1.nodeCount_merge] at hle ⊢
          simp only [dpCluster1M_merge, TimeM.time_bind, tabulateAllM_time, Fintype.card_prod]
          have h1 := ih.1 t₁ (by omega)
          have h2 := ih.1 t₂ (by omega)
          have hprod : N₁ * N₁ ≤ N₂ * N₂ * N₁ := by
            have : N₁ * N₁ ≤ N₂ * N₂ := Nat.mul_le_mul hN1_le_N2 hN1_le_N2
            nlinarith
          have hstep : N₁ * N₁ * (K + 1) + 1 ≤ perNode := by
            have : N₁ * N₁ * (K + 1) ≤ (N₂ * N₂ * N₁) * (K * K + 1) :=
              Nat.mul_le_mul hprod hK1_le
            dsimp only [perNode]; nlinarith
          have hmul : (t₁.nodeCount + t₂.nodeCount + 1) * perNode =
              t₁.nodeCount * perNode + t₂.nodeCount * perNode + perNode := by ring
          rw [show Fintype.card (Profile1 K W Δ) = N₁ from rfl]
          omega
        | split a b mid rest =>
          rw [cluster1_nodeCount_split] at hle ⊢
          rw [dpCluster1M_split_time]
          have hM_t := hopt2 a b mid (by omega)
          have hR_t := hopt1 b rest (by omega)
          have hprod : N₂ * N₁ ≤ N₂ * N₂ * N₁ := by
            have : N₂ ≤ N₂ * N₂ := Nat.le_mul_self N₂
            exact Nat.mul_le_mul_right N₁ this
          have hrem : 2 * (K * K * (K + 1) + 1) + (K * (K + 1) + 1) +
              (N₂ * N₁ * (K * K + 1) + 1) ≤ perNode := by
            have h1 : N₂ * N₁ * (K * K + 1) ≤ N₂ * N₂ * N₁ * (K * K + 1) :=
              Nat.mul_le_mul_right _ hprod
            have h1' : 2 * K * K + K ≤ 3 * (K * K) := by
              have : 2 * K * K = 2 * (K * K) := by ring
              omega
            have h2 : (2 * K * K + K) * (K + 1) ≤ 3 * (K * K) * (K * K + 1) :=
              Nat.mul_le_mul h1' hK1_le
            dsimp only [perNode]; nlinarith
          have hmul_eq :
              (mid.elim 0 Cluster2.nodeCount + rest.elim 0 Cluster1.nodeCount + 1) * perNode =
              mid.elim 0 Cluster2.nodeCount * perNode +
              rest.elim 0 Cluster1.nodeCount * perNode + perNode := by
            ring
          rw [show Fintype.card (Profile2 K W Δ) = N₂ from rfl,
              show Fintype.card (Profile1 K W Δ) = N₁ from rfl]
          omega
      · intro t hle
        cases t with
        | leaf u a b =>
          simp only [dpCluster2M_leaf, dpLeaf2M_eq, Cluster2.nodeCount_leaf, one_mul,
            TimeM.time_bind, tabulateAllM_time, Fintype.card_prod, Fintype.card_fin]
          have h1 := hL1 u b
          have h2 := hL1 u a
          have hK_le_N2 : K ≤ N₂ := by
            rw [show N₂ = Fintype.card (Profile2 K W Δ) from rfl, card_profile2]
            have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
            have hP1 : 1 ≤ (W + 1) := Nat.succ_pos W
            have hP2 : 1 ≤ (2 * Δ) ^ (3 * K) := Nat.pow_pos (show 0 < 2 * Δ by omega)
            have hP3 : 1 ≤ (W + 1) ^ (3 * K) := pow_pos (Nat.succ_pos W) _
            have hbig : 3 * K ^ 3 ≤
                3 * K ^ 3 * (W + 1) * (2 * Δ) ^ (3 * K) * (W + 1) ^ (3 * K) := by
              calc 3 * K ^ 3 ≤ 3 * K ^ 3 * (W + 1) := Nat.le_mul_of_pos_right _ hP1
                _ ≤ 3 * K ^ 3 * (W + 1) * (2 * Δ) ^ (3 * K) := Nat.le_mul_of_pos_right _ hP2
                _ ≤ _ := Nat.le_mul_of_pos_right _ hP3
            calc K ≤ K ^ 3 := hK3
              _ ≤ 3 * K ^ 3 := Nat.le_mul_of_pos_left _ (by decide)
              _ ≤ _ := hbig
          have hK3_le : K * (K * K) ≤ N₂ * N₂ * N₁ := by
            have hK2_le : K * K ≤ N₂ * N₂ := Nat.mul_le_mul hK_le_N2 hK_le_N2
            have hK_le_N1 : K ≤ N₁ := by
              rw [show N₁ = Fintype.card (Profile1 K W Δ) from rfl, card_profile1]
              have hP1 : 1 ≤ (2 * Δ) ^ K := Nat.pow_pos (show 0 < 2 * Δ by omega)
              have hP2 : 1 ≤ (W + 1) ^ K := pow_pos (Nat.succ_pos W) _
              calc K ≤ K * (2 * Δ) ^ K := Nat.le_mul_of_pos_right _ hP1
                _ ≤ _ := Nat.le_mul_of_pos_right _ hP2
            have : K * (K * K) = (K * K) * K := by ring
            rw [this]; exact Nat.mul_le_mul hK2_le hK_le_N1
          have hKN1 : K * N₁ ≤ N₂ * N₂ * N₁ := by
            have : K ≤ N₂ * N₂ := le_trans hK_le_N2 (Nat.le_mul_self N₂)
            exact Nat.mul_le_mul_right N₁ this
          have h3 : (K * (K * K) + K * N₁ + K * N₁) * (K + 1) ≤
              3 * (N₂ * N₂ * N₁) * (K * K + 1) :=
            Nat.mul_le_mul (by omega) hK1_le
          have h4' : 2 * K * K + K ≤ 3 * (K * K) := by
            have : 2 * K * K = 2 * (K * K) := by ring
            omega
          have h4 : (2 * K * K + K) * (K + 1) ≤ 3 * (K * K) * (K * K + 1) :=
            Nat.mul_le_mul h4' hK1_le
          rw [show Fintype.card (Profile1 K W Δ) = N₁ from rfl]
          dsimp only [perNode]
          nlinarith
        | split a b m left right side =>
          rw [cluster2_nodeCount_split] at hle ⊢
          rw [dpCluster2M_split_time]
          have hL_t := hopt2 a m left (by omega)
          have hR_t := hopt2 m b right (by omega)
          have hS_t := hopt1 m side (by omega)
          have hrem : 2 * (K * K * (K + 1) + 1) + 2 * (K * K * (K + 1) + 1) +
              (K * (K + 1) + 1) + (N₂ * (N₂ * N₁) * (K + 1) + 1) +
              (N₂ * (N₂ * N₁) * (K * K + 1) + 1) +
              (N₂ * (N₂ * N₁) * (K * K + 1) + 1) ≤ perNode := by
            have hassoc : N₂ * (N₂ * N₁) = N₂ * N₂ * N₁ := by ring
            rw [hassoc]
            have h1 : N₂ * N₂ * N₁ * (K + 1) ≤ N₂ * N₂ * N₁ * (K * K + 1) :=
              Nat.mul_le_mul_left _ hK1_le
            have h2' : 4 * K * K + K ≤ 5 * (K * K) := by
              have : 4 * K * K = 4 * (K * K) := by ring
              omega
            have h2 : (4 * K * K + K) * (K + 1) ≤ 5 * (K * K) * (K * K + 1) :=
              Nat.mul_le_mul h2' hK1_le
            dsimp only [perNode]
            nlinarith
          have hmul_eq :
              (left.elim 0 Cluster2.nodeCount + right.elim 0 Cluster2.nodeCount +
                side.elim 0 Cluster1.nodeCount + 1) * perNode =
              left.elim 0 Cluster2.nodeCount * perNode +
              right.elim 0 Cluster2.nodeCount * perNode +
              side.elim 0 Cluster1.nodeCount * perNode + perNode := by
            ring
          rw [show Fintype.card (Profile2 K W Δ) = N₂ from rfl,
              show Fintype.card (Profile1 K W Δ) = N₁ from rfl]
          omega
  rw [dpRootM_eq, RootCluster.nodeCount_eq]
  rw [TimeM.time_bind]
  have hN1_le_prod : N₁ ≤ N₂ * N₂ * N₁ := by
    have : 1 ≤ N₂ * N₂ := Nat.mul_pos hN2_pos hN2_pos
    nlinarith
  have hfind_le : N₁ * (K * K + 1) + 1 + (K * (K + 1) + 1) ≤ perNode := by
    have h1 : N₁ * (K * K + 1) ≤ N₂ * N₂ * N₁ * (K * K + 1) := Nat.mul_le_mul_right _ hN1_le_prod
    have hK1_le : K + 1 ≤ K * K + 1 := by have := Nat.le_mul_self K; omega
    have h2 : K * (K + 1) ≤ (K * K) * (K * K + 1) := Nat.mul_le_mul (Nat.le_mul_self K) hK1_le
    dsimp only [perNode]; nlinarith
  have hfind_gen : ∀ f : Profile1 K W Δ → Option (SearchTree V),
      (findFirstAllM (K * K + 1) f).time ≤ N₁ * (K * K + 1) + 1 :=
    fun f ↦ findFirstAllM_time_le (K * K + 1) f
  cases hr : CT.rest with
  | none =>
    exact Nat.le_trans (Nat.add_le_add (hE1 CT.root) (hfind_gen _))
      (by dsimp only; dsimp only [perNode] at hfind_le; omega)
  | some tR =>
    have hR := (hmut tR.nodeCount).1 tR le_rfl
    have hmul : (tR.nodeCount + 1) * perNode = tR.nodeCount * perNode + perNode := by ring
    exact Nat.le_trans (Nat.add_le_add hR (hfind_gen _))
      (by dsimp only; change _ ≤ (tR.nodeCount + 1) * perNode; omega)

end SoundnessAndTime

end Papers.arxiv_2504_17887
