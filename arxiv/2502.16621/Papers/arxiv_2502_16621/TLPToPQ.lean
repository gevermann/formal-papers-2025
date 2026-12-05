module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.PQToTLP
public import Papers.arxiv_2502_16621.LevelMatching

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Reduction from Proper `𝒯`-Level Planarity to `SeqPQ` (`lem:tlp2pqprob`)

This module formalizes Lemma `lem:tlp2pqprob` (`main.tex:462-474`): given any concrete proper
`𝒯`-Level Planarity instance `I`, `tlpToSeqPQ I` produces in linear time (`≤ 14 * I.size`) and
linear output size (`≤ 9 * I.size`) an equivalent Sequential PQ-Ordering instance
`tlpToSeqPQVal I`, by first reducing `I` to a matching via `tlpToMatching` and then replacing each
level's half-edge laminar tree with the corresponding edge-indexed P-node-only PQ-tree.
-/

public section

namespace Papers.arxiv_2502_16621

open scoped BigOperators

/-! ### Edge-Indexed Level PQ-Trees -/

/-- Edge index `e : Fin I.edges.length` of a matching half-edge `d : Fin (2 * I.edges.length)`. -/
def matchDartEdge (I : TLevelFin) (d : Fin (2 * I.edges.length)) : Fin I.edges.length :=
  ⟨d.val / 2, by omega⟩

/-- Value formula for `matchDartEdge`. -/
theorem matchDartEdge_val (I : TLevelFin) (d : Fin (2 * I.edges.length)) :
    (matchDartEdge I d).val = d.val / 2 := by rfl

/-- Two half-edges on the same level cannot belong to the same proper edge. -/
theorem matchDartEdge_inj_on_level (I : TLevelFin) (d₁ d₂ : Fin (2 * I.edges.length))
    (hl : I.level (dartOwner I d₁) = I.level (dartOwner I d₂))
    (he : matchDartEdge I d₁ = matchDartEdge I d₂) : d₁ = d₂ := by
  have hdiv : d₁.val / 2 = d₂.val / 2 := congrArg Fin.val he
  by_cases h1 : d₁.val % 2 = 0
  · by_cases h2 : d₂.val % 2 = 0
    · exact Fin.ext (by omega)
    · exfalso
      have he1 := (dartOwner_partner_even I d₁ h1).1
      have he2 := (dartOwner_partner_odd I d₂ h2).1
      have hprop := I.edges_proper _ (List.getElem_mem (show d₁.val / 2 < I.edges.length by omega))
      rw [he1, he2] at hl
      have hlv : (I.level (I.edges[d₁.val / 2]'(by omega)).1).val =
          (I.level (I.edges[d₁.val / 2]'(by omega)).2).val := by
        have := congrArg Fin.val hl
        simpa only [hdiv] using this
      omega
  · by_cases h2 : d₂.val % 2 = 0
    · exfalso
      have he1 := (dartOwner_partner_odd I d₁ h1).1
      have he2 := (dartOwner_partner_even I d₂ h2).1
      have hprop := I.edges_proper _ (List.getElem_mem (show d₂.val / 2 < I.edges.length by omega))
      rw [he1, he2] at hl
      have hlv : (I.level (I.edges[d₂.val / 2]'(by omega)).2).val =
          (I.level (I.edges[d₂.val / 2]'(by omega)).1).val := by
        have := congrArg Fin.val hl
        simpa only [hdiv] using this
      omega
    · exact Fin.ext (by omega)

/-- Membership of a half-edge in the leaves of `explodeLaminarTree I (fullLevelTree I i)`. -/
theorem mem_leavesList_explode_fullLevelTree_iff (I : TLevelFin) (i : Fin I.numLevels)
    (d : Fin (2 * I.edges.length)) :
    d ∈ (explodeLaminarTree I (fullLevelTree I i)).leavesList ↔ I.level (dartOwner I d) = i := by
  rw [leavesList_explodeLaminarTree, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hdv⟩
    rw [mem_incidentDarts_iff] at hdv
    rw [hdv]
    exact ((fullLevelTree_spec I i).2 v).mp hv
  · intro hl
    exact ⟨dartOwner I d, ((fullLevelTree_spec I i).2 _).mpr hl,
      (mem_incidentDarts_iff I _ d).mpr rfl⟩

/-- Level `i` laminar tree over edge indices obtained from `tlpToMatchingVal I`. -/
def tlpLevelLaminar (I : TLevelFin) (i : Fin I.numLevels) : LaminarTree (Fin I.edges.length) :=
  (explodeLaminarTree I (fullLevelTree I i)).map (matchDartEdge I)

/-- Level `i` PQ-tree over edge indices (`lem:tlp2pqprob`, `main.tex:469-471`). -/
def tlpLevelPQ (I : TLevelFin) (i : Fin I.numLevels) : PQTree (Fin I.edges.length) :=
  laminarToPQ (tlpLevelLaminar I i)

/-- Unfolding equation for `tlpLevelPQ`. -/
theorem tlpLevelPQ_eq (I : TLevelFin) (i : Fin I.numLevels) :
    tlpLevelPQ I i = laminarToPQ (tlpLevelLaminar I i) := by rfl

/-- Exact characterization of the leaves of `tlpLevelPQ I i`. -/
theorem mem_tlpLevelPQ_leaves_iff (I : TLevelFin) (i : Fin I.numLevels)
    (e : Fin I.edges.length) :
    e ∈ (tlpLevelPQ I i).leaves ↔
      I.level (I.edges[e.val]'e.isLt).1 = i ∨ I.level (I.edges[e.val]'e.isLt).2 = i := by
  rw [PQTree.mem_leaves, tlpLevelPQ_eq, leavesList_laminarToPQ, tlpLevelLaminar,
    LaminarTree.leavesList_map, List.mem_map]
  constructor
  · rintro ⟨d, hd, hde⟩
    rw [mem_leavesList_explode_fullLevelTree_iff] at hd
    have hdiv : d.val / 2 = e.val := congrArg Fin.val hde
    by_cases hm : d.val % 2 = 0
    · left
      have ho := (dartOwner_partner_even I d hm).1
      rw [ho] at hd
      simpa only [hdiv] using hd
    · right
      have ho := (dartOwner_partner_odd I d hm).1
      rw [ho] at hd
      simpa only [hdiv] using hd
  · rintro (h1 | h2)
    · let d : Fin (2 * I.edges.length) := ⟨2 * e.val, by omega⟩
      refine ⟨d, (mem_leavesList_explode_fullLevelTree_iff I i d).mpr ?_,
        Fin.ext (by rw [matchDartEdge_val]; dsimp [d]; omega)⟩
      have ho := (dartOwner_partner_even I d (Nat.mul_mod_right 2 e.val)).1
      have hdiv : d.val / 2 = e.val := by dsimp [d]; omega
      rw [ho]
      simpa only [hdiv] using h1
    · let d : Fin (2 * I.edges.length) := ⟨2 * e.val + 1, by omega⟩
      refine ⟨d, (mem_leavesList_explode_fullLevelTree_iff I i d).mpr ?_,
        Fin.ext (by rw [matchDartEdge_val]; dsimp [d]; omega)⟩
      have ho := (dartOwner_partner_odd I d (by dsimp [d]; omega)).1
      have hdiv : d.val / 2 = e.val := by dsimp [d]; omega
      rw [ho]
      simpa only [hdiv] using h2

/-- Well-formedness of `tlpLevelLaminar I i`. -/
theorem wellFormed_tlpLevelLaminar (I : TLevelFin) (i : Fin I.numLevels) :
    (tlpLevelLaminar I i).WellFormed := by
  rw [LaminarTree.wellFormed_iff, tlpLevelLaminar, LaminarTree.leavesList_map]
  have hwf_m : (explodeLaminarTree I (fullLevelTree I i)).leavesList.Nodup :=
    (LaminarTree.wellFormed_iff _).mp ((tlpToMatchingVal I).trees_wf i)
  refine List.Nodup.map_on ?_ hwf_m
  intro d₁ hd₁ d₂ hd₂ hEq
  rw [mem_leavesList_explode_fullLevelTree_iff] at hd₁ hd₂
  exact matchDartEdge_inj_on_level I d₁ d₂ (hd₁.trans hd₂.symm) hEq

/-! ### Construction, Complexity, and Equivalence of `tlpToSeqPQ` -/

/-- Concrete `SeqPQFin` output of `tlpToSeqPQ` (`lem:tlp2pqprob`, `main.tex:467-474`). -/
@[expose] def tlpToSeqPQVal (I : TLevelFin) : SeqPQFin where
  nX := I.edges.length
  numTrees := I.numLevels
  trees := tlpLevelPQ I
  trees_wf := fun i ↦ by
    rw [tlpLevelPQ_eq]
    exact wellFormed_laminarToPQ (tlpLevelLaminar I i) (wellFormed_tlpLevelLaminar I i)
  cover := fun e ↦
    ⟨I.level (I.edges[e.val]'e.isLt).1, (mem_tlpLevelPQ_leaves_iff I _ e).mpr (Or.inl rfl)⟩
  consecutive_appearance := fun e i j m hij hjm hi hm ↦ by
    rw [mem_tlpLevelPQ_leaves_iff] at hi hm ⊢
    have hprop := I.edges_proper _ (List.getElem_mem e.isLt)
    have hi' : i.val = (I.level (I.edges[e.val]'e.isLt).1).val ∨
        i.val = (I.level (I.edges[e.val]'e.isLt).1).val + 1 := by
      rcases hi with h | h
      · left; exact congrArg Fin.val h.symm
      · right; rw [← hprop]; exact congrArg Fin.val h.symm
    have hm' : m.val = (I.level (I.edges[e.val]'e.isLt).1).val ∨
        m.val = (I.level (I.edges[e.val]'e.isLt).1).val + 1 := by
      rcases hm with h | h
      · left; exact congrArg Fin.val h.symm
      · right; rw [← hprop]; exact congrArg Fin.val h.symm
    have hij' : i.val ≤ j.val := hij
    have hjm' : j.val ≤ m.val := hjm
    have hj_cases : j.val = (I.level (I.edges[e.val]'e.isLt).1).val ∨
        j.val = (I.level (I.edges[e.val]'e.isLt).2).val := by omega
    rcases hj_cases with hj1 | hj2
    · exact Or.inl (Fin.ext hj1.symm)
    · exact Or.inr (Fin.ext hj2.symm)

/-- Time-tracked linear-time reduction from proper `𝒯`-Level Planarity to Sequential PQ-Ordering
(`lem:tlp2pqprob`, `main.tex:462-465`). -/
def tlpToSeqPQ (I : TLevelFin) : Cslib.Algorithms.Lean.TimeM ℕ SeqPQFin := do
  let _ ← tlpToMatching I
  let _ ← stepTicks (9 * I.size)
  pure (tlpToSeqPQVal I)

/-- Return value of `tlpToSeqPQ`. -/
theorem tlpToSeqPQ_ret (I : TLevelFin) : (tlpToSeqPQ I).ret = tlpToSeqPQVal I := by
  simp only [tlpToSeqPQ, Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure]

/-- Time bound for `tlpToSeqPQ`: at most `14 * I.size`. -/
theorem tlpToSeqPQ_time_le (I : TLevelFin) : (tlpToSeqPQ I).time ≤ 14 * I.size := by
  have ht : (tlpToSeqPQ I).time = (tlpToMatching I).time + 9 * I.size := by
    simp only [tlpToSeqPQ, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTicks_time]
    omega
  have hm := tlpToMatching_time_le I
  omega

/-- Output size bound for `tlpToSeqPQ`: at most `9 * I.size`. -/
theorem tlpToSeqPQ_size_le (I : TLevelFin) : (tlpToSeqPQVal I).size ≤ 9 * I.size := by
  have hsz : (tlpToSeqPQVal I).size =
      I.edges.length + I.numLevels + ∑ i : Fin I.numLevels, (tlpLevelPQ I i).nodeCount := rfl
  rw [hsz]
  have hsum : ∑ i : Fin I.numLevels, (tlpLevelPQ I i).nodeCount ≤
      ∑ i : Fin I.numLevels, (explodeLaminarTree I (fullLevelTree I i)).nodeCount := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [tlpLevelPQ_eq]
    calc (laminarToPQ (tlpLevelLaminar I i)).nodeCount
        ≤ (tlpLevelLaminar I i).nodeCount := nodeCount_laminarToPQ_le _
      _ = (explodeLaminarTree I (fullLevelTree I i)).nodeCount := LaminarTree.nodeCount_map _ _
  have hm := tlpToMatching_size_le I
  have hMsz : (tlpToMatchingVal I).size =
      2 * I.edges.length + I.numLevels + (matchingEdges I).length +
        ∑ i : Fin I.numLevels, (explodeLaminarTree I (fullLevelTree I i)).nodeCount := rfl
  rw [hMsz, TLevelFin.size_eq] at hm
  rw [TLevelFin.size_eq]
  omega

/-- Equivalence of `tlpToSeqPQVal I` and `I` (`lem:tlp2pqprob`, `main.tex:469-474`). -/
theorem tlpToSeqPQ_isYes_iff (I : TLevelFin) : (tlpToSeqPQVal I).IsYes ↔ I.IsYes := by
  rw [← tlpToMatching_isYes_iff I, SeqPQFin.isYes_iff, TLevelFin.isYes_iff]
  -- Explicitly bind instances over concrete `Fin` types to prevent opaque-alias typeclass splits.
  let J : SeqPQInstance (Fin I.edges.length) := (tlpToSeqPQVal I).toInstance
  let M : TLevelInstance (Fin (2 * I.edges.length)) := (tlpToMatchingVal I).toInstance
  change J.IsYes ↔ M.IsYes
  rw [lem_pqprob_characterization J, tLevelYes_iff_consistent_orders M]
  have hmem_edge : ∀ (i : Fin I.numLevels)
      (d : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val}),
      matchDartEdge I d.1 ∈ (tlpLevelPQ I i).leaves := fun i d ↦ by
    have hlv : I.level (dartOwner I d.1) = i := Fin.ext d.2
    have hm := (mem_leavesList_explode_fullLevelTree_iff I i d.1).mpr hlv
    rw [PQTree.mem_leaves, tlpLevelPQ_eq, leavesList_laminarToPQ, tlpLevelLaminar,
      LaminarTree.leavesList_map]
    exact List.mem_map.mpr ⟨d.1, hm, rfl⟩
  let toEdge : (i : Fin I.numLevels) →
      {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val} →
      {e : Fin I.edges.length // e ∈ (tlpLevelPQ I i).leaves} :=
    fun i d ↦ ⟨matchDartEdge I d.1, hmem_edge i d⟩
  have htoEdge_inj : ∀ i : Fin I.numLevels, Function.Injective (toEdge i) := by
    intro i d₁ d₂ hEq
    exact Subtype.ext (matchDartEdge_inj_on_level I d₁.1 d₂.1
      (Fin.ext (d₁.2.trans d₂.2.symm)) (congrArg Subtype.val hEq))
  have htoEdge_surj : ∀ (i : Fin I.numLevels)
      (e : {e : Fin I.edges.length // e ∈ (tlpLevelPQ I i).leaves}),
      ∃ d : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val},
        toEdge i d = e := by
    intro i e
    have he : e.1 ∈ (tlpLevelLaminar I i).leavesList := by
      have h1 : e.1 ∈ (tlpLevelPQ I i).leavesList := (PQTree.mem_leaves _ _).mp e.2
      generalize hx : e.1 = x at h1 ⊢
      rw [tlpLevelPQ_eq, leavesList_laminarToPQ] at h1
      exact h1
    rw [tlpLevelLaminar, LaminarTree.leavesList_map, List.mem_map] at he
    obtain ⟨d, hd, hde⟩ := he
    rw [mem_leavesList_explode_fullLevelTree_iff] at hd
    exact ⟨⟨d, congrArg Fin.val hd⟩, Subtype.ext hde⟩
  have hcons_level : ∀ (i : Fin I.numLevels)
      (σi : LinearOrder {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val}),
      (∀ B ∈ (explodeLaminarTree I (fullLevelTree I i)).constraintSets,
        ∀ (x y z : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val}),
          x.1 ∈ B → y.1 ∈ B → σi.le x z → σi.le z y → z.1 ∈ B) ↔
      (tlpLevelPQ I i).Represents ((linearOrderToList σi).map fun d ↦ matchDartEdge I d.1) := by
    intro i σi
    rw [tlpLevelPQ_eq, laminarToPQ_represents_iff _ (wellFormed_tlpLevelLaminar I i)]
    have hperm : ((linearOrderToList σi).map fun d ↦ matchDartEdge I d.1).Perm
        (tlpLevelLaminar I i).leavesList := by
      rw [tlpLevelLaminar, LaminarTree.leavesList_map]
      have hnd1 : ((linearOrderToList σi).map fun d ↦ matchDartEdge I d.1).Nodup := by
        refine List.Nodup.map_on (fun d₁ _ d₂ _ hEq ↦ ?_) (nodup_linearOrderToList σi)
        exact Subtype.ext (matchDartEdge_inj_on_level I d₁.1 d₂.1
          (Fin.ext (d₁.2.trans d₂.2.symm)) hEq)
      have hnd2 : ((explodeLaminarTree I (fullLevelTree I i)).leavesList.map
          (matchDartEdge I)).Nodup := by
        have := (LaminarTree.wellFormed_iff _).mp (wellFormed_tlpLevelLaminar I i)
        rwa [tlpLevelLaminar, LaminarTree.leavesList_map] at this
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun e ↦ ?_
      simp only [List.mem_map]
      constructor
      · rintro ⟨d, _, rfl⟩
        exact ⟨d.1, (mem_leavesList_explode_fullLevelTree_iff I i d.1).mpr (Fin.ext d.2), rfl⟩
      · rintro ⟨d, hd, rfl⟩
        rw [mem_leavesList_explode_fullLevelTree_iff] at hd
        exact ⟨⟨d, congrArg Fin.val hd⟩, mem_linearOrderToList σi _, rfl⟩
    have hcons_iff : ∀ A : Finset (Fin I.edges.length),
        IsConsecutiveList ((linearOrderToList σi).map fun d ↦ matchDartEdge I d.1) A ↔
        ∀ (x y z : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val}),
          matchDartEdge I x.1 ∈ A → matchDartEdge I y.1 ∈ A →
          σi.le x z → σi.le z y → matchDartEdge I z.1 ∈ A := by
      intro A
      rw [isConsecutiveList_iff]
      constructor
      · intro h x y z hxA hyA hxz hzy
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σi x)
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σi y)
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σi z)
        have hpr : p ≤ r := (linearOrderToList_getElem_le_iff σi hp hr).mp hxz
        have hrq : r ≤ q := (linearOrderToList_getElem_le_iff σi hr hq).mp hzy
        have := h p r q (by simp [hp]) (by simp [hr]) (by simp [hq]) hpr hrq
          (by simpa using hxA) (by simpa using hyA)
        simpa using this
      · intro h p r q hp hr hq hpr hrq hpA hqA
        simp only [List.length_map] at hp hr hq
        simp only [List.getElem_map] at hpA hqA ⊢
        exact h _ _ _ hpA hqA ((linearOrderToList_getElem_le_iff σi hp hr).mpr hpr)
          ((linearOrderToList_getElem_le_iff σi hr hq).mpr hrq)
    have himg_iff : ∀ B : Finset (Fin (2 * I.edges.length)),
        (∀ d ∈ B, I.level (dartOwner I d) = i) →
        ∀ d : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val},
          matchDartEdge I d.1 ∈ B.image (matchDartEdge I) ↔ d.1 ∈ B := by
      intro B hB d
      rw [Finset.mem_image]
      constructor
      · rintro ⟨d', hd', hEq⟩
        have heq_d : d' = d.1 :=
          matchDartEdge_inj_on_level I d' d.1 ((hB d' hd').trans (Fin.ext d.2).symm) hEq
        rwa [← heq_d]
      · intro hdB; exact ⟨d.1, hdB, rfl⟩
    constructor
    · intro hsat
      refine ⟨hperm, fun A hA ↦ ?_⟩
      rw [tlpLevelLaminar, LaminarTree.mem_constraintSets_map_iff] at hA
      obtain ⟨B, hB, rfl⟩ := hA
      have hB_lvl : ∀ d ∈ B, I.level (dartOwner I d) = i := fun d hd ↦
        (mem_leavesList_explode_fullLevelTree_iff I i d).mp
          ((LaminarTree.mem_leaves _ d).mp
            (LaminarTree.subset_leaves_of_mem_constraintSets _ B hB hd))
      rw [hcons_iff]
      intro x y z hx hy hxz hzy
      exact (himg_iff B hB_lvl z).mpr (hsat B hB x y z
        ((himg_iff B hB_lvl x).mp hx) ((himg_iff B hB_lvl y).mp hy) hxz hzy)
    · rintro ⟨_, hcons⟩ B hB x y z hx hy hxz hzy
      have hB_lvl : ∀ d ∈ B, I.level (dartOwner I d) = i := fun d hd ↦
        (mem_leavesList_explode_fullLevelTree_iff I i d).mp
          ((LaminarTree.mem_leaves _ d).mp
            (LaminarTree.subset_leaves_of_mem_constraintSets _ B hB hd))
      have hB_in : B.image (matchDartEdge I) ∈ (tlpLevelLaminar I i).constraintSets := by
        rw [tlpLevelLaminar, LaminarTree.mem_constraintSets_map_iff]
        exact ⟨B, hB, rfl⟩
      exact (himg_iff B hB_lvl z).mp ((hcons_iff _).mp (hcons _ hB_in) x y z
        ((himg_iff B hB_lvl x).mpr hx) ((himg_iff B hB_lvl y).mpr hy) hxz hzy)
  constructor
  · -- `J.IsYes → M.IsYes`
    rintro ⟨τ, hrep, hadj⟩
    change (i : Fin I.numLevels) →
      LinearOrder {x : Fin I.edges.length // x ∈ (tlpLevelPQ I i).leaves} at τ
    change ∀ i, (tlpLevelPQ I i).Represents ((linearOrderToList (τ i)).map Subtype.val) at hrep
    change ∀ (i : Fin I.numLevels) (hi : i.val + 1 < I.numLevels) (x y : Fin I.edges.length)
      (hx1 : x ∈ (tlpLevelPQ I i).leaves) (hx2 : x ∈ (tlpLevelPQ I ⟨i.val + 1, hi⟩).leaves)
      (hy1 : y ∈ (tlpLevelPQ I i).leaves) (hy2 : y ∈ (tlpLevelPQ I ⟨i.val + 1, hi⟩).leaves),
      (τ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (τ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩ at hadj
    let σ : (i : Fin M.lg.numLevels) →
        LinearOrder {d : Fin (2 * I.edges.length) // M.lg.level d = i.val} := fun i ↦
      @linearOrderOfInj _ _ (τ i) (toEdge i) (htoEdge_inj i)
    refine ⟨σ, ?_, ?_⟩
    · rw [consistentLevelOrders_iff]
      change ∀ (i : Fin I.numLevels) (hi : i.val + 1 < I.numLevels)
        (a u : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val})
        (b v : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val + 1}),
        ((a.1, b.1) ∈ matchingEdges I ∨ (b.1, a.1) ∈ matchingEdges I) →
        ((u.1, v.1) ∈ matchingEdges I ∨ (v.1, u.1) ∈ matchingEdges I) →
        a ≠ u → b ≠ v →
        ((@linearOrderOfInj _ _ (τ i) (toEdge i) (htoEdge_inj i)).lt a u ↔
          (@linearOrderOfInj _ _ (τ ⟨i.val + 1, hi⟩) (toEdge ⟨i.val + 1, hi⟩)
            (htoEdge_inj ⟨i.val + 1, hi⟩)).lt b v)
      intro i hi a u b v hab huv _ _
      have hab_e : matchDartEdge I a.1 = matchDartEdge I b.1 := by
        rcases hab with h | h
        · have h' := (mem_matchingEdges_iff I a.1 b.1).mp h
          exact Fin.ext (by rw [matchDartEdge_val, matchDartEdge_val]; omega)
        · have h' := (mem_matchingEdges_iff I b.1 a.1).mp h
          exact Fin.ext (by rw [matchDartEdge_val, matchDartEdge_val]; omega)
      have huv_e : matchDartEdge I u.1 = matchDartEdge I v.1 := by
        rcases huv with h | h
        · have h' := (mem_matchingEdges_iff I u.1 v.1).mp h
          exact Fin.ext (by rw [matchDartEdge_val, matchDartEdge_val]; omega)
        · have h' := (mem_matchingEdges_iff I v.1 u.1).mp h
          exact Fin.ext (by rw [matchDartEdge_val, matchDartEdge_val]; omega)
      have hlt1 := @linearOrderOfInj_lt_iff _ _ (τ i) (toEdge i) (htoEdge_inj i) a u
      have hlt2 := @linearOrderOfInj_lt_iff _ _ (τ ⟨i.val + 1, hi⟩)
        (toEdge ⟨i.val + 1, hi⟩) (htoEdge_inj ⟨i.val + 1, hi⟩) b v
      refine Iff.trans hlt1 (Iff.trans ?_ hlt2.symm)
      have hba : matchDartEdge I a.1 ∈ (tlpLevelPQ I ⟨i.val + 1, hi⟩).leaves := by
        rw [hab_e]; exact hmem_edge ⟨i.val + 1, hi⟩ b
      have hvu : matchDartEdge I u.1 ∈ (tlpLevelPQ I ⟨i.val + 1, hi⟩).leaves := by
        rw [huv_e]; exact hmem_edge ⟨i.val + 1, hi⟩ v
      have hle1 := hadj i hi (matchDartEdge I a.1) (matchDartEdge I u.1)
        (hmem_edge i a) hba (hmem_edge i u) hvu
      have hle2 := hadj i hi (matchDartEdge I u.1) (matchDartEdge I a.1)
        (hmem_edge i u) hvu (hmem_edge i a) hba
      have hsub_b : (⟨matchDartEdge I a.1, hba⟩ :
          {e // e ∈ (tlpLevelPQ I ⟨i.val + 1, hi⟩).leaves}) =
          toEdge ⟨i.val + 1, hi⟩ b := Subtype.ext hab_e
      have hsub_v : (⟨matchDartEdge I u.1, hvu⟩ :
          {e // e ∈ (tlpLevelPQ I ⟨i.val + 1, hi⟩).leaves}) =
          toEdge ⟨i.val + 1, hi⟩ v := Subtype.ext huv_e
      rw [hsub_b, hsub_v] at hle1 hle2
      rw [@lt_iff_le_not_ge _ (τ i).toPreorder,
        @lt_iff_le_not_ge _ (τ ⟨i.val + 1, hi⟩).toPreorder]
      exact and_congr hle1 (not_congr hle2)
    · rw [levelOrdersSatisfyConstraints_iff]
      change ∀ (i : Fin I.numLevels),
        ∀ A ∈ (explodeLaminarTree I (fullLevelTree I i)).constraintSets,
          ∀ (x y z : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val}),
            x.1 ∈ A → y.1 ∈ A →
            (@linearOrderOfInj _ _ (τ i) (toEdge i) (htoEdge_inj i)).le x z →
            (@linearOrderOfInj _ _ (τ i) (toEdge i) (htoEdge_inj i)).le z y → z.1 ∈ A
      intro i
      set σi : LinearOrder {d : Fin (2 * I.edges.length) //
          (I.level (dartOwner I d)).val = i.val} :=
        @linearOrderOfInj _ _ (τ i) (toEdge i) (htoEdge_inj i)
      refine (hcons_level i σi).mpr ?_
      have hlist_eq : (linearOrderToList σi).map (fun d ↦ matchDartEdge I d.1) =
          (linearOrderToList (τ i)).map Subtype.val := by
        have hpw : ((linearOrderToList σi).map (toEdge i)).Pairwise (τ i).lt := by
          rw [List.pairwise_map]
          exact (pairwise_lt_linearOrderToList σi).imp fun hlt ↦
            (@linearOrderOfInj_lt_iff _ _ (τ i) (toEdge i) (htoEdge_inj i) _ _).mp hlt
        have hcov : ∀ e : {e : Fin I.edges.length // e ∈ (tlpLevelPQ I i).leaves},
            e ∈ (linearOrderToList σi).map (toEdge i) := by
          intro e
          rw [List.mem_map]
          obtain ⟨d, hd⟩ := htoEdge_surj i e
          exact ⟨d, mem_linearOrderToList σi d, hd⟩
        have heq := eq_of_pairwise_lt_of_mem_iff (τ i) hpw (pairwise_lt_linearOrderToList (τ i))
          fun e ↦ ⟨fun _ ↦ mem_linearOrderToList (τ i) e, fun _ ↦ hcov e⟩
        have hm : ((linearOrderToList σi).map (toEdge i)).map Subtype.val =
            (linearOrderToList σi).map fun d ↦ matchDartEdge I d.1 := by
          rw [List.map_map]; rfl
        rw [← hm, heq]
      rw [hlist_eq]
      exact hrep i
  · -- `M.IsYes → J.IsYes`
    rintro ⟨σ, hcons, hsat⟩
    rw [consistentLevelOrders_iff] at hcons
    rw [levelOrdersSatisfyConstraints_iff] at hsat
    change (i : Fin I.numLevels) →
      LinearOrder {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val} at σ
    change ∀ (i : Fin I.numLevels) (hi : i.val + 1 < I.numLevels)
      (a u : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val})
      (b v : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val + 1}),
      ((a.1, b.1) ∈ matchingEdges I ∨ (b.1, a.1) ∈ matchingEdges I) →
      ((u.1, v.1) ∈ matchingEdges I ∨ (v.1, u.1) ∈ matchingEdges I) →
      a ≠ u → b ≠ v → ((σ i).lt a u ↔ (σ ⟨i.val + 1, hi⟩).lt b v) at hcons
    change ∀ (i : Fin I.numLevels),
      ∀ A ∈ (explodeLaminarTree I (fullLevelTree I i)).constraintSets,
        ∀ (x y z : {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val}),
          x.1 ∈ A → y.1 ∈ A → (σ i).le x z → (σ i).le z y → z.1 ∈ A at hsat
    change ∃ τ : (i : Fin I.numLevels) →
        LinearOrder {e : Fin I.edges.length // e ∈ (tlpLevelPQ I i).leaves},
      (∀ i, (tlpLevelPQ I i).Represents ((linearOrderToList (τ i)).map Subtype.val)) ∧
      ∀ (i : Fin I.numLevels) (hi : i.val + 1 < I.numLevels) (x y : Fin I.edges.length)
        (hx1 : x ∈ (tlpLevelPQ I i).leaves) (hx2 : x ∈ (tlpLevelPQ I ⟨i.val + 1, hi⟩).leaves)
        (hy1 : y ∈ (tlpLevelPQ I i).leaves) (hy2 : y ∈ (tlpLevelPQ I ⟨i.val + 1, hi⟩).leaves),
        (τ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (τ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩
    let fromEdge : (i : Fin I.numLevels) →
        {e : Fin I.edges.length // e ∈ (tlpLevelPQ I i).leaves} →
        {d : Fin (2 * I.edges.length) // (I.level (dartOwner I d)).val = i.val} :=
      fun i e ↦ (htoEdge_surj i e).choose
    have hfromEdge_spec : ∀ i e, toEdge i (fromEdge i e) = e :=
      fun i e ↦ (htoEdge_surj i e).choose_spec
    have hfromEdge_inj : ∀ i, Function.Injective (fromEdge i) := by
      intro i e₁ e₂ hEq
      have := congrArg (toEdge i) hEq
      rwa [hfromEdge_spec, hfromEdge_spec] at this
    let τ : (i : Fin I.numLevels) → LinearOrder {e : Fin I.edges.length //
        e ∈ (tlpLevelPQ I i).leaves} := fun i ↦
      @linearOrderOfInj _ _ (σ i) (fromEdge i) (hfromEdge_inj i)
    refine ⟨τ, ?_, ?_⟩
    · intro i
      have hlist_eq : (linearOrderToList (τ i)).map Subtype.val =
          (linearOrderToList (σ i)).map fun d ↦ matchDartEdge I d.1 := by
        have hpw : ((linearOrderToList (σ i)).map (toEdge i)).Pairwise (τ i).lt := by
          rw [List.pairwise_map]
          refine (pairwise_lt_linearOrderToList (σ i)).imp fun {d₁ d₂} hlt ↦ ?_
          rw [@linearOrderOfInj_lt_iff _ _ (σ i) (fromEdge i) (hfromEdge_inj i)]
          have hf1 : fromEdge i (toEdge i d₁) = d₁ :=
            htoEdge_inj i (hfromEdge_spec i (toEdge i d₁))
          have hf2 : fromEdge i (toEdge i d₂) = d₂ :=
            htoEdge_inj i (hfromEdge_spec i (toEdge i d₂))
          rwa [hf1, hf2]
        have hcov : ∀ e, e ∈ (linearOrderToList (σ i)).map (toEdge i) := fun e ↦
          List.mem_map.mpr ⟨fromEdge i e, mem_linearOrderToList (σ i) _, hfromEdge_spec i e⟩
        have heq := eq_of_pairwise_lt_of_mem_iff (τ i) (pairwise_lt_linearOrderToList (τ i)) hpw
          fun e ↦ ⟨fun _ ↦ hcov e, fun _ ↦ mem_linearOrderToList (τ i) e⟩
        have hm : ((linearOrderToList (σ i)).map (toEdge i)).map Subtype.val =
            (linearOrderToList (σ i)).map fun d ↦ matchDartEdge I d.1 := by
          rw [List.map_map]; rfl
        rw [← hm, ← heq]
      exact hlist_eq.symm ▸ (hcons_level i (σ i)).mp (hsat i)
    · intro i hi x y hx1 hx2 hy1 hy2
      refine Iff.trans (@linearOrderOfInj_le_iff _ _ (σ i) (fromEdge i) (hfromEdge_inj i)
        ⟨x, hx1⟩ ⟨y, hy1⟩) (Iff.trans ?_
        (@linearOrderOfInj_le_iff _ _ (σ ⟨i.val + 1, hi⟩) (fromEdge ⟨i.val + 1, hi⟩)
          (hfromEdge_inj ⟨i.val + 1, hi⟩) ⟨x, hx2⟩ ⟨y, hy2⟩).symm)
      set a := fromEdge i ⟨x, hx1⟩
      set u := fromEdge i ⟨y, hy1⟩
      set b := fromEdge ⟨i.val + 1, hi⟩ ⟨x, hx2⟩
      set v := fromEdge ⟨i.val + 1, hi⟩ ⟨y, hy2⟩
      have hab_adj : (a.1, b.1) ∈ matchingEdges I ∨ (b.1, a.1) ∈ matchingEdges I := by
        left
        rw [mem_matchingEdges_iff]
        have hax : a.1.val / 2 = x.val := by
          have := congrArg (fun p ↦ p.1.val) (hfromEdge_spec i ⟨x, hx1⟩)
          rwa [matchDartEdge_val] at this
        have hbx : b.1.val / 2 = x.val := by
          have := congrArg (fun p ↦ p.1.val) (hfromEdge_spec ⟨i.val + 1, hi⟩ ⟨x, hx2⟩)
          rwa [matchDartEdge_val] at this
        have ha_even : a.1.val % 2 = 0 := by
          by_contra hodd
          have hoa := (dartOwner_partner_odd I a.1 hodd).1
          have hprop := I.edges_proper _ (List.getElem_mem x.isLt)
          have ha2 : (I.level (dartOwner I a.1)).val = i.val := a.2
          have hb2 : (I.level (dartOwner I b.1)).val = i.val + 1 := b.2
          rw [hoa] at ha2
          simp only [hax] at ha2
          by_cases hbe : b.1.val % 2 = 0
          · have hob := (dartOwner_partner_even I b.1 hbe).1
            rw [hob] at hb2; simp only [hbx] at hb2; omega
          · have hob := (dartOwner_partner_odd I b.1 hbe).1
            rw [hob] at hb2; simp only [hbx] at hb2; omega
        have hb_odd : b.1.val % 2 ≠ 0 := by
          intro hbe
          have hoa := (dartOwner_partner_even I a.1 ha_even).1
          have hob := (dartOwner_partner_even I b.1 hbe).1
          have ha2 : (I.level (dartOwner I a.1)).val = i.val := a.2
          have hb2 : (I.level (dartOwner I b.1)).val = i.val + 1 := b.2
          rw [hoa] at ha2; rw [hob] at hb2
          simp only [hax] at ha2; simp only [hbx] at hb2
          omega
        exact ⟨ha_even, by omega⟩
      have huv_adj : (u.1, v.1) ∈ matchingEdges I ∨ (v.1, u.1) ∈ matchingEdges I := by
        left
        rw [mem_matchingEdges_iff]
        have huy : u.1.val / 2 = y.val := by
          have := congrArg (fun p ↦ p.1.val) (hfromEdge_spec i ⟨y, hy1⟩)
          rwa [matchDartEdge_val] at this
        have hvy : v.1.val / 2 = y.val := by
          have := congrArg (fun p ↦ p.1.val) (hfromEdge_spec ⟨i.val + 1, hi⟩ ⟨y, hy2⟩)
          rwa [matchDartEdge_val] at this
        have hu_even : u.1.val % 2 = 0 := by
          by_contra hodd
          have hou := (dartOwner_partner_odd I u.1 hodd).1
          have hprop := I.edges_proper _ (List.getElem_mem y.isLt)
          have hu2 : (I.level (dartOwner I u.1)).val = i.val := u.2
          have hv2 : (I.level (dartOwner I v.1)).val = i.val + 1 := v.2
          rw [hou] at hu2
          simp only [huy] at hu2
          by_cases hve : v.1.val % 2 = 0
          · have hov := (dartOwner_partner_even I v.1 hve).1
            rw [hov] at hv2; simp only [hvy] at hv2; omega
          · have hov := (dartOwner_partner_odd I v.1 hve).1
            rw [hov] at hv2; simp only [hvy] at hv2; omega
        have hv_odd : v.1.val % 2 ≠ 0 := by
          intro hve
          have hou := (dartOwner_partner_even I u.1 hu_even).1
          have hov := (dartOwner_partner_even I v.1 hve).1
          have hu2 : (I.level (dartOwner I u.1)).val = i.val := u.2
          have hv2 : (I.level (dartOwner I v.1)).val = i.val + 1 := v.2
          rw [hou] at hu2; rw [hov] at hv2
          simp only [huy] at hu2; simp only [hvy] at hv2
          omega
        exact ⟨hu_even, by omega⟩
      by_cases hxy : x = y
      · subst hxy
        have hau : a = u := rfl
        have hbv : b = v := rfl
        rw [hau, hbv]
        exact ⟨fun _ ↦ (σ ⟨i.val + 1, hi⟩).le_refl _, fun _ ↦ (σ i).le_refl _⟩
      · have hau : a ≠ u := fun h ↦ hxy (by
          have := congrArg (fun p ↦ (toEdge i p).1) h
          simpa only [a, u, hfromEdge_spec] using this)
        have hbv : b ≠ v := fun h ↦ hxy (by
          have := congrArg (fun p ↦ (toEdge ⟨i.val + 1, hi⟩ p).1) h
          simpa only [b, v, hfromEdge_spec] using this)
        have hlt := hcons i hi a u b v hab_adj huv_adj hau hbv
        constructor
        · intro hle
          exact @le_of_lt _ (σ ⟨i.val + 1, hi⟩).toPreorder _ _
            (hlt.mp (@lt_of_le_of_ne _ (σ i).toPartialOrder _ _ hle hau))
        · intro hle
          exact @le_of_lt _ (σ i).toPreorder _ _
            (hlt.mpr (@lt_of_le_of_ne _ (σ ⟨i.val + 1, hi⟩).toPartialOrder _ _ hle hbv))

/-- **Lemma (`lem:tlp2pqprob`, `main.tex:462-465`)**: There exists a linear-time reduction from
proper `𝒯`-Level Planarity to Sequential PQ-Ordering. -/
theorem lem_tlp2pqprob (I : TLevelFin) :
    ((tlpToSeqPQ I).ret.IsYes ↔ I.IsYes) ∧
    (tlpToSeqPQ I).ret.size ≤ 9 * I.size ∧
    (tlpToSeqPQ I).time ≤ 14 * I.size := by
  rw [tlpToSeqPQ_ret]
  exact ⟨tlpToSeqPQ_isYes_iff I, tlpToSeqPQ_size_le I, tlpToSeqPQ_time_le I⟩

end Papers.arxiv_2502_16621
