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

public import Papers.arxiv_2502_16621.LevelMatching

import Mathlib.Tactic.Linarith

/-!
# Quadratic-Time Reduction from Proper `𝒯`-Level Planarity to `SF-HV-SEG` (`lem:tlp-hv`)

This module formalizes Lemma `lem:tlp-hv` (`main.tex:280-283`): given any concrete `TLevelFin`
instance `I`, `tlpToHV I` first reduces `I` to a matching `M` via `tlpToMatching` and then emits
for each original level `i` a full-level-padded block of horizontal segments containing the full
level set `L_i` at bottom and top plus every constraint set of `M.trees i`. The bottom/top
full-level padding guarantees that every vertical segment's lifespan spans its exact two-level
matching edge even when some vertices participate only in strict subset constraints.
-/

public section

namespace Papers.arxiv_2502_16621

open scoped BigOperators

/-! ### Enumerating Laminar-Tree Constraints and Building Padded HV Blocks -/

/-- List all constraint sets of a `LaminarTree` (length `≤ t.nodeCount`). -/
def LaminarTree.constraintSetsList {α : Type*} [DecidableEq α] :
    LaminarTree α → List (Finset α)
  | .empty => []
  | .leaf x => [{x}]
  | .node cs =>
    (LaminarTree.node cs).leaves ::
      (cs.attach.flatMap fun ⟨c, _⟩ ↦ c.constraintSetsList)
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem ‹_›
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Membership in `t.constraintSetsList` agrees with `t.constraintSets`. -/
theorem LaminarTree.mem_constraintSetsList_iff {α : Type*} [DecidableEq α]
    (t : LaminarTree α) (A : Finset α) :
    A ∈ t.constraintSetsList ↔ A ∈ t.constraintSets := by
  match t with
  | .empty => rw [constraintSetsList, constraintSets_empty]; simp
  | .leaf x => rw [constraintSetsList, constraintSets_leaf]; simp
  | .node cs =>
    rw [constraintSetsList, mem_constraintSets_node, List.mem_cons, List.mem_flatMap]
    refine or_congr_right ?_
    constructor
    · rintro ⟨⟨c, hc⟩, _, hAc⟩
      exact ⟨c, hc, (mem_constraintSetsList_iff c A).mp hAc⟩
    · rintro ⟨c, hc, hAc⟩
      exact ⟨⟨c, hc⟩, List.mem_attach _ _, (mem_constraintSetsList_iff c A).mpr hAc⟩
termination_by sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    simp only [LaminarTree.node.sizeOf_spec]
    omega

/-- Length of `t.constraintSetsList` is at most `t.nodeCount`. -/
theorem LaminarTree.length_constraintSetsList_le {α : Type*} [DecidableEq α]
    (t : LaminarTree α) : t.constraintSetsList.length ≤ t.nodeCount := by
  match t with
  | .empty => rw [constraintSetsList, nodeCount_empty]; simp
  | .leaf x => rw [constraintSetsList, nodeCount_leaf]; simp
  | .node cs =>
    rw [constraintSetsList, nodeCount_node, List.length_cons, List.length_flatMap]
    have hrec : ∀ (l : List (LaminarTree α)),
        (∀ c ∈ l, c.constraintSetsList.length ≤ c.nodeCount) →
        (l.attach.map fun x ↦ x.1.constraintSetsList.length).sum ≤
          (l.map LaminarTree.nodeCount).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.attach_cons, List.map_cons, List.map_map, List.sum_cons]
        have h1 := hl hd List.mem_cons_self
        have h2 := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
        exact Nat.add_le_add h1 h2
    have h1 := hrec cs fun c hc ↦ length_constraintSetsList_le c
    change (cs.attach.map fun x ↦ x.1.constraintSetsList.length).sum + 1 ≤
      1 + (cs.map LaminarTree.nodeCount).sum
    omega
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Edge index `idx : Fin I.edges.length` associated with half-edge
`d : Fin (2 * I.edges.length)`. -/
def dartEdgeIdx (I : TLevelFin) (d : Fin (2 * I.edges.length)) : Fin I.edges.length :=
  ⟨d.val / 2, by omega⟩

/-- The set of matching edges touching level `i` in `tlpToMatchingVal I`. -/
def levelEdgeSet (I : TLevelFin) (i : Fin I.numLevels) : Finset (Fin I.edges.length) :=
  Finset.univ.filter fun idx ↦
    I.level (I.edges[idx.val]'idx.isLt).1 = i ∨ I.level (I.edges[idx.val]'idx.isLt).2 = i

/-- Padded horizontal constraint blocks for level `i` of `tlpToMatchingVal I`: full level set at
bottom, every constraint set of `explodeLaminarTree I (fullLevelTree I i)` mapped to edge indices,
and full level set at top. -/
def levelHVBlocks (I : TLevelFin) (i : Fin I.numLevels) : List (Finset (Fin I.edges.length)) :=
  let Li := levelEdgeSet I i
  let mid := (explodeLaminarTree I (fullLevelTree I i)).constraintSetsList.map
    (Finset.image (dartEdgeIdx I))
  Li :: (mid ++ [Li])

/-- Concatenated list of all horizontal segment neighbor sets across all levels. -/
def allHVBlocks (I : TLevelFin) : List (Finset (Fin I.edges.length)) :=
  (List.finRange I.numLevels).flatMap (levelHVBlocks I)

/-- Concrete `HVSegFin` constructed by `tlpToHV` (`lem:tlp-hv`, `main.tex:280-305`). -/
@[expose] def tlpToHVVal (I : TLevelFin) : HVSegFin where
  nH := (allHVBlocks I).length
  nV := I.edges.length
  adj h idx := decide (idx ∈ (allHVBlocks I)[h.val]'h.isLt)

/-- Adjacency characterization for `tlpToHVVal`. -/
theorem tlpToHVVal_adj_iff (I : TLevelFin) (h : Fin (allHVBlocks I).length)
    (idx : Fin I.edges.length) :
    (tlpToHVVal I).toInstance.adj h idx ↔ idx ∈ (allHVBlocks I)[h.val]'h.isLt :=
  (HVSegFin.toInstance_adj (tlpToHVVal I) h idx).trans decide_eq_true_iff

/-- Time-tracked quadratic-time reduction from proper `𝒯`-Level Planarity to `SF-HV-SEG`
(`lem:tlp-hv`, `main.tex:280-283`). -/
def tlpToHV (I : TLevelFin) : Cslib.Algorithms.Lean.TimeM ℕ HVSegFin := do
  let _ ← tlpToMatching I
  let _ ← stepTicks ((allHVBlocks I).length * (I.edges.length + 1) + I.size)
  pure (tlpToHVVal I)

/-- Return value of `tlpToHV`. -/
theorem tlpToHV_ret (I : TLevelFin) : (tlpToHV I).ret = tlpToHVVal I := by
  simp only [tlpToHV, Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure]

/-- Length of `allHVBlocks I` is at most `9 * I.size`. -/
theorem length_allHVBlocks_le (I : TLevelFin) : (allHVBlocks I).length ≤ 9 * I.size := by
  unfold allHVBlocks
  rw [List.length_flatMap]
  have hblk : ∀ i : Fin I.numLevels,
      (levelHVBlocks I i).length ≤ 2 + (explodeLaminarTree I (fullLevelTree I i)).nodeCount := by
    intro i
    unfold levelHVBlocks
    simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
    have := LaminarTree.length_constraintSetsList_le (explodeLaminarTree I (fullLevelTree I i))
    omega
  have hsum : ((List.finRange I.numLevels).map fun i ↦ (levelHVBlocks I i).length).sum ≤
      ∑ i : Fin I.numLevels, (2 + (explodeLaminarTree I (fullLevelTree I i)).nodeCount) := by
    rw [← Fin.sum_univ_def]
    exact Finset.sum_le_sum fun i _ ↦ hblk i
  have hM := tlpToMatching_size_le I
  have hMsz : (tlpToMatchingVal I).size =
      2 * I.edges.length + I.numLevels + (matchingEdges I).length +
        ∑ i : Fin I.numLevels, (explodeLaminarTree I (fullLevelTree I i)).nodeCount := rfl
  rw [hMsz, TLevelFin.size_eq] at hM
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [TLevelFin.size_eq]
  omega

/-- Size bound for `tlpToHVVal I`: at most `10 * (I.size + 1)^2`. -/
theorem tlpToHV_size_le (I : TLevelFin) : (tlpToHVVal I).size ≤ 10 * (I.size + 1) ^ 2 := by
  have hb := length_allHVBlocks_le I
  have he : I.edges.length ≤ I.size := by rw [TLevelFin.size_eq]; omega
  have hsz : (tlpToHVVal I).size = (allHVBlocks I).length + I.edges.length := rfl
  rw [hsz]
  nlinarith

/-- Time bound for `tlpToHV`: at most `16 * (I.size + 1)^2`. -/
theorem tlpToHV_time_le (I : TLevelFin) : (tlpToHV I).time ≤ 16 * (I.size + 1) ^ 2 := by
  have h1 := tlpToMatching_time_le I
  have h2 := length_allHVBlocks_le I
  have ht : (tlpToHV I).time =
      (tlpToMatching I).time + ((allHVBlocks I).length * (I.edges.length + 1) + I.size) := by
    simp only [tlpToHV, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTicks_time]
    omega
  rw [ht]
  have he : I.edges.length ≤ I.size := by rw [TLevelFin.size_eq]; omega
  nlinarith

/-! ### Index Decomposition Helpers for `allHVBlocks` -/

/-- Index decomposition of `flatMap` over `List.finRange n`. -/
private theorem flatMap_finRange_index {α : Type*} (n : ℕ) (f : Fin n → List α)
    (k : ℕ) (hk : k < ((List.finRange n).flatMap f).length) :
    ∃ (i : Fin n) (j : ℕ) (hj : j < (f i).length),
      ((List.finRange n).flatMap f)[k]'hk = (f i)[j]'hj ∧
      k = (((List.finRange n).take i.val).map fun r ↦ (f r).length).sum + j := by
  have hgen : ∀ (l : List (Fin n)) (k : ℕ) (hk : k < (l.flatMap f).length),
      ∃ (p : ℕ) (hp : p < l.length) (j : ℕ) (hj : j < (f (l[p]'hp)).length),
        (l.flatMap f)[k]'hk = (f (l[p]'hp))[j]'hj ∧
        k = ((l.take p).map fun r ↦ (f r).length).sum + j := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons a as ih =>
      intro k hk
      have hk_app : k < (f a ++ as.flatMap f).length := by
        simpa only [List.flatMap_cons] using hk
      by_cases hka : k < (f a).length
      · refine ⟨0, Nat.zero_lt_succ _, k, hka, ?_, by simp⟩
        simp only [List.flatMap_cons, List.getElem_cons_zero]
        exact List.getElem_append_left hka
      · have hk' : k - (f a).length < (as.flatMap f).length := by
          rw [List.length_append] at hk_app; omega
        obtain ⟨p, hp, j, hj, hget, hidx⟩ := ih (k - (f a).length) hk'
        refine ⟨p + 1, Nat.succ_lt_succ hp, j, hj, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (Nat.le_of_not_lt hka)]
          exact hget
        · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
  obtain ⟨p, hp, j, hj, hget, hidx⟩ := hgen (List.finRange n) k hk
  have hpn : p < n := by rwa [List.length_finRange] at hp
  have heq : (List.finRange n)[p]'hp = ⟨p, hpn⟩ := List.getElem_finRange hp
  refine ⟨⟨p, hpn⟩, j, by rwa [← heq], ?_, hidx⟩
  simpa [heq] using hget

/-- Constructing an index in `(List.finRange n).flatMap f` from `(i, j)`. -/
private theorem flatMap_finRange_getElem {α : Type*} (n : ℕ) (f : Fin n → List α)
    (i : Fin n) (j : ℕ) (hj : j < (f i).length) :
    ∃ (hk : (((List.finRange n).take i.val).map fun r ↦ (f r).length).sum + j <
        ((List.finRange n).flatMap f).length),
      ((List.finRange n).flatMap f)[
        (((List.finRange n).take i.val).map fun r ↦ (f r).length).sum + j]'hk = (f i)[j]'hj := by
  have hgen : ∀ (l : List (Fin n)) (p : ℕ) (hp : p < l.length) (j : ℕ)
      (hj : j < (f (l[p]'hp)).length),
      ∃ (hk : ((l.take p).map fun r ↦ (f r).length).sum + j < (l.flatMap f).length),
        (l.flatMap f)[((l.take p).map fun r ↦ (f r).length).sum + j]'hk = (f (l[p]'hp))[j]'hj := by
    intro l
    induction l with
    | nil => intro p hp; simp at hp
    | cons a as ih =>
      intro p hp j hj
      cases p with
      | zero =>
        simp only [List.getElem_cons_zero] at hj ⊢
        simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons]
        have hk : j < (f a ++ as.flatMap f).length := by rw [List.length_append]; omega
        exact ⟨hk, List.getElem_append_left hj⟩
      | succ p' =>
        simp only [List.getElem_cons_succ] at hj ⊢
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
        obtain ⟨hk', hget'⟩ := ih p' (Nat.lt_of_succ_lt_succ hp) j hj
        have hk : (f a).length + (((as.take p').map fun r ↦ (f r).length).sum + j) <
            (f a ++ as.flatMap f).length := by rw [List.length_append]; omega
        refine ⟨by omega, ?_⟩
        have hidx : (f a).length + ((as.take p').map fun r ↦ (f r).length).sum + j =
            (f a).length + (((as.take p').map fun r ↦ (f r).length).sum + j) := by omega
        simp only [hidx, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hget'
  have hp : i.val < (List.finRange n).length := by rw [List.length_finRange]; exact i.isLt
  have heq : (List.finRange n)[i.val]'hp = i := List.getElem_finRange hp
  obtain ⟨hk, hget⟩ := hgen (List.finRange n) i.val hp j (by rwa [heq])
  exact ⟨hk, by simpa [heq] using hget⟩

/-- Prefix sum of block lengths before level `i`. -/
private def blkStart (I : TLevelFin) (i : ℕ) : ℕ :=
  (((List.finRange I.numLevels).take i).map fun r ↦ (levelHVBlocks I r).length).sum

/-- Strict monotonicity of `blkStart I` for `i < j < I.numLevels`. -/
private theorem blkStart_add_len_le (I : TLevelFin) {i j : Fin I.numLevels} (hlt : i < j) :
    blkStart I i.val + (levelHVBlocks I i).length ≤ blkStart I j.val := by
  unfold blkStart
  have hgen : ∀ (l : List (Fin I.numLevels)) (a b : ℕ) (ha : a < l.length) (hab : a < b),
      ((l.take a).map fun r ↦ (levelHVBlocks I r).length).sum + (levelHVBlocks I (l[a]'ha)).length ≤
      ((l.take b).map fun r ↦ (levelHVBlocks I r).length).sum := by
    intro l
    induction l with
    | nil => intro a _ ha; simp at ha
    | cons x xs ih =>
      intro a b ha hab
      cases b with
      | zero => omega
      | succ b' =>
        cases a with
        | zero =>
          simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getElem_cons_zero,
            List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
        | succ a' =>
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          have h := ih a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hab)
          omega
  have ha : i.val < (List.finRange I.numLevels).length := by
    rw [List.length_finRange]; exact i.isLt
  have h := hgen (List.finRange I.numLevels) i.val j.val ha hlt
  have heq : (List.finRange I.numLevels)[i.val]'ha = i := List.getElem_finRange ha
  rwa [heq] at h

/-! ### Equivalence Proof and Headline Lemma `lem:tlp-hv` -/

/-- Equivalence of `tlpToHVVal I` and `I` (`lem:tlp-hv`, `main.tex:284-305`). -/
theorem tlpToHV_isYes_iff (I : TLevelFin) : (tlpToHVVal I).IsYes ↔ I.IsYes := by
  rw [← tlpToMatching_isYes_iff I]
  rw [HVSegFin.isYes_iff, hvSegYes_iff_exists_linearOrder, TLevelFin.isYes_iff,
    tLevelYes_iff_consistent_orders]
  have hmem_levelEdgeSet : ∀ (r : Fin I.numLevels) (e : Fin I.edges.length),
      e ∈ levelEdgeSet I r ↔
        I.level (I.edges[e.val]'e.isLt).1 = r ∨ I.level (I.edges[e.val]'e.isLt).2 = r := by
    intro r e
    simp only [levelEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem_levelEdge : ∀ (i : Fin I.numLevels) (d : Fin (2 * I.edges.length)),
      (I.level (dartOwner I d)).val = i.val → dartEdgeIdx I d ∈ levelEdgeSet I i := by
    intro i d hlv
    rw [levelEdgeSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hm : d.val % 2 = 0
    · left; rw [(dartOwner_partner_even I d hm).1] at hlv; exact Fin.ext hlv
    · right; rw [(dartOwner_partner_odd I d hm).1] at hlv; exact Fin.ext hlv
  have hedgeIdx_inj : ∀ (i : Fin I.numLevels) (d₁ d₂ : Fin (2 * I.edges.length)),
      (I.level (dartOwner I d₁)).val = i.val → (I.level (dartOwner I d₂)).val = i.val →
      dartEdgeIdx I d₁ = dartEdgeIdx I d₂ → d₁ = d₂ := by
    intro i d₁ d₂ h1 h2 heq
    have hdiv : d₁.val / 2 = d₂.val / 2 := congrArg Fin.val heq
    have hp := I.edges_proper _ (List.getElem_mem (by omega : d₁.val / 2 < I.edges.length))
    by_cases hm1 : d₁.val % 2 = 0 <;> by_cases hm2 : d₂.val % 2 = 0
    · apply Fin.ext; omega
    · rw [(dartOwner_partner_even I d₁ hm1).1] at h1
      rw [(dartOwner_partner_odd I d₂ hm2).1] at h2; simp only [← hdiv] at h2; omega
    · rw [(dartOwner_partner_odd I d₁ hm1).1] at h1
      rw [(dartOwner_partner_even I d₂ hm2).1] at h2; simp only [← hdiv] at h2; omega
    · apply Fin.ext; omega
  have hactive_iff : ∀ (i : Fin I.numLevels) (j : ℕ) (hj : j < (levelHVBlocks I i).length)
      (h : Fin (tlpToHVVal I).nH),
      h.val = blkStart I i.val + j →
      ∀ idx : Fin (tlpToHVVal I).nV,
        isActive (tlpToHVVal I).toInstance h idx ↔ idx ∈ levelEdgeSet I i := by
    intro i j hj h hh_eq idx
    rw [isActive_iff]
    let e := I.edges[idx.val]'idx.isLt
    let lo : Fin I.numLevels := I.level e.1
    let hi : Fin I.numLevels := I.level e.2
    have hlo_hi : hi.val = lo.val + 1 := I.edges_proper e (List.getElem_mem idx.isLt)
    have hidx_in_block : ∀ (r : Fin I.numLevels) (t : ℕ) (ht : t < (levelHVBlocks I r).length),
        idx ∈ (levelHVBlocks I r)[t]'ht → r = lo ∨ r = hi := by
      intro r t ht hmem
      have hsub_Li : (levelHVBlocks I r)[t]'ht ⊆ levelEdgeSet I r := by
        set B := (levelHVBlocks I r)[t]'ht
        have hmt : B ∈ levelHVBlocks I r := List.getElem_mem ht
        unfold levelHVBlocks at hmt
        rcases List.mem_cons.mp hmt with heq | htail
        · rw [heq]
        · rcases List.mem_append.mp htail with hmap | hsing
          · obtain ⟨A, hA, heq⟩ := List.mem_map.mp hmap
            rw [← heq]
            intro y hy
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
            have hA' := (LaminarTree.mem_constraintSetsList_iff _ A).mp hA
            have hd_sub := LaminarTree.subset_leaves_of_mem_constraintSets _ A hA' hd
            rw [LaminarTree.mem_leaves, leavesList_explodeLaminarTree, List.mem_flatMap] at hd_sub
            obtain ⟨v, hv, hdv⟩ := hd_sub
            rw [mem_incidentDarts_iff] at hdv
            have hv_lv : I.level v = r := ((fullLevelTree_spec I r).2 v).mp hv
            exact hmem_levelEdge r d (by rw [hdv, hv_lv])
          · rw [List.mem_singleton.mp hsing]
      have hmem' := (hmem_levelEdgeSet r idx).mp (hsub_Li hmem)
      rcases hmem' with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    have hidx_mem_lo : idx ∈ levelEdgeSet I lo :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hidx_mem_hi : idx ∈ levelEdgeSet I hi :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
    constructor
    · rintro ⟨⟨h₁, hadj1, hle1⟩, ⟨h₂, hadj2, hle2⟩⟩
      have hm1 : idx ∈ (allHVBlocks I)[h₁.val]'h₁.isLt :=
        (tlpToHVVal_adj_iff I h₁ idx).mp hadj1
      have hm2 : idx ∈ (allHVBlocks I)[h₂.val]'h₂.isLt :=
        (tlpToHVVal_adj_iff I h₂ idx).mp hadj2
      obtain ⟨r₁, j₁, hj₁, hget₁, hpos₁⟩ := flatMap_finRange_index I.numLevels (levelHVBlocks I)
        h₁.val h₁.isLt
      obtain ⟨r₂, j₂, hj₂, hget₂, hpos₂⟩ := flatMap_finRange_index I.numLevels (levelHVBlocks I)
        h₂.val h₂.isLt
      dsimp only [allHVBlocks] at hm1 hm2
      rw [hget₁] at hm1; rw [hget₂] at hm2
      have hr1 := hidx_in_block r₁ j₁ hj₁ hm1
      have hr2 := hidx_in_block r₂ j₂ hj₂ hm2
      have hlo_le_i : lo.val ≤ i.val := by
        by_contra hlt
        have hi_lt_r1 : i < r₁ := by rcases hr1 with rfl | rfl <;> change i.val < _ <;> omega
        have hsep := blkStart_add_len_le I hi_lt_r1
        have h1' : h₁.val ≤ h.val := hle1
        change h₁.val = blkStart I r₁.val + j₁ at hpos₁
        omega
      have hi_le_hi : i.val ≤ hi.val := by
        by_contra hlt
        have hr2_lt_i : r₂ < i := by rcases hr2 with rfl | rfl <;> change _ < i.val <;> omega
        have hsep := blkStart_add_len_le I hr2_lt_i
        have h2' : h.val ≤ h₂.val := hle2
        change h₂.val = blkStart I r₂.val + j₂ at hpos₂
        omega
      refine (hmem_levelEdgeSet i idx).mpr ?_
      by_cases hil : i.val = lo.val
      · left; exact Fin.ext hil.symm
      · right
        have hEq : hi.val = i.val := by omega
        exact Fin.ext hEq
    · intro hmem
      have hmem' := (hmem_levelEdgeSet i idx).mp hmem
      have hlen_lo : 0 < (levelHVBlocks I lo).length := by unfold levelHVBlocks; simp
      have hlen_hi : 0 < (levelHVBlocks I hi).length := by unfold levelHVBlocks; simp
      obtain ⟨hk1, hget1⟩ := flatMap_finRange_getElem I.numLevels (levelHVBlocks I) lo 0 hlen_lo
      obtain ⟨hk2, hget2⟩ := flatMap_finRange_getElem I.numLevels (levelHVBlocks I) hi
        ((levelHVBlocks I hi).length - 1) (by omega)
      refine ⟨⟨⟨blkStart I lo.val + 0, hk1⟩, ?_, ?_⟩,
        ⟨⟨blkStart I hi.val + ((levelHVBlocks I hi).length - 1), hk2⟩, ?_, ?_⟩⟩
      · refine (tlpToHVVal_adj_iff I ⟨blkStart I lo.val + 0, hk1⟩ idx).mpr ?_
        refine hget1.symm ▸ ?_
        unfold levelHVBlocks
        exact hidx_mem_lo
      · change blkStart I lo.val + 0 ≤ h.val
        rw [hh_eq]
        rcases hmem' with hlo_eq | hhi_eq
        · have h1 : lo = i := hlo_eq
          rw [h1]; omega
        · have hlt : lo < i := by
            have : hi = i := hhi_eq
            change lo.val < i.val; rw [← this]; omega
          have := blkStart_add_len_le I hlt
          omega
      · refine (tlpToHVVal_adj_iff I
          ⟨blkStart I hi.val + ((levelHVBlocks I hi).length - 1), hk2⟩ idx).mpr ?_
        refine hget2.symm ▸ ?_
        have hlast : (levelHVBlocks I hi)[(levelHVBlocks I hi).length - 1]'(by omega) =
            levelEdgeSet I hi := by
          unfold levelHVBlocks
          set mid := (explodeLaminarTree I (fullLevelTree I hi)).constraintSetsList.map
            (Finset.image (dartEdgeIdx I))
          have hne : (levelEdgeSet I hi :: (mid ++ [levelEdgeSet I hi])) ≠ [] :=
            List.cons_ne_nil _ _
          rw [← List.getLast_eq_getElem hne, List.getLast_cons (by simp),
            List.getLast_append_singleton]
        rw [hlast]
        exact hidx_mem_hi
      · change h.val ≤ blkStart I hi.val + ((levelHVBlocks I hi).length - 1)
        rw [hh_eq]
        rcases hmem' with hlo_eq | hhi_eq
        · have hlt : i < hi := by
            have : lo = i := hlo_eq
            change i.val < hi.val; rw [← this]; omega
          have := blkStart_add_len_le I hlt
          omega
        · have h1 : hi = i := hhi_eq
          rw [h1]; omega
  constructor
  · -- `H_out.IsYes → M.IsYes`
    rintro ⟨σV, hcons⟩
    have hidx_inj_sub : ∀ (i : Fin (tlpToMatchingVal I).toInstance.lg.numLevels),
        Function.Injective (fun d : {d : Fin (tlpToMatchingVal I).numVerts //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val} ↦ dartEdgeIdx I d.1) :=
      fun i d₁ d₂ h ↦ Subtype.ext (hedgeIdx_inj i d₁.1 d₂.1 d₁.2 d₂.2 h)
    let σ : (i : Fin (tlpToMatchingVal I).toInstance.lg.numLevels) →
        LinearOrder {d : Fin (tlpToMatchingVal I).numVerts //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val} :=
      fun i ↦ @linearOrderOfInj _ _ σV _ (hidx_inj_sub i)
    refine ⟨σ, ?_, ?_⟩
    · rw [consistentLevelOrders_iff]
      intro i hi a u b v hab huv _ _
      change (a.1, b.1) ∈ matchingEdges I ∨ (b.1, a.1) ∈ matchingEdges I at hab
      change (u.1, v.1) ∈ matchingEdges I ∨ (v.1, u.1) ∈ matchingEdges I at huv
      have hdiv_eq : ∀ (x y : Fin (2 * I.edges.length)),
          ((x, y) ∈ matchingEdges I ∨ (y, x) ∈ matchingEdges I) →
          dartEdgeIdx I x = dartEdgeIdx I y := by
        intro x y h
        rcases h with h | h <;>
        · have hc := (mem_matchingEdges_iff I _ _).mp h
          apply Fin.ext; unfold dartEdgeIdx; dsimp only; omega
      refine Iff.trans (@linearOrderOfInj_lt_iff _ _ σV _ (hidx_inj_sub i) a u)
        (Iff.trans ?_ (@linearOrderOfInj_lt_iff _ _ σV _ (hidx_inj_sub ⟨i.val + 1, hi⟩) b v).symm)
      dsimp only
      rw [hdiv_eq a.1 b.1 hab, hdiv_eq u.1 v.1 huv]
    · rw [levelOrdersSatisfyConstraints_iff]
      intro i A hA x y z hxA hyA hxz hzy
      have hA_list : A ∈ (explodeLaminarTree I (fullLevelTree I i)).constraintSetsList :=
        (LaminarTree.mem_constraintSetsList_iff _ A).mpr hA
      have hA_blk : A.image (dartEdgeIdx I) ∈ levelHVBlocks I i := by
        unfold levelHVBlocks
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨A, hA_list, rfl⟩))
      obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hA_blk
      obtain ⟨hk, hget_k⟩ := flatMap_finRange_getElem I.numLevels (levelHVBlocks I) i j hj
      let h : Fin (tlpToHVVal I).nH := ⟨blkStart I i.val + j, hk⟩
      have hh_adj : ∀ idx : Fin (tlpToHVVal I).nV,
          (tlpToHVVal I).toInstance.adj h idx ↔ idx ∈ A.image (dartEdgeIdx I) := by
        intro idx
        refine (tlpToHVVal_adj_iff I h idx).trans ?_
        exact (congrArg (fun S : Finset (Fin I.edges.length) ↦ (idx : Fin I.edges.length) ∈ S)
          (hget_k.trans hget_j)).to_iff
      have hx_adj : (tlpToHVVal I).toInstance.adj h (dartEdgeIdx I x.1) :=
        (hh_adj _).mpr (Finset.mem_image.mpr ⟨x.1, hxA, rfl⟩)
      have hy_adj : (tlpToHVVal I).toInstance.adj h (dartEdgeIdx I y.1) :=
        (hh_adj _).mpr (Finset.mem_image.mpr ⟨y.1, hyA, rfl⟩)
      have hz_act : isActive (tlpToHVVal I).toInstance h (dartEdgeIdx I z.1) :=
        (hactive_iff i j hj h rfl (dartEdgeIdx I z.1)).mpr (hmem_levelEdge i z.1 z.2)
      have hxz' : σV.le (dartEdgeIdx I x.1) (dartEdgeIdx I z.1) :=
        (@linearOrderOfInj_le_iff _ _ σV _ (hidx_inj_sub i) x z).mp hxz
      have hzy' : σV.le (dartEdgeIdx I z.1) (dartEdgeIdx I y.1) :=
        (@linearOrderOfInj_le_iff _ _ σV _ (hidx_inj_sub i) z y).mp hzy
      have hz_img : dartEdgeIdx I z.1 ∈ A.image (dartEdgeIdx I) :=
        (hh_adj _).mp (hcons h _ _ _ hx_adj hy_adj hz_act hxz' hzy')
      obtain ⟨w, hwA, hweq⟩ := Finset.mem_image.mp hz_img
      have hw_lv : (I.level (dartOwner I w)).val = i.val := by
        have hsub : w ∈ (explodeLaminarTree I (fullLevelTree I i)).leaves :=
          LaminarTree.subset_leaves_of_mem_constraintSets _ A hA hwA
        rw [LaminarTree.mem_leaves, leavesList_explodeLaminarTree, List.mem_flatMap] at hsub
        obtain ⟨v, hv, hdw⟩ := hsub
        rw [mem_incidentDarts_iff] at hdw
        rw [hdw, ((fullLevelTree_spec I i).2 v).mp hv]
      have hwz : w = z.1 := hedgeIdx_inj i w z.1 hw_lv z.2 hweq
      rwa [← hwz]
  · -- `M.IsYes → H_out.IsYes`
    rintro ⟨σ, hcons_σ, hsat_σ⟩
    rw [consistentLevelOrders_iff] at hcons_σ
    rw [levelOrdersSatisfyConstraints_iff] at hsat_σ
    let D : Fin I.numLevels → Finset (Fin I.edges.length) := levelEdgeSet I
    have hD_cons : ∀ (idx : Fin I.edges.length) (a b c : Fin I.numLevels),
        a ≤ b → b ≤ c → idx ∈ D a → idx ∈ D c → idx ∈ D b := by
      intro idx a b c hab hbc ha hc
      simp only [D, levelEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc ⊢
      have hp := I.edges_proper _ (List.getElem_mem idx.isLt)
      have hab' : a.val ≤ b.val := hab
      have hbc' : b.val ≤ c.val := hbc
      rcases ha with ha | ha <;> rcases hc with hc | hc
      · left
        have h1 := congrArg Fin.val ha
        have h2 := congrArg Fin.val hc
        exact ha.trans (Fin.ext (by omega))
      · by_cases hbe : b.val = a.val
        · left; exact ha.trans (Fin.ext hbe.symm)
        · right
          have h1 := congrArg Fin.val ha
          have h2 := congrArg Fin.val hc
          exact hc.trans (Fin.ext (by omega))
      · exfalso
        have h1 := congrArg Fin.val ha
        have h2 := congrArg Fin.val hc
        omega
      · right
        have h1 := congrArg Fin.val ha
        have h2 := congrArg Fin.val hc
        exact ha.trans (Fin.ext (by omega))
    let edgeToDart (i : Fin I.numLevels) (idx : {x : Fin I.edges.length // x ∈ D i}) :
        {d : Fin (tlpToMatchingVal I).numVerts //
          (tlpToMatchingVal I).toInstance.lg.level d = i.val} :=
      if h1 : I.level (I.edges[idx.1.val]'idx.1.isLt).1 = i then
        ⟨⟨2 * idx.1.val, show 2 * idx.1.val < 2 * I.edges.length by omega⟩, by
          change (I.level (dartOwner I ⟨2 * idx.1.val, by omega⟩)).val = i.val
          rw [(dartOwner_partner_even I _ (Nat.mul_mod_right 2 idx.1.val)).1]
          have hd : 2 * idx.1.val / 2 = idx.1.val := Nat.mul_div_right _ (by omega)
          simp only [hd]; exact congrArg Fin.val h1⟩
      else
        have h2 : I.level (I.edges[idx.1.val]'idx.1.isLt).2 = i :=
          ((Finset.mem_filter.mp idx.2).2).resolve_left h1
        ⟨⟨2 * idx.1.val + 1, show 2 * idx.1.val + 1 < 2 * I.edges.length by omega⟩, by
          change (I.level (dartOwner I ⟨2 * idx.1.val + 1, by omega⟩)).val = i.val
          rw [(dartOwner_partner_odd I _ (by dsimp only; omega)).1]
          have hd : (2 * idx.1.val + 1) / 2 = idx.1.val := by omega
          simp only [hd]; exact congrArg Fin.val h2⟩
    have hedgeToDart_idx : ∀ i idx, dartEdgeIdx I (edgeToDart i idx).1 = idx.1 := by
      intro i idx; unfold edgeToDart dartEdgeIdx
      split_ifs <;> (apply Fin.ext; dsimp only; omega)
    have hedgeToDart_inj : ∀ i, Function.Injective (edgeToDart i) := by
      intro i x y h
      have := congrArg (fun d ↦ dartEdgeIdx I d.1) h
      rw [hedgeToDart_idx, hedgeToDart_idx] at this
      exact Subtype.ext this
    let τ : (i : Fin I.numLevels) → LinearOrder {x : Fin I.edges.length // x ∈ D i} :=
      fun i ↦ @linearOrderOfInj _ _ (σ i) (edgeToDart i) (hedgeToDart_inj i)
    have hadj_agree : ∀ (i : Fin I.numLevels) (hi : i.val + 1 < I.numLevels)
        (x y : Fin I.edges.length) (hx1 : x ∈ D i) (hx2 : x ∈ D ⟨i.val + 1, hi⟩)
        (hy1 : y ∈ D i) (hy2 : y ∈ D ⟨i.val + 1, hi⟩),
        (τ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (τ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩ := by
      intro i hi x y hx1 hx2 hy1 hy2
      by_cases hxy : x = y
      · subst hxy
        exact ⟨fun _ ↦ (τ ⟨i.val + 1, hi⟩).le_refl _, fun _ ↦ (τ i).le_refl _⟩
      · have hne1 : edgeToDart i ⟨x, hx1⟩ ≠ edgeToDart i ⟨y, hy1⟩ :=
          fun h ↦ hxy (congrArg (fun p : {z // z ∈ D i} ↦ p.1) (hedgeToDart_inj i h))
        have hne2 : edgeToDart ⟨i.val + 1, hi⟩ ⟨x, hx2⟩ ≠ edgeToDart ⟨i.val + 1, hi⟩ ⟨y, hy2⟩ :=
          fun h ↦ hxy (congrArg (fun p : {z // z ∈ D ⟨i.val + 1, hi⟩} ↦ p.1)
            (hedgeToDart_inj ⟨i.val + 1, hi⟩ h))
        have hpair_adj : ∀ (z : Fin I.edges.length) (hz1 : z ∈ D i) (hz2 : z ∈ D ⟨i.val + 1, hi⟩),
            (tlpToMatchingVal I).toInstance.lg.graph.Adj
              (edgeToDart i ⟨z, hz1⟩).1 (edgeToDart ⟨i.val + 1, hi⟩ ⟨z, hz2⟩).1 := by
          intro z hz1 hz2
          have hp := I.edges_proper _ (List.getElem_mem z.isLt)
          have h1 := (Finset.mem_filter.mp hz1).2
          have h2 := (Finset.mem_filter.mp hz2).2
          have hz_bot : I.level (I.edges[z.val]'z.isLt).1 = i := by
            rcases h1 with h1 | h1
            · exact h1
            · rcases h2 with h2 | h2 <;>
              · have hv1 := congrArg Fin.val h1
                have hv2 := congrArg Fin.val h2
                dsimp only at hv1 hv2
                omega
          have hi_ne : i ≠ ⟨i.val + 1, hi⟩ := fun hc ↦ by
            have := congrArg Fin.val hc; dsimp only at this; omega
          change ((edgeToDart i ⟨z, hz1⟩).1, (edgeToDart ⟨i.val + 1, hi⟩ ⟨z, hz2⟩).1) ∈
            matchingEdges I ∨ _
          left
          unfold edgeToDart
          simp only [hz_bot, hi_ne, ↓reduceDIte]
          exact (mem_matchingEdges_iff I ⟨2 * z.val, by omega⟩ ⟨2 * z.val + 1, by omega⟩).mpr
            ⟨Nat.mul_mod_right 2 z.val, rfl⟩
        have hlt_iff := hcons_σ i hi (edgeToDart i ⟨x, hx1⟩) (edgeToDart i ⟨y, hy1⟩)
          (edgeToDart ⟨i.val + 1, hi⟩ ⟨x, hx2⟩) (edgeToDart ⟨i.val + 1, hi⟩ ⟨y, hy2⟩)
          (hpair_adj x hx1 hx2) (hpair_adj y hy1 hy2) hne1 hne2
        have hle1 := @linearOrderOfInj_le_iff _ _ (σ i) (edgeToDart i) (hedgeToDart_inj i)
          ⟨x, hx1⟩ ⟨y, hy1⟩
        have hle2 := @linearOrderOfInj_le_iff _ _ (σ ⟨i.val + 1, hi⟩)
          (edgeToDart ⟨i.val + 1, hi⟩) (hedgeToDart_inj ⟨i.val + 1, hi⟩) ⟨x, hx2⟩ ⟨y, hy2⟩
        refine Iff.trans hle1 (Iff.trans ?_ hle2.symm)
        constructor
        · intro hle
          exact @le_of_lt _ (σ ⟨i.val + 1, hi⟩).toPreorder _ _
            (hlt_iff.mp (@lt_of_le_of_ne _ (σ i).toPartialOrder _ _ hle hne1))
        · intro hle
          exact @le_of_lt _ (σ i).toPreorder _ _
            (hlt_iff.mpr (@lt_of_le_of_ne _ (σ ⟨i.val + 1, hi⟩).toPartialOrder _ _ hle hne2))
    obtain ⟨σV, hσV⟩ := exists_global_order_of_consistent_seq I.numLevels D hD_cons τ hadj_agree
    refine ⟨σV, fun h v₁ v₂ w hv₁ hv₂ hact hle1 hle2 ↦ ?_⟩
    obtain ⟨i, j, hj, hget, hpos⟩ := flatMap_finRange_index I.numLevels (levelHVBlocks I)
      h.val h.isLt
    have hw_in_Li : w ∈ levelEdgeSet I i := (hactive_iff i j hj h hpos w).mp hact
    replace hv₁ : (v₁ : Fin I.edges.length) ∈ (levelHVBlocks I i)[j]'hj :=
      hget ▸ (tlpToHVVal_adj_iff I h v₁).mp hv₁
    replace hv₂ : (v₂ : Fin I.edges.length) ∈ (levelHVBlocks I i)[j]'hj :=
      hget ▸ (tlpToHVVal_adj_iff I h v₂).mp hv₂
    refine (tlpToHVVal_adj_iff I h w).mpr (hget.symm ▸ ?_)
    set B := (levelHVBlocks I i)[j]'hj
    have hmem_blk : B ∈ levelHVBlocks I i := List.getElem_mem hj
    unfold levelHVBlocks at hmem_blk
    rcases List.mem_cons.mp hmem_blk with heq | htail
    · rwa [heq]
    · rcases List.mem_append.mp htail with hmap | hsing
      · obtain ⟨A, hA_list, hA_eq⟩ := List.mem_map.mp hmap
        rw [← hA_eq] at hv₁ hv₂ ⊢
        obtain ⟨d₁, hd₁A, hd₁_eq⟩ := Finset.mem_image.mp hv₁
        obtain ⟨d₂, hd₂A, hd₂_eq⟩ := Finset.mem_image.mp hv₂
        have hA : A ∈ (tlpToMatchingVal I).toInstance.constraints i :=
          (LaminarTree.mem_constraintSetsList_iff _ A).mp hA_list
        have hd1_lv : (tlpToMatchingVal I).toInstance.lg.level d₁ = i.val := by
          have hsub : d₁ ∈ (explodeLaminarTree I (fullLevelTree I i)).leaves :=
            LaminarTree.subset_leaves_of_mem_constraintSets _ A hA hd₁A
          rw [LaminarTree.mem_leaves, leavesList_explodeLaminarTree, List.mem_flatMap] at hsub
          obtain ⟨v, hv, hdv⟩ := hsub
          rw [mem_incidentDarts_iff] at hdv
          change (I.level (dartOwner I d₁)).val = i.val
          rw [hdv, ((fullLevelTree_spec I i).2 v).mp hv]
        have hd2_lv : (tlpToMatchingVal I).toInstance.lg.level d₂ = i.val := by
          have hsub : d₂ ∈ (explodeLaminarTree I (fullLevelTree I i)).leaves :=
            LaminarTree.subset_leaves_of_mem_constraintSets _ A hA hd₂A
          rw [LaminarTree.mem_leaves, leavesList_explodeLaminarTree, List.mem_flatMap] at hsub
          obtain ⟨v, hv, hdv⟩ := hsub
          rw [mem_incidentDarts_iff] at hdv
          change (I.level (dartOwner I d₂)).val = i.val
          rw [hdv, ((fullLevelTree_spec I i).2 v).mp hv]
        have hv1D : v₁ ∈ D i := by rw [← hd₁_eq]; exact hmem_levelEdge i d₁ hd1_lv
        have hv2D : v₂ ∈ D i := by rw [← hd₂_eq]; exact hmem_levelEdge i d₂ hd2_lv
        have hd1_eq_etd : edgeToDart i ⟨v₁, hv1D⟩ = ⟨d₁, hd1_lv⟩ :=
          Subtype.ext (hedgeIdx_inj i _ d₁ (edgeToDart i ⟨v₁, hv1D⟩).2 hd1_lv
            ((hedgeToDart_idx i ⟨v₁, hv1D⟩).trans hd₁_eq.symm))
        have hd2_eq_etd : edgeToDart i ⟨v₂, hv2D⟩ = ⟨d₂, hd2_lv⟩ :=
          Subtype.ext (hedgeIdx_inj i _ d₂ (edgeToDart i ⟨v₂, hv2D⟩).2 hd2_lv
            ((hedgeToDart_idx i ⟨v₂, hv2D⟩).trans hd₂_eq.symm))
        have h1 : (σ i).le ⟨d₁, hd1_lv⟩ (edgeToDart i ⟨w, hw_in_Li⟩) := by
          rw [← hd1_eq_etd]
          exact (@linearOrderOfInj_le_iff _ _ (σ i) (edgeToDart i) (hedgeToDart_inj i)
            ⟨v₁, hv1D⟩ ⟨w, hw_in_Li⟩).mp ((hσV i v₁ w hv1D hw_in_Li).mp hle1)
        have h2 : (σ i).le (edgeToDart i ⟨w, hw_in_Li⟩) ⟨d₂, hd2_lv⟩ := by
          rw [← hd2_eq_etd]
          exact (@linearOrderOfInj_le_iff _ _ (σ i) (edgeToDart i) (hedgeToDart_inj i)
            ⟨w, hw_in_Li⟩ ⟨v₂, hv2D⟩).mp ((hσV i w v₂ hw_in_Li hv2D).mp hle2)
        have hdwA := hsat_σ i A hA ⟨d₁, hd1_lv⟩ ⟨d₂, hd2_lv⟩ (edgeToDart i ⟨w, hw_in_Li⟩)
          hd₁A hd₂A h1 h2
        exact Finset.mem_image.mpr ⟨(edgeToDart i ⟨w, hw_in_Li⟩).1, hdwA,
          hedgeToDart_idx i ⟨w, hw_in_Li⟩⟩
      · rw [List.mem_singleton.mp hsing]; exact hw_in_Li

/-- **Lemma (`lem:tlp-hv`, `main.tex:280-283`)**: There exists a quadratic-time reduction from
proper `𝒯`-Level Planarity to `SF-HV-SEG`. -/
theorem lem_tlp_hv (I : TLevelFin) :
    ((tlpToHV I).ret.IsYes ↔ I.IsYes) ∧
    (tlpToHV I).ret.size ≤ 10 * (I.size + 1) ^ 2 ∧
    (tlpToHV I).time ≤ 16 * (I.size + 1) ^ 2 := by
  rw [tlpToHV_ret]
  exact ⟨tlpToHV_isYes_iff I, tlpToHV_size_le I, tlpToHV_time_le I⟩

end Papers.arxiv_2502_16621
