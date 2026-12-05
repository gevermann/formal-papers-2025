module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Modularity
public import PaperLib.Probability.Combinatorics.PreferentialAttachment
public import Papers.arxiv_2501_06771.PairGreedyGain

/-!
# Tree Volume Identities and Greedy-Partition Prefix Volume Bounds

This module formalizes mini-vertex subset cardinality and volume identities on `paTree` and
`paGraph`, prefix stability of `paMiniVertices`, step splitting of the pair-greedy partition,
block-residual volume bounds in terms of recent back-edges, and the prefix-to-full-graph volume
difference bound, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».ncard_le_volume_paTree`: subset cardinality lower-bounds `paTree`
  volume.
* `Papers.«arxiv-2501.06771».greedy_ncard_eq`: cardinality and disjointness invariants of the
  pair-greedy prefix partition and its lifted mini-vertex sets.
* `Papers.«arxiv-2501.06771».greedyMini_step_split`: decomposition of step `k + 1` greedy
  mini-vertex sets into step `k` sets and disjoint size-`h` blocks.
* `Papers.«arxiv-2501.06771».abs_residual_block_le_recent`: control of new-block volume
  imbalance by `pairGreedyRecentCount`.
* `Papers.«arxiv-2501.06771».volume_paTree_diff_le_sub`,
  `Papers.«arxiv-2501.06771».volume_paGraph_pairGreedy_diff_sub_le`: prefix-to-full-horizon
  volume bounds between `paTree (2 * h * (n / 2))` and `paGraph h n`.

## Source correspondence

* `modularity_PA.tex`, `\label{thm:Prokh_Gnh_modularity}`
  (Theorem 2, lines 197--207), supporting the pair-greedy lower bound of Prokhorenkova, Prałat,
  and Raigorodskii (*Internet Mathematics*, 2017).
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### Tree degree, volume, and mini-vertex prefix helpers -/

/-- Any mini-vertex subset `S ⊆ [1, M]` has cardinality at most its `paTree M ω` volume. -/
theorem ncard_le_volume_paTree {M : ℕ} (ω : PATrajectory M) {S : Set ℕ}
    (hS : S ⊆ Set.Icc 1 M) : S.ncard ≤ (paTree M ω).volume S := by
  have hfin : (S ∩ V(paTree M ω)).Finite := Set.toFinite _
  have hinter : S ∩ V(paTree M ω) = S := by rw [vertexSet_paTree, Set.inter_eq_left.mpr hS]
  rw [(paTree M ω).volume_eq_sum_toFinset hfin]
  calc S.ncard
      = ∑ _v ∈ hfin.toFinset, (1 : ℕ) := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin, hinter]
    _ ≤ ∑ v ∈ hfin.toFinset, (paTree M ω).degree v := Finset.sum_le_sum fun v hv ↦
        one_le_degree_paTree ω (by rw [hfin.mem_toFinset, vertexSet_paTree] at hv; exact hv.2)

private lemma degree_paTree_eq_one_add_card (M : ℕ) (ω : PATrajectory M) {u : ℕ}
    (hu : u ∈ Set.Icc 1 M) :
    (paTree M ω).degree u =
      1 + (Finset.univ.filter fun t : Fin M ↦ (ω t).1 + 1 = u).card := by
  induction M with
  | zero => simp at hu
  | succ t ih =>
    conv_lhs => rw [← paTrajectoryExtend_prefixProj_last ω]
    set ω₀ := paPrefixProj t (Nat.le_succ t) ω
    set a := ω ⟨t, Nat.lt_succ_self t⟩
    have hcard : (Finset.univ.filter fun i : Fin (t + 1) ↦ (ω i).1 + 1 = u).card =
        (∑ i : Fin t, if (ω₀ i).1 + 1 = u then 1 else 0) + (if a.1 + 1 = u then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
      simp [ω₀, paPrefixProj_apply]; rfl
    rw [hcard]
    rcases eq_or_lt_of_le (Set.mem_Icc.mp hu).2 with rfl | hlt
    · rw [degree_paTree_extend_succ]
      have hsum0 : ∑ i : Fin t, (if (ω₀ i).1 + 1 = t + 1 then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ by
          have := (ω₀ i).2; have := i.2; omega
      rw [hsum0, zero_add]
      by_cases ha : a.1 = t <;> simp [ha]
    · have hu' : u ∈ Set.Icc 1 t := ⟨(Set.mem_Icc.mp hu).1, Nat.lt_succ_iff.mp hlt⟩
      rw [degree_paTree_extend_of_mem_Icc ω₀ a hu', ih ω₀ hu', Finset.card_filter]
      omega

private lemma volume_paTree_eq_ncard_add_card_targets (M : ℕ) (ω : PATrajectory M) {S : Set ℕ}
    (hS : S ⊆ Set.Icc 1 M) :
    (paTree M ω).volume S =
      S.ncard + ∑ t : Fin M, S.indicator (fun _ ↦ 1) ((ω t).1 + 1) := by
  classical
  have hfin : (S ∩ V(paTree M ω)).Finite := Set.toFinite _
  have hinter : S ∩ V(paTree M ω) = S := by rw [vertexSet_paTree, Set.inter_eq_left.mpr hS]
  rw [(paTree M ω).volume_eq_sum_toFinset hfin]
  have hsum : ∑ v ∈ hfin.toFinset, (paTree M ω).degree v =
      ∑ v ∈ hfin.toFinset, (1 + ∑ t : Fin M, if (ω t).1 + 1 = v then 1 else 0) :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hvM : v ∈ Set.Icc 1 M := hS (by rwa [hfin.mem_toFinset, hinter] at hv)
      rw [degree_paTree_eq_one_add_card M ω hvM, Finset.card_filter]
  have hcard : hfin.toFinset.card = S.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, hinter]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : (ω t).1 + 1 ∈ S
  · rw [Set.indicator_of_mem ht,
      Finset.sum_eq_single_of_mem ((ω t).1 + 1) (by rwa [hfin.mem_toFinset, hinter])
        (fun v _ hv ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hv),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [Set.indicator_of_notMem ht]
    exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun heq ↦ by
      rw [hfin.mem_toFinset, hinter] at hv; exact absurd (heq ▸ hv) ht

private lemma paMiniVertices_eq_of_subset {h i n : ℕ} (hh : 1 ≤ h) (hi : i ≤ n) {S : Set ℕ}
    (hS : S ⊆ Set.Icc 1 i) : paMiniVertices h n S = paMiniVertices h i S := by
  have h2 := paMiniVertices_inter_Icc (n := n) (i := i) hh S
  rw [Set.inter_eq_left.mpr hS] at h2
  ext u
  rw [h2, Set.mem_inter_iff, mem_paMiniVertices_iff, mem_paMiniVertices_iff, Set.mem_Icc]
  exact ⟨fun ⟨⟨_, hmem⟩, hu⟩ ↦ ⟨hu, hmem⟩,
    fun ⟨hu, hmem⟩ ↦ ⟨⟨⟨hu.1, hu.2.trans (Nat.mul_le_mul_left h hi)⟩, hmem⟩, hu⟩⟩

private lemma paMiniVertices_union (h n : ℕ) (S T : Set ℕ) :
    paMiniVertices h n (S ∪ T) = paMiniVertices h n S ∪ paMiniVertices h n T := by
  ext u; simp only [Set.mem_union, mem_paMiniVertices_iff]; tauto

private lemma paMiniVertices_sub_ge {h n k : ℕ} (hh : 1 ≤ h) {S : Set ℕ}
    (hS : S ⊆ Set.Icc (2 * k + 1) n) {u : ℕ} (hu : u ∈ paMiniVertices h n S) :
    2 * h * k + 1 ≤ u := by
  have hmem := (mem_paMiniVertices_iff h n S u).mp hu
  have hge := (hS hmem.2).1
  rw [paMiniToVertex_def] at hge
  have hdiv : 2 * k ≤ (u - 1) / h := by omega
  have hmul := (Nat.le_div_iff_mul_le hh).mp hdiv
  calc 2 * h * k + 1 = 2 * k * h + 1 := by ring
    _ ≤ u - 1 + 1 := Nat.add_le_add_right hmul 1
    _ = u := Nat.sub_add_cancel hmem.1.1

/-! ### Pair-greedy prefix invariants and block-to-full-graph volume bounds -/

/-- Cardinality and disjointness invariants for the prefix bipartition `(A, B)` of `[1, 2k]`
built by `pairGreedyPrefix 0 ∅` and its lifted mini-vertex sets `(mA, mB)` in `[1, 2hk]`. -/
theorem greedy_ncard_eq {h n k : ℕ} (hh : 1 ≤ h) (hk : 2 * k ≤ n)
    (ω : PATrajectory (h * n)) :
    let A := pairGreedyPrefix 0 ∅ ω k
    let B := Set.Icc 1 (2 * k) \ A
    let mA := paMiniVertices h (2 * k) A
    let mB := paMiniVertices h (2 * k) B
    A ⊆ Set.Icc 1 (2 * k) ∧ B ⊆ Set.Icc 1 (2 * k) ∧ Disjoint A B ∧
      A.ncard = k ∧ B.ncard = k ∧
      mA ⊆ Set.Icc 1 (2 * h * k) ∧ mB ⊆ Set.Icc 1 (2 * h * k) ∧ Disjoint mA mB ∧
      mA.ncard = h * k ∧ mB.ncard = h * k := by
  intro A B mA mB
  have hA_sub : A ⊆ Set.Icc 1 (2 * k) :=
    pairGreedyPrefix_subset_Icc_of_ge (Nat.zero_le k) hk ∅ ω
  have hB_sub : B ⊆ Set.Icc 1 (2 * k) := Set.sdiff_subset
  have hdisjAB : Disjoint A B := disjoint_sdiff_self_right
  have hc := ncard_pairGreedyPrefix_sdiff (Nat.zero_le k) hk ∅ ω
  have hemp : Set.Icc 1 (2 * 0) = (∅ : Set ℕ) := by ext x; simp
  rw [hemp, Set.sdiff_empty, Set.sdiff_empty, Nat.sub_zero] at hc
  have hm_eq : h * (2 * k) = 2 * h * k := by ring
  have hmA_sub : mA ⊆ Set.Icc 1 (2 * h * k) := fun u hu ↦
    hm_eq ▸ ((mem_paMiniVertices_iff _ _ _ _).mp hu).1
  have hmB_sub : mB ⊆ Set.Icc 1 (2 * h * k) := fun u hu ↦
    hm_eq ▸ ((mem_paMiniVertices_iff _ _ _ _).mp hu).1
  have hdisjm : Disjoint mA mB := Set.disjoint_left.mpr fun u h1 h2 ↦
    Set.disjoint_left.mp hdisjAB ((mem_paMiniVertices_iff _ _ _ _).mp h1).2
      ((mem_paMiniVertices_iff _ _ _ _).mp h2).2
  have hmA_card : mA.ncard = h * k := by rw [ncard_paMiniVertices hh hA_sub, hc.2.1]
  have hmB_card : mB.ncard = h * k := by rw [ncard_paMiniVertices hh hB_sub, hc.2.2]
  exact ⟨hA_sub, hB_sub, hdisjAB, hc.2.1, hc.2.2, hmA_sub, hmB_sub, hdisjm, hmA_card, hmB_card⟩

/-- At step `k + 1`, the greedy mini-vertex sets `mA1, mB1` partition cleanly into the previous
sets `mA, mB` and disjoint size-`h` blocks `newA, newB` inside `[2hk + 1, 2h(k + 1)]`. -/
theorem greedyMini_step_split {h n k : ℕ} (hh : 1 ≤ h) (hk1 : 2 * (k + 1) ≤ n)
    (ω : PATrajectory (h * n)) :
    let mA := paMiniVertices h (2 * k) (pairGreedyPrefix 0 ∅ ω k)
    let mB := paMiniVertices h (2 * k) (Set.Icc 1 (2 * k) \ pairGreedyPrefix 0 ∅ ω k)
    let mA1 := paMiniVertices h (2 * (k + 1)) (pairGreedyPrefix 0 ∅ ω (k + 1))
    let mB1 := paMiniVertices h (2 * (k + 1))
      (Set.Icc 1 (2 * (k + 1)) \ pairGreedyPrefix 0 ∅ ω (k + 1))
    ∃ newA newB : Set ℕ,
      mA1 = mA ∪ newA ∧ mB1 = mB ∪ newB ∧ Disjoint mA newA ∧ Disjoint mB newB ∧
      Disjoint newA newB ∧ newA ⊆ Set.Icc (2 * h * k + 1) (2 * h * (k + 1)) ∧
      newB ⊆ Set.Icc (2 * h * k + 1) (2 * h * (k + 1)) ∧ newA.ncard = h ∧ newB.ncard = h := by
  intro mA mB mA1 mB1
  obtain ⟨hA_sub, hB_sub, _, _, _, hmA_sub, hmB_sub, _, _, _⟩ :=
    greedy_ncard_eq hh (by omega : 2 * k ≤ n) ω
  have h2k_le : 2 * k ≤ 2 * (k + 1) := by omega
  have hmA_lift : paMiniVertices h (2 * (k + 1)) (pairGreedyPrefix 0 ∅ ω k) = mA :=
    paMiniVertices_eq_of_subset hh h2k_le hA_sub
  have hmB_lift : paMiniVertices h (2 * (k + 1))
      (Set.Icc 1 (2 * k) \ pairGreedyPrefix 0 ∅ ω k) = mB :=
    paMiniVertices_eq_of_subset hh h2k_le hB_sub
  have hstep_aux : ∀ a b : ℕ, a ∈ Set.Icc (2 * k + 1) (2 * (k + 1)) →
      b ∈ Set.Icc (2 * k + 1) (2 * (k + 1)) → a ≠ b →
      pairGreedyPrefix 0 ∅ ω (k + 1) = insert a (pairGreedyPrefix 0 ∅ ω k) →
      ∃ newA newB : Set ℕ,
        mA1 = mA ∪ newA ∧ mB1 = mB ∪ newB ∧ Disjoint mA newA ∧ Disjoint mB newB ∧
        Disjoint newA newB ∧ newA ⊆ Set.Icc (2 * h * k + 1) (2 * h * (k + 1)) ∧
        newB ⊆ Set.Icc (2 * h * k + 1) (2 * h * (k + 1)) ∧
        newA.ncard = h ∧ newB.ncard = h := by
    intro a b ha hb hab hA1_eq
    have ha1 := ha.1; have ha2 := ha.2
    have hb1 := hb.1; have hb2 := hb.2
    have ha_ge : 1 ≤ a := by omega
    have hb_ge : 1 ≤ b := by omega
    have ha_rng : a ∈ Set.Icc 1 (2 * (k + 1)) := ⟨ha_ge, ha2⟩
    have hb_rng : b ∈ Set.Icc 1 (2 * (k + 1)) := ⟨hb_ge, hb2⟩
    have hB1_eq : Set.Icc 1 (2 * (k + 1)) \ pairGreedyPrefix 0 ∅ ω (k + 1) =
        (Set.Icc 1 (2 * k) \ pairGreedyPrefix 0 ∅ ω k) ∪ {b} := by
      rw [hA1_eq]; ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_Icc]
      by_cases hxA : x ∈ pairGreedyPrefix 0 ∅ ω k
      · have hxa : x ≠ a := fun h ↦ by have := (hA_sub hxA).2; omega
        have hxb : x ≠ b := fun h ↦ by have := (hA_sub hxA).2; omega
        simp [hxA, hxa, hxb]
      · have h2 : x = 2 * k + 1 ∨ x = 2 * k + 2 → x = a ∨ x = b := fun hx ↦ by omega
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hxna⟩
          by_cases hx2k : x ≤ 2 * k
          · exact Or.inl ⟨⟨hx1, hx2k⟩, hxA⟩
          · rcases h2 (by omega) with rfl | rfl
            · exact absurd (Or.inl rfl) hxna
            · exact Or.inr rfl
        · rintro (⟨⟨hx1, hx2⟩, _⟩ | rfl)
          · refine ⟨⟨hx1, by omega⟩, fun h ↦ ?_⟩
            rcases h with rfl | h'
            · omega
            · exact hxA h'
          · refine ⟨⟨hb_ge, hb2⟩, fun h ↦ ?_⟩
            rcases h with heq | h'
            · exact hab heq.symm
            · have := (hA_sub h').2; omega
    refine ⟨paMiniVertices h (2 * (k + 1)) {a}, paMiniVertices h (2 * (k + 1)) {b}, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ncard_paMiniVertices_singleton hh ha_rng,
      ncard_paMiniVertices_singleton hh hb_rng⟩
    · rw [show mA1 = paMiniVertices h (2 * (k + 1)) (pairGreedyPrefix 0 ∅ ω k ∪ {a}) from by
        simp only [mA1, hA1_eq, Set.insert_eq, Set.union_comm], paMiniVertices_union, hmA_lift]
    · rw [show mB1 = paMiniVertices h (2 * (k + 1))
        ((Set.Icc 1 (2 * k) \ pairGreedyPrefix 0 ∅ ω k) ∪ {b}) from by simp only [mB1, hB1_eq],
        paMiniVertices_union, hmB_lift]
    · exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
        have h1 := (hmA_sub hu1).2
        have h2 := paMiniVertices_sub_ge hh (Set.singleton_subset_iff.mpr ha) hu2
        omega
    · exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
        have h1 := (hmB_sub hu1).2
        have h2 := paMiniVertices_sub_ge hh (Set.singleton_subset_iff.mpr hb) hu2
        omega
    · exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ hab
        (((mem_paMiniVertices_iff _ _ _ _).mp hu1).2.symm.trans
          ((mem_paMiniVertices_iff _ _ _ _).mp hu2).2)
    · intro u hu
      have h1 := paMiniVertices_sub_ge hh (Set.singleton_subset_iff.mpr ha) hu
      have h2 := ((mem_paMiniVertices_iff _ _ _ _).mp hu).1.2
      rw [show h * (2 * (k + 1)) = 2 * h * (k + 1) by ring] at h2
      exact ⟨h1, h2⟩
    · intro u hu
      have h1 := paMiniVertices_sub_ge hh (Set.singleton_subset_iff.mpr hb) hu
      have h2 := ((mem_paMiniVertices_iff _ _ _ _).mp hu).1.2
      rw [show h * (2 * (k + 1)) = 2 * h * (k + 1) by ring] at h2
      exact ⟨h1, h2⟩
  have hsucc := pairGreedyPrefix_succ (Nat.zero_le k) hk1 ∅ ω
  dsimp only at hsucc
  split_ifs at hsucc
  · exact hstep_aux (2 * k + 1) (2 * k + 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) hsucc
  · exact hstep_aux (2 * k + 2) (2 * k + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) hsucc

/-- The volume imbalance of two disjoint size-`h` blocks inside `[2hk + 1, 2h(k + 1)]` at time
`2h(k + 1)` is bounded by `pairGreedyRecentCount ω (k + 1)`. -/
theorem abs_residual_block_le_recent {h n k : ℕ} (hh : 1 ≤ h) (hk1 : 2 * (k + 1) ≤ n)
    (ω : PATrajectory (h * n)) {newA newB : Set ℕ}
    (hnewA_sub : newA ⊆ Set.Icc (2 * h * k + 1) (2 * h * (k + 1)))
    (hnewB_sub : newB ⊆ Set.Icc (2 * h * k + 1) (2 * h * (k + 1)))
    (hdisj : Disjoint newA newB) (hnewA_card : newA.ncard = h) (hnewB_card : newB.ncard = h) :
    let M1 := 2 * h * (k + 1)
    let hM1 : M1 ≤ h * n := by
      calc 2 * h * (k + 1) = h * (2 * (k + 1)) := by ring
        _ ≤ h * n := Nat.mul_le_mul_left h hk1
    |((paTree M1 (paPrefixProj M1 hM1 ω)).volume newA : ℝ) -
        ((paTree M1 (paPrefixProj M1 hM1 ω)).volume newB : ℝ)| ≤
      (pairGreedyRecentCount ω (k + 1) : ℝ) := by
  intro M1 hM1
  let M0 := 2 * h * k
  have hA_I : newA ⊆ Set.Icc 1 M1 := fun u hu ↦
    ⟨by have := (hnewA_sub hu).1; omega, (hnewA_sub hu).2⟩
  have hB_I : newB ⊆ Set.Icc 1 M1 := fun u hu ↦
    ⟨by have := (hnewB_sub hu).1; omega, (hnewB_sub hu).2⟩
  let ω1 := paPrefixProj M1 hM1 ω
  rw [volume_paTree_eq_ncard_add_card_targets M1 ω1 hA_I,
    volume_paTree_eq_ncard_add_card_targets M1 ω1 hB_I, hnewA_card, hnewB_card]
  push_cast
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hrng : 2 * (k + 1) ≤ n ∧ 1 ≤ k + 1 := ⟨hk1, Nat.succ_pos k⟩
  have hrec_eq : pairGreedyRecentCount ω (k + 1) = (Finset.univ.filter fun s : Fin (2 * h) ↦
      M0 < (ω ⟨M0 + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M0)
        (block_le_mul (Nat.succ_pos k) hk1)⟩).1 + 1).card := by
    rw [pairGreedyRecentCount_def, dite_eq_left_of_eq_true (eq_true hrng),
      pairGreedyBlockRecent_def]
    congr 1
  rw [hrec_eq]
  have hM1_eq : M1 = M0 + 2 * h := by dsimp [M1, M0]; ring
  have hind_cast : ∀ (S : Set ℕ) (x : ℕ),
      ((S.indicator (fun _ ↦ (1 : ℕ)) x : ℕ) : ℝ) = S.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro S x; by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [hind_cast]
  have hbij : ∑ t : Fin M1, (newA.indicator (fun _ ↦ (1 : ℝ)) ((ω1 t).1 + 1) -
        newB.indicator (fun _ ↦ (1 : ℝ)) ((ω1 t).1 + 1)) =
      ∑ s : Fin (2 * h), (newA.indicator (fun _ ↦ (1 : ℝ))
          ((ω ⟨M0 + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M0)
            (block_le_mul (Nat.succ_pos k) hk1)⟩).1 + 1) -
        newB.indicator (fun _ ↦ (1 : ℝ))
          ((ω ⟨M0 + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M0)
            (block_le_mul (Nat.succ_pos k) hk1)⟩).1 + 1)) := by
    let f : ℕ → ℝ := fun i ↦ if hi : i < M1 then
      newA.indicator (fun _ ↦ (1 : ℝ)) ((ω1 ⟨i, hi⟩).1 + 1) -
      newB.indicator (fun _ ↦ (1 : ℝ)) ((ω1 ⟨i, hi⟩).1 + 1) else 0
    have hlhs : ∑ t : Fin M1, (newA.indicator (fun _ ↦ (1 : ℝ)) ((ω1 t).1 + 1) -
          newB.indicator (fun _ ↦ (1 : ℝ)) ((ω1 t).1 + 1)) = ∑ i ∈ Finset.range M1, f i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [f, t.2]
    have hsplit : ∑ i ∈ Finset.range M1, f i =
        ∑ i ∈ Finset.range M0, f i + ∑ i ∈ Finset.Ico M0 M1, f i := by
      rw [Finset.sum_range_add_sum_Ico f (by dsimp [M0, M1]; nlinarith)]
    have hzero : ∑ i ∈ Finset.range M0, f i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi0 : i < 2 * h * k := Finset.mem_range.mp hi
      have hi1 : i < M1 := lt_of_lt_of_le hi0 (by dsimp [M0, M1]; nlinarith)
      have hi1_lt : (ω1 ⟨i, hi1⟩).1 < i + 1 := (ω1 ⟨i, hi1⟩).2
      have hnA : (ω1 ⟨i, hi1⟩).1 + 1 ∉ newA := fun hm ↦ by have := (hnewA_sub hm).1; omega
      have hnB : (ω1 ⟨i, hi1⟩).1 + 1 ∉ newB := fun hm ↦ by have := (hnewB_sub hm).1; omega
      simp [f, hi1, hnA, hnB]
    rw [hlhs, hsplit, hzero, zero_add]
    have hico : ∑ i ∈ Finset.Ico M0 M1, f i = ∑ j ∈ Finset.range (2 * h), f (M0 + j) := by
      have hsub := Finset.sum_Ico_add' f 0 (2 * h) M0
      rw [zero_add, Nat.add_comm (2 * h) M0, ← hM1_eq, ← Finset.range_eq_Ico] at hsub
      exact hsub.symm.trans (Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm])
    rw [hico, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs1 : M0 + s.1 < M1 := by rw [hM1_eq]; exact Nat.add_lt_add_left s.2 M0
    have hω1 : (ω1 ⟨M0 + s.1, hs1⟩).1 =
        (ω ⟨M0 + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M0)
          (block_le_mul (Nat.succ_pos k) hk1)⟩).1 := by simp [ω1, paPrefixProj_apply]
    simp [f, hs1, hω1]
  rw [hbij, Finset.card_filter, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  set a := (ω ⟨M0 + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M0)
    (block_le_mul (Nat.succ_pos k) hk1)⟩).1 + 1
  by_cases ha : M0 < a
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), Nat.cast_one]
    by_cases hA : a ∈ newA
    · simp [hA, Set.disjoint_left.mp hdisj hA]
    · by_cases hB : a ∈ newB <;> simp [hA, hB]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), Nat.cast_zero]
    have hnA : a ∉ newA := fun hm ↦ ha (by have := (hnewA_sub hm).1; omega)
    have hnB : a ∉ newB := fun hm ↦ ha (by have := (hnewB_sub hm).1; omega)
    simp [hnA, hnB]

/-- Volume growth of a prefix set `S ⊆ [1, M₀]` between time `M₀` and time `M` in `paTree` is
nonnegative and at most `M - M₀`. -/
theorem volume_paTree_diff_le_sub {M₀ M : ℕ} (hM₀ : M₀ ≤ M) (ω : PATrajectory M)
    {S : Set ℕ} (hS : S ⊆ Set.Icc 1 M₀) :
    ((paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume S : ℝ) ≤ ((paTree M ω).volume S : ℝ) ∧
      ((paTree M ω).volume S : ℝ) ≤
        ((paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume S : ℝ) + ((M - M₀ : ℕ) : ℝ) := by
  classical
  have hS_M : S ⊆ Set.Icc 1 M := hS.trans (Set.Icc_subset_Icc_right hM₀)
  have hnat : (paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume S ≤ (paTree M ω).volume S ∧
      (paTree M ω).volume S ≤ (paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume S + (M - M₀) := by
    rw [volume_paTree_eq_ncard_add_card_targets M₀ (paPrefixProj M₀ hM₀ ω) hS,
      volume_paTree_eq_ncard_add_card_targets M ω hS_M]
    let f : ℕ → ℕ := fun i ↦
      if hi : i < M then S.indicator (fun _ ↦ 1) ((ω ⟨i, hi⟩).1 + 1) else 0
    have h1 : ∑ t : Fin M₀, S.indicator (fun _ ↦ 1) (((paPrefixProj M₀ hM₀ ω) t).1 + 1) =
        ∑ i ∈ Finset.range M₀, f i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ ↦ by
        have htM := lt_of_lt_of_le t.2 hM₀
        simp [f, htM, paPrefixProj_apply]
    have h2 : ∑ t : Fin M, S.indicator (fun _ ↦ 1) ((ω t).1 + 1) =
        ∑ i ∈ Finset.range M, f i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [f, t.2]
    rw [h1, h2, ← Finset.sum_range_add_sum_Ico f hM₀]
    have hle : ∑ i ∈ Finset.Ico M₀ M, f i ≤ M - M₀ := by
      calc ∑ i ∈ Finset.Ico M₀ M, f i
          ≤ ∑ _i ∈ Finset.Ico M₀ M, 1 := Finset.sum_le_sum fun i _ ↦ by
            dsimp [f]
            split_ifs <;> [exact Set.indicator_le (fun _ _ ↦ le_rfl) _; exact zero_le_one]
        _ = M - M₀ := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    constructor <;> omega
  exact ⟨by exact_mod_cast hnat.1, by exact_mod_cast hnat.2⟩

/-- The `paGraph h n` volume imbalance of `pairGreedyPartition 0 ∅ ω` differs from the
prefix-tree volume imbalance at time `2h ⌊n / 2⌋` by at most `3h`. -/
theorem volume_paGraph_pairGreedy_diff_sub_le {h n : ℕ} (hh : 1 ≤ h) (hn : 2 ≤ n)
    (ω : PATrajectory (h * n)) :
    let m := n / 2
    let A := pairGreedyPartition 0 ∅ ω
    let B := V(paGraph h n ω) \ A
    let Mm := 2 * h * m
    let hMm : Mm ≤ h * n := by
      calc 2 * h * m = h * (2 * m) := by ring
        _ ≤ h * n := Nat.mul_le_mul_left h (Nat.mul_div_le n 2)
    let mA := paMiniVertices h (2 * m) (pairGreedyPrefix 0 ∅ ω m)
    let mB := paMiniVertices h (2 * m) (Set.Icc 1 (2 * m) \ pairGreedyPrefix 0 ∅ ω m)
    let Dm := ((paTree Mm (paPrefixProj Mm hMm ω)).volume mA : ℝ) -
      ((paTree Mm (paPrefixProj Mm hMm ω)).volume mB : ℝ)
    |((paGraph h n ω).volume A : ℝ) - ((paGraph h n ω).volume B : ℝ) - Dm| ≤ 3 * (h : ℝ) := by
  intro m A B Mm hMm mA mB Dm
  have hm_rng : 2 * m ≤ n := Nat.mul_div_le n 2
  obtain ⟨hA_sub, hB_sub, _, _, _, hmA_sub, hmB_sub, _, _, _⟩ := greedy_ncard_eq hh hm_rng ω
  have hB_set : B = Set.Icc 1 n \ pairGreedyPrefix 0 ∅ ω m := by
    dsimp [B, A]; rw [vertexSet_paGraph hh ω, pairGreedyPartition_def]
  have hB_eq : B = (Set.Icc 1 (2 * m) \ pairGreedyPrefix 0 ∅ ω m) ∪ Set.Icc (2 * m + 1) n := by
    rw [hB_set]; ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx1, hxn⟩, hxA⟩
      by_cases hx2m : x ≤ 2 * m
      · exact Or.inl ⟨⟨hx1, hx2m⟩, hxA⟩
      · exact Or.inr ⟨by omega, hxn⟩
    · rintro (⟨⟨hx1, hx2m⟩, hxA⟩ | ⟨hx1, hxn⟩)
      · exact ⟨⟨hx1, hx2m.trans hm_rng⟩, hxA⟩
      · exact ⟨⟨by omega, hxn⟩, fun hxA ↦ by have := (hA_sub hxA).2; omega⟩
  let tailB := paMiniVertices h n (Set.Icc (2 * m + 1) n)
  have hmA_eq : paMiniVertices h n A = mA := by
    rw [show A = pairGreedyPrefix 0 ∅ ω m from pairGreedyPartition_def _ _ _]
    exact paMiniVertices_eq_of_subset hh hm_rng hA_sub
  have hmB_eq : paMiniVertices h n B = mB ∪ tailB := by
    rw [hB_eq, paMiniVertices_union, paMiniVertices_eq_of_subset hh hm_rng hB_sub]
  have hdisj_tail : Disjoint mB tailB := Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
    have h1 := (hmB_sub hu1).2
    have h2 := paMiniVertices_sub_ge hh Set.Subset.rfl hu2
    omega
  rw [volume_paGraph_eq_paTree hh ω A, volume_paGraph_eq_paTree hh ω B, hmA_eq, hmB_eq,
    Graph.volume_union_disjoint hdisj_tail]
  push_cast
  obtain ⟨hA_lo, hA_hi⟩ := volume_paTree_diff_le_sub hMm ω hmA_sub
  obtain ⟨hB_lo, hB_hi⟩ := volume_paTree_diff_le_sub hMm ω hmB_sub
  have hnat_diff : h * n - Mm ≤ h := by
    have : h * n = Mm + h * (n % 2) := by
      calc h * n = h * (2 * m + n % 2) := by rw [Nat.div_add_mod n 2]
        _ = Mm + h * (n % 2) := by dsimp [Mm]; ring
    have := Nat.mul_le_mul_left h (by have := Nat.mod_lt n two_pos; omega : n % 2 ≤ 1)
    omega
  have hdiff_le : ((h * n - Mm : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hnat_diff
  have htail_nn : 0 ≤ ((paTree (h * n) ω).volume tailB : ℝ) := by positivity
  have htail_nat : (paTree (h * n) ω).volume tailB ≤ 2 * h := by
    classical
    have htail_I : tailB ⊆ Set.Icc 1 (h * n) := fun u hu ↦
      ((mem_paMiniVertices_iff _ _ _ _).mp hu).1
    rw [volume_paTree_eq_ncard_add_card_targets (h * n) ω htail_I]
    have hcard_tail : tailB.ncard ≤ h := by
      have hsub_tail : Set.Icc (2 * m + 1) n ⊆ Set.Icc 1 n := fun _ hx ↦
        ⟨by have := hx.1; omega, hx.2⟩
      dsimp only [tailB]
      rw [ncard_paMiniVertices hh hsub_tail, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
      have : n + 1 - (2 * m + 1) ≤ 1 := by dsimp only [m]; omega
      exact (Nat.mul_le_mul_left h this).trans (by simp)
    have hsum_tail : ∑ t : Fin (h * n), tailB.indicator (fun _ ↦ 1) ((ω t).1 + 1) ≤ h := by
      let g : ℕ → ℕ := fun i ↦ if hi : i < h * n then
        tailB.indicator (fun _ ↦ 1) ((ω ⟨i, hi⟩).1 + 1) else 0
      have heq : ∑ t : Fin (h * n), tailB.indicator (fun _ ↦ 1) ((ω t).1 + 1) =
          ∑ i ∈ Finset.range (h * n), g i := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [g, t.2]
      rw [heq, ← Finset.sum_range_add_sum_Ico g hMm]
      have h0 : ∑ i ∈ Finset.range Mm, g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hi0 : i < 2 * h * m := Finset.mem_range.mp hi
        have hiM : i < h * n := lt_of_lt_of_le hi0 hMm
        have hnmem : (ω ⟨i, hiM⟩).1 + 1 ∉ tailB := fun hm ↦ by
          have h1 := paMiniVertices_sub_ge hh Set.Subset.rfl hm
          have h2 : (ω ⟨i, hiM⟩).1 < i + 1 := (ω ⟨i, hiM⟩).2
          omega
        simp [g, hiM, hnmem]
      rw [h0, zero_add]
      calc ∑ i ∈ Finset.Ico Mm (h * n), g i
          ≤ ∑ _i ∈ Finset.Ico Mm (h * n), 1 := Finset.sum_le_sum fun i _ ↦ by
            dsimp [g]
            split_ifs <;> [exact Set.indicator_le (fun _ _ ↦ le_rfl) _; exact zero_le_one]
        _ ≤ h := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; exact hnat_diff
    omega
  have htail_le : ((paTree (h * n) ω).volume tailB : ℝ) ≤ 2 * (h : ℝ) := by
    exact_mod_cast htail_nat
  rw [abs_le]; constructor <;> dsimp only [Dm] <;> linarith

end Papers.arxiv_2501_06771
