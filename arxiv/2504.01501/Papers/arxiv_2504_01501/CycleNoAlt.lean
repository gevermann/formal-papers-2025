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

public import Papers.arxiv_2504_01501.CycleNoAltReroute

/-!
# Ruling Out the Alternating Structure: Case 2 and Final Exclusion (Section 2.2.4)

This module formalizes Subcase 2.1 and Subcase 2.2 of Case 2 in Section 2.2.4 of Adak and Chandran
(`arXiv:2504.01501`) and combines Cases 1 and 2 to prove that `|S| > 1` is impossible in an
extremal graph for Theorem 2.2:

- `not_one_lt_card_extNeighbors_case_two_sub1`: Subcase 2.1 (`Pred_w(1) ∈ V(C)`);
- `not_one_lt_card_extNeighbors_case_two_sub2`: Subcase 2.2 (`Pred_w(1) ∉ V(C)`);
- `not_one_lt_card_extNeighbors_case_two`: Case 2 exclusion;
- `not_one_lt_card_extNeighbors_of_cycleBound_eq`: concluding `¬ (1 < |S|)` under equality in
  Theorem 2.2.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section AlternatingCaseTwo

variable {V : Type*}

/-- Index-equality congruence for `List.getElem`. -/
private lemma getElem_congr {L : List V} {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hij : i = j) : L[i]'hi = L[j]'hj := by
  subst hij; rfl

/-- Membership transfer across equal list indices. -/
private lemma mem_of_getElem_congr {L : List V} {S : Finset V} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i = j) (h : L[i]'hi ∈ S) :
    L[j]'hj ∈ S := by
  subst hij; exact h

/-- Non-membership transfer across equal list indices. -/
private lemma notMem_of_getElem_congr {L : List V} {S : Finset V} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i = j) (h : L[i]'hi ∉ S) :
    L[j]'hj ∉ S := by
  subst hij; exact h

/-- Element access in a cyclic rotation `C.drop k ++ C.take k`. -/
private lemma getElem_rotate {C : List V} {k i : ℕ} (hk : k < C.length) (hi : i < C.length) :
    (C.drop k ++ C.take k)[i]'(by
      simp only [List.length_append, List.length_drop, List.length_take]; omega) =
      C[(k + i) % C.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases hki : k + i < C.length
  · rw [List.getElem_append_left (by simp only [List.length_drop]; omega), List.getElem_drop]
    exact getElem_congr _ _ (Nat.mod_eq_of_lt hki).symm
  · rw [List.getElem_append_right (by simp only [List.length_drop]; omega), List.getElem_take]
    apply getElem_congr
    simp only [List.length_drop]
    have h1 : k + i = (k + i - C.length) + C.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Exclusion of alternating cycles `C` when `Pred_w(1) = P[p - 1] ∈ C`. -/
private theorem not_one_lt_card_extNeighbors_case_two_sub1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {C : List V} (hC : IsCyclicWalkList G C)
    (hc_le_C : vertexCycleWeight G (P.getLast hP.1.1) ≤ C.length)
    (hC_U : ∀ x ∈ C, x ∉ extTerminalSet G P)
    (h_no_consec : ∀ (i : ℕ) (hi : i < C.length),
      C[i]'hi ∈ extNeighbors G P (P.getLast hP.1.1) ∨
        C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈ extNeighbors G P (P.getLast hP.1.1))
    (hp_pos : 1 ≤ pivotIndex G P (P.getLast hP.1.1))
    (hpm1_C : P[pivotIndex G P (P.getLast hP.1.1) - 1]'(by
      simp only [pivotIndex_def]
      have := hP.1.1; have := List.length_pos_of_ne_nil this; omega) ∈ C) :
    False := by
  classical
  set v := P.getLast hP.1.1
  have hvL : v ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_left _ hvL
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv_ext
  have halt := alternating_structure_of_mem_terminalSet heq hP hP2 hvL
    Relation.ReflTransGen.refl (List.getLast?_eq_some_getLast hP.1.1) hS_gt
  have hcond_v := (eq_conditions_of_cycleBound_eq heq hP hP2).1 v hv_ext
  set p := pivotIndex G P v
  set c := vertexCycleWeight G v
  set S := extNeighbors G P v
  set w := pivotVertex G P v P
  have hpc : p + c = P.length := by simp only [p, pivotIndex_def]; omega
  have hcardS : S.card = (terminalSet G P).card := halt.2.2.2.2
  have hc_eq_2S : c = 2 * S.card := by
    have := hcond_v.1
    change vertexCycleWeight G v = (terminalSet G P).card + S.card at this
    change vertexCycleWeight G v = 2 * S.card
    omega
  have hC4 : 4 ≤ C.length := by omega
  obtain ⟨hC_len_eq, _, hno_consec_S⟩ :=
    alternating_cycle_partition_and_strict hC (by omega) h_no_consec
  have hnot_in_drop_p : ∀ {z : V}, z ∉ extTerminalSet G P → z ∉ S → z ∉ P.drop p := by
    intro z hz_ext hzS hz_drop
    rw [List.mem_iff_getElem] at hz_drop
    obtain ⟨k, hk_lt, rfl⟩ := hz_drop
    simp only [List.length_drop] at hk_lt
    rw [List.getElem_drop] at hz_ext hzS
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · exact hzS (halt.2.2.1 k (by omega) hk_even)
    · exact hz_ext (Finset.mem_union_left _ (halt.2.2.2.1 k (by omega) hk_odd))
  obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.getElem_of_mem hpm1_C
  let C' := C.drop k₀ ++ C.take k₀
  have hC' : IsCyclicWalkList G C' := isCyclicWalkList_rotate hC hk₀_lt
  have hC'_len : C'.length = C.length := by
    simp only [C', List.length_append, List.length_drop, List.length_take]; omega
  have hC'_mem : ∀ x, x ∈ C' ↔ x ∈ C := fun x ↦ by
    simp only [C', List.mem_append]
    exact ⟨fun h ↦ h.elim List.mem_of_mem_drop List.mem_of_mem_take, fun h ↦ by
      rw [← List.take_append_drop k₀ C, List.mem_append] at h; exact h.symm⟩
  have hC'_0 : C'[0]'(by omega) = P[p - 1]'(by omega) := by
    rw [getElem_rotate hk₀_lt (by omega)]
    exact (getElem_congr _ hk₀_lt (by rw [Nat.add_zero, Nat.mod_eq_of_lt hk₀_lt])).trans hk₀_eq
  have hC'_U : ∀ x ∈ C', x ∉ extTerminalSet G P := fun x hx ↦ hC_U x ((hC'_mem x).mp hx)
  have hC'_0_not_S : C'[0]'(by omega) ∉ S := by
    rw [hC'_0]
    intro h0S
    have hadj_v0 : G.Adj v (P[p - 1]'(by omega)) := by
      dsimp only [S] at h0S
      rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
        mem_neighborFinset] at h0S
      exact h0S.1
    exact no_neighbor_before_pivot hP hP2 hv_ext
      (Or.inl ⟨hvL, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩)
      (by simp only [pivotIndex_def]; dsimp only [p] at hp_pos; omega) hadj_v0
  have hC'_alt : ∀ (k : ℕ) (hk : k < C'.length),
      (Even k → C'[k]'hk ∉ S) ∧ (Odd k → C'[k]'hk ∈ S) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun _ ↦ hC'_0_not_S, fun hodd ↦ absurd hodd (by decide)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih_even, ih_odd⟩ := ih (by omega)
      have hmod : ((k₀ + k) % C.length + 1) % C.length = (k₀ + (k + 1)) % C.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      constructor
      · intro hk1_even
        have hk_odd : Odd k := by obtain ⟨m, hm⟩ := hk1_even; exact ⟨m - 1, by omega⟩
        have hk_S : C[(k₀ + k) % C.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
          have h1 := ih_odd hk_odd
          rwa [getElem_rotate hk₀_lt (by omega)] at h1
        rw [getElem_rotate hk₀_lt (by omega)]
        exact notMem_of_getElem_congr (Nat.mod_lt _ (by omega)) _ hmod
          (hno_consec_S _ _ hk_S)
      · intro hk1_odd
        have hk_even : Even k := by obtain ⟨m, hm⟩ := hk1_odd; exact ⟨m, by omega⟩
        have hk_not_S : C[(k₀ + k) % C.length]'(Nat.mod_lt _ (by omega)) ∉ S := by
          have h1 := ih_even hk_even
          rwa [getElem_rotate hk₀_lt (by omega)] at h1
        rw [getElem_rotate hk₀_lt (by omega)]
        exact mem_of_getElem_congr (Nat.mod_lt _ (by omega)) _ hmod
          ((h_no_consec _ _).resolve_left hk_not_S)
  have hC'_even_not_P : ∀ (k : ℕ) (hk : k < C'.length), Even k → 1 ≤ k → C'[k]'hk ∉ P := by
    intro k hk hk_even hk1 hkP
    have hk_not_S : C'[k]'hk ∉ S := (hC'_alt k hk).1 hk_even
    have hk_not_ext : C'[k]'hk ∉ extTerminalSet G P := hC'_U _ (List.getElem_mem _)
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hkP
    have hj_lt_p : j < p := by
      by_contra hge
      apply hnot_in_drop_p hk_not_ext hk_not_S
      rw [← hj_eq, List.mem_iff_getElem]
      exact ⟨j - p, by simp only [List.length_drop]; omega,
        by rw [List.getElem_drop]; congr 1; omega⟩
    have hj_ne_pm1 : j ≠ p - 1 := by
      intro heq_pm1
      have hidx := (List.nodup_iff_injective_getElem.mp hC'.2.1)
        (a₁ := ⟨k, hk⟩) (a₂ := ⟨0, by omega⟩)
        (by dsimp only; rw [hC'_0, ← hj_eq]; congr 1)
      have hfin := Fin.mk.inj hidx
      omega
    have hj_lt_piv : j + 1 < pivotIndex G P (P.getLast hP.1.1) := by
      have h1 : j < pivotIndex G P (P.getLast hP.1.1) := hj_lt_p
      have h2 : j ≠ pivotIndex G P (P.getLast hP.1.1) - 1 := hj_ne_pm1
      omega
    have hk_prev_S : C'[k - 1]'(by omega) ∈ S :=
      (hC'_alt (k - 1) (by omega)).2 (by obtain ⟨m, hm⟩ := hk_even; exact ⟨m - 1, by omega⟩)
    have hk_next_lt : k + 1 < C'.length := by
      by_contra hge
      have hk_last : k + 1 = C'.length := by omega
      have hC'_even : Even C'.length := by rw [hC'_len, hC_len_eq]; exact ⟨S.card, by omega⟩
      obtain ⟨m1, hm1⟩ := hk_even
      obtain ⟨m2, hm2⟩ := hC'_even
      omega
    have hk_next_S : C'[k + 1]'hk_next_lt ∈ S :=
      (hC'_alt (k + 1) hk_next_lt).2 (by obtain ⟨m, hm⟩ := hk_even; exact ⟨m, by omega⟩)
    have hprev_ne_next : C'[k - 1]'(by omega) ≠ C'[k + 1]'hk_next_lt := by
      intro h
      have hidx := (List.nodup_iff_injective_getElem.mp hC'.2.1)
        (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k + 1, hk_next_lt⟩) (by simpa using h)
      have hfin := Fin.mk.inj hidx
      omega
    have hadj_prev : G.Adj (C'[k - 1]'(by omega)) (P[j]'hj_lt) := by
      rw [hj_eq]
      have h1 := List.isChain_iff_getElem.mp hC'.2.2.1 (k - 1) (by omega)
      convert h1 using 2; omega
    have hadj_next : G.Adj (C'[k + 1]'hk_next_lt) (P[j]'hj_lt) := by
      rw [hj_eq]
      exact (List.isChain_iff_getElem.mp hC'.2.2.1 k (by omega)).symm
    by_cases hprev_w : C'[k - 1]'(by omega) = w
    · exact no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot
        heq hP hP2 hS_gt hk_next_S (fun h ↦ hprev_ne_next (hprev_w.trans h.symm))
        hj_lt_piv hadj_next
    · exact no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot
        heq hP hP2 hS_gt hk_prev_S hprev_w hj_lt_piv hadj_prev
  let P' := (P.take p ++ C'.drop 1) ++ [v]
  have htake_ne : P.take p ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hdrop1_ne : C'.drop 1 ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have htd_ne : P.take p ++ C'.drop 1 ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
  have hchain_td : (P.take p ++ C'.drop 1).IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨hP.1.2.2.take p, hC'.2.2.1.drop 1, fun _ ha _ hb ↦ ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast htake_ne, Option.some.injEq] at ha
    rw [Option.mem_def, List.head?_eq_some_head hdrop1_ne, Option.some.injEq] at hb
    have hla : (P.take p).getLast htake_ne = C'[0]'(by omega) := by
      simp only [List.getLast_eq_getElem, List.length_take,
        Nat.min_eq_left (by omega : p ≤ P.length), List.getElem_take, hC'_0]
    have hhb : (C'.drop 1).head hdrop1_ne = C'[1]'(by omega) := by
      simp only [List.head_eq_getElem, List.getElem_drop, Nat.add_zero]
    rw [← ha, ← hb, hla, hhb]
    exact List.isChain_iff_getElem.mp hC'.2.2.1 0 (by omega)
  have hchain_P' : P'.IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨hchain_td, List.isChain_singleton _, fun _ ha _ hb ↦ ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast htd_ne, Option.some.injEq] at ha
    rw [Option.mem_def, List.head?_singleton, Option.some.injEq] at hb
    rw [← ha, ← hb, List.getLast_append_of_ne_nil _ hdrop1_ne]
    have hla : (C'.drop 1).getLast hdrop1_ne = C'[C'.length - 1]'(by omega) := by
      simp only [List.getLast_eq_getElem, List.length_drop, List.getElem_drop]
      congr 1; omega
    have hlast_S : C'[C'.length - 1]'(by omega) ∈ S := by
      refine (hC'_alt (C'.length - 1) (by omega)).2 ?_
      have hC'_even : Even C'.length := by rw [hC'_len, hC_len_eq]; exact ⟨S.card, by omega⟩
      obtain ⟨m, hm⟩ := hC'_even
      exact ⟨m - 1, by omega⟩
    rw [hla]
    dsimp only [S] at hlast_S
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
      mem_neighborFinset] at hlast_S
    exact hlast_S.1.symm
  have hnd_td : (P.take p ++ C'.drop 1).Nodup := by
    refine List.nodup_append.mpr ⟨hP.1.2.1.sublist (List.take_sublist _ P),
      hC'.2.1.sublist (List.drop_sublist _ C'), fun a ha b hb hab ↦ ?_⟩
    subst hab
    obtain ⟨ia, hia_lt, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hb
    simp only [List.length_take, Nat.min_eq_left (by omega : p ≤ P.length)] at hia_lt
    simp only [List.length_drop] at hib_lt
    simp only [List.getElem_take, List.getElem_drop] at hib_eq
    rcases Nat.even_or_odd (1 + ib) with hib_even | hib_odd
    · exact hC'_even_not_P (1 + ib) (by omega) hib_even (by omega)
        (hib_eq.symm ▸ List.getElem_mem _)
    · have h_in_S : C'[1 + ib]'(by omega) ∈ S := (hC'_alt (1 + ib) (by omega)).2 hib_odd
      have hadj_va : G.Adj v (P[ia]'(by omega)) := by
        rw [← hib_eq]
        dsimp only [S] at h_in_S
        rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
          mem_neighborFinset] at h_in_S
        exact h_in_S.1
      exact no_neighbor_before_pivot hP hP2 hv_ext
        (Or.inl ⟨hvL, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩)
        (by simp only [pivotIndex_def]; omega) hadj_va
  have hnd_P' : P'.Nodup := by
    refine List.nodup_append.mpr ⟨hnd_td, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
    subst hab
    rw [List.mem_singleton] at hb
    subst hb
    rcases List.mem_append.mp ha with ha1 | ha2
    · obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem ha1
      simp only [List.length_take, Nat.min_eq_left (by omega : p ≤ P.length)] at hia_lt
      simp only [List.getElem_take] at hia_eq
      have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
        (a₁ := ⟨ia, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩)
        (by dsimp only; rw [hia_eq, ← List.getLast_eq_getElem hP.1.1])
      have hfin := Fin.mk.inj hidx
      omega
    · exact hC'_U _ (List.mem_of_mem_drop ha2) hv_ext
  have hP'_ne : P' ≠ [] := List.append_ne_nil_of_left_ne_nil htd_ne _
  have hhead_P' : P'.head? = some u := by
    rw [List.head?_eq_some_head hP'_ne, Option.some.injEq,
      List.head_append_of_ne_nil htd_ne, List.head_append_of_ne_nil htake_ne, List.head_take]
    have := hP.2.1
    rw [List.head?_eq_some_head hP.1.1, Option.some.injEq] at this
    exact this
  have hlen_P' : P'.length = P.length := by
    simp only [P', List.length_append, List.length_take, List.length_drop, List.length_singleton,
      Nat.min_eq_left (by omega : p ≤ P.length)]
    dsimp only [c] at hC'_len hpc
    omega
  have hP'_long : IsLongestStartPath G u P' :=
    ⟨⟨hP'_ne, hnd_P', hchain_P'⟩, hhead_P', fun Q hQ hQh ↦ hlen_P' ▸ hP.2.2 Q hQ hQh⟩
  have hv_last_P' : P'.getLast hP'_ne = v := by
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
  have hpiv_idx_P' : pivotIndex G P' v = p := by
    simp only [pivotIndex_def, hlen_P']
    change P.length - vertexCycleWeight G v = P.length - vertexCycleWeight G v
    rfl
  have hP'_idx : ∀ (k : ℕ) (hk : k < C'.length - 1),
      P'[p + k]'(by omega) = C'[1 + k]'(by omega) := by
    intro k hk
    simp only [P']
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_take,
        List.length_drop, Nat.min_eq_left (by omega : p ≤ P.length)]; omega),
      List.getElem_append_right (by simp only [List.length_take,
        Nat.min_eq_left (by omega : p ≤ P.length)]; omega)]
    simp only [List.length_take, Nat.min_eq_left (by omega : p ≤ P.length), List.getElem_drop]
    congr 1; omega
  have hvL_P' : v ∈ terminalSet G P' := hv_last_P' ▸ getLast_mem_terminalSet G hP'_ne
  have hL'_2 : 2 ≤ (terminalSet G P').card := by
    have hadj_vp : G.Adj (P'[P'.length - 1]'(by omega)) (P'[p]'(by omega)) := by
      have h0 := hP'_idx 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [← List.getLast_eq_getElem hP'_ne, hv_last_P', h0]
      have h1S : C'[1]'(by omega) ∈ S := (hC'_alt 1 (by omega)).2 ⟨0, rfl⟩
      dsimp only [S] at h1S
      rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
        mem_neighborFinset] at h1S
      exact h1S.1
    have hsucc := getElem_succ_mem_terminalSet_of_adj hP'_long Relation.ReflTransGen.refl
      (m := p) (by omega) hadj_vp
    have hne_v : P'[p + 1]'(by omega) ≠ v := by
      rw [hP'_idx 1 (by omega)]
      exact fun h ↦ hC'_U _ (List.getElem_mem _) (h ▸ hv_ext)
    exact Finset.one_lt_card.mpr ⟨P'[p + 1]'(by omega), hsucc, v, hvL_P', hne_v⟩
  have hS'_sub : extNeighbors G P' (P'.getLast hP'_ne) ⊆ S := by
    rw [hv_last_P']
    intro z hz
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP'_long (by omega)
      (Finset.mem_union_left _ hvL_P'), Finset.mem_sdiff, mem_neighborFinset] at hz
    have hzv : G.Adj v z := hz.1
    dsimp only [S]
    rw [← mem_neighborFinset,
      neighborFinset_eq_extNeighbors_of_one_lt_card heq hP hP2 hS_gt hv_ext] at hzv
    exact hzv
  have hx_L : P[p + 1]'(by omega) ∈ terminalSet G P := halt.2.2.2.1 1 (by omega) ⟨0, rfl⟩
  have hx_not_P' : P[p + 1]'(by omega) ∉ P' := by
    have hx_ext : P[p + 1]'(by omega) ∈ extTerminalSet G P := Finset.mem_union_left _ hx_L
    simp only [P', List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨fun h ↦ ?_, fun h ↦ hC'_U _ (List.mem_of_mem_drop h) hx_ext⟩, fun h ↦ ?_⟩
    · obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem h
      simp only [List.length_take, Nat.min_eq_left (by omega : p ≤ P.length)] at hia_lt
      simp only [List.getElem_take] at hia_eq
      have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
        (a₁ := ⟨ia, by omega⟩) (a₂ := ⟨p + 1, by omega⟩) (by simpa using hia_eq)
      have hfin := Fin.mk.inj hidx
      omega
    · have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
        (a₁ := ⟨p + 1, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩)
        (by dsimp only; rw [h, ← List.getLast_eq_getElem hP.1.1])
      have hfin := Fin.mk.inj hidx
      omega
  exact contradiction_of_rerouted_alternating_path heq hP hP2 hS_gt hP'_long hlen_P' hL'_2
    (by rwa [hv_last_P']) hS'_sub
    (by rw [hP'_idx 1 (by omega)]; exact hC'_even_not_P 2 (by omega) ⟨1, rfl⟩ (by omega))
    (by rw [hP'_idx 1 (by omega)]; exact hC'_U _ (List.getElem_mem _))
    (by rw [hP'_idx 2 (by omega)]; exact (hC'_alt 3 (by omega)).2 ⟨1, rfl⟩)
    hx_L hx_not_P'

/-- Exclusion of alternating cycles `C` when `Pred_w(1) ∉ V(C)`. -/
private theorem not_one_lt_card_extNeighbors_case_two_sub2 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {C : List V} (hC : IsCyclicWalkList G C)
    (hc_le_C : vertexCycleWeight G (P.getLast hP.1.1) ≤ C.length)
    (hC_U : ∀ x ∈ C, x ∉ extTerminalSet G P)
    (hC_hit : ∃ t ∈ C, t ∈ extNeighbors G P (P.getLast hP.1.1) ∧
      t ≠ pivotVertex G P (P.getLast hP.1.1) P)
    (hC_max : ∀ C' : List V, IsCyclicWalkList G C' → (∀ x ∈ C', x ∉ extTerminalSet G P) →
      (∃ t ∈ C', t ∈ extNeighbors G P (P.getLast hP.1.1) ∧
        t ≠ pivotVertex G P (P.getLast hP.1.1) P) →
      C'.length ≤ C.length)
    (h_no_consec : ∀ (i : ℕ) (hi : i < C.length),
      C[i]'hi ∈ extNeighbors G P (P.getLast hP.1.1) ∨
        C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈ extNeighbors G P (P.getLast hP.1.1))
    (h_pm1 : ¬ ∃ (_hp : 1 ≤ pivotIndex G P (P.getLast hP.1.1)),
      P[pivotIndex G P (P.getLast hP.1.1) - 1]'(by
        simp only [pivotIndex_def]
        have := hP.1.1; have := List.length_pos_of_ne_nil this; omega) ∈ C) :
    False := by
  classical
  set v := P.getLast hP.1.1
  have hvL : v ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_left _ hvL
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv_ext
  have halt := alternating_structure_of_mem_terminalSet heq hP hP2 hvL
    Relation.ReflTransGen.refl (List.getLast?_eq_some_getLast hP.1.1) hS_gt
  have hcond_v := (eq_conditions_of_cycleBound_eq heq hP hP2).1 v hv_ext
  set p := pivotIndex G P v
  set c := vertexCycleWeight G v
  set S := extNeighbors G P v
  set w := pivotVertex G P v P
  have hpc : p + c = P.length := by simp only [p, pivotIndex_def]; omega
  have hcardS : S.card = (terminalSet G P).card := halt.2.2.2.2
  have hc_eq_2S : c = 2 * S.card := by
    have := hcond_v.1
    change vertexCycleWeight G v = (terminalSet G P).card + S.card at this
    change vertexCycleWeight G v = 2 * S.card
    omega
  have hC4 : 4 ≤ C.length := by omega
  obtain ⟨hC_len_eq, hS_sub_C, hno_consec_S⟩ :=
    alternating_cycle_partition_and_strict hC (by omega) h_no_consec
  have hnot_in_drop_p : ∀ {z : V}, z ∉ extTerminalSet G P → z ∉ S → z ∉ P.drop p := by
    intro z hz_ext hzS hz_drop
    rw [List.mem_iff_getElem] at hz_drop
    obtain ⟨k, hk_lt, rfl⟩ := hz_drop
    simp only [List.length_drop] at hk_lt
    rw [List.getElem_drop] at hz_ext hzS
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · exact hzS (halt.2.2.1 k (by omega) hk_even)
    · exact hz_ext (Finset.mem_union_left _ (halt.2.2.2.1 k (by omega) hk_odd))
  have hw_eq_p : w = P[p]'(by omega) := by
    simp only [w, pivotVertex_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : pivotIndex G P v < P.length), Option.getD_some]
    rfl
  have hw_S : w ∈ S := by
    rw [hw_eq_p]; exact halt.2.2.1 0 (by omega) ⟨0, rfl⟩
  have hw_C : w ∈ C := List.mem_toFinset.mp (hS_sub_C hw_S)
  obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.getElem_of_mem hw_C
  let C' := C.drop k₀ ++ C.take k₀
  have hC' : IsCyclicWalkList G C' := isCyclicWalkList_rotate hC hk₀_lt
  have hC'_len : C'.length = C.length := by
    simp only [C', List.length_append, List.length_drop, List.length_take]; omega
  have hC'_pos : 1 ≤ C'.length := by omega
  have hC'_mem : ∀ x, x ∈ C' ↔ x ∈ C := fun x ↦ by
    simp only [C', List.mem_append]
    exact ⟨fun h ↦ h.elim List.mem_of_mem_drop List.mem_of_mem_take, fun h ↦ by
      rw [← List.take_append_drop k₀ C, List.mem_append] at h; exact h.symm⟩
  have hC'_0 : C'[0]'(by omega) = w := by
    rw [getElem_rotate hk₀_lt (by omega)]
    exact (getElem_congr _ hk₀_lt (by rw [Nat.add_zero, Nat.mod_eq_of_lt hk₀_lt])).trans hk₀_eq
  have hC'_U : ∀ x ∈ C', x ∉ extTerminalSet G P := fun x hx ↦ hC_U x ((hC'_mem x).mp hx)
  have hC'_alt : ∀ (k : ℕ) (hk : k < C'.length),
      (Even k → C'[k]'hk ∈ S) ∧ (Odd k → C'[k]'hk ∉ S) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun _ ↦ hC'_0 ▸ hw_S, fun hodd ↦ absurd hodd (by decide)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih_even, ih_odd⟩ := ih (by omega)
      have hmod : ((k₀ + k) % C.length + 1) % C.length = (k₀ + (k + 1)) % C.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      constructor
      · intro hk1_even
        have hk_odd : Odd k := by obtain ⟨m, hm⟩ := hk1_even; exact ⟨m - 1, by omega⟩
        have hk_not_S : C[(k₀ + k) % C.length]'(Nat.mod_lt _ (by omega)) ∉ S := by
          have h1 := ih_odd hk_odd
          rwa [getElem_rotate hk₀_lt (by omega)] at h1
        rw [getElem_rotate hk₀_lt (by omega)]
        exact mem_of_getElem_congr (Nat.mod_lt _ (by omega)) _ hmod
          ((h_no_consec _ _).resolve_left hk_not_S)
      · intro hk1_odd
        have hk_even : Even k := by obtain ⟨m, hm⟩ := hk1_odd; exact ⟨m, by omega⟩
        have hk_S : C[(k₀ + k) % C.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
          have h1 := ih_even hk_even
          rwa [getElem_rotate hk₀_lt (by omega)] at h1
        rw [getElem_rotate hk₀_lt (by omega)]
        exact notMem_of_getElem_congr (Nat.mod_lt _ (by omega)) _ hmod
          (hno_consec_S _ _ hk_S)
  have hC'_odd_not_P : ∀ (k : ℕ) (hk : k < C'.length), Odd k → C'[k]'hk ∉ P := by
    intro k hk hk_odd hkP
    have hk_pos : 1 ≤ k := by obtain ⟨m, hm⟩ := hk_odd; omega
    have hk_not_S : C'[k]'hk ∉ S := (hC'_alt k hk).2 hk_odd
    have hk_not_ext : C'[k]'hk ∉ extTerminalSet G P := hC'_U _ (List.getElem_mem _)
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hkP
    have hj_lt_p : j < p := by
      by_contra hge
      apply hnot_in_drop_p hk_not_ext hk_not_S
      rw [← hj_eq, List.mem_iff_getElem]
      exact ⟨j - p, by simp only [List.length_drop]; omega,
        by rw [List.getElem_drop]; congr 1; omega⟩
    have hp_pos : 1 ≤ p := by omega
    have hj_ne_pm1 : j ≠ p - 1 := by
      intro heq_pm1
      apply h_pm1
      refine ⟨hp_pos, (hC'_mem _).mp ?_⟩
      have h1 : P[p - 1]'(by omega) = C'[k]'hk :=
        (getElem_congr (by omega) hj_lt heq_pm1.symm).trans hj_eq
      rw [h1]
      exact List.getElem_mem _
    have hj_lt_piv : j + 1 < pivotIndex G P (P.getLast hP.1.1) := by
      have h1 : j < pivotIndex G P (P.getLast hP.1.1) := hj_lt_p
      have h2 : j ≠ pivotIndex G P (P.getLast hP.1.1) - 1 := hj_ne_pm1
      omega
    have hk_prev_S : C'[k - 1]'(by omega) ∈ S :=
      (hC'_alt (k - 1) (by omega)).1 (by obtain ⟨m, hm⟩ := hk_odd; exact ⟨m, by omega⟩)
    have hk_next_S : C'[(k + 1) % C'.length]'(Nat.mod_lt _ hC'_pos) ∈ S := by
      by_cases hk_last : k + 1 = C'.length
      · exact mem_of_getElem_congr (by omega) _
          (by rw [hk_last, Nat.mod_self]) (hC'_0 ▸ hw_S)
      · exact mem_of_getElem_congr (by omega) _
          (Nat.mod_eq_of_lt (by omega)).symm
          ((hC'_alt (k + 1) (by omega)).1 (by obtain ⟨m, hm⟩ := hk_odd; exact ⟨m + 1, by omega⟩))
    have hprev_ne_next : C'[k - 1]'(by omega) ≠
        C'[(k + 1) % C'.length]'(Nat.mod_lt _ hC'_pos) := by
      intro h
      have hidx := (List.nodup_iff_injective_getElem.mp hC'.2.1)
        (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨(k + 1) % C'.length, Nat.mod_lt _ hC'_pos⟩)
        (by simpa using h)
      have hfin := Fin.mk.inj hidx
      by_cases hk_last : k + 1 = C'.length
      · rw [hk_last, Nat.mod_self] at hfin; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hfin; omega
    have hadj_prev : G.Adj (C'[k - 1]'(by omega)) (P[j]'hj_lt) := by
      rw [hj_eq]
      have h1 := List.isChain_iff_getElem.mp hC'.2.2.1 (k - 1) (by omega)
      convert h1 using 2; omega
    have hadj_next : G.Adj (C'[(k + 1) % C'.length]'(Nat.mod_lt _ hC'_pos)) (P[j]'hj_lt) := by
      rw [hj_eq]
      by_cases hk_last : k + 1 = C'.length
      · have hclose := hC'.2.2.2 (List.ne_nil_of_length_pos hC'_pos)
        rw [List.getLast_eq_getElem, List.head_eq_getElem] at hclose
        have h1 := getElem_congr (by omega : 0 < C'.length)
          (Nat.mod_lt (k + 1) hC'_pos) (by rw [hk_last, Nat.mod_self])
        have h2 := getElem_congr (by omega : C'.length - 1 < C'.length) hk (by omega)
        rw [← h1, ← h2]
        exact hclose.symm
      · have h1 := getElem_congr (by omega : k + 1 < C'.length)
          (Nat.mod_lt (k + 1) hC'_pos) (Nat.mod_eq_of_lt (by omega)).symm
        rw [← h1]
        exact (List.isChain_iff_getElem.mp hC'.2.2.1 k (by omega)).symm
    by_cases hprev_w : C'[k - 1]'(by omega) = w
    · exact no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot
        heq hP hP2 hS_gt hk_next_S (fun h ↦ hprev_ne_next (hprev_w.trans h.symm))
        hj_lt_piv hadj_next
    · exact no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot
        heq hP hP2 hS_gt hk_prev_S hprev_w hj_lt_piv hadj_prev
  let P' := P.take p ++ C'
  have hC'_ne : C' ≠ [] := List.ne_nil_of_length_pos hC'_pos
  have hchain_P' : P'.IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨hP.1.2.2.take p, hC'.2.2.1, fun _ ha _ hb ↦ ?_⟩
    by_cases hp0 : p = 0
    · exfalso
      have : P.take p = [] := by simp [hp0]
      rw [this, List.getLast?_nil] at ha
      cases ha
    · have htake_ne : P.take p ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      rw [Option.mem_def, List.getLast?_eq_some_getLast htake_ne, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_eq_some_head hC'_ne, Option.some.injEq] at hb
      have hla : (P.take p).getLast htake_ne = P[p - 1]'(by omega) := by
        simp only [List.getLast_eq_getElem, List.length_take,
          Nat.min_eq_left (by omega : p ≤ P.length), List.getElem_take]
      rw [← ha, ← hb, hla, List.head_eq_getElem, hC'_0, hw_eq_p]
      convert List.isChain_iff_getElem.mp hP.1.2.2 (p - 1) (by omega) using 2
      omega
  have hnd_P' : P'.Nodup := by
    refine List.nodup_append.mpr ⟨hP.1.2.1.sublist (List.take_sublist _ P),
      hC'.2.1, fun a ha b hb hab ↦ ?_⟩
    subst hab
    obtain ⟨ia, hia_lt, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hb
    simp only [List.length_take, Nat.min_eq_left (by omega : p ≤ P.length)] at hia_lt
    simp only [List.getElem_take] at hib_eq
    rcases Nat.even_or_odd ib with hib_even | hib_odd
    · have h_in_S : C'[ib]'hib_lt ∈ S := (hC'_alt ib hib_lt).1 hib_even
      have hadj_va : G.Adj v (P[ia]'(by omega)) := by
        rw [← hib_eq]
        dsimp only [S] at h_in_S
        rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
          mem_neighborFinset] at h_in_S
        exact h_in_S.1
      exact no_neighbor_before_pivot hP hP2 hv_ext
        (Or.inl ⟨hvL, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩)
        (by simp only [pivotIndex_def]; omega) hadj_va
    · exact hC'_odd_not_P ib hib_lt hib_odd (hib_eq.symm ▸ List.getElem_mem _)
  have hP'_ne : P' ≠ [] := List.append_ne_nil_of_right_ne_nil _ hC'_ne
  have hhead_P' : P'.head? = some u := by
    by_cases hp0 : p = 0
    · have hP'_eq : P' = C' := by simp [P', hp0]
      rw [hP'_eq, List.head?_eq_some_head hC'_ne, Option.some.injEq,
        List.head_eq_getElem, hC'_0, hw_eq_p]
      have h1 : P[0]'(by omega) = u := by
        have := hP.2.1
        rw [List.head?_eq_some_head hP.1.1, List.head_eq_getElem, Option.some.injEq] at this
        exact this
      exact (getElem_congr (by omega) (by omega) hp0).trans h1
    · have htake_ne : P.take p ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      rw [List.head?_eq_some_head hP'_ne, Option.some.injEq,
        List.head_append_of_ne_nil htake_ne, List.head_take]
      have := hP.2.1
      rw [List.head?_eq_some_head hP.1.1, Option.some.injEq] at this
      exact this
  have hlen_P' : P'.length = P.length := by
    simp only [P', List.length_append, List.length_take,
      Nat.min_eq_left (by omega : p ≤ P.length)]
    dsimp only [c] at hC'_len hpc
    omega
  have hP'_long : IsLongestStartPath G u P' :=
    ⟨⟨hP'_ne, hnd_P', hchain_P'⟩, hhead_P', fun Q hQ hQh ↦ hlen_P' ▸ hP.2.2 Q hQ hQh⟩
  let v' := C'[C'.length - 1]'(by omega)
  have hv'_last_P' : P'.getLast hP'_ne = v' := by
    rw [List.getLast_append_of_ne_nil _ hC'_ne, List.getLast_eq_getElem]
  have hv'L_P' : v' ∈ terminalSet G P' := hv'_last_P' ▸ getLast_mem_terminalSet G hP'_ne
  have hv'_no_front : ∀ (j : ℕ) (hj : j < p), ¬ G.Adj v' (P[j]'(by omega)) := by
    intro j hj hadj
    let seg := (P.take p).drop j
    let M := seg ++ C'
    have hseg_ne : seg ≠ [] := List.ne_nil_of_length_pos (by
      simp only [seg, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : p ≤ P.length)]; omega)
    have hseg_head : seg.head hseg_ne = P[j]'(by omega) := by
      simp only [seg, List.head_eq_getElem, List.getElem_drop, List.getElem_take, Nat.add_zero]
    have hseg_last : seg.getLast hseg_ne = P[p - 1]'(by omega) := by
      simp only [seg, List.getLast_eq_getElem, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : p ≤ P.length), List.getElem_drop, List.getElem_take]
      congr 1; omega
    have hM_chain : M.IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨(hP.1.2.2.take p).drop j, hC'.2.2.1, fun _ ha _ hb ↦ ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hseg_ne, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_eq_some_head hC'_ne, Option.some.injEq] at hb
      rw [← ha, ← hb, hseg_last, List.head_eq_getElem, hC'_0, hw_eq_p]
      convert List.isChain_iff_getElem.mp hP.1.2.2 (p - 1) (by omega) using 2
      omega
    have hM_nd : M.Nodup := by
      refine List.nodup_append.mpr ⟨(hP.1.2.1.sublist (List.take_sublist _ P)).sublist
          (List.drop_sublist _ _), hC'.2.1, fun x hx y hy hxy ↦ ?_⟩
      exact (List.nodup_append.mp hnd_P').2.2 x (List.mem_of_mem_drop hx) y hy hxy
    have hM_ne : M ≠ [] := List.append_ne_nil_of_left_ne_nil hseg_ne _
    have hM_close : G.Adj (M.getLast hM_ne) (M.head hM_ne) := by
      rw [List.getLast_append_of_ne_nil _ hC'_ne, List.head_append_of_ne_nil hseg_ne,
        List.getLast_eq_getElem, hseg_head]
      exact hadj
    have hM_len : M.length = (p - j) + C'.length := by
      simp only [M, seg, List.length_append, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : p ≤ P.length)]
    have hM_cyc : IsCyclicWalkList G M := ⟨by omega, hM_nd, hM_chain, fun _ ↦ hM_close⟩
    have hM_U : ∀ x ∈ M, x ∉ extTerminalSet G P := by
      intro x hx
      rcases List.mem_append.mp hx with hx_seg | hx_C'
      · have hx_take : x ∈ P.take p := List.mem_of_mem_drop hx_seg
        have hdisj := disjoint_extTerminalSet_frontStar hP hP2 hv_ext
          (Or.inl ⟨hvL, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩)
        intro hx_ext
        apply Finset.disjoint_left.mp hdisj hx_ext
        rw [frontStarList_eq_append hP hP2 hv_ext
          (Or.inl ⟨hvL, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩),
          List.toFinset_append, Finset.mem_union]
        exact Or.inl (List.mem_toFinset.mpr hx_take)
      · exact hC'_U x hx_C'
    obtain ⟨t, htC, htS, htw⟩ := hC_hit
    have hM_hit : ∃ t ∈ M, t ∈ S ∧ t ≠ w :=
      ⟨t, List.mem_append_right _ ((hC'_mem t).mpr htC), htS, htw⟩
    have hM_le_C := hC_max M hM_cyc hM_U hM_hit
    omega
  have hadj_v'w : G.Adj v' w := by
    rw [← hC'_0]
    have hclose := hC'.2.2.2 hC'_ne
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at hclose
    exact hclose
  have hcw_v' : vertexCycleWeight G v' = c := by
    apply le_antisymm
    · by_contra hgt_c
      have hv'_ext_P' : v' ∈ extTerminalSet G P' := Finset.mem_union_left _ hv'L_P'
      obtain ⟨_, hv'_le_P'⟩ :=
        vertexCycleWeight_bounds_of_mem_extTerminalSet hP'_long (by omega) hv'_ext_P'
      have hpiv_lt_p : pivotIndex G P' v' < p := by
        simp only [pivotIndex_def, hlen_P']; dsimp only [p]; rw [pivotIndex_def]; omega
      have hcond'_v' := (eq_conditions_of_cycleBound_eq heq hP'_long (by omega)).1 v' hv'_ext_P'
      have hadj_piv := adj_pivotVertex_of_no_hole hP'_long (by omega) hv'_ext_P'
        (Or.inl ⟨hv'L_P', Relation.ReflTransGen.refl,
          hv'_last_P' ▸ List.getLast?_eq_some_getLast hP'_ne⟩)
        hcond'_v'.1 hcond'_v'.2
      simp only [pivotVertex_def, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [pivotIndex_def, hlen_P']; omega :
          pivotIndex G P' v' < P'.length), Option.getD_some] at hadj_piv
      have hP'_piv : P'[pivotIndex G P' v']'(by simp only [pivotIndex_def, hlen_P']; omega) =
          P[pivotIndex G P' v']'(by omega) := by
        simp only [P']
        rw [List.getElem_append_left (by simp only [List.length_take,
          Nat.min_eq_left (by omega : p ≤ P.length)]; omega), List.getElem_take]
      rw [hP'_piv] at hadj_piv
      exact hv'_no_front (pivotIndex G P' v') hpiv_lt_p hadj_piv
    · have h1 : C'.length ≤ vertexCycleWeight G v' := hC'.le_vertexCycleWeight (List.getElem_mem _)
      have h2 : c ≤ C'.length := by rw [hC'_len]; exact hc_le_C
      exact h2.trans h1
  have hpiv_idx_P' : pivotIndex G P' v' = p := by
    simp only [pivotIndex_def, hlen_P', hcw_v']
    change P.length - vertexCycleWeight G v = P.length - vertexCycleWeight G v
    rfl
  have hP'_idx : ∀ (k : ℕ) (hk : k < C'.length), P'[p + k]'(by omega) = C'[k]'hk := by
    intro k hk
    have hp_le : p ≤ P.length := by dsimp only [p]; rw [pivotIndex_def]; omega
    have htake_len : (P.take p).length = p := List.length_take_of_le hp_le
    have hlen_app : (P.take p ++ C').length = P.length := hlen_P'
    have h1 : (P.take p ++ C')[p + k]'(by omega) =
        C'[p + k - (P.take p).length]'(by rw [htake_len]; omega) :=
      List.getElem_append_right (by rw [htake_len]; omega)
    exact h1.trans (getElem_congr (by omega) hk (by omega))
  have hL'_2 : 2 ≤ (terminalSet G P').card := by
    have hadj_v'p : G.Adj (P'[P'.length - 1]'(by omega)) (P'[p]'(by omega)) := by
      have h0 := hP'_idx 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [← List.getLast_eq_getElem hP'_ne, hv'_last_P', h0, hC'_0]
      exact hadj_v'w
    have hsucc := getElem_succ_mem_terminalSet_of_adj hP'_long Relation.ReflTransGen.refl
      (m := p) (by omega) hadj_v'p
    have hne_v' : P'[p + 1]'(by omega) ≠ v' := by
      rw [hP'_idx 1 (by omega)]
      intro h
      have hidx := (List.nodup_iff_injective_getElem.mp hC'.2.1)
        (a₁ := ⟨1, by omega⟩) (a₂ := ⟨C'.length - 1, by omega⟩) (by simpa [v'] using h)
      have hfin := Fin.mk.inj hidx
      omega
    exact Finset.one_lt_card.mpr ⟨P'[p + 1]'(by omega), hsucc, v', hv'L_P', hne_v'⟩
  have hS'_sub : extNeighbors G P' (P'.getLast hP'_ne) ⊆ S := by
    rw [hv'_last_P']
    intro z hz
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP'_long (by omega)
      (Finset.mem_union_left _ hv'L_P'), Finset.mem_sdiff, mem_neighborFinset] at hz
    have hzv' : G.Adj v' z := hz.1
    have hz_P' : z ∈ P' := hP'_long.mem_of_adj_getLast (hv'_last_P'.symm ▸ hzv')
    have hz_C' : z ∈ C' := by
      rcases List.mem_append.mp hz_P' with hz_take | hz_C'
      · obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hz_take
        simp only [List.length_take, Nat.min_eq_left (by omega : p ≤ P.length)] at hj_lt
        simp only [List.getElem_take] at hj_eq
        exact absurd (hj_eq ▸ hzv') (hv'_no_front j hj_lt)
      · exact hz_C'
    obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hz_C'
    rcases Nat.even_or_odd k with hk_ev | hk_od
    · exact (hC'_alt k hk_lt).1 hk_ev
    · exfalso
      have hk_not_S : C'[k]'hk_lt ∉ S := (hC'_alt k hk_lt).2 hk_od
      exact hC'_odd_not_P k hk_lt hk_od
        (by
          exfalso
          have hp_P' : P'[p]'(by omega) = w := by
            have h0 := hP'_idx 0 (by omega)
            simp only [Nat.add_zero] at h0
            exact h0.trans hC'_0
          have hpiv_v' : pivotVertex G P' v' P' = w := by
            simp only [pivotVertex_def, hpiv_idx_P', List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : p < P'.length), Option.getD_some]
            exact hp_P'
          by_cases hS'_1 : (extNeighbors G P' v').card = 1
          · have hcl := clique_structure_of_card_extNeighbors_eq_one heq hP'_long (by omega) hL'_2
              (by rwa [hv'_last_P'])
            rw [hv'_last_P', hpiv_v'] at hcl
            have hz_eq_w : C'[k]'hk_lt = w := by
              have hz_mem_S' : C'[k]'hk_lt ∈ extNeighbors G P' v' := by
                rw [← sdiff_extTerminalSet_eq_extNeighbors hP'_long (by omega)
                  (Finset.mem_union_left _ hv'L_P'), Finset.mem_sdiff, mem_neighborFinset]
                exact hz
              have hw_mem := pivotVertex_mem_extNeighbors heq hP'_long (by omega)
                (Finset.mem_union_left _ hv'L_P')
                (Or.inl ⟨hv'L_P', Relation.ReflTransGen.refl,
                  hv'_last_P' ▸ List.getLast?_eq_some_getLast hP'_ne⟩)
              rw [hpiv_v'] at hw_mem
              exact Finset.card_le_one.mp (le_of_eq hS'_1) (C'[k]'hk_lt) hz_mem_S' w hw_mem
            rw [hz_eq_w] at hk_not_S
            exact hk_not_S hw_S
          · have hS'_gt : 1 < (extNeighbors G P' v').card := by
              have hpos := Finset.card_pos.mpr
                ⟨_, pivotVertex_mem_extNeighbors heq hP'_long (by rw [hlen_P']; omega)
                  (Finset.mem_union_left _ hv'L_P')
                  (Or.inl ⟨hv'L_P', Relation.ReflTransGen.refl,
                    hv'_last_P' ▸ List.getLast?_eq_some_getLast hP'_ne⟩)⟩
              omega
            have halt' := alternating_structure_of_mem_terminalSet heq hP'_long
              (by rw [hlen_P']; omega) hv'L_P' Relation.ReflTransGen.refl
              (hv'_last_P' ▸ List.getLast?_eq_some_getLast hP'_ne) hS'_gt
            have hk_L' : C'[k]'hk_lt ∈ terminalSet G P' := by
              have h1 := halt'.2.2.2.1 k (by omega) hk_od
              rw [← hP'_idx k hk_lt]
              convert h1 using 2
              exact congrArg (· + k) hpiv_idx_P'.symm
            exact hz.2 (Finset.mem_union_left _ hk_L'))
  have hv_not_P' : v ∉ P' := by
    simp only [P', List.mem_append, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ hC'_U v h hv_ext⟩
    obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem h
    simp only [List.length_take, Nat.min_eq_left (by omega : p ≤ P.length)] at hia_lt
    simp only [List.getElem_take] at hia_eq
    have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
      (a₁ := ⟨ia, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩)
      (by dsimp only; rw [hia_eq, ← List.getLast_eq_getElem hP.1.1])
    have hfin := Fin.mk.inj hidx
    omega
  exact contradiction_of_rerouted_alternating_path heq hP hP2 hS_gt hP'_long hlen_P' hL'_2
    (by rwa [hv'_last_P']) hS'_sub
    (by rw [hP'_idx 1 (by omega)]; exact hC'_odd_not_P 1 (by omega) ⟨0, rfl⟩)
    (by rw [hP'_idx 1 (by omega)]; exact hC'_U _ (List.getElem_mem _))
    (by rw [hP'_idx 2 (by omega)]; exact (hC'_alt 2 (by omega)).1 ⟨1, rfl⟩)
    hvL hv_not_P'

/-- If `|S| > 1` in a graph attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)` and every
pair of consecutive vertices on a longest cycle `C` in `G₁ = G \ L*(G, P, u)` intersecting
`S \ {w}` contains at least one vertex from `S`, we obtain a contradiction. -/
theorem not_one_lt_card_extNeighbors_case_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {C : List V} (hC : IsCyclicWalkList G C)
    (hc_le_C : vertexCycleWeight G (P.getLast hP.1.1) ≤ C.length)
    (hC_U : ∀ x ∈ C, x ∉ extTerminalSet G P)
    (hC_hit : ∃ t ∈ C, t ∈ extNeighbors G P (P.getLast hP.1.1) ∧
      t ≠ pivotVertex G P (P.getLast hP.1.1) P)
    (hC_max : ∀ C' : List V, IsCyclicWalkList G C' → (∀ x ∈ C', x ∉ extTerminalSet G P) →
      (∃ t ∈ C', t ∈ extNeighbors G P (P.getLast hP.1.1) ∧
        t ≠ pivotVertex G P (P.getLast hP.1.1) P) →
      C'.length ≤ C.length)
    (h_no_consec : ∀ (i : ℕ) (hi : i < C.length),
      C[i]'hi ∈ extNeighbors G P (P.getLast hP.1.1) ∨
        C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈ extNeighbors G P (P.getLast hP.1.1)) :
    False := by
  by_cases h_pm1 : ∃ (hp : 1 ≤ pivotIndex G P (P.getLast hP.1.1)),
      P[pivotIndex G P (P.getLast hP.1.1) - 1]'(by
        simp only [pivotIndex_def]
        have := hP.1.1; have := List.length_pos_of_ne_nil this; omega) ∈ C
  · obtain ⟨hp_pos, hpm1_C⟩ := h_pm1
    exact not_one_lt_card_extNeighbors_case_two_sub1 heq hP hP2 hS_gt hC hc_le_C hC_U
      h_no_consec hp_pos hpm1_C
  · exact not_one_lt_card_extNeighbors_case_two_sub2 heq hP hP2 hS_gt hC hc_le_C hC_U
      hC_hit hC_max h_no_consec h_pm1

/-- In any graph attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)` with `2 ≤ P.length`,
`|S| > 1` is impossible (so `|S| = 1`, placing the graph in the clique case). -/
theorem not_one_lt_card_extNeighbors_of_cycleBound_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length) :
    ¬ (1 < (extNeighbors G P (P.getLast hP.1.1)).card) := by
  intro hS_gt
  obtain ⟨C, hC, hc_le_C, hC_U, hC_hit, hC_max⟩ :=
    exists_max_cyclicWalkList_in_complement heq hP hP2 hS_gt
  by_cases h_consec : ∃ (i : ℕ) (hi : i < C.length),
      C[i]'hi ∉ extNeighbors G P (P.getLast hP.1.1) ∧
        C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∉ extNeighbors G P (P.getLast hP.1.1)
  · exact not_one_lt_card_extNeighbors_case_one heq hP hP2 hS_gt hC hc_le_C hC_U hC_hit h_consec
  · push Not at h_consec
    have h_no_consec : ∀ (i : ℕ) (hi : i < C.length),
        C[i]'hi ∈ extNeighbors G P (P.getLast hP.1.1) ∨
          C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
            extNeighbors G P (P.getLast hP.1.1) := by
      intro i hi
      by_cases hiS : C[i]'hi ∈ extNeighbors G P (P.getLast hP.1.1)
      · exact Or.inl hiS
      · exact Or.inr (h_consec i hi hiS)
    exact not_one_lt_card_extNeighbors_case_two heq hP hP2 hS_gt hC hc_le_C hC_U hC_hit hC_max
      h_no_consec

end AlternatingCaseTwo

end

end Papers.arxiv_2504_01501
