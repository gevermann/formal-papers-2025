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

public import Papers.arxiv_2504_01501.CycleNoAltHelpers

/-!
# Ruling Out the Alternating Structure: Case 1 (Section 2.2.4)

This module formalizes Case 1 of Section 2.2.4 of Adak and Chandran (`arXiv:2504.01501`):
if `|S| > 1` in an extremal graph for Theorem 2.2 and a longest cycle `C` in
`G₁ = G \ L*(G, P, u)` intersecting `S \ {w}` contains two consecutive vertices outside `S`,
then rerouting `P_v` through `C` produces a cycle containing `v` of length at least `c(v) + 1`,
a contradiction (`not_one_lt_card_extNeighbors_case_one`).
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section AlternatingCaseOne

variable {V : Type*}

/-- Index-equality congruence for `List.getElem` without dependent `rw` motive issues. -/
private lemma getElem_congr {L : List V} {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hij : i = j) : L[i]'hi = L[j]'hj := by
  subst hij; rfl

/-- Transfer `L[i] ∈ S` across `i = j`. -/
private lemma mem_of_getElem_congr {L : List V} {S : Finset V} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i = j) (h : L[i]'hi ∈ S) :
    L[j]'hj ∈ S := by
  subst hij; exact h

/-- Transfer `L[i] ∉ S` across `i = j`. -/
private lemma notMem_of_getElem_congr {L : List V} {S : Finset V} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i = j) (h : L[i]'hi ∉ S) :
    L[j]'hj ∉ S := by
  subst hij; exact h

/-- Helper: indexing `(C.drop k ++ C.take k)[i]` for `i < C.length` and `k < C.length`. -/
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

/-- Helper: if `C` is a cyclic walk list containing a vertex in `S \ {w}` and two consecutive
vertices outside `S`, then rotating (and if needed reversing) `C` yields a cyclic walk list `C'`
with the same vertex set and length such that `C'[0] ∈ S \ {w}` and `C'[1], C'[2] ∉ S`. -/
private theorem exists_rotated_consecutive_non_extNeighbors
    {G : SimpleGraph V} {C : List V} (hC : IsCyclicWalkList G C) (hC4 : 4 ≤ C.length)
    {S : Finset V} {w : V}
    (h_hit : ∃ t ∈ C, t ∈ S ∧ t ≠ w)
    (h_consec : ∃ (i : ℕ) (hi : i < C.length),
      C[i]'hi ∉ S ∧ C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∉ S) :
    ∃ C' : List V, IsCyclicWalkList G C' ∧ C'.length = C.length ∧
      (∀ x, x ∈ C' ↔ x ∈ C) ∧
      ∃ (h3 : 3 ≤ C'.length),
        (C'[0]'(by omega) ∈ S ∧ C'[0]'(by omega) ≠ w) ∧
          C'[1]'(by omega) ∉ S ∧ C'[2]'(by omega) ∉ S := by
  classical
  obtain ⟨t₀, ht₀C, ht₀S, ht₀_ne_w⟩ := h_hit
  obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.getElem_of_mem ht₀C
  let C₀ := C.drop k₀ ++ C.take k₀
  have hC₀_cyc : IsCyclicWalkList G C₀ := isCyclicWalkList_rotate hC hk₀_lt
  have hC₀_len : C₀.length = C.length := by
    simp only [C₀, List.length_append, List.length_drop, List.length_take]; omega
  have hC₀_mem : ∀ x, x ∈ C₀ ↔ x ∈ C := fun x ↦ by
    simp only [C₀, List.mem_append]
    exact ⟨fun h ↦ h.elim List.mem_of_mem_drop List.mem_of_mem_take, fun h ↦ by
      rw [← List.take_append_drop k₀ C, List.mem_append] at h
      exact h.symm⟩
  have hC₀_0 : C₀[0]'(by omega) = t₀ := by
    rw [getElem_rotate hk₀_lt (by omega)]
    exact (getElem_congr _ hk₀_lt (by rw [Nat.add_zero, Nat.mod_eq_of_lt hk₀_lt])).trans hk₀_eq
  obtain ⟨i₀, hi₀_lt, hi₀_not, hi₀1_not⟩ := h_consec
  let j₀ := (i₀ + (C.length - k₀)) % C.length
  have hj₀_lt : j₀ < C₀.length := by rw [hC₀_len]; exact Nat.mod_lt _ (by omega)
  have hj₀_not : C₀[j₀]'hj₀_lt ∉ S := by
    rw [getElem_rotate hk₀_lt (by omega)]
    have hmod : (k₀ + j₀) % C.length = i₀ := by
      dsimp only [j₀]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : k₀ + (i₀ + (C.length - k₀)) = i₀ + C.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀_lt]
    exact notMem_of_getElem_congr hi₀_lt _ hmod.symm hi₀_not
  have hj₀1_not : C₀[(j₀ + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) ∉ S := by
    rw [getElem_rotate hk₀_lt (by rw [hC₀_len]; exact Nat.mod_lt _ (by omega))]
    have hmod : (k₀ + (j₀ + 1) % C₀.length) % C.length = (i₀ + 1) % C.length := by
      rw [hC₀_len]
      dsimp only [j₀]
      calc (k₀ + ((i₀ + (C.length - k₀)) % C.length + 1) % C.length) % C.length
          = (k₀ + (i₀ + (C.length - k₀)) + 1) % C.length := by
            simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        _ = (i₀ + 1) % C.length := by
            have h1 : k₀ + (i₀ + (C.length - k₀)) + 1 = (i₀ + 1) + C.length := by omega
            rw [h1, Nat.add_mod_right]
    exact notMem_of_getElem_congr (Nat.mod_lt _ (by omega)) _ hmod.symm hi₀1_not
  let P_run : ℕ → Prop := fun m ↦ ∃ (hm : m < C₀.length),
    C₀[m]'hm ∉ S ∧ C₀[(m + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) ∉ S
  have hex_run : ∃ m, P_run m := ⟨j₀, hj₀_lt, hj₀_not, hj₀1_not⟩
  let m := Nat.find hex_run
  obtain ⟨hm_lt, hm_not, hm1_not⟩ := Nat.find_spec hex_run
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    exact notMem_of_getElem_congr hm_lt (by omega) hm0 hm_not (hC₀_0 ▸ ht₀S)
  have hm_prev_S : C₀[m - 1]'(by omega) ∈ S := by
    by_contra hprev_not
    have hmin := Nat.find_min hex_run (m := m - 1) (by omega)
    apply hmin
    refine ⟨by omega, hprev_not, ?_⟩
    have h1 : (m - 1 + 1) % C₀.length = m := by
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_eq_of_lt hm_lt]
    exact notMem_of_getElem_congr hm_lt _ h1.symm hm_not
  by_cases hprev_ne_w : C₀[m - 1]'(by omega) ≠ w
  · refine ⟨C₀.drop (m - 1) ++ C₀.take (m - 1), isCyclicWalkList_rotate hC₀_cyc (by omega),
      by simp only [List.length_append, List.length_drop, List.length_take]; omega,
      fun x ↦ ?_, by simp only [List.length_append, List.length_drop, List.length_take]; omega,
      ?_, ?_, ?_⟩
    · simp only [List.mem_append, ← hC₀_mem]
      exact ⟨fun h ↦ h.elim List.mem_of_mem_drop List.mem_of_mem_take, fun h ↦ by
        rw [← List.take_append_drop (m - 1) C₀, List.mem_append] at h
        exact h.symm⟩
    · rw [getElem_rotate (by omega) (by omega)]
      have h0 : (m - 1 + 0) % C₀.length = m - 1 := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      exact ⟨mem_of_getElem_congr (by omega) _ h0.symm hm_prev_S,
        fun heq_w ↦ hprev_ne_w ((getElem_congr (by omega : (m - 1 + 0) % C₀.length < C₀.length)
          (by omega : m - 1 < C₀.length) h0).symm.trans heq_w)⟩
    · rw [getElem_rotate (by omega) (by omega)]
      have h1 : (m - 1 + 1) % C₀.length = m := by
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_eq_of_lt hm_lt]
      exact notMem_of_getElem_congr hm_lt _ h1.symm hm_not
    · rw [getElem_rotate (by omega) (by omega)]
      have h1 : (m - 1 + 2) % C₀.length = (m + 1) % C₀.length := by congr 1; omega
      exact notMem_of_getElem_congr (Nat.mod_lt _ (by omega)) _ h1.symm hm1_not
  · push Not at hprev_ne_w
    let P_end : ℕ → Prop := fun d ↦
      d ≤ C₀.length - (m + 1) ∧ C₀[(m + 1 + d) % C₀.length]'(Nat.mod_lt _ (by omega)) ∈ S
    have hex_end : ∃ d, P_end d := by
      refine ⟨C₀.length - (m + 1), le_rfl, ?_⟩
      have h1 : (m + 1 + (C₀.length - (m + 1))) % C₀.length = 0 := by
        have : m + 1 + (C₀.length - (m + 1)) = C₀.length := by omega
        rw [this, Nat.mod_self]
      exact mem_of_getElem_congr (by omega) _ h1.symm (hC₀_0 ▸ ht₀S)
    let d := Nat.find hex_end
    obtain ⟨hd_le, hd_S⟩ := Nat.find_spec hex_end
    let r := (m + 1 + d) % C₀.length
    have hr_lt : r < C₀.length := Nat.mod_lt _ (by omega)
    have hr_S : C₀[r]'hr_lt ∈ S := hd_S
    have hr_ne_w : C₀[r]'hr_lt ≠ w := by
      intro hr_eq_w
      have hidx := (List.nodup_iff_injective_getElem.mp hC₀_cyc.2.1)
        (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨r, hr_lt⟩) (by simpa [hprev_ne_w] using hr_eq_w.symm)
      have hfin := Fin.mk.inj hidx
      by_cases hd_eq : d = C₀.length - (m + 1)
      · have hr0 : r = 0 := by
          dsimp only [r]
          have : m + 1 + d = C₀.length := by omega
          rw [this, Nat.mod_self]
        have hm1 : m = 1 := by omega
        have h0_eq_w : C₀[0]'(by omega) = w :=
          (getElem_congr (by omega) (by omega) (by omega : 0 = m - 1)).trans hprev_ne_w
        exact ht₀_ne_w (hC₀_0.symm.trans h0_eq_w)
      · have hr_eq : r = m + 1 + d := Nat.mod_eq_of_lt (by omega)
        omega
    let C₁ := C₀.reverse
    have hC₁_cyc : IsCyclicWalkList G C₁ := isCyclicWalkList_reverse hC₀_cyc
    have hC₁_len : C₁.length = C₀.length := List.length_reverse
    let k₁ := C₀.length - 1 - r
    have hk₁_lt : k₁ < C₁.length := by omega
    refine ⟨C₁.drop k₁ ++ C₁.take k₁, isCyclicWalkList_rotate hC₁_cyc hk₁_lt,
      by simp only [List.length_append, List.length_drop, List.length_take]; omega,
      fun x ↦ ?_, by simp only [List.length_append, List.length_drop, List.length_take]; omega,
      ?_, ?_, ?_⟩
    · simp only [List.mem_append, ← hC₀_mem]
      refine ⟨fun h ↦ List.mem_reverse.mp (h.elim List.mem_of_mem_drop List.mem_of_mem_take),
        fun h ↦ ?_⟩
      have hrev : x ∈ C₁ := List.mem_reverse.mpr h
      rw [← List.take_append_drop k₁ C₁, List.mem_append] at hrev
      exact hrev.symm
    · rw [getElem_rotate hk₁_lt (by omega)]
      simp only [C₁, List.getElem_reverse]
      have h1 : C₀.length - 1 - (k₁ + 0) % C₁.length = r := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt hk₁_lt]; omega
      exact ⟨mem_of_getElem_congr hr_lt _ h1.symm hr_S,
        fun heq_w ↦ hr_ne_w ((getElem_congr
          (by omega : C₀.length - 1 - (k₁ + 0) % C₁.length < C₀.length)
          hr_lt h1).symm.trans heq_w)⟩
    · rw [getElem_rotate hk₁_lt (by omega)]
      simp only [C₁, List.getElem_reverse]
      have hmod : C₀.length - 1 - (k₁ + 1) % C₁.length = (m + d) % C₀.length := by
        rw [hC₁_len]
        by_cases hd_eq : d = C₀.length - (m + 1)
        · have hr0 : r = 0 := by
            dsimp only [r]
            have : m + 1 + d = C₀.length := by omega
            rw [this, Nat.mod_self]
          have hk₁_eq : k₁ = C₀.length - 1 := by omega
          have hmd : (m + d) % C₀.length = C₀.length - 1 := by
            have : m + d = C₀.length - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hk₁_eq, hmd]
          have : C₀.length - 1 + 1 = C₀.length := by omega
          rw [this, Nat.mod_self, Nat.sub_zero]
        · have hr_eq : r = m + 1 + d := Nat.mod_eq_of_lt (by omega)
          have hmd : (m + d) % C₀.length = m + d := Nat.mod_eq_of_lt (by omega)
          rw [hmd]
          have hlt1 : k₁ + 1 < C₀.length := by omega
          rw [Nat.mod_eq_of_lt hlt1]
          omega
      rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
      · have hmod0 : C₀.length - 1 - (k₁ + 1) % C₁.length = m := by
          rw [hmod, hd0, Nat.add_zero, Nat.mod_eq_of_lt hm_lt]
        exact notMem_of_getElem_congr hm_lt _ hmod0.symm hm_not
      · have hmin := Nat.find_min hex_end (m := d - 1) (by omega)
        intro h_in_S
        apply hmin
        refine ⟨by omega, ?_⟩
        have h1 : (m + 1 + (d - 1)) % C₀.length = C₀.length - 1 - (k₁ + 1) % C₁.length := by
          rw [hmod]; congr 1; omega
        exact mem_of_getElem_congr _ _ h1.symm h_in_S
    · rw [getElem_rotate hk₁_lt (by omega)]
      simp only [C₁, List.getElem_reverse]
      have hmod : C₀.length - 1 - (k₁ + 2) % C₁.length = (m + d - 1) % C₀.length := by
        rw [hC₁_len]
        by_cases hd_eq : d = C₀.length - (m + 1)
        · have hr0 : r = 0 := by
            dsimp only [r]
            have : m + 1 + d = C₀.length := by omega
            rw [this, Nat.mod_self]
          have hk₁_eq : k₁ = C₀.length - 1 := by omega
          have hmd1 : (m + d - 1) % C₀.length = C₀.length - 2 := by
            have : m + d - 1 = C₀.length - 2 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hk₁_eq, hmd1]
          have : C₀.length - 1 + 2 = 1 + C₀.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hr_eq : r = m + 1 + d := Nat.mod_eq_of_lt (by omega)
          have hmd1 : (m + d - 1) % C₀.length = m + d - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmd1]
          have hlt2 : k₁ + 2 < C₀.length := by omega
          rw [Nat.mod_eq_of_lt hlt2]
          omega
      rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
      · exfalso
        have h1 : (m + 1 + d) % C₀.length = (m + 1) % C₀.length := by congr 1; omega
        exact hm1_not (mem_of_getElem_congr _ _ h1 hd_S)
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd2
        · have hmod1 : C₀.length - 1 - (k₁ + 2) % C₁.length = m := by
            rw [hmod]
            have : m + d - 1 = m := by omega
            rw [this, Nat.mod_eq_of_lt hm_lt]
          exact notMem_of_getElem_congr hm_lt _ hmod1.symm hm_not
        · have hmin := Nat.find_min hex_end (m := d - 2) (by omega)
          intro h_in_S
          apply hmin
          refine ⟨by omega, ?_⟩
          have h1 : (m + 1 + (d - 2)) % C₀.length = C₀.length - 1 - (k₁ + 2) % C₁.length := by
            rw [hmod]; congr 1; omega
          exact mem_of_getElem_congr _ _ h1.symm h_in_S

/-- If `|S| > 1` in a graph attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)` and a
longest cycle `C` in `G₁ = G \ L*(G, P, u)` intersecting `S \ {w}` has two consecutive vertices
outside `S`, we obtain a contradiction by constructing a longer cycle through `v`. -/
theorem not_one_lt_card_extNeighbors_case_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {C : List V} (hC : IsCyclicWalkList G C)
    (hc_le_C : vertexCycleWeight G (P.getLast hP.1.1) ≤ C.length)
    (hC_U : ∀ x ∈ C, x ∉ extTerminalSet G P)
    (hC_hit : ∃ t ∈ C, t ∈ extNeighbors G P (P.getLast hP.1.1) ∧
      t ≠ pivotVertex G P (P.getLast hP.1.1) P)
    (h_consec : ∃ (i : ℕ) (hi : i < C.length),
      C[i]'hi ∉ extNeighbors G P (P.getLast hP.1.1) ∧
        C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∉ extNeighbors G P (P.getLast hP.1.1)) :
    False := by
  set v := P.getLast hP.1.1
  have hvL : v ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_left _ hvL
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv_ext
  have halt := alternating_structure_of_mem_terminalSet heq hP hP2 hvL
    Relation.ReflTransGen.refl (List.getLast?_eq_some_getLast hP.1.1) hS_gt
  set p := pivotIndex G P v
  set c := vertexCycleWeight G v
  set S := extNeighbors G P v
  set w := pivotVertex G P v P
  have hpc : p + c = P.length := by simp only [p, pivotIndex_def]; omega
  have hC4 : 4 ≤ C.length := by omega
  obtain ⟨C', hC', hC'_len, hC'_mem, hC'_3, ⟨htS, ht_ne_w⟩, hp₁_not_S, hp₂_not_S⟩ :=
    exists_rotated_consecutive_non_extNeighbors hC hC4 hC_hit h_consec
  set t := C'[0]'(by omega)
  set p₁ := C'[1]'(by omega)
  set p₂ := C'[2]'(by omega)
  have hC'_U : ∀ x ∈ C', x ∉ extTerminalSet G P := fun x hx ↦ hC_U x ((hC'_mem x).mp hx)
  have hp₁_not_ext : p₁ ∉ extTerminalSet G P := hC'_U p₁ (List.getElem_mem _)
  have hp₂_not_ext : p₂ ∉ extTerminalSet G P := hC'_U p₂ (List.getElem_mem _)
  have hadj_t_p₁ : G.Adj t p₁ := List.isChain_iff_getElem.mp hC'.2.2.1 0 (by omega)
  have hadj_p₁_p₂ : G.Adj p₁ p₂ := List.isChain_iff_getElem.mp hC'.2.2.1 1 (by omega)
  have hp₁_ne_p₂ : p₁ ≠ p₂ := by
    intro h
    have hidx := (List.nodup_iff_injective_getElem.mp hC'.2.1)
      (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, by omega⟩) (by simpa [p₁, p₂] using h)
    have hfin := Fin.mk.inj hidx
    omega
  obtain ⟨d, hd_lt_P, hd2, hd_lt_c, hd_even, hd_eq⟩ :=
    exists_even_offset_of_mem_extNeighbors_erase_pivot heq hP hP2 hS_gt htS ht_ne_w
  change p + d < P.length at hd_lt_P
  change d < c at hd_lt_c
  dsimp only [p, c] at hpc ⊢
  have hpred2_S : P[p + d - 2]'(by omega) ∈ S := by
    have h1 := halt.2.2.1 (d - 2) (by omega)
      (by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩)
    convert h1 using 2; omega
  have hadj_v_pred2 : G.Adj (P[p + d - 2]'(by omega)) v := by
    dsimp only [S] at hpred2_S
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
      mem_neighborFinset] at hpred2_S
    exact hpred2_S.1.symm
  have hnot_in_drop_p : ∀ {z : V}, z ∉ extTerminalSet G P → z ∉ S → z ∉ P.drop p := by
    intro z hz_ext hzS hz_drop
    rw [List.mem_iff_getElem] at hz_drop
    obtain ⟨k, hk_lt, rfl⟩ := hz_drop
    simp only [List.length_drop] at hk_lt
    rw [List.getElem_drop] at hz_ext hzS
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · exact hzS (halt.2.2.1 k (by omega) hk_even)
    · exact hz_ext (Finset.mem_union_left _ (halt.2.2.2.1 k (by omega) hk_odd))
  by_cases hp₁_P : p₁ ∈ P
  · -- Subcase 1.2: `p₁ ∈ P`, so `p₁ = Pred_w(1) = P[p - 1]`
    have hp₁_not_drop : p₁ ∉ P.drop p := hnot_in_drop_p hp₁_not_ext hp₁_not_S
    obtain ⟨j₁, hj₁_lt, hj₁_eq⟩ := List.getElem_of_mem hp₁_P
    have hj₁_lt_p : j₁ < p := by
      by_contra hge
      apply hp₁_not_drop
      rw [← hj₁_eq, List.mem_iff_getElem]
      exact ⟨j₁ - p, by simp only [List.length_drop]; omega,
        by rw [List.getElem_drop]; congr 1; omega⟩
    have hj₁_eq_pm1 : j₁ + 1 = p := by
      by_contra hne
      have hadj_t_j₁ : G.Adj t (P[j₁]'hj₁_lt) := hj₁_eq.symm ▸ hadj_t_p₁
      have hlt_piv : j₁ + 1 < pivotIndex G P (P.getLast hP.1.1) := by
        have h1 : j₁ < pivotIndex G P (P.getLast hP.1.1) := hj₁_lt_p
        have h2 : j₁ + 1 ≠ pivotIndex G P (P.getLast hP.1.1) := hne
        omega
      exact no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot
        heq hP hP2 hS_gt htS ht_ne_w hlt_piv hadj_t_j₁
    have hp_pos : 1 ≤ p := by omega
    have hp_lt : p < P.length := by omega
    have hp₁_eq_pm1 : P[p - 1]'(by omega) = p₁ := by
      rw [← hj₁_eq]; congr 1; omega
    -- Claim 1: `C'` contains a vertex from `S \ {t}`
    have hex_S_after : ∃ (m : ℕ) (hm : m < C'.length), 1 ≤ m ∧ C'[m]'hm ∈ S := by
      by_contra hno_S
      push Not at hno_S
      let x := C'[C'.length - 1]'(by omega)
      let y := C'[C'.length - 2]'(by omega)
      have hx_not_S : x ∉ S := hno_S (C'.length - 1) (by omega) (by omega)
      have hy_not_S : y ∉ S := hno_S (C'.length - 2) (by omega) (by omega)
      have hx_not_ext : x ∉ extTerminalSet G P := hC'_U x (List.getElem_mem _)
      have hy_not_ext : y ∉ extTerminalSet G P := hC'_U y (List.getElem_mem _)
      have hadj_t_x : G.Adj t x := by
        have hclose := hC'.2.2.2 (List.ne_nil_of_length_pos (by omega))
        rw [List.getLast_eq_getElem, List.head_eq_getElem] at hclose
        exact hclose.symm
      have hadj_x_y : G.Adj x y := by
        have h1 := (List.isChain_iff_getElem.mp hC'.2.2.1 (C'.length - 2) (by omega)).symm
        convert h1 using 2; omega
      have hx_ne_y : x ≠ y := by
        intro h
        have hidx := (List.nodup_iff_injective_getElem.mp hC'.2.1)
          (a₁ := ⟨C'.length - 1, by omega⟩) (a₂ := ⟨C'.length - 2, by omega⟩)
          (by simpa [x, y] using h)
        have hfin := Fin.mk.inj hidx
        omega
      have hx_ne_p₁ : x ≠ p₁ := by
        intro h
        have hidx := (List.nodup_iff_injective_getElem.mp hC'.2.1)
          (a₁ := ⟨C'.length - 1, by omega⟩) (a₂ := ⟨1, by omega⟩) (by simpa [x, p₁] using h)
        have hfin := Fin.mk.inj hidx
        omega
      have hy_ne_p₁ : y ≠ p₁ := by
        intro h
        have hidx := (List.nodup_iff_injective_getElem.mp hC'.2.1)
          (a₁ := ⟨C'.length - 2, by omega⟩) (a₂ := ⟨1, by omega⟩) (by simpa [y, p₁] using h)
        have hfin := Fin.mk.inj hidx
        omega
      have hx_not_P : x ∉ P := by
        intro hxP
        obtain ⟨jx, hjx_lt, hjx_eq⟩ := List.getElem_of_mem hxP
        have hjx_lt_p : jx < p := by
          by_contra hge
          apply hnot_in_drop_p hx_not_ext hx_not_S
          rw [← hjx_eq, List.mem_iff_getElem]
          exact ⟨jx - p, by simp only [List.length_drop]; omega,
            by rw [List.getElem_drop]; congr 1; omega⟩
        have hjx_ne_pm1 : jx ≠ p - 1 := fun h ↦ hx_ne_p₁ (by rw [← hjx_eq, ← hp₁_eq_pm1]; congr 1)
        have hlt_piv : jx + 1 < pivotIndex G P (P.getLast hP.1.1) := by
          dsimp only [p, v] at hjx_lt_p hjx_ne_pm1; omega
        exact no_adj_front_before_pred_pivot_of_extNeighbors_erase_pivot
          heq hP hP2 hS_gt htS ht_ne_w hlt_piv (hjx_eq.symm ▸ hadj_t_x)
      have hy_P : y ∈ P := by
        by_contra hy_not_P
        exact no_two_branch_on_extNeighbors_erase_pivot
          heq hP hP2 hS_gt htS ht_ne_w hx_not_P hy_not_P hx_ne_y hadj_t_x hadj_x_y
      obtain ⟨jy, hjy_lt, hjy_eq⟩ := List.getElem_of_mem hy_P
      have hjy_lt_p : jy < p := by
        by_contra hge
        apply hnot_in_drop_p hy_not_ext hy_not_S
        rw [← hjy_eq, List.mem_iff_getElem]
        exact ⟨jy - p, by simp only [List.length_drop]; omega,
          by rw [List.getElem_drop]; congr 1; omega⟩
      have hjy_ne_pm1 : jy ≠ p - 1 := fun h ↦ hy_ne_p₁ (by rw [← hjy_eq, ← hp₁_eq_pm1]; congr 1)
      let seg1 := (P.take (p + d - 1)).drop jy
      let seg2 := (P.drop (p + d)).reverse
      let Q₁ := seg1 ++ seg2 ++ [x]
      have hseg1_ne : seg1 ≠ [] := List.ne_nil_of_length_pos (by
        simp only [seg1, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)]; omega)
      have hseg2_ne : seg2 ≠ [] := List.ne_nil_of_length_pos (by simp [seg2]; omega)
      have hseg12_ne : seg1 ++ seg2 ≠ [] := List.append_ne_nil_of_left_ne_nil hseg1_ne _
      have hchain_12 : (seg1 ++ seg2).IsChain G.Adj := by
        refine List.isChain_append.mpr ⟨(hP.1.2.2.take _).drop _, ?_, fun _ ha _ hb ↦ ?_⟩
        · rw [List.isChain_reverse]
          exact (hP.1.2.2.drop _).imp fun _ _ h ↦ h.symm
        · rw [Option.mem_def, List.getLast?_eq_some_getLast hseg1_ne, Option.some.injEq] at ha
          rw [Option.mem_def, List.head?_eq_some_head hseg2_ne, Option.some.injEq] at hb
          have hla : seg1.getLast hseg1_ne = P[p + d - 2]'(by omega) := by
            simp only [seg1, List.getLast_eq_getElem, List.length_drop, List.length_take,
              Nat.min_eq_left (by omega : p + d - 1 ≤ P.length), List.getElem_drop,
              List.getElem_take]
            congr 1; omega
          have hhb : seg2.head hseg2_ne = v := by
            simp only [seg2, List.head_reverse, List.getLast_drop, v]
          exact ha ▸ hb ▸ hla ▸ hhb ▸ hadj_v_pred2
      have hchain_Q₁ : Q₁.IsChain G.Adj := by
        refine List.isChain_append.mpr ⟨hchain_12, List.isChain_singleton _, fun _ ha _ hb ↦ ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast hseg12_ne, Option.some.injEq] at ha
        rw [Option.mem_def, List.head?_singleton, Option.some.injEq] at hb
        rw [← ha, ← hb, List.getLast_append_of_ne_nil _ hseg2_ne]
        have hlt : seg2.getLast hseg2_ne = t := by
          simp only [seg2, List.getLast_reverse, List.head_drop]; exact hd_eq
        rw [hlt]; exact hadj_t_x
      have hnd_12 : (seg1 ++ seg2).Nodup := by
        refine List.nodup_append.mpr ⟨(hP.1.2.1.sublist (List.take_sublist _ P)).sublist
            (List.drop_sublist _ _),
          List.nodup_reverse.mpr (hP.1.2.1.sublist (List.drop_sublist _ P)), fun a ha b hb hab ↦ ?_⟩
        subst hab
        rw [List.mem_reverse] at hb
        obtain ⟨ia, hia_lt, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hb
        simp only [seg1, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hia_lt
        simp only [List.length_drop] at hib_lt
        simp only [seg1, List.getElem_drop, List.getElem_take] at hib_eq
        have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
          (a₁ := ⟨jy + ia, by omega⟩) (a₂ := ⟨p + d + ib, by omega⟩) (by simpa using hib_eq.symm)
        have hfin := Fin.mk.inj hidx
        omega
      have hnd_Q₁ : Q₁.Nodup := by
        refine List.nodup_append.mpr ⟨hnd_12, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
        subst hab
        rw [List.mem_singleton] at hb
        subst hb
        have haP : x ∈ P := by
          rcases List.mem_append.mp ha with h1 | h2
          · exact List.mem_of_mem_take (List.mem_of_mem_drop h1)
          · exact List.mem_of_mem_drop (List.mem_reverse.mp h2)
        exact hx_not_P haP
      have hQ₁_ne : Q₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hseg12_ne _
      have hv_mem_Q₁ : v ∈ Q₁ := by
        apply List.mem_append_left
        apply List.mem_append_right
        have : seg2.head hseg2_ne = v := by
          simp only [seg2, List.head_reverse, List.getLast_drop, v]
        rw [← this]; exact List.head_mem hseg2_ne
      have hclose_Q₁ : G.Adj (Q₁.getLast hQ₁_ne) (Q₁.head hQ₁_ne) := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil hseg12_ne, List.head_append_of_ne_nil hseg1_ne]
        have hha : seg1.head hseg1_ne = y := by
          simp only [seg1, List.head_eq_getElem, List.getElem_drop, List.getElem_take,
            Nat.add_zero, hjy_eq]
        rw [hha]; exact hadj_x_y
      have hle := IsGraphPath.length_le_vertexCycleWeight_of_adj ⟨hQ₁_ne, hnd_Q₁, hchain_Q₁⟩
        (by simp only [Q₁, seg1, seg2, List.length_append, List.length_drop, List.length_take,
          List.length_reverse, List.length_singleton,
          Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)]; omega)
        hclose_Q₁ hv_mem_Q₁
      simp only [Q₁, seg1, seg2, List.length_append, List.length_drop, List.length_take,
        List.length_reverse, List.length_singleton,
        Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hle
      have hpc' : p + vertexCycleWeight G v = P.length := hpc
      omega
    let P_S : ℕ → Prop := fun r ↦ ∃ (hr : r < C'.length), 1 ≤ r ∧ C'[r]'hr ∈ S
    let r := Nat.find hex_S_after
    obtain ⟨hr_lt, hr1, hr_S⟩ := Nat.find_spec hex_S_after
    have hr3 : 3 ≤ r := by
      by_contra hlt3
      have hr12 : r = 1 ∨ r = 2 := by omega
      rcases hr12 with hr1_eq | hr2_eq
      · exact hp₁_not_S (mem_of_getElem_congr hr_lt (by omega) hr1_eq hr_S)
      · exact hp₂_not_S (mem_of_getElem_congr hr_lt (by omega) hr2_eq hr_S)
    have hmid_not_drop : ∀ (k : ℕ) (hk : k < r), 2 ≤ k → C'[k]'(by omega) ∉ P.drop p := by
      intro k hk hk2
      have hk_not_S : C'[k]'(by omega) ∉ S := fun h ↦
        Nat.find_min hex_S_after hk ⟨by omega, by omega, h⟩
      have hk_not_ext : C'[k]'(by omega) ∉ extTerminalSet G P :=
        hC'_U _ (List.getElem_mem _)
      exact hnot_in_drop_p hk_not_ext hk_not_S
    -- Claim 2: `C'[r] = w`
    have hr_eq_w : C'[r]'hr_lt = w := by
      by_contra hr_ne_w
      obtain ⟨dr, hdr_lt_P, hdr2, hdr_lt_c, hdr_even, hdr_eq⟩ :=
        exists_even_offset_of_mem_extNeighbors_erase_pivot heq hP hP2 hS_gt hr_S hr_ne_w
      change p + dr < P.length at hdr_lt_P
      change dr < c at hdr_lt_c
      have hpred2_r_S : P[p + dr - 2]'(by omega) ∈ S := by
        have h1 := halt.2.2.1 (dr - 2) (by omega)
          (by obtain ⟨m, hm⟩ := hdr_even; exact ⟨m - 1, by omega⟩)
        convert h1 using 2; omega
      have hadj_v_pred2r : G.Adj (P[p + dr - 2]'(by omega)) v := by
        dsimp only [S] at hpred2_r_S
        rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
          mem_neighborFinset] at hpred2_r_S
        exact hpred2_r_S.1.symm
      let segA := (C'.take (r + 1)).drop 1
      let segB := P.drop (p + dr + 1)
      let segC := ((P.take (p + dr - 1)).drop p).reverse
      let Q₂ := segA ++ segB ++ segC
      have hA_ne : segA ≠ [] := List.ne_nil_of_length_pos (by
        simp only [segA, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : r + 1 ≤ C'.length)]; omega)
      have hB_ne : segB ≠ [] := List.ne_nil_of_length_pos (by
        simp only [segB, List.length_drop]
        obtain ⟨mr, hmr⟩ := hdr_even; obtain ⟨mc, hmc⟩ := halt.1; omega)
      have hC_seg_ne : segC ≠ [] := List.ne_nil_of_length_pos (by
        simp only [segC, List.length_reverse, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : p + dr - 1 ≤ P.length)]; omega)
      have hAB_ne : segA ++ segB ≠ [] := List.append_ne_nil_of_left_ne_nil hA_ne _
      have hA_head : segA.head hA_ne = p₁ := by
        simp only [segA, List.head_eq_getElem, List.getElem_drop, List.getElem_take,
          Nat.add_zero, p₁]
      have hA_last : segA.getLast hA_ne = C'[r]'hr_lt := by
        simp only [segA, List.getLast_eq_getElem, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : r + 1 ≤ C'.length), List.getElem_drop, List.getElem_take]
        congr 1; omega
      have hB_head : segB.head hB_ne = P[p + dr + 1]'(by
        obtain ⟨mr, hmr⟩ := hdr_even; obtain ⟨mc, hmc⟩ := halt.1; omega) := by
        simp only [segB, List.head_drop]
      have hB_last : segB.getLast hB_ne = v := by
        simp only [segB, List.getLast_drop, v]
      have hC_seg_head : segC.head hC_seg_ne = P[p + dr - 2]'(by omega) := by
        simp only [segC, List.head_reverse, List.getLast_eq_getElem, List.length_drop,
          List.length_take, Nat.min_eq_left (by omega : p + dr - 1 ≤ P.length),
          List.getElem_drop, List.getElem_take]
        congr 1; omega
      have hC_seg_last : segC.getLast hC_seg_ne = P[p]'(by omega) := by
        simp only [segC, List.getLast_reverse, List.head_eq_getElem, List.getElem_drop,
          List.getElem_take, Nat.add_zero]
      have hchain_AB : (segA ++ segB).IsChain G.Adj := by
        refine List.isChain_append.mpr ⟨(hC'.2.2.1.take _).drop _, hP.1.2.2.drop _,
          fun _ ha _ hb ↦ ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast hA_ne, Option.some.injEq] at ha
        rw [Option.mem_def, List.head?_eq_some_head hB_ne, Option.some.injEq] at hb
        rw [← ha, ← hb, hA_last, hB_head, ← hdr_eq]
        exact List.isChain_iff_getElem.mp hP.1.2.2 (p + dr) (by
          obtain ⟨mr, hmr⟩ := hdr_even; obtain ⟨mc, hmc⟩ := halt.1; omega)
      have hchain_Q₂ : Q₂.IsChain G.Adj := by
        refine List.isChain_append.mpr ⟨hchain_AB, ?_, fun _ ha _ hb ↦ ?_⟩
        · rw [List.isChain_reverse]
          exact ((hP.1.2.2.take _).drop _).imp fun _ _ h ↦ h.symm
        · rw [Option.mem_def, List.getLast?_eq_some_getLast hAB_ne, Option.some.injEq] at ha
          rw [Option.mem_def, List.head?_eq_some_head hC_seg_ne, Option.some.injEq] at hb
          rw [← ha, ← hb, List.getLast_append_of_ne_nil _ hB_ne, hB_last, hC_seg_head]
          exact hadj_v_pred2r.symm
      have hnd_AB : (segA ++ segB).Nodup := by
        refine List.nodup_append.mpr ⟨((hC'.2.1.sublist (List.take_sublist _ C')).sublist
            (List.drop_sublist _ _)),
          hP.1.2.1.sublist (List.drop_sublist _ P), fun a ha b hb hab ↦ ?_⟩
        subst hab
        obtain ⟨ia, hia_lt, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hb
        simp only [segA, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : r + 1 ≤ C'.length)] at hia_lt
        simp only [segB, List.length_drop] at hib_lt
        have hib_P : p + dr + 1 + ib < P.length := by omega
        simp only [segA, segB, List.getElem_drop, List.getElem_take] at hib_eq
        have hmem_drop_p : P[p + dr + 1 + ib]'hib_P ∈ P.drop p := by
          rw [List.mem_iff_getElem]
          refine ⟨dr + 1 + ib, by simp only [List.length_drop]; omega, ?_⟩
          rw [List.getElem_drop]
          have hib_P' : p + (dr + 1 + ib) < P.length := by
            have h1 : p + (dr + 1 + ib) = p + dr + 1 + ib := by ac_rfl
            exact h1 ▸ hib_P
          exact getElem_congr hib_P' hib_P (by ac_rfl)
        rcases Nat.eq_zero_or_pos ia with hia0 | hia_pos
        · have heq_p1 : P[p + dr + 1 + ib]'hib_P = P[p - 1]'(by omega) :=
            hib_eq.trans ((getElem_congr (j := 1) (by omega) (by omega)
              (by simp only [hia0, Nat.add_zero])).trans hp₁_eq_pm1.symm)
          have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
            (a₁ := ⟨p + dr + 1 + ib, hib_P⟩) (a₂ := ⟨p - 1, by omega⟩)
            (by simpa using heq_p1)
          have hfin := Fin.mk.inj hidx
          omega
        · by_cases hia_last : 1 + ia = r
          · have heq_r : P[p + dr + 1 + ib]'hib_P = P[p + dr]'(by omega) := by
              rw [hib_eq, hdr_eq]; congr 1
            have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
              (a₁ := ⟨p + dr + 1 + ib, hib_P⟩) (a₂ := ⟨p + dr, by omega⟩)
              (by simpa using heq_r)
            have hfin := Fin.mk.inj hidx
            omega
          · exact hmid_not_drop (1 + ia) (by omega) (by omega) (hib_eq ▸ hmem_drop_p)
      have hnd_Q₂ : Q₂.Nodup := by
        refine List.nodup_append.mpr ⟨hnd_AB,
          List.nodup_reverse.mpr ((hP.1.2.1.sublist (List.take_sublist _ P)).sublist
            (List.drop_sublist _ _)),
          fun a ha b hb hab ↦ ?_⟩
        subst hab
        rw [List.mem_reverse] at hb
        obtain ⟨ib, hib_lt, rfl⟩ := List.getElem_of_mem hb
        have hp_dr_le : p + dr - 1 ≤ P.length := by omega
        rw [List.length_drop, List.length_take, Nat.min_eq_left hp_dr_le] at hib_lt
        have hib_P : p + ib < P.length := by omega
        rcases List.mem_append.mp ha with haA | haB
        · obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem haA
          simp only [segA, List.length_drop, List.length_take,
            Nat.min_eq_left (by omega : r + 1 ≤ C'.length)] at hia_lt
          simp only [segA, List.getElem_drop, List.getElem_take] at hia_eq
          have hmem_drop_p : P[p + ib]'hib_P ∈ P.drop p := by
            rw [List.mem_iff_getElem]
            refine ⟨ib, ?_, by rw [List.getElem_drop]⟩
            rw [List.length_drop]
            exact Nat.lt_of_lt_of_le hib_lt (Nat.sub_le_sub_right hp_dr_le p)
          rcases Nat.eq_zero_or_pos ia with hia0 | hia_pos
          · have heq_p1 : P[p + ib]'hib_P = P[p - 1]'(by omega) :=
              hia_eq.symm.trans ((getElem_congr (j := 1) (by omega : 1 + ia < C'.length)
                (by omega) (by simp only [hia0, Nat.add_zero])).trans hp₁_eq_pm1.symm)
            have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
              (a₁ := ⟨p + ib, hib_P⟩) (a₂ := ⟨p - 1, by omega⟩) (by simpa using heq_p1)
            have hfin := Fin.mk.inj hidx
            omega
          · by_cases hia_last : 1 + ia = r
            · have heq_r : P[p + ib]'hib_P = P[p + dr]'(by omega) := by
                rw [← hia_eq, hdr_eq]; congr 1
              have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
                (a₁ := ⟨p + ib, hib_P⟩) (a₂ := ⟨p + dr, by omega⟩) (by simpa using heq_r)
              have hfin := Fin.mk.inj hidx
              omega
            · exact hmid_not_drop (1 + ia) (by omega) (by omega) (hia_eq ▸ hmem_drop_p)
        · obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem haB
          simp only [segB, List.length_drop] at hia_lt
          simp only [segB, List.getElem_drop] at hia_eq
          have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
            (a₁ := ⟨p + dr + 1 + ia, by omega⟩) (a₂ := ⟨p + ib, hib_P⟩)
            (by simpa using hia_eq)
          have hfin := Fin.mk.inj hidx
          omega
      have hQ₂_ne : Q₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hAB_ne _
      have hv_mem_Q₂ : v ∈ Q₂ := by
        apply List.mem_append_left
        apply List.mem_append_right
        rw [← hB_last]; exact List.getLast_mem hB_ne
      have hclose_Q₂ : G.Adj (Q₂.getLast hQ₂_ne) (Q₂.head hQ₂_ne) := by
        rw [List.getLast_append_of_ne_nil _ hC_seg_ne, List.head_append_of_ne_nil hAB_ne,
          List.head_append_of_ne_nil hA_ne, hC_seg_last, hA_head, ← hp₁_eq_pm1]
        have hadj_step := List.isChain_iff_getElem.mp hP.1.2.2 (p - 1) (by omega)
        convert hadj_step.symm using 2
        omega
      have hle := IsGraphPath.length_le_vertexCycleWeight_of_adj ⟨hQ₂_ne, hnd_Q₂, hchain_Q₂⟩
        (by simp only [Q₂, segA, segB, segC, List.length_append, List.length_drop,
          List.length_take, List.length_reverse,
          Nat.min_eq_left (by omega : r + 1 ≤ C'.length),
          Nat.min_eq_left (by omega : p + dr - 1 ≤ P.length)]; omega)
        hclose_Q₂ hv_mem_Q₂
      simp only [Q₂, segA, segB, segC, List.length_append, List.length_drop,
        List.length_take, List.length_reverse,
        Nat.min_eq_left (by omega : r + 1 ≤ C'.length),
        Nat.min_eq_left (by omega : p + dr - 1 ≤ P.length)] at hle
      have hpc' : p + vertexCycleWeight G v = P.length := hpc
      omega
    -- Final step of Subcase 1.2: `C'[r] = w = P[p]`; construct `Q₃`
    have hw_eq_p : w = P[p]'hp_lt := by
      simp only [w, pivotVertex_def, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : pivotIndex G P v < P.length), Option.getD_some]
      rfl
    let segA := (C'.take (r + 1)).drop 1
    let segM := (P.take (p + d - 1)).drop (p + 1)
    let segR := (P.drop (p + d)).reverse
    let Q₃ := (segA ++ segM) ++ segR
    have hA_ne : segA ≠ [] := List.ne_nil_of_length_pos (by
      simp only [segA, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : r + 1 ≤ C'.length)]; omega)
    have hR_ne : segR ≠ [] := List.ne_nil_of_length_pos (by simp [segR]; omega)
    have hAM_ne : segA ++ segM ≠ [] := List.append_ne_nil_of_left_ne_nil hA_ne _
    have hA_head : segA.head hA_ne = p₁ := by
      simp only [segA, List.head_eq_getElem, List.getElem_drop, List.getElem_take,
        Nat.add_zero, p₁]
    have hA_last : segA.getLast hA_ne = P[p]'hp_lt := by
      have h1 : segA.getLast hA_ne = C'[r]'hr_lt := by
        simp only [segA, List.getLast_eq_getElem, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : r + 1 ≤ C'.length), List.getElem_drop, List.getElem_take]
        congr 1; omega
      exact h1.trans (hr_eq_w.trans hw_eq_p)
    have hAM_last : (segA ++ segM).getLast hAM_ne = P[p + d - 2]'(by omega) := by
      by_cases hM_empty : segM = []
      · simp only [hM_empty, List.append_nil, hA_last]
        have hM_len : segM.length = 0 := by rw [hM_empty]; rfl
        simp only [segM, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hM_len
        have hpd2_lt : p + d - 2 < P.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hd_lt_P
        exact getElem_congr hp_lt hpd2_lt (by omega)
      · rw [List.getLast_append_of_ne_nil _ hM_empty]
        simp only [segM, List.getLast_eq_getElem, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : p + d - 1 ≤ P.length), List.getElem_drop, List.getElem_take]
        congr 1
        have hlenM : 0 < segM.length := List.length_pos_of_ne_nil hM_empty
        simp only [segM, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hlenM
        omega
    have hR_head : segR.head hR_ne = v := by
      simp only [segR, List.head_reverse, List.getLast_drop, v]
    have hR_last : segR.getLast hR_ne = t := by
      simp only [segR, List.getLast_reverse, List.head_drop]; exact hd_eq
    have hchain_AM : (segA ++ segM).IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨(hC'.2.2.1.take _).drop _, (hP.1.2.2.take _).drop _,
        fun _ ha _ hb ↦ ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hA_ne, Option.some.injEq] at ha
      have hM_ne : segM ≠ [] := by
        intro h; rw [h, List.head?_nil] at hb; cases hb
      rw [Option.mem_def, List.head?_eq_some_head hM_ne, Option.some.injEq] at hb
      rw [← ha, ← hb, hA_last]
      have hM_head : segM.head hM_ne = P[p + 1]'(by omega) := by
        simp only [segM, List.head_eq_getElem, List.getElem_drop, List.getElem_take, Nat.add_zero]
      rw [hM_head]
      exact List.isChain_iff_getElem.mp hP.1.2.2 p (by omega)
    have hchain_Q₃ : Q₃.IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨hchain_AM, ?_, fun _ ha _ hb ↦ ?_⟩
      · rw [List.isChain_reverse]
        exact (hP.1.2.2.drop _).imp fun _ _ h ↦ h.symm
      · rw [Option.mem_def, List.getLast?_eq_some_getLast hAM_ne, Option.some.injEq] at ha
        rw [Option.mem_def, List.head?_eq_some_head hR_ne, Option.some.injEq] at hb
        rw [← ha, ← hb, hAM_last, hR_head]
        exact hadj_v_pred2
    have hnd_AM : (segA ++ segM).Nodup := by
      refine List.nodup_append.mpr ⟨((hC'.2.1.sublist (List.take_sublist _ C')).sublist
          (List.drop_sublist _ _)),
        (hP.1.2.1.sublist (List.take_sublist _ P)).sublist (List.drop_sublist _ _),
        fun a ha b hb hab ↦ ?_⟩
      subst hab
      obtain ⟨ia, hia_lt, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hb
      simp only [segA, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : r + 1 ≤ C'.length)] at hia_lt
      simp only [segM, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hib_lt
      simp only [segA, segM, List.getElem_drop, List.getElem_take] at hib_eq
      have hmem_drop_p : P[p + 1 + ib]'(by omega) ∈ P.drop p := by
        rw [List.mem_iff_getElem]
        exact ⟨1 + ib, by simp only [List.length_drop]; omega,
          by rw [List.getElem_drop]; congr 1; omega⟩
      rcases Nat.eq_zero_or_pos ia with hia0 | hia_pos
      · have heq_p1 : P[p + 1 + ib]'(by omega) = P[p - 1]'(by omega) := by
          rw [hib_eq, hp₁_eq_pm1]
          exact getElem_congr (by omega) (by omega) (by omega)
        have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
          (a₁ := ⟨p + 1 + ib, by omega⟩) (a₂ := ⟨p - 1, by omega⟩) (by simpa using heq_p1)
        have hfin := Fin.mk.inj hidx
        omega
      · by_cases hia_last : 1 + ia = r
        · have heq_w : P[p + 1 + ib]'(by omega) = P[p]'(by omega) := by
            rw [hib_eq, ← hw_eq_p, ← hr_eq_w]; congr 1
          have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
            (a₁ := ⟨p + 1 + ib, by omega⟩) (a₂ := ⟨p, by omega⟩) (by simpa using heq_w)
          have hfin := Fin.mk.inj hidx
          omega
        · exact hmid_not_drop (1 + ia) (by omega) (by omega) (hib_eq ▸ hmem_drop_p)
    have hnd_Q₃ : Q₃.Nodup := by
      refine List.nodup_append.mpr ⟨hnd_AM,
        List.nodup_reverse.mpr (hP.1.2.1.sublist (List.drop_sublist _ P)),
        fun a ha b hb hab ↦ ?_⟩
      subst hab
      rw [List.mem_reverse] at hb
      obtain ⟨ib, hib_lt, rfl⟩ := List.getElem_of_mem hb
      simp only [List.length_drop] at hib_lt
      have hmem_drop_p : P[p + d + ib]'(by omega) ∈ P.drop p := by
        rw [List.mem_iff_getElem]
        exact ⟨d + ib, by simp only [List.length_drop]; omega,
          by rw [List.getElem_drop]; exact getElem_congr (by omega) (by omega) (by omega)⟩
      rcases List.mem_append.mp ha with haA | haM
      · obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem haA
        simp only [segA, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : r + 1 ≤ C'.length)] at hia_lt
        simp only [segA, List.getElem_drop, List.getElem_take] at hia_eq
        rcases Nat.eq_zero_or_pos ia with hia0 | hia_pos
        · have heq_p1 : P[p + d + ib]'(by omega) = P[p - 1]'(by omega) := by
            rw [← hia_eq, hp₁_eq_pm1]
            exact getElem_congr (by omega) (by omega) (by omega)
          have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
            (a₁ := ⟨p + d + ib, by omega⟩) (a₂ := ⟨p - 1, by omega⟩) (by simpa using heq_p1)
          have hfin := Fin.mk.inj hidx
          omega
        · by_cases hia_last : 1 + ia = r
          · have heq_w : P[p + d + ib]'(by omega) = P[p]'(by omega) := by
              rw [← hia_eq, ← hw_eq_p, ← hr_eq_w]; congr 1
            have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
              (a₁ := ⟨p + d + ib, by omega⟩) (a₂ := ⟨p, by omega⟩) (by simpa using heq_w)
            have hfin := Fin.mk.inj hidx
            omega
          · exact hmid_not_drop (1 + ia) (by omega) (by omega) (hia_eq ▸ hmem_drop_p)
      · obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem haM
        simp only [segM, List.length_drop, List.length_take,
          Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hia_lt
        simp only [segM, List.getElem_drop, List.getElem_take] at hia_eq
        have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
          (a₁ := ⟨p + 1 + ia, by omega⟩) (a₂ := ⟨p + d + ib, by omega⟩)
          (by simpa using hia_eq)
        have hfin := Fin.mk.inj hidx
        omega
    have hQ₃_ne : Q₃ ≠ [] := List.append_ne_nil_of_left_ne_nil hAM_ne _
    have hv_mem_Q₃ : v ∈ Q₃ := by
      apply List.mem_append_right
      rw [← hR_head]; exact List.head_mem hR_ne
    have hclose_Q₃ : G.Adj (Q₃.getLast hQ₃_ne) (Q₃.head hQ₃_ne) := by
      rw [List.getLast_append_of_ne_nil _ hR_ne, List.head_append_of_ne_nil hAM_ne,
        List.head_append_of_ne_nil hA_ne, hR_last, hA_head]
      exact hadj_t_p₁
    have hle := IsGraphPath.length_le_vertexCycleWeight_of_adj ⟨hQ₃_ne, hnd_Q₃, hchain_Q₃⟩
      (by simp only [Q₃, segA, segM, segR, List.length_append, List.length_drop,
        List.length_take, List.length_reverse,
        Nat.min_eq_left (by omega : r + 1 ≤ C'.length),
        Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)]; omega)
      hclose_Q₃ hv_mem_Q₃
    simp only [Q₃, segA, segM, segR, List.length_append, List.length_drop,
      List.length_take, List.length_reverse,
      Nat.min_eq_left (by omega : r + 1 ≤ C'.length),
      Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hle
    have hpc' : p + vertexCycleWeight G v = P.length := hpc
    omega
  · -- Subcase 1.1: `p₁ ∉ P`
    have hp₂_P : p₂ ∈ P := by
      by_contra hp₂_not_P
      exact no_two_branch_on_extNeighbors_erase_pivot
        heq hP hP2 hS_gt htS ht_ne_w hp₁_P hp₂_not_P hp₁_ne_p₂ hadj_t_p₁ hadj_p₁_p₂
    obtain ⟨j₂, hj₂_lt, hj₂_eq⟩ := List.getElem_of_mem hp₂_P
    have hj₂_lt_p : j₂ < p := by
      by_contra hge
      apply hnot_in_drop_p hp₂_not_ext hp₂_not_S
      rw [← hj₂_eq, List.mem_iff_getElem]
      exact ⟨j₂ - p, by simp only [List.length_drop]; omega,
        by rw [List.getElem_drop]; congr 1; omega⟩
    let seg1 := (P.take (p + d - 1)).drop j₂
    let seg2 := (P.drop (p + d)).reverse
    let Q₁₁ := (seg1 ++ seg2) ++ [p₁]
    have hseg1_ne : seg1 ≠ [] := List.ne_nil_of_length_pos (by
      simp only [seg1, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)]; omega)
    have hseg2_ne : seg2 ≠ [] := List.ne_nil_of_length_pos (by simp [seg2]; omega)
    have hseg12_ne : seg1 ++ seg2 ≠ [] := List.append_ne_nil_of_left_ne_nil hseg1_ne _
    have hchain_12 : (seg1 ++ seg2).IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨(hP.1.2.2.take _).drop _, ?_, fun _ ha _ hb ↦ ?_⟩
      · rw [List.isChain_reverse]
        exact (hP.1.2.2.drop _).imp fun _ _ h ↦ h.symm
      · rw [Option.mem_def, List.getLast?_eq_some_getLast hseg1_ne, Option.some.injEq] at ha
        rw [Option.mem_def, List.head?_eq_some_head hseg2_ne, Option.some.injEq] at hb
        have hla : seg1.getLast hseg1_ne = P[p + d - 2]'(by omega) := by
          simp only [seg1, List.getLast_eq_getElem, List.length_drop, List.length_take,
            Nat.min_eq_left (by omega : p + d - 1 ≤ P.length), List.getElem_drop,
            List.getElem_take]
          congr 1; omega
        have hhb : seg2.head hseg2_ne = v := by
          simp only [seg2, List.head_reverse, List.getLast_drop, v]
        exact ha ▸ hb ▸ hla ▸ hhb ▸ hadj_v_pred2
    have hchain_Q₁₁ : Q₁₁.IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨hchain_12, List.isChain_singleton _, fun _ ha _ hb ↦ ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hseg12_ne, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_singleton, Option.some.injEq] at hb
      rw [← ha, ← hb, List.getLast_append_of_ne_nil _ hseg2_ne]
      have hlt : seg2.getLast hseg2_ne = t := by
        simp only [seg2, List.getLast_reverse, List.head_drop]; exact hd_eq
      rw [hlt]; exact hadj_t_p₁
    have hnd_12 : (seg1 ++ seg2).Nodup := by
      refine List.nodup_append.mpr ⟨(hP.1.2.1.sublist (List.take_sublist _ P)).sublist
          (List.drop_sublist _ _),
        List.nodup_reverse.mpr (hP.1.2.1.sublist (List.drop_sublist _ P)), fun a ha b hb hab ↦ ?_⟩
      subst hab
      rw [List.mem_reverse] at hb
      obtain ⟨ia, hia_lt, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hb
      simp only [seg1, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hia_lt
      simp only [List.length_drop] at hib_lt
      simp only [seg1, List.getElem_drop, List.getElem_take] at hib_eq
      have hidx := (List.nodup_iff_injective_getElem.mp hP.1.2.1)
        (a₁ := ⟨j₂ + ia, by omega⟩) (a₂ := ⟨p + d + ib, by omega⟩) (by simpa using hib_eq.symm)
      have hfin := Fin.mk.inj hidx
      omega
    have hnd_Q₁₁ : Q₁₁.Nodup := by
      refine List.nodup_append.mpr ⟨hnd_12, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
      subst hab
      rw [List.mem_singleton] at hb
      subst hb
      have haP : p₁ ∈ P := by
        rcases List.mem_append.mp ha with h1 | h2
        · exact List.mem_of_mem_take (List.mem_of_mem_drop h1)
        · exact List.mem_of_mem_drop (List.mem_reverse.mp h2)
      exact hp₁_P haP
    have hQ₁₁_ne : Q₁₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hseg12_ne _
    have hv_mem_Q₁₁ : v ∈ Q₁₁ := by
      apply List.mem_append_left
      apply List.mem_append_right
      have : seg2.head hseg2_ne = v := by
        simp only [seg2, List.head_reverse, List.getLast_drop, v]
      rw [← this]; exact List.head_mem hseg2_ne
    have hclose_Q₁₁ : G.Adj (Q₁₁.getLast hQ₁₁_ne) (Q₁₁.head hQ₁₁_ne) := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_append_of_ne_nil hseg12_ne, List.head_append_of_ne_nil hseg1_ne]
      have hha : seg1.head hseg1_ne = p₂ := by
        simp only [seg1, List.head_eq_getElem, List.getElem_drop, List.getElem_take,
          Nat.add_zero, hj₂_eq]
      rw [hha]; exact hadj_p₁_p₂
    have hle := IsGraphPath.length_le_vertexCycleWeight_of_adj ⟨hQ₁₁_ne, hnd_Q₁₁, hchain_Q₁₁⟩
      (by simp only [Q₁₁, seg1, seg2, List.length_append, List.length_drop, List.length_take,
        List.length_reverse, List.length_singleton,
        Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)]; omega)
      hclose_Q₁₁ hv_mem_Q₁₁
    simp only [Q₁₁, seg1, seg2, List.length_append, List.length_drop, List.length_take,
      List.length_reverse, List.length_singleton,
      Nat.min_eq_left (by omega : p + d - 1 ≤ P.length)] at hle
    have hpc' : p + vertexCycleWeight G v = P.length := hpc
    omega

end AlternatingCaseOne

end

end Papers.arxiv_2504_01501
