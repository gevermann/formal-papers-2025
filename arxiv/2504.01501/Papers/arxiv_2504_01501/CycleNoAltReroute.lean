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

public import Papers.arxiv_2504_01501.CycleNoAltCase1

/-!
# Alternating Cycle Partition and Rerouting Contradiction (Section 2.2.4, Case 2)

This module provides the structural partition and rerouting contradiction used in Case 2 of
Section 2.2.4 of Adak and Chandran (`arXiv:2504.01501`):

- `alternating_cycle_partition_and_strict`: when `C` has length `≥ 2|S|` and no two consecutive
  vertices outside `S`, `|C| = 2|S|`, `S ⊆ V(C)`, and `C` strictly alternates between `S` and `Sᶜ`;
- `contradiction_of_rerouted_alternating_path`: any longest `u`-path `P'` obtained by rerouting
  `P` through `C` with pivot index `p`, `P'[p] ∈ S`, `P'[p + 1] ∉ P ∪ L*`, `P'[p + 2] ∈ S`,
  `extNeighbors G P' z₀ ⊆ S`, and some `y_out ∈ L(G, P, u) \ P'` cannot satisfy either the clique
  structure or the alternating structure.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section AlternatingCaseTwoHelpers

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

/-- If a cyclic walk list `C` has length at least `2 * |S|` and no two consecutive vertices
outside `S`, then `C.length = 2 * |S|`, `S ⊆ C.toFinset`, and no two consecutive vertices of `C`
belong to `S`. -/
theorem alternating_cycle_partition_and_strict [DecidableEq V]
    {G : SimpleGraph V} {C : List V} (hC : IsCyclicWalkList G C)
    {S : Finset V} (h2S_le_C : 2 * S.card ≤ C.length)
    (h_no_consec : ∀ (i : ℕ) (hi : i < C.length),
      C[i]'hi ∈ S ∨ C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈ S) :
    C.length = 2 * S.card ∧ S ⊆ C.toFinset ∧
      ∀ (i : ℕ) (hi : i < C.length),
        C[i]'hi ∈ S → C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∉ S := by
  have h3 := hC.1
  let idxS : Finset (Fin C.length) := Finset.univ.filter fun i ↦ C[i.1]'i.2 ∈ S
  let idxN : Finset (Fin C.length) := Finset.univ.filter fun i ↦ C[i.1]'i.2 ∉ S
  have hpart_idx : idxS.card + idxN.card = C.length := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin C.length))) (p := fun i : Fin C.length ↦ C[i.1]'i.2 ∈ S)
    simpa [idxS, idxN] using h1
  have hidxS_le : idxS.card ≤ S.card := by
    let g : Fin C.length → V := fun i ↦ C[i.1]'i.2
    have hg_mem : Set.MapsTo g idxS S := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hg_inj : Set.InjOn g idxS := fun i _ j _ hij ↦
      (List.nodup_iff_injective_getElem.mp hC.2.1) hij
    simpa using Finset.card_le_card_of_injOn g hg_mem hg_inj
  have hidxN_le : idxN.card ≤ idxS.card := by
    let f : Fin C.length → Fin C.length :=
      fun i ↦ ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩
    have hf_mem : Set.MapsTo f idxN idxS := by
      intro i hi
      simp only [Finset.mem_coe, idxN, idxS, Finset.mem_filter, Finset.mem_univ,
        true_and, f] at hi ⊢
      exact (h_no_consec i.1 i.2).resolve_left hi
    have hf_inj : Set.InjOn f idxN := by
      intro i _ j _ hij
      have hmod := Fin.mk.inj hij
      ext
      rcases lt_or_eq_of_le (show i.1 + 1 ≤ C.length by omega) with hi_lt | hi_eq <;>
        rcases lt_or_eq_of_le (show j.1 + 1 ≤ C.length by omega) with hj_lt | hj_eq
      · rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod; omega
      · rw [Nat.mod_eq_of_lt hi_lt, hj_eq, Nat.mod_self] at hmod; omega
      · rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj_lt] at hmod; omega
      · omega
    exact Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hC_len_eq : C.length = 2 * S.card := by omega
  have hidxS_eq : idxS.card = S.card := by omega
  have hS_sub_C : S ⊆ C.toFinset := by
    have himg_sub : idxS.image (fun i : Fin C.length ↦ C[i.1]'i.2) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    have himg_card : (idxS.image (fun i : Fin C.length ↦ C[i.1]'i.2)).card = S.card := by
      rw [Finset.card_image_of_injOn (fun i _ j _ hij ↦
        (List.nodup_iff_injective_getElem.mp hC.2.1) hij), hidxS_eq]
    have himg_eq : idxS.image (fun i : Fin C.length ↦ C[i.1]'i.2) = S :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    rw [← himg_eq]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  refine ⟨hC_len_eq, hS_sub_C, fun i hi hiS hi1S ↦ ?_⟩
  let f : Fin C.length → Fin C.length :=
    fun x ↦ ⟨(x.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩
  let preIdx : Fin C.length :=
    ⟨(i + (C.length - 1)) % C.length, Nat.mod_lt _ (by omega)⟩
  have hf_pre : f preIdx = ⟨i, hi⟩ := by
    ext
    dsimp only [f, preIdx]
    calc ((i + (C.length - 1)) % C.length + 1) % C.length
        = ((i + (C.length - 1) + 1)) % C.length := Nat.mod_add_mod _ _ _
      _ = i := by
          have h1 : i + (C.length - 1) + 1 = i + C.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hpre_in_S : C[preIdx.1]'preIdx.2 ∈ S := by
    by_contra hpre_not_S
    have hpre_in_N : preIdx ∈ idxN :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre_not_S⟩
    have hf_inj_all : Set.InjOn f (Finset.univ : Finset (Fin C.length)) := by
      intro a _ b _ hab
      have hmod := Fin.mk.inj hab
      ext
      rcases lt_or_eq_of_le (show a.1 + 1 ≤ C.length by omega) with ha_lt | ha_eq <;>
        rcases lt_or_eq_of_le (show b.1 + 1 ≤ C.length by omega) with hb_lt | hb_eq
      · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod; omega
      · rw [Nat.mod_eq_of_lt ha_lt, hb_eq, Nat.mod_self] at hmod; omega
      · rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at hmod; omega
      · omega
    have hsub_inj : Set.InjOn f (insert ⟨i, hi⟩ idxN : Finset (Fin C.length)) := by
      intro a _ b _ hab
      exact hf_inj_all (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hsub_maps : Set.MapsTo f (insert ⟨i, hi⟩ idxN : Finset (Fin C.length)) idxS := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, idxN, idxS, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      rcases hx with rfl | hxN
      · exact hi1S
      · exact (h_no_consec x.1 x.2).resolve_left hxN
    have hi_not_N : (⟨i, hi⟩ : Fin C.length) ∉ idxN := by
      simp only [idxN, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact hiS
    have hcard_ins := Finset.card_le_card_of_injOn f hsub_maps hsub_inj
    rw [Finset.card_insert_of_notMem hi_not_N] at hcard_ins
    omega
  have hf_inj_N : Set.InjOn f idxN := by
    intro a _ b _ hab
    have hmod := Fin.mk.inj hab
    ext
    rcases lt_or_eq_of_le (show a.1 + 1 ≤ C.length by omega) with ha_lt | ha_eq <;>
      rcases lt_or_eq_of_le (show b.1 + 1 ≤ C.length by omega) with hb_lt | hb_eq
    · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod; omega
    · rw [Nat.mod_eq_of_lt ha_lt, hb_eq, Nat.mod_self] at hmod; omega
    · rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at hmod; omega
    · omega
  have hf_maps_N : Set.MapsTo f idxN idxS := by
    intro x hx
    simp only [Finset.mem_coe, idxN, idxS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (h_no_consec x.1 x.2).resolve_left hx
  have hf_img_eq : idxN.image f = idxS :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hf_maps_N)
      (by rw [Finset.card_image_of_injOn hf_inj_N]; omega)
  have hi_in_S : (⟨i, hi⟩ : Fin C.length) ∈ idxS :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩
  rw [← hf_img_eq, Finset.mem_image] at hi_in_S
  obtain ⟨x, hxN, hfx⟩ := hi_in_S
  have hx_eq_pre : x = preIdx := by
    have hmod := Fin.mk.inj (hfx.trans hf_pre.symm)
    ext
    dsimp only [f, preIdx] at hmod ⊢
    have h1 : ((x.1 + 1) % C.length + (C.length - 1)) % C.length =
        ((i + (C.length - 1)) % C.length + 1 + (C.length - 1)) % C.length := by
      have h0 := congrArg (fun z ↦ (z + (C.length - 1)) % C.length) hmod
      exact h0.trans (Nat.mod_add_mod ((i + (C.length - 1)) % C.length + 1) C.length (C.length - 1))
    have hx_id : ((x.1 + 1) % C.length + (C.length - 1)) % C.length = x.1 := by
      rw [Nat.mod_add_mod]
      have : x.1 + 1 + (C.length - 1) = x.1 + C.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
    have hp_id : ((i + (C.length - 1)) % C.length + 1 + (C.length - 1)) % C.length =
        (i + (C.length - 1)) % C.length := by
      have : (i + (C.length - 1)) % C.length + 1 + (C.length - 1) =
          (i + (C.length - 1)) % C.length + C.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
    omega
  rw [hx_eq_pre] at hxN
  simp only [idxN, Finset.mem_filter, Finset.mem_univ, true_and] at hxN
  exact hxN hpre_in_S

/-- A rerouted longest `u`-path `P'` with pivot index `p = pivotIndex G P v`,
`P'[p + 1] ∉ P ∪ L*`, `P'[p + 2] ∈ S`, `extNeighbors G P' z₀ ⊆ S`, and an outside vertex
`y_out ∈ L(G, P, u) \ P'` cannot exist. -/
theorem contradiction_of_rerouted_alternating_path [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {P' : List V} (hP'_long : IsLongestStartPath G u P') (hP'_len : P'.length = P.length)
    (hL'_2 : 2 ≤ (terminalSet G P').card)
    (hpiv_idx_P' : pivotIndex G P' (P'.getLast hP'_long.1.1) =
      pivotIndex G P (P.getLast hP.1.1))
    (hS'_sub : extNeighbors G P' (P'.getLast hP'_long.1.1) ⊆
      extNeighbors G P (P.getLast hP.1.1))
    {hp1 : pivotIndex G P (P.getLast hP.1.1) + 1 < P'.length}
    {hp2 : pivotIndex G P (P.getLast hP.1.1) + 2 < P'.length}
    (hP'_p1_not_P : P'[pivotIndex G P (P.getLast hP.1.1) + 1]'hp1 ∉ P)
    (hP'_p1_not_ext : P'[pivotIndex G P (P.getLast hP.1.1) + 1]'hp1 ∉ extTerminalSet G P)
    (hP'_p2_S : P'[pivotIndex G P (P.getLast hP.1.1) + 2]'hp2 ∈
      extNeighbors G P (P.getLast hP.1.1))
    {y_out : V} (hy_L : y_out ∈ terminalSet G P) (hy_not_P' : y_out ∉ P') :
    False := by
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
  have hcardS : S.card = (terminalSet G P).card := halt.2.2.2.2
  have hc_eq_2S : c = 2 * S.card := by
    have := hcond_v.1
    change vertexCycleWeight G v = (terminalSet G P).card + S.card at this
    change vertexCycleWeight G v = 2 * S.card
    omega
  set z₀ := P'.getLast hP'_long.1.1
  have hz₀L : z₀ ∈ terminalSet G P' := getLast_mem_terminalSet G hP'_long.1.1
  have hz₀_ext : z₀ ∈ extTerminalSet G P' := Finset.mem_union_left _ hz₀L
  have hP'_2 : 2 ≤ P'.length := by omega
  have hP'_term : isTerminalPath G P' z₀ P' :=
    Or.inl ⟨hz₀L, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP'_long.1.1⟩
  obtain ⟨_, hz₀_le⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP'_long hP'_2 hz₀_ext
  have hcw_z₀ : vertexCycleWeight G z₀ = c := by
    have h1 := hpiv_idx_P'
    simp only [pivotIndex_def, hP'_len] at h1
    change P.length - vertexCycleWeight G z₀ = P.length - vertexCycleWeight G v at h1
    change vertexCycleWeight G z₀ = vertexCycleWeight G v
    have hcle' : vertexCycleWeight G v ≤ P.length := hcle
    omega
  have hp_lt_P' : p < P'.length := by omega
  have hpiv_P' : pivotVertex G P' z₀ P' = P'[p]'hp_lt_P' := by
    simp only [pivotVertex_def, hpiv_idx_P', List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hp_lt_P', Option.getD_some]
  have hS'_pos : 1 ≤ (extNeighbors G P' z₀).card :=
    Finset.card_pos.mpr ⟨_, pivotVertex_mem_extNeighbors heq hP'_long hP'_2 hz₀_ext hP'_term⟩
  have hy_nb : G.neighborFinset y_out = S :=
    neighborFinset_eq_extNeighbors_of_one_lt_card heq hP hP2 hS_gt (Finset.mem_union_left _ hy_L)
  by_cases hS'_1 : (extNeighbors G P' z₀).card = 1
  · -- Clique structure on `P'`
    have hcl := clique_structure_of_card_extNeighbors_eq_one heq hP'_long hP'_2 hL'_2 hS'_1
    rw [hpiv_P'] at hcl
    have hbs_eq : (backStarList G P' z₀ P').toFinset =
        insert (P'[p]'hp_lt_P') (terminalSet G P') := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hzL'
        · rw [← hpiv_P', backStarList_eq_cons hP'_long hP'_2 hz₀_ext hP'_term]
          simp
        · have hsub := extTerminalSet_inter_backList_of_mem_terminalSet hP'_long hP'_2 hz₀L hP'_term
          have hz_b : z ∈ (backList G P' z₀ P').toFinset :=
            (Finset.mem_inter.mp (hsub ▸ hzL')).2
          rw [backStarList_eq_cons hP'_long hP'_2 hz₀_ext hP'_term, List.toFinset_cons]
          exact Finset.mem_insert_of_mem hz_b
      · rw [hcl.2.2.2,
          List.toFinset_card_of_nodup (by
            rw [backStarList_def]; exact hP'_long.1.2.1.sublist (List.drop_sublist _ P')),
          length_backStarList hP'_long hP'_2 hz₀_ext hP'_term]
    have hp2_mem : P'[p + 2]'hp2 ∈ insert (P'[p]'hp_lt_P') (terminalSet G P') := by
      rw [← hbs_eq, List.mem_toFinset, backStarList_def, List.mem_iff_getElem]
      refine ⟨2, by simp only [List.length_drop, hpiv_idx_P']; omega, ?_⟩
      rw [List.getElem_drop]
      exact getElem_congr (by simp only [hpiv_idx_P']; omega) hp2 (by simp only [hpiv_idx_P'])
    have hp2_ne_p : P'[p + 2]'hp2 ≠ P'[p]'hp_lt_P' := by
      intro h
      have hidx := (List.nodup_iff_injective_getElem.mp hP'_long.1.2.1)
        (a₁ := ⟨p + 2, hp2⟩) (a₂ := ⟨p, hp_lt_P'⟩) (by exact h)
      have hfin := Fin.mk.inj hidx
      omega
    have hp2_L' : P'[p + 2]'hp2 ∈ terminalSet G P' :=
      (Finset.mem_insert.mp hp2_mem).resolve_left hp2_ne_p
    have hadj_p2_y : G.Adj (P'[p + 2]'hp2) y_out := by
      rw [G.adj_comm, ← mem_neighborFinset, hy_nb]
      exact hP'_p2_S
    rw [mem_terminalSet_iff] at hp2_L'
    obtain ⟨Q2, htr2, hlast2⟩ := hp2_L'
    have hQ2_long := htr2.isLongestStartPath hP'_long
    have hQ2_getLast : Q2.getLast hQ2_long.1.1 = P'[p + 2]'hp2 := by
      have := List.getLast?_eq_some_getLast hQ2_long.1.1
      rw [hlast2, Option.some.injEq] at this
      exact this.symm
    have hy_Q2 := hQ2_long.mem_of_adj_getLast (hQ2_getLast.symm ▸ hadj_p2_y)
    exact hy_not_P' ((htr2.mem_iff _).mp hy_Q2)
  · -- Alternating structure on `P'`
    have hS'_gt : 1 < (extNeighbors G P' z₀).card := by omega
    have halt' := alternating_structure_of_mem_terminalSet heq hP'_long hP'_2
      hz₀L Relation.ReflTransGen.refl (List.getLast?_eq_some_getLast hP'_long.1.1) hS'_gt
    have hp1_L' : P'[p + 1]'hp1 ∈ terminalSet G P' := by
      have h1 := halt'.2.2.2.1 1 (by omega) ⟨0, rfl⟩
      exact mem_of_getElem_congr (by simp only [hpiv_idx_P']; omega) hp1
        (by simp only [hpiv_idx_P']) h1
    have hS'_eq_S : extNeighbors G P' z₀ = S := by
      refine Finset.eq_of_subset_of_card_le hS'_sub ?_
      have hcond'_z₀ := (eq_conditions_of_cycleBound_eq heq hP'_long hP'_2).1 z₀ hz₀_ext
      have := halt'.2.2.2.2
      dsimp only [c] at hc_eq_2S
      omega
    have hp1_nb : G.neighborFinset (P'[p + 1]'hp1) = S := by
      have h1 := neighborFinset_eq_extNeighbors_of_one_lt_card heq hP'_long hP'_2 hS'_gt
        (Finset.mem_union_left _ hp1_L')
      exact h1.trans hS'_eq_S
    have hp1_twin : P'[p + 1]'hp1 ∈ twinTerminalSet G P := by
      rw [mem_twinTerminalSet_iff]
      refine ⟨hP'_p1_not_P, y_out, hy_L, ?_⟩
      ext z
      simp only [mem_neighborSet, ← mem_neighborFinset, hp1_nb, hy_nb]
    exact hP'_p1_not_ext (Finset.mem_union_right _ hp1_twin)

end AlternatingCaseTwoHelpers

end

end Papers.arxiv_2504_01501
