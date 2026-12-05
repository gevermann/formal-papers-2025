module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.ToolsRefineCycleAux
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

import Mathlib.Tactic.IntervalCases

/-!
# Section 2 Lemma 2.6 Repaired Part (2) (`lem:refine`)

This submodule proves `constant_on_neqSet_of_stationary`, `lemma_2_6_refine_part2_of_stationary`,
`lemma_2_6_refine_part2_of_ne_mul`, `lemma_2_6_refine_part2_wind_one`, and
`lemma_2_6_refine_part2_repaired` (`\label{lem:refine}`, `main.tex:445-490`) strictly inside
`namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma neqSet_arc_eq {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hnu : neqSet φ φ' ≠ Set.univ)
    (hnonref : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ φ' ∨
                IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ' φ)
    (hne : φ ≠ φ') :
    ∃ (a : ZMod m) (len : ℕ), 1 ≤ len ∧ len < m ∧
      neqSet φ φ' = {i : ZMod m | ∃ k < len, i = a + (k : ZMod m)} := by
  classical
  have hm_pos : 0 < m := NeZero.pos m
  have hneq_ne : (neqSet φ φ').Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hne; ext u; by_contra hu
    have : u ∈ neqSet φ φ' := hu; rwa [h] at this
  obtain ⟨u₀, hu₀⟩ := hneq_ne
  have hex_out : ∃ v₀ : ZMod m, v₀ ∉ neqSet φ φ' := by
    by_contra hall; push Not at hall; apply hnu; ext z; simp [hall z]
  obtain ⟨v₀, hv₀⟩ := hex_out
  have hex_start : ∃ a : ZMod m, a ∈ neqSet φ φ' ∧ (a - 1) ∉ neqSet φ φ' := by
    have hreach : ∃ t : ℕ, (v₀ + (t : ZMod m)) ∈ neqSet φ φ' :=
      ⟨(u₀ - v₀).val, by rw [ZMod.natCast_zmod_val]; simpa using hu₀⟩
    let t := Nat.find hreach
    have ht_in := Nat.find_spec hreach
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      change v₀ + (t : ZMod m) ∈ neqSet φ φ' at ht_in
      rw [ht0, Nat.cast_zero, add_zero] at ht_in
      exact hv₀ ht_in
    have ht_prev : (v₀ + ((t - 1 : ℕ) : ZMod m)) ∉ neqSet φ φ' := Nat.find_min hreach (by omega)
    have hsub : v₀ + (t : ZMod m) - 1 = v₀ + ((t - 1 : ℕ) : ZMod m) := by
      have ht1 : (t : ZMod m) = ((t - 1 + 1 : ℕ) : ZMod m) := by congr 1; omega
      calc v₀ + (t : ZMod m) - 1 = v₀ + ((t - 1 + 1 : ℕ) : ZMod m) - 1 := by rw [ht1]
        _ = v₀ + ((t - 1 : ℕ) : ZMod m) := by push_cast; ring
    refine ⟨v₀ + (t : ZMod m), ht_in, ?_⟩
    rwa [hsub]
  obtain ⟨a, ha_in, ham1_out⟩ := hex_start
  have hex_end : ∃ k : ℕ, 1 ≤ k ∧ k < m ∧ (a + (k : ZMod m)) ∉ neqSet φ φ' := by
    by_cases hm1 : m = 1
    · exfalso
      subst hm1
      have h0 : a - 1 = a := by
        have hm' : (1 : ZMod 1) = 0 := by decide
        rw [hm', sub_zero]
      rw [h0] at ham1_out
      exact ham1_out ha_in
    · refine ⟨m - 1, by omega, by omega, ?_⟩
      have hm_eq : a + ((m - 1 : ℕ) : ZMod m) = a - 1 := by
        have h : ((m - 1 + 1 : ℕ) : ZMod m) = (m : ZMod m) := by congr 1; omega
        apply add_right_cancel (b := (1 : ZMod m))
        calc a + ((m - 1 : ℕ) : ZMod m) + 1 = a + ((m - 1 + 1 : ℕ) : ZMod m) := by push_cast; ring
          _ = a + (m : ZMod m) := by rw [h]
          _ = a := by simp
          _ = a - 1 + 1 := by ring
      rwa [hm_eq]
  let len := Nat.find hex_end
  have hlen_spec := Nat.find_spec hex_end
  have hlen1 : 1 ≤ len := hlen_spec.1
  have hlen_lt : len < m := hlen_spec.2.1
  have hlen_out : a + (len : ZMod m) ∉ neqSet φ φ' := hlen_spec.2.2
  have hin_prefix : ∀ k < len, a + (k : ZMod m) ∈ neqSet φ φ' := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using ha_in
    · by_contra hnot
      have hmin := Nat.find_min hex_end hk
      exact hmin ⟨hk_pos, by omega, hnot⟩
  refine ⟨a, len, hlen1, hlen_lt, ?_⟩
  ext i
  constructor
  · intro hi
    by_contra hnot
    let P_arc : Set (neqSet φ φ') :=
      {w | ∃ s : ℕ, s < len ∧ w.1 = a + (s : ZMod m)}
    have hPne : P_arc.Nonempty := ⟨⟨a, ha_in⟩, 0, hlen1, by simp⟩
    have hPnu : P_arc ≠ Set.univ := by
      intro heq
      have hmem : (⟨i, hi⟩ : neqSet φ φ') ∈ P_arc := by rw [heq]; exact Set.mem_univ _
      exact hnot hmem
    rcases hnonref with hnr_fwd | hnr_bwd
    · have hsc := (lemma_2_4_mz_repaired hnr_fwd.1).mp hnr_fwd
      obtain ⟨u, huP, v, hvP, huv⟩ := hsc.exists_adj_mem_notMem hPne hPnu
      rcases huP with ⟨su, hsu, hueq⟩
      rcases reflexiveCycle_step_cases x (.inl huv.1) with h0 | h1 | h2
      · exact hvP ⟨su, hsu, h0.trans hueq⟩
      · have hv_eq : v.1 = a + ((su + 1 : ℕ) : ZMod m) := by
          rw [h1, hueq]; push_cast; ring
        by_cases hlt' : su + 1 < len
        · exact hvP ⟨su + 1, hlt', hv_eq⟩
        · have heq' : su + 1 = len := by omega
          rw [heq'] at hv_eq; exact hlen_out (hv_eq ▸ v.2)
      · rcases Nat.eq_zero_or_pos su with rfl | hsu_pos
        · have hv_eq : v.1 = a - 1 := by
            have : v.1 + 1 = a := by simpa [hueq] using h2.symm
            exact eq_sub_of_add_eq this
          exact ham1_out (hv_eq ▸ v.2)
        · have hv_eq : v.1 = a + ((su - 1 : ℕ) : ZMod m) := by
            have hsub : v.1 + 1 = (a + ((su - 1 : ℕ) : ZMod m)) + 1 := by
              rw [zmod_add_one_pred_eq a hsu_pos (by omega), ← hueq, h2]
            exact add_right_cancel hsub
          exact hvP ⟨su - 1, by omega, hv_eq⟩
    · have hsc' := (lemma_2_4_mz_repaired hnr_bwd.1).mp hnr_bwd
      let P_arc' : Set (neqSet φ' φ) :=
        {w | ∃ s : ℕ, s < len ∧ w.1 = a + (s : ZMod m)}
      have hPne' : P_arc'.Nonempty := ⟨⟨a, ha_in.symm⟩, 0, hlen1, by simp⟩
      have hPnu' : P_arc' ≠ Set.univ := by
        intro heq
        have hmem : (⟨i, hi.symm⟩ : neqSet φ' φ) ∈ P_arc' := by rw [heq]; exact Set.mem_univ _
        exact hnot hmem
      obtain ⟨u, huP, v, hvP, huv⟩ := hsc'.exists_adj_mem_notMem hPne' hPnu'
      rcases huP with ⟨su, hsu, hueq⟩
      rcases reflexiveCycle_step_cases x (.inl huv.1) with h0 | h1 | h2
      · exact hvP ⟨su, hsu, h0.trans hueq⟩
      · have hv_eq : v.1 = a + ((su + 1 : ℕ) : ZMod m) := by
          rw [h1, hueq]; push_cast; ring
        by_cases hlt' : su + 1 < len
        · exact hvP ⟨su + 1, hlt', hv_eq⟩
        · have heq' : su + 1 = len := by omega
          rw [heq'] at hv_eq; exact hlen_out (hv_eq ▸ v.2.symm)
      · rcases Nat.eq_zero_or_pos su with rfl | hsu_pos
        · have hv_eq : v.1 = a - 1 := by
            have : v.1 + 1 = a := by simpa [hueq] using h2.symm
            exact eq_sub_of_add_eq this
          exact ham1_out (hv_eq ▸ v.2.symm)
        · have hv_eq : v.1 = a + ((su - 1 : ℕ) : ZMod m) := by
            have hsub : v.1 + 1 = (a + ((su - 1 : ℕ) : ZMod m)) + 1 := by
              rw [zmod_add_one_pred_eq a hsu_pos (by omega), ← hueq, h2]
            exact add_right_cancel hsub
          exact hvP ⟨su - 1, by omega, hv_eq⟩
  · rintro ⟨k, hk, rfl⟩
    exact hin_prefix k hk

private lemma constant_on_neqSet_of_stationary {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ)
    (hstat : ∃ j : ZMod m, cycleStepSign (φ j) (φ (j + 1)) = 0)
    (hup : IsUpEdge φ φ')
    (hnonref : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ φ' ∨
                IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ' φ) :
    (∃ d : ZMod n, ∀ u ∈ neqSet φ φ', φ u = d) ∧
    (∃ a len : ℕ, 1 ≤ len ∧ len < m ∧
      (∀ i : ZMod m, i ∈ neqSet φ φ' ↔ ∃ k < len, i = (a : ZMod m) + (k : ZMod m))) ∧
    ((∀ i : ZMod m, x i ≠ .sym) → ∃ a : ZMod m, neqSet φ φ' = {a}) := by
  have hnu := neqSet_ne_univ_of_stationary hm hn hinc hstat hup hnonref
  have hne : φ ≠ φ' := hup.1.1
  have hno_inc_pair : ∀ i : ZMod m, i ∈ neqSet φ φ' → i + 1 ∈ neqSet φ φ' →
      φ (i + 1) = φ i := by
    intro i hi hi1
    rcases increasing_edge_step hn hinc i with h_eq | h_inc
    · exact h_eq
    · exfalso
      have hupi := neqSet_up_step hup ⟨i, hi⟩
      rcases hnonref with hnr_fwd | hnr_bwd
      · have hsc := (lemma_2_4_mz_repaired hnr_fwd.1).mp hnr_fwd
        have hboth := subpath_both_adj_of_ne_univ hsc hnu i hi hi1
        apply hboth.1.2
        rw [hupi, h_inc]
        exact reflexiveCycle_isReflexive n y _
      · have hsc := (lemma_2_4_mz_repaired hnr_bwd.1).mp hnr_bwd
        have hnu' : neqSet φ' φ ≠ Set.univ := by
          intro h; apply hnu; ext z; simp only [Set.mem_univ, iff_true]
          have : z ∈ neqSet φ' φ := h ▸ Set.mem_univ z; exact this.symm
        have hboth := subpath_both_adj_of_ne_univ hsc hnu' i hi.symm hi1.symm
        apply hboth.2.2
        rw [hupi, h_inc]
        exact reflexiveCycle_isReflexive n y _
  have hsym_pair : ∀ i : ZMod m, i ∈ neqSet φ φ' → i + 1 ∈ neqSet φ φ' → x i = .sym := by
    intro i hi hi1
    have hboth_C : (reflexiveCycle m x).Adj i (i + 1) ∧ (reflexiveCycle m x).Adj (i + 1) i := by
      rcases hnonref with hnr_fwd | hnr_bwd
      · have hsc := (lemma_2_4_mz_repaired hnr_fwd.1).mp hnr_fwd
        have hboth := subpath_both_adj_of_ne_univ hsc hnu i hi hi1
        exact ⟨hboth.1.1, hboth.2.1⟩
      · have hsc := (lemma_2_4_mz_repaired hnr_bwd.1).mp hnr_bwd
        have hnu' : neqSet φ' φ ≠ Set.univ := by
          intro h; apply hnu; ext z; simp only [Set.mem_univ, iff_true]
          have : z ∈ neqSet φ' φ := h ▸ Set.mem_univ z; exact this.symm
        have hboth := subpath_both_adj_of_ne_univ hsc hnu' i hi.symm hi1.symm
        exact ⟨hboth.1.1, hboth.2.1⟩
    exact reflexiveCycle_adj_sym_of_both hm x i hboth_C.1 hboth_C.2
  obtain ⟨a, len, hlen1, hlen_lt, hsub_all⟩ := neqSet_arc_eq hnu hnonref hne
  have hin_prefix : ∀ k < len, a + (k : ZMod m) ∈ neqSet φ φ' := by
    intro k hk; rw [hsub_all]; exact ⟨k, hk, rfl⟩
  have hconst_prefix : ∀ k < len, φ (a + (k : ZMod m)) = φ a := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_in : a + (k : ZMod m) ∈ neqSet φ φ' := hin_prefix k (by omega)
      have hk1_in : a + (k : ZMod m) + 1 ∈ neqSet φ φ' := by
        simpa [Nat.cast_add, add_assoc] using hin_prefix (k + 1) hk
      have heq_step := hno_inc_pair (a + (k : ZMod m)) hk_in hk1_in
      have hcast : a + ((k + 1 : ℕ) : ZMod m) = a + (k : ZMod m) + 1 := by push_cast; ring
      rw [hcast, heq_step, ih (by omega)]
  refine ⟨⟨φ a, fun u hu ↦ ?_⟩, ⟨a.val, len, hlen1, hlen_lt, fun i ↦ ?_⟩, fun hnosym ↦ ?_⟩
  · have hu' : ∃ k < len, u = a + (k : ZMod m) := by rwa [hsub_all] at hu
    rcases hu' with ⟨k, hk, rfl⟩
    exact hconst_prefix k hk
  · rw [hsub_all]; simp
  · refine ⟨a, ?_⟩
    rcases Nat.eq_or_lt_of_le hlen1 with rfl | hlen2
    · rw [hsub_all]
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk0 : k = 0 := by omega
        simp [hk0]
      · rintro rfl; exact ⟨0, by omega, by simp⟩
    · exfalso
      have h0 : a ∈ neqSet φ φ' := by simpa using hin_prefix 0 (by omega)
      have h1 : a + 1 ∈ neqSet φ φ' := by simpa using hin_prefix 1 hlen2
      exact hnosym a (hsym_pair a h0 h1)

private lemma exists_stationary_or_all_inc {m n : ℕ} [NeZero m]
    (hn : 3 ≤ n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)} (hinc : IsIncreasingHom φ) :
    ((m : ℤ) ≠ homWind φ * (n : ℤ) →
      ∃ j : ZMod m, cycleStepSign (φ j) (φ (j + 1)) = 0) ∧
    ((m : ℤ) = homWind φ * (n : ℤ) →
      ∀ i : ZMod m, φ (i + 1) = φ i + 1) := by
  have hmul : homIncrease φ = homWind φ * (n : ℤ) := by
    have hdvd : (n : ℤ) ∣ homIncrease φ := by
      have hsum_zmod : (homIncrease φ : ZMod n) = 0 := by
        have hcast_sum : (homIncrease φ : ZMod n) =
            ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) := by
          rw [homIncrease_def, Int.cast_sum]
        have hterm : ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) =
            ∑ i : ZMod m, (φ (i + 1) - φ i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact eq_sub_of_add_eq' (cycleStepSign_hom_step hn φ k).symm
        have hshift : ∑ k : ZMod m, φ (k + 1) = ∑ k : ZMod m, φ k :=
          Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) φ
        rw [hcast_sum, hterm, Finset.sum_sub_distrib, hshift, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ) n).mp hsum_zmod
    rcases hdvd with ⟨q, hq⟩
    have hq' : homWind φ = q := by
      rw [homWind_def, hq]
      exact Int.mul_ediv_cancel_left q (by omega)
    rw [hq, hq', mul_comm]
  have hle1 : ∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) ≤ 1 := fun i ↦ by
    rcases hinc.1 i with h | h <;> omega
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    have hall1 : ∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) = 1 := fun i ↦
      (hinc.1 i).resolve_right (hnone i)
    have hsum : homIncrease φ = (m : ℤ) := by
      rw [homIncrease_def]
      calc ∑ i : ZMod m, cycleStepSign (φ i) (φ (i + 1))
          = ∑ _i : ZMod m, (1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ hall1 i
        _ = (m : ℤ) := by simp
    exact hne (hsum.symm.trans hmul)
  · intro heq i
    have hsum_m : homIncrease φ = (m : ℤ) := hmul.trans heq.symm
    by_contra hne
    have h0 : cycleStepSign (φ i) (φ (i + 1)) = 0 :=
      (hinc.1 i).resolve_left fun h ↦ hne (succ_of_cycleStepSign_eq_one hn φ i h)
    have herase := Finset.add_sum_erase Finset.univ
      (fun k ↦ cycleStepSign (φ k) (φ (k + 1))) (Finset.mem_univ i)
    have hrest : ∑ k ∈ Finset.univ.erase i, cycleStepSign (φ k) (φ (k + 1)) ≤
        ((Finset.univ.erase i).card : ℤ) := by
      calc ∑ k ∈ Finset.univ.erase i, cycleStepSign (φ k) (φ (k + 1))
          ≤ ∑ _k ∈ Finset.univ.erase i, (1 : ℤ) :=
            Finset.sum_le_sum fun k _ ↦ hle1 k
        _ = ((Finset.univ.erase i).card : ℤ) := by simp
    have hcard : (Finset.univ.erase i : Finset (ZMod m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ZMod.card]
    have hsum_lt : homIncrease φ < (m : ℤ) := by
      rw [homIncrease_def, ← herase, h0, zero_add]
      have hm_pos : 1 ≤ m := NeZero.pos m
      omega
    omega

/-- **Lemma 2.6 Part (2) (stationary-edge form)**: For any non-contractible
reflexive cycle `D` (`4 ≤ n` or directed `3`-cycle), if `φ` is increasing and has at least one
stationary edge (`∃ j, cycleStepSign (φ j) (φ (j + 1)) = 0`), and `φ ~ φ'` is a non-refinable up
edge of `homGraph C D`, then:
- `φ` is constant on `T = neqSet φ φ'`,
- `φ ~ φ'` is a one-step up edge (`IsOneStepUpEdge φ φ'`), and
- if `C` is oriented (`∀ i, x i ≠ .sym`), then `T` is a singleton `{a}`. -/
theorem lemma_2_6_refine_part2_of_stationary {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (_hnc : IsNonContractibleCycle (reflexiveCycle n y))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ)
    (hstat : ∃ j : ZMod m, cycleStepSign (φ j) (φ (j + 1)) = 0)
    (hup : IsUpEdge φ φ')
    (hnonref : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ φ' ∨
                IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ' φ) :
    (∃ d : ZMod n, ∀ u ∈ neqSet φ φ', φ u = d) ∧
    IsOneStepUpEdge φ φ' ∧
    ((∀ i : ZMod m, x i ≠ .sym) → ∃ a : ZMod m, neqSet φ φ' = {a}) := by
  obtain ⟨⟨d, hd⟩, ⟨a, len, hlen1, hlen_lt, hmem⟩, hsing⟩ :=
    constant_on_neqSet_of_stationary hm hn hinc hstat hup hnonref
  refine ⟨⟨d, hd⟩, ⟨hup, a, len, d, hlen1, le_of_lt hlen_lt, fun i ↦ ?_, fun k hk ↦ ?_⟩, hsing⟩
  · constructor
    · intro hi
      have h1 : i ∈ neqSet φ φ' := (hmem i).mpr hi
      exact h1.symm
    · intro hneq
      exact (hmem i).mp hneq.symm
  · have hi_mem : ((a : ZMod m) + (k : ZMod m)) ∈ neqSet φ φ' := (hmem _).mpr ⟨k, hk, rfl⟩
    have hval := hd _ hi_mem
    exact ⟨hval, by rw [neqSet_up_step hup ⟨_, hi_mem⟩, hval]⟩

/-- **Lemma 2.6 Part (2) (non-saturated wind form)**: When `φ` is
increasing and `(m : ℤ) ≠ homWind φ * n` (so `φ` necessarily has a stationary edge), every
non-refinable up edge `φ ~ φ'` moves a monochromatic interval `T = neqSet φ φ'` (`IsOneStepUpEdge`),
and `|T| = 1` whenever `C` is oriented. -/
theorem lemma_2_6_refine_part2_of_ne_mul {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : IsNonContractibleCycle (reflexiveCycle n y))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ) (hmul : (m : ℤ) ≠ homWind φ * (n : ℤ))
    (hup : IsUpEdge φ φ')
    (hnonref : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ φ' ∨
                IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ' φ) :
    (∃ d : ZMod n, ∀ u ∈ neqSet φ φ', φ u = d) ∧
    IsOneStepUpEdge φ φ' ∧
    ((∀ i : ZMod m, x i ≠ .sym) → ∃ a : ZMod m, neqSet φ φ' = {a}) :=
  lemma_2_6_refine_part2_of_stationary hm hn hnc hinc
    ((exists_stationary_or_all_inc hn hinc).1 hmul) hup hnonref

/-- **Lemma 2.6 Part (2) (wind-`1` corollary)**: Specialization of
`lemma_2_6_refine_part2_of_ne_mul` to `m > n` and `homWind φ = 1`. -/
theorem lemma_2_6_refine_part2_wind_one {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hlt : n < m)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : IsNonContractibleCycle (reflexiveCycle n y))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ) (hw : homWind φ = 1)
    (hup : IsUpEdge φ φ')
    (hnonref : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ φ' ∨
                IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ' φ) :
    (∃ d : ZMod n, ∀ u ∈ neqSet φ φ', φ u = d) ∧
    IsOneStepUpEdge φ φ' ∧
    ((∀ i : ZMod m, x i ≠ .sym) → ∃ a : ZMod m, neqSet φ φ' = {a}) :=
  lemma_2_6_refine_part2_of_stationary hm hn hnc hinc
    (exists_stationary_of_homWind_one_of_lt hn hlt hinc hw) hup hnonref

/-- **Lemma 2.6 Part (2) (sharp dichotomy for `m > n`, `main.tex:445`)**:
For all `m > n ≥ 3`, non-contractible `D`, increasing `φ`, and non-refinable up edge `φ ~ φ'`
in `homGraph C D` (with zero extra `homWind` restriction):
1. Whenever `(m : ℤ) ≠ homWind φ * n` (e.g., `homWind φ = 1`, or whenever `φ` has a stationary
   edge), `φ` is constant on `T = neqSet φ φ'`, `IsOneStepUpEdge φ φ'` holds, and `T` is a
   singleton `{a}` whenever `C` is oriented.
2. Whenever `(m : ℤ) = homWind φ * n` (the `w ≥ 2`, `m = w * n` case missed at `main.tex:488`,
   witnessed by `lemma_2_6_refine_literal_part2_refuted_oriented`), `D` is symmetric,
   `T = Set.univ`, and `C` is directed (`∀ i, x i = .bwd` if `φ → φ'`, `∀ i, x i = .fwd` if
   `φ' → φ`). -/
theorem lemma_2_6_refine_part2_repaired {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (_hlt : n < m)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : IsNonContractibleCycle (reflexiveCycle n y))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ)
    (hup : IsUpEdge φ φ')
    (hnonref : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ φ' ∨
                IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ' φ) :
    (((m : ℤ) ≠ homWind φ * (n : ℤ)) →
      (∃ d : ZMod n, ∀ u ∈ neqSet φ φ', φ u = d) ∧
      IsOneStepUpEdge φ φ' ∧
      ((∀ i : ZMod m, x i ≠ .sym) → ∃ a : ZMod m, neqSet φ φ' = {a})) ∧
    (((m : ℤ) = homWind φ * (n : ℤ)) →
      (∀ j : ZMod n, y j = .sym) ∧
      neqSet φ φ' = Set.univ ∧
      ((homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ' → ∀ i : ZMod m, x i = .bwd) ∧
      ((homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ' φ → ∀ i : ZMod m, x i = .fwd)) :=
  ⟨fun hmul ↦ lemma_2_6_refine_part2_of_ne_mul hm hn hnc hinc hmul hup hnonref,
   fun heq ↦ lemma_2_6_refine_of_all_inc hm hn hnc
     ((exists_stationary_or_all_inc hn hinc).2 heq) hup⟩

end Papers.arxiv_2501_01599
