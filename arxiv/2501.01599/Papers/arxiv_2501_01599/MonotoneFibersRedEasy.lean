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

public import Papers.arxiv_2501_01599.MonotoneFibersOrder
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Inter-Fiber One-Step Up Transition (`Fact 3.6`)

This helper module for `MonotoneFibers.lean` proves `fact_3_6_mon_red_easy`
(`\label{MonRedEasyWay}`, `main.tex:571-573`): there is a monotone one-step up edge from `Φ_i^M`
in `Mon_1(C, D; i)` to `Mon_1(C, D; i + 1)` if and only if `σ^i(D) y_i ≤* C`, strictly inside
`namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private theorem fact_3_6_mon_red_easy_fwd {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (i : ZMod n)
    (hne : Nonempty (SelectionSubword x y 1 i))
    (φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (hup' : IsOneStepUpEdge (phiMax hm hn x y i hne) φ')
    (hinc' : IsIncreasingHom φ') (_hw' : homWind φ' = 1) (hz' : φ' 0 = i + 1) :
    SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m)) := by
  classical
  let αM := selMin hne
  let Φ := phiMax hm hn x y i hne
  have hm_pos : 0 < m := NeZero.pos m
  have hn_pos : 0 < n := NeZero.pos n
  have h1n_pos : 0 < 1 * n := by omega
  rcases hup' with ⟨_hup, a, len, d, hlen1, hlenm, hsupp, hvals⟩
  have h0_mem : ∃ k < len, (0 : ZMod m) = (a : ZMod m) + (k : ZMod m) := by
    rw [hsupp 0]
    change φ' 0 ≠ Φ 0
    rw [hz', show Φ 0 = i from homOfSelection_zero hm hn (le_refl 1) i αM]
    exact (zmod_ne_add_one (by omega) i).symm
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := h0_mem
  have hd_eq : d = i := by
    have := (hvals k₀ hk₀).1
    rw [← Nat.cast_add, Nat.cast_add, ← hk₀_eq] at this
    have hΦ0 : Φ 0 = i := homOfSelection_zero hm hn (le_refl 1) i αM
    rw [← hΦ0, this]
  have hlen_lt_m : len < m := by
    by_contra hge
    have hlen_eq : len = m := by omega
    have hall_i : ∀ u : ZMod m, Φ u = d := by
      intro u
      have hu_mem : ∃ k < len, u = (a : ZMod m) + (k : ZMod m) := by
        refine ⟨(u - (a : ZMod m)).val, ?_, ?_⟩
        · rw [hlen_eq]; exact ZMod.val_lt _
        · rw [ZMod.natCast_zmod_val]; ring
      obtain ⟨k, hk, rfl⟩ := hu_mem
      simpa [Nat.cast_add] using (hvals k hk).1
    have hinc_phi : homIncrease Φ = 0 := by
      rw [homIncrease_def]
      exact Finset.sum_eq_zero fun u _ ↦ by rw [hall_i u, hall_i (u + 1), cycleStepSign_self hn]
    have hw_phi := homOfSelection_homIncrease hm hn (le_refl 1) i αM
    change homIncrease Φ = ((1 * n : ℕ) : ℤ) at hw_phi
    omega
  subst hd_eq
  let bZ : ZMod m := (a : ZMod m) - 1
  have hbZ_not : ¬ ∃ k < len, bZ = (a : ZMod m) + (k : ZMod m) := by
    rintro ⟨k, hk, h⟩
    have h1 : ((k + 1 : ℕ) : ZMod m) = 0 := by
      have : (a : ZMod m) + ((k + 1 : ℕ) : ZMod m) = (a : ZMod m) + 0 := by
        calc (a : ZMod m) + ((k + 1 : ℕ) : ZMod m)
            = (a : ZMod m) + (k : ZMod m) + 1 := by push_cast; ring
          _ = bZ + 1 := by rw [← h]
          _ = (a : ZMod m) + 0 := by simp [bZ]
      exact add_left_cancel this
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hΦ_bZ : Φ bZ = d := by
    have hφ'_bZ : φ' bZ = Φ bZ := by
      have hnot : ¬ (φ' bZ ≠ Φ bZ) := (hsupp bZ).not.mp hbZ_not
      push Not at hnot
      exact hnot
    have ha_eq : bZ + 1 = (a : ZMod m) := by simp [bZ]
    have hφ'_a : φ' (a : ZMod m) = d + 1 := by simpa using (hvals 0 (by omega)).2
    have hstep_Φ := (homOfSelection_isIncreasingHom hm hn (le_refl 1) d αM).1 bZ
    have hstep_φ' := hinc'.1 bZ
    change cycleStepSign (Φ bZ) (Φ (bZ + 1)) = 1 ∨
      cycleStepSign (Φ bZ) (Φ (bZ + 1)) = 0 at hstep_Φ
    change cycleStepSign (φ' bZ) (φ' (bZ + 1)) = 1 ∨
      cycleStepSign (φ' bZ) (φ' (bZ + 1)) = 0 at hstep_φ'
    have hΦ_a : Φ (bZ + 1) = d := by rw [ha_eq]; simpa using (hvals 0 (by omega)).1
    have hφ'_a' : φ' (bZ + 1) = d + 1 := by rw [ha_eq]; exact hφ'_a
    have hΦ_cases : Φ (bZ + 1) = Φ bZ + 1 ∨ Φ (bZ + 1) = Φ bZ :=
      hstep_Φ.elim (fun h ↦ .inl (succ_of_cycleStepSign_eq_one hn Φ bZ h))
        (fun h ↦ .inr (eq_of_cycleStepSign_eq_zero hn Φ bZ h))
    have hφ'_cases : φ' (bZ + 1) = φ' bZ + 1 ∨ φ' (bZ + 1) = φ' bZ :=
      hstep_φ'.elim (fun h ↦ .inl (succ_of_cycleStepSign_eq_one hn φ' bZ h))
        (fun h ↦ .inr (eq_of_cycleStepSign_eq_zero hn φ' bZ h))
    rcases hΦ_cases with h1 | h2
    · rw [hΦ_a] at h1
      rcases hφ'_cases with h3 | h4
      · rw [hφ'_a', hφ'_bZ] at h3
        have heq2 : d = d + 1 := by
          calc d = Φ bZ + 1 := h1
            _ = d + 1 := by rw [← h3]
        exact absurd heq2 (zmod_ne_add_one (by omega) d)
      · rw [hφ'_a', hφ'_bZ] at h4
        have h20 : d = d + 2 := by
          calc d = Φ bZ + 1 := h1
            _ = (d + 1) + 1 := by rw [← h4]
            _ = d + 2 := by ring
        exact absurd h20 (zmod_ne_add_two hn d)
    · rw [← h2, hΦ_a]
  have hΦ_lt_at_mid : ∀ u : ZMod m, (αM.1 ⟨0, h1n_pos⟩).val < u.val →
      u.val ≤ (αM.1 ⟨1 * n - 1, by omega⟩).val → Φ u ≠ d := by
    intro u hu1 hu2 hEq
    have hc_pos : 0 < (Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val).card :=
      Finset.card_pos.mpr ⟨⟨0, h1n_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
    have hc_lt : (Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val).card < n := by
      have hsub : (Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val) ⊆
          (Finset.univ.erase ⟨1 * n - 1, by omega⟩) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
        rw [heq] at ht; omega
      have hle_c := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at hle_c
      omega
    have hc_mod :
        ((Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val).card : ZMod n) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc_lt, ZMod.val_zero] at hv
      omega
    have hΦ_eq :
        Φ u = d + ((Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val).card :
          ZMod n) := rfl
    rw [hΦ_eq] at hEq
    exact hc_mod (by simpa using hEq)
  have hle_bZ : (y d).leStar (x bZ) := by
    have hφ'_bZ : φ' bZ = d := by
      have hne_b : ¬ (φ' bZ ≠ Φ bZ) := (hsupp bZ).not.mp hbZ_not
      push Not at hne_b
      rw [hne_b, hΦ_bZ]
    have hφ'_a : φ' (bZ + 1) = d + 1 := by
      have ha_eq : bZ + 1 = (a : ZMod m) := by simp [bZ]
      rw [ha_eq]; simpa using (hvals 0 (by omega)).2
    have hstep := edge_leStar_of_inc_step hm hn φ' bZ (by rw [hφ'_bZ, hφ'_a])
    rwa [hφ'_bZ] at hstep
  have hbZ_gt_last : (αM.1 ⟨1 * n - 1, by omega⟩).val < bZ.val := by
    by_contra hnot
    push Not at hnot
    have hle_0 : bZ.val ≤ (αM.1 ⟨0, h1n_pos⟩).val := by
      by_contra hgt
      exact hΦ_lt_at_mid bZ (by omega) hnot hΦ_bZ
    have hlt_0 : bZ.val < (αM.1 ⟨0, h1n_pos⟩).val := by
      rcases eq_or_lt_of_le hle_0 with heq | hlt'
      · have hstepΦ :=
          homOfSelection_step_val hm hn (le_refl 1) d αM ⟨bZ.val, ZMod.val_lt bZ⟩
        have hcast_bZ : ((⟨bZ.val, ZMod.val_lt bZ⟩ : Fin m).val : ZMod m) = bZ :=
          ZMod.natCast_zmod_val bZ
        rw [hcast_bZ] at hstepΦ
        change cycleStepSign (Φ bZ) (Φ (bZ + 1)) = _ at hstepΦ
        have hhex : ∃ t : Fin (1 * n), αM.1 t = ⟨bZ.val, ZMod.val_lt bZ⟩ :=
          ⟨⟨0, h1n_pos⟩, Fin.ext heq.symm⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hhex hn)] at hstepΦ
        have hΦ1 := succ_of_cycleStepSign_eq_one hn Φ bZ hstepΦ
        have ha_eq : bZ + 1 = (a : ZMod m) := by simp [bZ]
        have hΦa : Φ (bZ + 1) = d := by rw [ha_eq]; simpa using (hvals 0 (by omega)).1
        rw [hΦa, hΦ_bZ] at hΦ1
        exact absurd hΦ1 (zmod_ne_add_one (by omega) d)
      · exact hlt'
    let f0 : Fin (1 * n) → Fin m :=
      fun t ↦ if t = ⟨0, h1n_pos⟩ then ⟨bZ.val, ZMod.val_lt bZ⟩ else αM.1 t
    have hsm0 : StrictMono f0 := by
      intro u v huv
      simp only [f0]
      split_ifs with hu hv hv
      · rw [hu, hv] at huv; exact absurd rfl (ne_of_lt huv)
      · rw [hu] at huv
        exact lt_trans (Fin.lt_def.mpr hlt_0) (αM.1.strictMono huv)
      · rw [hv] at huv
        have hlt0 : u.val < 0 := huv
        omega
      · exact αM.1.strictMono huv
    let α0 : SelectionSubword x y 1 d :=
      ⟨OrderEmbedding.ofStrictMono f0 hsm0, fun t ↦ by
        change (repeatStr 1 (shiftStr d y) t).leStar (x ((f0 t).val : ZMod m))
        simp only [f0]
        split_ifs with ht
        · rw [ht, repeatStr_apply, shiftStr_apply]
          simpa [ZMod.natCast_zmod_val] using hle_bZ
        · exact αM.2 t⟩
    have hle_min := selMin_le hne α0 ⟨0, h1n_pos⟩
    change (αM.1 ⟨0, h1n_pos⟩).val ≤ bZ.val at hle_min
    omega
  let g : Fin (1 * n + 1) → Fin m := fun t ↦
    if ht : t.val < 1 * n then αM.1 ⟨t.val, ht⟩ else ⟨bZ.val, ZMod.val_lt bZ⟩
  have hg_sm : StrictMono g := by
    intro u v huv
    have huv' : u.val < v.val := huv
    simp only [g]
    split_ifs with hu hv hv
    · exact αM.1.strictMono (Fin.lt_def.mpr huv')
    · have hle_last : (αM.1 ⟨u.val, hu⟩).val ≤ (αM.1 ⟨1 * n - 1, by omega⟩).val := by
        by_cases hu_last : u.val = 1 * n - 1
        · have heq : (⟨u.val, hu⟩ : Fin (1 * n)) = ⟨1 * n - 1, by omega⟩ := Fin.ext hu_last
          rw [heq]
        · have hlt_idx : (⟨u.val, hu⟩ : Fin (1 * n)) < ⟨1 * n - 1, by omega⟩ :=
            Fin.lt_def.mpr (by dsimp; omega)
          exact le_of_lt (Fin.lt_def.mp (αM.1.strictMono hlt_idx))
      refine Fin.lt_def.mpr ?_
      dsimp
      omega
    · omega
    · have hu' := u.isLt; have hv' := v.isLt; omega
  refine ⟨OrderEmbedding.ofStrictMono g hg_sm, fun t ↦ ?_⟩
  change (repeatStrPlusOne 1 y d t).leStar (x ((g t).val : ZMod m))
  rw [repeatStrPlusOne_apply]
  simp only [g]
  split_ifs with ht
  · have hα := αM.2 ⟨t.val, ht⟩
    rwa [repeatStr_apply, shiftStr_apply] at hα
  · have ht_eq : t.val = 1 * n := by have := t.isLt; omega
    have hmod : ((t.val : ℕ) : ZMod n) = 0 := by rw [ht_eq]; simp
    rw [hmod, add_zero]
    simpa [ZMod.natCast_zmod_val] using hle_bZ

private theorem fact_3_6_mon_red_easy_bwd {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (i : ZMod n)
    (hne : Nonempty (SelectionSubword x y 1 i))
    (hsub : SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m))) :
    ∃ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      IsOneStepUpEdge (phiMax hm hn x y i hne) φ' ∧
      IsIncreasingHom φ' ∧ homWind φ' = 1 ∧ φ' 0 = i + 1 := by
  classical
  let αM := selMin hne
  let Φ := phiMax hm hn x y i hne
  have hm_pos : 0 < m := NeZero.pos m
  have hn_pos : 0 < n := NeZero.pos n
  have h1n_pos : 0 < 1 * n := by omega
  rcases hsub with ⟨β, hβ⟩
  have hα0_sm : StrictMono (fun t : Fin (1 * n) ↦ β ⟨t.val, by omega⟩) :=
    fun a b hab ↦ β.strictMono (Fin.lt_def.mpr hab)
  let α0 : SelectionSubword x y 1 i :=
    ⟨OrderEmbedding.ofStrictMono _ hα0_sm, fun t ↦ by
      have hbt := hβ ⟨t.val, by omega⟩
      rw [repeatStrPlusOne_apply] at hbt
      change (repeatStr 1 (shiftStr i y) t).leStar (x ((β ⟨t.val, by omega⟩).val : ZMod m))
      rwa [repeatStr_apply, shiftStr_apply]⟩
  have hαM_le_α0 : ∀ t : Fin (1 * n), αM.1 t ≤ α0.1 t := selMin_le hne α0
  let b := (β ⟨1 * n, by omega⟩).val
  have hb_gt_last : (αM.1 ⟨1 * n - 1, by omega⟩).val < b := by
    have hle_last := Fin.le_def.mp (hαM_le_α0 ⟨1 * n - 1, by omega⟩)
    have hlt_β := Fin.lt_def.mp (β.strictMono
      (Fin.lt_def.mpr (by change 1 * n - 1 < 1 * n; omega :
        (⟨1 * n - 1, by omega⟩ : Fin (1 * n + 1)) < ⟨1 * n, by omega⟩)))
    change (αM.1 ⟨1 * n - 1, by omega⟩).val ≤ (β ⟨1 * n - 1, by omega⟩).val at hle_last
    omega
  have hle_b : (y i).leStar (x (b : ZMod m)) := by
    have hbt := hβ ⟨1 * n, by omega⟩
    rw [repeatStrPlusOne_apply] at hbt
    have hmod : ((1 * n : ℕ) : ZMod n) = 0 := by simp
    rw [hmod, add_zero] at hbt
    exact hbt
  let f' : Fin (1 * n) → Fin m := fun t ↦
    if ht : t.val + 1 < 1 * n then αM.1 ⟨t.val + 1, ht⟩ else ⟨b, (β ⟨1 * n, by omega⟩).isLt⟩
  have hf'_sm : StrictMono f' := by
    intro u v huv
    have huv' : u.val < v.val := huv
    simp only [f']
    split_ifs with hu hv hv
    · exact αM.1.strictMono (Fin.lt_def.mpr (by change u.val + 1 < v.val + 1; omega))
    · have hle_last : (αM.1 ⟨u.val + 1, hu⟩).val ≤ (αM.1 ⟨1 * n - 1, by omega⟩).val := by
        by_cases hu_eq : u.val + 1 = 1 * n - 1
        · have heq : (⟨u.val + 1, hu⟩ : Fin (1 * n)) = ⟨1 * n - 1, by omega⟩ := Fin.ext hu_eq
          rw [heq]
        · have hlt_idx : (⟨u.val + 1, hu⟩ : Fin (1 * n)) < ⟨1 * n - 1, by omega⟩ :=
            Fin.lt_def.mpr (by dsimp; omega)
          exact le_of_lt (Fin.lt_def.mp (αM.1.strictMono hlt_idx))
      refine Fin.lt_def.mpr ?_
      dsimp
      omega
    · omega
    · have hu' := u.isLt; have hv' := v.isLt; omega
  let α' : SelectionSubword x y 1 (i + 1) :=
    ⟨OrderEmbedding.ofStrictMono f' hf'_sm, fun t ↦ by
      change (repeatStr 1 (shiftStr (i + 1) y) t).leStar (x ((f' t).val : ZMod m))
      rw [repeatStr_apply, shiftStr_apply]
      simp only [f']
      split_ifs with ht
      · have hα := αM.2 ⟨t.val + 1, ht⟩
        rw [repeatStr_apply, shiftStr_apply] at hα
        convert hα using 2
        push_cast; ring
      · have ht_eq : t.val = 1 * n - 1 := by have := t.isLt; omega
        have hmod : (i + 1 + (t.val : ZMod n)) = i := by
          rw [ht_eq]
          have h1n : ((1 * n - 1 : ℕ) : ZMod n) + 1 = ((1 * n : ℕ) : ZMod n) := by
            have h1n' : (1 * n - 1) + 1 = 1 * n := by omega
            calc ((1 * n - 1 : ℕ) : ZMod n) + 1
                = ((1 * n - 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
              _ = ((1 * n : ℕ) : ZMod n) := by rw [h1n']
          calc i + 1 + ((1 * n - 1 : ℕ) : ZMod n)
              = i + (((1 * n - 1 : ℕ) : ZMod n) + 1) := by ring
            _ = i + ((1 * n : ℕ) : ZMod n) := by rw [h1n]
            _ = i := by simp
        rw [hmod]
        exact hle_b⟩
  let φ' := homOfSelection hm hn (le_refl 1) (i + 1) α'
  let a0 := (αM.1 ⟨0, h1n_pos⟩).val
  let len := (m - 1 - b) + (a0 + 1)
  have ha0_lt_b : a0 < b := by
    have hle_last : a0 ≤ (αM.1 ⟨1 * n - 1, by omega⟩).val := by
      by_cases h1 : 1 * n - 1 = 0
      · have heq0 : (⟨1 * n - 1, by omega⟩ : Fin (1 * n)) = ⟨0, h1n_pos⟩ := Fin.ext h1
        rw [heq0]
      · exact le_of_lt (Fin.lt_def.mp (αM.1.strictMono (Fin.lt_def.mpr (by
          change 0 < 1 * n - 1; omega))))
    omega
  have hlen1 : 1 ≤ len := by omega
  have hlenm : len ≤ m := by have := (β ⟨1 * n, by omega⟩).isLt; omega
  have hb_lt_m : b < m := (β ⟨1 * n, by omega⟩).isLt
  have h_card_diff : ∀ u : ZMod m,
      (u.val ≤ a0 → (Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val).card = 0 ∧
        (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card = 0) ∧
      (a0 < u.val ∧ u.val ≤ b →
        (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card + 1 =
        (Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val).card) ∧
      (b < u.val → (Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val).card =
          1 * n ∧
        (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card = 1 * n) := by
    intro u
    refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun hu ↦ ?_, fun hu ↦ ⟨?_, ?_⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      have h0 : a0 ≤ (αM.1 t).val := by
        rcases eq_or_lt_of_le (Nat.zero_le t.val) with ht0 | ht_pos
        · have : t = ⟨0, h1n_pos⟩ := Fin.ext ht0.symm; rw [this]
        · exact le_of_lt (Fin.lt_def.mp (αM.1.strictMono (Fin.lt_def.mpr ht_pos)))
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      change ¬ (f' t).val < u.val
      simp only [f']
      split_ifs with ht
      · have h0 : a0 < (αM.1 ⟨t.val + 1, ht⟩).val :=
          Fin.lt_def.mp (αM.1.strictMono (Fin.lt_def.mpr (by
            change 0 < t.val + 1; omega)))
        omega
      · change ¬ b < u.val; omega
    · let S_M := Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val
      let S' := Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val
      have h0_mem : (⟨0, h1n_pos⟩ : Fin (1 * n)) ∈ S_M := by
        simp only [S_M, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hu.1
      have hlt_of_mem_S' : ∀ t ∈ S', t.val + 1 < 1 * n := by
        intro t ht
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at ht
        change (f' t).val < u.val at ht
        simp only [f'] at ht
        split_ifs at ht with ht1
        · exact ht1
        · exfalso; change b < u.val at ht; omega
      have hcard_bij : S'.card = (S_M.erase ⟨0, h1n_pos⟩).card := by
        refine Finset.card_bij (fun t _ ↦ if ht : t.val + 1 < 1 * n then
            ⟨t.val + 1, ht⟩ else ⟨0, h1n_pos⟩) ?_ ?_ ?_
        · intro t ht
          have ht1 := hlt_of_mem_S' t ht
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at ht
          change (f' t).val < u.val at ht
          simp only [f', ht1, ↓reduceDIte] at ht
          simp only [ht1, ↓reduceDIte]
          rw [Finset.mem_erase]
          refine ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
          simpa [S_M] using ht
        · intro t₁ ht₁ t₂ ht₂ hEq
          have h1 := hlt_of_mem_S' t₁ ht₁
          have h2 := hlt_of_mem_S' t₂ ht₂
          simp only [h1, h2, ↓reduceDIte] at hEq
          exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
        · intro s hs
          rw [Finset.mem_erase] at hs
          have hs_pos : 0 < s.val := by
            rcases Nat.eq_zero_or_pos s.val with h0 | hpos
            · exact absurd (Fin.ext h0) hs.1
            · exact hpos
          have hs_mem : (αM.1 s).val < u.val := by
            simpa [S_M] using hs.2
          have ht1 : (⟨s.val - 1, by omega⟩ : Fin (1 * n)).val + 1 < 1 * n := by
            dsimp; omega
          refine ⟨⟨s.val - 1, by omega⟩, ?_, ?_⟩
          · simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
            change (f' ⟨s.val - 1, by omega⟩).val < u.val
            simp only [f', ht1, ↓reduceDIte]
            have hmk : (⟨(⟨s.val - 1, by omega⟩ : Fin (1 * n)).val + 1, ht1⟩ : Fin (1 * n)) =
                s := by
              ext; dsimp; omega
            rwa [hmk]
          · simp only [ht1, ↓reduceDIte]
            ext; dsimp; omega
      rw [hcard_bij, Finset.card_erase_add_one h0_mem]
    · have huniv : (Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val) =
          Finset.univ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hle_last : (αM.1 t).val ≤ (αM.1 ⟨1 * n - 1, by omega⟩).val := by
          by_cases ht : t.val = 1 * n - 1
          · have heqt : t = ⟨1 * n - 1, by omega⟩ := Fin.ext ht
            rw [heqt]
          · have hlt_idx : t < ⟨1 * n - 1, by omega⟩ :=
              Fin.lt_def.mpr (by dsimp; omega)
            exact le_of_lt (Fin.lt_def.mp (αM.1.strictMono hlt_idx))
        omega
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · have huniv : (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val) =
          Finset.univ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        change (f' t).val < u.val
        simp only [f']
        split_ifs with ht
        · have hle_last : (αM.1 ⟨t.val + 1, ht⟩).val ≤ (αM.1 ⟨1 * n - 1, by omega⟩).val := by
            by_cases h1 : t.val + 1 = 1 * n - 1
            · have heqt : (⟨t.val + 1, ht⟩ : Fin (1 * n)) = ⟨1 * n - 1, by omega⟩ := Fin.ext h1
              rw [heqt]
            · have hlt_idx : (⟨t.val + 1, ht⟩ : Fin (1 * n)) < ⟨1 * n - 1, by omega⟩ :=
                Fin.lt_def.mpr (by dsimp; omega)
              exact le_of_lt (Fin.lt_def.mp (αM.1.strictMono hlt_idx))
          omega
        · exact hu
      rw [huniv, Finset.card_univ, Fintype.card_fin]
  have h_in : ∀ k < len,
      Φ ((b + 1 + k : ℕ) : ZMod m) = i ∧ φ' ((b + 1 + k : ℕ) : ZMod m) = i + 1 := by
    intro k hk
    let u : ZMod m := ((b + 1 + k : ℕ) : ZMod m)
    by_cases hk1 : b + 1 + k < m
    · have hu_gt : b < u.val := by
        have : u.val = b + 1 + k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk1]
        omega
      have hM := (h_card_diff u).2.2 hu_gt
      have hzero1n : ((1 * n : ℕ) : ZMod n) = 0 := by simp
      constructor
      · change i + ((Finset.univ.filter fun t : Fin (1 * n) ↦
          (αM.1 t).val < u.val).card : ZMod n) = i
        rw [hM.1, hzero1n, add_zero]
      · change (i + 1) + ((Finset.univ.filter fun t : Fin (1 * n) ↦
          (α'.1 t).val < u.val).card : ZMod n) = i + 1
        rw [hM.2, hzero1n, add_zero]
    · have hge_m : m ≤ b + 1 + k := by omega
      let k' := b + 1 + k - m
      have hk'_le : k' ≤ a0 := by omega
      have hk'_lt : k' < m := by omega
      have hu_eq : u = (k' : ZMod m) := by
        have hadd : b + 1 + k = m + k' := by omega
        calc u = ((b + 1 + k : ℕ) : ZMod m) := rfl
          _ = ((m + k' : ℕ) : ZMod m) := by rw [hadd]
          _ = (k' : ZMod m) := by push_cast; simp
      have hu_le : u.val ≤ a0 := by
        rw [hu_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hk'_lt]
        exact hk'_le
      have hM := (h_card_diff u).1 hu_le
      constructor
      · change i + ((Finset.univ.filter fun t : Fin (1 * n) ↦
          (αM.1 t).val < u.val).card : ZMod n) = i
        rw [hM.1, Nat.cast_zero, add_zero]
      · change (i + 1) + ((Finset.univ.filter fun t : Fin (1 * n) ↦
          (α'.1 t).val < u.val).card : ZMod n) = i + 1
        rw [hM.2, Nat.cast_zero, add_zero]
  have h_out : ∀ u : ZMod m,
      (¬ ∃ k < len, u = ((b + 1 : ℕ) : ZMod m) + (k : ZMod m)) → φ' u = Φ u := by
    intro u hnot
    have hu_mid : a0 < u.val ∧ u.val ≤ b := by
      constructor
      · by_contra hle
        push Not at hle
        apply hnot
        refine ⟨(m - 1 - b) + u.val, by omega, ?_⟩
        have hsum : (b + 1) + ((m - 1 - b) + u.val) = m + u.val := by omega
        calc u = (u.val : ZMod m) := (ZMod.natCast_zmod_val u).symm
          _ = ((m + u.val : ℕ) : ZMod m) := by push_cast; simp
          _ = (((b + 1) + ((m - 1 - b) + u.val) : ℕ) : ZMod m) := by rw [← hsum]
          _ = ((b + 1 : ℕ) : ZMod m) + (((m - 1 - b) + u.val : ℕ) : ZMod m) := by
            push_cast; ring
      · by_contra hgt
        push Not at hgt
        apply hnot
        have hu_lt : u.val < m := ZMod.val_lt u
        refine ⟨u.val - (b + 1), by omega, ?_⟩
        have hsum : (b + 1) + (u.val - (b + 1)) = u.val := by omega
        calc u = (u.val : ZMod m) := (ZMod.natCast_zmod_val u).symm
          _ = (((b + 1) + (u.val - (b + 1)) : ℕ) : ZMod m) := by rw [hsum]
          _ = ((b + 1 : ℕ) : ZMod m) + ((u.val - (b + 1) : ℕ) : ZMod m) := by
            push_cast; ring
    have hcard := (h_card_diff u).2.1 hu_mid
    dsimp only [φ', Φ]
    rw [phiMax_def, phiMaxWith_def, homOfSelection_apply, homOfSelection_apply]
    calc (i + 1) + ((Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card :
          ZMod n)
        = i + (((Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card +
            1 : ℕ) : ZMod n) := by push_cast; ring
      _ = i + ((Finset.univ.filter fun t : Fin (1 * n) ↦ (αM.1 t).val < u.val).card :
            ZMod n) := by rw [hcard]
  have hup := lemma_2_1_pushup (by omega) (by omega) Φ φ' (b + 1) len hlen1 hlenm i
    (fun k hk ↦ (h_in k hk).1) (fun k hk ↦ (h_in k hk).2) h_out
  exact ⟨φ', hup,
    homOfSelection_isIncreasingHom hm hn (le_refl 1) (i + 1) α',
    homOfSelection_homWind hm hn (le_refl 1) (i + 1) α',
    homOfSelection_zero hm hn (le_refl 1) (i + 1) α'⟩

/-- **Fact 3.6 (`\label{MonRedEasyWay}`, `main.tex:571-573`)**: There is a monotone one-step up
edge from `Φ_i^M` in `Mon_1(C, D; i)` to some map in `Mon_1(C, D; i + 1)` if and only if
`σ^i(D) y_i ≤* C` (`repeatStrPlusOne 1 y i`). -/
theorem fact_3_6_mon_red_easy {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (i : ZMod n)
    (hne : Nonempty (SelectionSubword x y 1 i)) :
    (∃ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      IsOneStepUpEdge (phiMax hm hn x y i hne) φ' ∧
      IsIncreasingHom φ' ∧ homWind φ' = 1 ∧ φ' 0 = i + 1) ↔
    SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m)) :=
  ⟨fun ⟨φ', hup, hinc', hw', hz'⟩ ↦ fact_3_6_mon_red_easy_fwd hm hn x y i hne φ' hup hinc' hw' hz',
   fun hsub ↦ fact_3_6_mon_red_easy_bwd hm hn x y i hne hsub⟩

end Papers.arxiv_2501_01599
