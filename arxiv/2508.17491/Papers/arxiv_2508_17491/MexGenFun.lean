module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E Andrews, Moshe Newman, "A
   Refinement of the Crank-Mex Theorem", arXiv:2508.17491, https://arxiv.org/abs/2508.17491,
   DOI: https://doi.org/10.1007/s11139-025-01236-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17491.Defs

import Papers.arxiv_2508_17491.WeightedProduct

/-!
# Combinatorial Generating Function for Odd Minimal Excludant

Proof that the bivariate generating function `mexGenFun z q` enumerates integer partitions with odd
minimal excludant (`oddMexCount n k`), graded by size `n` and parts `k` exceeding `1`
(`arXiv:2508.17491`, Section 2, Eq. `\label{2.1}`).

## Main declarations

* `Papers.arxiv_2508_17491.hasSum_mexGenFun`: combinatorial generating-function identity for
  `oddMexCount` and `mexGenFun` on `‖z‖ < 1`, `‖q‖ < 1`.

## Source correspondence

* `Crank-Mex_Theorem.tex` (`\label{section2}`, Eq. `\label{2.1}`): `hasSum_mexGenFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17491

open scoped BigOperators

/-! ### Combinatorial expansion of `mexGenFun` -/

private lemma sum_oddMexCount_mul_pow (n : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range (n + 1), (oddMexCount n k : ℂ) * z ^ k) =
      ∑ p : n.Partition, if Odd p.mex then z ^ nonOnePartsCount p else 0 := by
  classical
  rw [← sum_filter_nonOne_card_mul_pow n (fun p : n.Partition ↦ Odd p.mex) z]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [oddMexCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma mex_eq_one_iff_notMem {n : ℕ} (p : n.Partition) :
    p.mex = 1 ↔ 1 ∉ p.parts := by
  rw [Nat.Partition.mex_eq_iff, Multiset.count_eq_zero]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨Nat.one_pos, h, fun _ _ _ ↦ by omega⟩⟩

private lemma sum_Icc_one_two_mul_add_two (t : ℕ) :
    (Finset.Icc 1 (2 * t + 2)).val.sum = (t + 1) * (2 * t + 3) := by
  suffices h : ∑ i ∈ Finset.Icc 1 (2 * t + 2), i = (t + 1) * (2 * t + 3) by simpa using h
  induction t with
  | zero => decide
  | succ t ih =>
    have hIcc : Finset.Icc 1 (2 * (t + 1) + 2) =
        insert (2 * t + 4) (insert (2 * t + 3) (Finset.Icc 1 (2 * t + 2))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]; ring

private lemma Icc_val_le_iff {n : ℕ} (s : Finset ℕ) (p : n.Partition) :
    s.val ≤ p.parts ↔ ∀ a ∈ s, a ∈ p.parts := by
  rw [Multiset.le_iff_count]
  refine ⟨fun h a ha ↦ ?_, fun h a ↦ ?_⟩
  · have hs : s.val.count a = 1 := Multiset.count_eq_one_of_mem s.nodup ha
    have := h a
    exact Multiset.count_pos.mp (by omega)
  · by_cases ha : a ∈ s
    · rw [Multiset.count_eq_one_of_mem s.nodup ha]
      exact Multiset.count_pos.mpr (h a ha)
    · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _

private lemma mex_eq_odd_succ_iff (t : ℕ) {n : ℕ} (p : n.Partition) :
    p.mex = 2 * t + 3 ↔
      (Finset.Icc 1 (2 * t + 2)).val ≤ p.parts ∧ 2 * t + 3 ∉ p.parts := by
  rw [Nat.Partition.mex_eq_iff, Multiset.count_eq_zero, Icc_val_le_iff]
  refine ⟨fun ⟨_, hnot, hlt⟩ ↦ ⟨fun a ha ↦ Multiset.count_pos.mp
      (hlt a (Finset.mem_Icc.mp ha).1 (by have := (Finset.mem_Icc.mp ha).2; omega)), hnot⟩,
    fun ⟨hle, hnot⟩ ↦ ⟨by omega, hnot, fun a ha1 ha2 ↦
      Multiset.count_pos.mpr (hle a (Finset.mem_Icc.mpr ⟨ha1, by omega⟩))⟩⟩

private lemma le_of_mex_eq_odd_succ {t n : ℕ} {p : n.Partition} (hp : p.mex = 2 * t + 3) :
    (t + 1) * (2 * t + 3) ≤ n := by
  obtain ⟨hle, _⟩ := (mex_eq_odd_succ_iff t p).mp hp
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
  have hs := congrArg Multiset.sum hr
  rw [Multiset.sum_add, p.parts_sum, sum_Icc_one_two_mul_add_two] at hs
  omega

private lemma mex_odd_succ_sum_eq (t m : ℕ) (z : ℂ) :
    (∑ p : (m + (t + 1) * (2 * t + 3)).Partition,
        if p.mex = 2 * t + 3 then z ^ nonOnePartsCount p else 0) =
      z ^ (2 * t + 1) *
        ∑ γ : m.Partition, if 2 * t + 3 ∉ γ.parts then z ^ nonOnePartsCount γ else 0 := by
  classical
  let S : Multiset ℕ := (Finset.Icc 1 (2 * t + 2)).val
  have hS_sum : S.sum = (t + 1) * (2 * t + 3) := sum_Icc_one_two_mul_add_two t
  have hS_pos : ∀ a ∈ S, 0 < a := fun a ha ↦ by
    have ha' := (Finset.mem_Icc.mp (Finset.mem_val.mp ha)).1; omega
  have hS_not : 2 * t + 3 ∉ S := fun h ↦ by
    have h' := (Finset.mem_Icc.mp (Finset.mem_val.mp h)).2; omega
  have hS_gt1 : (S.filter (1 < ·)).card = 2 * t + 1 := by
    have hfin : (Finset.Icc 1 (2 * t + 2)).filter (1 < ·) = Finset.Icc 2 (2 * t + 2) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [show S.filter (1 < ·) = ((Finset.Icc 1 (2 * t + 2)).filter (1 < ·)).val from
      (Finset.filter_val _ _).symm, hfin]
    change (Finset.Icc 2 (2 * t + 2)).card = 2 * t + 1
    rw [Nat.card_Icc]; omega
  have hL : (∑ p : (m + (t + 1) * (2 * t + 3)).Partition,
      if p.mex = 2 * t + 3 then z ^ nonOnePartsCount p else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : (m + (t + 1) * (2 * t + 3)).Partition ↦
        p.mex = 2 * t + 3), z ^ nonOnePartsCount p := (Finset.sum_filter _ _).symm
  have hR : (∑ γ : m.Partition, if 2 * t + 3 ∉ γ.parts then z ^ nonOnePartsCount γ else 0) =
      ∑ γ ∈ Finset.univ.filter (fun γ : m.Partition ↦ 2 * t + 3 ∉ γ.parts),
        z ^ nonOnePartsCount γ := (Finset.sum_filter _ _).symm
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_bij (fun p hp ↦
    { parts := p.parts - S
      parts_pos := fun ha ↦
        p.parts_pos (Multiset.sub_le_self p.parts S |> Multiset.subset_of_le <| ha)
      parts_sum := by
        have hm := (mex_eq_odd_succ_iff t p).mp (Finset.mem_filter.mp hp).2
        have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hm.1)
        rw [Multiset.sum_add, p.parts_sum, hS_sum] at hs
        exact Nat.add_right_cancel hs }) ?_ ?_ ?_ ?_
  · intro p hp
    have hm := (mex_eq_odd_succ_iff t p).mp (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦
      hm.2 (Multiset.subset_of_le (Multiset.sub_le_self p.parts S) hmem)⟩
  · intro p₁ hp₁ p₂ hp₂ h
    have hm1 := (mex_eq_odd_succ_iff t p₁).mp (Finset.mem_filter.mp hp₁).2
    have hm2 := (mex_eq_odd_succ_iff t p₂).mp (Finset.mem_filter.mp hp₂).2
    have hparts : p₁.parts - S = p₂.parts - S := congrArg Nat.Partition.parts h
    apply Nat.Partition.ext
    rw [← Multiset.sub_add_cancel hm1.1, ← Multiset.sub_add_cancel hm2.1, hparts]
  · intro γ hγ
    have hγ_not : 2 * t + 3 ∉ γ.parts := (Finset.mem_filter.mp hγ).2
    let p : (m + (t + 1) * (2 * t + 3)).Partition :=
      { parts := γ.parts + S
        parts_pos := fun {a} ha ↦
          (Multiset.mem_add.mp ha).elim (fun h1 ↦ γ.parts_pos h1) (fun h2 ↦ hS_pos a h2)
        parts_sum := by rw [Multiset.sum_add, γ.parts_sum, hS_sum] }
    have hp_mex : p.mex = 2 * t + 3 := by
      rw [mex_eq_odd_succ_iff]
      refine ⟨le_add_of_nonneg_left (Multiset.zero_le _), fun hmem ↦
        (Multiset.mem_add.mp hmem).elim hγ_not hS_not⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_mex⟩,
      Nat.Partition.ext Multiset.add_sub_cancel_right⟩
  · intro p hp
    have hm := (mex_eq_odd_succ_iff t p).mp (Finset.mem_filter.mp hp).2
    rw [nonOnePartsCount_def, nonOnePartsCount_def]
    conv_lhs => rw [← Multiset.sub_add_cancel hm.1]
    rw [Multiset.filter_add, Multiset.card_add, hS_gt1, pow_add, mul_comm]

private lemma norm_mul_pow_succ_lt_one_mex {c q : ℂ} (hc : ‖c‖ ≤ 1) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖c * q ^ (k + 1)‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hc).trans_lt
    (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k))

private lemma tprod_inv_one_sub_mexSucc (t : ℕ) {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    (∏' k : ℕ, (1 - (if k + 1 = 1 then (1 : ℂ) else
        if k + 1 = 2 * t + 3 then 0 else z) * q ^ (k + 1))⁻¹) =
      (1 - z * q ^ (2 * t + 3)) / ((1 - q) * TauCeti.qPochhammerInf (z * q ^ 2) q) := by
  let f₀ : ℕ → ℂ := fun k ↦ (1 - (if k + 1 = 1 then (0 : ℂ) else z) * q ^ (k + 1))⁻¹
  let fₜ : ℕ → ℂ := fun k ↦
    (1 - (if k + 1 = 1 then (1 : ℂ) else if k + 1 = 2 * t + 3 then 0 else z) * q ^ (k + 1))⁻¹
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hgeom : Summable fun m : ℕ ↦ ‖q‖ ^ (m + 1) / (1 - ‖q‖) :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
      Nat.succ_injective).div_const _
  have hm₀ : Multipliable f₀ := by
    have hsum : Summable fun m : ℕ ↦ ‖f₀ m - 1‖ := by
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      let c := if m + 1 = 1 then (0 : ℂ) else z
      have hc : ‖c‖ ≤ 1 := by dsimp only [c]; split_ifs <;> [simp; exact hz.le]
      have hzm : ‖c * q ^ (m + 1)‖ ≤ ‖q‖ ^ (m + 1) := by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hc
      have hqm : ‖q‖ ^ (m + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero m)
      have hden : 1 - ‖q‖ ≤ ‖1 - c * q ^ (m + 1)‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (c * q ^ (m + 1))
        rw [norm_one] at h; linarith
      have hne : 1 - c * q ^ (m + 1) ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hden; linarith
      have hid : f₀ m - 1 = (c * q ^ (m + 1)) / (1 - c * q ^ (m + 1)) := by
        change (1 - c * q ^ (m + 1))⁻¹ - 1 = _; field_simp [hne]; ring
      rw [hid, norm_div]
      exact div_le_div₀ (pow_nonneg (norm_nonneg q) _) hzm h1q_pos hden
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum
  let s : Finset ℕ := {0, 2 * t + 2}
  have hzq : 1 - z * q ^ (2 * t + 3) ≠ 0 := fun h0 ↦ by
    have hlt := norm_mul_pow_succ_lt_one_mex hz.le hq (2 * t + 2)
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1q : 1 - q ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hq; exact lt_irrefl 1 hq
  have hs_ne : ∀ k ∈ s, f₀ k ≠ 0 := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · simp [f₀]
    · rw [Finset.mem_singleton.mp hk2]
      dsimp only [f₀]
      rw [ite_eq_right_iff.mpr (by omega)]
      exact inv_ne_zero hzq
  have hs_eq : ∀ k ∉ s, f₀ k = fₜ k := fun k hk ↦ by
    have hk0 : k ≠ 0 := fun h0 ↦ hk (h0 ▸ Finset.mem_insert_self 0 _)
    have hk2 : k ≠ 2 * t + 2 := fun h2 ↦
      hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2)))
    dsimp only [f₀, fₜ]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
  have hprod0 : (∏' m : ℕ, f₀ m) = (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ := by
    have hno := hasSum_noOnes hz hq
    let w₀ : ℕ → ℂ := fun m ↦ if m ≠ 1 then z else 0
    have hw₀ : ∀ m : ℕ, 1 ≤ m → ‖w₀ m‖ ≤ 1 := fun m _ ↦ by
      dsimp only [w₀]; split_ifs <;> [exact hz.le; simp]
    have hpart := hasSum_partWeight_eq_tprod hw₀ hq
    have heq_f₀ : (fun m : ℕ ↦ (1 - w₀ (m + 1) * q ^ (m + 1))⁻¹) = f₀ := by
      ext m; dsimp only [w₀, f₀]; split_ifs <;> simp_all
    rw [heq_f₀] at hpart
    have hsum_eq :
        (fun n : ℕ ↦ (∑ p : n.Partition, partWeight w₀ p) * q ^ n) =
          fun n : ℕ ↦ (∑ p : n.Partition,
            if 1 ∉ p.parts then z ^ nonOnePartsCount p else 0) * q ^ n := by
      ext n; congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [w₀]
      rw [partWeight_indicator (· ≠ 1) z p]
      have hiff : (∀ a ∈ p.parts, a ≠ 1) ↔ 1 ∉ p.parts :=
        ⟨fun h h1 ↦ h 1 h1 rfl, fun h a ha h1 ↦ h (h1 ▸ ha)⟩
      simp only [hiff]
      by_cases h1 : 1 ∉ p.parts
      · have hc := nonOnePartsCount_add_onesCount p
        rw [onesCount_def, Multiset.count_eq_zero.mpr h1, add_zero] at hc
        simp [h1, hc]
      · simp [h1]
    rw [hsum_eq] at hpart
    exact hpart.unique hno
  rw [hm₀.tsum_congr_cofinite₀ hs_ne hs_eq, hprod0]
  have hne_idx : (0 : ℕ) ≠ 2 * t + 2 := by omega
  have hp_t : ∏ k ∈ s, fₜ k = (1 - q)⁻¹ := by
    rw [Finset.prod_pair hne_idx]
    have h0 : fₜ 0 = (1 - q)⁻¹ := by simp [fₜ]
    have h2 : fₜ (2 * t + 2) = 1 := by
      dsimp only [fₜ]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; simp
    rw [h0, h2, mul_one]
  have hp_0 : ∏ k ∈ s, f₀ k = (1 - z * q ^ (2 * t + 3))⁻¹ := by
    rw [Finset.prod_pair hne_idx]
    have h0 : f₀ 0 = 1 := by simp [f₀]
    have h2 : f₀ (2 * t + 2) = (1 - z * q ^ (2 * t + 3))⁻¹ := by
      dsimp only [f₀]; rw [ite_eq_right_iff.mpr (by omega)]
    rw [h0, h2, one_mul]
  rw [hp_t, hp_0]; field_simp [h1q, hzq]

private lemma hasSum_mex_eq_odd_succ (t : ℕ) {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ p : n.Partition, if p.mex = 2 * t + 3 then z ^ nonOnePartsCount p else 0) * q ^ n)
      (z ^ (2 * t + 1) * q ^ ((t + 1) * (2 * t + 3)) * (1 - z * q ^ (2 * t + 3)) /
        ((1 - q) * TauCeti.qPochhammerInf (z * q ^ 2) q)) := by
  let wₜ : ℕ → ℂ := fun a ↦ if a = 1 then 1 else if a = 2 * t + 3 then 0 else z
  have hwₜ : ∀ a : ℕ, 1 ≤ a → ‖wₜ a‖ ≤ 1 := fun a _ ↦ by
    dsimp only [wₜ]; split_ifs <;> [simp; simp; exact hz.le]
  have hpart : ∀ m : ℕ, ∀ γ : m.Partition,
      partWeight wₜ γ = if 2 * t + 3 ∉ γ.parts then z ^ nonOnePartsCount γ else 0 := fun m γ ↦ by
    by_cases hmem : 2 * t + 3 ∉ γ.parts
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      exact partWeight_nonOne_of_notMem wₜ (by simp [wₜ]) fun a ha ha1 ↦ by
        dsimp only [wₜ]; split_ifs with h1 h2 <;> [omega; exact absurd (h2 ▸ ha) hmem; rfl]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
      push Not at hmem
      rw [partWeight_def]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨2 * t + 3, hmem, by simp [wₜ]⟩)
  have hbase := hasSum_partWeight_eq_tprod hwₜ hq
  rw [tprod_inv_one_sub_mexSucc t hz hq] at hbase
  have hscaled : HasSum
      (fun m : ℕ ↦
        (∑ p : (m + (t + 1) * (2 * t + 3)).Partition,
          if p.mex = 2 * t + 3 then z ^ nonOnePartsCount p else 0) *
            q ^ (m + (t + 1) * (2 * t + 3)))
      (z ^ (2 * t + 1) * q ^ ((t + 1) * (2 * t + 3)) *
        ((1 - z * q ^ (2 * t + 3)) / ((1 - q) * TauCeti.qPochhammerInf (z * q ^ 2) q))) := by
    refine (hbase.mul_left (z ^ (2 * t + 1) * q ^ ((t + 1) * (2 * t + 3)))).congr_fun fun m ↦ ?_
    have hs : (∑ γ : m.Partition, partWeight wₜ γ) =
        ∑ γ : m.Partition, if 2 * t + 3 ∉ γ.parts then z ^ nonOnePartsCount γ else 0 :=
      Finset.sum_congr rfl fun γ _ ↦ hpart m γ
    calc (∑ p : (m + (t + 1) * (2 * t + 3)).Partition,
            if p.mex = 2 * t + 3 then z ^ nonOnePartsCount p else 0) *
              q ^ (m + (t + 1) * (2 * t + 3))
        = (z ^ (2 * t + 1) * ∑ γ : m.Partition,
            if 2 * t + 3 ∉ γ.parts then z ^ nonOnePartsCount γ else 0) *
              (q ^ m * q ^ ((t + 1) * (2 * t + 3))) := by rw [mex_odd_succ_sum_eq, pow_add q m]
      _ = z ^ (2 * t + 1) * q ^ ((t + 1) * (2 * t + 3)) *
            ((∑ γ : m.Partition, partWeight wₜ γ) * q ^ m) := by rw [hs]; ring
  have hinj : Function.Injective (fun m : ℕ ↦ m + (t + 1) * (2 * t + 3)) :=
    add_left_injective ((t + 1) * (2 * t + 3))
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ m + (t + 1) * (2 * t + 3)) →
      (∑ p : n.Partition, if p.mex = 2 * t + 3 then z ^ nonOnePartsCount p else 0) * q ^ n = 0 :=
    fun n hn ↦ by
      have hlt : n < (t + 1) * (2 * t + 3) := by
        by_contra hle; push Not at hle; exact hn ⟨n - (t + 1) * (2 * t + 3), Nat.sub_add_cancel hle⟩
      have hzero : (∑ p : n.Partition,
          if p.mex = 2 * t + 3 then z ^ nonOnePartsCount p else 0) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hp ↦
          absurd (le_of_mex_eq_odd_succ hp) (not_le.mpr hlt)
      rw [hzero, zero_mul]
  have hres := (hinj.hasSum_iff hsupp).mp hscaled
  rwa [mul_div_assoc'] at hres

private lemma sum_range_ite_mex_eq {α : Type*} [AddCommMonoid α] {n : ℕ}
    (p : n.Partition) (x : α) :
    (∑ s ∈ Finset.range (n + 1), if p.mex = 2 * s + 1 then x else 0) =
      if Odd p.mex then x else 0 := by
  by_cases hodd : Odd p.mex
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
    obtain ⟨j, hj⟩ := hodd
    have hj_le : j < n + 1 := by
      cases j with
      | zero => omega
      | succ t => have := le_of_mex_eq_odd_succ (by omega : p.mex = 2 * t + 3); nlinarith
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left_iff.mpr (fun h ↦ absurd hj h)
    · intro s _ hs; exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : s = j) hs
    · intro hnot; exact absurd (Finset.mem_range.mpr hj_le) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨s, h⟩ hodd

/-- Combinatorial generating-function identity for `oddMexCount` and `mexGenFun` on
$\lVert z \rVert < 1$, $\lVert q \rVert < 1$. -/
theorem hasSum_mexGenFun {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (oddMexCount n k : ℂ) * z ^ k) * q ^ n)
      (mexGenFun z q) := by
  let F : ℕ → ℕ → ℂ := fun s n ↦
    (∑ p : n.Partition, if p.mex = 2 * s + 1 then z ^ nonOnePartsCount p else 0) * q ^ n
  have hsupp : ∀ n s : ℕ, s ∉ Finset.range (n + 1) → F s n = 0 := fun n s hs ↦ by
    rw [Finset.mem_range, not_lt] at hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hlt : n < (t + 1) * (2 * t + 3) := by nlinarith
    have hzero : (∑ p : n.Partition,
        if p.mex = 2 * (t + 1) + 1 then z ^ nonOnePartsCount p else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hp ↦
        absurd (le_of_mex_eq_odd_succ (by omega : p.mex = 2 * t + 3)) (not_le.mpr hlt)
    dsimp only [F]; rw [hzero, zero_mul]
  have hbound : ∀ n : ℕ, ∑ s ∈ Finset.range (n + 1), ‖F s n‖ ≤
      (Fintype.card n.Partition : ℝ) * ‖q‖ ^ n := fun n ↦ by
    have hnorm_s : ∀ s : ℕ, ‖F s n‖ ≤
        (∑ p : n.Partition, if p.mex = 2 * s + 1 then (1 : ℝ) else 0) * ‖q‖ ^ n := fun s ↦ by
      dsimp only [F]
      rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      split_ifs <;> [exact (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg z) hz.le); simp]
    calc ∑ s ∈ Finset.range (n + 1), ‖F s n‖
        ≤ ∑ s ∈ Finset.range (n + 1),
            (∑ p : n.Partition, if p.mex = 2 * s + 1 then (1 : ℝ) else 0) * ‖q‖ ^ n :=
          Finset.sum_le_sum fun s _ ↦ hnorm_s s
      _ = (∑ p : n.Partition, ∑ s ∈ Finset.range (n + 1),
            if p.mex = 2 * s + 1 then (1 : ℝ) else 0) * ‖q‖ ^ n := by
          rw [← Finset.sum_mul, Finset.sum_comm]
      _ ≤ (∑ _p : n.Partition, (1 : ℝ)) * ‖q‖ ^ n := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ ?_)
            (pow_nonneg (norm_nonneg q) n)
          rw [sum_range_ite_mex_eq]; split_ifs <;> norm_num
      _ = (Fintype.card n.Partition : ℝ) * ‖q‖ ^ n := by simp
  obtain ⟨hsum_prod, hfib⟩ := hasSum_sum_finset_eq_tsum_tsum hq F (fun n ↦ Finset.range (n + 1))
    hsupp hbound
  have houter : Summable fun s : ℕ ↦ ∑' n : ℕ, F s n := hsum_prod.prod
  have hrow0 : ∑' n : ℕ, F 0 n = (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ := by
    refine ((hasSum_noOnes hz hq).congr_fun fun n ↦ ?_).tsum_eq
    dsimp only [F]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Nat.mul_zero, zero_add, mex_eq_one_iff_notMem]
  have hrow_succ : ∀ t : ℕ, ∑' n : ℕ, F (t + 1) n =
      z ^ (2 * t + 1) * q ^ ((t + 1) * (2 * t + 3)) * (1 - z * q ^ (2 * t + 3)) /
        ((1 - q) * TauCeti.qPochhammerInf (z * q ^ 2) q) := fun t ↦ by
    refine ((hasSum_mex_eq_odd_succ t hz hq).congr_fun fun n ↦ ?_).tsum_eq
    dsimp only [F]; simp only [show 2 * (t + 1) + 1 = 2 * t + 3 by ring]
  have heq_rhs : (∑' s : ℕ, ∑' n : ℕ, F s n) = mexGenFun z q := by
    rw [houter.tsum_eq_zero_add, hrow0, mexGenFun_def]; congr 1; exact tsum_congr hrow_succ
  rw [heq_rhs] at hfib
  refine hfib.congr_fun fun n ↦ ?_
  rw [sum_oddMexCount_mul_pow]
  dsimp only [F]
  rw [← Finset.sum_mul, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ (sum_range_ite_mex_eq p (z ^ nonOnePartsCount p)).symm

end Papers.arxiv_2508_17491
