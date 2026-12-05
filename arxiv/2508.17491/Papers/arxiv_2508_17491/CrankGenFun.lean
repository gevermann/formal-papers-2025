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
# Combinatorial Generating Function for Nonnegative Crank

Proof that the decomposed bivariate series from Section 2 of Andrews--Newman (`arXiv:2508.17491`)
enumerates integer partitions with nonnegative crank (`nonnegCrankCount n k`), graded by size `n`
and parts `k` exceeding `1`.

## Main declarations

* `Papers.arxiv_2508_17491.hasSum_crankGenFun_decomp`: decomposed combinatorial
  generating-function identity for `nonnegCrankCount` on `‖z‖ < 1`, `‖q‖ < 1`.

## Source correspondence

* `Crank-Mex_Theorem.tex`: `hasSum_crankGenFun_decomp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17491

open scoped BigOperators

/-! ### Combinatorial expansion of `crankGenFun` (decomposed form) -/

private lemma filter_eq_replicate_count (s : Multiset ℕ) (a : ℕ) :
    s.filter (· = a) = Multiset.replicate (s.count a) a := by
  refine Multiset.eq_replicate.mpr ⟨?_, fun x hx ↦ (Multiset.mem_filter.mp hx).2⟩
  have hcongr : s.filter (· = a) = s.filter (a = ·) := Multiset.filter_congr fun _ _ ↦ eq_comm
  rw [hcongr, ← Multiset.count_eq_card_filter_eq]

private lemma sum_nonnegCrankCount_mul_pow (n : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range (n + 1), (nonnegCrankCount n k : ℂ) * z ^ k) =
      ∑ p : n.Partition, if 0 ≤ crank p then z ^ nonOnePartsCount p else 0 := by
  rw [← sum_filter_nonOne_card_mul_pow n (fun p : n.Partition ↦ 0 ≤ crank p) z]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nonnegCrankCount_def]

private lemma onesCount_eq_zero_iff_notMem {n : ℕ} (p : n.Partition) :
    onesCount p = 0 ↔ 1 ∉ p.parts := by
  rw [onesCount_def, Multiset.count_eq_zero]

private lemma hasSum_partWeight_Icc_two (s : ℕ) {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum
      (fun n₁ : ℕ ↦
        (∑ α : n₁.Partition, partWeight (fun a ↦ if 2 ≤ a ∧ a ≤ s + 1 then z else 0) α) *
          q ^ n₁)
      (TauCeti.qPochhammer (z * q ^ 2) q s)⁻¹ := by
  let v : ℕ → ℂ := fun a ↦ if 2 ≤ a ∧ a ≤ s + 1 then z else 0
  have hv : ∀ a : ℕ, 1 ≤ a → ‖v a‖ ≤ 1 := fun a _ ↦ by
    dsimp only [v]; split_ifs <;> [exact hz.le; simp]
  have hs := hasSum_partWeight_eq_tprod hv hq
  have htprod :
      (∏' i : ℕ, (1 - v (i + 1) * q ^ (i + 1))⁻¹) =
        (TauCeti.qPochhammer (z * q ^ 2) q s)⁻¹ := by
    rw [tprod_eq_prod (s := Finset.Icc 1 s) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have hv0 : v (i + 1) = 0 := by dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ by omega
      simp [hv0]]
    have hprod1 :
        (∏ i ∈ Finset.Icc 1 s, (1 - v (i + 1) * q ^ (i + 1))⁻¹) =
          ∏ j ∈ Finset.range s, (1 - (z * q ^ 2) * q ^ j)⁻¹ := by
      symm
      refine Finset.prod_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
          by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun j hj ↦ by
          have hj' : j < s := Finset.mem_range.mp hj
          have hvz : v (j + 1 + 1) = z := by
            dsimp only [v]; exact ite_eq_left_iff.mpr fun h ↦ by omega
          rw [hvz]; congr 1; ring)
    rw [hprod1, Finset.prod_inv_distrib, TauCeti.qPochhammer_def]
  rwa [htprod] at hs

private lemma hasSum_partWeight_le (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n₂ : ℕ ↦
        (∑ γ : n₂.Partition, partWeight (fun a ↦ if a ≤ k then 1 else 0) γ) * q ^ n₂)
      (TauCeti.qPochhammer q q k)⁻¹ := by
  let u : ℕ → ℂ := fun a ↦ if a ≤ k then 1 else 0
  have hu : ∀ a : ℕ, 1 ≤ a → ‖u a‖ ≤ 1 := fun a _ ↦ by dsimp only [u]; split_ifs <;> simp
  have hs := hasSum_partWeight_eq_tprod hu hq
  have htprod : (∏' i : ℕ, (1 - u (i + 1) * q ^ (i + 1))⁻¹) =
      (TauCeti.qPochhammer q q k)⁻¹ := by
    rw [tprod_eq_prod (s := Finset.range k) fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hu0 : u (i + 1) = 0 := by dsimp only [u]; exact ite_eq_right_iff.mpr fun h ↦ by omega
      simp [hu0]]
    rw [Finset.prod_inv_distrib, TauCeti.qPochhammer_def]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hu1 : u (i + 1) = 1 := by dsimp only [u]; exact ite_eq_left_iff.mpr fun h ↦ by omega
    rw [hu1, one_mul, pow_succ']
  rwa [htprod] at hs

private lemma multiset_eq_filter_ne_zero_add_replicate (M : Multiset ℕ) :
    M = M.filter (· ≠ 0) + Multiset.replicate (M.card - (M.filter (· ≠ 0)).card) 0 := by
  have h := (Multiset.filter_add_not (· ≠ 0) M).symm
  have hnot : M.filter (fun x ↦ ¬ x ≠ 0) = M.filter (· = 0) :=
    Multiset.filter_congr fun _ _ ↦ not_not
  have hcard : (M.filter (· = 0)).card = M.card - (M.filter (· ≠ 0)).card := by
    have hc := congrArg Multiset.card (Multiset.filter_add_not (· ≠ 0) M)
    rw [Multiset.card_add, hnot] at hc; omega
  have hrep : M.filter (· = 0) = Multiset.replicate (M.card - (M.filter (· ≠ 0)).card) 0 :=
    Multiset.eq_replicate.mpr ⟨hcard, fun x hx ↦ (Multiset.mem_filter.mp hx).2⟩
  rwa [hnot, hrep] at h

private lemma sum_sub_add_card_mul (M : Multiset ℕ) (c : ℕ) (hM : ∀ b ∈ M, c ≤ b) :
    (M.map (· - c)).sum + M.card * c = M.sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hM
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
    have := ih hM.2; have hb := hM.1; omega

private lemma parts_three_way_split (s : ℕ) {n : ℕ} (p : n.Partition) :
    p.parts.filter (· = 1) +
        p.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) +
        p.parts.filter (s + 1 < ·) = p.parts := by
  have h1 := Multiset.filter_add_not (s + 1 < ·) p.parts
  have h2 := Multiset.filter_add_not (· = 1) (p.parts.filter fun a ↦ ¬ s + 1 < a)
  rw [Multiset.filter_filter, Multiset.filter_filter] at h2
  have hf1 : (p.parts.filter fun a ↦ a = 1 ∧ ¬ s + 1 < a) = p.parts.filter (· = 1) :=
    Multiset.filter_congr fun a _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  have hf2 : (p.parts.filter fun a ↦ ¬ a = 1 ∧ ¬ s + 1 < a) =
      p.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) :=
    Multiset.filter_congr fun a ha ↦ by have := p.parts_pos ha; omega
  rw [hf1, hf2] at h2
  rw [h2, add_comm]
  exact h1

private lemma le_of_onesCount_gtOnesCount {N s m : ℕ} {p : N.Partition}
    (h1 : onesCount p = s + 1) (h2 : gtOnesCount p = m + s + 1) :
    s + 1 + (m + s + 1) * (s + 2) ≤ N := by
  have hs := congrArg Multiset.sum (parts_three_way_split s p)
  rw [Multiset.sum_add, Multiset.sum_add, p.parts_sum] at hs
  have hp1 : (p.parts.filter (· = 1)).sum = s + 1 := by
    rw [filter_eq_replicate_count, ← onesCount_def, h1, Multiset.sum_replicate, smul_eq_mul,
      mul_one]
  have hp3_card : (p.parts.filter (s + 1 < ·)).card = m + s + 1 := by
    rw [gtOnesCount_def, h1] at h2; exact h2
  have hp3_sum := sum_sub_add_card_mul (p.parts.filter (s + 1 < ·)) (s + 2) fun b hb ↦ by
    have := (Multiset.mem_filter.mp hb).2; omega
  rw [hp3_card] at hp3_sum
  omega

private lemma crank_pos_ones_sum_eq (s m r : ℕ) (z : ℂ) :
    (∑ p : (r + (s + 1 + (m + s + 1) * (s + 2))).Partition,
        if onesCount p = s + 1 ∧ gtOnesCount p = m + s + 1 then z ^ nonOnePartsCount p else 0) =
      z ^ (m + s + 1) *
        ∑ ij ∈ Finset.antidiagonal r,
          (∑ α : ij.1.Partition,
            partWeight (fun a ↦ if 2 ≤ a ∧ a ≤ s + 1 then z else 0) α) *
          (∑ γ : ij.2.Partition,
            partWeight (fun a ↦ if a ≤ m + s + 1 then 1 else 0) γ) := by
  classical
  let k := m + s + 1
  let n₀ := s + 1 + k * (s + 2)
  let S_p := Finset.univ.filter fun p : (r + n₀).Partition ↦
    onesCount p = s + 1 ∧ gtOnesCount p = k
  let idx : (r + n₀).Partition → ℕ × ℕ := fun p ↦
    ((p.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1)).sum,
      ((p.parts.filter (s + 1 < ·)).map (· - (s + 2))).sum)
  have hLHS : (∑ p : (r + n₀).Partition,
      if onesCount p = s + 1 ∧ gtOnesCount p = k then z ^ nonOnePartsCount p else 0) =
      ∑ p ∈ S_p, z ^ nonOnePartsCount p := (Finset.sum_filter _ _).symm
  have hmaps : ∀ p ∈ S_p, idx p ∈ Finset.antidiagonal r := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
    have hsplit := congrArg Multiset.sum (parts_three_way_split s p)
    rw [Multiset.sum_add, Multiset.sum_add, p.parts_sum] at hsplit
    have hp1 : (p.parts.filter (· = 1)).sum = s + 1 := by
      rw [filter_eq_replicate_count, ← onesCount_def, h1, Multiset.sum_replicate, smul_eq_mul,
        mul_one]
    have hp3_card : (p.parts.filter (s + 1 < ·)).card = k := by
      rw [gtOnesCount_def, h1] at h2; exact h2
    have hp3_sum := sum_sub_add_card_mul (p.parts.filter (s + 1 < ·)) (s + 2) fun b hb ↦ by
      have := (Multiset.mem_filter.mp hb).2; omega
    rw [hp3_card] at hp3_sum
    rw [Finset.mem_antidiagonal]
    dsimp only [idx]; omega
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hRHS_part : ∀ ij : ℕ × ℕ,
      (∑ α : ij.1.Partition, partWeight (fun a ↦ if 2 ≤ a ∧ a ≤ s + 1 then z else 0) α) *
        (∑ γ : ij.2.Partition, partWeight (fun a ↦ if a ≤ k then 1 else 0) γ) =
      ∑ x ∈ (Finset.univ.filter (fun α : ij.1.Partition ↦ ∀ a ∈ α.parts, 2 ≤ a ∧ a ≤ s + 1)) ×ˢ
        (Finset.univ.filter (fun γ : ij.2.Partition ↦ ∀ a ∈ γ.parts, a ≤ k)),
        z ^ x.1.parts.card := fun ij ↦ by
    have hA : (∑ α : ij.1.Partition,
        partWeight (fun a ↦ if 2 ≤ a ∧ a ≤ s + 1 then z else 0) α) =
        ∑ α ∈ Finset.univ.filter (fun α : ij.1.Partition ↦ ∀ a ∈ α.parts, 2 ≤ a ∧ a ≤ s + 1),
          z ^ α.parts.card := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun α _ ↦ partWeight_indicator _ z α
    have hB : (∑ γ : ij.2.Partition, partWeight (fun a ↦ if a ≤ k then 1 else 0) γ) =
        ∑ _γ ∈ Finset.univ.filter (fun γ : ij.2.Partition ↦ ∀ a ∈ γ.parts, a ≤ k), (1 : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [partWeight_indicator _ 1 γ]; simp only [one_pow]
    rw [hA, hB, Finset.sum_mul_sum, Finset.sum_product]
    simp only [mul_one]
  dsimp only [k] at hRHS_part
  simp_rw [hRHS_part]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun p hp ↦
    let hidx : idx p = ij := (Finset.mem_filter.mp hp).2
    let α : ij.1.Partition :=
      { parts := p.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1)
        parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_filter.mp ha).1
        parts_sum := congrArg Prod.fst hidx }
    let β : ij.2.Partition :=
      Nat.Partition.ofSums ij.2 ((p.parts.filter (s + 1 < ·)).map (· - (s + 2)))
        (congrArg Prod.snd hidx)
    (α, β.conjugate)) ?_ ?_ ?_ ?_
  · intro p hp
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ by
        have := (Multiset.mem_filter.mp ha).2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩⟩
    have hle := Nat.Partition.le_largestPart_of_mem ha
    rw [Nat.Partition.largestPart_conjugate] at hle
    have hcard : (((p.parts.filter (s + 1 < ·)).map (· - (s + 2))).filter (· ≠ 0)).card ≤ k :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq ((Multiset.card_map _ _).trans (by
        have h2 := hmem.2; rw [gtOnesCount_def, hmem.1] at h2; exact h2))
    exact hle.trans hcard
  · intro p₁ hp₁ p₂ hp₂ h
    have hmem1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have hmem2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    have hα : p₁.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) =
        p₂.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) := congrArg (fun x ↦ x.1.parts) h
    have hβ : Nat.Partition.ofSums ij.2 ((p₁.parts.filter (s + 1 < ·)).map (· - (s + 2)))
          (congrArg Prod.snd (Finset.mem_filter.mp hp₁).2) =
        Nat.Partition.ofSums ij.2 ((p₂.parts.filter (s + 1 < ·)).map (· - (s + 2)))
          (congrArg Prod.snd (Finset.mem_filter.mp hp₂).2) := by
      have hconj := congrArg (fun x ↦ x.2.conjugate) h
      simpa only [Nat.Partition.conjugate_conjugate] using hconj
    have hc1 : ((p₁.parts.filter (s + 1 < ·)).map (· - (s + 2))).card = k := by
      rw [Multiset.card_map]; have h2 := hmem1.2; rw [gtOnesCount_def, hmem1.1] at h2; exact h2
    have hc2 : ((p₂.parts.filter (s + 1 < ·)).map (· - (s + 2))).card = k := by
      rw [Multiset.card_map]; have h2 := hmem2.2; rw [gtOnesCount_def, hmem2.1] at h2; exact h2
    have hMfilt : ((p₁.parts.filter (s + 1 < ·)).map (· - (s + 2))).filter (· ≠ 0) =
        ((p₂.parts.filter (s + 1 < ·)).map (· - (s + 2))).filter (· ≠ 0) :=
      congrArg Nat.Partition.parts hβ
    have hM : (p₁.parts.filter (s + 1 < ·)).map (· - (s + 2)) =
        (p₂.parts.filter (s + 1 < ·)).map (· - (s + 2)) := by
      rw [multiset_eq_filter_ne_zero_add_replicate
            ((p₁.parts.filter (s + 1 < ·)).map (· - (s + 2))),
          multiset_eq_filter_ne_zero_add_replicate
            ((p₂.parts.filter (s + 1 < ·)).map (· - (s + 2))),
          hMfilt, hc1, hc2]
    have hp3_eq : p₁.parts.filter (s + 1 < ·) = p₂.parts.filter (s + 1 < ·) := by
      have hmap := congrArg (Multiset.map (· + (s + 2))) hM
      have hL : ∀ p : (r + n₀).Partition,
          ((p.parts.filter (s + 1 < ·)).map (· - (s + 2))).map (· + (s + 2)) =
            p.parts.filter (s + 1 < ·) := fun p ↦ by
        rw [Multiset.map_map]
        exact (Multiset.map_congr rfl fun a ha ↦ by
          have := (Multiset.mem_filter.mp ha).2
          dsimp only [Function.comp_apply]; omega).trans (Multiset.map_id' _)
      rwa [hL p₁, hL p₂] at hmap
    have hp1_eq : p₁.parts.filter (· = 1) = p₂.parts.filter (· = 1) := by
      rw [filter_eq_replicate_count, filter_eq_replicate_count, ← onesCount_def, ← onesCount_def,
        hmem1.1, hmem2.1]
    apply Nat.Partition.ext
    rw [← parts_three_way_split s p₁, ← parts_three_way_split s p₂, hp1_eq, hα, hp3_eq]
  · intro ⟨α, γ⟩ hαγ
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hαγ
    have hα_le : ∀ a ∈ α.parts, 2 ≤ a ∧ a ≤ s + 1 := hαγ.1.2
    have hγ_le : ∀ a ∈ γ.parts, a ≤ k := hαγ.2.2
    let β := γ.conjugate
    have hβ_card : β.parts.card ≤ k := by
      rw [Nat.Partition.card_conjugate_parts]
      have hzero : ∀ {n : ℕ} (hn : n = 0) (δ : n.Partition), δ.largestPart ≤ k := by
        rintro _ rfl δ; rw [Nat.Partition.largestPart_zero]; exact Nat.zero_le k
      rcases Nat.eq_zero_or_pos ij.2 with h0 | hpos
      · exact hzero h0 γ
      · exact hγ_le _ (Nat.Partition.largestPart_mem_parts hpos γ)
    let Q : Multiset ℕ := β.parts + Multiset.replicate (k - β.parts.card) 0
    have hQ_card : Q.card = k := by
      dsimp only [Q]; rw [Multiset.card_add, Multiset.card_replicate]; omega
    have hQ_sum : Q.sum = ij.2 := by
      dsimp only [Q]
      rw [Multiset.sum_add, β.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_zero, add_zero]
    let P₃ : Multiset ℕ := Q.map (· + (s + 2))
    have hP₃_sub : P₃.map (· - (s + 2)) = Q := by
      dsimp only [P₃]; rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun x _ ↦ by
        dsimp only [Function.comp_apply]; omega).trans (Multiset.map_id' _)
    have hP₃_sum : P₃.sum = ij.2 + k * (s + 2) := by
      have hm := sum_sub_add_card_mul P₃ (s + 2) fun b hb ↦ by
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hb; omega
      have hP₃_card : P₃.card = k := by dsimp only [P₃]; rw [Multiset.card_map, hQ_card]
      rw [hP₃_sub, hQ_sum, hP₃_card] at hm; exact hm.symm
    let p : (r + n₀).Partition :=
      { parts := Multiset.replicate (s + 1) 1 + α.parts + P₃
        parts_pos := fun {a} ha ↦ by
          rcases Multiset.mem_add.mp ha with ha12 | ha3
          · rcases Multiset.mem_add.mp ha12 with ha1 | ha2
            · rw [(Multiset.mem_replicate.mp ha1).2]; exact Nat.one_pos
            · exact α.parts_pos ha2
          · obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha3; omega
        parts_sum := by
          rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
            α.parts_sum, hP₃_sum]
          dsimp only [n₀]; omega }
    have hp_1 : onesCount p = s + 1 := by
      rw [onesCount_def]; dsimp only [p]
      have hnotα : 1 ∉ α.parts := fun h ↦ by have := (hα_le 1 h).1; omega
      have hnot3 : 1 ∉ P₃ := fun h ↦ by obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp h; omega
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl,
        Multiset.count_eq_zero.mpr hnotα, Multiset.count_eq_zero.mpr hnot3, add_zero, add_zero]
    have hp_gt : p.parts.filter (s + 1 < ·) = P₃ := by
      dsimp only [p]
      rw [Multiset.filter_add, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun a ha ↦ by rw [(Multiset.mem_replicate.mp ha).2]; omega),
        Multiset.filter_eq_nil.mpr (fun a ha ↦ by have := (hα_le a ha).2; omega),
        Multiset.filter_eq_self.mpr (fun a ha ↦ by
          obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha; omega), zero_add, zero_add]
    have hp_2 : gtOnesCount p = k := by
      rw [gtOnesCount_def, hp_1, hp_gt]; dsimp only [P₃]; rw [Multiset.card_map, hQ_card]
    have hp_mid : p.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) = α.parts := by
      dsimp only [p]
      have hf1 : (Multiset.replicate (s + 1) 1).filter (fun a ↦ 1 < a ∧ a ≤ s + 1) = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha ↦ by rw [(Multiset.mem_replicate.mp ha).2]; omega
      have hf2 : α.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) = α.parts :=
        Multiset.filter_eq_self.mpr fun a ha ↦ by have := hα_le a ha; omega
      have hf3 : P₃.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha ↦ by
          obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha; omega
      rw [Multiset.filter_add, Multiset.filter_add, hf1, hf2, hf3, zero_add, add_zero]
    have hp_idx : idx p = ij := by
      dsimp only [idx]; rw [hp_mid, α.parts_sum, hp_gt, hP₃_sub, hQ_sum]
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_1, hp_2⟩,
      hp_idx⟩, Prod.ext (Nat.Partition.ext hp_mid) ?_⟩
    have hβ_eq : Nat.Partition.ofSums ij.2 ((p.parts.filter (s + 1 < ·)).map (· - (s + 2)))
        (congrArg Prod.snd hp_idx) = β := by
      apply Nat.Partition.ext
      change ((p.parts.filter (s + 1 < ·)).map (· - (s + 2))).filter (· ≠ 0) = β.parts
      rw [hp_gt, hP₃_sub]; dsimp only [Q]
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun a ha ↦ (β.parts_pos ha).ne'),
        Multiset.filter_eq_nil.mpr (fun a ha ↦ by
          rw [(Multiset.mem_replicate.mp ha).2]; exact not_not_intro rfl), add_zero]
    dsimp only; rw [hβ_eq]; exact Nat.Partition.conjugate_conjugate γ
  · intro p hp
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h1lt : p.parts.filter (1 < ·) =
        p.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) + p.parts.filter (s + 1 < ·) := by
      have hf1 : (p.parts.filter (· = 1)).filter (1 < ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha ↦ by rw [(Multiset.mem_filter.mp ha).2]; omega
      have hf2 : (p.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1)).filter (1 < ·) =
          p.parts.filter (fun a ↦ 1 < a ∧ a ≤ s + 1) :=
        Multiset.filter_eq_self.mpr fun a ha ↦ (Multiset.mem_filter.mp ha).2.1
      have hf3 : (p.parts.filter (s + 1 < ·)).filter (1 < ·) = p.parts.filter (s + 1 < ·) :=
        Multiset.filter_eq_self.mpr fun a ha ↦ by have := (Multiset.mem_filter.mp ha).2; omega
      conv_lhs => rw [← parts_three_way_split s p]
      rw [Multiset.filter_add, Multiset.filter_add, hf1, hf2, hf3, zero_add]
    have hp3_card : (p.parts.filter (s + 1 < ·)).card = k := by
      have h2 := hmem.2; rw [gtOnesCount_def, hmem.1] at h2; exact h2
    rw [nonOnePartsCount_def, h1lt, Multiset.card_add, hp3_card]
    dsimp only; rw [add_comm, pow_add]

private lemma hasSum_crank_pos_ones (s m : ℕ) {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum
      (fun N : ℕ ↦
        (∑ p : N.Partition,
          if onesCount p = s + 1 ∧ gtOnesCount p = m + s + 1 then z ^ nonOnePartsCount p else 0) *
          q ^ N)
      (q ^ (s + 1) / TauCeti.qPochhammer (z * q ^ 2) q s *
        (z ^ (m + s + 1) * q ^ ((m + s + 1) * (s + 2)) / TauCeti.qPochhammer q q (m + s + 1))) := by
  let v : ℕ → ℂ := fun a ↦ if 2 ≤ a ∧ a ≤ s + 1 then z else 0
  let u : ℕ → ℂ := fun a ↦ if a ≤ m + s + 1 then 1 else 0
  have hv : ∀ a : ℕ, 1 ≤ a → ‖v a‖ ≤ 1 := fun a _ ↦ by
    dsimp only [v]; split_ifs <;> [exact hz.le; simp]
  have hu : ∀ a : ℕ, 1 ≤ a → ‖u a‖ ≤ 1 := fun a _ ↦ by dsimp only [u]; split_ifs <;> simp
  have hn1 := summable_norm_sum_partWeight_mul_pow hv hq
  have hn2 := summable_norm_sum_partWeight_mul_pow hu hq
  have hsum_anti := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hn1 hn2)
  have hanti : HasSum
      (fun r : ℕ ↦ ∑ ij ∈ Finset.antidiagonal r,
        ((∑ α : ij.1.Partition, partWeight v α) * q ^ ij.1) *
          ((∑ γ : ij.2.Partition, partWeight u γ) * q ^ ij.2))
      ((TauCeti.qPochhammer (z * q ^ 2) q s)⁻¹ * (TauCeti.qPochhammer q q (m + s + 1))⁻¹) := by
    have heq : (TauCeti.qPochhammer (z * q ^ 2) q s)⁻¹ * (TauCeti.qPochhammer q q (m + s + 1))⁻¹ =
        ∑' r : ℕ, ∑ ij ∈ Finset.antidiagonal r,
          ((∑ α : ij.1.Partition, partWeight v α) * q ^ ij.1) *
            ((∑ γ : ij.2.Partition, partWeight u γ) * q ^ ij.2) := by
      rw [← (hasSum_partWeight_Icc_two s hz hq).tsum_eq,
        ← (hasSum_partWeight_le (m + s + 1) hq).tsum_eq]
      exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn1 hn2
    rw [heq]; exact hsum_anti.hasSum
  let n₀ := s + 1 + (m + s + 1) * (s + 2)
  have hscaled : HasSum
      (fun r : ℕ ↦
        (∑ p : (r + n₀).Partition,
          if onesCount p = s + 1 ∧ gtOnesCount p = m + s + 1 then z ^ nonOnePartsCount p else 0) *
            q ^ (r + n₀))
      (z ^ (m + s + 1) * q ^ n₀ *
        ((TauCeti.qPochhammer (z * q ^ 2) q s)⁻¹ * (TauCeti.qPochhammer q q (m + s + 1))⁻¹)) := by
    refine (hanti.mul_left (z ^ (m + s + 1) * q ^ n₀)).congr_fun fun r ↦ ?_
    calc (∑ p : (r + n₀).Partition,
            if onesCount p = s + 1 ∧ gtOnesCount p = m + s + 1 then
              z ^ nonOnePartsCount p else 0) * q ^ (r + n₀)
        = (z ^ (m + s + 1) * ∑ ij ∈ Finset.antidiagonal r,
            (∑ α : ij.1.Partition, partWeight v α) * (∑ γ : ij.2.Partition, partWeight u γ)) *
              (q ^ r * q ^ n₀) := by rw [crank_pos_ones_sum_eq, pow_add q r]
      _ = z ^ (m + s + 1) * q ^ n₀ *
            ∑ ij ∈ Finset.antidiagonal r,
              ((∑ α : ij.1.Partition, partWeight v α) * q ^ ij.1) *
                ((∑ γ : ij.2.Partition, partWeight u γ) * q ^ ij.2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hij, pow_add q ij.1]; ring
  have hinj : Function.Injective (fun r : ℕ ↦ r + n₀) := add_left_injective n₀
  have hsupp : ∀ N : ℕ, N ∉ Set.range (fun r : ℕ ↦ r + n₀) →
      (∑ p : N.Partition,
        if onesCount p = s + 1 ∧ gtOnesCount p = m + s + 1 then z ^ nonOnePartsCount p else 0) *
        q ^ N = 0 := fun N hN ↦ by
    have hlt : N < n₀ := by
      by_contra hle; push Not at hle; exact hN ⟨N - n₀, Nat.sub_add_cancel hle⟩
    have hzero : (∑ p : N.Partition,
        if onesCount p = s + 1 ∧ gtOnesCount p = m + s + 1 then z ^ nonOnePartsCount p else 0) =
        0 := Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hp ↦
      absurd (le_of_onesCount_gtOnesCount hp.1 hp.2) (not_le.mpr hlt)
    rw [hzero, zero_mul]
  have hres := (hinj.hasSum_iff hsupp).mp hscaled
  have hring : z ^ (m + s + 1) * q ^ n₀ *
      ((TauCeti.qPochhammer (z * q ^ 2) q s)⁻¹ * (TauCeti.qPochhammer q q (m + s + 1))⁻¹) =
      q ^ (s + 1) / TauCeti.qPochhammer (z * q ^ 2) q s *
        (z ^ (m + s + 1) * q ^ ((m + s + 1) * (s + 2)) / TauCeti.qPochhammer q q (m + s + 1)) := by
    dsimp only [n₀]; rw [pow_add q (s + 1), div_eq_mul_inv, div_eq_mul_inv]; ring
  rwa [hring] at hres

private lemma sum_prod_range_ite_ones_gtOnes {α : Type*} [AddCommMonoid α] {N : ℕ}
    (p : N.Partition) (x : α) :
    (∑ sm ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      if onesCount p = sm.1 + 1 ∧ gtOnesCount p = sm.2 + sm.1 + 1 then x else 0) =
      if 0 < onesCount p ∧ 0 ≤ crank p then x else 0 := by
  by_cases hpos : 0 < onesCount p ∧ 0 ≤ crank p
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    have hge := (nonneg_crank_iff_of_onesCount_pos hpos.1).mp hpos.2
    let s := onesCount p - 1
    let m := gtOnesCount p - onesCount p
    have hle := le_of_onesCount_gtOnesCount (p := p) (s := s) (m := m) (by omega) (by omega)
    have hmul : m + s + 1 ≤ (m + s + 1) * (s + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hmem : (s, m) ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (s, m)]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h
    · intro sm _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext (by omega) (by omega)) hne
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]
    refine Finset.sum_eq_zero fun sm _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd ⟨by omega, (nonneg_crank_iff_of_onesCount_pos (by omega)).mpr (by omega)⟩ hpos

/-- Decomposed combinatorial generating-function identity for `nonnegCrankCount` on
$\lVert z \rVert < 1$, $\lVert q \rVert < 1$. -/
theorem hasSum_crankGenFun_decomp {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (nonnegCrankCount n k : ℂ) * z ^ k) * q ^ n)
      ((TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ +
        ∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
          ∑' m : ℕ, z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
            TauCeti.qPochhammer q q (m + n + 1)) := by
  let H : ℕ × ℕ → ℕ → ℂ := fun sm N ↦
    (∑ p : N.Partition,
      if onesCount p = sm.1 + 1 ∧ gtOnesCount p = sm.2 + sm.1 + 1 then
        z ^ nonOnePartsCount p else 0) * q ^ N
  let S : ℕ → Finset (ℕ × ℕ) := fun N ↦ Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hsupp : ∀ N : ℕ, ∀ sm : ℕ × ℕ, sm ∉ S N → H sm N = 0 := fun N sm hsm ↦ by
    dsimp only [S] at hsm
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hsm
    have hzero : (∑ p : N.Partition,
        if onesCount p = sm.1 + 1 ∧ gtOnesCount p = sm.2 + sm.1 + 1 then
          z ^ nonOnePartsCount p else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hp ↦ ?_
      have hle := le_of_onesCount_gtOnesCount hp.1 hp.2
      have hpos : 1 ≤ sm.1 + 2 := by omega
      rcases hsm with h1 | h2 <;> nlinarith
    dsimp only [H]; rw [hzero, zero_mul]
  have hbound : ∀ N : ℕ, ∑ sm ∈ S N, ‖H sm N‖ ≤
      (Fintype.card N.Partition : ℝ) * ‖q‖ ^ N := fun N ↦ by
    have hnorm_sm : ∀ sm : ℕ × ℕ, ‖H sm N‖ ≤
        (∑ p : N.Partition,
          if onesCount p = sm.1 + 1 ∧ gtOnesCount p = sm.2 + sm.1 + 1 then
            (1 : ℝ) else 0) * ‖q‖ ^ N := fun sm ↦ by
      dsimp only [H]
      rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) N)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      split_ifs <;> [exact (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg z) hz.le); simp]
    calc ∑ sm ∈ S N, ‖H sm N‖
        ≤ ∑ sm ∈ S N,
            (∑ p : N.Partition,
              if onesCount p = sm.1 + 1 ∧ gtOnesCount p = sm.2 + sm.1 + 1 then
                (1 : ℝ) else 0) * ‖q‖ ^ N := Finset.sum_le_sum fun sm _ ↦ hnorm_sm sm
      _ = (∑ p : N.Partition, ∑ sm ∈ S N,
            if onesCount p = sm.1 + 1 ∧ gtOnesCount p = sm.2 + sm.1 + 1 then
              (1 : ℝ) else 0) * ‖q‖ ^ N := by rw [← Finset.sum_mul, Finset.sum_comm]
      _ ≤ (∑ _p : N.Partition, (1 : ℝ)) * ‖q‖ ^ N := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ ?_)
            (pow_nonneg (norm_nonneg q) N)
          rw [sum_prod_range_ite_ones_gtOnes]; split_ifs <;> norm_num
      _ = (Fintype.card N.Partition : ℝ) * ‖q‖ ^ N := by simp
  obtain ⟨hsum_prod, hfib⟩ := hasSum_sum_finset_eq_tsum_tsum hq H S hsupp hbound
  have houter : Summable fun sm : ℕ × ℕ ↦ ∑' N : ℕ, H sm N := hsum_prod.prod
  have hrow : ∀ s m : ℕ, ∑' N : ℕ, H (s, m) N =
      q ^ (s + 1) / TauCeti.qPochhammer (z * q ^ 2) q s *
        (z ^ (m + s + 1) * q ^ ((m + s + 1) * (s + 2)) / TauCeti.qPochhammer q q (m + s + 1)) :=
    fun s m ↦ (hasSum_crank_pos_ones s m hz hq).tsum_eq
  have heq_rhs : (∑' sm : ℕ × ℕ, ∑' N : ℕ, H sm N) =
      ∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
        ∑' m : ℕ, z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
          TauCeti.qPochhammer q q (m + n + 1) := by
    rw [houter.tsum_prod]
    refine tsum_congr fun s ↦ ?_
    simp_rw [hrow s]; exact tsum_mul_left
  rw [heq_rhs] at hfib
  have h0 : HasSum (fun N : ℕ ↦
      (∑ p : N.Partition, if onesCount p = 0 then z ^ nonOnePartsCount p else 0) * q ^ N)
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ := by
    refine (hasSum_noOnes hz hq).congr_fun fun N ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp only [onesCount_eq_zero_iff_notMem]
  refine (h0.add hfib).congr_fun fun N ↦ ?_
  rw [sum_nonnegCrankCount_mul_pow]
  dsimp only [H]
  rw [← Finset.sum_mul, ← add_mul]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_prod_range_ite_ones_gtOnes]
  by_cases h10 : onesCount p = 0
  · have hcr := nonneg_crank_of_onesCount_eq_zero h10
    simp only [h10, hcr, ↓reduceIte, Nat.lt_irrefl, false_and, add_zero]
  · have hpos1 : 0 < onesCount p := Nat.pos_of_ne_zero h10
    simp only [h10, hpos1, ↓reduceIte, zero_add, true_and]

end Papers.arxiv_2508_17491
