module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.Eigenvalues

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisible-Case Eigenvalues (`k ∣ n`), Binomial Identity, and Non-Divisible Lift

This module formalizes Section 4 (`\label{pr:eig_k_div_n}` and `\label{le:binomial}`) of
Jan Petr and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`), and establishes the
permutation lift `mul_bCoeff_of_not_dvd_eq` reducing non-divisible `b_{l,j}` computations to
block-containment counting.

## Main declarations

* `bCoeff_of_dvd_of_lt`, `bCoeff_of_dvd_self`, `bCoeff_of_dvd_zero`,
  `bCoeff_of_dvd_self_real`, `bCoeff_of_dvd_zero_real`, `wreathEigenvalue_of_dvd`:
  **Proposition `pr:eig_k_div_n`** (`main.tex:461-487`), evaluating `b_{l,j}` and `λ_l` when
  `k ∣ n`.
* `sum_choose_mul_choose`, `sum_antidiagonal_choose_mul_choose`:
  **Lemma `le:binomial`** (`main.tex:491-500`), `∑_{x+y=γ} C(x, α) C(y, β) = C(γ + 1, α + β + 1)`.
* `mul_bCoeff_of_not_dvd_eq`: permutation lift expressing `(2 * (g!)^m) * b_{l,j}` as the sum of
  `#{i : ZMod m | [l]_n.map τ ⊆ B_i}` over `τ` mapping `shiftBlock` to `[k]_n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 4
(lines 459–500): `\label{pr:eig_k_div_n}` and `\label{le:binomial}`.

## Formalization Notes

None in this module. (The standing range `2 * k < n` from Section 1/Section 3 applies to `λ_l`
in `\label{pr:eig_k_div_n}`; `b_{l,0}` holds for `2 * k ≤ n` and `b_{l,l}` for `1 ≤ l ≤ k ≤ n`.)
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

/-! ### 1. The Divisible Case `k ∣ n` -/

private lemma wreath_val_pairwiseDisjoint_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (hdvd : k ∣ n) (ℱ : Wreath n k) :
    (ℱ.val : Set (Finset (ZMod n))).PairwiseDisjoint id := by
  have hg : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have hgcd : Nat.gcd n k = k := Nat.gcd_eq_right hdvd
  have hkg : k / Nat.gcd n k = 1 := by rw [hgcd, Nat.div_self hk1]
  have hid : ((wreathId n k).val : Set (Finset (ZMod n))).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨j₁, rfl⟩ := (mem_wreathId_iff B₁).mp hB₁
    obtain ⟨j₂, rfl⟩ := (mem_wreathId_iff B₂).mp hB₂
    have hblk : ∀ j : ZMod (n / Nat.gcd n k),
        Finset.cyclicShiftBlock n k ((j.val : ZMod n) * (Nat.gcd n k : ZMod n)) =
          gBlock n (Nat.gcd n k) j := fun j ↦ by
      rw [cyclicShiftBlock_k_eq_biUnion_gBlock j, hkg, Finset.range_one, Finset.singleton_biUnion,
        Nat.cast_zero, add_zero]
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [hblk j₁] at hx₁
    rw [hblk j₂] at hx₂
    have hj : j₁ = j₂ :=
      ((blockEquiv_fst_eq_iff hg x j₁).mpr hx₁).symm.trans
        ((blockEquiv_fst_eq_iff hg x j₂).mpr hx₂)
    exact hne (by subst hj; rfl)
  obtain ⟨π, hπ⟩ := ℱ.isWreath
  have hval : ℱ.val = (π • wreathId n k).val := by
    rw [wreathId_def, smul_wreathObj, mul_one, wreathObj_val, hπ]
  rw [hval, smul_wreath_val]
  intro S₁ hS₁ S₂ hS₂ hne
  obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hS₁
  obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hS₂
  have hBne : B₁ ≠ B₂ := fun h ↦ hne (h ▸ rfl)
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hy₁
  obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_map.mp hy₂
  have hx : x₁ = x₂ := π.injective hxEq.symm
  subst hx
  exact Finset.disjoint_left.mp (hid hB₁ hB₂ hBne) hx₁ hx₂

private lemma baseInterval_eq_cyclicShiftBlock_zero (n l : ℕ) (hl : l ≤ n) :
    (baseInterval n l hl).1 = Finset.cyclicShiftBlock n l 0 := by
  ext z
  simp only [mem_baseInterval_iff, Finset.mem_cyclicShiftBlock, zero_add]
  exact ⟨fun ⟨i, hi1, hil, hz⟩ ↦ ⟨i, ⟨hi1, hil⟩, hz.symm⟩,
    fun ⟨t, ht, hz⟩ ↦ ⟨t, ht.1, ht.2, hz.symm⟩⟩

private lemma shiftBlock_self_eq_baseInterval {n k l : ℕ} (hk : k ≤ n) :
    shiftBlock n k l l hk = baseInterval n k hk := by
  apply Subtype.ext
  rw [shiftBlock_val, baseInterval_eq_cyclicShiftBlock_zero, Nat.sub_self, Nat.cast_zero]

private lemma card_wreath_containing_pair_mul_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) (hdvd : k ∣ n) {S T : Johnson.Slice (ZMod n) k}
    (hdisj : Disjoint S.1 T.1) :
    #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) *
        (k.factorial ^ (n / k - 2) * (n / k - 2).factorial) =
      (n - 2 * k).factorial := by
  have hkn : k ≤ n := by omega
  have hcnt := card_perm_wreathObj_mem_eq n k
    (Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val)
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
      wreathObj n k π ∈ Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) =
      Finset.univ.filter fun π : Equiv.Perm (ZMod n) ↦
        S.1 ∈ (wreathObj n k π).val ∧ T.1 ∈ (wreathObj n k π).val := by
    ext π; simp
  rw [hfilt, card_perm_containing_two_disjoint_of_dvd hk1 h2k hdvd hdisj,
    card_stabilizer_wreathId_of_dvd hk1 hkn hdvd] at hcnt
  have hm2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by simpa [mul_comm] using h2k)
  have hpow : k.factorial ^ (n / k) = k.factorial ^ 2 * k.factorial ^ (n / k - 2) := by
    conv_lhs => rw [show n / k = (n / k - 2) + 2 by omega]
    rw [pow_add, mul_comm]
  have hfac : (n / k).factorial = (n / k) * (n / k - 1) * (n / k - 2).factorial := by
    have h1 : (n / k).factorial = (n / k) * (n / k - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    have h2 : (n / k - 1).factorial = (n / k - 1) * (n / k - 2).factorial := by
      have h := (Nat.mul_factorial_pred (by omega : n / k - 1 ≠ 0)).symm
      rwa [show n / k - 1 - 1 = n / k - 2 by omega] at h
    rw [h1, h2, mul_assoc]
  have hc_pos : 0 < (n / k) * (n / k - 1) * k.factorial ^ 2 :=
    mul_pos (mul_pos (by omega) (by omega)) (pow_pos (Nat.factorial_pos k) 2)
  have hmul : #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) *
      (k.factorial ^ (n / k - 2) * (n / k - 2).factorial) *
      ((n / k) * (n / k - 1) * k.factorial ^ 2) =
      (n - 2 * k).factorial * ((n / k) * (n / k - 1) * k.factorial ^ 2) := by
    calc
      #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) *
          (k.factorial ^ (n / k - 2) * (n / k - 2).factorial) *
          ((n / k) * (n / k - 1) * k.factorial ^ 2)
          = #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T.1 ∈ ℱ.val) *
              (k.factorial ^ (n / k) * (n / k).factorial) := by
            rw [hpow, hfac]; ring
      _ = (n / k) * (n / k - 1) * k.factorial ^ 2 * (n - 2 * k).factorial := hcnt.symm
      _ = (n - 2 * k).factorial * ((n / k) * (n / k - 1) * k.factorial ^ 2) := by ring
  exact Nat.eq_of_mul_eq_mul_right hc_pos hmul

/-- **Proposition `pr:eig_k_div_n` (`0 < j < l`)** (`main.tex:467`): when `k ∣ n`, `l ≤ k`,
`2 * k ≤ n`, and `0 < j < l`, we have `b_{l,j} = 0`. -/
theorem bCoeff_of_dvd_of_lt {n k l j : ℕ} [NeZero n] (hlk : l ≤ k)
    (h2k : 2 * k ≤ n) (hdvd : k ∣ n) (hj0 : 0 < j) (hjl : j < l) :
    bCoeff n k l j = 0 := by
  have hk : k ≤ n := by omega
  have hl : l ≤ n := hlk.trans hk
  rw [bCoeff_eq_sum_filter hl hk]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases hAS : (baseInterval n l hl).1 ⊆ S.1
  · rw [ite_eq_left hAS, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ℱ _ ⟨hSℱ, hTℱ⟩
    have hinter := card_inter_shiftBlock_baseInterval hk hjl.le hlk h2k hl
    have hne_ST : S.1 ≠ (shiftBlock n k l j hk).1 := by
      intro hEq
      have hsub : (baseInterval n l hl).1 ⊆ (shiftBlock n k l j hk).1 := hEq ▸ hAS
      have hinter_eq : (shiftBlock n k l j hk).1 ∩ (baseInterval n l hl).1 =
          (baseInterval n l hl).1 := Finset.inter_eq_right.mpr hsub
      rw [hinter_eq, (baseInterval n l hl).2] at hinter
      omega
    have hne_inter : ((shiftBlock n k l j hk).1 ∩ (baseInterval n l hl).1).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne_inter
    obtain ⟨hxT, hxA⟩ := Finset.mem_inter.mp hx
    have hdisj := wreath_val_pairwiseDisjoint_of_dvd (by omega) hdvd ℱ hSℱ hTℱ hne_ST
    exact Finset.disjoint_left.mp hdisj (hAS hxA) hxT
  · rw [ite_eq_right hAS]

/-- **Proposition `pr:eig_k_div_n` (`j = l`)** (`main.tex:468`): when `k ∣ n` and `1 ≤ l ≤ k ≤ n`,
`b_{l,l} = (n - k)! / (k!^{n/k - 1} (n/k - 1)!)`. -/
theorem bCoeff_of_dvd_self {n k l : ℕ} [NeZero n] (hl1 : 1 ≤ l) (hlk : l ≤ k) (hk : k ≤ n)
    (hdvd : k ∣ n) :
    bCoeff n k l l = (n - k).factorial / (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) := by
  have hl : l ≤ n := hlk.trans hk
  rw [bCoeff_eq_sum_filter hl hk]
  let T₀ : Johnson.Slice (ZMod n) k := shiftBlock n k l l hk
  have hAT₀ : (baseInterval n l hl).1 ⊆ T₀.1 := by
    change (baseInterval n l hl).1 ⊆ (shiftBlock n k l l hk).1
    rw [shiftBlock_self_eq_baseInterval hk]
    intro x hx
    rw [mem_baseInterval_iff] at hx ⊢
    obtain ⟨i, hi1, hil, rfl⟩ := hx
    exact ⟨i, hi1, hil.trans hlk, rfl⟩
  have hsingle : (∑ S : Johnson.Slice (ZMod n) k,
      if (baseInterval n l hl).1 ⊆ S.1 then
        #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T₀.1 ∈ ℱ.val) else 0) =
      #(Finset.univ.filter fun ℱ : Wreath n k ↦ T₀.1 ∈ ℱ.val) := by
    rw [Finset.sum_eq_single T₀]
    · rw [ite_eq_left hAT₀]
      congr 1; ext ℱ; simp
    · intro S _ hSne
      by_cases hAS : (baseInterval n l hl).1 ⊆ S.1
      · rw [ite_eq_left hAS, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ℱ _ ⟨hSℱ, hTℱ⟩
        have hAne : (baseInterval n l hl).1.Nonempty :=
          Finset.card_pos.mp (by rw [(baseInterval n l hl).2]; omega)
        obtain ⟨x, hxA⟩ := hAne
        have hne_val : S.1 ≠ T₀.1 := fun h ↦ hSne (Subtype.ext h)
        have hdisj := wreath_val_pairwiseDisjoint_of_dvd (by omega) hdvd ℱ hSℱ hTℱ hne_val
        exact Finset.disjoint_left.mp hdisj (hAS hxA) (hAT₀ hxA)
      · rw [ite_eq_right hAS]
    · simp
  rw [hsingle]
  exact card_wreath_containing_of_dvd' (by omega) hk hdvd T₀

/-- Real division form of `bCoeff_of_dvd_self` (`main.tex:468`). -/
theorem bCoeff_of_dvd_self_real {n k l : ℕ} [NeZero n] (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (hk : k ≤ n) (hdvd : k ∣ n) :
    (bCoeff n k l l : ℝ) =
      ((n - k).factorial : ℝ) /
        ((k.factorial : ℝ) ^ (n / k - 1) * ((n / k - 1).factorial : ℝ)) := by
  let T₀ : Johnson.Slice (ZMod n) k := shiftBlock n k l l hk
  have hmul : (bCoeff n k l l : ℝ) *
      ((k.factorial : ℝ) ^ (n / k - 1) * ((n / k - 1).factorial : ℝ)) =
      ((n - k).factorial : ℝ) := by
    have hnat : bCoeff n k l l = #(Finset.univ.filter fun ℱ : Wreath n k ↦ T₀.1 ∈ ℱ.val) := by
      rw [bCoeff_of_dvd_self hl1 hlk hk hdvd]
      exact (card_wreath_containing_of_dvd' (by omega) hk hdvd T₀).symm
    rw [hnat]
    exact_mod_cast card_wreath_containing_mul_of_dvd' (by omega) hk hdvd T₀
  have hden_ne : (k.factorial : ℝ) ^ (n / k - 1) * ((n / k - 1).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (eq_div_iff hden_ne).mpr hmul

/-- **Proposition `pr:eig_k_div_n` (`j = 0`)** (`main.tex:466`): when `k ∣ n`, `1 ≤ l ≤ k`,
and `2 * k ≤ n`,
`b_{l,0} = ((n - 2k)! / (k!^{n/k - 2} (n/k - 2)!)) * C(n - k - l, k - l)`. -/
theorem bCoeff_of_dvd_zero {n k l : ℕ} [NeZero n] (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k ≤ n) (hdvd : k ∣ n) :
    bCoeff n k l 0 =
      ((n - 2 * k).factorial / (k.factorial ^ (n / k - 2) * (n / k - 2).factorial)) *
        (n - k - l).choose (k - l) := by
  have hk : k ≤ n := by omega
  have hl : l ≤ n := hlk.trans hk
  rw [bCoeff_eq_sum_filter hl hk]
  let A₀ := (baseInterval n l hl).1
  let T₀ : Johnson.Slice (ZMod n) k := shiftBlock n k l 0 hk
  have hinter0 : (T₀.1 ∩ A₀).card = 0 :=
    card_inter_shiftBlock_baseInterval hk (Nat.zero_le l) hlk h2k hl
  have hdisj_AT : Disjoint A₀ T₀.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
    rw [Finset.inter_comm]
    exact Finset.card_eq_zero.mp hinter0)
  let q : ℕ := (n - 2 * k).factorial / (k.factorial ^ (n / k - 2) * (n / k - 2).factorial)
  have hterm : ∀ S : Johnson.Slice (ZMod n) k,
      (if A₀ ⊆ S.1 then
          #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T₀.1 ∈ ℱ.val) else 0) =
        if A₀ ⊆ S.1 ∧ Disjoint S.1 T₀.1 then q else 0 := fun S ↦ by
    by_cases hAS : A₀ ⊆ S.1
    · by_cases hdisjST : Disjoint S.1 T₀.1
      · rw [ite_eq_left hAS, ite_eq_left ⟨hAS, hdisjST⟩]
        exact card_wreath_containing_pair_of_dvd (by omega) h2k hdvd hdisjST
      · rw [ite_eq_left hAS, ite_eq_right (fun h ↦ hdisjST h.2), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro ℱ _ ⟨hSℱ, hTℱ⟩
        have hAne : A₀.Nonempty := Finset.card_pos.mp (by rw [(baseInterval n l hl).2]; omega)
        obtain ⟨x, hxA⟩ := hAne
        have hne_ST : S.1 ≠ T₀.1 := fun hEq ↦
          Finset.disjoint_left.mp hdisj_AT hxA (hEq ▸ hAS hxA)
        exact hdisjST (wreath_val_pairwiseDisjoint_of_dvd (by omega) hdvd ℱ hSℱ hTℱ hne_ST)
    · rw [ite_eq_right hAS, ite_eq_right (fun h ↦ hAS h.1)]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S,
    ← Finset.sum_filter (fun S : Johnson.Slice (ZMod n) k ↦ A₀ ⊆ S.1 ∧ Disjoint S.1 T₀.1)
      (fun _ ↦ q),
    Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  let R : Finset (ZMod n) := Finset.univ \ (A₀ ∪ T₀.1)
  have hR_card : R.card = n - k - l := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_union_of_disjoint hdisj_AT, (baseInterval n l hl).2, T₀.2]
    omega
  have hbij : #(Finset.univ.filter fun S : Johnson.Slice (ZMod n) k ↦
      A₀ ⊆ S.1 ∧ Disjoint S.1 T₀.1) = #(R.powersetCard (k - l)) := by
    refine Finset.card_bij (fun S _ ↦ S.1 \ A₀) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hAS, hdisjST⟩ := (Finset.mem_filter.mp hS).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨hxS, hxnA⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxU ↦ ?_⟩
        rcases Finset.mem_union.mp hxU with hxA | hxT
        · exact hxnA hxA
        · exact Finset.disjoint_left.mp hdisjST hxS hxT
      · rw [Finset.card_sdiff_of_subset hAS, S.2, (baseInterval n l hl).2]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := (Finset.mem_filter.mp hS₁).2.1
      have h2 := (Finset.mem_filter.mp hS₂).2.1
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
    · intro U hU
      obtain ⟨hUR, hUc⟩ := Finset.mem_powersetCard.mp hU
      have hdisj_AU : Disjoint A₀ U := Finset.disjoint_left.mpr fun x hxA hxU ↦
        (Finset.mem_sdiff.mp (hUR hxU)).2 (Finset.mem_union_left _ hxA)
      have hdisj_UT : Disjoint U T₀.1 := Finset.disjoint_left.mpr fun x hxU hxT ↦
        (Finset.mem_sdiff.mp (hUR hxU)).2 (Finset.mem_union_right _ hxT)
      let S : Johnson.Slice (ZMod n) k := ⟨A₀ ∪ U, by
        rw [Finset.card_union_of_disjoint hdisj_AU, (baseInterval n l hl).2, hUc]
        omega⟩
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
        Finset.disjoint_union_left.mpr ⟨hdisj_AT, hdisj_UT⟩⟩, ?_⟩
      change (A₀ ∪ U) \ A₀ = U
      rw [Finset.union_sdiff_cancel_left hdisj_AU]
  rw [hbij, Finset.card_powersetCard, hR_card]

/-- Real division form of `bCoeff_of_dvd_zero` (`main.tex:466`). -/
theorem bCoeff_of_dvd_zero_real {n k l : ℕ} [NeZero n] (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k ≤ n) (hdvd : k ∣ n) :
    (bCoeff n k l 0 : ℝ) =
      (((n - 2 * k).factorial : ℝ) /
          ((k.factorial : ℝ) ^ (n / k - 2) * ((n / k - 2).factorial : ℝ))) *
        ((n - k - l).choose (k - l) : ℝ) := by
  have hk : k ≤ n := by omega
  let T₀ : Johnson.Slice (ZMod n) k := shiftBlock n k l 0 hk
  have hrem : k ≤ #(Finset.univ \ T₀.1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, T₀.2]
    omega
  obtain ⟨S₀_val, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hrem
  let S₀ : Johnson.Slice (ZMod n) k := ⟨S₀_val, hS₀_card⟩
  have hdisj₀ : Disjoint S₀.1 T₀.1 := Finset.disjoint_left.mpr fun x hxS hxT ↦
    (Finset.mem_sdiff.mp (hS₀_sub hxS)).2 hxT
  have hcnt_mul := card_wreath_containing_pair_mul_of_dvd (by omega) h2k hdvd hdisj₀
  have hcnt_div := card_wreath_containing_pair_of_dvd (by omega) h2k hdvd hdisj₀
  have hq_mul : ((n - 2 * k).factorial / (k.factorial ^ (n / k - 2) * (n / k - 2).factorial) *
      (k.factorial ^ (n / k - 2) * (n / k - 2).factorial)) = (n - 2 * k).factorial := by
    rw [← hcnt_div]; exact hcnt_mul
  have hq_real :
      (((n - 2 * k).factorial / (k.factorial ^ (n / k - 2) * (n / k - 2).factorial) : ℕ) : ℝ) =
        ((n - 2 * k).factorial : ℝ) /
          ((k.factorial : ℝ) ^ (n / k - 2) * ((n / k - 2).factorial : ℝ)) := by
    have hden_ne : (k.factorial : ℝ) ^ (n / k - 2) * ((n / k - 2).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact (eq_div_iff hden_ne).mpr (by exact_mod_cast hq_mul)
  rw [bCoeff_of_dvd_zero hl1 hlk h2k hdvd, Nat.cast_mul, hq_real]

/-- **Proposition `pr:eig_k_div_n`** (`main.tex:472-474`): for `2 ≤ l ≤ k`, `2 * k < n`, and
`k ∣ n`,
`λ_l = (n - k)! / (k!^{n/k-1}(n/k-1)!) + (-1)^l ((n - 2k)! / (k!^{n/k-2}(n/k-2)!))`
times `C(n - k - l, k - l)`. -/
theorem wreathEigenvalue_of_dvd {n l k : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k < n) (hdvd : k ∣ n) :
    wreathEigenvalue n l k =
      ((n - k).factorial : ℝ) /
          ((k.factorial : ℝ) ^ (n / k - 1) * ((n / k - 1).factorial : ℝ)) +
        (-1 : ℝ) ^ l *
          ((((n - 2 * k).factorial : ℝ) /
              ((k.factorial : ℝ) ^ (n / k - 2) * ((n / k - 2).factorial : ℝ))) *
            ((n - k - l).choose (k - l) : ℝ)) := by
  rw [wreathEigenvalue_eq_sum_bCoeff hl2 hlk h2k]
  have hl_mem : l ∈ Finset.Icc 0 l := Finset.mem_Icc.mpr ⟨Nat.zero_le l, le_rfl⟩
  have h0_mem : 0 ∈ (Finset.Icc 0 l).erase l :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨Nat.zero_le 0, Nat.zero_le l⟩⟩
  rw [← Finset.add_sum_erase _ _ hl_mem, ← Finset.add_sum_erase _ _ h0_mem]
  have hmid : ∑ j ∈ ((Finset.Icc 0 l).erase l).erase 0,
      (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (bCoeff n k l j : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hj0, hj_er⟩ := Finset.mem_erase.mp hj
    obtain ⟨hjl, hj_icc⟩ := Finset.mem_erase.mp hj_er
    obtain ⟨_, hjle⟩ := Finset.mem_Icc.mp hj_icc
    have hb0 : bCoeff n k l j = 0 :=
      bCoeff_of_dvd_of_lt hlk h2k.le hdvd (Nat.pos_of_ne_zero hj0) (by omega)
    rw [hb0, Nat.cast_zero, mul_zero]
  rw [hmid, add_zero, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    bCoeff_of_dvd_self_real (by omega) hlk (by omega) hdvd,
    bCoeff_of_dvd_zero_real (by omega) hlk h2k.le hdvd]

/-! ### 2. Binomial Identity -/

/-- **Lemma `le:binomial`** (`main.tex:491-500`): for all nonnegative integers `α, β, γ`,
`∑_{x = 0}^γ C(x, α) C(γ - x, β) = C(γ + 1, α + β + 1)`. -/
theorem sum_choose_mul_choose (α β γ : ℕ) :
    ∑ x ∈ Finset.range (γ + 1), x.choose α * (γ - x).choose β =
      (γ + 1).choose (α + β + 1) := by
  induction γ generalizing α β with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    cases α with
    | zero =>
      cases β with
      | zero => simp
      | succ β =>
        rw [Nat.choose_zero_succ, mul_zero, zero_add, Nat.choose_eq_zero_of_lt (by omega)]
    | succ α =>
      rw [Nat.choose_zero_succ, zero_mul, Nat.choose_eq_zero_of_lt (by omega)]
  | succ γ ih =>
    cases α with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      have hrefl : ∑ x ∈ Finset.range (γ + 2), (γ + 1 - x).choose β =
          ∑ y ∈ Finset.range (γ + 2), y.choose β := by
        simpa [show γ + 2 - 1 = γ + 1 by omega] using
          Finset.sum_range_reflect (fun y ↦ y.choose β) (γ + 2)
      rw [hrefl, Finset.sum_range_succ]
      have h0 := ih 0 β
      simp only [Nat.choose_zero_right, one_mul] at h0
      have hrefl0 : ∑ x ∈ Finset.range (γ + 1), (γ - x).choose β =
          ∑ y ∈ Finset.range (γ + 1), y.choose β := by
        simpa [show γ + 1 - 1 = γ by omega] using
          Finset.sum_range_reflect (fun y ↦ y.choose β) (γ + 1)
      rw [hrefl0] at h0
      rw [h0, zero_add, add_comm, ← Nat.choose_succ_succ]
    | succ α =>
      rw [Finset.sum_range_succ', Nat.choose_zero_succ, zero_mul, add_zero]
      have hsplit : ∑ u ∈ Finset.range (γ + 1),
          (u + 1).choose (α + 1) * (γ + 1 - (u + 1)).choose β =
          (∑ u ∈ Finset.range (γ + 1), u.choose (α + 1) * (γ - u).choose β) +
            ∑ u ∈ Finset.range (γ + 1), u.choose α * (γ - u).choose β := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [show γ + 1 - (u + 1) = γ - u by omega, Nat.choose_succ_succ, add_comm (u.choose α),
          add_mul]
      rw [hsplit, ih (α + 1) β, ih α β, add_comm ((γ + 1).choose (α + 1 + β + 1)),
        show α + 1 + β + 1 = (α + β + 1) + 1 by omega, ← Nat.choose_succ_succ]

/-- Antidiagonal formulation of **Lemma `le:binomial`**:
`∑_{(x, y) ∈ antidiagonal γ} C(x, α) C(y, β) = C(γ + 1, α + β + 1)`. -/
theorem sum_antidiagonal_choose_mul_choose (α β γ : ℕ) :
    ∑ p ∈ Finset.antidiagonal γ, p.1.choose α * p.2.choose β =
      (γ + 1).choose (α + β + 1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ x.choose α * y.choose β)]
  exact sum_choose_mul_choose α β γ

/-! ### 3. Permutation Lift for Non-Divisible `bCoeff` (`k ∤ n`) -/

private lemma zmod_mul_g_eq_mod' {n g : ℕ} [NeZero n] (hg : g ∣ n) (a : ℕ) :
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    (((a : ZMod (n / g)).val : ZMod n) * (g : ZMod n)) = ((a * g : ℕ) : ZMod n) := by
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  rw [ZMod.val_natCast (n / g) a]
  have hdiv : a % (n / g) + (n / g) * (a / (n / g)) = a := Nat.mod_add_div a (n / g)
  have hmul : (a % (n / g)) * g + n * (a / (n / g)) = a * g := by
    calc
      (a % (n / g)) * g + n * (a / (n / g))
          = (a % (n / g)) * g + (n / g * g) * (a / (n / g)) := by rw [Nat.div_mul_cancel hg]
      _ = (a % (n / g) + (n / g) * (a / (n / g))) * g := by ring
      _ = a * g := by rw [hdiv]
  have hcast := congrArg (fun z : ℕ ↦ (z : ZMod n)) hmul
  push_cast at hcast ⊢
  simpa [ZMod.natCast_self] using hcast

private lemma cyclicShiftBlock_inj_of_not_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
    Function.Injective (fun i : ZMod (n / g) ↦
      Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) := by
  intro g hg _ i₁ i₂ hEq
  have hk_lt : k < n := by
    rcases eq_or_lt_of_le h2k with h | h
    · exfalso; exact hndvd ⟨2, by linarith⟩
    · omega
  have hc := Finset.cyclicShiftBlock_injective hk1 hk_lt hEq
  have hc' : ((i₁.val * g : ℕ) : ZMod n) = ((i₂.val * g : ℕ) : ZMod n) := by
    calc
      ((i₁.val * g : ℕ) : ZMod n) = (i₁.val : ZMod n) * (g : ZMod n) := by push_cast; rfl
      _ = (i₂.val : ZMod n) * (g : ZMod n) := hc
      _ = ((i₂.val * g : ℕ) : ZMod n) := by push_cast; rfl
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  have hm_eq : (n / g) * g = n := Nat.div_mul_cancel hg
  have hlt1 : i₁.val * g < n :=
    (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt i₁) hg_pos).trans_eq hm_eq
  have hlt2 : i₂.val * g < n :=
    (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt i₂) hg_pos).trans_eq hm_eq
  have hmod := congrArg ZMod.val hc'
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hmod
  have hv : i₁.val = i₂.val := Nat.eq_of_mul_eq_mul_right hg_pos hmod
  rw [← ZMod.natCast_zmod_val i₁, ← ZMod.natCast_zmod_val i₂, hv]

private lemma map_cyclicShiftBlock_addLeft_g {n k : ℕ} [NeZero n]
    (c u : ZMod (n / Nat.gcd n k)) :
    let g := Nat.gcd n k
    let κ : Equiv.Perm (ZMod n) := Equiv.addLeft ((c.val : ZMod n) * (g : ZMod n))
    (Finset.cyclicShiftBlock n k ((u.val : ZMod n) * (g : ZMod n))).map κ.toEmbedding =
      Finset.cyclicShiftBlock n k (((u + c).val : ZMod n) * (g : ZMod n)) := by
  intro g κ
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  have hadd : (c.val : ZMod n) * (g : ZMod n) + (u.val : ZMod n) * (g : ZMod n) =
      ((u + c).val : ZMod n) * (g : ZMod n) := by
    have huc : u + c = ((u.val + c.val : ℕ) : ZMod (n / g)) := by push_cast; simp
    rw [huc, zmod_mul_g_eq_mod' hg]
    push_cast; ring
  ext z
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_cyclicShiftBlock, κ,
    Equiv.coe_addLeft]
  constructor
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [← hadd]; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(u.val : ZMod n) * (g : ZMod n) + (t : ZMod n), ⟨t, ht, rfl⟩, ?_⟩
    rw [← hadd]; ring

private lemma map_comp_perm {α : Type*} (κ τ : Equiv.Perm α) (S : Finset α) :
    S.map (κ * τ).toEmbedding = (S.map τ.toEmbedding).map κ.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨τ x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- **Non-divisible permutation lift**: when `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`, and `l ≤ n`,
`(2 * (g!)^m) * b_{l,j}` equals the sum, over all permutations `τ` sending `shiftBlock` to
`[k]_n`, of the number of `k`-blocks `B_i` of `wreathId n k` containing `[l]_n.map τ`. -/
theorem mul_bCoeff_of_not_dvd_eq {n k l j : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) (hl : l ≤ n) :
    let g := Nat.gcd n k
    let hg : g ∣ n := Nat.gcd_dvd_left n k
    let m := n / g
    let _ : NeZero m := ⟨(div_pos_of_dvd hg).ne'⟩
    (2 * g.factorial ^ m) * bCoeff n k l j =
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) ↦
          (shiftBlock n k l j (by omega : k ≤ n)).1.map τ.toEmbedding =
            (baseInterval n k (by omega : k ≤ n)).1),
        #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          (baseInterval n l hl).1.map τ.toEmbedding ⊆
            Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) := by
  intro g hg m _
  have hk : k ≤ n := by omega
  have hm_pos : 0 < m := div_pos_of_dvd hg
  let A₀ := (baseInterval n l hl).1
  let B₀ := (baseInterval n k hk).1
  let T₀ := (shiftBlock n k l j hk).1
  let blk : ZMod m → Finset (ZMod n) := fun i ↦
    Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))
  have hblk0 : blk 0 = B₀ := by
    dsimp only [blk, B₀]
    rw [ZMod.val_zero, Nat.cast_zero, zero_mul, baseInterval_eq_cyclicShiftBlock_zero]
  have hblk_inj : Function.Injective blk := cyclicShiftBlock_inj_of_not_dvd hk1 h2k hndvd
  have hstab := card_stabilizer_wreathId_of_not_dvd hk1 h2k hndvd
  have hmul_stab : m * ((2 * g.factorial ^ m) * bCoeff n k l j) =
      bCoeff n k l j *
        Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) := by
    rw [hstab]
    change m * ((2 * g.factorial ^ m) * bCoeff n k l j) =
      bCoeff n k l j * (2 * m * g.factorial ^ m)
    ring
  have hleft_eq : m * ((2 * g.factorial ^ m) * bCoeff n k l j) =
      ∑ σ : Equiv.Perm (ZMod n),
        if T₀ ∈ (wreathObj n k σ).val then
          ∑ S : Johnson.Slice (ZMod n) k,
            if A₀ ⊆ S.1 ∧ S.1 ∈ (wreathObj n k σ).val then 1 else 0
        else 0 := by
    rw [hmul_stab, bCoeff_eq_sum_filter hl hk, Finset.sum_mul]
    have hterm : ∀ S : Johnson.Slice (ZMod n) k,
        (if A₀ ⊆ S.1 then
            #(Finset.univ.filter fun ℱ : Wreath n k ↦ S.1 ∈ ℱ.val ∧ T₀ ∈ ℱ.val) else 0) *
          Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) =
          ∑ σ : Equiv.Perm (ZMod n),
            if A₀ ⊆ S.1 ∧ S.1 ∈ (wreathObj n k σ).val ∧ T₀ ∈ (wreathObj n k σ).val
            then 1 else 0 := fun S ↦ by
      by_cases hAS : A₀ ⊆ S.1
      · rw [ite_eq_left hAS, ← card_perm_wreathObj_mem_eq, Finset.sum_boole, Nat.cast_id]
        congr 1; ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hAS]
      · rw [ite_eq_right hAS, zero_mul]
        symm
        exact Finset.sum_eq_zero fun σ _ ↦ ite_eq_right (fun h ↦ hAS h.1)
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hT : T₀ ∈ (wreathObj n k σ).val
    · rw [ite_eq_left hT]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases h1 : A₀ ⊆ S.1 <;> by_cases h2 : S.1 ∈ (wreathObj n k σ).val
      · simp only [h1, h2, hT, and_self, ↓reduceIte]
      · simp only [h1, h2, and_false, false_and, ↓reduceIte]
      · simp only [h1, h2, hT, false_and, ↓reduceIte]
      · simp only [h1, false_and, ↓reduceIte]
    · rw [ite_eq_right hT]
      exact Finset.sum_eq_zero fun S _ ↦ ite_eq_right (fun h ↦ hT h.2.2)
  have hinner : ∀ σ : Equiv.Perm (ZMod n),
      (∑ S : Johnson.Slice (ZMod n) k,
          if A₀ ⊆ S.1 ∧ S.1 ∈ (wreathObj n k σ).val then 1 else 0) =
        #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          A₀.map σ⁻¹.toEmbedding ⊆ blk i) := fun σ ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij
      (fun S hS ↦ Classical.choose ((mem_wreathId_iff (S.1.map σ⁻¹.toEmbedding)).mp
        ((mem_smul_wreath_iff σ (wreathId n k) S.1).mp (by
          have hmem := (Finset.mem_filter.mp hS).2.2
          rwa [← mul_one σ, ← smul_wreathObj, ← wreathId_def] at hmem))))
      ?_ ?_ ?_
    · intro S hS
      have hw : wreathObj n k σ = σ • wreathId n k := by
        rw [wreathId_def, smul_wreathObj, mul_one]
      have hS_mem : S.1.map σ⁻¹.toEmbedding ∈ (wreathId n k).val :=
        (mem_smul_wreath_iff σ (wreathId n k) S.1).mp (hw ▸ (Finset.mem_filter.mp hS).2.2)
      have hspec := Classical.choose_spec ((mem_wreathId_iff (S.1.map σ⁻¹.toEmbedding)).mp hS_mem)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [blk]
      rw [← hspec]
      exact Finset.map_subset_map.mpr (Finset.mem_filter.mp hS).2.1
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hw : wreathObj n k σ = σ • wreathId n k := by
        rw [wreathId_def, smul_wreathObj, mul_one]
      have h1 : S₁.1.map σ⁻¹.toEmbedding ∈ (wreathId n k).val :=
        (mem_smul_wreath_iff σ (wreathId n k) S₁.1).mp (hw ▸ (Finset.mem_filter.mp hS₁).2.2)
      have h2 : S₂.1.map σ⁻¹.toEmbedding ∈ (wreathId n k).val :=
        (mem_smul_wreath_iff σ (wreathId n k) S₂.1).mp (hw ▸ (Finset.mem_filter.mp hS₂).2.2)
      have hsp1 := Classical.choose_spec ((mem_wreathId_iff _).mp h1)
      have hsp2 := Classical.choose_spec ((mem_wreathId_iff _).mp h2)
      have hEq' : (Classical.choose ((mem_wreathId_iff (S₁.1.map σ⁻¹.toEmbedding)).mp h1)).val =
          (Classical.choose ((mem_wreathId_iff (S₂.1.map σ⁻¹.toEmbedding)).mp h2)).val :=
        congrArg ZMod.val hEq
      have hmap_eq : S₁.1.map σ⁻¹.toEmbedding = S₂.1.map σ⁻¹.toEmbedding := by
        rw [hsp1, hsp2, hEq']
      exact Subtype.ext (Finset.map_injective σ⁻¹.toEmbedding hmap_eq)
    · intro i hi
      have hAi : A₀.map σ⁻¹.toEmbedding ⊆ blk i := (Finset.mem_filter.mp hi).2
      have hcard_blk : #(blk i) = k := Finset.card_cyclicShiftBlock hk _
      let S : Johnson.Slice (ZMod n) k := ⟨(blk i).map σ.toEmbedding, by
        rw [Finset.card_map, hcard_blk]⟩
      have hw : wreathObj n k σ = σ • wreathId n k := by
        rw [wreathId_def, smul_wreathObj, mul_one]
      have hS_wreath : S.1 ∈ (wreathObj n k σ).val := by
        rw [hw, map_mem_smul_wreath_iff]
        exact (mem_wreathId_iff _).mpr ⟨i, rfl⟩
      have hAS : A₀ ⊆ S.1 := by
        intro x hxA
        have hxi : σ⁻¹ x ∈ blk i := hAi (Finset.mem_map.mpr ⟨x, hxA, rfl⟩)
        exact Finset.mem_map.mpr ⟨σ⁻¹ x, hxi, by simp⟩
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAS, hS_wreath⟩, ?_⟩
      have hS_mem : S.1.map σ⁻¹.toEmbedding ∈ (wreathId n k).val :=
        (mem_smul_wreath_iff σ (wreathId n k) S.1).mp (hw ▸ hS_wreath)
      have hsp := Classical.choose_spec ((mem_wreathId_iff _).mp hS_mem)
      have hinv : S.1.map σ⁻¹.toEmbedding = blk i := by
        ext z
        simp only [S, Finset.mem_map_equiv]
        have h1 : σ.symm (σ⁻¹.symm z) = z := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [h1]
      have hsp_blk : blk (Classical.choose ((mem_wreathId_iff _).mp hS_mem)) = blk i := by
        dsimp only [blk]
        rw [← hsp, hinv]
      exact hblk_inj hsp_blk
  have hT_split : ∀ σ : Equiv.Perm (ZMod n),
      (if T₀ ∈ (wreathObj n k σ).val then
          #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            A₀.map σ⁻¹.toEmbedding ⊆ blk i)
        else 0) =
        ∑ i₀ : ZMod m, if T₀.map σ⁻¹.toEmbedding = blk i₀ then
          #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            A₀.map σ⁻¹.toEmbedding ⊆ blk i)
        else 0 := fun σ ↦ by
    have hw : wreathObj n k σ = σ • wreathId n k := by
      rw [wreathId_def, smul_wreathObj, mul_one]
    by_cases hT : T₀ ∈ (wreathObj n k σ).val
    · rw [ite_eq_left hT]
      have hT_mem : T₀.map σ⁻¹.toEmbedding ∈ (wreathId n k).val :=
        (mem_smul_wreath_iff σ (wreathId n k) T₀).mp (hw ▸ hT)
      obtain ⟨i₀, hi₀⟩ := (mem_wreathId_iff _).mp hT_mem
      symm
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left hi₀]
      · intro j _ hj
        exact ite_eq_right fun hEq ↦ hj (hblk_inj (hi₀.symm.trans hEq)).symm
      · simp
    · rw [ite_eq_right hT]
      symm
      refine Finset.sum_eq_zero fun i₀ _ ↦ ite_eq_right fun hEq ↦ hT ?_
      rw [hw, mem_smul_wreath_iff, hEq]
      exact (mem_wreathId_iff _).mpr ⟨i₀, rfl⟩
  have hperm_inv :
      (∑ σ : Equiv.Perm (ZMod n), ∑ i₀ : ZMod m,
        if T₀.map σ⁻¹.toEmbedding = blk i₀ then
          #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            A₀.map σ⁻¹.toEmbedding ⊆ blk i)
        else 0) =
      ∑ i₀ : ZMod m, ∑ τ : Equiv.Perm (ZMod n),
        if T₀.map τ.toEmbedding = blk i₀ then
          #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            A₀.map τ.toEmbedding ⊆ blk i)
        else 0 := by
    have hcomp :
        (∑ σ : Equiv.Perm (ZMod n), ∑ i₀ : ZMod m,
          if T₀.map σ⁻¹.toEmbedding = blk i₀ then
            #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
              A₀.map σ⁻¹.toEmbedding ⊆ blk i)
          else 0) =
        ∑ τ : Equiv.Perm (ZMod n), ∑ i₀ : ZMod m,
          if T₀.map τ.toEmbedding = blk i₀ then
            #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
              A₀.map τ.toEmbedding ⊆ blk i)
          else 0 :=
      Fintype.sum_equiv (Equiv.inv (Equiv.Perm (ZMod n))) _ _ fun σ ↦ rfl
    rw [hcomp, Finset.sum_comm]
  have hshift_eq : ∀ i₀ : ZMod m,
      (∑ τ : Equiv.Perm (ZMod n),
        if T₀.map τ.toEmbedding = blk i₀ then
          #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
            A₀.map τ.toEmbedding ⊆ blk i)
        else 0) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) ↦ T₀.map τ.toEmbedding = B₀),
        #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          A₀.map τ.toEmbedding ⊆ blk i) := by
    intro i₀
    let κ : Equiv.Perm (ZMod n) := Equiv.addLeft (((-i₀).val : ZMod n) * (g : ZMod n))
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.mulLeft κ) _ _ fun τ ↦ ?_
    change _ = if T₀.map (κ * τ).toEmbedding = B₀ then
        #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          A₀.map (κ * τ).toEmbedding ⊆ blk i)
      else 0
    rw [map_comp_perm, map_comp_perm]
    symm
    have hT_iff : (T₀.map τ.toEmbedding).map κ.toEmbedding = B₀ ↔
        T₀.map τ.toEmbedding = blk i₀ := by
      have hbi : (blk i₀).map κ.toEmbedding = B₀ := by
        dsimp only [blk, κ]
        rw [map_cyclicShiftBlock_addLeft_g (-i₀) i₀, add_neg_cancel]
        exact hblk0
      constructor
      · intro h
        exact Finset.map_injective κ.toEmbedding (h.trans hbi.symm)
      · intro h
        rw [h, hbi]
    by_cases hτ : T₀.map τ.toEmbedding = blk i₀
    · rw [ite_eq_left (hT_iff.mpr hτ), ite_eq_left hτ]
      refine Finset.card_bij (fun i _ ↦ i + i₀) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ add_right_cancel h) (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hbk : (blk (i + i₀)).map κ.toEmbedding = blk i := by
          dsimp only [blk, κ]
          rw [map_cyclicShiftBlock_addLeft_g (-i₀) (i + i₀), add_neg_cancel_right]
        intro x hx
        have hx' := hi.2 (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [← hbk] at hx'
        obtain ⟨y, hy, hyEq⟩ := Finset.mem_map.mp hx'
        exact κ.injective hyEq ▸ hy
      · rw [Finset.mem_filter] at hi
        refine ⟨i - i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel i i₀⟩
        have hbk : (blk i).map κ.toEmbedding = blk (i - i₀) := by
          dsimp only [blk, κ]
          rw [map_cyclicShiftBlock_addLeft_g (-i₀) i, sub_eq_add_neg]
        rw [← hbk]
        exact Finset.map_subset_map.mpr hi.2
    · rw [ite_eq_right (fun h ↦ hτ (hT_iff.mp h)), ite_eq_right hτ]
  have hRHS_m : (∑ i₀ : ZMod m, ∑ τ ∈ Finset.univ.filter
      (fun τ : Equiv.Perm (ZMod n) ↦ T₀.map τ.toEmbedding = B₀),
        #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          A₀.map τ.toEmbedding ⊆ blk i)) =
      m * ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) ↦ T₀.map τ.toEmbedding = B₀),
        #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          A₀.map τ.toEmbedding ⊆ blk i) := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hcomb : m * ((2 * g.factorial ^ m) * bCoeff n k l j) =
      m * ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod n) ↦ T₀.map τ.toEmbedding = B₀),
        #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
          A₀.map τ.toEmbedding ⊆ blk i) := by
    calc
      m * ((2 * g.factorial ^ m) * bCoeff n k l j)
          = ∑ σ : Equiv.Perm (ZMod n),
              if T₀ ∈ (wreathObj n k σ).val then
                ∑ S : Johnson.Slice (ZMod n) k,
                  if A₀ ⊆ S.1 ∧ S.1 ∈ (wreathObj n k σ).val then 1 else 0
              else 0 := hleft_eq
      _ = ∑ σ : Equiv.Perm (ZMod n),
            if T₀ ∈ (wreathObj n k σ).val then
              #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
                A₀.map σ⁻¹.toEmbedding ⊆ blk i)
            else 0 := Finset.sum_congr rfl fun σ _ ↦ by
              by_cases hT : T₀ ∈ (wreathObj n k σ).val
              · simp only [hT, ↓reduceIte, hinner σ]
              · simp only [hT, ↓reduceIte]
      _ = ∑ σ : Equiv.Perm (ZMod n), ∑ i₀ : ZMod m,
            if T₀.map σ⁻¹.toEmbedding = blk i₀ then
              #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
                A₀.map σ⁻¹.toEmbedding ⊆ blk i)
            else 0 := Finset.sum_congr rfl fun σ _ ↦ hT_split σ
      _ = ∑ i₀ : ZMod m, ∑ τ : Equiv.Perm (ZMod n),
            if T₀.map τ.toEmbedding = blk i₀ then
              #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
                A₀.map τ.toEmbedding ⊆ blk i)
            else 0 := hperm_inv
      _ = ∑ i₀ : ZMod m, ∑ τ ∈ Finset.univ.filter
            (fun τ : Equiv.Perm (ZMod n) ↦ T₀.map τ.toEmbedding = B₀),
              #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
                A₀.map τ.toEmbedding ⊆ blk i) := Finset.sum_congr rfl fun i₀ _ ↦ hshift_eq i₀
      _ = m * ∑ τ ∈ Finset.univ.filter
            (fun τ : Equiv.Perm (ZMod n) ↦ T₀.map τ.toEmbedding = B₀),
              #((Finset.univ : Finset (ZMod m)).filter fun i : ZMod m ↦
                A₀.map τ.toEmbedding ⊆ blk i) := hRHS_m
  exact Nat.eq_of_mul_eq_mul_left hm_pos hcomb

end Papers.arxiv_2501_07269
