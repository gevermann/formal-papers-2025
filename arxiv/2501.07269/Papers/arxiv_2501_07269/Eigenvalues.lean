module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.RepTheorySpectrum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Basic

/-!
# Inclusion–Exclusion Congruence, `b_{l,j}`, and `\label{le:lambdaformula}`

This module formalizes the inclusion–exclusion congruence and general eigenvalue formula from
Section 4 of Jan Petr and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`), laying the
foundation for the `k ∣ n` and general/coprime formulas in `EigenvaluesDvd` and
`EigenvaluesCoprime`:

* **Lemma `le:inclusionexclusion`** (`main.tex:420-440`):
  `sum_sliceBasisVec_inter_eq`, `sum_wVecComplex_inter_sub_mem_wreathSubmoduleWl`, and
  `sum_wVecComplex_inter_card_sub_mem_wreathSubmoduleWl`.
* **Coefficients `b_{l,j}` and Lemma `le:lambdaformula`** (`main.tex:442-457`):
  `shiftBlock`, `bCoeff`, `card_inter_shiftBlock_baseInterval`,
  `innerComplex_wVecComplex_wVecComplexOf_eq_bCoeff`, `wreathEigenvalue_eq_sum_bCoeff`, and
  integrality `wreathEigenvalue_int`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 4
(lines 420–457): `\label{le:inclusionexclusion}` and `\label{le:lambdaformula}` (plus
integrality from `\label{thm:matrixresults}`, line 161).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

private lemma natCast_inj_of_one_le {n x y : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n)
    (hy : 1 ≤ y) (hyn : y ≤ n) (hEq : (x : ZMod n) = (y : ZMod n)) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz : ((y - x : ℕ) : ZMod n) = 0 := by rw [Nat.cast_sub hlt.le, hEq, sub_self]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp hz)
  · have hz : ((x - y : ℕ) : ZMod n) = 0 := by rw [Nat.cast_sub hgt.le, hEq, sub_self]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp hz)

/-! ### 1. Inclusion–Exclusion Congruence -/

/-- Inclusion–exclusion identity in `V_k` (`main.tex:437`): summing `v_T` over `k`-subsets `T`
with `T ∩ A = J` equals `∑_{D ⊆ A \ J} (-1)^{#D} ∑_{T ⊇ J ∪ D} v_T`. -/
theorem sum_sliceBasisVec_inter_eq {n l k : ℕ} [NeZero n] (A : Johnson.Slice (ZMod n) l)
    {J : Finset (ZMod n)} (hJA : J ⊆ A.1) :
    (∑ T : Johnson.Slice (ZMod n) k,
        if T.1 ∩ A.1 = J then sliceBasisVec n k T else 0) =
      ∑ D ∈ (A.1 \ J).powerset, (-1 : ℂ) ^ D.card •
        ∑ T : Johnson.Slice (ZMod n) k, if J ∪ D ⊆ T.1 then sliceBasisVec n k T else 0 := by
  ext T₀
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hLHS : (∑ T : Johnson.Slice (ZMod n) k,
      (if T.1 ∩ A.1 = J then sliceBasisVec n k T else 0).coeff T₀) =
      if T₀.1 ∩ A.1 = J then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single T₀]
    · by_cases h : T₀.1 ∩ A.1 = J
      · rw [ite_eq_left h, ite_eq_left h, sliceBasisVec_def]; simp
      · rw [ite_eq_right h, ite_eq_right h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · intro T _ hne
      by_cases h : T.1 ∩ A.1 = J
      · rw [ite_eq_left h, sliceBasisVec_def]; simp [hne.symm]
      · rw [ite_eq_right h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  rw [hLHS, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hRHS_term : ∀ D ∈ (A.1 \ J).powerset,
      ((-1 : ℂ) ^ D.card •
        ∑ T : Johnson.Slice (ZMod n) k,
          if J ∪ D ⊆ T.1 then sliceBasisVec n k T else 0).coeff T₀ =
        if D ⊆ T₀.1 ∧ J ⊆ T₀.1 then (-1 : ℂ) ^ D.card else 0 := fun D _ ↦ by
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single T₀]
    · by_cases hsub : J ∪ D ⊆ T₀.1
      · rw [ite_eq_left hsub, sliceBasisVec_def]
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one]
        rw [Finset.union_subset_iff] at hsub
        rw [ite_eq_left ⟨hsub.2, hsub.1⟩]
      · rw [ite_eq_right hsub, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero]
        have hnot : ¬ (D ⊆ T₀.1 ∧ J ⊆ T₀.1) := fun h ↦ hsub (Finset.union_subset h.2 h.1)
        rw [ite_eq_right hnot]
    · intro T _ hne
      by_cases h : J ∪ D ⊆ T.1
      · rw [ite_eq_left h, sliceBasisVec_def]; simp [hne.symm]
      · rw [ite_eq_right h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  rw [Finset.sum_congr rfl hRHS_term]
  by_cases hJT : J ⊆ T₀.1
  · have hfilter : (∑ D ∈ (A.1 \ J).powerset,
        if D ⊆ T₀.1 ∧ J ⊆ T₀.1 then (-1 : ℂ) ^ D.card else 0) =
        ∑ D ∈ (T₀.1 ∩ (A.1 \ J)).powerset, (-1 : ℂ) ^ D.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2, hJT⟩⟩
    rw [hfilter, Finset.sum_powerset_neg_one_pow_card_of_ring]
    have hcond : T₀.1 ∩ (A.1 \ J) = ∅ ↔ T₀.1 ∩ A.1 = J := by
      constructor
      · intro hem
        ext x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxT, hxA⟩
          by_contra hxJ
          have hx_in : x ∈ T₀.1 ∩ (A.1 \ J) :=
            Finset.mem_inter.mpr ⟨hxT, Finset.mem_sdiff.mpr ⟨hxA, hxJ⟩⟩
          rw [hem] at hx_in
          exact Finset.notMem_empty x hx_in
        · intro hxJ
          exact ⟨hJT hxJ, hJA hxJ⟩
      · intro hEq
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hx
        have hxJ : x ∈ J := by rw [← hEq]; exact Finset.mem_inter.mpr ⟨hx.1, hx.2.1⟩
        exact hx.2.2 hxJ
    by_cases hEq : T₀.1 ∩ A.1 = J
    · rw [ite_eq_left hEq, ite_eq_left (hcond.mpr hEq)]
    · rw [ite_eq_right hEq, ite_eq_right (fun h ↦ hEq (hcond.mp h))]
  · have hnot : T₀.1 ∩ A.1 ≠ J := fun hEq ↦ hJT (by rw [← hEq]; exact Finset.inter_subset_left)
    rw [ite_eq_right hnot]
    symm
    exact Finset.sum_eq_zero fun D _ ↦ ite_eq_right (fun h ↦ hJT h.2)

/-- Part 1 of **Lemma `le:inclusionexclusion`** (`main.tex:423-426`): for `1 ≤ l ≤ k ≤ n`,
`A` of size `l`, and `J ⊆ A`,
`∑_{T ∩ A = J} w_T ≡ (-1)^{#A \ #J} w_A (mod W_{l-1})`. -/
theorem sum_wVecComplex_inter_sub_mem_wreathSubmoduleWl {n l k : ℕ} [NeZero n] (hl1 : 1 ≤ l)
    (hlk : l ≤ k) (hkn : k ≤ n) (A : Johnson.Slice (ZMod n) l) {J : Finset (ZMod n)}
    (hJA : J ⊆ A.1) :
    (∑ T : Johnson.Slice (ZMod n) k, if T.1 ∩ A.1 = J then wVecComplex n k T else 0) -
        (-1 : ℂ) ^ (A.1 \ J).card • wVecComplexOf n l k A ∈
      wreathSubmoduleWl n (l - 1) k := by
  have hphi_lhs : phiMap n k (∑ T : Johnson.Slice (ZMod n) k,
      if T.1 ∩ A.1 = J then sliceBasisVec n k T else 0) =
      ∑ T : Johnson.Slice (ZMod n) k, if T.1 ∩ A.1 = J then wVecComplex n k T else 0 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> simp
  have hphi_rhs : phiMap n k (∑ D ∈ (A.1 \ J).powerset, (-1 : ℂ) ^ D.card •
      ∑ T : Johnson.Slice (ZMod n) k, if J ∪ D ⊆ T.1 then sliceBasisVec n k T else 0) =
      ∑ D ∈ (A.1 \ J).powerset, (-1 : ℂ) ^ D.card •
        ∑ T : Johnson.Slice (ZMod n) k, if J ∪ D ⊆ T.1 then wVecComplex n k T else 0 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> simp
  have heq := congrArg (phiMap n k) (sum_sliceBasisVec_inter_eq A hJA)
  rw [hphi_lhs, hphi_rhs] at heq
  have hmem_top : A.1 \ J ∈ (A.1 \ J).powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  rw [heq, ← Finset.add_sum_erase _ _ hmem_top]
  have htop_term : (-1 : ℂ) ^ (A.1 \ J).card •
      (∑ T : Johnson.Slice (ZMod n) k, if J ∪ (A.1 \ J) ⊆ T.1 then wVecComplex n k T else 0) =
      (-1 : ℂ) ^ (A.1 \ J).card • wVecComplexOf n l k A := by
    congr 1
    rw [Finset.union_sdiff_of_subset hJA, ← wVecComplexOf_eq_sum hlk hkn A]
  rw [htop_term, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun D hD ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hDne, hDsub⟩ := Finset.mem_erase.mp hD
  have hDsub' : D ⊆ A.1 \ J := Finset.mem_powerset.mp hDsub
  have hDssub : D ⊂ A.1 \ J := LE.le.ssubset_of_ne hDsub' hDne
  have hDisj' : Disjoint J (A.1 \ J) := disjoint_sdiff_self_right
  have hDisj : Disjoint J D := hDisj'.mono_right hDsub'
  have hJD_lt : (J ∪ D).card < l := by
    calc
      (J ∪ D).card = J.card + D.card := Finset.card_union_of_disjoint hDisj
      _ < J.card + (A.1 \ J).card := Nat.add_lt_add_left (Finset.card_lt_card hDssub) _
      _ = (J ∪ (A.1 \ J)).card := (Finset.card_union_of_disjoint hDisj').symm
      _ = A.1.card := by rw [Finset.union_sdiff_of_subset hJA]
      _ = l := A.2
  have hJD_le : (J ∪ D).card ≤ k := by omega
  have hsum_eq : (∑ T : Johnson.Slice (ZMod n) k,
      if J ∪ D ⊆ T.1 then wVecComplex n k T else 0) =
      wVecComplexOf n (J ∪ D).card k ⟨J ∪ D, rfl⟩ :=
    (wVecComplexOf_eq_sum hJD_le hkn ⟨J ∪ D, rfl⟩).symm
  rw [hsum_eq]
  exact wreathSubmoduleWl_mono (by omega : (J ∪ D).card ≤ l - 1) (by omega) hkn
    (wVecComplexOf_mem_wreathSubmoduleWl n (J ∪ D).card k ⟨J ∪ D, rfl⟩)

/-- Part 2 of **Lemma `le:inclusionexclusion`** (`main.tex:428-430`): for `1 ≤ l ≤ k ≤ n`,
`j : ℕ` (in particular `j ≤ l`), and `A` of size `l`,
`∑_{#(T ∩ A) = j} w_T ≡ (-1)^{l - j} C(l, j) w_A (mod W_{l-1})`. -/
theorem sum_wVecComplex_inter_card_sub_mem_wreathSubmoduleWl {n l k j : ℕ} [NeZero n]
    (hl1 : 1 ≤ l) (hlk : l ≤ k) (hkn : k ≤ n) (A : Johnson.Slice (ZMod n) l) :
    (∑ T : Johnson.Slice (ZMod n) k,
        if (T.1 ∩ A.1).card = j then wVecComplex n k T else 0) -
        ((-1 : ℂ) ^ (l - j) * (l.choose j : ℂ)) • wVecComplexOf n l k A ∈
      wreathSubmoduleWl n (l - 1) k := by
  have hpart : (∑ T : Johnson.Slice (ZMod n) k,
      if (T.1 ∩ A.1).card = j then wVecComplex n k T else 0) =
      ∑ J ∈ A.1.powersetCard j, ∑ T : Johnson.Slice (ZMod n) k,
        if T.1 ∩ A.1 = J then wVecComplex n k T else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hc : (T.1 ∩ A.1).card = j
    · rw [ite_eq_left hc]
      have hmem : T.1 ∩ A.1 ∈ A.1.powersetCard j :=
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩
      rw [Finset.sum_eq_single (T.1 ∩ A.1)]
      · simp
      · intro J _ hJ; rw [ite_eq_right (Ne.symm hJ)]
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hc]
      symm
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJc : J.card = j := (Finset.mem_powersetCard.mp hJ).2
      rw [ite_eq_right (fun hEq ↦ hc (by rw [hEq, hJc]))]
  have hrhs_eq : ((-1 : ℂ) ^ (l - j) * (l.choose j : ℂ)) • wVecComplexOf n l k A =
      ∑ J ∈ A.1.powersetCard j, (-1 : ℂ) ^ (A.1 \ J).card • wVecComplexOf n l k A := by
    have hterm : ∀ J ∈ A.1.powersetCard j,
        (-1 : ℂ) ^ (A.1 \ J).card • wVecComplexOf n l k A =
          (-1 : ℂ) ^ (l - j) • wVecComplexOf n l k A := by
      intro J hJ
      obtain ⟨hJA, hJc⟩ := Finset.mem_powersetCard.mp hJ
      rw [Finset.card_sdiff_of_subset hJA, A.2, hJc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, A.2,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (l.choose j : ℂ)]
  rw [hpart, hrhs_eq, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun J hJ ↦ ?_
  exact sum_wVecComplex_inter_sub_mem_wreathSubmoduleWl hl1 hlk hkn A
    (Finset.mem_powersetCard.mp hJ).1

/-! ### 2. The Constants `b_{l,j}` and Lemma `\label{le:lambdaformula}` (`main.tex:442-457`) -/

/-- The shifted `k`-interval `{l - j + 1, l - j + 2, ..., l - j + k} ⊆ ZMod n`
(`main.tex:442`). -/
def shiftBlock (n k l j : ℕ) (hk : k ≤ n) : Johnson.Slice (ZMod n) k :=
  ⟨Finset.cyclicShiftBlock n k ((l - j : ℕ) : ZMod n), Finset.card_cyclicShiftBlock hk _⟩

@[simp]
theorem shiftBlock_val {n k l j : ℕ} (hk : k ≤ n) :
    (shiftBlock n k l j hk).1 = Finset.cyclicShiftBlock n k ((l - j : ℕ) : ZMod n) := (rfl)

/-- Membership in `shiftBlock n k l j hk` via integer interval `Icc (l - j + 1) (l - j + k)`. -/
theorem mem_shiftBlock_iff {n k l j : ℕ} (hk : k ≤ n) (z : ZMod n) :
    z ∈ (shiftBlock n k l j hk).1 ↔
      ∃ i : ℕ, l - j + 1 ≤ i ∧ i ≤ l - j + k ∧ z = (i : ZMod n) := by
  rw [shiftBlock_val, Finset.mem_cyclicShiftBlock]
  constructor
  · rintro ⟨t, ⟨ht1, htk⟩, rfl⟩
    refine ⟨l - j + t, by omega, by omega, ?_⟩
    push_cast; rfl
  · rintro ⟨i, hi1, hi2, rfl⟩
    refine ⟨i - (l - j), ⟨by omega, by omega⟩, ?_⟩
    have hcast : ((l - j : ℕ) : ZMod n) + ((i - (l - j) : ℕ) : ZMod n) = (i : ZMod n) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
    exact hcast

/-- When `j ≤ l ≤ k` and `2 * k ≤ n`, `shiftBlock n k l j` meets `baseInterval n l` in
precisely `{l - j + 1, ..., l}`, which has cardinality `j`. -/
theorem card_inter_shiftBlock_baseInterval {n k l j : ℕ} (hk : k ≤ n) (hjl : j ≤ l)
    (hlk : l ≤ k) (h2k : 2 * k ≤ n) (hl : l ≤ n) :
    ((shiftBlock n k l j hk).1 ∩ (baseInterval n l hl).1).card = j := by
  have heq : (shiftBlock n k l j hk).1 ∩ (baseInterval n l hl).1 =
      (Finset.Icc (l - j + 1) l).image (fun i : ℕ ↦ (i : ZMod n)) := by
    ext z
    simp only [Finset.mem_inter, mem_shiftBlock_iff, mem_baseInterval_iff, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, ha1, ha2, rfl⟩, ⟨b, hb1, hb2, hEq⟩⟩
      have hab : a = b := natCast_inj_of_one_le (by omega) (by omega) hb1 (by omega) hEq
      subst hab
      exact ⟨a, ⟨ha1, hb2⟩, rfl⟩
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact ⟨⟨i, hi1, by omega, rfl⟩, ⟨i, by omega, hi2, rfl⟩⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp only [Nat.card_Icc]
    omega
  · intro x hx y hy hEq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    exact natCast_inj_of_one_le (by omega) (by omega) (by omega) (by omega) hEq

/-- The inner-product constant `b_{l,j} = ⟨w_{[l]_n}, w_{{l-j+1,...,l-j+k}}⟩`
counting pairs `(ℱ, S)` with `[l]_n ⊆ S`, `S ∈ ℱ`, and `shiftBlock ∈ ℱ` (`main.tex:442, 478`). -/
noncomputable def bCoeff (n k l j : ℕ) [NeZero n] : ℕ :=
  if h : l ≤ n ∧ k ≤ n then
    ∑ ℱ : Wreath n k, ∑ S : Johnson.Slice (ZMod n) k,
      if (baseInterval n l h.1).1 ⊆ S.1 ∧ S.1 ∈ ℱ.val ∧
          Finset.cyclicShiftBlock n k ((l - j : ℕ) : ZMod n) ∈ ℱ.val then 1 else 0
  else 0

theorem bCoeff_eq_sum_filter {n k l j : ℕ} [NeZero n] (hl : l ≤ n) (hk : k ≤ n) :
    bCoeff n k l j =
      ∑ S : Johnson.Slice (ZMod n) k, if (baseInterval n l hl).1 ⊆ S.1 then
        #(Finset.univ.filter fun ℱ : Wreath n k ↦
          S.1 ∈ ℱ.val ∧ (shiftBlock n k l j hk).1 ∈ ℱ.val) else 0 := by
  have h : l ≤ n ∧ k ≤ n := ⟨hl, hk⟩
  rw [bCoeff, dite_eq_left h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hAS : (baseInterval n l hl).1 ⊆ S.1
  · rw [ite_eq_left hAS, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext ℱ
    simp [hAS]
  · rw [ite_eq_right hAS]
    exact Finset.sum_eq_zero fun ℱ _ ↦ ite_eq_right (fun h' ↦ hAS h'.1)

private lemma exists_perm_pair_of_inter_card_eq {α : Type*} [Finite α] [DecidableEq α] {l k j : ℕ}
    (A₁ A₂ : Johnson.Slice α l) (T₁ T₂ : Johnson.Slice α k)
    (hj₁ : (T₁.1 ∩ A₁.1).card = j) (hj₂ : (T₂.1 ∩ A₂.1).card = j) :
    ∃ π : Equiv.Perm α, permSlice π A₁ = A₂ ∧ permSlice π T₁ = T₂ := by
  let _ : Fintype α := Fintype.ofFinite α
  let P₁ := T₁.1 ∩ A₁.1
  let P₂ := A₁.1 \ T₁.1
  let P₃ := T₁.1 \ A₁.1
  let P₄ := Finset.univ \ (A₁.1 ∪ T₁.1)
  let Q₁ := T₂.1 ∩ A₂.1
  let Q₂ := A₂.1 \ T₂.1
  let Q₃ := T₂.1 \ A₂.1
  let Q₄ := Finset.univ \ (A₂.1 ∪ T₂.1)
  have hc₁ : P₁.card = Q₁.card := hj₁.trans hj₂.symm
  have hc₂ : P₂.card = Q₂.card := by
    have h1 := Finset.card_sdiff_add_card_inter A₁.1 T₁.1
    have h2 := Finset.card_sdiff_add_card_inter A₂.1 T₂.1
    rw [Finset.inter_comm A₁.1 T₁.1, hj₁, A₁.2] at h1
    rw [Finset.inter_comm A₂.1 T₂.1, hj₂, A₂.2] at h2
    change P₂.card + j = l at h1
    change Q₂.card + j = l at h2
    omega
  have hc₃ : P₃.card = Q₃.card := by
    have h1 := Finset.card_sdiff_add_card_inter T₁.1 A₁.1
    have h2 := Finset.card_sdiff_add_card_inter T₂.1 A₂.1
    rw [hj₁, T₁.2] at h1
    rw [hj₂, T₂.2] at h2
    change P₃.card + j = k at h1
    change Q₃.card + j = k at h2
    omega
  have hc₄ : P₄.card = Q₄.card := by
    have hU1 := Finset.card_union_add_card_inter A₁.1 T₁.1
    have hU2 := Finset.card_union_add_card_inter A₂.1 T₂.1
    rw [Finset.inter_comm A₁.1 T₁.1, hj₁, A₁.2, T₁.2] at hU1
    rw [Finset.inter_comm A₂.1 T₂.1, hj₂, A₂.2, T₂.2] at hU2
    have hcard : (A₁.1 ∪ T₁.1).card = (A₂.1 ∪ T₂.1).card := by omega
    dsimp only [P₄, Q₄]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  let e₁ : ↥P₁ ≃ ↥Q₁ := (Finset.equivFinOfCardEq hc₁).trans (Finset.equivFinOfCardEq rfl).symm
  let e₂ : ↥P₂ ≃ ↥Q₂ := (Finset.equivFinOfCardEq hc₂).trans (Finset.equivFinOfCardEq rfl).symm
  let e₃ : ↥P₃ ≃ ↥Q₃ := (Finset.equivFinOfCardEq hc₃).trans (Finset.equivFinOfCardEq rfl).symm
  let e₄ : ↥P₄ ≃ ↥Q₄ := (Finset.equivFinOfCardEq hc₄).trans (Finset.equivFinOfCardEq rfl).symm
  have hdP₁₂ : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdP₁₃ : Disjoint P₁ P₃ := Finset.disjoint_left.mpr fun x h1 h3 ↦
    (Finset.mem_sdiff.mp h3).2 (Finset.mem_inter.mp h1).2
  have hdP₂₃ : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun x h2 h3 ↦
    (Finset.mem_sdiff.mp h3).2 (Finset.mem_sdiff.mp h2).1
  have hdQ₁₂ : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdQ₁₃ : Disjoint Q₁ Q₃ := Finset.disjoint_left.mpr fun x h1 h3 ↦
    (Finset.mem_sdiff.mp h3).2 (Finset.mem_inter.mp h1).2
  have hdQ₂₃ : Disjoint Q₂ Q₃ := Finset.disjoint_left.mpr fun x h2 h3 ↦
    (Finset.mem_sdiff.mp h3).2 (Finset.mem_sdiff.mp h2).1
  let πFun : α → α := fun x ↦
    if h1 : x ∈ P₁ then (e₁ ⟨x, h1⟩).1
    else if h2 : x ∈ P₂ then (e₂ ⟨x, h2⟩).1
    else if h3 : x ∈ P₃ then (e₃ ⟨x, h3⟩).1
    else (e₄ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu ↦ by
      rcases Finset.mem_union.mp hu with hA | hT
      · by_cases hxT : x ∈ T₁.1
        · exact h1 (Finset.mem_inter.mpr ⟨hxT, hA⟩)
        · exact h2 (Finset.mem_sdiff.mpr ⟨hA, hxT⟩)
      · by_cases hxA : x ∈ A₁.1
        · exact h1 (Finset.mem_inter.mpr ⟨hT, hxA⟩)
        · exact h3 (Finset.mem_sdiff.mpr ⟨hT, hxA⟩)⟩⟩).1
  let πInv : α → α := fun y ↦
    if h1 : y ∈ Q₁ then (e₁.symm ⟨y, h1⟩).1
    else if h2 : y ∈ Q₂ then (e₂.symm ⟨y, h2⟩).1
    else if h3 : y ∈ Q₃ then (e₃.symm ⟨y, h3⟩).1
    else (e₄.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu ↦ by
      rcases Finset.mem_union.mp hu with hA | hT
      · by_cases hyT : y ∈ T₂.1
        · exact h1 (Finset.mem_inter.mpr ⟨hyT, hA⟩)
        · exact h2 (Finset.mem_sdiff.mpr ⟨hA, hyT⟩)
      · by_cases hyA : y ∈ A₂.1
        · exact h1 (Finset.mem_inter.mpr ⟨hT, hyA⟩)
        · exact h3 (Finset.mem_sdiff.mpr ⟨hT, hyA⟩)⟩⟩).1
  let π : Equiv.Perm α :=
    { toFun := πFun
      invFun := πInv
      left_inv := fun x ↦ by
        dsimp only [πFun, πInv]
        by_cases h1 : x ∈ P₁
        · have hy1 : (e₁ ⟨x, h1⟩).1 ∈ Q₁ := (e₁ ⟨x, h1⟩).2
          simp [h1, hy1]
        · by_cases h2 : x ∈ P₂
          · have hy2 : (e₂ ⟨x, h2⟩).1 ∈ Q₂ := (e₂ ⟨x, h2⟩).2
            have hy1 : (e₂ ⟨x, h2⟩).1 ∉ Q₁ := Finset.disjoint_right.mp hdQ₁₂ hy2
            simp [h1, h2, hy1, hy2]
          · by_cases h3 : x ∈ P₃
            · have hy3 : (e₃ ⟨x, h3⟩).1 ∈ Q₃ := (e₃ ⟨x, h3⟩).2
              have hy1 : (e₃ ⟨x, h3⟩).1 ∉ Q₁ := Finset.disjoint_right.mp hdQ₁₃ hy3
              have hy2 : (e₃ ⟨x, h3⟩).1 ∉ Q₂ := Finset.disjoint_right.mp hdQ₂₃ hy3
              simp [h1, h2, h3, hy1, hy2, hy3]
            · have hx4 : x ∈ P₄ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu ↦ by
                rcases Finset.mem_union.mp hu with hA | hT
                · by_cases hxT : x ∈ T₁.1
                  · exact h1 (Finset.mem_inter.mpr ⟨hxT, hA⟩)
                  · exact h2 (Finset.mem_sdiff.mpr ⟨hA, hxT⟩)
                · by_cases hxA : x ∈ A₁.1
                  · exact h1 (Finset.mem_inter.mpr ⟨hT, hxA⟩)
                  · exact h3 (Finset.mem_sdiff.mpr ⟨hT, hxA⟩)⟩
              have hy4 := (Finset.mem_sdiff.mp (e₄ ⟨x, hx4⟩).2).2
              simp only [Finset.mem_union, not_or] at hy4
              have hy1 : (e₄ ⟨x, hx4⟩).1 ∉ Q₁ := fun h ↦ hy4.1 (Finset.mem_inter.mp h).2
              have hy2 : (e₄ ⟨x, hx4⟩).1 ∉ Q₂ := fun h ↦ hy4.1 (Finset.mem_sdiff.mp h).1
              have hy3 : (e₄ ⟨x, hx4⟩).1 ∉ Q₃ := fun h ↦ hy4.2 (Finset.mem_sdiff.mp h).1
              simp [h1, h2, h3, hy1, hy2, hy3]
      right_inv := fun y ↦ by
        dsimp only [πFun, πInv]
        by_cases h1 : y ∈ Q₁
        · have hx1 : (e₁.symm ⟨y, h1⟩).1 ∈ P₁ := (e₁.symm ⟨y, h1⟩).2
          simp [h1, hx1]
        · by_cases h2 : y ∈ Q₂
          · have hx2 : (e₂.symm ⟨y, h2⟩).1 ∈ P₂ := (e₂.symm ⟨y, h2⟩).2
            have hx1 : (e₂.symm ⟨y, h2⟩).1 ∉ P₁ := Finset.disjoint_right.mp hdP₁₂ hx2
            simp [h1, h2, hx1, hx2]
          · by_cases h3 : y ∈ Q₃
            · have hx3 : (e₃.symm ⟨y, h3⟩).1 ∈ P₃ := (e₃.symm ⟨y, h3⟩).2
              have hx1 : (e₃.symm ⟨y, h3⟩).1 ∉ P₁ := Finset.disjoint_right.mp hdP₁₃ hx3
              have hx2 : (e₃.symm ⟨y, h3⟩).1 ∉ P₂ := Finset.disjoint_right.mp hdP₂₃ hx3
              simp [h1, h2, h3, hx1, hx2, hx3]
            · have hy4 : y ∈ Q₄ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu ↦ by
                rcases Finset.mem_union.mp hu with hA | hT
                · by_cases hyT : y ∈ T₂.1
                  · exact h1 (Finset.mem_inter.mpr ⟨hyT, hA⟩)
                  · exact h2 (Finset.mem_sdiff.mpr ⟨hA, hyT⟩)
                · by_cases hyA : y ∈ A₂.1
                  · exact h1 (Finset.mem_inter.mpr ⟨hT, hyA⟩)
                  · exact h3 (Finset.mem_sdiff.mpr ⟨hT, hyA⟩)⟩
              have hx4 := (Finset.mem_sdiff.mp (e₄.symm ⟨y, hy4⟩).2).2
              simp only [Finset.mem_union, not_or] at hx4
              have hx1 : (e₄.symm ⟨y, hy4⟩).1 ∉ P₁ := fun h ↦ hx4.1 (Finset.mem_inter.mp h).2
              have hx2 : (e₄.symm ⟨y, hy4⟩).1 ∉ P₂ := fun h ↦ hx4.1 (Finset.mem_sdiff.mp h).1
              have hx3 : (e₄.symm ⟨y, hy4⟩).1 ∉ P₃ := fun h ↦ hx4.2 (Finset.mem_sdiff.mp h).1
              simp [h1, h2, h3, hx1, hx2, hx3] }
  have hpi : ∀ x : α, π x = πFun x := fun _ ↦ rfl
  refine ⟨π, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext y
    simp only [permSlice_val, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [hpi x]
      dsimp only [πFun]
      by_cases hxT : x ∈ T₁.1
      · have h1 : x ∈ P₁ := Finset.mem_inter.mpr ⟨hxT, hxA⟩
        rw [dite_eq_left h1]
        exact (Finset.mem_inter.mp (e₁ ⟨x, h1⟩).2).2
      · have h1 : x ∉ P₁ := fun h ↦ hxT (Finset.mem_inter.mp h).1
        have h2 : x ∈ P₂ := Finset.mem_sdiff.mpr ⟨hxA, hxT⟩
        rw [dite_eq_right h1, dite_eq_left h2]
        exact (Finset.mem_sdiff.mp (e₂ ⟨x, h2⟩).2).1
    · intro hyA
      by_cases hyT : y ∈ T₂.1
      · have hy1 : y ∈ Q₁ := Finset.mem_inter.mpr ⟨hyT, hyA⟩
        let x := (e₁.symm ⟨y, hy1⟩).1
        have hx1 : x ∈ P₁ := (e₁.symm ⟨y, hy1⟩).2
        refine ⟨x, (Finset.mem_inter.mp hx1).2, ?_⟩
        rw [hpi x]
        dsimp only [πFun]
        rw [dite_eq_left hx1]
        simp [x]
      · have hy2 : y ∈ Q₂ := Finset.mem_sdiff.mpr ⟨hyA, hyT⟩
        let x := (e₂.symm ⟨y, hy2⟩).1
        have hx2 : x ∈ P₂ := (e₂.symm ⟨y, hy2⟩).2
        have hx1 : x ∉ P₁ := Finset.disjoint_right.mp hdP₁₂ hx2
        refine ⟨x, (Finset.mem_sdiff.mp hx2).1, ?_⟩
        rw [hpi x]
        dsimp only [πFun]
        rw [dite_eq_right hx1, dite_eq_left hx2]
        simp [x]
  · ext y
    simp only [permSlice_val, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxT, rfl⟩
      rw [hpi x]
      dsimp only [πFun]
      by_cases hxA : x ∈ A₁.1
      · have h1 : x ∈ P₁ := Finset.mem_inter.mpr ⟨hxT, hxA⟩
        rw [dite_eq_left h1]
        exact (Finset.mem_inter.mp (e₁ ⟨x, h1⟩).2).1
      · have h1 : x ∉ P₁ := fun h ↦ hxA (Finset.mem_inter.mp h).2
        have h2 : x ∉ P₂ := fun h ↦ hxA (Finset.mem_sdiff.mp h).1
        have h3 : x ∈ P₃ := Finset.mem_sdiff.mpr ⟨hxT, hxA⟩
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        exact (Finset.mem_sdiff.mp (e₃ ⟨x, h3⟩).2).1
    · intro hyT
      by_cases hyA : y ∈ A₂.1
      · have hy1 : y ∈ Q₁ := Finset.mem_inter.mpr ⟨hyT, hyA⟩
        let x := (e₁.symm ⟨y, hy1⟩).1
        have hx1 : x ∈ P₁ := (e₁.symm ⟨y, hy1⟩).2
        refine ⟨x, (Finset.mem_inter.mp hx1).1, ?_⟩
        rw [hpi x]
        dsimp only [πFun]
        rw [dite_eq_left hx1]
        simp [x]
      · have hy3 : y ∈ Q₃ := Finset.mem_sdiff.mpr ⟨hyT, hyA⟩
        let x := (e₃.symm ⟨y, hy3⟩).1
        have hx3 : x ∈ P₃ := (e₃.symm ⟨y, hy3⟩).2
        have hx1 : x ∉ P₁ := Finset.disjoint_right.mp hdP₁₃ hx3
        have hx2 : x ∉ P₂ := Finset.disjoint_right.mp hdP₂₃ hx3
        refine ⟨x, (Finset.mem_sdiff.mp hx3).1, ?_⟩
        rw [hpi x]
        dsimp only [πFun]
        rw [dite_eq_right hx1, dite_eq_right hx2, dite_eq_left hx3]
        simp [x]

/-- Symmetry of the inner product (`main.tex:442`): for any `A` of size `l` and `T` of size `k`
with `|T ∩ A| = j` (`l ≤ k`, `2 * k ≤ n`), `⟨w_T, w_A⟩ = b_{l,j}`. -/
theorem innerComplex_wVecComplex_wVecComplexOf_eq_bCoeff {n k l j : ℕ} [NeZero n]
    (hlk : l ≤ k) (h2k : 2 * k ≤ n) (hjl : j ≤ l)
    (A : Johnson.Slice (ZMod n) l) (T : Johnson.Slice (ZMod n) k)
    (hinter : (T.1 ∩ A.1).card = j) :
    ∑ ℱ : Wreath n k, star ((wVecComplex n k T).coeff ℱ) * (wVecComplexOf n l k A).coeff ℱ =
      (bCoeff n k l j : ℂ) := by
  have hk : k ≤ n := by omega
  have hl : l ≤ n := hlk.trans hk
  let A₀ := baseInterval n l hl
  let T₀ := shiftBlock n k l j hk
  have hinter₀ : (T₀.1 ∩ A₀.1).card = j :=
    card_inter_shiftBlock_baseInterval hk hjl hlk h2k hl
  obtain ⟨π, hπA, hπT⟩ := exists_perm_pair_of_inter_card_eq A₀ A T₀ T hinter₀ hinter
  have hrep_coeff : ∀ (v : MonoidAlgebra ℂ (Wreath n k)) (ℱ : Wreath n k),
      (wreathRepZMod n k π v).coeff (π • ℱ) = v.coeff ℱ := fun v ℱ ↦ by
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single 𝒢 c =>
      rw [wreathRepZMod_apply_single]
      by_cases h : 𝒢 = ℱ
      · subst h; simp
      · have h' : π • 𝒢 ≠ π • ℱ := fun heq ↦ h (MulAction.injective π heq)
        simp [h, h']
  have hinv :
      (∑ ℱ : Wreath n k, star ((wVecComplex n k T).coeff ℱ) * (wVecComplexOf n l k A).coeff ℱ) =
      ∑ ℱ : Wreath n k,
        star ((wVecComplex n k T₀).coeff ℱ) * (wVecComplexOf n l k A₀).coeff ℱ := by
    refine (Fintype.sum_equiv (MulAction.toPerm π) _ _ fun ℱ ↦ ?_).symm
    have hT' : wVecComplex n k T = wreathRepZMod n k π (wVecComplex n k T₀) := by
      rw [← wVecComplexOf_self n k T₀, ← wVecComplexOf_self n k T, wreathRepZMod_wVecComplexOf,
        hπT]
    have hA' : wVecComplexOf n l k A = wreathRepZMod n k π (wVecComplexOf n l k A₀) := by
      rw [wreathRepZMod_wVecComplexOf, hπA]
    rw [hT', hA', MulAction.toPerm_apply, hrep_coeff, hrep_coeff]
  rw [hinv]
  have hsum_A₀ : ∀ ℱ : Wreath n k, (wVecComplexOf n l k A₀).coeff ℱ =
      ∑ S : Johnson.Slice (ZMod n) k,
        if A₀.1 ⊆ S.1 ∧ S.1 ∈ ℱ.val then (1 : ℂ) else 0 := fun ℱ ↦ by
    rw [wVecComplexOf_eq_sum hlk hk A₀, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hAS : A₀.1 ⊆ S.1
    · rw [ite_eq_left hAS, wVecComplex_coeff]
      by_cases hSF : S.1 ∈ ℱ.val
      · rw [ite_eq_left hSF, ite_eq_left ⟨hAS, hSF⟩]
      · rw [ite_eq_right hSF, ite_eq_right (fun h ↦ hSF h.2)]
    · rw [ite_eq_right hAS, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_right (fun h ↦ hAS h.1)]
  have hterm : ∀ ℱ : Wreath n k,
      star ((wVecComplex n k T₀).coeff ℱ) * (wVecComplexOf n l k A₀).coeff ℱ =
        ∑ S : Johnson.Slice (ZMod n) k,
          if A₀.1 ⊆ S.1 ∧ S.1 ∈ ℱ.val ∧ T₀.1 ∈ ℱ.val then (1 : ℂ) else 0 := fun ℱ ↦ by
    rw [wVecComplex_coeff, hsum_A₀]
    by_cases hTF : T₀.1 ∈ ℱ.val
    · rw [ite_eq_left hTF, star_one, one_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hAS : A₀.1 ⊆ S.1 <;> by_cases hSF : S.1 ∈ ℱ.val <;> simp [hAS, hSF, hTF]
    · rw [ite_eq_right hTF, star_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right (fun h ↦ hTF h.2.2)
  rw [Finset.sum_congr rfl fun ℱ _ ↦ hterm ℱ, bCoeff, dite_eq_left (⟨hl, hk⟩ : l ≤ n ∧ k ≤ n)]
  push_cast
  rfl

private lemma wreathRepZMod_mem_wreathSubmoduleWl {n m k : ℕ} [NeZero n] (hmk : m ≤ k)
    (hkn : k ≤ n) (π : Equiv.Perm (ZMod n)) {v : MonoidAlgebra ℂ (Wreath n k)}
    (hv : v ∈ wreathSubmoduleWl n m k) :
    wreathRepZMod n k π v ∈ wreathSubmoduleWl n m k := by
  rw [← span_wVecComplexOf_eq_wreathSubmoduleWl hmk hkn] at hv ⊢
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
  rintro _ ⟨A, rfl⟩
  rw [wreathRepZMod_wVecComplexOf]
  exact Submodule.subset_span ⟨permSlice π A, rfl⟩

private lemma wVecComplexOf_notMem_wreathSubmoduleWl_pred' {n l k : ℕ} [NeZero n] (hl2 : 2 ≤ l)
    (hlk : l ≤ k) (h2k : 2 * k < n) (A : Johnson.Slice (ZMod n) l) :
    wVecComplexOf n l k A ∉ wreathSubmoduleWl n (l - 1) k := by
  intro hmem
  have hle : wreathSubmoduleWl n l k ≤ wreathSubmoduleWl n (l - 1) k := by
    rw [← span_wVecComplexOf_eq_wreathSubmoduleWl hlk (by omega), Submodule.span_le]
    rintro _ ⟨B, rfl⟩
    obtain ⟨π, hπ⟩ := permSlice_transitive A B
    rw [← hπ, ← wreathRepZMod_wVecComplexOf]
    exact wreathRepZMod_mem_wreathSubmoduleWl (by omega) (by omega) π hmem
  have hE_le : wreathEigenspace n l k hlk h2k.le ≤ wreathSubmoduleWl n (l - 1) k := by
    refine le_trans ?_ hle
    rw [← sup_wreathSubmoduleWl_pred_wreathEigenspace (by omega) hlk h2k]
    exact le_sup_right
  have hE_bot : wreathEigenspace n l k hlk h2k.le = ⊥ :=
    (disjoint_wreathSubmoduleWl_pred_wreathEigenspace (by omega) hlk h2k).eq_bot_of_ge hE_le
  have hfin := finrank_wreathEigenspace (n := n) (i := l) (k := k) (by omega) h2k (by omega) hlk
    (by omega)
  rw [hE_bot, finrank_bot] at hfin
  have hmul : n.choose l * l = n.choose (l - 1) * (n - (l - 1)) := by
    have h := Nat.choose_succ_right_eq n (l - 1)
    rwa [show l - 1 + 1 = l by omega] at h
  have hpos_ch : 0 < n.choose (l - 1) := Nat.choose_pos (by omega)
  have hgt : l < n - (l - 1) := by omega
  have hlt : n.choose (l - 1) < n.choose l := by nlinarith
  omega

private lemma wreathOpℂ_mem_wreathSubmoduleWl {n m k : ℕ} [NeZero n] (hmk : m ≤ k)
    (h2k : 2 * k < n) {u : MonoidAlgebra ℂ (Wreath n k)} (hu : u ∈ wreathSubmoduleWl n m k) :
    wreathOpℂ n k u ∈ wreathSubmoduleWl n m k := by
  rw [wreathSubmoduleWl_eq_iSup_wreathEigenspace hmk h2k] at hu ⊢
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hu
  obtain ⟨c, hc_mem, rfl⟩ := hu
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Submodule.mem_iSup_of_mem i (wreathOpℂ_mem_wreathEigenspace (by omega) h2k.le (hc_mem i))

/-- **Lemma `le:lambdaformula`** (`main.tex:444-457`): for `2 ≤ l ≤ k` and `2 * k < n`,
`λ_l = ∑_{j = 0}^l (-1)^{l - j} C(l, j) b_{l,j}`. -/
theorem wreathEigenvalue_eq_sum_bCoeff {n l k : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k < n) :
    wreathEigenvalue n l k =
      ∑ j ∈ Finset.Icc 0 l, (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (bCoeff n k l j : ℝ) := by
  let A : Johnson.Slice (ZMod n) l := baseInterval n l (by omega)
  have hmem_l : wVecComplexOf n l k A ∈ wreathSubmoduleWl n l k :=
    wVecComplexOf_mem_wreathSubmoduleWl n l k A
  rw [← sup_wreathSubmoduleWl_pred_wreathEigenspace (by omega) hlk h2k,
    Submodule.mem_sup] at hmem_l
  obtain ⟨u, hu, e, he, hue⟩ := hmem_l
  have hop_ue : wreathOpℂ n k (wVecComplexOf n l k A) - (wreathEigenvalue n l k : ℂ) •
      wVecComplexOf n l k A ∈ wreathSubmoduleWl n (l - 1) k := by
    have heig : wreathOpℂ n k e = (wreathEigenvalue n l k : ℂ) • e :=
      wreathOpℂ_eq_smul_wreathEigenvalue (by omega) h2k hlk (by omega) he
    have hrew : wreathOpℂ n k (wVecComplexOf n l k A) - (wreathEigenvalue n l k : ℂ) •
        wVecComplexOf n l k A =
        wreathOpℂ n k u - (wreathEigenvalue n l k : ℂ) • u := by
      rw [← hue, map_add, smul_add, heig]
      abel
    rw [hrew]
    exact (wreathSubmoduleWl n (l - 1) k).sub_mem
      (wreathOpℂ_mem_wreathSubmoduleWl (by omega) h2k hu)
      ((wreathSubmoduleWl n (l - 1) k).smul_mem _ hu)
  have hop_exp : wreathOpℂ n k (wVecComplexOf n l k A) =
      ∑ j ∈ Finset.Icc 0 l, (bCoeff n k l j : ℂ) •
        ∑ T : Johnson.Slice (ZMod n) k,
          if (T.1 ∩ A.1).card = j then wVecComplex n k T else 0 := by
    rw [wreathOpℂ_eq_sum_wVecComplex (by omega)]
    have hinner : ∀ T : Johnson.Slice (ZMod n) k,
        (∑ ℱ : Wreath n k, star ((wVecComplex n k T).coeff ℱ) *
          (wVecComplexOf n l k A).coeff ℱ) • wVecComplex n k T =
          (bCoeff n k l (T.1 ∩ A.1).card : ℂ) • wVecComplex n k T := fun T ↦ by
      have hle : (T.1 ∩ A.1).card ≤ l := by
        simpa [A.2] using Finset.card_le_card (Finset.inter_subset_right (s₁ := T.1) (s₂ := A.1))
      rw [innerComplex_wVecComplex_wVecComplexOf_eq_bCoeff hlk h2k.le hle A T rfl]
    rw [Finset.sum_congr rfl fun T _ ↦ hinner T]
    have hfib : (∑ T : Johnson.Slice (ZMod n) k,
        (bCoeff n k l (T.1 ∩ A.1).card : ℂ) • wVecComplex n k T) =
        ∑ j ∈ Finset.Icc 0 l, ∑ T : Johnson.Slice (ZMod n) k,
          if (T.1 ∩ A.1).card = j then
            (bCoeff n k l j : ℂ) • wVecComplex n k T else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hj_mem : (T.1 ∩ A.1).card ∈ Finset.Icc 0 l := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
        simpa [A.2] using Finset.card_le_card (Finset.inter_subset_right (s₁ := T.1) (s₂ := A.1))⟩
      rw [Finset.sum_eq_single (T.1 ∩ A.1).card]
      · simp
      · intro j _ hj; rw [ite_eq_right (Ne.symm hj)]
      · intro hnot; exact absurd hj_mem hnot
    rw [hfib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> simp
  let S : ℂ := ∑ j ∈ Finset.Icc 0 l,
    (-1 : ℂ) ^ (l - j) * (l.choose j : ℂ) * (bCoeff n k l j : ℂ)
  have hop_mod : wreathOpℂ n k (wVecComplexOf n l k A) - S • wVecComplexOf n l k A ∈
      wreathSubmoduleWl n (l - 1) k := by
    rw [hop_exp]
    have hS_eq : S • wVecComplexOf n l k A =
        ∑ j ∈ Finset.Icc 0 l, (bCoeff n k l j : ℂ) •
          (((-1 : ℂ) ^ (l - j) * (l.choose j : ℂ)) • wVecComplexOf n l k A) := by
      dsimp only [S]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]; ring_nf
    rw [hS_eq, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← smul_sub]
    exact (wreathSubmoduleWl n (l - 1) k).smul_mem _
      (sum_wVecComplex_inter_card_sub_mem_wreathSubmoduleWl (by omega) hlk (by omega) A)
  have hdiff : (S - (wreathEigenvalue n l k : ℂ)) • wVecComplexOf n l k A ∈
      wreathSubmoduleWl n (l - 1) k := by
    have h := (wreathSubmoduleWl n (l - 1) k).sub_mem hop_ue hop_mod
    have heq_smul : (wreathOpℂ n k (wVecComplexOf n l k A) -
        (wreathEigenvalue n l k : ℂ) • wVecComplexOf n l k A) -
        (wreathOpℂ n k (wVecComplexOf n l k A) - S • wVecComplexOf n l k A) =
        (S - (wreathEigenvalue n l k : ℂ)) • wVecComplexOf n l k A := by
      rw [sub_smul]; abel
    rwa [heq_smul] at h
  have hS_zero : S - (wreathEigenvalue n l k : ℂ) = 0 := by
    by_contra hne
    have hinv := (wreathSubmoduleWl n (l - 1) k).smul_mem
      (S - (wreathEigenvalue n l k : ℂ))⁻¹ hdiff
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
    exact wVecComplexOf_notMem_wreathSubmoduleWl_pred' hl2 hlk h2k A hinv
  have hEqℂ : (wreathEigenvalue n l k : ℂ) = S := (sub_eq_zero.mp hS_zero).symm
  have hS_cast : S =
      ((∑ j ∈ Finset.Icc 0 l, (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (bCoeff n k l j : ℝ) : ℝ) :
        ℂ) := by
    dsimp only [S]
    push_cast
    rfl
  exact Complex.ofReal_inj.mp (hEqℂ.trans hS_cast)

/-- Every eigenvalue `λ_l` (`2 ≤ l ≤ k`, `2 * k < n`) is a positive integer (`main.tex:161`). -/
theorem wreathEigenvalue_int {n l k : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k) (h2k : 2 * k < n) :
    ∃ m : ℤ, 0 < m ∧ wreathEigenvalue n l k = (m : ℝ) := by
  let m : ℤ := ∑ j ∈ Finset.Icc 0 l,
    (-1 : ℤ) ^ (l - j) * (l.choose j : ℤ) * (bCoeff n k l j : ℤ)
  have hm_eq : wreathEigenvalue n l k = (m : ℝ) := by
    rw [wreathEigenvalue_eq_sum_bCoeff hl2 hlk h2k]
    dsimp only [m]
    push_cast
    rfl
  have hpos : (0 : ℝ) < (m : ℝ) := by
    rw [← hm_eq]
    exact wreathEigenvalue_pos (by omega) h2k hlk (by omega)
  exact ⟨m, by exact_mod_cast hpos, hm_eq⟩

end Papers.arxiv_2501_07269
