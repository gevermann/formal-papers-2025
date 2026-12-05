module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, V. Lalitha, "On
   the Service Rate Region of Reed-Muller Codes", arXiv:2501.13105,
   https://arxiv.org/abs/2501.13105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Papers.arxiv_2501_13105.ProblemStatement
public import Papers.arxiv_2501_13105.RecoverySets
public import Papers.arxiv_2501_13105.ReedMullerProperties

/-!
# Binary Reed–Muller Recovery-Set Enumeration and Constrained Codewords

Formalization of second-smallest recovery-set enumeration (`thm:RecoverySetCount`), its order-$r$
remark and split-order restatement (`restate:recovery_set`), the $\mathrm{RM}(2, 4)$ example
(`ex:RM24`), the connection to constrained dual codewords (`rm:Connection_Dual`), and constrained
minimum-weight codeword enumeration (`Corollary:constrained_minweight_CW`) from
`RM-TIT.tex`, with explicit counterexamples and repairs for Formalization Notes 2–3.

## Main declarations

* `Papers.arxiv_2501_13105.disjoint_rmSmallestRecoverySet_of_sum_col_eq_of_ne_card`,
  `Papers.arxiv_2501_13105.isMinimalRecoverySet_of_sum_col_eq_of_ne_card`,
  `Papers.arxiv_2501_13105.otherSecondSmallestRecoveryEquivSubspace`,
  `Papers.arxiv_2501_13105.existsUnique_submodule_otherSecondSmallestRecovery`: disjointness,
  minimality, and bijection with `(r + 1)`-subspaces `F ≥ rmSmallestSubmodule r m j`.
* `Papers.arxiv_2501_13105.recoverySetCount_ne_smallest`,
  `Papers.arxiv_2501_13105.recoverySetCount_of_order_lt`,
  `Papers.arxiv_2501_13105.restate_recoverySet_lt_order`: `qBinom` total and 1-design counts
  unconditionally for `R ≠ S` and without `R ≠ S` when `rmObjectOrder r m j < r`.
* `Papers.arxiv_2501_13105.rmRecoveryCosetEquivOrderEq`,
  `Papers.arxiv_2501_13105.recoverySetCount_of_order_eq`,
  `Papers.arxiv_2501_13105.restate_recoverySet_eq_order_repaired`: order-$r$ coset bijection
  (`2 ^ (m - r)` sets), pairwise disjointness, and repaired Remark 2 ($\ell = r$).
* `Papers.arxiv_2501_13105.erratum_thm_RecoverySetCount_rmOneTwo_ne`: $\mathrm{RM}(1, 2)$ disproof
  at `ℓ = r` (`2 ≠ 1`).
* `Papers.arxiv_2501_13105.rmTwoFourExRecoverySet`, `Papers.arxiv_2501_13105.rmTwoFour_ex_RM24`:
  concrete $\mathrm{RM}(2, 4)$ enumeration of all `7` size-`6` minimal recovery sets for $a_1$
  (`j = 4`).
* `Papers.arxiv_2501_13105.disjointRecoverySumEquivDual`,
  `Papers.arxiv_2501_13105.disjointRecoverySumEquivCheckedBy`,
  `Papers.arxiv_2501_13105.minimalDisjointRecoveryToDual`,
  `Papers.arxiv_2501_13105.minimalDisjointRecoveryToDual_injective`,
  `Papers.arxiv_2501_13105.rmOneThree_minimalDisjointRecovery_not_surjective`: dual-codeword
  bijection, strict injectivity from minimal disjoint sets, and $\mathrm{RM}(1, 3)$ witness.
* `Papers.arxiv_2501_13105.natCard_minWeight_dualReedMullerCode_constrained`,
  `Papers.arxiv_2501_13105.natCard_minWeight_reedMullerCode_constrained`,
  `Papers.arxiv_2501_13105.rmTwoFour_constrained_minweight_counts`,
  `Papers.arxiv_2501_13105.erratum_constrained_minweight_primal_rmTwoThree_ne`: constrained
  minimum-weight counts for dual (`ℓ ≤ r`) and repaired primal (`ℓ ≤ m - r`) codes,
  $\mathrm{RM}(2, 4)$ counts (`35, 7, 1`), and $\mathrm{RM}(2, 3)$ disproof (`0 ≠ 1` at `ℓ = 2`).

## Source correspondence

* `RM-TIT.tex` (Section IV): Theorem 6, Remark 1, Remark 2, Example 3, Remark 3 (and Figure 1), and
  Corollary 1.

## Formalization notes

* Theorem 6 (`RM-TIT.tex`, Section IV): $\binom{m - \ell}{r + 1 - \ell}_2$ counts
  size-`(2 ^ (r + 1) - 2 ^ ℓ)` recovery sets *other than* `S := rmSmallestRecoverySet r m j`
  (`R ≠ S`); at `ℓ = r`, `S` also has size `2 ^ r`, giving total count `2 ^ (m - r)` instead of
  `2 ^ (m - r) - 1` (`Papers.arxiv_2501_13105.erratum_thm_RecoverySetCount_rmOneTwo_ne`).
* Corollary 1 (`RM-TIT.tex`, Section IV): the primal count $\binom{m - \ell}{m - r - \ell}_2$ holds
  for $\ell \le m - r$, not for all $\ell \le r$
  (`Papers.arxiv_2501_13105.erratum_constrained_minweight_primal_rmTwoThree_ne`).
-/

public section

open Finset Matrix Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2501_13105

/-! ### 1. Second-smallest recovery-set bijection and counting (`thm:RecoverySetCount`) -/

section RecoverySetCounting

private lemma card_filter_lt_fin {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    #(Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ) = ℓ := by
  let e : Fin ℓ ↪ Fin m := ⟨Fin.castLE hℓ, Fin.castLE_injective hℓ⟩
  have hmap : (Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ) = Finset.univ.map e := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e, Fin.ext_iff]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma rmObjectOrder_last_of_le {r m ℓ : ℕ} (hℓr : ℓ ≤ r) (hℓm : ℓ ≤ m) :
    rmObjectOrder r m ⟨rmOrderEnd m ℓ - 1, Nat.lt_of_lt_of_le
      (Nat.sub_lt (rmOrderEnd_pos m ℓ) Nat.one_pos) (rmOrderEnd_le_rmDim hℓr)⟩ = ℓ := by
  rw [rmObjectOrder_def, rmRowSubset_last_of_le hℓr hℓm, card_filter_lt_fin hℓm]

private lemma zmod_two_val_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_eq_of_add_eq_zero {α : Type*} {x y : α → ZMod 2} (h : x + y = 0) :
    x = y := by
  ext i; have hi := congrFun h i; rw [Pi.add_apply, Pi.zero_apply] at hi
  rcases zmod_two_val_cases (x i) with h0 | h1 <;>
    rcases zmod_two_val_cases (y i) with h0' | h1' <;> simp_all

private lemma natCard_submodule_le_finrank_eq {m d : ℕ}
    (U : Submodule (ZMod 2) (Fin m → ZMod 2)) (hd : Module.finrank (ZMod 2) U ≤ d) :
    Nat.card {F : Submodule (ZMod 2) (Fin m → ZMod 2) //
      U ≤ F ∧ Module.finrank (ZMod 2) F = d} =
        qBinom 2 (m - Module.finrank (ZMod 2) U) (d - Module.finrank (ZMod 2) U) := by
  let e : {F : Submodule (ZMod 2) (Fin m → ZMod 2) //
        U ≤ F ∧ Module.finrank (ZMod 2) F = d} ≃
      {F : Submodule (ZMod 2) (Fin m → ZMod 2) // U ≤ F ∧ F ≤ ⊤ ∧
        Module.finrank (ZMod 2) F = Module.finrank (ZMod 2) U + (d - Module.finrank (ZMod 2) U)} :=
    { toFun := fun F ↦ ⟨F.1, F.2.1, le_top, by rw [F.2.2]; omega⟩
      invFun := fun F ↦ ⟨F.1, F.2.1, by rw [F.2.2.2]; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq (u := U) (a := ⊤)
    le_top (d - Module.finrank (ZMod 2) U), Nat.card_zmod, finrank_top, Module.finrank_fin_fun]

private lemma natCard_subtype_iff {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    Nat.card {x // P x} = Nat.card {x // Q x} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

private lemma flatIndicator_comp_symm_rmColsOfSet {m : ℕ} (S : Set (Fin m → ZMod 2)) :
    flatIndicator (ZMod 2) (rmColsOfSet S : Set (Fin (2 ^ m))) ∘ (rmPointEquiv m).symm =
      flatIndicator (ZMod 2) S := by
  ext v; rw [Function.comp_apply]
  by_cases hv : v ∈ S
  · have hm : (rmPointEquiv m).symm v ∈ (rmColsOfSet S : Set (Fin (2 ^ m))) := by
      rw [Finset.mem_coe, mem_rmColsOfSet_iff, Equiv.apply_symm_apply]; exact hv
    rw [flatIndicator_of_mem hm, flatIndicator_of_mem hv]
  · have hn : (rmPointEquiv m).symm v ∉ (rmColsOfSet S : Set (Fin (2 ^ m))) := by
      rw [Finset.mem_coe, mem_rmColsOfSet_iff, Equiv.apply_symm_apply]; exact hv
    rw [flatIndicator_of_notMem hn, flatIndicator_of_notMem hv]

private lemma flatIndicator_finset_mem_reindex_iff {m : ℕ}
    {C : LinearCode (ZMod 2) (Fin m → ZMod 2)} (T : Finset (Fin (2 ^ m))) :
    flatIndicator (ZMod 2) (T : Set (Fin (2 ^ m))) ∈ reindex C (rmPointEquiv m) ↔
      flatIndicator (ZMod 2) (rmPointEquiv m '' (T : Set (Fin (2 ^ m)))) ∈ C := by
  rw [mem_reindex]; constructor
  · rintro ⟨y, hy, hyT⟩
    have heq : flatIndicator (ZMod 2) (rmPointEquiv m '' (T : Set (Fin (2 ^ m)))) = y := by
      ext v; by_cases hv : (rmPointEquiv m).symm v ∈ T
      · have hm : v ∈ rmPointEquiv m '' (T : Set (Fin (2 ^ m))) :=
          ⟨(rmPointEquiv m).symm v, Finset.mem_coe.mpr hv, (rmPointEquiv m).apply_symm_apply v⟩
        rw [flatIndicator_of_mem hm, ← flatIndicator_of_mem (Finset.mem_coe.mpr hv), ← hyT,
          Equiv.apply_symm_apply]
      · have hn : v ∉ rmPointEquiv m '' (T : Set (Fin (2 ^ m))) := by
          rintro ⟨p, hp, rfl⟩; exact hv (by simpa using Finset.mem_coe.mp hp)
        rw [flatIndicator_of_notMem hn, ← flatIndicator_of_notMem (Finset.mem_coe.mpr.mt hv),
          ← hyT, Equiv.apply_symm_apply]
    exact heq ▸ hy
  · intro hC
    refine ⟨flatIndicator (ZMod 2) (rmPointEquiv m '' (T : Set (Fin (2 ^ m)))), hC, fun p ↦ ?_⟩
    by_cases hp : p ∈ T
    · have hm : rmPointEquiv m p ∈ rmPointEquiv m '' (T : Set (Fin (2 ^ m))) :=
        ⟨p, Finset.mem_coe.mpr hp, rfl⟩
      rw [flatIndicator_of_mem hm, flatIndicator_of_mem (Finset.mem_coe.mpr hp)]
    · have hn : rmPointEquiv m p ∉ rmPointEquiv m '' (T : Set (Fin (2 ^ m))) := by
        rintro ⟨q, hq, hqp⟩; exact hp ((rmPointEquiv m).injective hqp ▸ Finset.mem_coe.mp hq)
      rw [flatIndicator_of_notMem hn, flatIndicator_of_notMem (Finset.mem_coe.mpr.mt hp)]

private lemma coe_mk'_zero_submodule {m : ℕ} (F : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    (AffineSubspace.mk' (0 : Fin m → ZMod 2) F : Set (Fin m → ZMod 2)) =
      (F : Set (Fin m → ZMod 2)) := by
  ext x; change x ∈ AffineSubspace.mk' 0 F ↔ x ∈ F
  rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]

private lemma sum_col_rmColsOfSet_submodule_eq_zero {r m : ℕ} (hrm : r + 1 ≤ m)
    {F : Submodule (ZMod 2) (Fin m → ZMod 2)} (hdim : Module.finrank (ZMod 2) F = r + 1) :
    ∑ p ∈ rmColsOfSet (F : Set (Fin m → ZMod 2)), (rmGenMatrix r m).col p = 0 := by
  rw [← rmGenMatrix_mulVec_flatIndicator, rmGenMatrix_mulVec_eq_zero_iff_mem_dual hrm,
    flatIndicator_comp_symm_rmColsOfSet, ← coe_mk'_zero_submodule F]
  have hL_dim : Module.finrank (ZMod 2)
      (AffineSubspace.mk' (0 : Fin m → ZMod 2) F).direction = m - (m - r - 1) := by
    rw [AffineSubspace.direction_mk', hdim]; omega
  exact flatIndicator_mem_reedMullerCode_of_finrank (by omega)
    (AffineSubspace.mk'_nonempty 0 F) hL_dim

private lemma card_rmColsOfSet_submodule {m : ℕ} (F : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    #(rmColsOfSet (F : Set (Fin m → ZMod 2))) = 2 ^ Module.finrank (ZMod 2) F := by
  rw [card_rmColsOfSet, ← coe_mk'_zero_submodule F,
    ncard_affineSubspace_eq_pow_finrank_direction (AffineSubspace.mk'_nonempty 0 F),
    AffineSubspace.direction_mk']

private lemma rmSmallestRecoverySet_subset_rmColsOfSet {r m : ℕ} {j : Fin (rmDim r m)}
    {F : Submodule (ZMod 2) (Fin m → ZMod 2)} (hSF : rmSmallestSubmodule r m j ≤ F) :
    rmSmallestRecoverySet r m j ⊆ rmColsOfSet (F : Set (Fin m → ZMod 2)) := fun _ hp ↦ by
  rw [mem_rmColsOfSet_iff, SetLike.mem_coe]
  exact hSF (mem_rmSmallestSubmodule_iff.mpr (mem_rmSmallestRecoverySet_iff.mp hp))

/-- For `r + 1 ≤ m`, any column subset `R ≠ rmSmallestRecoverySet r m j` with column sum
`Pi.single j 1` and cardinality `2 ^ (r + 1) - 2 ^ rmObjectOrder r m j` is disjoint from
`rmSmallestRecoverySet r m j`. -/
theorem disjoint_rmSmallestRecoverySet_of_sum_col_eq_of_ne_card {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {R : Finset (Fin (2 ^ m))}
    (hsum : ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1)
    (hne : R ≠ rmSmallestRecoverySet r m j)
    (hcard : #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j) :
    Disjoint R (rmSmallestRecoverySet r m j) :=
  (symmDiff_card_ge_of_sum_col_eq_ne hrm hsum hne).2.2.2 hcard

/-- For `r + 1 ≤ m`, any column subset `R ≠ rmSmallestRecoverySet r m j` with column sum
`Pi.single j 1` and cardinality `2 ^ (r + 1) - 2 ^ rmObjectOrder r m j` is automatically a
minimal recovery set for message symbol `j`. -/
theorem isMinimalRecoverySet_of_sum_col_eq_of_ne_card {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {R : Finset (Fin (2 ^ m))}
    (hsum : ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1)
    (hne : R ≠ rmSmallestRecoverySet r m j)
    (hcard : #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j) :
    IsMinimalRecoverySet (rmGenMatrix r m) j R := by
  have hdisj := disjoint_rmSmallestRecoverySet_of_sum_col_eq_of_ne_card hrm hsum hne hcard
  refine ⟨isRecoverySet_of_sum_col_eq hsum, fun R' hss hR' ↦ ?_⟩
  obtain ⟨R'', hsub, hsum''⟩ := isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two.mp hR'
  have hss'' : R'' ⊂ R := hsub.trans_ssubset hss
  have hne'' : R'' ≠ rmSmallestRecoverySet r m j := fun heq ↦ Finset.disjoint_left.mp hdisj
    (hss''.subset (heq ▸ zero_mem_rmSmallestRecoverySet r m j))
    (zero_mem_rmSmallestRecoverySet r m j)
  have hge := (symmDiff_card_ge_of_sum_col_eq_ne hrm hsum'' hne'').2.2.1
  have hlt : #R'' < #R := Finset.card_lt_card hss''
  omega

private lemma otherSecondSmallestRecovery_forward_mem {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {R : Finset (Fin (2 ^ m))}
    (hR : IsMinimalRecoverySet (rmGenMatrix r m) j R) (hne : R ≠ rmSmallestRecoverySet r m j)
    (hcard : #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j) :
    let F := Submodule.span (ZMod 2)
      (rmPointEquiv m '' ((R ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) :
        Set (Fin (2 ^ m))))
    (F : Set (Fin m → ZMod 2)) =
        rmPointEquiv m '' ((R ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) :
          Set (Fin (2 ^ m))) ∧
      rmSmallestSubmodule r m j ≤ F ∧ Module.finrank (ZMod 2) F = r + 1 := by
  set S := rmSmallestRecoverySet r m j
  have hsum := hR.sum_col_eq
  have hdisj := disjoint_rmSmallestRecoverySet_of_sum_col_eq_of_ne_card hrm hsum hne hcard
  have hmem_dual := union_mem_dual_of_sum_col_eq hrm hdisj
    (hsum.trans (sum_col_rmSmallestRecoverySet r m j).symm)
  have hS_le : 2 ^ rmObjectOrder r m j ≤ 2 ^ (r + 1) :=
    Nat.pow_le_pow_right (by omega) ((rmObjectOrder_le r m j).trans (Nat.le_succ r))
  have hwt : hammingNorm (flatIndicator (ZMod 2)
      (rmPointEquiv m '' ((R ∪ S : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))))) =
      2 ^ (m - (m - r - 1)) := by
    rw [hammingNorm_flatIndicator, (rmPointEquiv m).injective.injOn.ncard_image,
      Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hcard,
      card_rmSmallestRecoverySet, show m - (m - r - 1) = r + 1 by omega]; omega
  obtain ⟨L, _, hL_dim, hL_eq⟩ :=
    (reedMullerCode_minWeight_iff_flat (r := m - r - 1) (m := m) (by omega) _).mp ⟨hmem_dual, hwt⟩
  have himg := flatIndicator_injective (ZMod 2) (Fin m → ZMod 2) hL_eq
  have h0L : (0 : Fin m → ZMod 2) ∈ (L : Set (Fin m → ZMod 2)) := by
    rw [← himg]; exact ⟨0, Finset.mem_coe.mpr
      (Finset.mem_union_right R (zero_mem_rmSmallestRecoverySet r m j)), rmPointEquiv_zero m⟩
  have hL_dir : (L.direction : Set (Fin m → ZMod 2)) = (L : Set (Fin m → ZMod 2)) := by
    ext v; rw [SetLike.mem_coe, ← AffineSubspace.vadd_mem_iff_mem_direction _ h0L,
      vadd_eq_add, add_zero, SetLike.mem_coe]
  have hspan_eq : Submodule.span (ZMod 2)
      (rmPointEquiv m '' ((R ∪ S : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))) = L.direction := by
    rw [himg, ← hL_dir, Submodule.span_eq]
  refine ⟨by rw [hspan_eq, hL_dir, himg], fun v hv ↦ Submodule.subset_span ?_, by
    rw [hspan_eq, hL_dim]; omega⟩
  rw [← SetLike.mem_coe, ← rmPointEquiv_image_rmSmallestRecoverySet] at hv
  rcases hv with ⟨p, hp, rfl⟩
  exact ⟨p, Finset.mem_coe.mpr (Finset.mem_union_right R (Finset.mem_coe.mp hp)), rfl⟩

private lemma otherSecondSmallestRecovery_backward_mem {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) {F : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hSF : rmSmallestSubmodule r m j ≤ F) (hdim : Module.finrank (ZMod 2) F = r + 1) :
    let R := rmColsOfSet (F : Set (Fin m → ZMod 2)) \ rmSmallestRecoverySet r m j
    IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j := by
  set S := rmSmallestRecoverySet r m j
  set A := rmColsOfSet (F : Set (Fin m → ZMod 2))
  have hSA : S ⊆ A := rmSmallestRecoverySet_subset_rmColsOfSet hSF
  have hsum_add :
      (∑ p ∈ A \ S, (rmGenMatrix r m).col p) + ∑ p ∈ S, (rmGenMatrix r m).col p = 0 := by
    rw [Finset.sum_sdiff hSA, sum_col_rmColsOfSet_submodule_eq_zero hrm hdim]
  have hsumR : ∑ p ∈ A \ S, (rmGenMatrix r m).col p = Pi.single j 1 :=
    (zmod_two_eq_of_add_eq_zero hsum_add).trans (sum_col_rmSmallestRecoverySet r m j)
  have hne : A \ S ≠ S := fun heq ↦ by
    have h0 : (0 : Fin (2 ^ m)) ∈ A \ S := by rw [heq]; exact zero_mem_rmSmallestRecoverySet r m j
    exact (Finset.mem_sdiff.mp h0).2 (zero_mem_rmSmallestRecoverySet r m j)
  have hcard : #(A \ S) = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j := by
    rw [Finset.card_sdiff_of_subset hSA, card_rmColsOfSet_submodule, hdim,
      card_rmSmallestRecoverySet]
  exact ⟨isMinimalRecoverySet_of_sum_col_eq_of_ne_card hrm hsumR hne hcard, hne, hcard⟩

/-- Explicit equivalence for `r + 1 ≤ m` between minimal recovery sets
`R ≠ rmSmallestRecoverySet r m j` of size `2 ^ (r + 1) - 2 ^ rmObjectOrder r m j` and
`(r + 1)`-dimensional subspaces `F ≥ rmSmallestSubmodule r m j`. -/
noncomputable def otherSecondSmallestRecoveryEquivSubspace {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} ≃
    {F : Submodule (ZMod 2) (Fin m → ZMod 2) //
      rmSmallestSubmodule r m j ≤ F ∧ Module.finrank (ZMod 2) F = r + 1} where
  toFun R :=
    let hm := otherSecondSmallestRecovery_forward_mem hrm R.2.1 R.2.2.1 R.2.2.2
    ⟨Submodule.span (ZMod 2) (rmPointEquiv m ''
      ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))),
      hm.2.1, hm.2.2⟩
  invFun F :=
    ⟨rmColsOfSet (F.1 : Set (Fin m → ZMod 2)) \ rmSmallestRecoverySet r m j,
      otherSecondSmallestRecovery_backward_mem hrm j F.2.1 F.2.2⟩
  left_inv R := by
    ext p; dsimp only
    have hm := otherSecondSmallestRecovery_forward_mem hrm R.2.1 R.2.2.1 R.2.2.2; dsimp only at hm
    have hdisj := disjoint_rmSmallestRecoverySet_of_sum_col_eq_of_ne_card hrm
      R.2.1.sum_col_eq R.2.2.1 R.2.2.2
    have hcols : rmColsOfSet ((Submodule.span (ZMod 2) (rmPointEquiv m ''
        ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))) :
        Submodule (ZMod 2) (Fin m → ZMod 2)) : Set (Fin m → ZMod 2)) =
        R.1 ∪ rmSmallestRecoverySet r m j := by
      ext q; rw [mem_rmColsOfSet_iff, SetLike.mem_coe, ← SetLike.mem_coe, hm.1,
        (rmPointEquiv m).injective.mem_set_image, Finset.mem_coe]
    rw [hcols, Finset.union_sdiff_cancel_right hdisj]
  right_inv F := by
    ext v; dsimp only
    rw [Finset.sdiff_union_of_subset (rmSmallestRecoverySet_subset_rmColsOfSet F.2.1),
      rmPointEquiv_image_rmColsOfSet, Submodule.span_eq]

/-- Definitional formula for
`Papers.arxiv_2501_13105.otherSecondSmallestRecoveryEquivSubspace`. -/
theorem otherSecondSmallestRecoveryEquivSubspace_def {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (R : {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j}) :
    (otherSecondSmallestRecoveryEquivSubspace hrm j R : Submodule (ZMod 2) (Fin m → ZMod 2)) =
      Submodule.span (ZMod 2) (rmPointEquiv m ''
        ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))) := (rfl)

/-- Evaluation of `Papers.arxiv_2501_13105.otherSecondSmallestRecoveryEquivSubspace`. -/
@[simp, grind =] theorem otherSecondSmallestRecoveryEquivSubspace_apply {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (R : {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j}) :
    (otherSecondSmallestRecoveryEquivSubspace hrm j R : Submodule (ZMod 2) (Fin m → ZMod 2)) =
      Submodule.span (ZMod 2) (rmPointEquiv m ''
        ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))) := (rfl)

/-- Underlying point set of `otherSecondSmallestRecoveryEquivSubspace hrm j R`. -/
theorem coe_otherSecondSmallestRecoveryEquivSubspace_apply {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (R : {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j}) :
    ((otherSecondSmallestRecoveryEquivSubspace hrm j R :
        Submodule (ZMod 2) (Fin m → ZMod 2)) : Set (Fin m → ZMod 2)) =
      rmPointEquiv m ''
        ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) :=
  (otherSecondSmallestRecovery_forward_mem hrm R.2.1 R.2.2.1 R.2.2.2).1

/-- Inverse evaluation of `Papers.arxiv_2501_13105.otherSecondSmallestRecoveryEquivSubspace`. -/
@[simp, grind =] theorem otherSecondSmallestRecoveryEquivSubspace_symm_apply {r m : ℕ}
    (hrm : r + 1 ≤ m) (j : Fin (rmDim r m)) (F : {F : Submodule (ZMod 2) (Fin m → ZMod 2) //
      rmSmallestSubmodule r m j ≤ F ∧ Module.finrank (ZMod 2) F = r + 1}) :
    ((otherSecondSmallestRecoveryEquivSubspace hrm j).symm F : Finset (Fin (2 ^ m))) =
      rmColsOfSet (F.1 : Set (Fin m → ZMod 2)) \ rmSmallestRecoverySet r m j := (rfl)

/-- Every minimal recovery set `R ≠ rmSmallestRecoverySet r m j` of size
`2 ^ (r + 1) - 2 ^ rmObjectOrder r m j` is disjoint from `rmSmallestRecoverySet r m j` and equals
`rmColsOfSet (F : Set _) \ rmSmallestRecoverySet r m j` for a unique `(r + 1)`-subspace
`F ≥ rmSmallestSubmodule r m j`. -/
theorem existsUnique_submodule_otherSecondSmallestRecovery {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {R : Finset (Fin (2 ^ m))}
    (hR : IsMinimalRecoverySet (rmGenMatrix r m) j R) (hne : R ≠ rmSmallestRecoverySet r m j)
    (hcard : #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j) :
    Disjoint R (rmSmallestRecoverySet r m j) ∧
      ∃! F : Submodule (ZMod 2) (Fin m → ZMod 2),
        rmSmallestSubmodule r m j ≤ F ∧ Module.finrank (ZMod 2) F = r + 1 ∧
        R = rmColsOfSet (F : Set (Fin m → ZMod 2)) \ rmSmallestRecoverySet r m j := by
  refine ⟨disjoint_rmSmallestRecoverySet_of_sum_col_eq_of_ne_card hrm hR.sum_col_eq hne hcard, ?_⟩
  let e := otherSecondSmallestRecoveryEquivSubspace hrm j
  let R' : {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} :=
    ⟨R, hR, hne, hcard⟩
  refine ⟨(e R').1, ⟨(e R').2.1, (e R').2.2, ?_⟩, fun F' ⟨hSF', hdim', hEq'⟩ ↦ ?_⟩
  · have hleft : (e.symm (e R')).1 = R'.1 := congrArg Subtype.val (e.symm_apply_apply R')
    rw [otherSecondSmallestRecoveryEquivSubspace_symm_apply] at hleft; exact hleft.symm
  · have hsymm : e.symm ⟨F', hSF', hdim'⟩ = R' := by
      apply Subtype.ext; rw [otherSecondSmallestRecoveryEquivSubspace_symm_apply]; exact hEq'.symm
    exact congrArg Subtype.val ((e.symm_apply_eq).mp hsymm)

/-- **Second-smallest recovery-set enumeration (unconditional `R ≠ S` form)**: for all
`r + 1 ≤ m` and `j : Fin (rmDim r m)` with `ℓ := rmObjectOrder r m j`, minimal and column-sum
recovery sets `R ≠ rmSmallestRecoverySet r m j` of size `2 ^ (r + 1) - 2 ^ ℓ` have cardinality
`qBinom 2 (m - ℓ) (r + 1 - ℓ)`, and each `p ∉ S` lies in `qBinom 2 (m - ℓ - 1) (r - ℓ)` sets. -/
theorem recoverySetCount_ne_smallest {r m : ℕ} (hrm : r + 1 ≤ m) (j : Fin (rmDim r m)) :
    Nat.card {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} =
        qBinom 2 (m - rmObjectOrder r m j) (r + 1 - rmObjectOrder r m j) ∧
    Nat.card {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} =
        qBinom 2 (m - rmObjectOrder r m j) (r + 1 - rmObjectOrder r m j) ∧
    ∀ p : Fin (2 ^ m), p ∉ rmSmallestRecoverySet r m j →
      Nat.card {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
        R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ∧ p ∈ R} =
          qBinom 2 (m - rmObjectOrder r m j - 1) (r - rmObjectOrder r m j) := by
  have hℓr : rmObjectOrder r m j ≤ r := rmObjectOrder_le r m j
  let U := rmSmallestSubmodule r m j
  have hU_dim : Module.finrank (ZMod 2) U = rmObjectOrder r m j := finrank_rmSmallestSubmodule r m j
  have hcard_min : Nat.card {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} =
        qBinom 2 (m - rmObjectOrder r m j) (r + 1 - rmObjectOrder r m j) := by
    rw [Nat.card_congr (otherSecondSmallestRecoveryEquivSubspace hrm j),
      natCard_submodule_le_finrank_eq U (by rw [hU_dim]; omega), hU_dim]
  have hcard_sum : Nat.card {R : Finset (Fin (2 ^ m)) //
      ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} =
        qBinom 2 (m - rmObjectOrder r m j) (r + 1 - rmObjectOrder r m j) := by
    refine (natCard_subtype_iff ?_).trans hcard_min
    intro R
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨isMinimalRecoverySet_of_sum_col_eq_of_ne_card hrm h1 h2 h3, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1.sum_col_eq, h2, h3⟩⟩
  refine ⟨hcard_min, hcard_sum, fun p hp ↦ ?_⟩
  have hpU : rmPointEquiv m p ∉ U := fun hmem ↦
    hp (mem_rmSmallestRecoverySet_iff.mpr (mem_rmSmallestSubmodule_iff.mp hmem))
  let U' : Submodule (ZMod 2) (Fin m → ZMod 2) := U ⊔ Submodule.span (ZMod 2) {rmPointEquiv m p}
  have hU'_dim : Module.finrank (ZMod 2) U' = rmObjectOrder r m j + 1 := by
    rw [show U' = U ⊔ (ZMod 2) ∙ rmPointEquiv m p from rfl,
      Submodule.finrank_sup_span_singleton hpU, hU_dim]
  have hiff_mem : ∀ R : {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j},
      p ∈ R.1 ↔ U' ≤ (otherSecondSmallestRecoveryEquivSubspace hrm j R).1 := by
    intro R; have hF_coe := coe_otherSecondSmallestRecoveryEquivSubspace_apply hrm j R; constructor
    · intro hpR
      refine sup_le (otherSecondSmallestRecoveryEquivSubspace hrm j R).2.1
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      rw [hF_coe]; exact ⟨p, Finset.mem_coe.mpr (Finset.mem_union_left _ hpR), rfl⟩
    · intro hU'F
      have hpF : rmPointEquiv m p ∈ ((otherSecondSmallestRecoveryEquivSubspace hrm j R :
          Submodule (ZMod 2) (Fin m → ZMod 2)) : Set (Fin m → ZMod 2)) :=
        hU'F (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      rw [hF_coe, (rmPointEquiv m).injective.mem_set_image, Finset.mem_coe,
        Finset.mem_union] at hpF
      exact hpF.elim id fun hpS ↦ False.elim (hp hpS)
  let e1 : {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ∧ p ∈ R} ≃
      {R₀ : {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
        R ≠ rmSmallestRecoverySet r m j ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} //
        p ∈ R₀.1} :=
    { toFun := fun R ↦ ⟨⟨R.1, R.2.1, R.2.2.1, R.2.2.2.1⟩, R.2.2.2.2⟩
      invFun := fun R₀ ↦ ⟨R₀.1.1, R₀.1.2.1, R₀.1.2.2.1, R₀.1.2.2.2, R₀.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 := Equiv.subtypeEquiv (otherSecondSmallestRecoveryEquivSubspace hrm j)
    (p := fun R₀ ↦ p ∈ R₀.1) (q := fun F₀ ↦ U' ≤ F₀.1) hiff_mem
  let e3 : {F₀ : {F : Submodule (ZMod 2) (Fin m → ZMod 2) //
        U ≤ F ∧ Module.finrank (ZMod 2) F = r + 1} // U' ≤ F₀.1} ≃
      {F : Submodule (ZMod 2) (Fin m → ZMod 2) // U' ≤ F ∧ Module.finrank (ZMod 2) F = r + 1} :=
    { toFun := fun F₀ ↦ ⟨F₀.1.1, F₀.2, F₀.1.2.2⟩
      invFun := fun F ↦ ⟨⟨F.1, le_trans le_sup_left F.2.1, F.2.2⟩, F.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr ((e1.trans e2).trans e3),
    natCard_submodule_le_finrank_eq U' (by rw [hU'_dim]; omega), hU'_dim,
    show m - (rmObjectOrder r m j + 1) = m - rmObjectOrder r m j - 1 by omega,
    show r + 1 - (rmObjectOrder r m j + 1) = r - rmObjectOrder r m j by omega]

private lemma card_ne_smallest_of_order_lt {r m : ℕ} {j : Fin (rmDim r m)}
    (hlt : rmObjectOrder r m j < r) {R : Finset (Fin (2 ^ m))}
    (hcard : #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j) :
    R ≠ rmSmallestRecoverySet r m j := by
  intro heq; rw [heq, card_rmSmallestRecoverySet] at hcard
  have h1 : 2 ^ rmObjectOrder r m j < 2 ^ r := Nat.pow_lt_pow_right (by omega) hlt
  have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r; omega

/-- **Second-smallest recovery-set enumeration for `rmObjectOrder r m j < r`**: when `ℓ < r`,
`R ≠ rmSmallestRecoverySet r m j` holds automatically from `#R = 2 ^ (r + 1) - 2 ^ ℓ`, yielding the
same `qBinom` total and 1-design counts without `R ≠ S`. -/
theorem recoverySetCount_of_order_lt {r m : ℕ} (hrm : r + 1 ≤ m) (j : Fin (rmDim r m))
    (hlt : rmObjectOrder r m j < r) :
    Nat.card {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} =
        qBinom 2 (m - rmObjectOrder r m j) (r + 1 - rmObjectOrder r m j) ∧
    Nat.card {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} =
        qBinom 2 (m - rmObjectOrder r m j) (r + 1 - rmObjectOrder r m j) ∧
    ∀ p : Fin (2 ^ m), p ∉ rmSmallestRecoverySet r m j →
      Nat.card {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
        #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ∧ p ∈ R} =
          qBinom 2 (m - rmObjectOrder r m j - 1) (r - rmObjectOrder r m j) := by
  have hcnt := recoverySetCount_ne_smallest hrm j
  refine ⟨?_, ?_, fun p hp ↦ ?_⟩
  · refine (natCard_subtype_iff ?_).trans hcnt.1; intro R
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, card_ne_smallest_of_order_lt hlt h2, h2⟩,
      fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  · refine (natCard_subtype_iff ?_).trans hcnt.2.1; intro R
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, card_ne_smallest_of_order_lt hlt h2, h2⟩,
      fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  · refine (natCard_subtype_iff ?_).trans (hcnt.2.2 p hp); intro R
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, card_ne_smallest_of_order_lt hlt h2, h2, h3⟩,
      fun ⟨h1, _, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Complete `restate:recovery_set` summary for lower-order objects `rmObjectOrder r m j < r` when
`r + 1 ≤ m`. -/
theorem restate_recoverySet_lt_order {r m : ℕ} (hrm : r + 1 ≤ m) (j : Fin (rmDim r m))
    (hlt : rmObjectOrder r m j < r) :
    ((0 : Fin (2 ^ m)) ∈ rmSmallestRecoverySet r m j ∧
      #(rmSmallestRecoverySet r m j) = 2 ^ rmObjectOrder r m j ∧
      ∑ p ∈ rmSmallestRecoverySet r m j, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      IsMinimalRecoverySet (rmGenMatrix r m) j (rmSmallestRecoverySet r m j)) ∧
    (∀ R : Finset (Fin (2 ^ m)),
      IsMinimalRecoverySet (rmGenMatrix r m) j R → #R < 2 ^ r →
        R = rmSmallestRecoverySet r m j) ∧
    (∀ R : Finset (Fin (2 ^ m)),
      IsMinimalRecoverySet (rmGenMatrix r m) j R → R ≠ rmSmallestRecoverySet r m j →
        2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #(R \ rmSmallestRecoverySet r m j) ∧
        2 ^ r < 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ∧
        2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #R) ∧
    (Nat.card {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
      #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j} =
        qBinom 2 (m - rmObjectOrder r m j) (r + 1 - rmObjectOrder r m j) ∧
    ∀ p : Fin (2 ^ m), p ∉ rmSmallestRecoverySet r m j →
      Nat.card {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
        #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ∧ p ∈ R} =
          qBinom 2 (m - rmObjectOrder r m j - 1) (r - rmObjectOrder r m j)) :=
  let hprop := rmSmallestRecoverySet_properties r m j
  let hbounds := recoverySet_card_bounds_lt_order hrm j hlt
  let hcnt := recoverySetCount_of_order_lt hrm j hlt
  ⟨⟨hprop.1, hprop.2.1, hprop.2.2.1, rmSmallestRecoverySet_isMinimalRecoverySet hrm j⟩,
    hbounds.2.1, hbounds.2.2.2.1, ⟨hcnt.1, hcnt.2.2⟩⟩

private lemma disjoint_of_sum_col_eq_two_pow_order {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {R₁ R₂ : Finset (Fin (2 ^ m))}
    (h1 : ∑ p ∈ R₁, (rmGenMatrix r m).col p = Pi.single j 1) (hc1 : #R₁ = 2 ^ r)
    (h2 : ∑ p ∈ R₂, (rmGenMatrix r m).col p = Pi.single j 1) (hc2 : #R₂ = 2 ^ r)
    (hne : R₁ ≠ R₂) : Disjoint R₁ R₂ := by
  have hmem := symmDiff_mem_dual_of_sum_col_eq hrm (h1.trans h2.symm)
  have hsd_ne : (symmDiff R₁ R₂).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hne
    ext p; by_contra hneq; exact Finset.notMem_empty p (hemp ▸ Finset.mem_symmDiff.mpr (by tauto))
  have hc0 : flatIndicator (ZMod 2) (rmPointEquiv m ''
      ((symmDiff R₁ R₂ : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))) ≠ 0 := by
    intro hz; rcases hsd_ne with ⟨p₀, hp₀⟩
    have hval := congrFun hz (rmPointEquiv m p₀)
    have hm : rmPointEquiv m p₀ ∈ rmPointEquiv m ''
        ((symmDiff R₁ R₂ : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) :=
      ⟨p₀, Finset.mem_coe.mpr hp₀, rfl⟩
    rw [flatIndicator_of_mem hm] at hval; exact one_ne_zero hval
  have hwt := le_hammingNorm_of_mem_reedMullerCode_zmod_two (r := m - r - 1) (m := m)
    (by omega) hmem hc0
  rw [hammingNorm_flatIndicator, (rmPointEquiv m).injective.injOn.ncard_image,
    Set.ncard_coe_finset, show m - (m - r - 1) = r + 1 by omega] at hwt
  have hdisj_sd : Disjoint (R₁ \ R₂) (R₂ \ R₁) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have hsd_card : #(symmDiff R₁ R₂) = #(R₁ \ R₂) + #(R₂ \ R₁) := by
    rw [symmDiff_def, Finset.card_union_of_disjoint hdisj_sd]
  have h1_split : #(R₁ \ R₂) + #(R₁ ∩ R₂) = #R₁ := Finset.card_sdiff_add_card_inter R₁ R₂
  have h2_split : #(R₂ \ R₁) + #(R₁ ∩ R₂) = #R₂ := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter R₂ R₁
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
  have hinter0 : #(R₁ ∩ R₂) = 0 := by omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)

private lemma eq_rmRecoveryCoset_of_sum_col_eq_of_order_eq {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hord : rmObjectOrder r m j = r) {R : Finset (Fin (2 ^ m))}
    (hsum : ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1) (hcard : #R = 2 ^ r) :
    ∃! q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j, R = rmRecoveryCoset r m j q := by
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.two_pow_pos r)
  let q₀ : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j :=
    Submodule.Quotient.mk (rmPointEquiv m p₀)
  have hR_eq : R = rmRecoveryCoset r m j q₀ := by
    by_contra hne
    have hdisj := disjoint_of_sum_col_eq_two_pow_order hrm hsum hcard
      (sum_col_rmRecoveryCoset_of_order_eq hord q₀) (by rw [card_rmRecoveryCoset, hord]) hne
    exact Finset.disjoint_left.mp hdisj hp₀ (mem_rmRecoveryCoset_iff.mpr rfl)
  refine ⟨q₀, hR_eq, fun q hq ↦ (mem_rmRecoveryCoset_iff.mp (hq ▸ hp₀)).symm⟩

/-- Explicit bijection when `r + 1 ≤ m` and `rmObjectOrder r m j = r` from
`(Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j` onto all minimal recovery sets of size `2 ^ r`. -/
noncomputable def rmRecoveryCosetEquivOrderEq {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hord : rmObjectOrder r m j = r) :
    ((Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) ≃
      {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R = 2 ^ r} where
  toFun q := ⟨rmRecoveryCoset r m j q, rmRecoveryCoset_isMinimalRecoverySet hrm hord q,
    by rw [card_rmRecoveryCoset, hord]⟩
  invFun R :=
    (eq_rmRecoveryCoset_of_sum_col_eq_of_order_eq hrm hord R.2.1.sum_col_eq R.2.2).choose
  left_inv q := ((eq_rmRecoveryCoset_of_sum_col_eq_of_order_eq hrm hord
    (sum_col_rmRecoveryCoset_of_order_eq hord q)
    (by rw [card_rmRecoveryCoset, hord])).choose_spec.2 q rfl).symm
  right_inv R := Subtype.ext
    (eq_rmRecoveryCoset_of_sum_col_eq_of_order_eq hrm hord R.2.1.sum_col_eq
      R.2.2).choose_spec.1.symm

/-- Definitional formula for `Papers.arxiv_2501_13105.rmRecoveryCosetEquivOrderEq`. -/
theorem rmRecoveryCosetEquivOrderEq_def {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hord : rmObjectOrder r m j = r)
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    (rmRecoveryCosetEquivOrderEq hrm hord q : Finset (Fin (2 ^ m))) =
      rmRecoveryCoset r m j q := (rfl)

/-- Evaluation of `Papers.arxiv_2501_13105.rmRecoveryCosetEquivOrderEq`. -/
@[simp, grind =] theorem rmRecoveryCosetEquivOrderEq_apply {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hord : rmObjectOrder r m j = r)
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    (rmRecoveryCosetEquivOrderEq hrm hord q : Finset (Fin (2 ^ m))) =
      rmRecoveryCoset r m j q := (rfl)

/-- **Order-$r$ specialization (`ℓ = r`)**: when `r + 1 ≤ m` and `rmObjectOrder r m j = r`,
there are `2 ^ (m - r) = qBinom 2 (m - r) 1 + 1` minimal (or column-sum) recovery sets of size
`2 ^ r`, pairwise disjoint, partitioning `Fin (2 ^ m)`. -/
theorem recoverySetCount_of_order_eq {r m : ℕ} (hrm : r + 1 ≤ m) {j : Fin (rmDim r m)}
    (hord : rmObjectOrder r m j = r) :
    qBinom 2 (m - r) (r + 1 - r) = 2 ^ (m - r) - 1 ∧
    qBinom 2 (m - r - 1) (r - r) = 1 ∧
    Nat.card {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R = 2 ^ r} = 2 ^ (m - r) ∧
    Nat.card {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R = 2 ^ r} = qBinom 2 (m - r) 1 + 1 ∧
    Nat.card {R : Finset (Fin (2 ^ m)) //
      ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧ #R = 2 ^ r} = 2 ^ (m - r) ∧
    (∀ R₁ R₂ : Finset (Fin (2 ^ m)),
      IsMinimalRecoverySet (rmGenMatrix r m) j R₁ → #R₁ = 2 ^ r →
      IsMinimalRecoverySet (rmGenMatrix r m) j R₂ → #R₂ = 2 ^ r →
      R₁ ≠ R₂ → Disjoint R₁ R₂) ∧
    (∀ p : Fin (2 ^ m), ∃! R : Finset (Fin (2 ^ m)),
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R = 2 ^ r ∧ p ∈ R) := by
  have hqb1 : qBinom 2 (m - r) 1 = 2 ^ (m - r) - 1 := by
    simpa using qBinom_one_right_mul_sub_one 2 (m - r)
  have hqb1' : qBinom 2 (m - r) (r + 1 - r) = 2 ^ (m - r) - 1 := by
    rw [show r + 1 - r = 1 by omega]; exact hqb1
  have hqb0 : qBinom 2 (m - r - 1) (r - r) = 1 := by rw [Nat.sub_self, qBinom_zero_right]
  have hcard_min : Nat.card {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R = 2 ^ r} = 2 ^ (m - r) := by
    rw [← Nat.card_congr (rmRecoveryCosetEquivOrderEq hrm hord), Nat.card_eq_fintype_card,
      card_quotient_rmSmallestSubmodule, hord]
  have hpow_pos : 1 ≤ 2 ^ (m - r) := Nat.one_le_pow (m - r) 2 (by omega)
  have hcard_qb : Nat.card {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R = 2 ^ r} = qBinom 2 (m - r) 1 + 1 := by
    rw [hcard_min, hqb1]; omega
  have hcard_sum : Nat.card {R : Finset (Fin (2 ^ m)) //
      ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧ #R = 2 ^ r} = 2 ^ (m - r) := by
    refine (natCard_subtype_iff ?_).trans hcard_min; intro R
    exact ⟨fun ⟨hsum, hcard⟩ ↦ ⟨⟨isRecoverySet_of_sum_col_eq hsum, fun R' hss hR' ↦ by
        have hlt : #R' < #R := Finset.card_lt_card hss
        have hge := recoverySet_card_ge_two_pow_of_order_eq hrm hord hR'; omega⟩, hcard⟩,
      fun ⟨hmin, hcard⟩ ↦ ⟨hmin.sum_col_eq, hcard⟩⟩
  refine ⟨hqb1', hqb0, hcard_min, hcard_qb, hcard_sum,
    fun R₁ R₂ h1 hc1 h2 hc2 hne ↦
      disjoint_of_sum_col_eq_two_pow_order hrm h1.sum_col_eq hc1 h2.sum_col_eq hc2 hne,
    fun p ↦ ?_⟩
  let q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j :=
    Submodule.Quotient.mk (rmPointEquiv m p)
  refine ⟨rmRecoveryCoset r m j q, ⟨rmRecoveryCoset_isMinimalRecoverySet hrm hord q,
    by rw [card_rmRecoveryCoset, hord], mem_rmRecoveryCoset_iff.mpr rfl⟩, ?_⟩
  rintro R ⟨hR, hcR, hpR⟩
  obtain ⟨q', rfl, _⟩ := eq_rmRecoveryCoset_of_sum_col_eq_of_order_eq hrm hord hR.sum_col_eq hcR
  rw [(mem_rmRecoveryCoset_iff.mp hpR).symm]

/-- Repaired `restate:recovery_set` when `r + 1 ≤ m` and `rmObjectOrder r m j = r`. -/
theorem restate_recoverySet_eq_order_repaired {r m : ℕ} (hrm : r + 1 ≤ m) {j : Fin (rmDim r m)}
    (hord : rmObjectOrder r m j = r) :
    ((0 : Fin (2 ^ m)) ∈ rmSmallestRecoverySet r m j ∧
      #(rmSmallestRecoverySet r m j) = 2 ^ r ∧
      ∑ p ∈ rmSmallestRecoverySet r m j, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      IsMinimalRecoverySet (rmGenMatrix r m) j (rmSmallestRecoverySet r m j)) ∧
    (∀ R : Finset (Fin (2 ^ m)), IsRecoverySet (rmGenMatrix r m) j R → 2 ^ r ≤ #R) ∧
    Nat.card {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R = 2 ^ r} = 2 ^ (m - r) ∧
    (∀ R₁ R₂ : Finset (Fin (2 ^ m)),
      IsMinimalRecoverySet (rmGenMatrix r m) j R₁ → #R₁ = 2 ^ r →
      IsMinimalRecoverySet (rmGenMatrix r m) j R₂ → #R₂ = 2 ^ r →
      R₁ ≠ R₂ → Disjoint R₁ R₂) ∧
    Function.Bijective (fun q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j ↦
      (⟨rmRecoveryCoset r m j q, rmRecoveryCoset_isMinimalRecoverySet hrm hord q,
        by rw [card_rmRecoveryCoset, hord]⟩ :
        {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R = 2 ^ r})) :=
  let hprop := rmSmallestRecoverySet_properties r m j
  let hcnt := recoverySetCount_of_order_eq hrm hord
  ⟨⟨hprop.1, by rw [hprop.2.1, hord], hprop.2.2.1,
      rmSmallestRecoverySet_isMinimalRecoverySet hrm j⟩,
    fun _ hR ↦ recoverySet_card_ge_two_pow_of_order_eq hrm hord hR,
    hcnt.2.2.1, hcnt.2.2.2.2.2.1, (rmRecoveryCosetEquivOrderEq hrm hord).bijective⟩

/-- **Formalization Note 2 witness**: on $\mathrm{RM}(1, 2)$ at `j = ⟨2, _⟩` (`rmObjectOrder 1 2
j = 1 = r`),
there are `2` minimal recovery sets (`{0, 1}` and `{2, 3}`) of size `2`, whereas
`qBinom 2 (2 - 1) (1 + 1 - 1) = 1 ≠ 2`. -/
theorem erratum_thm_RecoverySetCount_rmOneTwo_ne :
    let j : Fin (rmDim 1 2) := ⟨2, by rw [rmDim_one_two]; omega⟩
    rmObjectOrder 1 2 j = 1 ∧
      Nat.card {R : Finset (Fin (2 ^ 2)) //
        IsMinimalRecoverySet (rmGenMatrix 1 2) j R ∧ #R = 2 ^ (1 + 1) - 2 ^ 1} = 2 ∧
      qBinom 2 (2 - 1) (1 + 1 - 1) = 1 ∧
      Nat.card {R : Finset (Fin (2 ^ 2)) //
        IsMinimalRecoverySet (rmGenMatrix 1 2) j R ∧ #R = 2 ^ (1 + 1) - 2 ^ 1} ≠
        qBinom 2 (2 - rmObjectOrder 1 2 j) (1 + 1 - rmObjectOrder 1 2 j) := by
  let j : Fin (rmDim 1 2) := ⟨2, by rw [rmDim_one_two]; omega⟩
  have hord : rmObjectOrder 1 2 j = 1 := by
    rw [rmObjectOrder_eq_iff (r := 1) (m := 2) (ℓ := 1) (by omega)]; decide
  have hj2 : j = 2 := Fin.ext (by simp [j, rmDim_one_two])
  let e : {R : Finset (Fin (2 ^ 2)) //
      IsMinimalRecoverySet (rmGenMatrix 1 2) j R ∧ #R = 2 ^ (1 + 1) - 2 ^ 1} ≃ Bool :=
    { toFun := fun R ↦ if R.1 = {0, 1} then true else false
      invFun := fun b ↦ if b then
          ⟨{0, 1}, by rw [hj2, rmOneTwo_isMinimalRecoverySet_iff]; exact Or.inr (Or.inr
            ⟨rfl, Or.inl rfl⟩), by decide⟩
        else
          ⟨{2, 3}, by rw [hj2, rmOneTwo_isMinimalRecoverySet_iff]; exact Or.inr (Or.inr
            ⟨rfl, Or.inr rfl⟩), by decide⟩
      left_inv := fun R ↦ by
        have hR : IsMinimalRecoverySet (rmGenMatrix 1 2) 2 R.1 := hj2 ▸ R.2.1
        rw [rmOneTwo_isMinimalRecoverySet_iff] at hR
        rcases hR with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h01 | h23⟩
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
        · ext p; simp [h01]
        · ext p; simp [h23, show ({2, 3} : Finset (Fin (2 ^ 2))) ≠ {0, 1} by decide]
      right_inv := fun b ↦ by
        cases b
        · change (if ({2, 3} : Finset (Fin (2 ^ 2))) = {0, 1} then true else false) = false; decide
        · change (if ({0, 1} : Finset (Fin (2 ^ 2))) = {0, 1} then true else false) = true; decide }
  have hcard : Nat.card {R : Finset (Fin (2 ^ 2)) //
      IsMinimalRecoverySet (rmGenMatrix 1 2) j R ∧ #R = 2 ^ (1 + 1) - 2 ^ 1} = 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hqb : qBinom 2 (2 - 1) (1 + 1 - 1) = 1 := by decide
  refine ⟨hord, hcard, hqb, ?_⟩; rw [hcard, hord, hqb]; decide

end RecoverySetCounting

/-! ### 2. Concrete $\mathrm{RM}(2, 4)$ enumeration (`ex:RM24`) -/

section ConcreteRMTwoFourExample

/-- The seven 0-based recovery sets of size `6` for $a_1$ (`j = 4`) in $\mathrm{RM}(2, 4)$ from
Example 3 of `RM-TIT.tex`. -/
def rmTwoFourExRecoverySet : Fin 7 → Finset (Fin (2 ^ 4))
  | 0 => {2, 3, 4, 5, 6, 7}
  | 1 => {2, 3, 8, 9, 10, 11}
  | 2 => {4, 5, 8, 9, 12, 13}
  | 3 => {4, 5, 10, 11, 14, 15}
  | 4 => {2, 3, 12, 13, 14, 15}
  | 5 => {6, 7, 8, 9, 14, 15}
  | 6 => {6, 7, 10, 11, 12, 13}

/-- Definitional formula for `Papers.arxiv_2501_13105.rmTwoFourExRecoverySet`. -/
theorem rmTwoFourExRecoverySet_def (t : Fin 7) :
    rmTwoFourExRecoverySet t = (match t with
      | 0 => {2, 3, 4, 5, 6, 7} | 1 => {2, 3, 8, 9, 10, 11} | 2 => {4, 5, 8, 9, 12, 13}
      | 3 => {4, 5, 10, 11, 14, 15} | 4 => {2, 3, 12, 13, 14, 15} | 5 => {6, 7, 8, 9, 14, 15}
      | 6 => {6, 7, 10, 11, 12, 13}) := by fin_cases t <;> rfl

/-- Evaluation of `Papers.arxiv_2501_13105.rmTwoFourExRecoverySet` via vector lookup. -/
@[simp, grind =] theorem rmTwoFourExRecoverySet_apply (t : Fin 7) :
    rmTwoFourExRecoverySet t =
      (![{2, 3, 4, 5, 6, 7}, {2, 3, 8, 9, 10, 11}, {4, 5, 8, 9, 12, 13},
          {4, 5, 10, 11, 14, 15}, {2, 3, 12, 13, 14, 15}, {6, 7, 8, 9, 14, 15},
          {6, 7, 10, 11, 12, 13}] : Fin 7 → Finset (Fin (2 ^ 4))) t := by fin_cases t <;> rfl

private def rmTwoFourTableRec : Fin 11 → Fin (2 ^ 4) → ZMod 2
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
  | 2 => ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1]
  | 3 => ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1]
  | 4 => ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
  | 5 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
  | 6 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1]
  | 7 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1]
  | 8 => ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
  | 9 => ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1]
  | 10 => ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]

private lemma rmTwoFourTableRec_entry (i : Fin 11) (p : Fin (2 ^ 4)) :
    (rmGenMatrix 2 4) (Fin.cast rmDim_two_four.symm i) p = rmTwoFourTableRec i p := by
  have h := congrFun (congrFun rmGenMatrix_two_four i) p
  rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply] at h; rw [h]; fin_cases i <;> rfl

private lemma rmGenMatrix_two_four_col_eq (i : Fin (rmDim 2 4)) (p : Fin (2 ^ 4)) :
    (rmGenMatrix 2 4).col p i = rmTwoFourTableRec (Fin.cast rmDim_two_four i) p := by
  have h := rmTwoFourTableRec_entry (Fin.cast rmDim_two_four i) p
  have hcast : Fin.cast rmDim_two_four.symm (Fin.cast rmDim_two_four i) = i := Fin.ext rfl
  rw [hcast] at h; rw [Matrix.col_apply]; exact h

/-- Complete formalization of Example 3 on $\mathrm{RM}(2, 4)$ for message symbol
$a_1$ (`j₄ := ⟨4, _⟩`). -/
theorem rmTwoFour_ex_RM24 :
    let j₄ : Fin (rmDim 2 4) := ⟨4, by rw [rmDim_two_four]; omega⟩
    rmObjectOrder 2 4 j₄ = 1 ∧ rmSmallestRecoverySet 2 4 j₄ = {0, 1} ∧
    Function.Injective rmTwoFourExRecoverySet ∧
    (∀ t : Fin 7,
      Disjoint (rmTwoFourExRecoverySet t) {0, 1} ∧ #(rmTwoFourExRecoverySet t) = 6 ∧
      ∑ p ∈ rmTwoFourExRecoverySet t, (rmGenMatrix 2 4).col p = Pi.single j₄ 1 ∧
      IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ (rmTwoFourExRecoverySet t) ∧
      flatIndicator (ZMod 2) ((rmTwoFourExRecoverySet t ∪
        ({0, 1} : Finset (Fin (2 ^ 4))) : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4))) ∈
          reindex (reedMullerCode (ZMod 2) 1 4) (rmPointEquiv 4) ∧
      hammingNorm (flatIndicator (ZMod 2) ((rmTwoFourExRecoverySet t ∪
        ({0, 1} : Finset (Fin (2 ^ 4))) : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4)))) = 8) ∧
    Nat.card {R : Finset (Fin (2 ^ 4)) //
      IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ R ∧ #R = 6} = 7 ∧
    qBinom 2 (4 - 1) (2 + 1 - 1) = 7 ∧
    (∀ R : Finset (Fin (2 ^ 4)),
      IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ R → #R = 6 →
        ∃ t : Fin 7, rmTwoFourExRecoverySet t = R) ∧
    ∀ p : Fin (2 ^ 4), p ∉ ({0, 1} : Finset (Fin (2 ^ 4))) →
      #(Finset.univ.filter fun t : Fin 7 ↦ p ∈ rmTwoFourExRecoverySet t) = 3 ∧
      qBinom 2 (4 - 1 - 1) (2 - 1) = 3 ∧
      Nat.card {R : Finset (Fin (2 ^ 4)) //
        IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ R ∧ #R = 6 ∧ p ∈ R} = 3 := by
  let j₄ : Fin (rmDim 2 4) := ⟨4, by rw [rmDim_two_four]; omega⟩
  have hord : rmObjectOrder 2 4 j₄ = 1 := rmObjectOrder_two_four_four
  have hS : rmSmallestRecoverySet 2 4 j₄ = {0, 1} := rmTwoFour_smallestRecoverySet_four.1
  have hinj : Function.Injective rmTwoFourExRecoverySet := fun a b hab ↦ by
    rw [rmTwoFourExRecoverySet_apply, rmTwoFourExRecoverySet_apply] at hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hsum_all : ∀ t : Fin 7,
      ∑ p ∈ rmTwoFourExRecoverySet t, (rmGenMatrix 2 4).col p = Pi.single j₄ 1 := fun t ↦ by
    ext i; rw [Finset.sum_apply, Pi.single_apply]; simp_rw [rmGenMatrix_two_four_col_eq]
    have hdec : ∀ (t' : Fin 7) (i' : Fin 11),
        ∑ p ∈ (![{2, 3, 4, 5, 6, 7}, {2, 3, 8, 9, 10, 11}, {4, 5, 8, 9, 12, 13},
            {4, 5, 10, 11, 14, 15}, {2, 3, 12, 13, 14, 15}, {6, 7, 8, 9, 14, 15},
            {6, 7, 10, 11, 12, 13}] : Fin 7 → Finset (Fin (2 ^ 4))) t',
          rmTwoFourTableRec i' p = if i' = 4 then 1 else 0 := by
      intro t' i'; fin_cases t' <;> fin_cases i' <;> decide
    rw [rmTwoFourExRecoverySet_apply t, hdec t (Fin.cast rmDim_two_four i)]
    by_cases hij : i = j₄
    · subst hij; have hcast4 : Fin.cast rmDim_two_four j₄ = 4 := Fin.ext rfl; simp [hcast4]
    · have hne4 : Fin.cast rmDim_two_four i ≠ 4 := fun h ↦ hij (Fin.ext (congrArg Fin.val h))
      simp [hij, hne4]
  have hprops : ∀ t : Fin 7,
      Disjoint (rmTwoFourExRecoverySet t) {0, 1} ∧ #(rmTwoFourExRecoverySet t) = 6 ∧
      ∑ p ∈ rmTwoFourExRecoverySet t, (rmGenMatrix 2 4).col p = Pi.single j₄ 1 ∧
      IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ (rmTwoFourExRecoverySet t) ∧
      flatIndicator (ZMod 2) ((rmTwoFourExRecoverySet t ∪
        ({0, 1} : Finset (Fin (2 ^ 4))) : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4))) ∈
          reindex (reedMullerCode (ZMod 2) 1 4) (rmPointEquiv 4) ∧
      hammingNorm (flatIndicator (ZMod 2) ((rmTwoFourExRecoverySet t ∪
        ({0, 1} : Finset (Fin (2 ^ 4))) : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4)))) = 8 := by
    intro t
    have hdisj : Disjoint (rmTwoFourExRecoverySet t) {0, 1} := by
      rw [rmTwoFourExRecoverySet_apply]; fin_cases t <;> decide
    have hcard6 : #(rmTwoFourExRecoverySet t) = 6 := by
      rw [rmTwoFourExRecoverySet_apply]; fin_cases t <;> decide
    have hneS : rmTwoFourExRecoverySet t ≠ rmSmallestRecoverySet 2 4 j₄ := by
      rw [hS, rmTwoFourExRecoverySet_apply]; fin_cases t <;> decide
    have hmin := isMinimalRecoverySet_of_sum_col_eq_of_ne_card (r := 2) (m := 4) (by omega)
      (hsum_all t) hneS (by rw [hcard6, hord]; decide)
    have heq_sum : ∑ p ∈ rmTwoFourExRecoverySet t, (rmGenMatrix 2 4).col p =
        ∑ p ∈ ({0, 1} : Finset (Fin (2 ^ 4))), (rmGenMatrix 2 4).col p := by
      rw [hsum_all t, ← hS, sum_col_rmSmallestRecoverySet]
    have hmem_reidx : flatIndicator (ZMod 2) ((rmTwoFourExRecoverySet t ∪
        ({0, 1} : Finset (Fin (2 ^ 4))) : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4))) ∈
        reindex (reedMullerCode (ZMod 2) 1 4) (rmPointEquiv 4) := by
      rw [flatIndicator_finset_mem_reindex_iff]
      simpa using union_mem_dual_of_sum_col_eq (r := 2) (m := 4) (by omega) hdisj heq_sum
    have hnorm8 : hammingNorm (flatIndicator (ZMod 2) ((rmTwoFourExRecoverySet t ∪
        ({0, 1} : Finset (Fin (2 ^ 4))) : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4)))) = 8 := by
      rw [hammingNorm_flatIndicator, Set.ncard_coe_finset,
        Finset.card_union_of_disjoint hdisj, hcard6]; decide
    exact ⟨hdisj, hcard6, hsum_all t, hmin, hmem_reidx, hnorm8⟩
  have hqb7 : qBinom 2 (4 - 1) (2 + 1 - 1) = 7 := by
    rw [show 4 - 1 = 3 by omega, show 2 + 1 - 1 = 2 by omega,
      qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)]
    exact qBinom_two_three_one
  have hcnt := recoverySetCount_of_order_lt (r := 2) (m := 4) (by omega) j₄ (by rw [hord]; omega)
  have hcard7 : Nat.card {R : Finset (Fin (2 ^ 4)) //
      IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ R ∧ #R = 6} = 7 := by
    have h1 := hcnt.1; rw [hord] at h1; simpa [hqb7] using h1
  let f : Fin 7 → {R : Finset (Fin (2 ^ 4)) //
      IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ R ∧ #R = 6} :=
    fun t ↦ ⟨rmTwoFourExRecoverySet t, (hprops t).2.2.2.1, (hprops t).2.1⟩
  have hf_bij : Function.Bijective f := by
    classical
    refine (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard7]
  have hqb3 : qBinom 2 (4 - 1 - 1) (2 - 1) = 3 := by decide
  refine ⟨hord, hS, hinj, hprops, hcard7, hqb7, fun R hR hcR ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hf_bij.2 ⟨R, hR, hcR⟩; exact ⟨t, congrArg Subtype.val ht⟩
  · have hfilt3 : #(Finset.univ.filter fun t : Fin 7 ↦ p ∈ rmTwoFourExRecoverySet t) = 3 := by
      have hall : ∀ p' : Fin (2 ^ 4), p' ∉ ({0, 1} : Finset (Fin (2 ^ 4))) →
          #(Finset.univ.filter fun t : Fin 7 ↦
            p' ∈ (![{2, 3, 4, 5, 6, 7}, {2, 3, 8, 9, 10, 11}, {4, 5, 8, 9, 12, 13},
              {4, 5, 10, 11, 14, 15}, {2, 3, 12, 13, 14, 15}, {6, 7, 8, 9, 14, 15},
              {6, 7, 10, 11, 12, 13}] : Fin 7 → Finset (Fin (2 ^ 4))) t) = 3 := by decide
      simpa [rmTwoFourExRecoverySet_apply] using hall p hp
    have hcard3 : Nat.card {R : Finset (Fin (2 ^ 4)) //
        IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ R ∧ #R = 6 ∧ p ∈ R} = 3 := by
      have h2 := hcnt.2.2 p (hS.symm ▸ hp); rw [hord] at h2; simpa [hqb3] using h2
    exact ⟨hfilt3, hqb3, hcard3⟩

end ConcreteRMTwoFourExample

/-! ### 3. Connection to coordinate-constrained dual codewords (`rm:Connection_Dual`) -/

section ConnectionToDual

private lemma eq_flatIndicator_filter_eq_one {ι : Type*} [Fintype ι] (c : ι → ZMod 2) :
    c = flatIndicator (ZMod 2)
      ((Finset.univ.filter fun p : ι ↦ c p = 1 : Finset ι) : Set ι) := by
  classical
  ext p
  rcases zmod_two_val_cases (c p) with h0 | h1
  · have hp : p ∉ (Finset.univ.filter fun q : ι ↦ c q = 1) := by simp [h0]
    rw [h0, flatIndicator_of_notMem (Finset.mem_coe.mpr.mt hp)]
  · have hp : p ∈ (Finset.univ.filter fun q : ι ↦ c q = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1⟩
    rw [h1, flatIndicator_of_mem (Finset.mem_coe.mpr hp)]

private lemma filter_eq_one_flatIndicator_finset {ι : Type*} [Fintype ι] (T : Finset ι) :
    (Finset.univ.filter fun p : ι ↦ flatIndicator (ZMod 2) (T : Set ι) p = 1) = T := by
  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, flatIndicator_eq_one_iff,
    Finset.mem_coe]

private lemma disjointRecoverySumEquivDual_forward {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {R : Finset (Fin (2 ^ m))}
    (hsum : ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1)
    (hdisj : Disjoint R (rmSmallestRecoverySet r m j)) :
    flatIndicator (ZMod 2)
      ((R ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) ∈
        reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) ∧
      ∀ p ∈ rmSmallestRecoverySet r m j,
        flatIndicator (ZMod 2)
          ((R ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) p = 1 :=
  ⟨(flatIndicator_finset_mem_reindex_iff _).mpr (union_mem_dual_of_sum_col_eq hrm hdisj
      (hsum.trans (sum_col_rmSmallestRecoverySet r m j).symm)),
   fun _ hp ↦ (flatIndicator_eq_one_iff).mpr (Finset.mem_coe.mpr (Finset.mem_union_right R hp))⟩

private lemma disjointRecoverySumEquivDual_backward {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {c : Fin (2 ^ m) → ZMod 2}
    (hc_mem : c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m))
    (hc_one : ∀ p ∈ rmSmallestRecoverySet r m j, c p = 1) :
    let supp := Finset.univ.filter fun p : Fin (2 ^ m) ↦ c p = 1
    let R := supp \ rmSmallestRecoverySet r m j
    ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j) ∧ rmSmallestRecoverySet r m j ⊆ supp := by
  set S := rmSmallestRecoverySet r m j
  set supp := Finset.univ.filter fun p : Fin (2 ^ m) ↦ c p = 1
  have hS_sub : S ⊆ supp := fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc_one p hp⟩
  have hc_comp : c ∘ (rmPointEquiv m).symm ∈ reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
    rw [mem_reindex] at hc_mem; rcases hc_mem with ⟨y, hy, hyc⟩
    rwa [show c ∘ (rmPointEquiv m).symm = y from funext fun v ↦ by
      rw [Function.comp_apply, ← hyc ((rmPointEquiv m).symm v), Equiv.apply_symm_apply]]
  have hmul := (rmGenMatrix_mulVec_eq_zero_iff_mem_dual hrm c).mpr hc_comp
  rw [eq_flatIndicator_filter_eq_one c, rmGenMatrix_mulVec_flatIndicator] at hmul
  have hsum_add : (∑ p ∈ supp \ S, (rmGenMatrix r m).col p) +
      ∑ p ∈ S, (rmGenMatrix r m).col p = 0 := by rw [Finset.sum_sdiff hS_sub, hmul]
  exact ⟨(zmod_two_eq_of_add_eq_zero hsum_add).trans (sum_col_rmSmallestRecoverySet r m j),
    disjoint_sdiff_self_left, hS_sub⟩

/-- Explicit bijection for `r + 1 ≤ m` between column-sum recovery sets `R` disjoint from
`rmSmallestRecoverySet r m j` and dual codewords equal to `1` on `rmSmallestRecoverySet r m j`. -/
noncomputable def disjointRecoverySumEquivDual {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j)} ≃
    {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) ∧
      ∀ p ∈ rmSmallestRecoverySet r m j, c p = 1} where
  toFun R := ⟨flatIndicator (ZMod 2) ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) :
    Set (Fin (2 ^ m))), disjointRecoverySumEquivDual_forward hrm R.2.1 R.2.2⟩
  invFun c := let hback := disjointRecoverySumEquivDual_backward hrm c.2.1 c.2.2
    ⟨(Finset.univ.filter fun p : Fin (2 ^ m) ↦ c.1 p = 1) \ rmSmallestRecoverySet r m j,
      hback.1, hback.2.1⟩
  left_inv R := by
    ext p; dsimp only
    rw [filter_eq_one_flatIndicator_finset, Finset.union_sdiff_cancel_right R.2.2]
  right_inv c := by
    ext p; dsimp only; have hback := disjointRecoverySumEquivDual_backward hrm c.2.1 c.2.2
    rw [Finset.sdiff_union_of_subset hback.2.2, ← eq_flatIndicator_filter_eq_one c.1]

/-- Definitional formula for `Papers.arxiv_2501_13105.disjointRecoverySumEquivDual`. -/
theorem disjointRecoverySumEquivDual_def {r m : ℕ} (hrm : r + 1 ≤ m) (j : Fin (rmDim r m))
    (R : {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j)}) :
    (disjointRecoverySumEquivDual hrm j R : Fin (2 ^ m) → ZMod 2) = flatIndicator (ZMod 2)
      ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) := (rfl)

/-- Evaluation of `Papers.arxiv_2501_13105.disjointRecoverySumEquivDual`. -/
@[simp, grind =] theorem disjointRecoverySumEquivDual_apply {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (R : {R : Finset (Fin (2 ^ m)) //
      ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j)}) :
    (disjointRecoverySumEquivDual hrm j R : Fin (2 ^ m) → ZMod 2) = flatIndicator (ZMod 2)
      ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) := (rfl)

/-- Inverse evaluation of `Papers.arxiv_2501_13105.disjointRecoverySumEquivDual`. -/
@[simp, grind =] theorem disjointRecoverySumEquivDual_symm_apply {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (c : {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) ∧
      ∀ p ∈ rmSmallestRecoverySet r m j, c p = 1}) :
    ((disjointRecoverySumEquivDual hrm j).symm c : Finset (Fin (2 ^ m))) =
      (Finset.univ.filter fun p : Fin (2 ^ m) ↦ c.1 p = 1) \
        rmSmallestRecoverySet r m j := (rfl)

private lemma mem_checkedBy_iff_mem_reindex_dual {r m : ℕ} (hrm : r + 1 ≤ m)
    (c : Fin (2 ^ m) → ZMod 2) :
    c ∈ (rmGenMatrix r m).checkedBy ↔
      c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) := by
  rw [mem_checkedBy_rmGenMatrix_iff_mem_dual hrm, mem_reindex]
  refine ⟨fun hc ↦ ⟨c ∘ (rmPointEquiv m).symm, hc, fun p ↦ by simp⟩, fun ⟨y, hy, hyc⟩ ↦ ?_⟩
  rwa [show c ∘ (rmPointEquiv m).symm = y from funext fun v ↦ by
    rw [Function.comp_apply, ← hyc ((rmPointEquiv m).symm v), Equiv.apply_symm_apply]]

/-- `(rmGenMatrix r m).checkedBy` form of
`Papers.arxiv_2501_13105.disjointRecoverySumEquivDual`. -/
noncomputable def disjointRecoverySumEquivCheckedBy {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j)} ≃
    {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ (rmGenMatrix r m).checkedBy ∧ ∀ p ∈ rmSmallestRecoverySet r m j, c p = 1} where
  toFun R := let c := disjointRecoverySumEquivDual hrm j R
    ⟨c.1, (mem_checkedBy_iff_mem_reindex_dual hrm c.1).mpr c.2.1, c.2.2⟩
  invFun c := (disjointRecoverySumEquivDual hrm j).symm
    ⟨c.1, (mem_checkedBy_iff_mem_reindex_dual hrm c.1).mp c.2.1, c.2.2⟩
  left_inv R := (disjointRecoverySumEquivDual hrm j).left_inv R
  right_inv c := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((disjointRecoverySumEquivDual hrm j).apply_symm_apply
      ⟨c.1, (mem_checkedBy_iff_mem_reindex_dual hrm c.1).mp c.2.1, c.2.2⟩)

/-- Definitional formula for `Papers.arxiv_2501_13105.disjointRecoverySumEquivCheckedBy`. -/
theorem disjointRecoverySumEquivCheckedBy_def {r m : ℕ} (hrm : r + 1 ≤ m) (j : Fin (rmDim r m))
    (R : {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j)}) :
    (disjointRecoverySumEquivCheckedBy hrm j R : Fin (2 ^ m) → ZMod 2) = flatIndicator (ZMod 2)
      ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) := (rfl)

/-- Evaluation of `Papers.arxiv_2501_13105.disjointRecoverySumEquivCheckedBy`. -/
@[simp, grind =] theorem disjointRecoverySumEquivCheckedBy_apply {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (R : {R : Finset (Fin (2 ^ m)) //
      ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j)}) :
    (disjointRecoverySumEquivCheckedBy hrm j R : Fin (2 ^ m) → ZMod 2) = flatIndicator (ZMod 2)
      ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) := (rfl)

/-- Inverse evaluation of `Papers.arxiv_2501_13105.disjointRecoverySumEquivCheckedBy`. -/
@[simp, grind =] theorem disjointRecoverySumEquivCheckedBy_symm_apply {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (c : {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ (rmGenMatrix r m).checkedBy ∧ ∀ p ∈ rmSmallestRecoverySet r m j, c p = 1}) :
    ((disjointRecoverySumEquivCheckedBy hrm j).symm c : Finset (Fin (2 ^ m))) =
      (Finset.univ.filter fun p : Fin (2 ^ m) ↦ c.1 p = 1) \
        rmSmallestRecoverySet r m j := (rfl)

/-- Map sending each minimal recovery set `R` disjoint from `rmSmallestRecoverySet r m j` to the
dual codeword `flatIndicator (ZMod 2) ((R ∪ rmSmallestRecoverySet r m j : Finset _) : Set _)`. -/
noncomputable def minimalDisjointRecoveryToDual {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (R : {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ Disjoint R (rmSmallestRecoverySet r m j)}) :
    {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) ∧
      ∀ p ∈ rmSmallestRecoverySet r m j, c p = 1} :=
  disjointRecoverySumEquivDual hrm j ⟨R.1, R.2.1.sum_col_eq, R.2.2⟩

/-- Definitional formula for `Papers.arxiv_2501_13105.minimalDisjointRecoveryToDual`. -/
theorem minimalDisjointRecoveryToDual_def {r m : ℕ} (hrm : r + 1 ≤ m) (j : Fin (rmDim r m)) :
    minimalDisjointRecoveryToDual hrm j = fun R ↦
      disjointRecoverySumEquivDual hrm j ⟨R.1, R.2.1.sum_col_eq, R.2.2⟩ := (rfl)

/-- Evaluation of `Papers.arxiv_2501_13105.minimalDisjointRecoveryToDual`. -/
@[simp, grind =] theorem minimalDisjointRecoveryToDual_apply {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (R : {R : Finset (Fin (2 ^ m)) //
      IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ Disjoint R (rmSmallestRecoverySet r m j)}) :
    (minimalDisjointRecoveryToDual hrm j R : Fin (2 ^ m) → ZMod 2) = flatIndicator (ZMod 2)
      ((R.1 ∪ rmSmallestRecoverySet r m j : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) := (rfl)

/-- `minimalDisjointRecoveryToDual hrm j` is injective. -/
theorem minimalDisjointRecoveryToDual_injective {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) : Function.Injective (minimalDisjointRecoveryToDual hrm j) := by
  intro R₁ R₂ h
  have h1 : (⟨R₁.1, R₁.2.1.sum_col_eq, R₁.2.2⟩ :
      {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
        Disjoint R (rmSmallestRecoverySet r m j)}) = ⟨R₂.1, R₂.2.1.sum_col_eq, R₂.2.2⟩ :=
    (disjointRecoverySumEquivDual hrm j).injective h
  exact Subtype.ext (congrArg
    (fun x : {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j)} ↦ x.1) h1)

/-- Strict injectivity witness on $\mathrm{RM}(1, 3)$ at `j = ⟨3, _⟩`: the all-ones dual codeword
maps to `{2, 3, 4, 5, 6, 7}`, which is non-minimal (containing `{2, 3}`), so
`minimalDisjointRecoveryToDual` is not surjective. -/
theorem rmOneThree_minimalDisjointRecovery_not_surjective :
    let j : Fin (rmDim 1 3) := ⟨3, by rw [show rmDim 1 3 = 4 by decide]; omega⟩
    rmSmallestRecoverySet 1 3 j = {0, 1} ∧
    (fun _ : Fin (2 ^ 3) ↦ (1 : ZMod 2)) ∈
      reindex (reedMullerCode (ZMod 2) ((3 - 1 - 1 : ℕ) : ℤ) 3) (rmPointEquiv 3) ∧
    (∀ p ∈ rmSmallestRecoverySet 1 3 j, (fun _ : Fin (2 ^ 3) ↦ (1 : ZMod 2)) p = 1) ∧
    ¬ IsMinimalRecoverySet (rmGenMatrix 1 3) j ({2, 3, 4, 5, 6, 7} : Finset (Fin (2 ^ 3))) ∧
    ¬ Function.Surjective (minimalDisjointRecoveryToDual (r := 1) (m := 3) (by omega) j) := by
  let j : Fin (rmDim 1 3) := ⟨3, by rw [show rmDim 1 3 = 4 by decide]; omega⟩
  have hj_last : j = ⟨rmOrderEnd 3 1 - 1, Nat.lt_of_lt_of_le
      (Nat.sub_lt (rmOrderEnd_pos 3 1) Nat.one_pos) (rmOrderEnd_le_rmDim (by omega : 1 ≤ 1))⟩ :=
    Fin.ext (by decide)
  have hS : rmSmallestRecoverySet 1 3 j = {0, 1} := by
    rw [hj_last, rmSmallestRecoverySet_last_of_le (by omega) (by omega)]; decide
  have hord : rmObjectOrder 1 3 j = 1 := by
    rw [hj_last]; exact rmObjectOrder_last_of_le (by omega) (by omega)
  have hall_mem : (fun _ : Fin (2 ^ 3) ↦ (1 : ZMod 2)) ∈
      reindex (reedMullerCode (ZMod 2) ((3 - 1 - 1 : ℕ) : ℤ) 3) (rmPointEquiv 3) := by
    rw [mem_reindex]
    refine ⟨flatIndicator (ZMod 2)
        ((⊤ : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2)), ?_,
      fun p ↦ by rw [AffineSubspace.top_coe, flatIndicator_univ, Pi.one_apply]⟩
    refine flatIndicator_mem_reedMullerCode_of_finrank_le (L := ⊤) ⟨0, Set.mem_univ _⟩ ?_
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]; norm_num
  let q₂ : (Fin 3 → ZMod 2) ⧸ rmSmallestSubmodule 1 3 j := Submodule.Quotient.mk (rmPointEquiv 3 2)
  have hcoset23 : rmRecoveryCoset 1 3 j q₂ = ({2, 3} : Finset (Fin (2 ^ 3))) := by
    ext p; rw [mem_rmRecoveryCoset_iff, Submodule.Quotient.eq, mem_rmSmallestSubmodule_iff]
    have hrow : (rmRowSubset 1 3 j).1 = {0} := by
      rw [hj_last, rmRowSubset_last_of_le (by omega) (by omega)]; decide
    rw [hrow]; simp_rw [Pi.sub_apply, sub_eq_zero, rmPointEquiv_apply]
    exact (by decide : ∀ p' : Fin 8, (∀ k : Fin 3, k ∉ ({0} : Finset (Fin 3)) →
      (((p'.1 / 2 ^ k.1) % 2 : ℕ) : ZMod 2) = (((2 / 2 ^ k.1) % 2 : ℕ) : ZMod 2)) ↔
        p' ∈ ({2, 3} : Finset (Fin 8))) p
  have hrec23 : IsRecoverySet (rmGenMatrix 1 3) j ({2, 3} : Finset (Fin (2 ^ 3))) := by
    rw [← hcoset23]
    exact (rmRecoveryCoset_isMinimalRecoverySet (r := 1) (m := 3) (by omega) hord q₂).isRecoverySet
  have hnot_min :
      ¬ IsMinimalRecoverySet (rmGenMatrix 1 3) j ({2, 3, 4, 5, 6, 7} : Finset (Fin (2 ^ 3))) :=
    fun hmin ↦ hmin.not_isRecoverySet_ssubset (by decide) hrec23
  refine ⟨hS, hall_mem, fun _ _ ↦ rfl, hnot_min, fun hsurj ↦ ?_⟩
  obtain ⟨R, hR⟩ := hsurj ⟨fun _ ↦ 1, hall_mem, fun _ _ ↦ rfl⟩
  have hR_val : R.1 ∪ {0, 1} = Finset.univ := by
    ext p; refine ⟨fun _ ↦ Finset.mem_univ p, fun _ ↦ ?_⟩
    have hp := congrFun (congrArg Subtype.val hR) p
    simp only [minimalDisjointRecoveryToDual_apply, flatIndicator_eq_one_iff, Finset.mem_coe,
      Finset.mem_union] at hp
    exact Finset.mem_union.mpr (hp.elim Or.inl fun h ↦ Or.inr (hS ▸ h))
  have hR_eq : R.1 = {2, 3, 4, 5, 6, 7} := by
    have heq := congrArg (· \ ({0, 1} : Finset (Fin (2 ^ 3)))) hR_val
    rw [Finset.union_sdiff_cancel_right (hS ▸ R.2.2)] at heq; rw [heq]; decide
  exact hnot_min (hR_eq ▸ R.2.1)

end ConnectionToDual

/-! ### 4. Constrained minimum-weight codewords (Corollary 1, Formalization Note 3) -/

section ConstrainedMinWeightCodewords

private def equiv_reindex_constrained (r m ℓ K : ℕ) :
    {c : (Fin m → ZMod 2) → ZMod 2 // c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧
      hammingNorm c = K ∧ ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c (rmPointEquiv m p) = 1} ≃
    {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) ∧
      hammingNorm c = K ∧ ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c p = 1} where
  toFun c := ⟨c.1 ∘ rmPointEquiv m, (mem_reindex).mpr ⟨c.1, c.2.1, fun _ ↦ rfl⟩,
    (Equiv.hammingNorm_comp (rmPointEquiv m) c.1).trans c.2.2.1, fun p hp ↦ c.2.2.2 p hp⟩
  invFun c := ⟨c.1 ∘ (rmPointEquiv m).symm, by
      have h := c.2.1; rw [mem_reindex] at h; rcases h with ⟨y, hy, hyc⟩
      rwa [show c.1 ∘ (rmPointEquiv m).symm = y from funext fun v ↦ by
        rw [Function.comp_apply, ← hyc ((rmPointEquiv m).symm v), Equiv.apply_symm_apply]],
    (Equiv.hammingNorm_comp (rmPointEquiv m).symm c.1).trans c.2.2.1,
    fun p hp ↦ by simp [c.2.2.2 p hp]⟩
  left_inv _ := by ext v; simp
  right_inv _ := by ext p; simp

/-- **Constrained minimum-weight dual codewords (`Corollary:constrained_minweight_CW`, dual part)**:
for `r + 1 ≤ m` and `ℓ ≤ r`, minimum-weight dual codewords equal to `1` on `{p | p.1 < 2 ^ ℓ}`
number `qBinom 2 (m - ℓ) (r + 1 - ℓ)`. -/
theorem natCard_minWeight_dualReedMullerCode_constrained {r m ℓ : ℕ} (hrm : r + 1 ≤ m)
    (hℓ : ℓ ≤ r) :
    Nat.card {c : (Fin m → ZMod 2) → ZMod 2 //
      c ∈ reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m ∧ hammingNorm c = 2 ^ (r + 1) ∧
      ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c (rmPointEquiv m p) = 1} =
        qBinom 2 (m - ℓ) (r + 1 - ℓ) ∧
    Nat.card {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) ∧
      hammingNorm c = 2 ^ (r + 1) ∧ ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c p = 1} =
        qBinom 2 (m - ℓ) (r + 1 - ℓ) := by
  have hℓm : ℓ ≤ m := hℓ.trans (Nat.le_of_succ_le hrm)
  let j_last : Fin (rmDim r m) := ⟨rmOrderEnd m ℓ - 1, Nat.lt_of_lt_of_le
    (Nat.sub_lt (rmOrderEnd_pos m ℓ) Nat.one_pos) (rmOrderEnd_le_rmDim hℓ)⟩
  have hord : rmObjectOrder r m j_last = ℓ := rmObjectOrder_last_of_le hℓ hℓm
  have hS := rmSmallestRecoverySet_last_of_le (r := r) (m := m) hℓ hℓm
  have hS_iff : ∀ p : Fin (2 ^ m), p ∈ rmSmallestRecoverySet r m j_last ↔ p.1 < 2 ^ ℓ :=
    fun p ↦ by rw [hS, Finset.mem_filter]; simp
  have hS_card : #(rmSmallestRecoverySet r m j_last) = 2 ^ ℓ := by
    rw [card_rmSmallestRecoverySet, hord]
  have hpow_le : 2 ^ ℓ ≤ 2 ^ (r + 1) :=
    Nat.pow_le_pow_right (by omega) (hℓ.trans (Nat.le_succ r))
  have hnorm_iff : ∀ R : {R : Finset (Fin (2 ^ m)) //
      ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j_last 1 ∧
      Disjoint R (rmSmallestRecoverySet r m j_last)},
      #R.1 = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j_last ↔
        hammingNorm (disjointRecoverySumEquivDual hrm j_last R).1 = 2 ^ (r + 1) := fun R ↦ by
    rw [disjointRecoverySumEquivDual_apply, hammingNorm_flatIndicator, Set.ncard_coe_finset,
      Finset.card_union_of_disjoint R.2.2, hS_card, hord]; omega
  let e1 : {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j_last 1 ∧
      R ≠ rmSmallestRecoverySet r m j_last ∧ #R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j_last} ≃
      {R : {R : Finset (Fin (2 ^ m)) // ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j_last 1 ∧
        Disjoint R (rmSmallestRecoverySet r m j_last)} //
        #R.1 = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j_last} :=
    { toFun := fun R ↦ ⟨⟨R.1, R.2.1, disjoint_rmSmallestRecoverySet_of_sum_col_eq_of_ne_card hrm
        R.2.1 R.2.2.1 R.2.2.2⟩, R.2.2.2⟩
      invFun := fun R ↦ ⟨R.1.1, R.1.2.1, fun heq ↦ by
        have h0 : (0 : Fin (2 ^ m)) ∈ R.1.1 := by
          rw [heq]; exact zero_mem_rmSmallestRecoverySet r m j_last
        exact Finset.disjoint_left.mp R.1.2.2 h0 (zero_mem_rmSmallestRecoverySet r m j_last), R.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 := Equiv.subtypeEquiv (disjointRecoverySumEquivDual hrm j_last)
    (p := fun R ↦ #R.1 = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j_last)
    (q := fun c ↦ hammingNorm c.1 = 2 ^ (r + 1)) hnorm_iff
  let e3 : {c : {c : Fin (2 ^ m) → ZMod 2 //
        c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) ∧
        ∀ p ∈ rmSmallestRecoverySet r m j_last, c p = 1} // hammingNorm c.1 = 2 ^ (r + 1)} ≃
      {c : Fin (2 ^ m) → ZMod 2 //
        c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) ∧
        hammingNorm c = 2 ^ (r + 1) ∧ ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c p = 1} :=
    { toFun := fun c ↦ ⟨c.1.1, c.1.2.1, c.2, fun p hp ↦ c.1.2.2 p ((hS_iff p).mpr hp)⟩
      invFun := fun c ↦ ⟨⟨c.1, c.2.1, fun p hp ↦ c.2.2.2 p ((hS_iff p).mp hp)⟩, c.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_reidx : Nat.card {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) ∧
      hammingNorm c = 2 ^ (r + 1) ∧ ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c p = 1} =
        qBinom 2 (m - ℓ) (r + 1 - ℓ) := by
    rw [← Nat.card_congr ((e1.trans e2).trans e3), (recoverySetCount_ne_smallest hrm j_last).2.1,
      hord]
  exact ⟨(Nat.card_congr (equiv_reindex_constrained (m - r - 1) m ℓ (2 ^ (r + 1)))).trans
    hcard_reidx, hcard_reidx⟩

private lemma minWeight_primal_forward_mem {r m ℓ : ℕ} (hrm : r ≤ m)
    (U : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hU_iff : ∀ v : Fin m → ZMod 2, v ∈ U ↔ ∃ p : Fin (2 ^ m), p.1 < 2 ^ ℓ ∧ rmPointEquiv m p = v)
    {c : (Fin m → ZMod 2) → ZMod 2}
    (hc_mem : c ∈ reedMullerCode (ZMod 2) (r : ℤ) m) (hc_wt : hammingNorm c = 2 ^ (m - r))
    (hc_one : ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c (rmPointEquiv m p) = 1) :
    let F := Submodule.span (ZMod 2) {v : Fin m → ZMod 2 | c v = 1}
    (F : Set (Fin m → ZMod 2)) = {v : Fin m → ZMod 2 | c v = 1} ∧
      U ≤ F ∧ Module.finrank (ZMod 2) F = m - r := by
  obtain ⟨L, _, hL_dim, hL_eq⟩ := (reedMullerCode_minWeight_iff_flat hrm c).mp ⟨hc_mem, hc_wt⟩
  have hL_coe : {v : Fin m → ZMod 2 | c v = 1} = (L : Set (Fin m → ZMod 2)) := by
    ext v; rw [Set.mem_ofPred_eq, hL_eq, flatIndicator_eq_one_iff]
  have h0L : (0 : Fin m → ZMod 2) ∈ (L : Set (Fin m → ZMod 2)) := by
    rw [← hL_coe, Set.mem_ofPred_eq, ← rmPointEquiv_zero m]; exact hc_one 0 (Nat.two_pow_pos ℓ)
  have hL_dir : (L.direction : Set (Fin m → ZMod 2)) = (L : Set (Fin m → ZMod 2)) := by
    ext v; rw [SetLike.mem_coe, ← AffineSubspace.vadd_mem_iff_mem_direction _ h0L,
      vadd_eq_add, add_zero, SetLike.mem_coe]
  have hspan_eq : Submodule.span (ZMod 2) {v : Fin m → ZMod 2 | c v = 1} = L.direction := by
    rw [hL_coe, ← hL_dir, Submodule.span_eq]
  refine ⟨by rw [hspan_eq, hL_dir, hL_coe], fun v hv ↦ ?_, by rw [hspan_eq, hL_dim]⟩
  rcases (hU_iff v).mp hv with ⟨p, hp, rfl⟩; exact Submodule.subset_span (hc_one p hp)

/-- **Repaired constrained minimum-weight primal codewords (`Corollary:constrained_minweight_CW`,
primal part)**: for `r ≤ m` and `ℓ ≤ m - r` (**not** `ℓ ≤ r`), minimum-weight primal codewords
equal to `1` on `{p | p.1 < 2 ^ ℓ}` number `qBinom 2 (m - ℓ) (m - r - ℓ)`. -/
theorem natCard_minWeight_reedMullerCode_constrained {r m ℓ : ℕ} (hrm : r ≤ m)
    (hℓ : ℓ ≤ m - r) :
    Nat.card {c : (Fin m → ZMod 2) → ZMod 2 //
      c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧ hammingNorm c = 2 ^ (m - r) ∧
      ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c (rmPointEquiv m p) = 1} =
        qBinom 2 (m - ℓ) (m - r - ℓ) ∧
    Nat.card {c : Fin (2 ^ m) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) ∧
      hammingNorm c = 2 ^ (m - r) ∧ ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c p = 1} =
        qBinom 2 (m - ℓ) (m - r - ℓ) := by
  have hℓm : ℓ ≤ m := hℓ.trans (Nat.sub_le m r)
  let S₀ : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ ℓ ≤ k.1
  let U : Submodule (ZMod 2) (Fin m → ZMod 2) := (coordZeroFlat S₀).direction
  have h0S₀ : (0 : Fin m → ZMod 2) ∈ coordZeroFlat S₀ := mem_coordZeroFlat_iff.mpr fun _ _ ↦ rfl
  have hU_coe : (U : Set (Fin m → ZMod 2)) = (coordZeroFlat S₀ : Set (Fin m → ZMod 2)) := by
    ext v; rw [SetLike.mem_coe, ← AffineSubspace.vadd_mem_iff_mem_direction _ h0S₀,
      vadd_eq_add, add_zero, SetLike.mem_coe]
  have hU_iff :
      ∀ v : Fin m → ZMod 2, v ∈ U ↔ ∃ p : Fin (2 ^ m), p.1 < 2 ^ ℓ ∧ rmPointEquiv m p = v := by
    intro v; rw [← SetLike.mem_coe, hU_coe, SetLike.mem_coe, mem_coordZeroFlat_iff]; constructor
    · intro hv; refine ⟨(rmPointEquiv m).symm v, ?_, (rmPointEquiv m).apply_symm_apply v⟩
      rw [rmPointEquiv_lt_two_pow_iff hℓm]; intro k hk; rw [Equiv.apply_symm_apply]
      exact hv k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    · rintro ⟨p, hp, rfl⟩ k hk
      exact (rmPointEquiv_lt_two_pow_iff hℓm p).mp hp k (Finset.mem_filter.mp hk).2
  have hS₀_card : #S₀ = m - ℓ := by
    have hcomp : Finset.univ \ S₀ = Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ := by
      ext k; simp only [S₀, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le]
    have hsplit := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) S₀
    rw [Finset.univ_inter, hcomp, card_filter_lt_fin hℓm, Finset.card_univ, Fintype.card_fin]
      at hsplit; omega
  have hU_dim : Module.finrank (ZMod 2) U = ℓ := by
    rw [show U = (coordZeroFlat S₀).direction from rfl, finrank_direction_coordZeroFlat, hS₀_card]
    omega
  let e : {c : (Fin m → ZMod 2) → ZMod 2 // c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧
      hammingNorm c = 2 ^ (m - r) ∧ ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c (rmPointEquiv m p) = 1} ≃
    {F : Submodule (ZMod 2) (Fin m → ZMod 2) // U ≤ F ∧ Module.finrank (ZMod 2) F = m - r} :=
    { toFun := fun c ↦
        have hm := minWeight_primal_forward_mem hrm U hU_iff c.2.1 c.2.2.1 c.2.2.2
        ⟨Submodule.span (ZMod 2) {v : Fin m → ZMod 2 | c.1 v = 1}, hm.2.1, hm.2.2⟩
      invFun := fun F ↦
        have hL_dim : Module.finrank (ZMod 2)
            (AffineSubspace.mk' (0 : Fin m → ZMod 2) F.1).direction = m - r := by
          rw [AffineSubspace.direction_mk', F.2.2]
        have hmw := (reedMullerCode_minWeight_iff_flat hrm
          (flatIndicator (ZMod 2) (F.1 : Set (Fin m → ZMod 2)))).mpr
          ⟨AffineSubspace.mk' 0 F.1, AffineSubspace.mk'_nonempty 0 F.1, hL_dim,
            by rw [coe_mk'_zero_submodule]⟩
        ⟨flatIndicator (ZMod 2) (F.1 : Set (Fin m → ZMod 2)), hmw.1, hmw.2, fun p hp ↦ by
          rw [flatIndicator_eq_one_iff, SetLike.mem_coe]
          exact F.2.1 ((hU_iff (rmPointEquiv m p)).mpr ⟨p, hp, rfl⟩)⟩
      left_inv := fun c ↦ by
        have hm := minWeight_primal_forward_mem hrm U hU_iff c.2.1 c.2.2.1 c.2.2.2
        ext v; change flatIndicator (ZMod 2) ((Submodule.span (ZMod 2)
          {w : Fin m → ZMod 2 | c.1 w = 1} : Submodule (ZMod 2) (Fin m → ZMod 2)) :
          Set (Fin m → ZMod 2)) v = c.1 v
        rw [hm.1]; rcases zmod_two_val_cases (c.1 v) with h0 | h1
        · rw [flatIndicator_of_notMem (by simp [h0]), h0]
        · rw [flatIndicator_of_mem h1, h1]
      right_inv := fun F ↦ by
        ext v; have hset : {w : Fin m → ZMod 2 |
            flatIndicator (ZMod 2) (F.1 : Set (Fin m → ZMod 2)) w = 1} =
            (F.1 : Set (Fin m → ZMod 2)) := by
          ext w; rw [Set.mem_ofPred_eq, flatIndicator_eq_one_iff, SetLike.mem_coe]
        change v ∈ Submodule.span (ZMod 2) {w : Fin m → ZMod 2 |
          flatIndicator (ZMod 2) (F.1 : Set (Fin m → ZMod 2)) w = 1} ↔ v ∈ F.1
        rw [hset, Submodule.span_eq] }
  have hcard_orig : Nat.card {c : (Fin m → ZMod 2) → ZMod 2 //
      c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧ hammingNorm c = 2 ^ (m - r) ∧
      ∀ p : Fin (2 ^ m), p.1 < 2 ^ ℓ → c (rmPointEquiv m p) = 1} =
        qBinom 2 (m - ℓ) (m - r - ℓ) := by
    rw [Nat.card_congr e, natCard_submodule_le_finrank_eq U (by rw [hU_dim]; omega), hU_dim]
  exact ⟨hcard_orig, (Nat.card_congr (equiv_reindex_constrained r m ℓ (2 ^ (m - r)))).symm.trans
    hcard_orig⟩

/-- Concrete $\mathrm{RM}(2, 4)$ counts for Corollary 1 (`35`, `7`, `1` for `ℓ = 0, 1, 2`). -/
theorem rmTwoFour_constrained_minweight_counts :
    Nat.card {c : (Fin 4 → ZMod 2) → ZMod 2 // c ∈ reedMullerCode (ZMod 2) (2 : ℤ) 4 ∧
      hammingNorm c = 2 ^ (4 - 2) ∧
      ∀ p : Fin (2 ^ 4), p.1 < 2 ^ 0 → c (rmPointEquiv 4 p) = 1} = 35 ∧
    Nat.card {c : (Fin 4 → ZMod 2) → ZMod 2 // c ∈ reedMullerCode (ZMod 2) (2 : ℤ) 4 ∧
      hammingNorm c = 2 ^ (4 - 2) ∧
      ∀ p : Fin (2 ^ 4), p.1 < 2 ^ 1 → c (rmPointEquiv 4 p) = 1} = 7 ∧
    Nat.card {c : (Fin 4 → ZMod 2) → ZMod 2 // c ∈ reedMullerCode (ZMod 2) (2 : ℤ) 4 ∧
      hammingNorm c = 2 ^ (4 - 2) ∧
      ∀ p : Fin (2 ^ 4), p.1 < 2 ^ 2 → c (rmPointEquiv 4 p) = 1} = 1 ∧
    Nat.card {c : Fin (2 ^ 4) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) (2 : ℤ) 4) (rmPointEquiv 4) ∧
      hammingNorm c = 2 ^ (4 - 2) ∧ ∀ p : Fin (2 ^ 4), p.1 < 2 ^ 0 → c p = 1} = 35 ∧
    Nat.card {c : Fin (2 ^ 4) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) (2 : ℤ) 4) (rmPointEquiv 4) ∧
      hammingNorm c = 2 ^ (4 - 2) ∧ ∀ p : Fin (2 ^ 4), p.1 < 2 ^ 1 → c p = 1} = 7 ∧
    Nat.card {c : Fin (2 ^ 4) → ZMod 2 //
      c ∈ reindex (reedMullerCode (ZMod 2) (2 : ℤ) 4) (rmPointEquiv 4) ∧
      hammingNorm c = 2 ^ (4 - 2) ∧ ∀ p : Fin (2 ^ 4), p.1 < 2 ^ 2 → c p = 1} = 1 := by
  have h0 := natCard_minWeight_reedMullerCode_constrained (r := 2) (m := 4) (ℓ := 0)
    (by omega) (by omega)
  have h1 := natCard_minWeight_reedMullerCode_constrained (r := 2) (m := 4) (ℓ := 1)
    (by omega) (by omega)
  have h2 := natCard_minWeight_reedMullerCode_constrained (r := 2) (m := 4) (ℓ := 2)
    (by omega) (by omega)
  have hq0 : qBinom 2 (4 - 0) (4 - 2 - 0) = 35 := by
    rw [Nat.sub_zero, Nat.sub_zero]; exact qBinom_two_four_two
  have hq1 : qBinom 2 (4 - 1) (4 - 2 - 1) = 7 := by
    rw [show 4 - 1 = 3 by omega, show 4 - 2 - 1 = 1 by omega]; exact qBinom_two_three_one
  have hq2 : qBinom 2 (4 - 2) (4 - 2 - 2) = 1 := by rw [Nat.sub_self, qBinom_zero_right]
  refine ⟨h0.1.trans hq0, h1.1.trans hq1, h2.1.trans hq2,
    h0.2.trans hq0, h1.2.trans hq1, h2.2.trans hq2⟩

/-- **Formalization Note 3 witness**: on $\mathrm{RM}(2, 3)$ ($r = 2, m = 3$), taking `ℓ = 2 ≤
r` violates
`ℓ ≤ m - r = 1`, giving `0 ≠ qBinom 2 (3 - 2) (3 - 2 - 2) = 1`. -/
theorem erratum_constrained_minweight_primal_rmTwoThree_ne :
    Nat.card {c : (Fin 3 → ZMod 2) → ZMod 2 // c ∈ reedMullerCode (ZMod 2) (2 : ℤ) 3 ∧
      hammingNorm c = 2 ^ (3 - 2) ∧ ∀ p : Fin (2 ^ 3), p.1 < 2 ^ 2 → c (rmPointEquiv 3 p) = 1} = 0 ∧
    qBinom 2 (3 - 2) (3 - 2 - 2) = 1 ∧
    Nat.card {c : (Fin 3 → ZMod 2) → ZMod 2 // c ∈ reedMullerCode (ZMod 2) (2 : ℤ) 3 ∧
      hammingNorm c = 2 ^ (3 - 2) ∧ ∀ p : Fin (2 ^ 3), p.1 < 2 ^ 2 → c (rmPointEquiv 3 p) = 1} ≠
      qBinom 2 (3 - 2) (3 - 2 - 2) := by
  have hemp : IsEmpty {c : (Fin 3 → ZMod 2) → ZMod 2 // c ∈ reedMullerCode (ZMod 2) (2 : ℤ) 3 ∧
      hammingNorm c = 2 ^ (3 - 2) ∧
      ∀ p : Fin (2 ^ 3), p.1 < 2 ^ 2 → c (rmPointEquiv 3 p) = 1} := by
    refine ⟨fun c ↦ ?_⟩
    let S4 : Finset (Fin 3 → ZMod 2) :=
      (Finset.univ.filter fun p : Fin (2 ^ 3) ↦ p.1 < 2 ^ 2).image (rmPointEquiv 3)
    have hsub : S4 ⊆ Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ c.1 x ≠ 0 := fun x hx ↦ by
      rw [Finset.mem_image] at hx; rcases hx with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, by rw [c.2.2.2 p hp.2]; exact one_ne_zero⟩
    have hS4_card : #S4 = 4 := by
      rw [Finset.card_image_of_injective _ (rmPointEquiv 3).injective]; decide
    have hge : 4 ≤ hammingNorm c.1 := by
      rw [hammingNorm, ← hS4_card]; exact Finset.card_le_card hsub
    have hwt : hammingNorm c.1 = 2 := c.2.2.1; omega
  have hcard0 : Nat.card {c : (Fin 3 → ZMod 2) → ZMod 2 //
      c ∈ reedMullerCode (ZMod 2) (2 : ℤ) 3 ∧ hammingNorm c = 2 ^ (3 - 2) ∧
      ∀ p : Fin (2 ^ 3), p.1 < 2 ^ 2 → c (rmPointEquiv 3 p) = 1} = 0 := Nat.card_of_isEmpty
  have hqb1 : qBinom 2 (3 - 2) (3 - 2 - 2) = 1 := by
    rw [show 3 - 2 - 2 = 0 by omega, qBinom_zero_right]
  refine ⟨hcard0, hqb1, ?_⟩; rw [hcard0, hqb1]; decide

end ConstrainedMinWeightCodewords

end Papers.arxiv_2501_13105
