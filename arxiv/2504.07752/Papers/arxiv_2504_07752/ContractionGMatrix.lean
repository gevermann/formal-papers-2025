module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.ContractionMutations
public import Papers.arxiv_2504_07752.GMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction and Deletion Formulas for $g$-Matrices

Formalization of Section 3.2 (`lem:g-contraction`) and extremal/coneighborly preservation helpers
from Streltsova–Wagner (`arXiv:2504.07752`), proved under standard Lean axioms.

## Main declarations

- `gMat_contractConfig_eq_zero_of_not_mem`, `gMat_contractConfig_eq_of_neg`,
  `gMat_contractConfig_eq_of_pos`: single-step contraction $g$-matrix across a single mutation.
- `sum_gMat_contractConfig`: contraction sum identity
  $\sum_i g_{j,k}(V/v_i \to W/w_i) = (r - j) g_{j,k}(V \to W) + (j + 1) g_{j+1,k}(V \to W)$
  (`lem:g-contraction` part 1, indexed at ambient rank $r + 1$).
- `sum_gMat_deleteConfig`: deletion sum identity
  $\sum_i g_{j,k}(V \setminus v_i \to W \setminus w_i) =
    (n - r - k) g_{j,k}(V \to W) + (k + 1) g_{j,k+1}(V \to W)$
  (`lem:g-contraction` part 2 via Gale duality, indexed at ambient size $n + 1$).
- `isExtremalSet_mono_card`, `isPointed_of_forall_card_eq_isExtremalSet`,
  `isExtremalSet_of_isNeighborly`: monotonicity of $j$-neighborliness and pointedness
  consequences on extremal subset predicates.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 3.2 (`lem:g-contraction`, L684–697): `sum_gMat_contractConfig`, `sum_gMat_deleteConfig`.
- Appendix A (`sec:proof-gjk-nbly`, L832): `isExtremalSet_mono_card`,
  `isPointed_of_forall_card_eq_isExtremalSet`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Single-Step Contraction $g$-Matrix Across a Mutation -/

section SingleStepContraction

private lemma sum_singleMutationEntry_mvPoly_fin {n r i l : ℕ} (hi : i ≤ r) (hl : l ≤ n - r) :
    ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      MvPolynomial.C (singleMutationEntry r (n - r) i l j.1 k.1) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 =
      (MvPolynomial.X (1 : Fin 2) ^ l - MvPolynomial.X (1 : Fin 2) ^ (n - r - l)) *
        ((MvPolynomial.X (0 : Fin 2) + 1) ^ (r - i) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ i -
         (MvPolynomial.X (0 : Fin 2) + 1) ^ i *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ (r - i)) := by
  let A : Fin (r + 1) → MvPolynomial (Fin 2) ℤ := fun j ↦
    (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
      (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1)
  let B : Fin (n - r + 1) → MvPolynomial (Fin 2) ℤ := fun k ↦ MvPolynomial.X (1 : Fin 2) ^ k.1
  let i₁ : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  let i₂ : Fin (r + 1) := ⟨r - i, Nat.lt_succ_of_le (Nat.sub_le r i)⟩
  let l₁ : Fin (n - r + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
  let l₂ : Fin (n - r + 1) := ⟨n - r - l, Nat.lt_succ_of_le (Nat.sub_le (n - r) l)⟩
  have hsumA : ∑ j : Fin (r + 1),
      MvPolynomial.C ((if j.1 = i then (1 : ℤ) else 0) - (if j.1 = r - i then 1 else 0)) *
        A j = A i₁ - A i₂ := by
    have hsplit : ∑ j : Fin (r + 1),
        MvPolynomial.C ((if j.1 = i then (1 : ℤ) else 0) - (if j.1 = r - i then 1 else 0)) *
          A j =
        (∑ j : Fin (r + 1), if j = i₁ then A j else 0) -
        (∑ j : Fin (r + 1), if j = i₂ then A j else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (j.1 = i) ↔ (j = i₁) := by simp [i₁, Fin.ext_iff]
      have h2 : (j.1 = r - i) ↔ (j = i₂) := by simp [i₂, Fin.ext_iff]
      simp only [h1, h2]
      split_ifs <;> simp
    rw [hsplit, Finset.sum_ite_eq' Finset.univ i₁, Finset.sum_ite_eq' Finset.univ i₂]
    simp
  have hsumB : ∑ k : Fin (n - r + 1),
      MvPolynomial.C ((if k.1 = l then (1 : ℤ) else 0) -
        (if k.1 = n - r - l then 1 else 0)) * B k = B l₁ - B l₂ := by
    have hsplit : ∑ k : Fin (n - r + 1),
        MvPolynomial.C ((if k.1 = l then (1 : ℤ) else 0) -
          (if k.1 = n - r - l then 1 else 0)) * B k =
        (∑ k : Fin (n - r + 1), if k = l₁ then B k else 0) -
        (∑ k : Fin (n - r + 1), if k = l₂ then B k else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : (k.1 = l) ↔ (k = l₁) := by simp [l₁, Fin.ext_iff]
      have h2 : (k.1 = n - r - l) ↔ (k = l₂) := by simp [l₂, Fin.ext_iff]
      simp only [h1, h2]
      split_ifs <;> simp
    rw [hsplit, Finset.sum_ite_eq' Finset.univ l₁, Finset.sum_ite_eq' Finset.univ l₂]
    simp
  have hprod : ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      MvPolynomial.C (singleMutationEntry r (n - r) i l j.1 k.1) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 =
      (∑ j : Fin (r + 1),
        MvPolynomial.C ((if j.1 = i then (1 : ℤ) else 0) - (if j.1 = r - i then 1 else 0)) *
          A j) *
      (∑ k : Fin (n - r + 1),
        MvPolynomial.C ((if k.1 = l then (1 : ℤ) else 0) -
          (if k.1 = n - r - l then 1 else 0)) * B k) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [singleMutationEntry_def, map_mul, A, B]
    ring
  rw [hprod, hsumA, hsumB]
  dsimp only [A, B, i₁, i₂, l₁, l₂]
  rw [Nat.sub_sub_self hi, add_comm (1 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X (0 : Fin 2))]
  ring

/-- For a single mutation `IsSingleMutation V W R hR` (`1 ≤ r ≤ n`) and `i ∉ R`, the contracted
configurations `contractConfig V i` and `contractConfig W i` have zero $g$-matrix. -/
theorem gMat_contractConfig_eq_zero_of_not_mem {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin (n + 1) → Fin (r + 1) → ℝ} {R : Finset (Fin (n + 1))}
    {hR : R.card = r + 1} {Y : Fin (n + 1) → SignType}
    (hsm : IsSingleMutation V W R hR) (hY : IsMutationCell V W R Y)
    {i : Fin (n + 1)} (hi : i ∉ R) :
    gMat (contractConfig V i) (contractConfig W i) = 0 := by
  have hsm' := (isSingleMutation_def V W R hR).mp hsm
  have hVi := inGeneralPosition_contractConfig hsm'.1 i
  have hWi := inGeneralPosition_contractConfig hsm'.2.1 i
  have hpoly := (fPoly_contractConfig_sub_of_isMutationOfType hr hrn hsm hY rfl rfl i).1 hi
  refine gMat_eq_of_fPoly_sub_eq_sum hr hrn hVi hWi 0 ?_
  rw [hpoly, sub_self]
  simp

/-- For a single mutation `IsSingleMutation V W R hR` (`1 ≤ r ≤ n`) witnessed by `Y`, if `i ∈ R`
and `Y i = -1`, then `g(V/v_i → W/w_i)` is the single-mutation matrix of type `(j - 1, k)`. -/
theorem gMat_contractConfig_eq_of_neg {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin (n + 1) → Fin (r + 1) → ℝ} {R : Finset (Fin (n + 1))}
    {hR : R.card = r + 1} {Y : Fin (n + 1) → SignType}
    (hsm : IsSingleMutation V W R hR) (hY : IsMutationCell V W R Y)
    (hj : j = (R.filter fun m ↦ Y m = -1).card)
    (hk : k = (Rᶜ.filter fun m ↦ Y m = -1).card)
    {i : Fin (n + 1)} (hi : i ∈ R) (hYi : Y i = -1) :
    gMat (contractConfig V i) (contractConfig W i) =
      Matrix.of fun a b ↦ singleMutationEntry r (n - r) (j - 1) k a.1 b.1 := by
  have hsm' := (isSingleMutation_def V W R hR).mp hsm
  have hVi := inGeneralPosition_contractConfig hsm'.1 i
  have hWi := inGeneralPosition_contractConfig hsm'.2.1 i
  have hpoly :=
    (fPoly_contractConfig_sub_of_isMutationOfType hr hrn hsm hY hj hk i).2.1 hi hYi
  have hj_le : j ≤ r + 1 := by
    rw [hj, ← hR]
    exact Finset.card_filter_le R _
  have hj_sub : j - 1 ≤ r := by omega
  have hk_le : k ≤ n - r := by
    have hc := Finset.card_filter_le Rᶜ (fun m ↦ Y m = -1)
    rw [Finset.card_compl, Fintype.card_fin, hR, ← hk] at hc
    omega
  refine gMat_eq_of_fPoly_sub_eq_sum hr hrn hVi hWi _ ?_
  rw [hpoly, ← sum_singleMutationEntry_mvPoly_fin hj_sub hk_le]
  simp

/-- For a single mutation `IsSingleMutation V W R hR` (`1 ≤ r ≤ n`) witnessed by `Y`, if `i ∈ R`
and `Y i = 1`, then `g(V/v_i → W/w_i)` is the single-mutation matrix of type `(j, k)`. -/
theorem gMat_contractConfig_eq_of_pos {n r j k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin (n + 1) → Fin (r + 1) → ℝ} {R : Finset (Fin (n + 1))}
    {hR : R.card = r + 1} {Y : Fin (n + 1) → SignType}
    (hsm : IsSingleMutation V W R hR) (hY : IsMutationCell V W R Y)
    (hj : j = (R.filter fun m ↦ Y m = -1).card)
    (hk : k = (Rᶜ.filter fun m ↦ Y m = -1).card)
    {i : Fin (n + 1)} (hi : i ∈ R) (hYi : Y i = 1) :
    gMat (contractConfig V i) (contractConfig W i) =
      Matrix.of fun a b ↦ singleMutationEntry r (n - r) j k a.1 b.1 := by
  have hsm' := (isSingleMutation_def V W R hR).mp hsm
  have hVi := inGeneralPosition_contractConfig hsm'.1 i
  have hWi := inGeneralPosition_contractConfig hsm'.2.1 i
  have hpoly :=
    (fPoly_contractConfig_sub_of_isMutationOfType hr hrn hsm hY hj hk i).2.2 hi hYi
  have hj_le : j ≤ r := by
    have hi_not : i ∉ R.filter (fun m ↦ Y m = -1) := by
      simp [Finset.mem_filter, hYi]
    have hsub : R.filter (fun m ↦ Y m = -1) ⊆ R.erase i := fun m hm ↦ by
      have hm' := Finset.mem_filter.mp hm
      exact Finset.mem_erase.mpr ⟨fun hmi ↦ hi_not (hmi ▸ hm), hm'.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi, hR, ← hj] at hc
    omega
  have hk_le : k ≤ n - r := by
    have hc := Finset.card_filter_le Rᶜ (fun m ↦ Y m = -1)
    rw [Finset.card_compl, Fintype.card_fin, hR, ← hk] at hc
    omega
  refine gMat_eq_of_fPoly_sub_eq_sum hr hrn hVi hWi _ ?_
  rw [hpoly, ← sum_singleMutationEntry_mvPoly_fin hj_le hk_le]
  simp

end SingleStepContraction

/-! ### 2. Contraction and Deletion Sums (`lem:g-contraction`) -/

section ContractionDeletionSums

private lemma sum_contraction_j_factor (r a j : ℕ) (ha : a ≤ r + 1) (hj : j ≤ r) :
    (a : ℤ) * ((if j = a - 1 then 1 else 0) - (if j = r - (a - 1) then 1 else 0)) +
    ((r + 1 - a : ℕ) : ℤ) * ((if j = a then 1 else 0) - (if j = r - a then 1 else 0)) =
    ((r + 1 : ℤ) - j) * ((if j = a then 1 else 0) - (if j = r + 1 - a then 1 else 0)) +
    ((j : ℤ) + 1) * ((if j + 1 = a then 1 else 0) - (if j + 1 = r + 1 - a then 1 else 0)) := by
  have h1 : (a : ℤ) * (if j = a - 1 then 1 else 0) =
      ((j : ℤ) + 1) * (if j + 1 = a then 1 else 0) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simp
    · have hiff : (j = a - 1) ↔ (j + 1 = a) := by omega
      simp only [hiff]
      split_ifs with heq
      · omega
      · simp
  have h2 : (a : ℤ) * (if j = r - (a - 1) then 1 else 0) =
      ((r + 1 : ℤ) - j) * (if j = r + 1 - a then 1 else 0) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · split_ifs <;> [omega; simp; omega; simp]
    · have hsub : r - (a - 1) = r + 1 - a := by omega
      rw [hsub]
      split_ifs with heq
      · omega
      · simp
  have h3 : ((r + 1 - a : ℕ) : ℤ) * (if j = a then 1 else 0) =
      ((r + 1 : ℤ) - j) * (if j = a then 1 else 0) := by
    split_ifs with heq
    · omega
    · simp
  have h4 : ((r + 1 - a : ℕ) : ℤ) * (if j = r - a then 1 else 0) =
      ((j : ℤ) + 1) * (if j + 1 = r + 1 - a then 1 else 0) := by
    rcases eq_or_lt_of_le ha with rfl | ha_lt
    · split_ifs <;> [omega; simp; omega; simp]
    · have hiff : (j = r - a) ↔ (j + 1 = r + 1 - a) := by omega
      simp only [hiff]
      split_ifs with heq
      · omega
      · simp
  linarith

private lemma sum_singleMutation_contractConfig {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin (n + 1) → Fin (r + 1) → ℝ} {R : Finset (Fin (n + 1))}
    {hR : R.card = r + 1} (hsm : IsSingleMutation V W R hR)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    ∑ i : Fin (n + 1),
      gMat (contractConfig V i) (contractConfig W i)
        (j.cast (by omega)) (k.cast (by omega)) =
      ((r + 1 : ℤ) - (j.1 : ℤ)) * gMatSingle hsm (j.castSucc) (k.cast (by omega)) +
      ((j.1 : ℤ) + 1) * gMatSingle hsm (j.succ) (k.cast (by omega)) := by
  obtain ⟨Y, hY⟩ := exists_isMutationCell (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ n + 1) hsm
  have hY' := (isMutationCell_def V W R Y).mp hY
  let a : ℕ := (R.filter fun m ↦ Y m = -1).card
  let b : ℕ := (Rᶜ.filter fun m ↦ Y m = -1).card
  let Rneg : Finset (Fin (n + 1)) := R.filter fun m ↦ Y m = -1
  let Rpos : Finset (Fin (n + 1)) := R.filter fun m ↦ Y m = 1
  have hdisj_R : Disjoint Rneg Rpos := Finset.disjoint_filter.mpr fun m _ h1 h2 ↦ by
    rw [h1] at h2; revert h2; decide
  have hunion_R : R = Rneg ∪ Rpos := by
    ext m
    simp only [Rneg, Rpos, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hmR
      have hm0 := hY'.1 m
      cases hYm : Y m
      · exact (hm0 hYm).elim
      · exact Or.inl ⟨hmR, rfl⟩
      · exact Or.inr ⟨hmR, rfl⟩
    · rintro (⟨hmR, _⟩ | ⟨hmR, _⟩) <;> exact hmR
  have hcard_pos : Rpos.card = r + 1 - a := by
    have h1 : R.card = Rneg.card + Rpos.card := by
      rw [hunion_R, Finset.card_union_of_disjoint hdisj_R]
    have ha_eq : Rneg.card = a := rfl
    omega
  have ha_le : a ≤ r + 1 := by
    rw [← hR]
    exact Finset.card_filter_le R _
  have hsplit_univ :
      (∑ i : Fin (n + 1),
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) =
      (∑ i ∈ R,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) +
      (∑ i ∈ Rᶜ,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) := by
    rw [← Finset.sum_add_sum_compl R]
  have hcompl_zero :
      (∑ i ∈ Rᶜ,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [gMat_contractConfig_eq_zero_of_not_mem hr hrn hsm hY (Finset.mem_compl.mp hi)]
    simp
  have hR_split :
      (∑ i ∈ R,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) =
      (∑ i ∈ Rneg,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) +
      (∑ i ∈ Rpos,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) := by
    conv_lhs => rw [hunion_R]
    exact Finset.sum_union hdisj_R
  have hneg_sum :
      (∑ i ∈ Rneg,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) =
      (a : ℤ) * singleMutationEntry r (n - r) (a - 1) b j.1 k.1 := by
    have hcongr : ∑ i ∈ Rneg,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega)) =
        ∑ _i ∈ Rneg, singleMutationEntry r (n - r) (a - 1) b j.1 k.1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hiR, hiY⟩ := Finset.mem_filter.mp hi
      rw [gMat_contractConfig_eq_of_neg hr hrn hsm hY rfl rfl hiR hiY]
      simp [a, b]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hpos_sum :
      (∑ i ∈ Rpos,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega))) =
      ((r + 1 - a : ℕ) : ℤ) * singleMutationEntry r (n - r) a b j.1 k.1 := by
    have hcongr : ∑ i ∈ Rpos,
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega)) =
        ∑ _i ∈ Rpos, singleMutationEntry r (n - r) a b j.1 k.1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hiR, hiY⟩ := Finset.mem_filter.mp hi
      rw [gMat_contractConfig_eq_of_pos hr hrn hsm hY rfl rfl hiR hiY]
      simp [a, b]
    rw [hcongr, Finset.sum_const, hcard_pos, nsmul_eq_mul]
  have hsingle := gMatSingle_eq_of_isMutationCell (by omega : 1 ≤ r + 1)
    (by omega : r + 1 ≤ n + 1) hsm hY
  rw [hsplit_univ, hcompl_zero, add_zero, hR_split, hneg_sum, hpos_sum, hsingle]
  have hsub_nr : n + 1 - (r + 1) = n - r := by omega
  simp only [Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, Fin.val_cast,
    singleMutationEntry_def, hsub_nr]
  have hj_le : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
  have hjf := sum_contraction_j_factor r a j.1 ha_le hj_le
  let B : ℤ := (if k.1 = b then 1 else 0) - (if k.1 = n - r - b then 1 else 0)
  have ha_eq : (R.filter fun m ↦ Y m = -1).card = a := rfl
  have hb_eq : (Rᶜ.filter fun m ↦ Y m = -1).card = b := rfl
  rw [ha_eq, hb_eq]
  calc (a : ℤ) * (((if j.1 = a - 1 then 1 else 0) - (if j.1 = r - (a - 1) then 1 else 0)) * B) +
        ((r + 1 - a : ℕ) : ℤ) * (((if j.1 = a then 1 else 0) -
          (if j.1 = r - a then 1 else 0)) * B)
      = ((a : ℤ) * ((if j.1 = a - 1 then 1 else 0) - (if j.1 = r - (a - 1) then 1 else 0)) +
          ((r + 1 - a : ℕ) : ℤ) * ((if j.1 = a then 1 else 0) -
            (if j.1 = r - a then 1 else 0))) * B := by ring
    _ = (((r + 1 : ℤ) - j.1) * ((if j.1 = a then 1 else 0) -
            (if j.1 = r + 1 - a then 1 else 0)) +
          ((j.1 : ℤ) + 1) * ((if j.1 + 1 = a then 1 else 0) -
            (if j.1 + 1 = r + 1 - a then 1 else 0))) * B := by rw [hjf]
    _ = ((r + 1 : ℤ) - (j.1 : ℤ)) * (((if j.1 = a then 1 else 0) -
            (if j.1 = r + 1 - a then 1 else 0)) * B) +
          ((j.1 : ℤ) + 1) * (((if j.1 + 1 = a then 1 else 0) -
            (if j.1 + 1 = r + 1 - a then 1 else 0)) * B) := by ring

private lemma sum_gMatChain_contractConfig {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin (n + 1) → Fin (r + 1) → ℝ} (C : MutationChain V W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    ∑ i : Fin (n + 1),
      gMat (contractConfig V i) (contractConfig W i)
        (j.cast (by omega)) (k.cast (by omega)) =
      ((r + 1 : ℤ) - (j.1 : ℤ)) * gMatChain C (j.castSucc) (k.cast (by omega)) +
      ((j.1 : ℤ) + 1) * gMatChain C (j.succ) (k.cast (by omega)) := by
  induction C with
  | refl V _ =>
    simp [gMat_self]
  | @step V U W R hR hmut rest ih =>
    have hsm' := (isSingleMutation_def V U R hR).mp hmut
    have hW := rest.inGeneralPosition_right
    have hadd : ∀ i : Fin (n + 1),
        gMat (contractConfig V i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega)) =
        gMat (contractConfig V i) (contractConfig U i)
          (j.cast (by omega)) (k.cast (by omega)) +
        gMat (contractConfig U i) (contractConfig W i)
          (j.cast (by omega)) (k.cast (by omega)) := fun i ↦ by
      rw [← gMat_add hr hrn (inGeneralPosition_contractConfig hsm'.1 i)
        (inGeneralPosition_contractConfig hsm'.2.1 i) (inGeneralPosition_contractConfig hW i)]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hadd i, Finset.sum_add_distrib,
      sum_singleMutation_contractConfig hr hrn hmut j k, ih]
    simp only [gMatChain_step, Matrix.add_apply]
    ring

/-- Contraction sum identity for $g$-matrices (`lem:g-contraction` part 1, indexed at ambient
rank `r + 1`):
`∑ i, g_{j,k}(V/v_i → W/w_i) = (r + 1 - j) * g_{j,k}(V → W) + (j + 1) * g_{j+1,k}(V → W)`. -/
theorem sum_gMat_contractConfig {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin (n + 1) → Fin (r + 1) → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    ∑ i : Fin (n + 1),
      gMat (contractConfig V i) (contractConfig W i)
        (j.cast (by omega)) (k.cast (by omega)) =
      ((r + 1 : ℤ) - (j.1 : ℤ)) * gMat V W (j.castSucc) (k.cast (by omega)) +
      ((j.1 : ℤ) + 1) * gMat V W (j.succ) (k.cast (by omega)) := by
  obtain ⟨C⟩ := exists_mutationChain (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ n + 1) hV hW
  rw [gMat_eq_gMatChain (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ n + 1) C]
  exact sum_gMatChain_contractConfig hr hrn C j k

/-- Deletion sum identity for $g$-matrices (`lem:g-contraction` part 2 via Gale duality, indexed at
ambient size `n + 1`):
`∑ i, g_{j,k}(V \ v_i → W \ w_i) = (n + 1 - r - k) * g_{j,k}(V → W) + (k + 1) * g_{j,k+1}(V → W)`.
-/
theorem sum_gMat_deleteConfig {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin (n + 1) → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    ∑ i : Fin (n + 1),
      gMat (deleteConfig V i) (deleteConfig W i)
        j (k.cast (by omega)) =
      ((n + 1 - r - k.1 : ℕ) : ℤ) * gMat V W j ((k.castSucc).cast (by omega)) +
      ((k.1 : ℤ) + 1) * gMat V W j ((k.succ).cast (by omega)) := by
  by_cases hnr : r = n
  · subst hnr
    have hk0 : k.1 = 0 := by omega
    have hrevL : Fin.rev (k.cast (by omega) : Fin (r - r + 1)) = k.cast (by omega) := by
      ext; simp; omega
    have hLHS : ∑ i : Fin (r + 1),
        gMat (deleteConfig V i) (deleteConfig W i) j (k.cast (by omega)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hneg := gMat_rev_right (V := deleteConfig V i) (W := deleteConfig W i) j
        (k.cast (by omega) : Fin (r - r + 1))
      rw [hrevL] at hneg
      omega
    have hrevR : Fin.rev ((k.castSucc).cast (by omega) : Fin ((r + 1) - r + 1)) =
        (k.succ).cast (by omega) := by
      ext; simp; omega
    have hRneg := gMat_rev_right (V := V) (W := W) j
      ((k.castSucc).cast (by omega) : Fin ((r + 1) - r + 1))
    rw [hrevR] at hRneg
    have hcoef1 : ((r + 1 - r - k.1 : ℕ) : ℤ) = 1 := by omega
    have hcoef2 : (k.1 : ℤ) + 1 = 1 := by omega
    rw [hLHS, hRneg, hcoef1, hcoef2]
    ring
  · have hrn' : r + 1 ≤ n := by omega
    let m : ℕ := n - r
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := Nat.sub_le n r
    have hm : r + (m + 1) = n + 1 := by omega
    obtain ⟨BV, hBV⟩ := OrientedMatroid.exists_isGaleTransform hm (configMatrix V)
      (rank_configMatrix (by omega : r ≤ n + 1) hV)
    obtain ⟨BW, hBW⟩ := OrientedMatroid.exists_isGaleTransform hm (configMatrix W)
      (rank_configMatrix (by omega : r ≤ n + 1) hW)
    let Vstar : Fin (n + 1) → Fin (m + 1) → ℝ := fun i a ↦ BV a i
    let Wstar : Fin (n + 1) → Fin (m + 1) → ℝ := fun i a ↦ BW a i
    have hGV : IsGaleDualConfig V Vstar := by
      rw [isGaleDualConfig_def]
      have hBeq : configMatrix Vstar = BV := by ext a i; simp [configMatrix_apply, Vstar]
      refine ⟨hm, ?_⟩
      rwa [hBeq]
    have hGW : IsGaleDualConfig W Wstar := by
      rw [isGaleDualConfig_def]
      have hBeq : configMatrix Wstar = BW := by ext a i; simp [configMatrix_apply, Wstar]
      refine ⟨hm, ?_⟩
      rwa [hBeq]
    have hVstar : TauCeti.InGeneralPosition Vstar := hGV.inGeneralPosition_right hm hV
    have hWstar : TauCeti.InGeneralPosition Wstar := hGW.inGeneralPosition_right hm hW
    let k' : Fin (m + 1) := k.cast (by omega)
    let j' : Fin (n - m + 1) := j.cast (by omega)
    have hdual_terms :
        (∑ i : Fin (n + 1),
          gMat (deleteConfig V i) (deleteConfig W i) j (k.cast (by omega))) =
        - ∑ i : Fin (n + 1),
          gMat (contractConfig Vstar i) (contractConfig Wstar i)
            (k'.cast (by omega)) (j'.cast (by omega)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hGVi := isGaleDualConfig_delete_contract hm hV hGV i
      have hGWi := isGaleDualConfig_delete_contract hm hW hGW i
      have hgd := gMat_galeDual hr (by omega : r + m = n)
        (inGeneralPosition_deleteConfig hV i) (inGeneralPosition_deleteConfig hW i)
        hGVi hGWi j (k.cast (by omega))
      have hk_eq : ((k.cast (by omega) : Fin (n - r + 1)).cast (by omega) : Fin (m + 1)) =
          k'.cast (by omega) := Fin.ext rfl
      have hj_eq : (j.cast (by omega) : Fin (n - m + 1)) = j'.cast (by omega) := Fin.ext rfl
      rw [hk_eq, hj_eq] at hgd
      exact hgd
    have hcontract := sum_gMat_contractConfig hm1 hmn hVstar hWstar k' j'
    have hgd1 := gMat_galeDual hr hm hV hW hGV hGW j ((k.castSucc).cast (by omega))
    have hgd2 := gMat_galeDual hr hm hV hW hGV hGW j ((k.succ).cast (by omega))
    have hcast1 : (((k.castSucc).cast (by omega) : Fin ((n + 1) - r + 1)).cast (by omega) :
        Fin (m + 1 + 1)) = k'.castSucc := by
      ext; simp [k']
    have hcast2 : (((k.succ).cast (by omega) : Fin ((n + 1) - r + 1)).cast (by omega) :
        Fin (m + 1 + 1)) = k'.succ := by
      ext; simp [k']
    have hjcast1 : (j.cast (by omega) : Fin ((n + 1) - (m + 1) + 1)) =
        j'.cast (by omega) := Fin.ext rfl
    rw [hcast1, hjcast1] at hgd1
    rw [hcast2, hjcast1] at hgd2
    have hk'_val : (k'.1 : ℤ) = (k.1 : ℤ) := rfl
    have hm_sub : ((m + 1 : ℤ) - (k'.1 : ℤ)) = ((n + 1 - r - k.1 : ℕ) : ℤ) := by
      have hk_le : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
      omega
    rw [hdual_terms, hcontract, hm_sub, hk'_val, hgd1, hgd2]
    ring

end ContractionDeletionSums

/-! ### 3. Extremal Subset Monotonicity and Neighborly Consequences -/

section NeighborlyConeighborlyPreservation

/-- Monotonicity of extremal subset property across cardinalities (`j' ≤ j ≤ n`) for
configurations in general position (`r ≤ n`). -/
theorem isExtremalSet_mono_card {n r j j' : ℕ} (hrn : r ≤ n) {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V)
    (h : ∀ W : Finset (Fin n), W.card = j → IsExtremalSet V W)
    (hjn : j ≤ n) (hj' : j' ≤ j) :
    ∀ W' : Finset (Fin n), W'.card = j' → IsExtremalSet V W' := by
  rcases eq_or_lt_of_le hjn with rfl | hj_lt
  · rcases Nat.eq_zero_or_pos j with rfl | hn_pos
    · have hj'0 : j' = 0 := by omega
      subst hj'0; exact h
    · exfalso
      have huniv : IsExtremalSet V Finset.univ := h Finset.univ (Finset.card_fin j)
      rw [isExtremalSet_def, mem_dissectionPatterns_iff] at huniv
      obtain ⟨u, hu0, hu⟩ := huniv
      have hdot : ∀ i : Fin j, u ⬝ᵥ V i = 0 := fun i ↦
        sign_eq_zero_iff.mp (by simpa using (hu i).symm)
      exact hu0 (eq_zero_of_forall_dotProduct_eq_zero hrn hV hdot)
  · intro W' hW'
    have hW'_ne : W' ≠ Finset.univ := by
      intro huniv
      have hc : W'.card = n := by rw [huniv, Finset.card_fin]
      omega
    have hcompl : j - j' ≤ (Finset.univ \ W').card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W'), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcompl
    have hdisj : Disjoint W' T :=
      Finset.disjoint_left.mpr fun x hxW' hxT ↦ (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxW'
    let W : Finset (Fin n) := W' ∪ T
    have hW_card : W.card = j := by
      rw [Finset.card_union_of_disjoint hdisj, hW', hT_card]
      omega
    have hW_ne : W ≠ Finset.univ := by
      intro huniv
      have hc : W.card = n := by rw [huniv, Finset.card_fin]
      omega
    have hextW : IsExtremalSet V W := h W hW_card
    rw [isExtremalSet_iff_no_dependency hrn hV hW_ne] at hextW
    rw [isExtremalSet_iff_no_dependency hrn hV hW'_ne]
    rintro ⟨F, hF, hFsub⟩
    exact hextW ⟨F, hF, fun i hi ↦ Finset.mem_union_left T (hFsub i hi)⟩

/-- If every `j`-element subset (`j ≤ n`, `1 ≤ n`, `r ≤ n`) of a general-position configuration
`V` is extremal, then `V` is pointed. -/
theorem isPointed_of_forall_card_eq_isExtremalSet {n r j : ℕ} (hrn : r ≤ n) (hn : 1 ≤ n)
    {V : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (h : ∀ W : Finset (Fin n), W.card = j → IsExtremalSet V W) (hjn : j ≤ n) :
    IsPointed V :=
  (isPointed_iff_isExtremalSet_empty hn).mpr
    (isExtremalSet_mono_card hrn hV h hjn (Nat.zero_le j) ∅ Finset.card_empty)

/-- Every subset `W` of size `≤ (r - 1) / 2` in a neighborly configuration (`1 ≤ r ≤ n`) in
general position is extremal. -/
theorem isExtremalSet_of_isNeighborly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hVn : IsNeighborly V) {W : Finset (Fin n)} (hW : W.card ≤ (r - 1) / 2) :
    IsExtremalSet V W := by
  classical
  have hW_ne : W ≠ Finset.univ := by
    intro huniv
    have hc : W.card = n := by rw [huniv, Finset.card_fin]
    omega
  rw [isExtremalSet_iff_no_dependency hrn hV hW_ne]
  rintro ⟨F, hF, hFsub⟩
  have hneg_le : negCount F ≤ (r - 1) / 2 := by
    have hsubW : (Finset.univ.filter fun i ↦ F i = -1) ⊆ W := fun i hi ↦
      hFsub i (Finset.mem_filter.mp hi).2
    rw [negCount_def]
    exact (Finset.card_le_card hsubW).trans hW
  have hz := (isNeighborly_iff_fStarCount_eq_zero hr hrn hV).mp hVn
    (posCount F + negCount F) (negCount F) hneg_le
  rw [fStarCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  exact hz ((mem_dependencyFinset_iff V F).mpr hF) ⟨rfl, rfl⟩

end NeighborlyConeighborlyPreservation

end Papers.arxiv_2504_07752
