module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Bounds, Ellis Edinkrah, "Commuting
   maps on the Heisenberg algebra", arXiv:2511.16638, https://arxiv.org/abs/2511.16638v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16638.Defs

/-!
# Hollow Skew-Persymmetric Examples of Commuting Maps on the Heisenberg Algebra

Formalization in Lean with standard axioms of Examples 2.3 and 2.4
from Section 2 of Jordan Bounds and Ellis Edinkrah, *Commuting maps on the Heisenberg algebra*
(`arXiv:2511.16638`), built on canonical carriers from `PaperLib` and `TauCeti`, together with
explicit entrywise product formulas, distinctness from Example 2.3, and a counterexample over `ℚ`
showing that `X ↦ [X^\tau, B]` fails to commute on all of `Matrix.strictlyUpperSubring 4 ℚ`.

## Main declarations

- **Example 2.3**: `example23B`, `example23B_def`,
  `example23B_mem_hollowSkewPersym`, `example23_antiTranspose_mul_B_apply`,
  `example23_B_mul_antiTranspose_apply`, `example23Map`, `coe_example23Map_apply`,
  `isCommutingMap_example23Map`, `exists_strictUpper_four_rat_example23_not_commuting`
- **Example 2.4**: `example24C`, `example24C_def`,
  `example24C_mem_hollowSkewPersym`, `example24_C_mul_antiTranspose_apply`,
  `example24_C_antiTranspose_commute`, `example24Map`, `coe_example24Map_apply`,
  `isCommutingMap_example24Map`, `example23B_ne_neg_example24C`

## Source correspondence

- `heisenberg3.tex`:
  - Example 2.3 (`\label{new}`, lines 124–138) — `example23B`, `example23B_mem_hollowSkewPersym`,
    `example23_antiTranspose_mul_B_apply`, `example23_B_mul_antiTranspose_apply`, `example23Map`,
    `coe_example23Map_apply`, `isCommutingMap_example23Map`
  - Example 2.4 (`\label{newer}`, lines 142–171) — `example24C`, `example24C_mem_hollowSkewPersym`,
    `example24_C_mul_antiTranspose_apply`, `example24_C_antiTranspose_commute`, `example24Map`,
    `coe_example24Map_apply`, `isCommutingMap_example24Map`, `example23B_ne_neg_example24C`

## Formalization notes

- **Example 2.3 (`\label{new}`, line 125)**: The source writes $h : N_n \to N_n$ by
  $h(X) = [X^\tau, B]$, whereas the calculations in lines 128–137 are carried out for
  $X \in \mathcal{H}_n(F)$; on `Matrix.strictlyUpperSubring 4 ℚ` ($\mathcal{N}_4(\mathbb{Q})$),
  $X \mapsto [X^\tau, B]$ is not a commuting map
  (`exists_strictUpper_four_rat_example23_not_commuting`).
-/

public section

namespace Papers.arxiv_2511_16638

open PaperLib

private theorem sum_rev_heisenbergInteriorFinset {n : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin n → M) :
    (∑ k ∈ Matrix.heisenbergInteriorFinset n, g k) =
      ∑ k ∈ Matrix.heisenbergInteriorFinset n, g (Fin.rev k) :=
  Finset.sum_bij (fun k _ ↦ Fin.rev k)
    (fun _ hk ↦ Matrix.rev_mem_heisenbergInteriorFinset_iff.mpr hk)
    (fun _ _ _ _ hab ↦ Fin.rev_injective hab)
    (fun k hk ↦ ⟨Fin.rev k, Matrix.rev_mem_heisenbergInteriorFinset_iff.mpr hk, Fin.rev_rev k⟩)
    (fun k _ ↦ by rw [Fin.rev_rev])

private theorem sum_filter_rev_heisenbergInteriorFinset {n : ℕ} {M : Type*} [AddCommMonoid M]
    (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ k ∈ Matrix.heisenbergInteriorFinset n, p k ↔ q (Fin.rev k)) (g : Fin n → M) :
    (∑ k ∈ Matrix.heisenbergInteriorFinset n with p k, g k) =
      ∑ k ∈ Matrix.heisenbergInteriorFinset n with q k, g (Fin.rev k) :=
  Finset.sum_bij (fun k _ ↦ Fin.rev k)
    (fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Matrix.rev_mem_heisenbergInteriorFinset_iff.mpr hk'.1,
        (hpq k hk'.1).mp hk'.2⟩)
    (fun _ _ _ _ hab ↦ Fin.rev_injective hab)
    (fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      have hrev := Matrix.rev_mem_heisenbergInteriorFinset_iff.mpr hk'.1
      exact ⟨Fin.rev k, Finset.mem_filter.mpr
        ⟨hrev, (hpq (Fin.rev k) hrev).mpr (by simpa using hk'.2)⟩, Fin.rev_rev k⟩)
    (fun k _ ↦ by rw [Fin.rev_rev])

section Example23

/-- The hollow skew-persymmetric matrix `B ∈ 𝒫_n(F)` from Example 2.3 (`\label{new}`, `3 ≤ n`). -/
def example23B (n : ℕ) (F : Type*) [CommRing F] : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n then 0
    else if i.1 = 1 ∧ j.1 + 2 < n then 1
    else if j.1 = 1 ∧ i.1 + 2 < n then 1
    else if i.1 + 2 = n ∧ 1 < j.1 then -1
    else if j.1 + 2 = n ∧ 1 < i.1 then -1
    else 0

theorem example23B_def (n : ℕ) (F : Type*) [CommRing F] :
    example23B n F =
      Matrix.of fun i j ↦
        if i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n then 0
        else if i.1 = 1 ∧ j.1 + 2 < n then 1
        else if j.1 = 1 ∧ i.1 + 2 < n then 1
        else if i.1 + 2 = n ∧ 1 < j.1 then -1
        else if j.1 + 2 = n ∧ 1 < i.1 then -1
        else 0 := by
  unfold example23B; rfl

/-- `example23B n F` belongs to `hollowSkewPersymSubmodule n F` (`𝒫_n(F)`) for every `3 ≤ n`. -/
theorem example23B_mem_hollowSkewPersym {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) :
    example23B n F ∈ hollowSkewPersymSubmodule n F := by
  rw [mem_hollowSkewPersymSubmodule_iff, isHollowSkewPersymmetric_iff, isOuterBoundaryZero_iff,
    Matrix.isSkewPersymmetric_iff, Matrix.isAntidiagHollow_iff]
  refine ⟨fun i j hbd ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp [example23B_def, hbd]
  · simp only [example23B_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq]
    have hi := i.isLt
    have hj := j.isLt
    by_cases hbd : i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n
    · have hbd' : n - j.1 - 1 = 0 ∨ n - j.1 - 1 + 1 = n ∨
          n - i.1 - 1 = 0 ∨ n - i.1 - 1 + 1 = n := by omega
      simp [hbd, hbd']
    · have hi0 : 0 < i.1 := by omega
      have hin : i.1 + 1 < n := by omega
      have hj0 : 0 < j.1 := by omega
      have hjn : j.1 + 1 < n := by omega
      have hbd' : ¬(n - j.1 - 1 = 0 ∨ n - j.1 - 1 + 1 = n ∨
          n - i.1 - 1 = 0 ∨ n - i.1 - 1 + 1 = n) := by omega
      simp only [hbd, hbd', ↓reduceIte]
      by_cases h1 : i.1 = 1 ∧ j.1 + 2 < n
      · obtain ⟨hi1, hj2⟩ := h1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi1, hj2⟩ h,
          ite_eq_right_iff.mpr fun ⟨hL, hR⟩ ↦ by omega,
          ite_eq_right_iff.mpr fun ⟨hL, hR⟩ ↦ by omega]
        by_cases hj1 : j.1 = 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h]; ring
        · rw [ite_eq_right_iff.mpr fun ⟨hL, hR⟩ ↦ by omega,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        by_cases h2 : j.1 = 1 ∧ i.1 + 2 < n
        · obtain ⟨hj1, hi2⟩ := h2
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj1, hi2⟩ h,
            ite_eq_right_iff.mpr fun ⟨hL, hR⟩ ↦ by omega,
            ite_eq_right_iff.mpr fun ⟨hL, hR⟩ ↦ by omega,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          by_cases h3 : i.1 + 2 = n ∧ 1 < j.1
          · obtain ⟨hi2, hj1⟩ := h3
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi2, hj1⟩ h]
            by_cases hj2 : j.1 + 2 = n
            · have hc2 : n - j.1 - 1 = 1 ∧ n - i.1 - 1 + 2 < n := ⟨by omega, by omega⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hc2 h]
            · have hc3 : n - i.1 - 1 = 1 ∧ n - j.1 - 1 + 2 < n := ⟨by omega, by omega⟩
              rw [ite_eq_right_iff.mpr fun ⟨hL, hR⟩ ↦ by omega,
                ite_eq_left_iff.mpr fun h ↦ absurd hc3 h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
            by_cases h4 : j.1 + 2 = n ∧ 1 < i.1
            · obtain ⟨hj2, hi1⟩ := h4
              have hc4 : n - j.1 - 1 = 1 ∧ n - i.1 - 1 + 2 < n := ⟨by omega, by omega⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj2, hi1⟩ h,
                ite_eq_left_iff.mpr fun h ↦ absurd hc4 h]
            · simp only [h4, ↓reduceIte]
              split_ifs <;> first | (exfalso; omega) | ring
  · simp only [example23B_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq]
    have hi := i.isLt
    by_cases hbd : i.1 = 0 ∨ i.1 + 1 = n ∨ n - i.1 - 1 = 0 ∨ n - i.1 - 1 + 1 = n
    · simp [hbd]
    · have hi0 : 0 < i.1 := by omega
      have hin : i.1 + 1 < n := by omega
      simp only [hbd, ↓reduceIte]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- Explicit entry formula for `X^\tau * B` in Example 2.3 (`\label{new}`, `4 ≤ n`) for any
Heisenberg matrix `X : Matrix.heisenbergSubalgebra n F`. -/
theorem example23_antiTranspose_mul_B_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 4 ≤ n)
    (X : Matrix.heisenbergSubalgebra n F) (i j : Fin n) :
    ((X : Matrix (Fin n) (Fin n) F).antitranspose * example23B n F) i j =
      if i.1 = 0 then
        if j.1 = 1 then
          ∑ k ∈ Matrix.heisenbergInteriorFinset n with 2 ≤ k.1,
            (X : Matrix (Fin n) (Fin n) F) k ⟨n - 1, by omega⟩
        else if 1 < j.1 ∧ j.1 + 2 < n then
          (X : Matrix (Fin n) (Fin n) F) ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ -
            (X : Matrix (Fin n) (Fin n) F) ⟨1, by omega⟩ ⟨n - 1, by omega⟩
        else if j.1 + 2 = n then
          -(∑ k ∈ Matrix.heisenbergInteriorFinset n with k.1 + 2 < n,
            (X : Matrix (Fin n) (Fin n) F) k ⟨n - 1, by omega⟩)
        else 0
      else 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let zn2 : Fin n := ⟨n - 2, by omega⟩
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  have hn3 : 3 ≤ n := by omega
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = z0 := Fin.ext hi0
    have hz0 : z0.1 = 0 := rfl
    rw [hi_eq]
    simp only [hz0, ↓reduceIte]
    rw [Matrix.mul_apply]
    have hsum_int :
        (∑ k : Fin n, (X : Matrix (Fin n) (Fin n) F).antitranspose z0 k * example23B n F k j) =
          ∑ k ∈ Matrix.heisenbergInteriorFinset n,
            (X : Matrix (Fin n) (Fin n) F) (Fin.rev k) zn1 * example23B n F k j := by
      rw [← Finset.sum_subset (Finset.subset_univ (Matrix.heisenbergInteriorFinset n))]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrev0 : Fin.rev z0 = zn1 := Fin.ext (by simp [Fin.val_rev, z0, zn1])
        rw [Matrix.antitranspose_apply, hrev0]
      · intro k _ hk
        rw [Matrix.mem_heisenbergInteriorFinset_iff] at hk
        have hbd : example23B n F k j = 0 := by
          simp only [example23B_def, Matrix.of_apply, ite_eq_left_iff]
          intro h; omega
        rw [hbd, mul_zero]
    rw [hsum_int]
    have hj := j.isLt
    by_cases hj_bd : j.1 = 0 ∨ j.1 + 1 = n
    · have hnot1 : j.1 ≠ 1 := by omega
      have hnotmid : ¬(1 < j.1 ∧ j.1 + 2 < n) := by omega
      have hnotn2 : j.1 + 2 ≠ n := by omega
      simp only [hnot1, hnotmid, hnotn2, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hbd : example23B n F k j = 0 := by
        simp only [example23B_def, Matrix.of_apply, ite_eq_left_iff]
        intro h; omega
      rw [hbd, mul_zero]
    · have hj0 : 0 < j.1 := by omega
      have hjn : j.1 + 1 < n := by omega
      by_cases hj1 : j.1 = 1
      · simp only [hj1, ↓reduceIte]
        rw [sum_rev_heisenbergInteriorFinset]
        simp only [Fin.rev_rev, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk0, hkn⟩ := Matrix.mem_heisenbergInteriorFinset_iff.mp hk
        simp only [example23B_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq, hj1, zn1]
        by_cases hk2 : 2 ≤ k.1
        · simp only [hk2, ↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ by omega]
          by_cases hnk : n - k.1 - 1 = 1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnk, by omega⟩ h]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨trivial, by omega⟩ h]; ring
        · simp only [hk2, ↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
      · by_cases hjn2 : j.1 + 2 = n
        · have hnotmid : ¬(1 < j.1 ∧ j.1 + 2 < n) := by omega
          simp only [hj1, hnotmid, ↓reduceIte]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hjn2 h, sum_rev_heisenbergInteriorFinset]
          simp only [Fin.rev_rev]
          rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨hk0, hkn⟩ := Matrix.mem_heisenbergInteriorFinset_iff.mp hk
          simp only [example23B_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq, hjn2, zn1]
          by_cases hk_lt : k.1 + 2 < n
          · simp only [hk_lt, ↓reduceIte]
            rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega]
            by_cases hnk : n - k.1 - 1 + 2 = n
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnk, by omega⟩ h]; ring
            · rw [ite_eq_right_iff.mpr fun h ↦ by omega,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨trivial, by omega⟩ h]; ring
          · simp only [hk_lt, ↓reduceIte]
            rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, neg_zero]
        · have hjmid : 1 < j.1 ∧ j.1 + 2 < n := by omega
          obtain ⟨hj1_lt, hjn2_lt⟩ := hjmid
          simp only [hj1, hj1_lt, hjn2_lt, and_self, ↓reduceIte]
          rw [← Finset.sum_erase_add _ _
            (Matrix.mem_heisenbergInteriorFinset_iff.mpr (by simp [z1]; omega) :
              z1 ∈ Matrix.heisenbergInteriorFinset n)]
          have hzn2_mem : zn2 ∈ (Matrix.heisenbergInteriorFinset n).erase z1 :=
            Finset.mem_erase.mpr
              ⟨fun h ↦ by have := congrArg Fin.val h; simp [z1, zn2] at this; omega,
               Matrix.mem_heisenbergInteriorFinset_iff.mpr (by simp [zn2]; omega)⟩
          rw [← Finset.sum_erase_add _ _ hzn2_mem]
          have hrest : ∑ k ∈ ((Matrix.heisenbergInteriorFinset n).erase z1).erase zn2,
              (X : Matrix (Fin n) (Fin n) F) (Fin.rev k) zn1 * example23B n F k j = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_ne_zn2 : k ≠ zn2 := (Finset.mem_erase.mp hk).1
            have hk_ne_z1 : k ≠ z1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            obtain ⟨hk0, hkn⟩ := Matrix.mem_heisenbergInteriorFinset_iff.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
            have hk1 : k.1 ≠ 1 := fun hc ↦ hk_ne_z1 (Fin.ext hc)
            have hkn2 : k.1 + 2 ≠ n := fun hc ↦ hk_ne_zn2 (Fin.ext (by simp [zn2]; omega))
            have hB0 : example23B n F k j = 0 := by
              simp only [example23B_def, Matrix.of_apply]
              rw [ite_eq_right_iff.mpr fun h ↦ by omega,
                ite_eq_right_iff.mpr fun h ↦ by omega,
                ite_eq_right_iff.mpr fun h ↦ by omega,
                ite_eq_right_iff.mpr fun h ↦ by omega,
                ite_eq_right_iff.mpr fun h ↦ by omega]
            rw [hB0, mul_zero]
          have hBz1 : example23B n F z1 j = 1 := by
            simp only [example23B_def, Matrix.of_apply, z1]
            rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨trivial, hjn2_lt⟩ h]
          have hBzn2 : example23B n F zn2 j = -1 := by
            simp only [example23B_def, Matrix.of_apply, zn2]
            rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hj1_lt⟩ h]
          have hrev_z1 : Fin.rev z1 = zn2 := Fin.ext (by simp [Fin.val_rev, z1, zn2])
          have hrev_zn2 : Fin.rev zn2 = z1 := Fin.ext (by simp [Fin.val_rev, z1, zn2]; omega)
          rw [hrest, hBz1, hBzn2, hrev_z1, hrev_zn2, zero_add]
          ring
  · simp only [hi0, ↓reduceIte]
    exact mul_outerZero_eq_zero (Matrix.mem_heisenbergSubalgebra_iff.mp X.2).antitranspose
      (isHollowSkewPersymmetric_iff.mp
        (mem_hollowSkewPersymSubmodule_iff.mp (example23B_mem_hollowSkewPersym hn3))).1
      fun ⟨h, _, _⟩ ↦ hi0 h

/-- Explicit entry formula for `B * X^\tau` in Example 2.3 (`\label{new}`, `4 ≤ n`) for any
Heisenberg matrix `X : Matrix.heisenbergSubalgebra n F`. -/
theorem example23_B_mul_antiTranspose_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 4 ≤ n)
    (X : Matrix.heisenbergSubalgebra n F) (i j : Fin n) :
    (example23B n F * (X : Matrix (Fin n) (Fin n) F).antitranspose) i j =
      if j.1 + 1 = n then
        if i.1 = 1 then
          ∑ k ∈ Matrix.heisenbergInteriorFinset n with 2 ≤ k.1,
            (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ k
        else if 1 < i.1 ∧ i.1 + 2 < n then
          (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ ⟨n - 2, by omega⟩ -
            (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ ⟨1, by omega⟩
        else if i.1 + 2 = n then
          -(∑ k ∈ Matrix.heisenbergInteriorFinset n with k.1 + 2 < n,
            (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ k)
        else 0
      else 0 := by
  have hn3 : 3 ≤ n := by omega
  have hB_skew := (isHollowSkewPersymmetric_iff.mp
    (mem_hollowSkewPersymSubmodule_iff.mp (example23B_mem_hollowSkewPersym (F := F) hn3))).2.1
  let Xt : Matrix.heisenbergSubalgebra n F :=
    ⟨(X : Matrix (Fin n) (Fin n) F).antitranspose,
      Matrix.mem_heisenbergSubalgebra_iff.mpr
        (Matrix.mem_heisenbergSubalgebra_iff.mp X.2).antitranspose⟩
  have htau : (example23B n F * (X : Matrix (Fin n) (Fin n) F).antitranspose).antitranspose =
      -((Xt : Matrix (Fin n) (Fin n) F).antitranspose * example23B n F) := by
    change (example23B n F * (X : Matrix (Fin n) (Fin n) F).antitranspose).antitranspose =
      -((X : Matrix (Fin n) (Fin n) F).antitranspose.antitranspose * example23B n F)
    rw [Matrix.antitranspose_mul,
      (Matrix.isSkewPersymmetric_iff_antitranspose_eq_neg _).mp hB_skew, mul_neg]
  have hentry := congrFun (congrFun htau (Fin.rev j)) (Fin.rev i)
  rw [Matrix.antitranspose_apply, Fin.rev_rev, Fin.rev_rev, Matrix.neg_apply,
    example23_antiTranspose_mul_B_apply hn Xt (Fin.rev j) (Fin.rev i)] at hentry
  rw [hentry]
  simp only [Fin.val_rev, Nat.sub_add_eq]
  have hi := i.isLt
  have hj := j.isLt
  have hrev0 : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  by_cases hjn : j.1 + 1 = n
  · have hrevj0 : n - j.1 - 1 = 0 := by omega
    simp only [hjn, hrevj0, ↓reduceIte]
    by_cases hi1 : i.1 = 1
    · have h0 : n - 1 - 1 ≠ 1 := by omega
      have h0mid : ¬(1 < n - 1 - 1 ∧ n - 1 - 1 + 2 < n) := by omega
      have h0n : n - 1 - 1 + 2 = n := by omega
      simp only [hi1, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        ite_eq_right_iff.mpr fun h ↦ absurd h h0mid,
        ite_eq_left_iff.mpr fun h ↦ absurd h0n h, neg_neg]
      refine (sum_filter_rev_heisenbergInteriorFinset
        (fun k : Fin n ↦ k.1 + 2 < n) (fun k : Fin n ↦ 2 ≤ k.1)
        (fun k _ ↦ by simp only [Fin.val_rev]; omega) _).trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (X : Matrix (Fin n) (Fin n) F).antitranspose (Fin.rev k) ⟨n - 1, by omega⟩ =
        (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ k
      rw [Matrix.antitranspose_apply, hrev0, Fin.rev_rev]
    · by_cases hin2 : i.1 + 2 = n
      · have hrevi1 : n - i.1 - 1 = 1 := by omega
        have hnotmid : ¬(1 < i.1 ∧ i.1 + 2 < n) := by omega
        simp only [hi1, hnotmid, hrevi1, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hin2 h]
        congr 1
        refine (sum_filter_rev_heisenbergInteriorFinset
          (fun k : Fin n ↦ 2 ≤ k.1) (fun k : Fin n ↦ k.1 + 2 < n)
          (fun k _ ↦ by simp only [Fin.val_rev]; omega) _).trans ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (X : Matrix (Fin n) (Fin n) F).antitranspose (Fin.rev k) ⟨n - 1, by omega⟩ =
          (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ k
        rw [Matrix.antitranspose_apply, hrev0, Fin.rev_rev]
      · by_cases himid : 1 < i.1 ∧ i.1 + 2 < n
        · have hrevmid : 1 < n - i.1 - 1 ∧ n - i.1 - 1 + 2 < n := by omega
          have hnot1 : n - i.1 - 1 ≠ 1 := by omega
          simp only [hi1, himid, hnot1, hrevmid, and_self, ↓reduceIte]
          have hrev1 : Fin.rev (⟨n - 2, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have hrevn2 : Fin.rev (⟨1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev])
          change -((X : Matrix (Fin n) (Fin n) F).antitranspose ⟨n - 2, by omega⟩
              ⟨n - 1, by omega⟩ -
            (X : Matrix (Fin n) (Fin n) F).antitranspose ⟨1, by omega⟩ ⟨n - 1, by omega⟩) = _
          simp only [Matrix.antitranspose_apply, hrev0, hrev1, hrevn2]
          ring
        · have hnot1 : n - i.1 - 1 ≠ 1 := by omega
          have hnotmid : ¬(1 < n - i.1 - 1 ∧ n - i.1 - 1 + 2 < n) := by omega
          have hnotn2 : n - i.1 - 1 + 2 ≠ n := by omega
          simp [hi1, himid, hin2, hnot1, hnotmid, hnotn2]
  · have hrevj_ne : n - j.1 - 1 ≠ 0 := by omega
    simp [hjn, hrevj_ne]

/-- Example 2.3: the `F`-linear map `h(X) = [X^\tau, B] = X^\tau B - B X^\tau` on
`Matrix.heisenbergSubalgebra n F` (`3 ≤ n`). -/
def example23Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F :=
  heisenbergModelMap (0 : outerZeroSubmodule n F)
    ⟨example23B n F, example23B_mem_hollowSkewPersym hn⟩
    (-⟨example23B n F, example23B_mem_hollowSkewPersym hn⟩)
    (0 : Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F))

/-- Explicit formula `(example23Map hn X : Matrix (Fin n) (Fin n) F) = X^\tau * B - B * X^\tau`. -/
@[simp, grind =]
theorem coe_example23Map_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (X : Matrix.heisenbergSubalgebra n F) :
    (example23Map hn X : Matrix (Fin n) (Fin n) F) =
      (X : Matrix (Fin n) (Fin n) F).antitranspose * example23B n F -
        example23B n F * (X : Matrix (Fin n) (Fin n) F).antitranspose := by
  unfold example23Map
  rw [coe_heisenbergModelMap_apply]
  simp [Ring.anticommutator_zero_right, sub_eq_add_neg]

/-- Example 2.3: `example23Map hn` is a commuting `F`-linear map on
`Matrix.heisenbergSubalgebra n F`. -/
theorem isCommutingMap_example23Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) :
    NonAssocRing.IsCommutingMap (example23Map (F := F) hn) := by
  unfold example23Map
  exact isCommutingMap_heisenbergModelMap (0 : outerZeroSubmodule n F)
    ⟨example23B n F, example23B_mem_hollowSkewPersym hn⟩
    (-⟨example23B n F, example23B_mem_hollowSkewPersym hn⟩)
    (0 : Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F))

/-- Concrete counterexample over `ℚ` at `n = 4` showing that `X ↦ [X^\tau, B]` does *not* define
a commuting map on all of `Matrix.strictlyUpperSubring 4 ℚ` (`𝒩_4(ℚ)`). -/
theorem exists_strictUpper_four_rat_example23_not_commuting :
    ∃ X₀ : Matrix.strictlyUpperSubring 4 ℚ,
      let B := example23B 4 ℚ
      let hX₀ := (X₀ : Matrix (Fin 4) (Fin 4) ℚ).antitranspose * B -
        B * (X₀ : Matrix (Fin 4) (Fin 4) ℚ).antitranspose
      hX₀ * (X₀ : Matrix (Fin 4) (Fin 4) ℚ) ≠ (X₀ : Matrix (Fin 4) (Fin 4) ℚ) * hX₀ := by
  let X₀ : Matrix.strictlyUpperSubring 4 ℚ :=
    Matrix.strictlyUpperUnit (by decide : (0 : Fin 4) < 1) 1 +
      Matrix.strictlyUpperUnit (by decide : (1 : Fin 4) < 2) 1
  refine ⟨X₀, ?_⟩
  intro B hX₀ heq
  have h02 := congrFun (congrFun heq 0) 2
  have hX0 : (X₀ : Matrix (Fin 4) (Fin 4) ℚ) =
      Matrix.single 0 1 1 + Matrix.single 1 2 1 := by
    simp [X₀, Matrix.coe_strictlyUpperUnit]
  simp only [hX₀, B, example23B_def, Matrix.mul_apply, Matrix.sub_apply, hX0,
    Matrix.add_apply, Matrix.of_apply, Matrix.single_apply, Fin.ext_iff,
    Matrix.antitranspose_apply, Fin.rev, Fin.sum_univ_four] at h02
  norm_num at h02

end Example23

section Example24

/-- The hollow skew-persymmetric matrix `C ∈ 𝒫_n(F)` from Example 2.4 (`\label{newer}`, `3 ≤ n`),
with `1` strictly above the anti-diagonal, `0` on the anti-diagonal, and `-1` strictly below. -/
def example24C (n : ℕ) (F : Type*) [CommRing F] : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n then 0
    else if i.1 + j.1 < n - 1 then 1
    else if n - 1 < i.1 + j.1 then -1
    else 0

theorem example24C_def (n : ℕ) (F : Type*) [CommRing F] :
    example24C n F =
      Matrix.of fun i j ↦
        if i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n then 0
        else if i.1 + j.1 < n - 1 then 1
        else if n - 1 < i.1 + j.1 then -1
        else 0 := by
  unfold example24C; rfl

/-- `example24C n F` belongs to `hollowSkewPersymSubmodule n F` (`𝒫_n(F)`) for every `3 ≤ n`. -/
theorem example24C_mem_hollowSkewPersym {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) :
    example24C n F ∈ hollowSkewPersymSubmodule n F := by
  rw [mem_hollowSkewPersymSubmodule_iff, isHollowSkewPersymmetric_iff, isOuterBoundaryZero_iff,
    Matrix.isSkewPersymmetric_iff, Matrix.isAntidiagHollow_iff]
  refine ⟨fun i j hbd ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp [example24C_def, hbd]
  · simp only [example24C_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq]
    have hi := i.isLt
    have hj := j.isLt
    by_cases hbd : i.1 = 0 ∨ i.1 + 1 = n ∨ j.1 = 0 ∨ j.1 + 1 = n
    · have hbd' : n - j.1 - 1 = 0 ∨ n - j.1 - 1 + 1 = n ∨
          n - i.1 - 1 = 0 ∨ n - i.1 - 1 + 1 = n := by omega
      simp [hbd, hbd']
    · have hi0 : 0 < i.1 := by omega
      have hin : i.1 + 1 < n := by omega
      have hj0 : 0 < j.1 := by omega
      have hjn : j.1 + 1 < n := by omega
      have hbd' : ¬(n - j.1 - 1 = 0 ∨ n - j.1 - 1 + 1 = n ∨
          n - i.1 - 1 = 0 ∨ n - i.1 - 1 + 1 = n) := by omega
      simp only [hbd, hbd', ↓reduceIte]
      rcases lt_trichotomy (i.1 + j.1) (n - 1) with hlt | heq | hgt
      · have hgt' : n - 1 < n - j.1 - 1 + (n - i.1 - 1) := by omega
        have hnotlt' : ¬(n - j.1 - 1 + (n - i.1 - 1) < n - 1) := by omega
        simp [hlt, hgt', hnotlt']
      · have heq' : n - j.1 - 1 + (n - i.1 - 1) = n - 1 := by omega
        simp [heq, heq']
      · have hlt' : n - j.1 - 1 + (n - i.1 - 1) < n - 1 := by omega
        have hnotlt : ¬(i.1 + j.1 < n - 1) := by omega
        simp [hgt, hlt', hnotlt]
  · simp only [example24C_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq]
    have hi := i.isLt
    by_cases hbd : i.1 = 0 ∨ i.1 + 1 = n ∨ n - i.1 - 1 = 0 ∨ n - i.1 - 1 + 1 = n
    · simp [hbd]
    · have hi0 : 0 < i.1 := by omega
      have hin : i.1 + 1 < n := by omega
      have heq : i.1 + (n - i.1 - 1) = n - 1 := by omega
      simp [hbd, heq]

/-- Explicit entry formula for `C * X^\tau` in Example 2.4 (`\label{newer}`, `3 ≤ n`) for any
Heisenberg matrix `X : Matrix.heisenbergSubalgebra n F`. -/
theorem example24_C_mul_antiTranspose_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (X : Matrix.heisenbergSubalgebra n F) (i j : Fin n) :
    (example24C n F * (X : Matrix (Fin n) (Fin n) F).antitranspose) i j =
      if i ∈ Matrix.heisenbergInteriorFinset n ∧ j.1 + 1 = n then
        (∑ k ∈ Matrix.heisenbergInteriorFinset n with i.1 < k.1,
          (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ k) -
          (∑ k ∈ Matrix.heisenbergInteriorFinset n with k.1 < i.1,
            (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ k)
      else 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  by_cases hij : i ∈ Matrix.heisenbergInteriorFinset n ∧ j.1 + 1 = n
  · simp only [hij, and_self, ↓reduceIte]
    have hj_eq : j = zn1 := Fin.ext (by simp [zn1]; omega)
    rw [hj_eq]
    have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hij.1
    rw [Matrix.mul_apply]
    have hsum_int :
        (∑ k : Fin n, example24C n F i k * (X : Matrix (Fin n) (Fin n) F).antitranspose k zn1) =
          ∑ k ∈ Matrix.heisenbergInteriorFinset n,
            example24C n F i k * (X : Matrix (Fin n) (Fin n) F) z0 (Fin.rev k) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Matrix.heisenbergInteriorFinset n))]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrev : Fin.rev zn1 = z0 := Fin.ext (by simp [Fin.val_rev, z0, zn1]; omega)
        rw [Matrix.antitranspose_apply, hrev]
      · intro k _ hk
        rw [Matrix.mem_heisenbergInteriorFinset_iff] at hk
        have hbd : example24C n F i k = 0 := by
          simp only [example24C_def, Matrix.of_apply, ite_eq_left_iff]
          intro h; omega
        rw [hbd, zero_mul]
    rw [hsum_int, sum_rev_heisenbergInteriorFinset]
    simp only [Fin.rev_rev]
    rw [← Finset.sum_filter_add_sum_filter_not (Matrix.heisenbergInteriorFinset n)
      (fun k : Fin n ↦ i.1 < k.1)]
    have hpos :
        (∑ k ∈ Matrix.heisenbergInteriorFinset n with i.1 < k.1,
          example24C n F i (Fin.rev k) * (X : Matrix (Fin n) (Fin n) F) z0 k) =
          ∑ k ∈ Matrix.heisenbergInteriorFinset n with i.1 < k.1,
            (X : Matrix (Fin n) (Fin n) F) z0 k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_filter.mp hk
      have hk_int := Matrix.mem_heisenbergInteriorFinset_iff.mp hk'.1
      have hC : example24C n F i (Fin.rev k) = 1 := by
        simp only [example24C_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [hC, one_mul]
    rw [hpos, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Matrix.heisenbergInteriorFinset n).filter fun k : Fin n ↦ ¬i.1 < k.1)
      (fun k : Fin n ↦ k.1 < i.1)]
    have hneg :
        (∑ k ∈ ((Matrix.heisenbergInteriorFinset n).filter fun k : Fin n ↦ ¬i.1 < k.1).filter
            fun k : Fin n ↦ k.1 < i.1,
          example24C n F i (Fin.rev k) * (X : Matrix (Fin n) (Fin n) F) z0 k) =
          ∑ k ∈ Matrix.heisenbergInteriorFinset n with k.1 < i.1,
            -(X : Matrix (Fin n) (Fin n) F) z0 k := by
      have hfilt :
          ((Matrix.heisenbergInteriorFinset n).filter fun k : Fin n ↦ ¬i.1 < k.1).filter
            (fun k : Fin n ↦ k.1 < i.1) =
            (Matrix.heisenbergInteriorFinset n).filter (fun k : Fin n ↦ k.1 < i.1) := by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_filter.mp hk
      have hk_int := Matrix.mem_heisenbergInteriorFinset_iff.mp hk'.1
      have hC : example24C n F i (Fin.rev k) = -1 := by
        simp only [example24C_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [hC, neg_one_mul]
    have hdiag :
        (∑ k ∈ ((Matrix.heisenbergInteriorFinset n).filter fun k : Fin n ↦ ¬i.1 < k.1).filter
            fun k : Fin n ↦ ¬k.1 < i.1,
          example24C n F i (Fin.rev k) * (X : Matrix (Fin n) (Fin n) F) z0 k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' := Finset.mem_filter.mp hk
      have hk'' := Finset.mem_filter.mp hk'.1
      have hk_int := Matrix.mem_heisenbergInteriorFinset_iff.mp hk''.1
      have hC : example24C n F i (Fin.rev k) = 0 := by
        simp only [example24C_def, Matrix.of_apply, Fin.val_rev, Nat.sub_add_eq]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [hC, zero_mul]
    rw [hneg, hdiag, add_zero]
  · simp only [hij, ↓reduceIte]
    exact outerZero_mul_eq_zero (Matrix.mem_heisenbergSubalgebra_iff.mp X.2).antitranspose
      (isHollowSkewPersymmetric_iff.mp
        (mem_hollowSkewPersymSubmodule_iff.mp (example24C_mem_hollowSkewPersym hn))).1
      fun ⟨hi0, hin, hjn⟩ ↦ hij ⟨Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨hi0, hin⟩, hjn⟩

/-- Example 2.4: `[C * X^\tau, X] = 0` for every
`X : Matrix.heisenbergSubalgebra n F`. -/
theorem example24_C_antiTranspose_commute {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (X : Matrix.heisenbergSubalgebra n F) :
    (example24C n F * (X : Matrix (Fin n) (Fin n) F).antitranspose) *
        (X : Matrix (Fin n) (Fin n) F) =
      (X : Matrix (Fin n) (Fin n) F) *
        (example24C n F * (X : Matrix (Fin n) (Fin n) F).antitranspose) := by
  have h := hollowSkewPersym_mul_antiTranspose_mul_eq_zero
    (Matrix.mem_heisenbergSubalgebra_iff.mp X.2)
    (mem_hollowSkewPersymSubmodule_iff.mp (example24C_mem_hollowSkewPersym hn))
  rw [h.1, h.2]

/-- Example 2.4: the `F`-linear commuting map
`f(X) = {X, A} + X^\tau * B + C * X^\tau` on `Matrix.heisenbergSubalgebra n F` (`3 ≤ n`). -/
def example24Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) (A : outerZeroSubmodule n F) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F :=
  heisenbergModelMap A
    ⟨example23B n F, example23B_mem_hollowSkewPersym hn⟩
    ⟨example24C n F, example24C_mem_hollowSkewPersym hn⟩
    (0 : Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F))

/-- Explicit formula
`(example24Map hn A X : Matrix (Fin n) (Fin n) F) = {X, A} + X^\tau * B + C * X^\tau`. -/
@[simp, grind =]
theorem coe_example24Map_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (A : outerZeroSubmodule n F) (X : Matrix.heisenbergSubalgebra n F) :
    (example24Map hn A X : Matrix (Fin n) (Fin n) F) =
      Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) A.1 +
        (X : Matrix (Fin n) (Fin n) F).antitranspose * example23B n F +
        example24C n F * (X : Matrix (Fin n) (Fin n) F).antitranspose := by
  unfold example24Map
  rw [coe_heisenbergModelMap_apply]
  simp

/-- Example 2.4: `example24Map hn A` is a commuting `F`-linear map on
`Matrix.heisenbergSubalgebra n F` for every `A ∈ 𝒞_n(F)`. -/
theorem isCommutingMap_example24Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (A : outerZeroSubmodule n F) : NonAssocRing.IsCommutingMap (example24Map hn A) := by
  unfold example24Map
  exact isCommutingMap_heisenbergModelMap A
    ⟨example23B n F, example23B_mem_hollowSkewPersym hn⟩
    ⟨example24C n F, example24C_mem_hollowSkewPersym hn⟩
    (0 : Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F))

/-- For `4 ≤ n` over a ring where `(2 : F) ≠ 0`, `B` and `C` from Examples 2.3 and 2.4 satisfy
`B ≠ -C` (so Example 2.4 is genuinely distinct from Example 2.3). -/
theorem example23B_ne_neg_example24C {n : ℕ} {F : Type*} [CommRing F] (hn : 4 ≤ n)
    (h2 : (2 : F) ≠ 0) : example23B n F ≠ -example24C n F := by
  intro h
  have h11 := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
  have hB11 : example23B n F ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
    simp only [example23B_def, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨trivial, by omega⟩ h]
  have hC11 : example24C n F ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
    simp only [example24C_def, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 + 1 < n - 1) h]
  rw [Matrix.neg_apply, hB11, hC11] at h11
  apply h2
  calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := by rw [← h11]
    _ = 0 := neg_add_cancel 1

end Example24

end Papers.arxiv_2511_16638
end
