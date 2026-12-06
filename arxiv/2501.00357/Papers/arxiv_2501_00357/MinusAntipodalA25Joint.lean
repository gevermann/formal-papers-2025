module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings",
   arXiv:2501.00357 (v3), https://arxiv.org/abs/2501.00357. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00357.MaxClassPartition
public import Papers.arxiv_2501_00357.MinusAntipodalA25
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minus-Antipodal Pairs `A25`–`A32`: Three-Class Recurrences and Joint Equidistribution

Bivariate three-class recurrences, swap symmetries, joint equidistribution across all eight
minus-antipodal `(123, 321)` pairs `A25`–`A32`, upper occurrence bounds, bivariate generating
polynomial identification, and OEIS A054091 simultaneous-avoidance recurrence from Shuzhen Lv and
Philip B. Zhang (`arXiv:2501.00357v3`, `mesh_pattern_123_321-v3.tex`).

## Main declarations

- `Papers.arxiv_2501_00357.maxClassCount1_pairA25_recurrence`,
  `Papers.arxiv_2501_00357.maxClassCount2_pairA25_recurrence`,
  `Papers.arxiv_2501_00357.maxClassCount3_pairA25_recurrence`,
  `Papers.arxiv_2501_00357.maxClassCount1_pairA25_eq_maxClassCount2_swap`,
  `Papers.arxiv_2501_00357.maxClassCount3_pairA25_comm`.
- `Papers.arxiv_2501_00357.isJointEquidistributed_pairA25`,
  `Papers.arxiv_2501_00357.sameJointDist_pairA25_antiPair_24_to_31`,
  `Papers.arxiv_2501_00357.sameJointDist_antiPair_24_to_31`,
  `Papers.arxiv_2501_00357.isJointEquidistributed_antiPair_24_to_31`,
  `Papers.arxiv_2501_00357.isJointEquidistributed_table2AntiPair_24_to_31`.
- `Papers.arxiv_2501_00357.meshCount_pairA25_le_sub_two`,
  `Papers.arxiv_2501_00357.meshCount_antiPair_24_to_31_le_sub_two`,
  `Papers.arxiv_2501_00357.jointPairPoly_antiPair_24_to_31_eq_jointGenPoly`,
  `Papers.arxiv_2501_00357.jointMeshCount_pairA25_zero_zero_recurrence`,
  `Papers.arxiv_2501_00357.jointMeshCount_pairA25_zero_zero_small`.

## Source correspondence

Corresponds to `mesh_pattern_123_321-v3.tex` (`arXiv:2501.00357v3`, lines 1350–1401): Theorem 6,
Equations (14)–(16), and Remark (`A054091`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

private lemma card_filter_succ_eq {α : Type*} [Fintype α] (C : α → Prop) [DecidablePred C]
    (f g : α → ℕ) (a b : ℕ) :
    (Finset.univ.filter fun x ↦ C x ∧ f x = a ∧ g x + 1 = b).card =
      if b = 0 then 0
      else (Finset.univ.filter fun x ↦ C x ∧ f x = a ∧ g x = b - 1).card := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma card_filter_succ_eq_fst {α : Type*} [Fintype α] (C : α → Prop) [DecidablePred C]
    (f g : α → ℕ) (a b : ℕ) :
    (Finset.univ.filter fun x ↦ C x ∧ f x + 1 = a ∧ g x = b).card =
      if a = 0 then 0
      else (Finset.univ.filter fun x ↦ C x ∧ f x = a - 1 ∧ g x = b).card := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- First-slot recurrence for `maxClassCount1` on `pairA25` (`3 ≤ n`), guarding `ℓ = 0`. -/
theorem maxClassCount1_pairA25_recurrence {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    maxClassCount1 n pairA25.1 pairA25.2 k ℓ =
      maxClassCount2 (n - 1) pairA25.1 pairA25.2 k ℓ +
        if ℓ = 0 then 0
        else maxClassCount1 (n - 1) pairA25.1 pairA25.2 k (ℓ - 1) +
          maxClassCount3 (n - 1) pairA25.1 pairA25.2 k (ℓ - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 + 1 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [maxClassCount1_succ_eq_card_insertMax (d + 1), card_filter_partition_maxPos (by omega),
      maxClassCount1_succ, maxClassCount2_succ, maxClassCount3_succ]
  have h0_ne : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := Fin.ext_iff.not.mpr (by simp)
  have hd_ne : (0 : Fin (d + 1)) ≠ Fin.last d := Fin.ext_iff.not.mpr (by simp; omega)
  have h1 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      maxPos π' = 0 ∧ (insertMax 0 π').meshCount pairA25.1 = k ∧
        (insertMax 0 π').meshCount pairA25.2 = ℓ) =
      Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        maxPos π' = 0 ∧ π'.meshCount pairA25.1 = k ∧ π'.meshCount pairA25.2 + 1 = ℓ :=
    Finset.filter_congr fun π' _ ↦ and_congr_right fun h0 ↦ by
      rw [meshCount_insertMax_pairA25_fst, ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0_ne, add_zero,
          meshCount_insertMax_pairA25_snd, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, h0 ▸ hd_ne⟩ h]
  have h2 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      maxPos π' = Fin.last d ∧ (insertMax 0 π').meshCount pairA25.1 = k ∧
        (insertMax 0 π').meshCount pairA25.2 = ℓ) =
      Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        maxPos π' = Fin.last d ∧ π'.meshCount pairA25.1 = k ∧ π'.meshCount pairA25.2 = ℓ :=
    Finset.filter_congr fun π' _ ↦ and_congr_right fun hl ↦ by
      rw [meshCount_insertMax_pairA25_fst, ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0_ne, add_zero,
          meshCount_insertMax_pairA25_snd, ite_eq_right_iff.mpr fun h ↦ absurd hl h.2, add_zero]
  have h3 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      (0 < (maxPos π').val ∧ (maxPos π').val < d) ∧ (insertMax 0 π').meshCount pairA25.1 = k ∧
        (insertMax 0 π').meshCount pairA25.2 = ℓ) =
      Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        (0 < (maxPos π').val ∧ (maxPos π').val < d) ∧
          π'.meshCount pairA25.1 = k ∧ π'.meshCount pairA25.2 + 1 = ℓ :=
    Finset.filter_congr fun π' _ ↦ and_congr_right fun ⟨_, hlt⟩ ↦ by
      have hne : maxPos π' ≠ Fin.last d := fun h ↦ by rw [h, Fin.val_last] at hlt; omega
      rw [meshCount_insertMax_pairA25_fst, ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0_ne, add_zero,
          meshCount_insertMax_pairA25_snd, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hne⟩ h]
  rw [h1, h2, h3, card_filter_succ_eq, card_filter_succ_eq]
  by_cases hℓ : ℓ = 0
  · simp [hℓ]
  · simp [hℓ]; omega

/-- Positive-`ℓ` form of the first-slot recurrence for `pairA25` (`3 ≤ n`). -/
theorem maxClassCount1_pairA25_succ {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    maxClassCount1 n pairA25.1 pairA25.2 k (ℓ + 1) =
      maxClassCount1 (n - 1) pairA25.1 pairA25.2 k ℓ +
        maxClassCount2 (n - 1) pairA25.1 pairA25.2 k (ℓ + 1) +
        maxClassCount3 (n - 1) pairA25.1 pairA25.2 k ℓ := by
  rw [maxClassCount1_pairA25_recurrence hn]; simp; omega

/-- Last-slot recurrence for `maxClassCount2` on `pairA25` (`3 ≤ n`), guarding `k = 0`. -/
theorem maxClassCount2_pairA25_recurrence {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    maxClassCount2 n pairA25.1 pairA25.2 k ℓ =
      maxClassCount1 (n - 1) pairA25.1 pairA25.2 k ℓ +
        if k = 0 then 0
        else maxClassCount2 (n - 1) pairA25.1 pairA25.2 (k - 1) ℓ +
          maxClassCount3 (n - 1) pairA25.1 pairA25.2 (k - 1) ℓ := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 + 1 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [maxClassCount2_succ_eq_card_insertMax (d + 1), card_filter_partition_maxPos (by omega),
      maxClassCount1_succ, maxClassCount2_succ, maxClassCount3_succ]
  have hl_ne0 : Fin.last (d + 1) ≠ (0 : Fin (d + 2)) := Fin.ext_iff.not.mpr (by simp)
  have hd_ne : Fin.last d ≠ (0 : Fin (d + 1)) := Fin.ext_iff.not.mpr (by simp; omega)
  have h1 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      maxPos π' = 0 ∧ (insertMax (Fin.last (d + 1)) π').meshCount pairA25.1 = k ∧
        (insertMax (Fin.last (d + 1)) π').meshCount pairA25.2 = ℓ) =
      Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        maxPos π' = 0 ∧ π'.meshCount pairA25.1 = k ∧ π'.meshCount pairA25.2 = ℓ :=
    Finset.filter_congr fun π' _ ↦ and_congr_right fun h0 ↦ by
      rw [meshCount_insertMax_pairA25_fst, ite_eq_right_iff.mpr fun h ↦ absurd h0 h.2, add_zero,
          meshCount_insertMax_pairA25_snd, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hl_ne0, add_zero]
  have h2 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      maxPos π' = Fin.last d ∧ (insertMax (Fin.last (d + 1)) π').meshCount pairA25.1 = k ∧
        (insertMax (Fin.last (d + 1)) π').meshCount pairA25.2 = ℓ) =
      Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        maxPos π' = Fin.last d ∧ π'.meshCount pairA25.1 + 1 = k ∧ π'.meshCount pairA25.2 = ℓ :=
    Finset.filter_congr fun π' _ ↦ and_congr_right fun hl ↦ by
      rw [meshCount_insertMax_pairA25_fst, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hl ▸ hd_ne⟩ h,
          meshCount_insertMax_pairA25_snd, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hl_ne0, add_zero]
  have h3 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      (0 < (maxPos π').val ∧ (maxPos π').val < d) ∧
        (insertMax (Fin.last (d + 1)) π').meshCount pairA25.1 = k ∧
        (insertMax (Fin.last (d + 1)) π').meshCount pairA25.2 = ℓ) =
      Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        (0 < (maxPos π').val ∧ (maxPos π').val < d) ∧
          π'.meshCount pairA25.1 + 1 = k ∧ π'.meshCount pairA25.2 = ℓ :=
    Finset.filter_congr fun π' _ ↦ and_congr_right fun ⟨hpos, _⟩ ↦ by
      have hne0 : maxPos π' ≠ 0 := fun h ↦ by rw [h, Fin.val_zero] at hpos; omega
      rw [meshCount_insertMax_pairA25_fst, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hne0⟩ h,
          meshCount_insertMax_pairA25_snd, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hl_ne0, add_zero]
  rw [h1, h2, h3, card_filter_succ_eq_fst, card_filter_succ_eq_fst]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]; omega

/-- Positive-`k` form of the last-slot recurrence for `pairA25` (`3 ≤ n`). -/
theorem maxClassCount2_pairA25_succ {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    maxClassCount2 n pairA25.1 pairA25.2 (k + 1) ℓ =
      maxClassCount1 (n - 1) pairA25.1 pairA25.2 (k + 1) ℓ +
        maxClassCount2 (n - 1) pairA25.1 pairA25.2 k ℓ +
        maxClassCount3 (n - 1) pairA25.1 pairA25.2 k ℓ := by
  rw [maxClassCount2_pairA25_recurrence hn]; simp; omega

/-- Interior-slot recurrence `T^{(3)}_{n,k,ℓ} = (n - 2) T_{n-1,k,ℓ}` for `pairA25` (`2 ≤ n`). -/
theorem maxClassCount3_pairA25_recurrence {n : ℕ} (hn : 2 ≤ n) (k ℓ : ℕ) :
    maxClassCount3 n pairA25.1 pairA25.2 k ℓ =
      (n - 2) * MeshPattern.jointMeshCount (n - 1) pairA25.1 pairA25.2 k ℓ := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [Nat.add_sub_cancel, show d + 2 - 1 = d + 1 by omega]
  refine maxClassCount3_succ_eq_mul_of_insertMax_const pairA25.1 pairA25.2 k ℓ _ fun s hs0 hsl ↦ ?_
  have hne0 : s ≠ 0 := fun h ↦ by rw [h, Fin.val_zero] at hs0; omega
  have hnel : s ≠ Fin.last (d + 1) := fun h ↦ by rw [h, Fin.val_last] at hsl; omega
  rw [MeshPattern.jointMeshCount_def]; congr 1
  refine Finset.filter_congr fun π' _ ↦ ?_
  rw [meshCount_insertMax_pairA25_fst, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnel, add_zero,
      meshCount_insertMax_pairA25_snd, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne0, add_zero]

/-- Exact `S_2` evaluation of `maxClassCount1`, `maxClassCount2`, and `maxClassCount3` for
`pairA25` at arbitrary `(k, ℓ)`. -/
theorem maxClassCount_pairA25_two (k ℓ : ℕ) :
    maxClassCount1 2 pairA25.1 pairA25.2 k ℓ = (if k = 0 ∧ ℓ = 0 then 1 else 0) ∧
      maxClassCount2 2 pairA25.1 pairA25.2 k ℓ = (if k = 0 ∧ ℓ = 0 then 1 else 0) ∧
      maxClassCount3 2 pairA25.1 pairA25.2 k ℓ = 0 := by
  have h0 : ∀ ω : Equiv.Perm (Fin 2),
      ω.meshCount pairA25.1 = 0 ∧ ω.meshCount pairA25.2 = 0 := fun ω ↦
    ⟨ω.meshCount_eq_zero_of_lt pairA25.1 (by decide),
     ω.meshCount_eq_zero_of_lt pairA25.2 (by decide)⟩
  refine ⟨?_, ?_, maxClassCount3_two _ _ k ℓ⟩
  · rw [maxClassCount1_succ_eq_card_insertMax 1]
    by_cases hkℓ : k = 0 ∧ ℓ = 0
    · rcases hkℓ with ⟨rfl, rfl⟩; decide
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkℓ, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
      rintro π' _ ⟨h1, h2⟩; rcases h0 (insertMax 0 π') with ⟨z1, z2⟩; exact hkℓ ⟨h1 ▸ z1, h2 ▸ z2⟩
  · rw [maxClassCount2_succ_eq_card_insertMax 1]
    by_cases hkℓ : k = 0 ∧ ℓ = 0
    · rcases hkℓ with ⟨rfl, rfl⟩; decide
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkℓ, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
      rintro π' _ ⟨h1, h2⟩; rcases h0 (insertMax (Fin.last 1) π') with ⟨z1, z2⟩
      exact hkℓ ⟨h1 ▸ z1, h2 ▸ z2⟩

/-- Concrete initial values of `maxClassCount1`, `maxClassCount2`, and `maxClassCount3` for
`pairA25` on `S_2` and `S_3`. -/
theorem maxClassCount_pairA25_initial :
    maxClassCount1 2 pairA25.1 pairA25.2 0 0 = 1 ∧
      maxClassCount2 2 pairA25.1 pairA25.2 0 0 = 1 ∧
      maxClassCount1 3 pairA25.1 pairA25.2 0 1 = 1 ∧
      maxClassCount2 3 pairA25.1 pairA25.2 1 0 = 1 ∧
      maxClassCount1 3 pairA25.1 pairA25.2 1 0 = 0 ∧
      maxClassCount2 3 pairA25.1 pairA25.2 0 1 = 0 ∧
      maxClassCount3 3 pairA25.1 pairA25.2 0 1 = 0 ∧
      maxClassCount3 3 pairA25.1 pairA25.2 1 0 = 0 := by
  have h2_00 := maxClassCount_pairA25_two 0 0
  have h2_01 := maxClassCount_pairA25_two 0 1
  have h2_10 := maxClassCount_pairA25_two 1 0
  simp only [↓reduceIte, and_self, one_ne_zero, and_false, false_and]
    at h2_00 h2_01 h2_10
  have r1_01 := maxClassCount1_pairA25_recurrence (n := 3) (by omega) 0 1
  have r2_10 := maxClassCount2_pairA25_recurrence (n := 3) (by omega) 1 0
  have r1_10 := maxClassCount1_pairA25_recurrence (n := 3) (by omega) 1 0
  have r2_01 := maxClassCount2_pairA25_recurrence (n := 3) (by omega) 0 1
  have r3_01 := maxClassCount3_pairA25_recurrence (n := 3) (by omega) 0 1
  have r3_10 := maxClassCount3_pairA25_recurrence (n := 3) (by omega) 1 0
  have j01 := jointMeshCount_eq_maxClassCount_sum (n := 2) (by omega) pairA25.1 pairA25.2 0 1
  have j10 := jointMeshCount_eq_maxClassCount_sum (n := 2) (by omega) pairA25.1 pairA25.2 1 0
  simp only [Nat.reduceSub, one_ne_zero, ↓reduceIte, h2_00, h2_01, h2_10]
    at r1_01 r2_10 r1_10 r2_01 r3_01 r3_10 j01 j10
  omega

private lemma maxClassCount_pairA25_symm_all :
    ∀ n k ℓ : ℕ,
      maxClassCount1 n pairA25.1 pairA25.2 k ℓ = maxClassCount2 n pairA25.1 pairA25.2 ℓ k ∧
        maxClassCount3 n pairA25.1 pairA25.2 k ℓ = maxClassCount3 n pairA25.1 pairA25.2 ℓ k
  | 0, k, ℓ => ⟨by simp, by simp⟩
  | 1, k, ℓ => by
    refine ⟨?_, by simp⟩
    rw [maxClassCount1_def, maxClassCount2_def]; congr 1; ext ω
    have z1 : ω.meshCount pairA25.1 = 0 := ω.meshCount_eq_zero_of_lt pairA25.1 (by decide)
    have z2 : ω.meshCount pairA25.2 = 0 := ω.meshCount_eq_zero_of_lt pairA25.2 (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self, z1, z2]
    exact ⟨fun ⟨h, hk, hℓ⟩ ↦ ⟨h, hℓ, hk⟩, fun ⟨h, hℓ, hk⟩ ↦ ⟨h, hk, hℓ⟩⟩
  | 2, k, ℓ => by
    rcases maxClassCount_pairA25_two k ℓ with ⟨h1, _, h3⟩
    rcases maxClassCount_pairA25_two ℓ k with ⟨_, h2, h3'⟩
    rw [h1, h2, h3, h3']; by_cases hk : k = 0 <;> by_cases hℓ : ℓ = 0 <;> simp [hk, hℓ]
  | m + 3, k, ℓ => by
    have ih := maxClassCount_pairA25_symm_all (m + 2)
    have htot : ∀ a b : ℕ,
        MeshPattern.jointMeshCount (m + 2) pairA25.1 pairA25.2 a b =
          MeshPattern.jointMeshCount (m + 2) pairA25.1 pairA25.2 b a := fun a b ↦ by
      rw [jointMeshCount_eq_maxClassCount_sum (by omega) _ _ a b,
          jointMeshCount_eq_maxClassCount_sum (by omega) _ _ b a,
          (ih a b).1, (ih b a).1, (ih a b).2]
      omega
    refine ⟨?_, ?_⟩
    · have h1 := maxClassCount1_pairA25_recurrence (n := m + 2 + 1) (by omega) k ℓ
      have h2 := maxClassCount2_pairA25_recurrence (n := m + 2 + 1) (by omega) ℓ k
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [h1, h2, (ih ℓ k).1]
      by_cases hℓ : ℓ = 0
      · simp [hℓ]
      · simp only [hℓ, ↓reduceIte, (ih k (ℓ - 1)).1, (ih k (ℓ - 1)).2]
    · have h3a := maxClassCount3_pairA25_recurrence (n := m + 3) (by omega) k ℓ
      have h3b := maxClassCount3_pairA25_recurrence (n := m + 3) (by omega) ℓ k
      change maxClassCount3 (m + 3) pairA25.1 pairA25.2 k ℓ =
        (m + 1) * MeshPattern.jointMeshCount (m + 2) pairA25.1 pairA25.2 k ℓ at h3a
      change maxClassCount3 (m + 3) pairA25.1 pairA25.2 ℓ k =
        (m + 1) * MeshPattern.jointMeshCount (m + 2) pairA25.1 pairA25.2 ℓ k at h3b
      rw [h3a, h3b, htot k ℓ]

/-- Symmetry `T^{(1)}_{n,k,ℓ} = T^{(2)}_{n,ℓ,k}` between first-slot and last-slot maximum classes
for `pairA25` across all `n, k, ℓ : ℕ`. -/
theorem maxClassCount1_pairA25_eq_maxClassCount2_swap (n k ℓ : ℕ) :
    maxClassCount1 n pairA25.1 pairA25.2 k ℓ = maxClassCount2 n pairA25.1 pairA25.2 ℓ k :=
  (maxClassCount_pairA25_symm_all n k ℓ).1

/-- Symmetry `T^{(2)}_{n,k,ℓ} = T^{(1)}_{n,ℓ,k}` for `pairA25` across all `n, k, ℓ : ℕ`. -/
theorem maxClassCount2_pairA25_eq_maxClassCount1_swap (n k ℓ : ℕ) :
    maxClassCount2 n pairA25.1 pairA25.2 k ℓ = maxClassCount1 n pairA25.1 pairA25.2 ℓ k :=
  (maxClassCount_pairA25_symm_all n ℓ k).1.symm

/-- Symmetry `T^{(3)}_{n,k,ℓ} = T^{(3)}_{n,ℓ,k}` of the interior maximum class for `pairA25`. -/
theorem maxClassCount3_pairA25_comm (n k ℓ : ℕ) :
    maxClassCount3 n pairA25.1 pairA25.2 k ℓ = maxClassCount3 n pairA25.1 pairA25.2 ℓ k :=
  (maxClassCount_pairA25_symm_all n k ℓ).2

/-- `pairA25` is jointly equidistributed across all symmetric groups `S_n`. -/
theorem isJointEquidistributed_pairA25 :
    MeshPattern.IsJointEquidistributed pairA25.1 pairA25.2 :=
  (MeshPattern.isJointEquidistributed_def _ _).mpr fun n k ℓ ↦ by
    rcases lt_or_ge n 2 with hn | hn
    · rw [MeshPattern.jointMeshCount_def, MeshPattern.jointMeshCount_def]; congr 1; ext ω
      have z1 := ω.meshCount_eq_zero_of_lt pairA25.1 (by change n < 3; omega)
      have z2 := ω.meshCount_eq_zero_of_lt pairA25.2 (by change n < 3; omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z1, z2, and_comm]
    · rw [jointMeshCount_eq_maxClassCount_sum hn _ _ k ℓ,
          jointMeshCount_eq_maxClassCount_sum hn _ _ ℓ k,
          maxClassCount1_pairA25_eq_maxClassCount2_swap n k ℓ,
          maxClassCount2_pairA25_eq_maxClassCount1_swap n k ℓ,
          maxClassCount3_pairA25_comm n k ℓ]
      omega

/-- Every pair `antiPair i` in `A25`–`A32` (`24 ≤ i.val < 32`) has the exact same joint occurrence
distribution as `pairA25`. -/
theorem sameJointDist_pairA25_antiPair_24_to_31 (i : Fin 36) (hi1 : 24 ≤ i.val)
    (hi2 : i.val < 32) :
    MeshPattern.SameJointDist pairA25.1 pairA25.2 (antiPair i).1 (antiPair i).2 := by
  rcases sameJointDist_pairA25_or_swap i hi1 hi2 with h | h
  · exact h
  · exact h.swap_of_isJointEquidistributed isJointEquidistributed_pairA25

/-- All 8 minus-antipodal pairs `A25`–`A32` share the exact same joint distribution on `S_n`. -/
theorem sameJointDist_antiPair_24_to_31 (i j : Fin 36) (hi1 : 24 ≤ i.val) (hi2 : i.val < 32)
    (hj1 : 24 ≤ j.val) (hj2 : j.val < 32) :
    MeshPattern.SameJointDist (antiPair i).1 (antiPair i).2 (antiPair j).1 (antiPair j).2 :=
  (sameJointDist_pairA25_antiPair_24_to_31 i hi1 hi2).symm.trans
    (sameJointDist_pairA25_antiPair_24_to_31 j hj1 hj2)

/-- All 8 minus-antipodal pairs `A25`–`A32` (`24 ≤ i.val < 32`) are jointly equidistributed. -/
theorem isJointEquidistributed_antiPair_24_to_31 (i : Fin 36) (hi1 : 24 ≤ i.val)
    (hi2 : i.val < 32) :
    MeshPattern.IsJointEquidistributed (antiPair i).1 (antiPair i).2 :=
  (sameJointDist_pairA25_antiPair_24_to_31 i hi1 hi2).isJointEquidistributed_iff.mp
    isJointEquidistributed_pairA25

/-- All 8 minus-antipodal pairs `24 ≤ i.val < 32` in `table2AntiPair` are jointly
equidistributed. -/
theorem isJointEquidistributed_table2AntiPair_24_to_31 (i : Fin 36) (hi1 : 24 ≤ i.val)
    (hi2 : i.val < 32) :
    MeshPattern.IsJointEquidistributed (table2AntiPair i).1 (table2AntiPair i).2 :=
  isJointEquidistributed_antiPair_24_to_31 (table2Perm i)
    (by revert hi1 hi2; fin_cases i <;> decide) (by revert hi1 hi2; fin_cases i <;> decide)

/-- Every permutation in `S_n` (`2 ≤ n`) has at most `n - 2` occurrences of `pairA25.1` and at most
`n - 2` occurrences of `pairA25.2`. -/
theorem meshCount_pairA25_le_sub_two {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount pairA25.1 ≤ n - 2 ∧ ω.meshCount pairA25.2 ≤ n - 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  clear hn; revert ω
  induction d with
  | zero =>
    intro ω
    exact ⟨by simp [ω.meshCount_eq_zero_of_lt pairA25.1 (by decide)],
           by simp [ω.meshCount_eq_zero_of_lt pairA25.2 (by decide)]⟩
  | succ d ih =>
    intro ω; rcases ih (eraseMax ω) with ⟨ih1, ih2⟩
    have hω := insertMax_maxPos_eraseMax ω
    simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
    rw [← hω, meshCount_insertMax_pairA25_fst, meshCount_insertMax_pairA25_snd]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> omega

private lemma meshCount_le_of_isEquidistributed {p q : MeshPattern}
    (heq : MeshPattern.IsEquidistributed p q) {n B : ℕ}
    (hB : ∀ ω : Equiv.Perm (Fin n), ω.meshCount p ≤ B) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount q ≤ B := by
  by_contra hlt
  have hpos : 0 < MeshPattern.meshCountDist n q (ω.meshCount q) := by
    rw [MeshPattern.meshCountDist_def, Finset.card_pos]
    exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [← (MeshPattern.isEquidistributed_def p q).mp heq, MeshPattern.meshCountDist_def,
      Finset.card_pos] at hpos
  rcases hpos with ⟨σ, hσ⟩; exact hlt ((Finset.mem_filter.mp hσ).2 ▸ hB σ)

/-- Every permutation in `S_n` (`2 ≤ n`) has at most `n - 2` occurrences of both components of
`antiPair i` for `24 ≤ i.val < 32`. -/
theorem meshCount_antiPair_24_to_31_le_sub_two {i : Fin 36} (hi1 : 24 ≤ i.val) (hi2 : i.val < 32)
    {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount (antiPair i).1 ≤ n - 2 ∧ ω.meshCount (antiPair i).2 ≤ n - 2 := by
  have hs := sameJointDist_pairA25_antiPair_24_to_31 i hi1 hi2
  exact ⟨meshCount_le_of_isEquidistributed hs.isEquidistributed_fst
    (fun σ ↦ (meshCount_pairA25_le_sub_two hn σ).1) ω,
    meshCount_le_of_isEquidistributed hs.isEquidistributed_snd
      (fun σ ↦ (meshCount_pairA25_le_sub_two hn σ).2) ω⟩

/-- Truncated and full bivariate generating polynomials coincide on `A25`–`A32` for `2 ≤ n`. -/
theorem jointPairPoly_antiPair_24_to_31_eq_jointGenPoly {i : Fin 36} (hi1 : 24 ≤ i.val)
    (hi2 : i.val < 32) {n : ℕ} (hn : 2 ≤ n) :
    jointPairPoly (antiPair i).1 (antiPair i).2 n =
      MeshPattern.jointGenPoly (antiPair i).1 (antiPair i).2 n :=
  jointPairPoly_eq_jointGenPoly hn (meshCount_antiPair_24_to_31_le_sub_two hi1 hi2 hn)

private lemma maxClassCount12_pairA25_zero_zero :
    ∀ n : ℕ, 2 ≤ n →
      maxClassCount1 n pairA25.1 pairA25.2 0 0 = 1 ∧ maxClassCount2 n pairA25.1 pairA25.2 0 0 = 1
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, _ => ⟨(maxClassCount_pairA25_two 0 0).1, (maxClassCount_pairA25_two 0 0).2.1⟩
  | m + 3, _ => by
    rcases maxClassCount12_pairA25_zero_zero (m + 2) (by omega) with ⟨ih1, ih2⟩
    have h1 := maxClassCount1_pairA25_recurrence (n := m + 3) (by omega) 0 0
    have h2 := maxClassCount2_pairA25_recurrence (n := m + 3) (by omega) 0 0
    change maxClassCount1 (m + 3) _ _ 0 0 = maxClassCount2 (m + 2) _ _ 0 0 + _ at h1
    change maxClassCount2 (m + 3) _ _ 0 0 = maxClassCount1 (m + 2) _ _ 0 0 + _ at h2
    simp [h1, h2, ih1, ih2]

/-- Simultaneous-avoidance recurrence `T_{n,0,0} = (n - 2) T_{n-1,0,0} + 2` (`3 ≤ n`) for
`pairA25` (OEIS A054091). -/
theorem jointMeshCount_pairA25_zero_zero_recurrence {n : ℕ} (hn : 3 ≤ n) :
    MeshPattern.jointMeshCount n pairA25.1 pairA25.2 0 0 =
      (n - 2) * MeshPattern.jointMeshCount (n - 1) pairA25.1 pairA25.2 0 0 + 2 := by
  rcases maxClassCount12_pairA25_zero_zero n (by omega) with ⟨h1, h2⟩
  rw [jointMeshCount_eq_maxClassCount_sum (by omega), h1, h2,
      maxClassCount3_pairA25_recurrence (by omega)]
  omega

/-- Concrete OEIS A054091 benchmark values `2, 4, 10` for `jointMeshCount n pairA25.1 pairA25.2 0 0`
at `n = 2, 3, 4`. -/
theorem jointMeshCount_pairA25_zero_zero_small :
    MeshPattern.jointMeshCount 2 pairA25.1 pairA25.2 0 0 = 2 ∧
      MeshPattern.jointMeshCount 3 pairA25.1 pairA25.2 0 0 = 4 ∧
      MeshPattern.jointMeshCount 4 pairA25.1 pairA25.2 0 0 = 10 := by
  have h23 : MeshPattern.jointMeshCount 2 pairA25.1 pairA25.2 0 0 = 2 ∧
      MeshPattern.jointMeshCount 3 pairA25.1 pairA25.2 0 0 = 4 := by decide
  refine ⟨h23.1, h23.2, ?_⟩
  rw [jointMeshCount_pairA25_zero_zero_recurrence (by omega), h23.2]

end Papers.arxiv_2501_00357
