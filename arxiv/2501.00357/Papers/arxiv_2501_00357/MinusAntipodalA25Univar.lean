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
public import Papers.arxiv_2501_00357.MinusAntipodalA25Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minus-Antipodal Pairs `A25`–`A32`: Univariate Recurrence and Generating Polynomials

Marginal univariate equidistribution across all 16 component mesh patterns of `A25`–`A32`,
univariate maximum-position class recurrences, four-term coefficient recurrence, OEIS A102038
avoidance recurrence, and univariate generating-polynomial recurrence from Shuzhen Lv and
Philip B. Zhang (`arXiv:2501.00357v3`, `mesh_pattern_123_321-v3.tex`).

## Main declarations

- `Papers.arxiv_2501_00357.isEquidistributed_pairA25_fst_antiPair_24_to_31`,
  `Papers.arxiv_2501_00357.univarMaxClassCount1_pairA25_fst`,
  `Papers.arxiv_2501_00357.univarMaxClassCount2_pairA25_fst_recurrence`,
  `Papers.arxiv_2501_00357.univarMaxClassCount3_pairA25_fst_recurrence`.
- `Papers.arxiv_2501_00357.meshCountDist_pairA25_fst_le_succ`,
  `Papers.arxiv_2501_00357.meshCountDist_pairA25_fst_recurrence_int`,
  `Papers.arxiv_2501_00357.meshCountDist_pairA25_fst_zero_recurrence`,
  `Papers.arxiv_2501_00357.meshCountDist_pairA25_fst_succ_recurrence`,
  `Papers.arxiv_2501_00357.meshCountDist_pairA25_fst_small`.
- `Papers.arxiv_2501_00357.univarPoly_pairA25_fst_two`,
  `Papers.arxiv_2501_00357.univarPoly_pairA25_fst_three`,
  `Papers.arxiv_2501_00357.univarPoly_pairA25_fst_recurrence`,
  `Papers.arxiv_2501_00357.meshCountDist_of_isEquidistributed_pairA25_fst`,
  `Papers.arxiv_2501_00357.univarPoly_of_isEquidistributed_pairA25_fst`,
  `Papers.arxiv_2501_00357.meshCountDist_antiPair_24_to_31_recurrence`,
  `Papers.arxiv_2501_00357.univarPoly_antiPair_24_to_31_recurrence`.

## Source correspondence

Corresponds to `mesh_pattern_123_321-v3.tex` (`arXiv:2501.00357v3`, lines 1476–1517): the
`A25`–`A32` half of Corollary 8, Equations (22)–(23), and Remark (`A102038`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-- All 16 individual mesh patterns `(antiPair i).1` and `(antiPair i).2` across `A25`–`A32`
(`24 ≤ i.val < 32`) are equidistributed with `pairA25.1`. -/
theorem isEquidistributed_pairA25_fst_antiPair_24_to_31 (i : Fin 36) (hi1 : 24 ≤ i.val)
    (hi2 : i.val < 32) :
    MeshPattern.IsEquidistributed pairA25.1 (antiPair i).1 ∧
      MeshPattern.IsEquidistributed pairA25.1 (antiPair i).2 := by
  have hs := sameJointDist_pairA25_antiPair_24_to_31 i hi1 hi2
  exact ⟨hs.isEquidistributed_fst,
    isJointEquidistributed_pairA25.isEquidistributed.trans hs.isEquidistributed_snd⟩

/-- Removing `n` from slot `0` never alters occurrences of `pairA25.1`, giving
`T^{(1)}_{n,k} = T_{n-1,k}` for `1 ≤ n`. -/
theorem univarMaxClassCount1_pairA25_fst {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    univarMaxClassCount1 n pairA25.1 k = MeshPattern.meshCountDist (n - 1) pairA25.1 k := by
  cases n with
  | zero => omega
  | succ m =>
    rw [univarMaxClassCount1_def, MeshPattern.meshCountDist_def]
    simp_rw [Nat.add_sub_cancel, exists_zero_val_max_iff]
    rw [card_filter_maxPos_eq 0 (fun ω ↦ ω.meshCount pairA25.1 = k)]
    cases m with
    | zero => congr 1
    | succ d =>
      have hne : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := Fin.ext_iff.not.mpr (by simp)
      congr 1; ext π'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [meshCount_insertMax_pairA25_fst, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne, add_zero]

/-- Univariate last-slot recurrence for `univarMaxClassCount2 n pairA25.1 k` (`3 ≤ n`). -/
theorem univarMaxClassCount2_pairA25_fst_recurrence {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    univarMaxClassCount2 n pairA25.1 k =
      univarMaxClassCount1 (n - 1) pairA25.1 k +
        if k = 0 then 0
        else univarMaxClassCount2 (n - 1) pairA25.1 (k - 1) +
          univarMaxClassCount3 (n - 1) pairA25.1 (k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 + 1 := ⟨n - 2, by omega⟩
  have hd : 1 ≤ d := by omega
  simp only [Nat.add_sub_cancel]
  rw [univarMaxClassCount2_def, univarMaxClassCount1_def, univarMaxClassCount2_def,
      univarMaxClassCount3_def]
  simp_rw [Nat.add_sub_cancel, exists_last_val_max_iff, exists_zero_val_max_iff,
    exists_interior_val_max_iff]
  rw [card_filter_maxPos_eq (Fin.last (d + 1)) (fun ω ↦ ω.meshCount pairA25.1 = k),
      card_filter_partition_maxPos hd]
  have hd_ne : Fin.last d ≠ (0 : Fin (d + 1)) := Fin.ext_iff.not.mpr (by simp; omega)
  have h1 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      maxPos π' = 0 ∧ (insertMax (Fin.last (d + 1)) π').meshCount pairA25.1 = k) =
      Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        maxPos π' = 0 ∧ π'.meshCount pairA25.1 = k := by
    ext π'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun h0 ↦ ?_
    rw [meshCount_insertMax_pairA25_fst, ite_eq_right_iff.mpr fun h ↦ absurd h0 h.2, add_zero]
  have h2 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      maxPos π' = Fin.last d ∧ (insertMax (Fin.last (d + 1)) π').meshCount pairA25.1 = k).card =
      if k = 0 then 0 else (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        maxPos π' = Fin.last d ∧ π'.meshCount pairA25.1 = k - 1).card := by
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro π' _ ⟨hl, h⟩
      rw [meshCount_insertMax_pairA25_fst, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, hl ▸ hd_ne⟩ hc]
        at h
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; congr 1; ext π'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hl ↦ ?_
      rw [meshCount_insertMax_pairA25_fst, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, hl ▸ hd_ne⟩ hc]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have h3 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
      (0 < (maxPos π').val ∧ (maxPos π').val < d) ∧
        (insertMax (Fin.last (d + 1)) π').meshCount pairA25.1 = k).card =
      if k = 0 then 0 else (Finset.univ.filter fun π' : Equiv.Perm (Fin (d + 1)) ↦
        (0 < (maxPos π').val ∧ (maxPos π').val < d) ∧ π'.meshCount pairA25.1 = k - 1).card := by
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro π' _ ⟨⟨hpos, _⟩, h⟩
      have hne0 : maxPos π' ≠ 0 := fun h0 ↦ by rw [h0, Fin.val_zero] at hpos; omega
      rw [meshCount_insertMax_pairA25_fst, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, hne0⟩ hc] at h
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; congr 1; ext π'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun ⟨hpos, _⟩ ↦ ?_
      have hne0 : maxPos π' ≠ 0 := fun h0 ↦ by rw [h0, Fin.val_zero] at hpos; omega
      rw [meshCount_insertMax_pairA25_fst, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, hne0⟩ hc]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [h1, h2, h3]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]; omega

/-- Univariate interior-slot recurrence `T^{(3)}_{n,k} = (n - 2) T_{n-1,k}` for `pairA25.1`
(`2 ≤ n`). -/
theorem univarMaxClassCount3_pairA25_fst_recurrence {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    univarMaxClassCount3 n pairA25.1 k =
      (n - 2) * MeshPattern.meshCountDist (n - 1) pairA25.1 k := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [Nat.add_sub_cancel, show d + 2 - 1 = d + 1 by omega]
  refine univarMaxClassCount3_succ_eq_mul_of_insertMax_const pairA25.1 k _ fun s _ hsl ↦ ?_
  have hnel : s ≠ Fin.last (d + 1) := fun h ↦ by rw [h, Fin.val_last] at hsl; omega
  rw [MeshPattern.meshCountDist_def]; congr 1; ext π'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [meshCount_insertMax_pairA25_fst, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnel, add_zero]

/-- Monotonicity `T_{n-1,k} ≤ T_{n,k}` across `n ≥ 2` for `pairA25.1`. -/
theorem meshCountDist_pairA25_fst_le_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist (n - 1) pairA25.1 k ≤ MeshPattern.meshCountDist n pairA25.1 k := by
  rw [meshCountDist_eq_univarMaxClassCount_sum hn, univarMaxClassCount1_pairA25_fst (by omega)]
  omega

/-- Four-term integer recurrence `T_{n,k} = (n - 1) T_{n-1,k} + T_{n-1,k-1} + T_{n-2,k} -
T_{n-2,k-1}` for `pairA25.1` (`4 ≤ n`), guarding `k = 0`. -/
theorem meshCountDist_pairA25_fst_recurrence_int {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    (MeshPattern.meshCountDist n pairA25.1 k : ℤ) =
      (n - 1 : ℤ) * (MeshPattern.meshCountDist (n - 1) pairA25.1 k : ℤ) +
        (if k = 0 then 0
          else (MeshPattern.meshCountDist (n - 1) pairA25.1 (k - 1) : ℤ) -
            (MeshPattern.meshCountDist (n - 2) pairA25.1 (k - 1) : ℤ)) +
        (MeshPattern.meshCountDist (n - 2) pairA25.1 k : ℤ) := by
  have hpart_n := meshCountDist_eq_univarMaxClassCount_sum (by omega : 2 ≤ n) pairA25.1 k
  have h1_n := univarMaxClassCount1_pairA25_fst (by omega : 1 ≤ n) k
  have h2_n := univarMaxClassCount2_pairA25_fst_recurrence (by omega : 3 ≤ n) k
  have h3_n := univarMaxClassCount3_pairA25_fst_recurrence (by omega : 2 ≤ n) k
  have h1_n1 : ∀ m : ℕ, univarMaxClassCount1 (n - 1) pairA25.1 m =
      MeshPattern.meshCountDist (n - 2) pairA25.1 m := fun m ↦ by
    simpa [show (n - 1) - 1 = n - 2 by omega] using
      univarMaxClassCount1_pairA25_fst (by omega : 1 ≤ n - 1) m
  have hpart_n1 : ∀ m : ℕ, MeshPattern.meshCountDist (n - 1) pairA25.1 m =
      MeshPattern.meshCountDist (n - 2) pairA25.1 m +
        univarMaxClassCount2 (n - 1) pairA25.1 m +
        univarMaxClassCount3 (n - 1) pairA25.1 m := fun m ↦ by
    rw [meshCountDist_eq_univarMaxClassCount_sum (by omega : 2 ≤ n - 1), h1_n1 m]
  rw [hpart_n, h1_n, h2_n, h3_n, h1_n1 k]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, add_zero]
    push_cast; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  · simp only [hk, ↓reduceIte]
    have hp := hpart_n1 (k - 1)
    have hcast : ((univarMaxClassCount2 (n - 1) pairA25.1 (k - 1) +
        univarMaxClassCount3 (n - 1) pairA25.1 (k - 1) : ℕ) : ℤ) =
        (MeshPattern.meshCountDist (n - 1) pairA25.1 (k - 1) : ℤ) -
          (MeshPattern.meshCountDist (n - 2) pairA25.1 (k - 1) : ℤ) := by omega
    push_cast; rw [← Nat.cast_add (univarMaxClassCount2 _ _ _) (univarMaxClassCount3 _ _ _),
        hcast, Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring

/-- Avoidance recurrence `T_{n,0} = (n - 1) T_{n-1,0} + T_{n-2,0}` in `ℕ` for `pairA25.1`
(`2 ≤ n`, OEIS A102038). -/
theorem meshCountDist_pairA25_fst_zero_recurrence {n : ℕ} (hn : 2 ≤ n) :
    MeshPattern.meshCountDist n pairA25.1 0 =
      (n - 1) * MeshPattern.meshCountDist (n - 1) pairA25.1 0 +
        MeshPattern.meshCountDist (n - 2) pairA25.1 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · decide
  · have hpart := meshCountDist_eq_univarMaxClassCount_sum (by omega : 2 ≤ n) pairA25.1 0
    have h1 := univarMaxClassCount1_pairA25_fst (by omega : 1 ≤ n) 0
    have h2 := univarMaxClassCount2_pairA25_fst_recurrence hn3 0
    have h3 := univarMaxClassCount3_pairA25_fst_recurrence (by omega : 2 ≤ n) 0
    have h1' : univarMaxClassCount1 (n - 1) pairA25.1 0 =
        MeshPattern.meshCountDist (n - 2) pairA25.1 0 := by
      simpa [show (n - 1) - 1 = n - 2 by omega] using
        univarMaxClassCount1_pairA25_fst (by omega : 1 ≤ n - 1) 0
    simp only [↓reduceIte, add_zero, h1'] at h2
    rw [hpart, h1, h2, h3]
    have hmul : MeshPattern.meshCountDist (n - 1) pairA25.1 0 +
        (n - 2) * MeshPattern.meshCountDist (n - 1) pairA25.1 0 =
        (n - 1) * MeshPattern.meshCountDist (n - 1) pairA25.1 0 := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, add_mul, one_mul, add_comm]
    linarith

/-- Exact `ℕ` recurrence `T_{n,k+1} = (n - 1) T_{n-1,k+1} + T_{n-1,k} + T_{n-2,k+1} - T_{n-2,k}`
for `pairA25.1` (`4 ≤ n`), where `T_{n-2,k} ≤ T_{n-1,k}` prevents subtraction underflow. -/
theorem meshCountDist_pairA25_fst_succ_recurrence {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n pairA25.1 (k + 1) =
      (n - 1) * MeshPattern.meshCountDist (n - 1) pairA25.1 (k + 1) +
        MeshPattern.meshCountDist (n - 1) pairA25.1 k +
        MeshPattern.meshCountDist (n - 2) pairA25.1 (k + 1) -
        MeshPattern.meshCountDist (n - 2) pairA25.1 k := by
  have hle : MeshPattern.meshCountDist (n - 2) pairA25.1 k ≤
      MeshPattern.meshCountDist (n - 1) pairA25.1 k := by
    simpa [show (n - 1) - 1 = n - 2 by omega] using
      meshCountDist_pairA25_fst_le_succ (by omega : 2 ≤ n - 1) k
  have hint := meshCountDist_pairA25_fst_recurrence_int hn (k + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hint
  have hle_tot : MeshPattern.meshCountDist (n - 2) pairA25.1 k ≤
      (n - 1) * MeshPattern.meshCountDist (n - 1) pairA25.1 (k + 1) +
        MeshPattern.meshCountDist (n - 1) pairA25.1 k +
        MeshPattern.meshCountDist (n - 2) pairA25.1 (k + 1) := by omega
  zify [hle_tot]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast at hint ⊢; linarith

/-- Initial univariate values `T_{1,0} = 1`, `T_{2,0} = 2`, `T_{3,0} = 5`, `T_{3,1} = 1`, and
`T_{4,0} = 17` (OEIS A102038) for `pairA25.1`. -/
theorem meshCountDist_pairA25_fst_small :
    MeshPattern.meshCountDist 1 pairA25.1 0 = 1 ∧
      MeshPattern.meshCountDist 2 pairA25.1 0 = 2 ∧
      MeshPattern.meshCountDist 3 pairA25.1 0 = 5 ∧
      MeshPattern.meshCountDist 3 pairA25.1 1 = 1 ∧
      MeshPattern.meshCountDist 4 pairA25.1 0 = 17 := by
  have h123 : MeshPattern.meshCountDist 1 pairA25.1 0 = 1 ∧
      MeshPattern.meshCountDist 2 pairA25.1 0 = 2 ∧
      MeshPattern.meshCountDist 3 pairA25.1 0 = 5 ∧
      MeshPattern.meshCountDist 3 pairA25.1 1 = 1 := by decide
  refine ⟨h123.1, h123.2.1, h123.2.2.1, h123.2.2.2, ?_⟩
  rw [meshCountDist_pairA25_fst_zero_recurrence (by omega), h123.2.2.1, h123.2.1]

/-- Initial univariate generating polynomial `T_2(x) = 2` for `pairA25.1`. -/
theorem univarPoly_pairA25_fst_two : univarPoly pairA25.1 2 = 2 := univarPoly_two_eq rfl

/-- Initial univariate generating polynomial `T_3(x) = x + 5` for `pairA25.1`. -/
theorem univarPoly_pairA25_fst_three : univarPoly pairA25.1 3 = Polynomial.X + 5 := by
  rcases meshCountDist_pairA25_fst_small with ⟨_, _, h0, h1, _⟩; rw [univarPoly_def]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, mul_one, h0, h1, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat,
    one_mul]; ring

/-- Univariate generating-polynomial recurrence `T_n(x) = (n + x - 1) T_{n-1}(x) + (1 - x)
T_{n-2}(x)` for `pairA25.1` (`4 ≤ n`). -/
theorem univarPoly_pairA25_fst_recurrence {n : ℕ} (hn : 4 ≤ n) :
    univarPoly pairA25.1 n =
      (Polynomial.C (n - 1 : ℤ) + Polynomial.X) * univarPoly pairA25.1 (n - 1) +
        (1 - Polynomial.X) * univarPoly pairA25.1 (n - 2) := by
  have hgen : ∀ m : ℕ, 2 ≤ m → univarPoly pairA25.1 m = MeshPattern.univarGenPoly pairA25.1 m :=
    fun m hm ↦ univarPoly_eq_univarGenPoly hm fun ω ↦ (meshCount_pairA25_le_sub_two hm ω).1
  rw [hgen n (by omega), hgen (n - 1) (by omega), hgen (n - 2) (by omega)]
  ext k
  have hrec := meshCountDist_pairA25_fst_recurrence_int hn k
  simp only [add_mul, sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, MeshPattern.coeff_univarGenPoly]
  cases k with
  | zero => simp only [Polynomial.coeff_X_mul_zero, ↓reduceIte] at hrec ⊢; linarith
  | succ k =>
    simp only [Polynomial.coeff_X_mul, MeshPattern.coeff_univarGenPoly, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel] at hrec ⊢
    linarith

/-- Any mesh pattern `p` equidistributed with `pairA25.1` satisfies the initial conditions,
degree bound `meshCountDist n p k = 0` for `n - 2 < k` (`2 ≤ n`), and four-term recurrences. -/
theorem meshCountDist_of_isEquidistributed_pairA25_fst {p : MeshPattern}
    (hp : MeshPattern.IsEquidistributed pairA25.1 p) :
    MeshPattern.meshCountDist 2 p 0 = 2 ∧
      MeshPattern.meshCountDist 3 p 0 = 5 ∧
      MeshPattern.meshCountDist 3 p 1 = 1 ∧
      (∀ {n k : ℕ}, 2 ≤ n → n - 2 < k → MeshPattern.meshCountDist n p k = 0) ∧
      (∀ {n : ℕ}, 2 ≤ n → MeshPattern.meshCountDist n p 0 =
        (n - 1) * MeshPattern.meshCountDist (n - 1) p 0 + MeshPattern.meshCountDist (n - 2) p 0) ∧
      (∀ {n : ℕ}, 4 ≤ n → ∀ k : ℕ, MeshPattern.meshCountDist n p (k + 1) =
        (n - 1) * MeshPattern.meshCountDist (n - 1) p (k + 1) +
          MeshPattern.meshCountDist (n - 1) p k +
          MeshPattern.meshCountDist (n - 2) p (k + 1) -
          MeshPattern.meshCountDist (n - 2) p k) ∧
      (∀ {n : ℕ}, 4 ≤ n → ∀ k : ℕ, (MeshPattern.meshCountDist n p k : ℤ) =
        (n - 1 : ℤ) * (MeshPattern.meshCountDist (n - 1) p k : ℤ) +
          (if k = 0 then 0 else (MeshPattern.meshCountDist (n - 1) p (k - 1) : ℤ) -
            (MeshPattern.meshCountDist (n - 2) p (k - 1) : ℤ)) +
          (MeshPattern.meshCountDist (n - 2) p k : ℤ)) := by
  simp_rw [← (MeshPattern.isEquidistributed_def pairA25.1 p).mp hp]
  rcases meshCountDist_pairA25_fst_small with ⟨_, h2, h30, h31, _⟩
  refine ⟨h2, h30, h31, fun {n k} hn hk ↦ ?_, fun hn ↦ meshCountDist_pairA25_fst_zero_recurrence hn,
    fun hn k ↦ meshCountDist_pairA25_fst_succ_recurrence hn k,
    fun hn k ↦ meshCountDist_pairA25_fst_recurrence_int hn k⟩
  rw [MeshPattern.meshCountDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _; have := (meshCount_pairA25_le_sub_two hn ω).1; omega

/-- Any mesh pattern `p` equidistributed with `pairA25.1` satisfies `univarPoly p 2 = 2`,
`univarPoly p 3 = x + 5`, `univarPoly p n = univarGenPoly p n` (`2 ≤ n`), and
`T_n(x) = (n + x - 1) T_{n-1}(x) + (1 - x) T_{n-2}(x)` (`4 ≤ n`). -/
theorem univarPoly_of_isEquidistributed_pairA25_fst {p : MeshPattern}
    (hp : MeshPattern.IsEquidistributed pairA25.1 p) :
    univarPoly p 2 = 2 ∧
      univarPoly p 3 = Polynomial.X + 5 ∧
      (∀ {n : ℕ}, 2 ≤ n → univarPoly p n = MeshPattern.univarGenPoly p n) ∧
      (∀ {n : ℕ}, 4 ≤ n → univarPoly p n =
        (Polynomial.C (n - 1 : ℤ) + Polynomial.X) * univarPoly p (n - 1) +
          (1 - Polynomial.X) * univarPoly p (n - 2)) := by
  simp_rw [← univarPoly_eq_of_isEquidistributed hp,
    ← MeshPattern.univarGenPoly_eq_of_isEquidistributed hp]
  exact ⟨univarPoly_pairA25_fst_two, univarPoly_pairA25_fst_three,
    fun hn ↦ univarPoly_eq_univarGenPoly hn fun ω ↦ (meshCount_pairA25_le_sub_two hn ω).1,
    fun hn ↦ univarPoly_pairA25_fst_recurrence hn⟩

/-- Every component `p ∈ {(antiPair i).1, (antiPair i).2}` across `A25`–`A32` (`24 ≤ i.val < 32`)
satisfies the common four-term univariate recurrence (`4 ≤ n`) and initial values `T_{2,0} = 2`,
`T_{3,0} = 5`, `T_{3,1} = 1`. -/
theorem meshCountDist_antiPair_24_to_31_recurrence {i : Fin 36} (hi1 : 24 ≤ i.val)
    (hi2 : i.val < 32) {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    MeshPattern.meshCountDist 2 p 0 = 2 ∧
      MeshPattern.meshCountDist 3 p 0 = 5 ∧
      MeshPattern.meshCountDist 3 p 1 = 1 ∧
      (∀ {n k : ℕ}, 2 ≤ n → n - 2 < k → MeshPattern.meshCountDist n p k = 0) ∧
      (∀ {n : ℕ}, 2 ≤ n → MeshPattern.meshCountDist n p 0 =
        (n - 1) * MeshPattern.meshCountDist (n - 1) p 0 + MeshPattern.meshCountDist (n - 2) p 0) ∧
      (∀ {n : ℕ}, 4 ≤ n → ∀ k : ℕ, MeshPattern.meshCountDist n p (k + 1) =
        (n - 1) * MeshPattern.meshCountDist (n - 1) p (k + 1) +
          MeshPattern.meshCountDist (n - 1) p k +
          MeshPattern.meshCountDist (n - 2) p (k + 1) -
          MeshPattern.meshCountDist (n - 2) p k) ∧
      (∀ {n : ℕ}, 4 ≤ n → ∀ k : ℕ, (MeshPattern.meshCountDist n p k : ℤ) =
        (n - 1 : ℤ) * (MeshPattern.meshCountDist (n - 1) p k : ℤ) +
          (if k = 0 then 0 else (MeshPattern.meshCountDist (n - 1) p (k - 1) : ℤ) -
            (MeshPattern.meshCountDist (n - 2) p (k - 1) : ℤ)) +
          (MeshPattern.meshCountDist (n - 2) p k : ℤ)) := by
  rcases isEquidistributed_pairA25_fst_antiPair_24_to_31 i hi1 hi2 with ⟨h1, h2⟩
  rcases hp with rfl | rfl <;> exact meshCountDist_of_isEquidistributed_pairA25_fst ‹_›

/-- Every component `p ∈ {(antiPair i).1, (antiPair i).2}` across `A25`–`A32` (`24 ≤ i.val < 32`)
satisfies `univarPoly p 2 = 2`, `univarPoly p 3 = x + 5`, `univarPoly p n = univarGenPoly p n`
(`2 ≤ n`), and `T_n(x) = (n + x - 1) T_{n-1}(x) + (1 - x) T_{n-2}(x)` (`4 ≤ n`). -/
theorem univarPoly_antiPair_24_to_31_recurrence {i : Fin 36} (hi1 : 24 ≤ i.val)
    (hi2 : i.val < 32) {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    univarPoly p 2 = 2 ∧
      univarPoly p 3 = Polynomial.X + 5 ∧
      (∀ {n : ℕ}, 2 ≤ n → univarPoly p n = MeshPattern.univarGenPoly p n) ∧
      (∀ {n : ℕ}, 4 ≤ n → univarPoly p n =
        (Polynomial.C (n - 1 : ℤ) + Polynomial.X) * univarPoly p (n - 1) +
          (1 - Polynomial.X) * univarPoly p (n - 2)) := by
  rcases isEquidistributed_pairA25_fst_antiPair_24_to_31 i hi1 hi2 with ⟨h1, h2⟩
  rcases hp with rfl | rfl <;> exact univarPoly_of_isEquidistributed_pairA25_fst ‹_›

end Papers.arxiv_2501_00357
