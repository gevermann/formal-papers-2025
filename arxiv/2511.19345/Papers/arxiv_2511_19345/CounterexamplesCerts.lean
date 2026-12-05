module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "An optimization-based approach to ranking
   aggregation with weak order outputs", arXiv:2511.19345, https://arxiv.org/abs/2511.19345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2511_19345.BranchAndBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# LP Dual and Branch-and-Bound Certificates for Counterexamples

This module houses the integer-scaled (`×100`) matrices (`ex4Mat`, `ex7Mat`), integer LP dual
witnesses, and kernel-checked (`decide +kernel`) optimality and lower-bound certificates used by
`Papers.arxiv_2511_19345.Counterexamples`.

## Main declarations

* `Papers.arxiv_2511_19345.ex4Mat`, `Papers.arxiv_2511_19345.ex4Mat_isNatPairOrder`,
  `Papers.arxiv_2511_19345.ex4_obopDist_ge_cert`,
  `Papers.arxiv_2511_19345.ex4_bucketIdx_le_iff_cert`,
  `Papers.arxiv_2511_19345.ex4TCU6_obopDist_ge_cert`,
  `Papers.arxiv_2511_19345.ex4Upper6`,
  `Papers.arxiv_2511_19345.ex4Trunc_subDual_ge_cert`,
  `Papers.arxiv_2511_19345.ex4TCU3_obopDist_ge_cert`,
  `Papers.arxiv_2511_19345.ex4TwoBkt3_obopDist_ge_cert`.
* `Papers.arxiv_2511_19345.ex7Mat`, `Papers.arxiv_2511_19345.ex7Mat_isNatPairOrder`,
  `Papers.arxiv_2511_19345.ex7_pBucket_ge_cert`.

## Source correspondence

* Supports exact verification of Examples 4 and 7 (`\label{ex:contraejemplo_top-k}`, L726–777;
  `\label{ex:ejemplo_B}`, L1638–1658) in `arXiv:2511.19345`, `main.tex`.

## Formalization Notes

None in this certificate module; see `Papers.arxiv_2511_19345.Counterexamples` for the `13.14`
vs. `26.26` erratum disproof (`main.tex:750`).
-/

namespace Papers.arxiv_2511_19345

open scoped Finset

public section

/-- Scaled (`×100`) integer pair order matrix of the 10-item TCU counterexample. -/
@[expose] def ex4Mat : Fin 10 → Fin 10 → ℕ
  | 0 => ![ 50,  82,  12,  77,   5,  91,  24,  80,  15,  76]
  | 1 => ![ 18,  50,  88,  22,  79,  10,   7,  95,  25,  79]
  | 2 => ![ 88,  12,  50,  81,  23,  90,  75,  14,   5,  83]
  | 3 => ![ 23,  78,  19,  50,  80,   0,  25,  85,  11,  97]
  | 4 => ![ 95,  21,  77,  20,  50,   8,  89,  76,   2,  75]
  | 5 => ![  9,  90,  10, 100,  92,  50,  78,  18,  84,  20]
  | 6 => ![ 76,  93,  25,  75,  11,  22,  50,  79,   9,  85]
  | 7 => ![ 20,   5,  86,  15,  24,  82,  21,  50,  77,  13]
  | 8 => ![ 85,  75,  95,  89,  98,  16,  91,  23,  50,  80]
  | 9 => ![ 24,  21,  17,   3,  25,  80,  15,  87,  20,  50]

private lemma ex4Mat_isNatPairOrder_bool : isNatPairOrderB 10 ex4Mat = true := by decide

theorem ex4Mat_isNatPairOrder : IsNatPairOrder ex4Mat :=
  isNatPairOrder_of_bool ex4Mat_isNatPairOrder_bool

private def ex4OptTrans : List (Fin 10 × Fin 10 × Fin 10 × ℕ) :=
  [ (0, 1, 2, 51), (0, 3, 4, 52), (0, 3, 6, 1), (0, 5, 4, 27), (0, 5, 6, 2), (0, 5, 8, 12),
    (1, 2, 3, 11), (1, 2, 6, 39), (1, 4, 0, 27), (1, 4, 6, 32), (1, 7, 5, 59), (2, 0, 1, 14),
    (2, 3, 4, 6), (2, 5, 8, 48), (2, 6, 1, 39), (2, 9, 4, 1), (2, 9, 7, 45), (3, 4, 0, 7),
    (3, 4, 2, 23), (3, 9, 5, 84), (4, 0, 5, 14), (4, 2, 5, 53), (4, 6, 1, 17), (4, 6, 3, 21),
    (4, 7, 8, 90), (5, 3, 7, 29), (5, 3, 9, 15), (5, 4, 0, 46), (5, 4, 2, 23), (5, 6, 0, 19),
    (5, 6, 9, 6), (5, 8, 2, 38), (6, 0, 5, 11), (6, 1, 4, 42), (6, 1, 8, 1), (6, 3, 4, 13),
    (7, 2, 0, 8), (7, 2, 6, 15), (7, 2, 9, 47), (7, 5, 3, 39), (7, 5, 4, 3), (7, 8, 0, 11),
    (8, 0, 5, 35), (8, 0, 7, 9), (9, 5, 3, 16), (9, 5, 8, 1), (9, 7, 2, 31) ]

private def ex4Expected : Fin 10 → Fin 10 → Bool :=
  fun r s ↦ decide ((![4, 6, 3, 5, 2, 0, 3, 8, 1, 7] : Fin 10 → Fin 9) r ≤
    (![4, 6, 3, 5, 2, 0, 3, 8, 1, 7] : Fin 10 → Fin 9) s)

private theorem ex4Opt_checkDualStrict :
    checkDualStrict ex4Mat [] ex4OptTrans 2626 ex4Expected [(6, 2)] = true := by
  decide +kernel

theorem ex4_obopDist_ge_cert (B : BucketOrder 10) :
    (2626 : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix ex4Mat) := by
  have hcheck : checkDual ex4Mat [] ex4OptTrans 2626 = true :=
    (Eq.mp (Bool.and_eq_true _ _) ex4Opt_checkDualStrict).1
  have h := obopDist_ge_of_checkDual ex4Mat_isNatPairOrder [] ex4OptTrans 2626 hcheck B
  norm_num at h ⊢
  exact h

theorem ex4_bucketIdx_le_iff_cert {B : BucketOrder 10}
    (hle : obopDist B.bucketMatrix (scaledMatrix ex4Mat) ≤ (2626 : ℝ) / 100)
    {r s : Fin 10} (hrs : r ≠ s) (hnot : (r, s) ∉ ([(6, 2)] : List (Fin 10 × Fin 10))) :
    B.bucketIdx r ≤ B.bucketIdx s ↔
      (![4, 6, 3, 5, 2, 0, 3, 8, 1, 7] : Fin 10 → Fin 9) r ≤
        (![4, 6, 3, 5, 2, 0, 3, 8, 1, 7] : Fin 10 → Fin 9) s := by
  have hle' : obopDist B.bucketMatrix (scaledMatrix ex4Mat) ≤ ((2626 : ℤ) : ℝ) / 100 := by
    norm_num at hle ⊢
    exact hle
  rw [bucketIdx_le_iff_of_checkDualStrict ex4Mat_isNatPairOrder [] ex4OptTrans 2626
    ex4Expected [(6, 2)] ex4Opt_checkDualStrict hle' hrs hnot]
  exact decide_eq_true_iff

private def ex4TCU6Certs :
    List (ℕ × List (Fin 6 × Fin 6 × ℕ) × List (Fin 6 × Fin 6 × Fin 6 × ℕ)) := [
  (523, [], [(1, 0, 2, 56), (4, 5, 1, 4)]),
  (643, [],
    [ (0, 3, 2, 8), (0, 3, 5, 40), (1, 2, 0, 24), (2, 0, 3, 16), (2, 4, 1, 20), (3, 2, 0, 60),
      (4, 1, 2, 36), (5, 0, 3, 36) ]),
  (645, [], [(0, 2, 4, 72), (2, 4, 0, 8), (2, 4, 1, 20), (4, 0, 2, 28), (4, 1, 2, 8)]),
  (649, [],
    [ (0, 2, 4, 72), (1, 3, 5, 44), (1, 4, 0, 52), (2, 4, 0, 16), (3, 0, 1, 4), (3, 5, 1, 56) ]),
  (657, [], [(1, 2, 0, 52), (1, 3, 5, 40), (2, 0, 1, 4), (3, 5, 1, 60)]),
  (673, [], [(1, 2, 0, 4), (2, 3, 1, 24)]),
  (705, [], [(1, 2, 0, 12), (1, 4, 5, 40), (2, 3, 1, 24), (4, 5, 1, 60), (5, 1, 4, 36)]),
  (526, [], [(1, 0, 2, 4), (4, 5, 1, 4), (5, 0, 4, 8)]),
  (646, [],
    [ (0, 1, 2, 4), (0, 3, 2, 36), (1, 2, 0, 8), (2, 0, 3, 28), (2, 4, 1, 20), (3, 2, 0, 64),
      (5, 0, 3, 36) ]),
  (538, [], [(1, 0, 4, 28), (5, 0, 4, 8)]),
  (586, [], [(3, 2, 0, 52)]),
  (650, [],
    [ (0, 3, 2, 28), (1, 3, 2, 8), (1, 3, 5, 40), (2, 0, 3, 36), (2, 1, 3, 32), (3, 2, 0, 64),
      (3, 5, 1, 60), (5, 0, 3, 36) ]),
  (658, [],
    [ (0, 3, 4, 4), (1, 3, 5, 40), (3, 4, 0, 64), (3, 5, 1, 60), (4, 0, 3, 12), (5, 0, 3, 36) ]),
  (674, [], [(0, 2, 3, 28), (1, 2, 3, 8), (2, 3, 0, 8), (2, 3, 1, 24), (3, 4, 2, 20)]),
  (706, [],
    [ (1, 4, 5, 40), (2, 3, 0, 8), (2, 3, 1, 24), (4, 3, 0, 64), (4, 5, 1, 60), (5, 0, 4, 36) ]),
  (652, [], [(0, 3, 2, 28), (1, 2, 4, 72), (3, 2, 0, 64), (5, 0, 3, 36)]),
  (660, [], [(0, 3, 5, 40), (3, 5, 0, 36), (5, 0, 3, 36)]),
  (708, [], [(0, 4, 5, 4), (2, 3, 0, 8), (3, 0, 1, 16), (4, 3, 0, 64), (5, 0, 4, 36)]),
  (664, [], [(1, 2, 4, 72), (2, 3, 1, 4), (2, 3, 5, 80), (2, 4, 1, 28), (5, 0, 3, 36)]),
  (680, [], [(1, 2, 4, 72), (2, 4, 1, 20)]),
  (712, [], [(1, 2, 4, 60), (2, 4, 1, 40), (4, 3, 0, 64), (4, 3, 2, 36), (5, 0, 4, 36)]),
  (688, [], [(1, 2, 4, 4)]),
  (720, [], [(1, 2, 4, 60), (2, 3, 1, 12), (2, 4, 1, 40), (5, 0, 4, 36)]),
  (736, [], [(2, 3, 1, 20)])
]

private theorem ex4TCU6_check :
    checkTCUTailsWithDuals ex4Mat 2890 ex4TCU6Certs = true := by decide +kernel

theorem ex4TCU6_obopDist_ge_cert {B : BucketOrder 10} (hB : B.HasTailSize 6) :
    (2890 : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix ex4Mat) := by
  have h := tcu_obopDist_ge_of_checkTCUTailsWithDuals ex4Mat_isNatPairOrder 2890
    ex4TCU6Certs ex4TCU6_check hB
  norm_num at h ⊢
  exact h

/-- Ordered upper-6 item embedding into `Fin 10` avoiding `{2, 4, 8, 10}`. -/
@[expose] def ex4Upper6 : Fin 6 → Fin 10 := ![0, 2, 4, 5, 6, 8]

private def ex4TruncTrans : List (Fin 6 × Fin 6 × Fin 6 × ℕ) :=
  [ (0, 3, 2, 44), (0, 3, 4, 4), (1, 3, 2, 8), (1, 3, 5, 40), (2, 0, 3, 52), (2, 1, 3, 16),
    (3, 2, 0, 48), (3, 4, 0, 16), (3, 5, 1, 60), (5, 1, 3, 36) ]

private theorem ex4Trunc_subDual_check :
    checkDual (subMatrix ex4Mat ex4Upper6) [] ex4TruncTrans 716 = true := by decide

theorem ex4Trunc_subDual_ge_cert (hsub : IsNatPairOrder (subMatrix ex4Mat ex4Upper6))
    (B : BucketOrder 6) :
    (716 : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix (subMatrix ex4Mat ex4Upper6)) := by
  have h := obopDist_ge_of_checkDual hsub [] ex4TruncTrans 716 ex4Trunc_subDual_check B
  norm_num at h ⊢
  exact h

private theorem ex4TCU3_check : checkTCUTails3 ex4Mat 3010 = true := by decide +kernel

theorem ex4TCU3_obopDist_ge_cert {B : BucketOrder 10} (hB : B.HasTailSize 3) :
    (3010 : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix ex4Mat) := by
  exact_mod_cast tcu3_obopDist_ge_of_check ex4Mat_isNatPairOrder 3010 ex4TCU3_check hB

private theorem ex4TwoBkt3_check : checkTwoBucketSizes ex4Mat 3 3138 = true := by decide +kernel

theorem ex4TwoBkt3_obopDist_ge_cert {B : BucketOrder 10}
    (hnum : B.numBuckets = 2) (hcard0 : #(B.buckets ⟨0, by omega⟩) = 3) :
    (3138 : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix ex4Mat) := by
  exact_mod_cast twoBucketSizes_obopDist_ge_of_check ex4Mat_isNatPairOrder ex4TwoBkt3_check
    hnum hcard0

/-- Scaled (`×100`) integer pair order matrix of the 4-item non-unimodality example. -/
@[expose] def ex7Mat : Fin 4 → Fin 4 → ℕ
  | 0 => ![50, 55, 90, 100]
  | 1 => ![45, 50, 20,  80]
  | 2 => ![10, 80, 50,  65]
  | 3 => ![ 0, 20, 35,  50]

private lemma ex7Mat_isNatPairOrder_bool : isNatPairOrderB 4 ex7Mat = true := by decide

theorem ex7Mat_isNatPairOrder : IsNatPairOrder ex7Mat :=
  isNatPairOrder_of_bool ex7Mat_isNatPairOrder_bool

private theorem ex7P1_bnb : checkPBucketBnB ex7Mat 1 340 = true := by decide
private theorem ex7P2_bnb : checkPBucketBnB ex7Mat 2 260 = true := by decide
private theorem ex7P3_bnb : checkPBucketBnB ex7Mat 3 280 = true := by decide
private theorem ex7P4_bnb : checkPBucketBnB ex7Mat 4 260 = true := by decide

theorem ex7_pBucket_ge_cert {p target : ℕ}
    (hp : (p = 1 ∧ target = 340) ∨ (p = 2 ∧ target = 260) ∨
      (p = 3 ∧ target = 280) ∨ (p = 4 ∧ target = 260))
    {B : BucketOrder 4} (hB : B.numBuckets = p) :
    (target : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix ex7Mat) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact_mod_cast pBucket_obopDist_ge_of_checkBnB ex7Mat_isNatPairOrder ex7P1_bnb hB
  · exact_mod_cast pBucket_obopDist_ge_of_checkBnB ex7Mat_isNatPairOrder ex7P2_bnb hB
  · exact_mod_cast pBucket_obopDist_ge_of_checkBnB ex7Mat_isNatPairOrder ex7P3_bnb hB
  · exact_mod_cast pBucket_obopDist_ge_of_checkBnB ex7Mat_isNatPairOrder ex7P4_bnb hB

end

end Papers.arxiv_2511_19345
