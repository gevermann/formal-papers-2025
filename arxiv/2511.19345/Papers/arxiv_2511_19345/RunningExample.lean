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
public import Papers.arxiv_2511_19345.RunningExampleCerts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Running Example Verification (`ex:ejemplo_1`, `ex:ejemplo_2`, `ex:ejemplo_6`, `ex:ejemplo_8`)

Exact formal verification of the 8-item running example throughout `arXiv:2511.19345`:
unconstrained OBOP optimality and uniqueness (`ex:ejemplo_1`), fixed-`p`, equal-size, and
prescribed-size OBOP optima (`ex:ejemplo_2`), Tail-Collapsed Upper-`k` OBOP optima (`ex:ejemplo_6`),
and balanced half-proportion Fair OBOP optimality, uniqueness, and infeasibility of the
unconstrained optimum (`ex:ejemplo_8`), built on `ex1Mat`, `ex1C`, and verified certificates from
`Papers.arxiv_2511_19345.RunningExampleCerts`.

## Main declarations

* `Papers.arxiv_2511_19345.ex1Opt`, `Papers.arxiv_2511_19345.ex1Opt_isOBOPOptimal`,
  `Papers.arxiv_2511_19345.ex1Opt_unique`: Example 1 (`ex:ejemplo_1`).
* `Papers.arxiv_2511_19345.ex2P2`, `Papers.arxiv_2511_19345.ex2P5`,
  `Papers.arxiv_2511_19345.ex2Eq24`, `Papers.arxiv_2511_19345.ex2Eq42`,
  `Papers.arxiv_2511_19345.ex2Q134`, `Papers.arxiv_2511_19345.ex2Q1223`,
  `Papers.arxiv_2511_19345.ex2P4_isPBucketOBOPOptimal`,
  `Papers.arxiv_2511_19345.ex2Q2312_isPrescribedSizeOBOPOptimal`: Example 2 (`ex:ejemplo_2`).
* `Papers.arxiv_2511_19345.ex3K4`, `Papers.arxiv_2511_19345.ex3K7`,
  `Papers.arxiv_2511_19345.ex3K6_isTCUOBOPOptimal`: Example 3 (`ex:ejemplo_6`).
* `Papers.arxiv_2511_19345.ex6Groups`, `Papers.arxiv_2511_19345.ex6Opt`,
  `Papers.arxiv_2511_19345.ex6Opt_isFairOBOPOptimal`,
  `Papers.arxiv_2511_19345.ex6Opt_unique`,
  `Papers.arxiv_2511_19345.ex1Opt_not_fair`: Example 6 (`ex:ejemplo_8`).

## Source correspondence

* `arXiv:2511.19345`, `main.tex`: Example 1 (`\label{ex:ejemplo_1}`, L462–482),
  Example 2 (`\label{ex:ejemplo_2}`, L647–671), Example 3 (`\label{ex:ejemplo_6}`, L714–722),
  and Example 6 (`\label{ex:ejemplo_8}`, L934–946).

## Formalization Notes

None in the examples verified in this module.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

private lemma ofSurjective_blocks {n p : ℕ} (idx : Fin n → Fin p)
    (hsurj : Function.Surjective idx) (q : Fin p → ℕ)
    (hq : ∀ u : Fin p, #(Finset.univ.filter fun r : Fin n ↦ idx r = u) = q u) :
    (BucketOrder.ofSurjective idx hsurj).toComposition.blocks = List.ofFn q := by
  rw [BucketOrder.blocks_toComposition_eq_ofFn_iff]
  refine ⟨rfl, fun u ↦ ?_⟩
  let u' : Fin p := ⟨u.1, u.2⟩
  change #((BucketOrder.ofSurjective idx hsurj).buckets u') = q u'
  rw [BucketOrder.buckets_ofSurjective]
  exact hq u'

private lemma ofSurjective_equalSizeRep {n p q : ℕ} (idx : Fin n → Fin p)
    (hsurj : Function.Surjective idx)
    (hq : ∀ u : Fin p, #(Finset.univ.filter fun r : Fin n ↦ idx r = u) = q) :
    ∃ alpha beta,
      IsEqualSizeRepFeasible p q (BucketOrder.ofSurjective idx hsurj).toWeakOrderMatrix
        alpha beta := by
  rw [BucketOrder.exists_isEqualSizeRepFeasible_iff]
  refine ⟨rfl, fun u ↦ ?_⟩
  let u' : Fin p := ⟨u.1, u.2⟩
  change #((BucketOrder.ofSurjective idx hsurj).buckets u') = q
  rw [BucketOrder.buckets_ofSurjective]
  exact hq u'

private lemma ofSurjective_hasTailSize {n p k : ℕ} (hp : 0 < p) (idx : Fin n → Fin p)
    (hsurj : Function.Surjective idx)
    (ht : #(Finset.univ.filter fun r : Fin n ↦ (idx r : ℕ) + 1 = p) = n - k) :
    (BucketOrder.ofSurjective idx hsurj).HasTailSize k := by
  refine BucketOrder.hasTailSize_iff.2 ⟨by simp [hp], ?_⟩
  have hlast : (BucketOrder.ofSurjective idx hsurj).lastBucket (by simp [hp]) =
      Finset.univ.filter fun r : Fin n ↦ (idx r : ℕ) + 1 = p := by
    ext r
    simp only [BucketOrder.mem_lastBucket_iff, BucketOrder.bucketIdx_ofSurjective,
      BucketOrder.numBuckets_ofSurjective, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hlast]
  exact ht

/-! ### Example 1 (`ex:ejemplo_1`): Unconstrained OBOP optimality and uniqueness -/

private def ex1OptIdx : Fin 8 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 1 | 7 => 2

private lemma ex1OptIdx_surj : Function.Surjective ex1OptIdx := fun u ↦ by
  fin_cases u
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨4, rfl⟩

/-- Optimal bucket order `1 3 | 2 4 7 | 8 | 5 6` for Example 1 (`ex:ejemplo_1`). -/
def ex1Opt : BucketOrder 8 := BucketOrder.ofSurjective ex1OptIdx ex1OptIdx_surj

@[simp] theorem ex1Opt_numBuckets : ex1Opt.numBuckets = 4 := by rfl

private lemma ex1Opt_bucketIdx (r : Fin 8) : ex1Opt.bucketIdx r = ex1OptIdx r :=
  BucketOrder.bucketIdx_ofSurjective ex1OptIdx ex1OptIdx_surj r

private lemma ex1Opt_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex1OptIdx r : ℕ)) = 1078 := by decide

theorem ex1Opt_obopDist : obopDist ex1Opt.bucketMatrix ex1C = 10.78 := by
  rw [ex1C_def, ex1Opt, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex1Opt_natCost]
  norm_num

theorem ex1Opt_isOBOPOptimal : IsOBOPOptimal ex1C ex1Opt := by
  rw [isOBOPOptimal_iff]
  intro B'
  rw [ex1Opt_obopDist, ex1C_def]
  have hlb := obopDist_ge_of_checkDual ex1Mat_isNatPairOrder [] ex1StrictTrans 1078
    ex1_checkDual B'
  linarith

theorem ex1Opt_unique : ∀ B : BucketOrder 8, IsOBOPOptimal ex1C B → B = ex1Opt := by
  intro B hopt
  have hle : obopDist B.bucketMatrix (scaledMatrix ex1Mat) ≤ (1078 : ℝ) / 100 := by
    have h1 := (isOBOPOptimal_iff.1 hopt) ex1Opt
    rw [ex1Opt_obopDist, ex1C_def] at h1
    linarith
  have hcmp : ∀ r s : Fin 8,
      ((![0, 1, 0, 1, 3, 3, 1, 2] : Fin 8 → ℕ) r ≤
        (![0, 1, 0, 1, 3, 3, 1, 2] : Fin 8 → ℕ) s ↔ ex1OptIdx r ≤ ex1OptIdx s) := by decide
  refine BucketOrder.eq_of_bucketIdx_le_iff fun r s ↦ ?_
  by_cases hrs : r = s
  · subst hrs; simp
  · rw [bucketIdx_le_iff_of_checkDualStrict ex1Mat_isNatPairOrder [] ex1StrictTrans 1078
      ex1Expected [] ex1_checkDualStrict hle hrs (by simp), ex1Opt_bucketIdx r,
      ex1Opt_bucketIdx s, ex1Expected_iff]
    exact hcmp r s

/-! ### Example 2 (`ex:ejemplo_2`): Fixed-`p`, equal-size, and prescribed-size OBOP -/

private def ex2P2Idx : Fin 8 → Fin 2
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 0 | 7 => 1

private lemma ex2P2Idx_surj : Function.Surjective ex2P2Idx := fun u ↦ by
  fin_cases u
  · exact ⟨0, rfl⟩
  · exact ⟨4, rfl⟩

/-- Optimal `2`-bucket order `1 2 3 4 7 | 5 6 8` (`ex:ejemplo_2`). -/
def ex2P2 : BucketOrder 8 := BucketOrder.ofSurjective ex2P2Idx ex2P2Idx_surj

private lemma ex2P2_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex2P2Idx r : ℕ)) = 1214 := by decide

theorem ex2P2_obopDist : obopDist ex2P2.bucketMatrix ex1C = 12.14 := by
  rw [ex1C_def, ex2P2, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex2P2_natCost]
  norm_num

theorem ex2P2_isPBucketOBOPOptimal : IsPBucketOBOPOptimal ex1C 2 ex2P2 := by
  rw [isPBucketOBOPOptimal_iff]
  refine ⟨rfl, fun B' hB' ↦ ?_⟩
  rw [ex2P2_obopDist, ex1C_def]
  have hlb := pBucket_obopDist_ge_of_checkBnB ex1Mat_isNatPairOrder ex2P2_checkBnB hB'
  linarith

private def ex2P5Idx : Fin 8 → Fin 5
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | 6 => 1 | 7 => 3

private lemma ex2P5Idx_surj : Function.Surjective ex2P5Idx := fun u ↦ by
  fin_cases u
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨4, rfl⟩

/-- Optimal `5`-bucket order `1 3 | 4 7 | 2 | 8 | 5 6` (`ex:ejemplo_2`). -/
def ex2P5 : BucketOrder 8 := BucketOrder.ofSurjective ex2P5Idx ex2P5Idx_surj

private lemma ex2P5_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex2P5Idx r : ℕ)) = 1134 := by decide

theorem ex2P5_obopDist : obopDist ex2P5.bucketMatrix ex1C = 11.34 := by
  rw [ex1C_def, ex2P5, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex2P5_natCost]
  norm_num

theorem ex2P5_isPBucketOBOPOptimal : IsPBucketOBOPOptimal ex1C 5 ex2P5 := by
  rw [isPBucketOBOPOptimal_iff]
  refine ⟨rfl, fun B' hB' ↦ ?_⟩
  rw [ex2P5_obopDist, ex1C_def]
  have hlb := pBucket_obopDist_ge_of_checkBnB ex1Mat_isNatPairOrder ex2P5_checkBnB hB'
  linarith

theorem ex2P4_isPBucketOBOPOptimal : IsPBucketOBOPOptimal ex1C 4 ex1Opt := by
  rw [isPBucketOBOPOptimal_iff]
  exact ⟨ex1Opt_numBuckets, fun B' _ ↦ isOBOPOptimal_iff.1 ex1Opt_isOBOPOptimal B'⟩

private def ex2Eq24Idx : Fin 8 → Fin 2
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 0 | 7 => 1

private lemma ex2Eq24Idx_surj : Function.Surjective ex2Eq24Idx := fun u ↦ by
  fin_cases u
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Optimal equal-size `(4, 4)` bucket order `1 3 4 7 | 2 5 6 8` (`ex:ejemplo_2`). -/
def ex2Eq24 : BucketOrder 8 := BucketOrder.ofSurjective ex2Eq24Idx ex2Eq24Idx_surj

private lemma ex2Eq24_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex2Eq24Idx r : ℕ)) = 1314 := by decide

theorem ex2Eq24_obopDist : obopDist ex2Eq24.bucketMatrix ex1C = 13.14 := by
  rw [ex1C_def, ex2Eq24, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex2Eq24_natCost]
  norm_num

private lemma ex2Eq24_blocks : ex2Eq24.toComposition.blocks = List.ofFn ![4, 4] :=
  ofSurjective_blocks ex2Eq24Idx ex2Eq24Idx_surj ![4, 4] fun u ↦ by fin_cases u <;> decide

theorem ex2Eq24_isPrescribedSizeOBOPOptimal :
    IsPrescribedSizeOBOPOptimal ex1C ![4, 4] ex2Eq24 := by
  rw [isPrescribedSizeOBOPOptimal_iff]
  refine ⟨ex2Eq24_blocks, fun B' hB' ↦ ?_⟩
  have hlist : List.ofFn (![4, 4] : Fin 2 → ℕ) = [4, 4] := by decide
  rw [hlist] at hB'
  rw [ex2Eq24_obopDist, ex1C_def]
  have hlb := sizes_obopDist_ge_of_checkBnB ex1Mat_isNatPairOrder ex2Eq24_checkSizes hB'
  linarith

theorem ex2Eq24_exists_isEqualSizeRepFeasible :
    ∃ alpha beta, IsEqualSizeRepFeasible 2 4 ex2Eq24.toWeakOrderMatrix alpha beta :=
  ofSurjective_equalSizeRep ex2Eq24Idx ex2Eq24Idx_surj fun u ↦ by fin_cases u <;> decide

private def ex2Eq42Idx : Fin 8 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 1 | 7 => 2

private lemma ex2Eq42Idx_surj : Function.Surjective ex2Eq42Idx := fun u ↦ by
  fin_cases u
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨4, rfl⟩

/-- Optimal equal-size `(2, 2, 2, 2)` bucket order `1 3 | 4 7 | 2 8 | 5 6` (`ex:ejemplo_2`). -/
def ex2Eq42 : BucketOrder 8 := BucketOrder.ofSurjective ex2Eq42Idx ex2Eq42Idx_surj

private lemma ex2Eq42_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex2Eq42Idx r : ℕ)) = 1146 := by decide

theorem ex2Eq42_obopDist : obopDist ex2Eq42.bucketMatrix ex1C = 11.46 := by
  rw [ex1C_def, ex2Eq42, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex2Eq42_natCost]
  norm_num

private lemma ex2Eq42_blocks : ex2Eq42.toComposition.blocks = List.ofFn ![2, 2, 2, 2] :=
  ofSurjective_blocks ex2Eq42Idx ex2Eq42Idx_surj ![2, 2, 2, 2] fun u ↦ by fin_cases u <;> decide

theorem ex2Eq42_isPrescribedSizeOBOPOptimal :
    IsPrescribedSizeOBOPOptimal ex1C ![2, 2, 2, 2] ex2Eq42 := by
  rw [isPrescribedSizeOBOPOptimal_iff]
  refine ⟨ex2Eq42_blocks, fun B' hB' ↦ ?_⟩
  have hlist : List.ofFn (![2, 2, 2, 2] : Fin 4 → ℕ) = [2, 2, 2, 2] := by decide
  rw [hlist] at hB'
  rw [ex2Eq42_obopDist, ex1C_def]
  have hlb := sizes_obopDist_ge_of_checkBnB ex1Mat_isNatPairOrder ex2Eq42_checkSizes hB'
  linarith

theorem ex2Eq42_exists_isEqualSizeRepFeasible :
    ∃ alpha beta, IsEqualSizeRepFeasible 4 2 ex2Eq42.toWeakOrderMatrix alpha beta :=
  ofSurjective_equalSizeRep ex2Eq42Idx ex2Eq42Idx_surj fun u ↦ by fin_cases u <;> decide

private def ex2Q134Idx : Fin 8 → Fin 3
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 2

private lemma ex2Q134Idx_surj : Function.Surjective ex2Q134Idx := fun u ↦ by
  fin_cases u
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Optimal prescribed-size `(1, 3, 4)` bucket order `3 | 1 4 7 | 2 5 6 8` (`ex:ejemplo_2`). -/
def ex2Q134 : BucketOrder 8 := BucketOrder.ofSurjective ex2Q134Idx ex2Q134Idx_surj

private lemma ex2Q134_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex2Q134Idx r : ℕ)) = 1366 := by decide

theorem ex2Q134_obopDist : obopDist ex2Q134.bucketMatrix ex1C = 13.66 := by
  rw [ex1C_def, ex2Q134, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex2Q134_natCost]
  norm_num

private lemma ex2Q134_blocks : ex2Q134.toComposition.blocks = List.ofFn ![1, 3, 4] :=
  ofSurjective_blocks ex2Q134Idx ex2Q134Idx_surj ![1, 3, 4] fun u ↦ by fin_cases u <;> decide

theorem ex2Q134_isPrescribedSizeOBOPOptimal :
    IsPrescribedSizeOBOPOptimal ex1C ![1, 3, 4] ex2Q134 := by
  rw [isPrescribedSizeOBOPOptimal_iff]
  refine ⟨ex2Q134_blocks, fun B' hB' ↦ ?_⟩
  have hlist : List.ofFn (![1, 3, 4] : Fin 3 → ℕ) = [1, 3, 4] := by decide
  rw [hlist] at hB'
  rw [ex2Q134_obopDist, ex1C_def]
  have hlb := sizes_obopDist_ge_of_checkBnB ex1Mat_isNatPairOrder ex2Q134_checkSizes hB'
  linarith

private def ex2Q1223Idx : Fin 8 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 2 | 7 => 3

private lemma ex2Q1223Idx_surj : Function.Surjective ex2Q1223Idx := fun u ↦ by
  fin_cases u
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨4, rfl⟩

/-- Optimal prescribed-size `(1, 2, 2, 3)` bucket order `3 | 1 4 | 2 7 | 5 6 8` (`ex:ejemplo_2`). -/
def ex2Q1223 : BucketOrder 8 := BucketOrder.ofSurjective ex2Q1223Idx ex2Q1223Idx_surj

private lemma ex2Q1223_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex2Q1223Idx r : ℕ)) = 1378 := by decide

theorem ex2Q1223_obopDist : obopDist ex2Q1223.bucketMatrix ex1C = 13.78 := by
  rw [ex1C_def, ex2Q1223, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder,
    ex2Q1223_natCost]
  norm_num

private lemma ex2Q1223_blocks : ex2Q1223.toComposition.blocks = List.ofFn ![1, 2, 2, 3] :=
  ofSurjective_blocks ex2Q1223Idx ex2Q1223Idx_surj ![1, 2, 2, 3] fun u ↦ by fin_cases u <;> decide

theorem ex2Q1223_isPrescribedSizeOBOPOptimal :
    IsPrescribedSizeOBOPOptimal ex1C ![1, 2, 2, 3] ex2Q1223 := by
  rw [isPrescribedSizeOBOPOptimal_iff]
  refine ⟨ex2Q1223_blocks, fun B' hB' ↦ ?_⟩
  have hlist : List.ofFn (![1, 2, 2, 3] : Fin 4 → ℕ) = [1, 2, 2, 3] := by decide
  rw [hlist] at hB'
  rw [ex2Q1223_obopDist, ex1C_def]
  have hlb := sizes_obopDist_ge_of_checkBnB ex1Mat_isNatPairOrder ex2Q1223_checkSizes hB'
  linarith

private lemma ex1Opt_blocks : ex1Opt.toComposition.blocks = List.ofFn ![2, 3, 1, 2] :=
  ofSurjective_blocks ex1OptIdx ex1OptIdx_surj ![2, 3, 1, 2] fun u ↦ by fin_cases u <;> decide

theorem ex2Q2312_isPrescribedSizeOBOPOptimal :
    IsPrescribedSizeOBOPOptimal ex1C ![2, 3, 1, 2] ex1Opt := by
  rw [isPrescribedSizeOBOPOptimal_iff]
  exact ⟨ex1Opt_blocks, fun B' _ ↦ isOBOPOptimal_iff.1 ex1Opt_isOBOPOptimal B'⟩

/-! ### Example 3 (`ex:ejemplo_6`): Tail-Collapsed Upper-`k` OBOP -/

private def ex3K4Idx : Fin 8 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 2

private lemma ex3K4Idx_surj : Function.Surjective ex3K4Idx := fun u ↦ by
  fin_cases u
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩

/-- Optimal TCU-`4` bucket order `1 3 | 4 7 || 2 5 6 8` (`ex:ejemplo_6`). -/
def ex3K4 : BucketOrder 8 := BucketOrder.ofSurjective ex3K4Idx ex3K4Idx_surj

private lemma ex3K4_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex3K4Idx r : ℕ)) = 1266 := by decide

theorem ex3K4_obopDist : obopDist ex3K4.bucketMatrix ex1C = 12.66 := by
  rw [ex1C_def, ex3K4, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex3K4_natCost]
  norm_num

private lemma ex3K4_hasTailSize : ex3K4.HasTailSize 4 :=
  ofSurjective_hasTailSize (by omega) ex3K4Idx ex3K4Idx_surj (by decide)

theorem ex3K4_isTCUOBOPOptimal : IsTCUOBOPOptimal ex1C 4 ex3K4 := by
  rw [isTCUOBOPOptimal_iff]
  refine ⟨ex3K4_hasTailSize, fun B' hB' ↦ ?_⟩
  rw [ex3K4_obopDist, ex1C_def]
  have hlb := tcu_obopDist_ge_of_checkTCUTailsWithDuals ex1Mat_isNatPairOrder 1266 ex3K4Certs
    ex3K4_checkTCU hB'
  linarith

private def ex3K7Idx : Fin 8 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 4 | 6 => 1 | 7 => 2

private lemma ex3K7Idx_surj : Function.Surjective ex3K7Idx := fun u ↦ by
  fin_cases u
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- Optimal TCU-`7` bucket order `1 3 | 2 4 7 | 8 | 5 || 6` (`ex:ejemplo_6`). -/
def ex3K7 : BucketOrder 8 := BucketOrder.ofSurjective ex3K7Idx ex3K7Idx_surj

private lemma ex3K7_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex3K7Idx r : ℕ)) = 1158 := by decide

theorem ex3K7_obopDist : obopDist ex3K7.bucketMatrix ex1C = 11.58 := by
  rw [ex1C_def, ex3K7, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex3K7_natCost]
  norm_num

private lemma ex3K7_hasTailSize : ex3K7.HasTailSize 7 :=
  ofSurjective_hasTailSize (by omega) ex3K7Idx ex3K7Idx_surj (by decide)

theorem ex3K7_isTCUOBOPOptimal : IsTCUOBOPOptimal ex1C 7 ex3K7 := by
  rw [isTCUOBOPOptimal_iff]
  refine ⟨ex3K7_hasTailSize, fun B' hB' ↦ ?_⟩
  rw [ex3K7_obopDist, ex1C_def]
  have hlb := tcu_obopDist_ge_of_checkTCUTailsWithDuals ex1Mat_isNatPairOrder 1158 ex3K7Certs
    ex3K7_checkTCU hB'
  linarith

theorem ex3K6_isTCUOBOPOptimal : IsTCUOBOPOptimal ex1C 6 ex1Opt := by
  have hpos : 0 < ex1Opt.numBuckets := by simp
  have hlast :
      ex1Opt.lastBucket hpos = Finset.univ.filter fun r : Fin 8 ↦ (ex1OptIdx r : ℕ) = 3 := by
    ext r
    simp only [BucketOrder.mem_lastBucket_iff, ex1Opt_numBuckets, ex1Opt_bucketIdx,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard : #(ex1Opt.lastBucket hpos) = 2 := by
    rw [hlast]; decide
  have hmain := (ex1Opt_isOBOPOptimal.isTCUOBOPOptimal_lastBucket hpos).1
  rwa [hcard] at hmain

/-! ### Example 6 (`ex:ejemplo_8`): Fair OBOP optimality, uniqueness, and infeasibility -/

/-- Disjoint balanced two-group partition `G₀ = {0, 2, 3, 7}`, `G₁ = {1, 4, 5, 6}`
(1-based `G₁ = {1, 3, 4, 8}`, `G₂ = {2, 5, 6, 7}` in `ex:ejemplo_8`). -/
def ex6Groups : Fin 2 → Finset (Fin 8)
  | 0 => {0, 2, 3, 7}
  | 1 => {1, 4, 5, 6}

@[simp] theorem ex6Groups_zero : ex6Groups 0 = {0, 2, 3, 7} := by rfl

@[simp] theorem ex6Groups_one : ex6Groups 1 = {1, 4, 5, 6} := by rfl

private lemma globalPropBounds_ex6Groups :
    globalPropBounds ex6Groups = fun (_ : Fin 2) (_ : Fin 8) ↦ (1 / 2 : ℝ) := by
  ext i ℓ
  fin_cases i <;> simp [globalPropBounds_apply] <;> norm_num

private def ex6OptIdx : Fin 8 → Fin 4
  | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 1 | 7 => 2

private lemma ex6OptIdx_surj : Function.Surjective ex6OptIdx := fun u ↦ by
  fin_cases u
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- Optimal Fair OBOP bucket order `3 | 1 2 4 7 | 5 8 | 6` (`ex:ejemplo_8`). -/
def ex6Opt : BucketOrder 8 := BucketOrder.ofSurjective ex6OptIdx ex6OptIdx_surj

private lemma ex6Opt_natCost :
    natCostOfIdx 8 ex1Mat (fun r ↦ (ex6OptIdx r : ℕ)) = 1186 := by decide

theorem ex6Opt_obopDist : obopDist ex6Opt.bucketMatrix ex1C = 11.86 := by
  rw [ex1C_def, ex6Opt, obopDist_ofSurjective_scaledMatrix ex1Mat_isNatPairOrder, ex6Opt_natCost]
  norm_num

private lemma half_floor_ceil_iff (t c : ℕ) :
    (⌊(1 / 2 : ℝ) * (t : ℝ)⌋ ≤ (c : ℤ) ∧ (c : ℤ) ≤ ⌈(1 / 2 : ℝ) * (t : ℝ)⌉) ↔
      (2 * c ≤ t + 1 ∧ t ≤ 2 * c + 1) := by
  rw [Int.floor_le_iff, Int.le_ceil_iff, Int.cast_natCast]
  constructor
  · rintro ⟨h1, h2⟩
    have ht1 : t < 2 * c + 2 := by exact_mod_cast (by linarith : (t : ℝ) < 2 * (c : ℝ) + 2)
    have hc1 : 2 * c < t + 2 := by exact_mod_cast (by linarith : 2 * (c : ℝ) < (t : ℝ) + 2)
    omega
  · rintro ⟨h1, h2⟩
    have htR : (t : ℝ) < 2 * (c : ℝ) + 2 := by exact_mod_cast (by omega : t < 2 * c + 2)
    have hcR : 2 * (c : ℝ) < (t : ℝ) + 2 := by exact_mod_cast (by omega : 2 * c < t + 2)
    exact ⟨by linarith, by linarith⟩

theorem ex6Opt_hasPrefixFairness :
    ex6Opt.HasPrefixFairness ex6Groups (globalPropBounds ex6Groups)
      (globalPropBounds ex6Groups) := by
  rw [globalPropBounds_ex6Groups, BucketOrder.hasPrefixFairness_iff]
  intro i ℓ
  rw [half_floor_ceil_iff, BucketOrder.prefixItems_def]
  dsimp only [ex6Opt]
  simp_rw [BucketOrder.bucketIdx_ofSurjective]
  fin_cases i <;> fin_cases ℓ <;> decide

private lemma finsetMask_ex6Groups_zero : finsetMask (ex6Groups 0) = 141 := by
  rw [finsetMask_def, ex6Groups_zero, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

theorem ex6Opt_isFairOBOPOptimal :
    IsFairOBOPOptimal ex1C ex6Groups (globalPropBounds ex6Groups)
      (globalPropBounds ex6Groups) ex6Opt := by
  rw [isFairOBOPOptimal_iff]
  refine ⟨ex6Opt_hasPrefixFairness, fun B' hB' ↦ ?_⟩
  rw [globalPropBounds_ex6Groups] at hB'
  have hchk : checkFairBnB ex1Mat (finsetMask (ex6Groups 0)) 1186 (some [4, 75, 144, 32]) = true :=
    finsetMask_ex6Groups_zero.symm ▸ ex6_checkFairBnB
  rw [ex6Opt_obopDist, ex1C_def]
  have hlb := fair_obopDist_ge_of_checkBnB ex1Mat_isNatPairOrder hchk hB'
  linarith

private lemma ex6Opt_masks_eq :
    ((List.finRange ex6Opt.numBuckets).map fun u ↦ finsetMask (ex6Opt.buckets u)) =
      [4, 75, 144, 32] := by
  change ((List.finRange 4).map fun u : Fin 4 ↦
      finsetMask ((BucketOrder.ofSurjective ex6OptIdx ex6OptIdx_surj).buckets u)) =
    [4, 75, 144, 32]
  have hb : ∀ u : Fin 4,
      finsetMask ((BucketOrder.ofSurjective ex6OptIdx ex6OptIdx_surj).buckets u) =
        maskOfPred 8 (fun r : Fin 8 ↦ decide (ex6OptIdx r = u)) := fun u ↦ by
    rw [BucketOrder.buckets_ofSurjective]
    have hfilt : (Finset.univ.filter fun r : Fin 8 ↦ ex6OptIdx r = u) =
        Finset.univ.filter fun r : Fin 8 ↦ decide (ex6OptIdx r = u) = true := by
      ext r; simp
    rw [hfilt, ← finsetMask_filter_lt_of_maskOfPred]
  simp_rw [hb]
  decide

theorem ex6Opt_unique :
    ∀ B : BucketOrder 8,
      IsFairOBOPOptimal ex1C ex6Groups (globalPropBounds ex6Groups)
        (globalPropBounds ex6Groups) B → B = ex6Opt := by
  intro B hopt
  rw [isFairOBOPOptimal_iff] at hopt
  have hfair : B.HasPrefixFairness ex6Groups (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) := by
    rw [← globalPropBounds_ex6Groups]
    exact hopt.1
  have hle : obopDist B.bucketMatrix (scaledMatrix ex1Mat) ≤ (1186 : ℝ) / 100 := by
    have h1 := hopt.2 ex6Opt ex6Opt_hasPrefixFairness
    rw [ex6Opt_obopDist, ex1C_def] at h1
    linarith
  have hchk : checkFairBnB ex1Mat (finsetMask (ex6Groups 0)) 1186 (some [4, 75, 144, 32]) = true :=
    finsetMask_ex6Groups_zero.symm ▸ ex6_checkFairBnB
  have hseq := fair_unique_of_checkBnB ex1Mat_isNatPairOrder hchk hfair hle
  exact BucketOrder.eq_of_finsetMask_map_eq (hseq.trans ex6Opt_masks_eq.symm)

theorem ex1Opt_not_fair :
    ¬ ex1Opt.HasPrefixFairness ex6Groups (globalPropBounds ex6Groups)
      (globalPropBounds ex6Groups) := by
  intro hfair
  rw [globalPropBounds_ex6Groups, BucketOrder.hasPrefixFairness_iff] at hfair
  have h00 := (half_floor_ceil_iff _ _).1 (hfair 0 0)
  have ht : #(ex1Opt.prefixItems 0) = 2 := by
    rw [BucketOrder.prefixItems_def]
    dsimp only [ex1Opt]
    simp_rw [BucketOrder.bucketIdx_ofSurjective]
    decide
  have hc : #(ex1Opt.prefixItems 0 ∩ ex6Groups 0) = 2 := by
    rw [BucketOrder.prefixItems_def]
    dsimp only [ex1Opt, ex6Groups]
    simp_rw [BucketOrder.bucketIdx_ofSurjective]
    decide
  omega

end

end Papers.arxiv_2511_19345
