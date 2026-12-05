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
public import Papers.arxiv_2511_19345.CounterexamplesCerts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Counterexamples, Errata Disproofs, and Non-Unimodality

This module formalizes Examples 4, 5, and 7 from `arXiv:2511.19345`:
- Example 4 (`ex:contraejemplo_top-k`, `main.tex:726–777`): a 10-item OBOP instance with exactly
  two unconstrained optimal bucket orders (`ex4Opt1`, `ex4Opt2`) both attaining objective `26.26`
  (disproving and sharply repairing the source value `13.14` at `main.tex:750`), strict
  suboptimality of truncating optimal OBOP orders (`29.1`) relative to TCU-`6` OBOP (`28.9`), and
  strict separation between TCU-`3` OBOP (`30.1`), 2-bucket prescribed-size `(3, 7)` OBOP
  (`31.38`), and coarsening an unconstrained OBOP optimum (`32.06`).
- Example 5 (`main.tex:808–834`): a 6-item fairness illustration demonstrating why floor/ceiling
  rounding is necessary for odd-cardinality prefixes and why cumulative prefix fairness prevents
  postponing a protected group across singleton buckets.
- Example 7 (`ex:ejemplo_B`, `main.tex:1638–1658`): a 4-item OBOP instance with optimal bucket
  counts `{2, 4}` (value `2.60`) and suboptimal `p = 3` (`2.80`) and `p = 1` (`3.40`), showing
  non-unimodality and non-consecutiveness of optimal bucket counts.

## Main declarations

* `Papers.arxiv_2511_19345.ex4C`, `Papers.arxiv_2511_19345.ex4Opt1`,
  `Papers.arxiv_2511_19345.ex4Opt2`,
  `Papers.arxiv_2511_19345.ex4_claimed_value_false`,
  `Papers.arxiv_2511_19345.ex4_all_optima`,
  `Papers.arxiv_2511_19345.ex4TCU6_isTCUOBOPOptimal`,
  `Papers.arxiv_2511_19345.ex4TruncTail_obopDist_ge`,
  `Papers.arxiv_2511_19345.ex4TCU3_isTCUOBOPOptimal`,
  `Papers.arxiv_2511_19345.ex4TwoBkt3_isPrescribedSizeOBOPOptimal`,
  `Papers.arxiv_2511_19345.ex4Split3_obopDist`.
* `Papers.arxiv_2511_19345.ex5G`, `Papers.arxiv_2511_19345.ex5OddPrefix`,
  `Papers.arxiv_2511_19345.ex5PerBucket`, `Papers.arxiv_2511_19345.ex5CumFair`.
* `Papers.arxiv_2511_19345.ex7C`, `Papers.arxiv_2511_19345.ex7P1`,
  `Papers.arxiv_2511_19345.ex7P2`, `Papers.arxiv_2511_19345.ex7P3`,
  `Papers.arxiv_2511_19345.ex7P4`,
  `Papers.arxiv_2511_19345.ex7_nonconsecutive_numBuckets`.

## Source correspondence

* `arXiv:2511.19345`, `main.tex` §4.2 Example 4 (`\label{ex:contraejemplo_top-k}`, L726–777),
  §4.3 Example 5 (L808–834), §5.2.2 Example 7 (`\label{ex:ejemplo_B}`, L1638–1658).

## Formalization Notes

* `main.tex:750` (`arXiv:2511.19345`, Example 4) reports the unconstrained optimal OBOP objective
  as `13.14`; the true optimal value of `D(B, C)` for both optima `ex4Opt1` and `ex4Opt2` is
  `26.26`, and `ex4_claimed_value_false` proves
  `∀ B : BucketOrder 10, obopDist B.bucketMatrix ex4C ≠ 13.14`.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

private lemma hasTailSize_ofSurjective {n p k : ℕ} {B : BucketOrder n}
    (idx : Fin n → Fin p) (hsurj : Function.Surjective idx)
    (hB : B = BucketOrder.ofSurjective idx hsurj) (hp : 0 < p)
    (hcard : #(Finset.univ.filter fun r : Fin n ↦ (idx r : ℕ) + 1 = p) = n - k) :
    B.HasTailSize k := by
  subst hB
  refine BucketOrder.hasTailSize_iff.2 ⟨by simp [hp], ?_⟩
  have hlast : (BucketOrder.ofSurjective idx hsurj).lastBucket (by simp [hp]) =
      Finset.univ.filter fun r : Fin n ↦ (idx r : ℕ) + 1 = p := by
    ext r
    simp only [BucketOrder.mem_lastBucket_iff, BucketOrder.bucketIdx_ofSurjective,
      BucketOrder.numBuckets_ofSurjective, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hlast]
  exact hcard

private lemma lastBucket_eq_ofSurjective {n p : ℕ} (B : BucketOrder n)
    (idx : Fin n → Fin p) (hsurj : Function.Surjective idx)
    (hB : B = BucketOrder.ofSurjective idx hsurj) (hpos : 0 < B.numBuckets)
    (T : Finset (Fin n))
    (hT : Finset.univ.filter (fun r : Fin n ↦ (idx r : ℕ) + 1 = p) = T) :
    B.lastBucket hpos = T := by
  subst hB
  rw [← hT]
  ext r
  simp only [BucketOrder.mem_lastBucket_iff, BucketOrder.bucketIdx_ofSurjective,
    BucketOrder.numBuckets_ofSurjective, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma blocks_toComposition_ofSurjective {n p : ℕ} {B : BucketOrder n}
    (idx : Fin n → Fin p) (hsurj : Function.Surjective idx)
    (hB : B = BucketOrder.ofSurjective idx hsurj) (sizes : Fin p → ℕ)
    (hcard : ∀ u : Fin p, #(Finset.univ.filter fun r : Fin n ↦ (idx r : ℕ) = u.1) = sizes u) :
    B.toComposition.blocks = List.ofFn sizes := by
  subst hB
  rw [BucketOrder.blocks_toComposition_eq_ofFn_iff]
  refine ⟨BucketOrder.numBuckets_ofSurjective idx hsurj, fun u ↦ ?_⟩
  rw [BucketOrder.buckets_eq_filter]
  have heq : (Finset.univ.filter fun r : Fin n ↦
        (BucketOrder.ofSurjective idx hsurj).bucketIdx r = u) =
      Finset.univ.filter fun r : Fin n ↦ (idx r : ℕ) = u.1 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BucketOrder.bucketIdx_ofSurjective]
    exact ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  rw [heq]
  exact hcard ⟨u.1, by simpa [BucketOrder.numBuckets_ofSurjective] using u.2⟩

private lemma card_bucket_ofSurjective_eq_one {n p : ℕ} {B : BucketOrder n}
    (idx : Fin n → Fin p) (hsurj : Function.Surjective idx)
    (hB : B = BucketOrder.ofSurjective idx hsurj)
    (hcard : ∀ k : Fin p, #(Finset.univ.filter fun r : Fin n ↦ (idx r : ℕ) = k.1) = 1)
    (u : Fin B.numBuckets) : #(B.buckets u) = 1 := by
  subst hB
  rw [BucketOrder.buckets_eq_filter]
  have heq : (Finset.univ.filter fun r : Fin n ↦
        (BucketOrder.ofSurjective idx hsurj).bucketIdx r = u) =
      Finset.univ.filter fun r : Fin n ↦ (idx r : ℕ) = u.1 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BucketOrder.bucketIdx_ofSurjective]
    exact ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  rw [heq]
  exact hcard ⟨u.1, by simpa [BucketOrder.numBuckets_ofSurjective] using u.2⟩

/-! ### Example 4 (`ex:contraejemplo_top-k`): Unconstrained Optima, Erratum Repair, and TCU-`k` -/

/-- Real pair order matrix `ex4C = scaledMatrix ex4Mat` of the 10-item TCU counterexample. -/
noncomputable def ex4C : Matrix (Fin 10) (Fin 10) ℝ := scaledMatrix ex4Mat

theorem ex4C_def : ex4C = scaledMatrix ex4Mat := by rfl

@[simp] theorem ex4C_apply (r s : Fin 10) : ex4C r s = (ex4Mat r s : ℝ) / 100 := by
  rw [ex4C_def, scaledMatrix_apply]

theorem ex4C_isPairOrderMatrix : IsPairOrderMatrix ex4C :=
  ex4Mat_isNatPairOrder.isPairOrderMatrix

private def ex4Opt1Idx : Fin 10 → Fin 9 := ![4, 6, 3, 5, 2, 0, 3, 8, 1, 7]
private def ex4Opt2Idx : Fin 10 → Fin 10 := ![5, 7, 3, 6, 2, 0, 4, 9, 1, 8]

/-- First unconstrained OBOP optimum: `6 | 9 | 5 | 3 7 | 1 | 4 | 2 | 10 | 8`. -/
def ex4Opt1 : BucketOrder 10 := BucketOrder.ofSurjective ex4Opt1Idx (by decide)

/-- Second unconstrained OBOP optimum: `6 | 9 | 5 | 3 | 7 | 1 | 4 | 2 | 10 | 8`. -/
def ex4Opt2 : BucketOrder 10 := BucketOrder.ofSurjective ex4Opt2Idx (by decide)

private lemma ex4Opt1_bucketIdx (r : Fin 10) : ex4Opt1.bucketIdx r = ex4Opt1Idx r :=
  BucketOrder.bucketIdx_ofSurjective ex4Opt1Idx _ r

private lemma ex4Opt2_bucketIdx (r : Fin 10) : ex4Opt2.bucketIdx r = ex4Opt2Idx r :=
  BucketOrder.bucketIdx_ofSurjective ex4Opt2Idx _ r

theorem ex4Opt1_ne_ex4Opt2 : ex4Opt1 ≠ ex4Opt2 := by
  intro h
  have hnum : ex4Opt1.numBuckets = ex4Opt2.numBuckets := congrArg BucketOrder.numBuckets h
  change 9 = 10 at hnum
  omega

private lemma ex4Opt1_natCost :
    natCostOfIdx 10 ex4Mat (fun r ↦ (ex4Opt1Idx r : ℕ)) = 2626 := by decide

theorem ex4Opt1_obopDist : obopDist ex4Opt1.bucketMatrix ex4C = 26.26 := by
  rw [ex4C_def, ex4Opt1, obopDist_ofSurjective_scaledMatrix ex4Mat_isNatPairOrder,
    ex4Opt1_natCost]; norm_num

private lemma ex4Opt2_natCost :
    natCostOfIdx 10 ex4Mat (fun r ↦ (ex4Opt2Idx r : ℕ)) = 2626 := by decide

theorem ex4Opt2_obopDist : obopDist ex4Opt2.bucketMatrix ex4C = 26.26 := by
  rw [ex4C_def, ex4Opt2, obopDist_ofSurjective_scaledMatrix ex4Mat_isNatPairOrder,
    ex4Opt2_natCost]; norm_num

/-- Sharp unconstrained lower bound: every bucket order has OBOP distance `≥ 26.26`. -/
theorem ex4_obopDist_ge (B : BucketOrder 10) : 26.26 ≤ obopDist B.bucketMatrix ex4C := by
  have hge := ex4_obopDist_ge_cert B
  rw [← ex4C_def] at hge
  linarith

/-- Disproof of the claimed objective `13.14`: no bucket order achieves OBOP distance `13.14`. -/
theorem ex4_claimed_value_false :
    ∀ B : BucketOrder 10, obopDist B.bucketMatrix ex4C ≠ 13.14 := by
  intro B h
  linarith [ex4_obopDist_ge B]

theorem ex4Opt1_isOBOPOptimal : IsOBOPOptimal ex4C ex4Opt1 := by
  rw [isOBOPOptimal_iff, ex4Opt1_obopDist]
  exact ex4_obopDist_ge

theorem ex4Opt2_isOBOPOptimal : IsOBOPOptimal ex4C ex4Opt2 := by
  rw [isOBOPOptimal_iff, ex4Opt2_obopDist]
  exact ex4_obopDist_ge

/-- Exact enumeration of unconstrained OBOP optima: `ex4Opt1` and `ex4Opt2` are the unique global
optima. -/
theorem ex4_all_optima :
    ∀ B : BucketOrder 10, IsOBOPOptimal ex4C B → B = ex4Opt1 ∨ B = ex4Opt2 := by
  intro B hopt
  have hle : obopDist B.bucketMatrix (scaledMatrix ex4Mat) ≤ (2626 : ℝ) / 100 := by
    have h1 := isOBOPOptimal_iff.1 hopt ex4Opt1
    rw [ex4Opt1_obopDist, ex4C_def] at h1
    linarith
  have hfor := fun {r s : Fin 10} (hrs : r ≠ s)
      (hnot : (r, s) ∉ ([(6, 2)] : List (Fin 10 × Fin 10))) ↦
    ex4_bucketIdx_le_iff_cert hle hrs hnot
  have hagree : ∀ r s : Fin 10, (r, s) ≠ (6, 2) →
      (ex4Opt2Idx r ≤ ex4Opt2Idx s ↔ ex4Opt1Idx r ≤ ex4Opt1Idx s) := by decide
  by_cases h62 : B.bucketIdx 6 ≤ B.bucketIdx 2
  · refine Or.inl (BucketOrder.eq_of_bucketIdx_le_iff fun r s ↦ ?_)
    by_cases hrs : r = s
    · subst hrs; simp
    · by_cases hpair : (r, s) = (6, 2)
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have h1 : ex4Opt1.bucketIdx 6 ≤ ex4Opt1.bucketIdx 2 := by
          rw [ex4Opt1_bucketIdx, ex4Opt1_bucketIdx]; decide
        exact iff_of_true h62 h1
      · have hnot : (r, s) ∉ ([(6, 2)] : List (Fin 10 × Fin 10)) := by simpa using hpair
        rw [hfor hrs hnot, ex4Opt1_bucketIdx, ex4Opt1_bucketIdx]
        rfl
  · refine Or.inr (BucketOrder.eq_of_bucketIdx_le_iff fun r s ↦ ?_)
    by_cases hrs : r = s
    · subst hrs; simp
    · by_cases hpair : (r, s) = (6, 2)
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have h2 : ¬ ex4Opt2.bucketIdx 6 ≤ ex4Opt2.bucketIdx 2 := by
          rw [ex4Opt2_bucketIdx, ex4Opt2_bucketIdx]; decide
        exact iff_of_false h62 h2
      · have hnot : (r, s) ∉ ([(6, 2)] : List (Fin 10 × Fin 10)) := by simpa using hpair
        rw [hfor hrs hnot, ex4Opt2_bucketIdx, ex4Opt2_bucketIdx]
        exact (hagree r s hpair).symm

/-! #### `k = 6` TCU-`k` OBOP vs. Truncating Unconstrained Optima -/

private def ex4TCU6Idx : Fin 10 → Fin 5 := ![2, 4, 1, 3, 4, 2, 2, 4, 0, 4]

/-- Optimal TCU-`6` bucket order: `9 | 3 | 1 6 7 | 4 || 2 5 8 10`. -/
def ex4TCU6 : BucketOrder 10 := BucketOrder.ofSurjective ex4TCU6Idx (by decide)

theorem ex4TCU6_hasTailSize : ex4TCU6.HasTailSize 6 :=
  hasTailSize_ofSurjective ex4TCU6Idx _ rfl (by decide) (by decide)

private lemma ex4TCU6_natCost :
    natCostOfIdx 10 ex4Mat (fun r ↦ (ex4TCU6Idx r : ℕ)) = 2890 := by decide

theorem ex4TCU6_obopDist : obopDist ex4TCU6.bucketMatrix ex4C = 28.9 := by
  rw [ex4C_def, ex4TCU6, obopDist_ofSurjective_scaledMatrix ex4Mat_isNatPairOrder,
    ex4TCU6_natCost]; norm_num

theorem ex4TCU6_isTCUOBOPOptimal : IsTCUOBOPOptimal ex4C 6 ex4TCU6 := by
  refine isTCUOBOPOptimal_iff.2 ⟨ex4TCU6_hasTailSize, fun B' hB' ↦ ?_⟩
  rw [ex4TCU6_obopDist, ex4C_def]
  have hge := ex4TCU6_obopDist_ge_cert hB'
  linarith

/-- Truncated tail `{2, 4, 8, 10}` (`{1, 3, 7, 9}` in `Fin 10`) from the unconstrained optima. -/
def ex4TruncTail : Finset (Fin 10) := {1, 3, 7, 9}

private def ex4Trunc1Idx : Fin 10 → Fin 6 := ![4, 5, 3, 5, 2, 0, 3, 5, 1, 5]
private def ex4Trunc2Idx : Fin 10 → Fin 7 := ![5, 6, 3, 6, 2, 0, 4, 6, 1, 6]

/-- First truncated unconstrained OBOP order: `6 | 9 | 5 | 3 7 | 1 || 2 4 8 10`. -/
def ex4Trunc1 : BucketOrder 10 := BucketOrder.ofSurjective ex4Trunc1Idx (by decide)

/-- Second truncated unconstrained OBOP order: `6 | 9 | 5 | 3 | 7 | 1 || 2 4 8 10`. -/
def ex4Trunc2 : BucketOrder 10 := BucketOrder.ofSurjective ex4Trunc2Idx (by decide)

theorem ex4Trunc1_hasTailSize : ex4Trunc1.HasTailSize 6 :=
  hasTailSize_ofSurjective ex4Trunc1Idx _ rfl (by decide) (by decide)

theorem ex4Trunc2_hasTailSize : ex4Trunc2.HasTailSize 6 :=
  hasTailSize_ofSurjective ex4Trunc2Idx _ rfl (by decide) (by decide)

theorem ex4Trunc1_lastBucket : ex4Trunc1.lastBucket (by simp [ex4Trunc1]) = ex4TruncTail :=
  lastBucket_eq_ofSurjective ex4Trunc1 ex4Trunc1Idx _ rfl _ ex4TruncTail (by decide)

theorem ex4Trunc2_lastBucket : ex4Trunc2.lastBucket (by simp [ex4Trunc2]) = ex4TruncTail :=
  lastBucket_eq_ofSurjective ex4Trunc2 ex4Trunc2Idx _ rfl _ ex4TruncTail (by decide)

private lemma ex4Trunc1_natCost :
    natCostOfIdx 10 ex4Mat (fun r ↦ (ex4Trunc1Idx r : ℕ)) = 2910 := by decide

theorem ex4Trunc1_obopDist : obopDist ex4Trunc1.bucketMatrix ex4C = 29.1 := by
  rw [ex4C_def, ex4Trunc1, obopDist_ofSurjective_scaledMatrix ex4Mat_isNatPairOrder,
    ex4Trunc1_natCost]
  norm_num

private lemma ex4Trunc2_natCost :
    natCostOfIdx 10 ex4Mat (fun r ↦ (ex4Trunc2Idx r : ℕ)) = 2910 := by decide

theorem ex4Trunc2_obopDist : obopDist ex4Trunc2.bucketMatrix ex4C = 29.1 := by
  rw [ex4C_def, ex4Trunc2, obopDist_ofSurjective_scaledMatrix ex4Mat_isNatPairOrder,
    ex4Trunc2_natCost]
  norm_num

private def ex4TruncTailTerm (r s : Fin 10) : ℕ :=
  if r ∈ ex4TruncTail ∧ s ∈ ex4TruncTail then natAbsDiff 50 (ex4Mat r s)
  else if r ∉ ex4TruncTail ∧ s ∈ ex4TruncTail then 100 - ex4Mat r s
  else if r ∈ ex4TruncTail ∧ s ∉ ex4TruncTail then ex4Mat r s
  else 0

private lemma ex4TruncTail_natSum :
    2 * foldUpperSum 10 ex4TruncTailTerm = 2194 := by decide

/-- Any bucket order whose collapsed tail equals `ex4TruncTail` has OBOP distance `≥ 29.1`,
strictly worse than `ex4TCU6`'s `28.9`. -/
theorem ex4TruncTail_obopDist_ge :
    ∀ B : BucketOrder 10, ∀ hpos : 0 < B.numBuckets,
      B.lastBucket hpos = ex4TruncTail → 29.1 ≤ obopDist B.bucketMatrix ex4C := by
  intro B hpos hlast
  have htail : B.HasTailSize 6 :=
    BucketOrder.hasTailSize_iff.2 ⟨hpos, by rw [hlast]; decide⟩
  have hp2 : 2 ≤ B.numBuckets := B.two_le_numBuckets_of_hasTailSize (by decide) (by decide) htail
  have hidx_lt : ∀ i : Fin 6, (B.bucketIdx (ex4Upper6 i) : ℕ) < B.numBuckets - 1 := by
    intro i
    have hnot : ex4Upper6 i ∉ B.lastBucket hpos := by
      rw [hlast]; fin_cases i <;> decide
    rw [B.mem_lastBucket_iff hpos] at hnot
    have hlt := (B.bucketIdx (ex4Upper6 i)).2
    omega
  let idxSub : Fin 6 → Fin (B.numBuckets - 1) :=
    fun i ↦ ⟨(B.bucketIdx (ex4Upper6 i)).1, hidx_lt i⟩
  have hnotT_upper : ∀ r : Fin 10, r ∉ ex4TruncTail → ∃ i : Fin 6, ex4Upper6 i = r := by decide
  have hsurj : Function.Surjective idxSub := by
    intro u
    rcases B.nonempty_bucket ⟨u.1, by omega⟩ with ⟨r, hr⟩
    have hr_idx : B.bucketIdx r = ⟨u.1, by omega⟩ := (B.mem_buckets_iff_bucketIdx_eq r _).1 hr
    have hr_not_T : r ∉ ex4TruncTail := by
      rw [← hlast, B.mem_lastBucket_iff hpos, hr_idx]; dsimp; omega
    rcases hnotT_upper r hr_not_T with ⟨i, rfl⟩
    exact ⟨i, Fin.ext (by simp [idxSub, hr_idx])⟩
  let BSub : BucketOrder 6 := BucketOrder.ofSurjective idxSub hsurj
  have hsub_po : IsNatPairOrder (subMatrix ex4Mat ex4Upper6) := isNatPairOrder_of_bool (by decide)
  have hsub_ge := ex4Trunc_subDual_ge_cert hsub_po BSub
  rw [obopDist_bucketMatrix_scaledMatrix_eq hsub_po, div_le_div_iff_of_pos_right (by norm_num)]
    at hsub_ge
  let idx : Fin 10 → ℕ := fun r ↦ (B.bucketIdx r : ℕ)
  have hsub_nat : 716 ≤ natCostOfIdx 6 (subMatrix ex4Mat ex4Upper6)
      (fun i ↦ idx (ex4Upper6 i)) := by
    have hidx_eq : (fun i : Fin 6 ↦ (BSub.bucketIdx i : ℕ)) =
        fun i ↦ idx (ex4Upper6 i) := by
      funext i; simp [BSub, idxSub, idx]
    rw [hidx_eq] at hsub_ge
    exact_mod_cast hsub_ge
  let pairTerm : Fin 10 → Fin 10 → ℕ := fun r s ↦
    if idx r < idx s then 100 - ex4Mat r s
    else if idx r = idx s then natAbsDiff 50 (ex4Mat r s)
    else ex4Mat r s
  have hpair_eq : ∀ r s : Fin 10, pairTerm r s =
      (if r ∉ ex4TruncTail ∧ s ∉ ex4TruncTail then pairTerm r s else 0) +
        ex4TruncTailTerm r s := by
    intro r s
    have hmem : ∀ x : Fin 10, x ∈ ex4TruncTail ↔ idx x + 1 = B.numBuckets := fun x ↦ by
      rw [← hlast, B.mem_lastBucket_iff hpos]
    have hnmem : ∀ x : Fin 10, x ∉ ex4TruncTail → idx x < B.numBuckets - 1 := fun x hx ↦ by
      have hlt : idx x < B.numBuckets := (B.bucketIdx x).2
      have hne := (hmem x).not.1 hx
      omega
    by_cases hr : r ∈ ex4TruncTail <;> by_cases hs : s ∈ ex4TruncTail
    · have h1 := (hmem r).1 hr; have h2 := (hmem s).1 hs
      have heq : idx r = idx s := by omega
      simp [pairTerm, ex4TruncTailTerm, hr, hs, heq]
    · have h1 := (hmem r).1 hr; have h2 := hnmem s hs
      have hne : idx r ≠ idx s := by omega
      have hlt : ¬ idx r < idx s := by omega
      simp [pairTerm, ex4TruncTailTerm, hr, hs, hne, hlt]
    · have h1 := hnmem r hr; have h2 := (hmem s).1 hs
      have hlt : idx r < idx s := by omega
      simp [pairTerm, ex4TruncTailTerm, hr, hs, hlt]
    · simp [ex4TruncTailTerm, hr, hs]
  have hupper_eq : (foldUpperSum 10 fun r s ↦
        if r ∉ ex4TruncTail ∧ s ∉ ex4TruncTail then pairTerm r s else 0) =
      foldUpperSum 6 fun i j ↦
        if idx (ex4Upper6 i) < idx (ex4Upper6 j) then 100 - subMatrix ex4Mat ex4Upper6 i j
        else if idx (ex4Upper6 i) = idx (ex4Upper6 j) then
          natAbsDiff 50 (subMatrix ex4Mat ex4Upper6 i j)
        else subMatrix ex4Mat ex4Upper6 i j := by
    rw [foldUpperSum_eq, foldUpperSum_eq]
    have hsum10 : (∑ r : Fin 10, ∑ s ∈ Finset.univ.filter (r < ·),
          if r ∉ ex4TruncTail ∧ s ∉ ex4TruncTail then pairTerm r s else 0) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin 10 × Fin 10 ↦
          q.1 < q.2 ∧ q.1 ∉ ex4TruncTail ∧ q.2 ∉ ex4TruncTail), pairTerm q.1 q.2 := by
      simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hlt : r < s <;> by_cases hr : r ∉ ex4TruncTail <;>
        by_cases hs : s ∉ ex4TruncTail <;> simp [hlt, hr, hs]
    have hsum6 : (∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (i < ·),
          (if idx (ex4Upper6 i) < idx (ex4Upper6 j) then 100 - subMatrix ex4Mat ex4Upper6 i j
           else if idx (ex4Upper6 i) = idx (ex4Upper6 j) then
             natAbsDiff 50 (subMatrix ex4Mat ex4Upper6 i j)
           else subMatrix ex4Mat ex4Upper6 i j)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2),
          pairTerm (ex4Upper6 p.1) (ex4Upper6 p.2) := by
      simp_rw [Finset.sum_filter, Fintype.sum_prod_type]; rfl
    rw [hsum10, hsum6]
    symm
    refine Finset.sum_bij (fun (p : Fin 6 × Fin 6) _ ↦ (ex4Upper6 p.1, ex4Upper6 p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hok : ∀ p : Fin 6 × Fin 6, p.1 < p.2 →
          ex4Upper6 p.1 < ex4Upper6 p.2 ∧ ex4Upper6 p.1 ∉ ex4TruncTail ∧
            ex4Upper6 p.2 ∉ ex4TruncTail := by decide
      simpa using hok p (Finset.mem_filter.1 hp).2
    · intro a ha b hb hab
      have hinj : ∀ a b : Fin 6 × Fin 6,
          (ex4Upper6 a.1, ex4Upper6 a.2) = (ex4Upper6 b.1, ex4Upper6 b.2) → a = b := by decide
      exact hinj a b hab
    · intro q hq
      have hsur : ∀ q : Fin 10 × Fin 10,
          (q.1 < q.2 ∧ q.1 ∉ ex4TruncTail ∧ q.2 ∉ ex4TruncTail) →
            ∃ p : Fin 6 × Fin 6, p.1 < p.2 ∧ (ex4Upper6 p.1, ex4Upper6 p.2) = q := by decide
      rcases hsur q (Finset.mem_filter.1 hq).2 with ⟨p, hp, hpeq⟩
      exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩, hpeq⟩
    · intro _ _; rfl
  have hcost_total : 2910 ≤ natCostOfIdx 10 ex4Mat idx := by
    have hsplit : natCostOfIdx 10 ex4Mat idx =
        (2 * foldUpperSum 10 fun r s ↦
          if r ∉ ex4TruncTail ∧ s ∉ ex4TruncTail then pairTerm r s else 0) +
        2 * foldUpperSum 10 ex4TruncTailTerm := by
      rw [natCostOfIdx_def, foldUpperSum_eq, foldUpperSum_eq, foldUpperSum_eq]
      have hsum_add : (∑ r : Fin 10, ∑ s ∈ Finset.univ.filter (r < ·), pairTerm r s) =
          (∑ r : Fin 10, ∑ s ∈ Finset.univ.filter (r < ·),
            if r ∉ ex4TruncTail ∧ s ∉ ex4TruncTail then pairTerm r s else 0) +
          (∑ r : Fin 10, ∑ s ∈ Finset.univ.filter (r < ·), ex4TruncTailTerm r s) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ hpair_eq r s
      change 2 * (∑ r : Fin 10, ∑ s ∈ Finset.univ.filter (r < ·), pairTerm r s) = _
      rw [hsum_add, Nat.mul_add]
    rw [hsplit, hupper_eq, ex4TruncTail_natSum, ← natCostOfIdx_def]
    omega
  rw [ex4C_def, obopDist_bucketMatrix_scaledMatrix_eq ex4Mat_isNatPairOrder]
  have hcostR : (2910 : ℝ) ≤ (natCostOfIdx 10 ex4Mat idx : ℝ) := by exact_mod_cast hcost_total
  change (2910 : ℝ) ≤ (natCostOfIdx 10 ex4Mat (fun r ↦ (B.bucketIdx r : ℕ)) : ℝ) at hcostR
  linarith

theorem ex4TCU6_lt_ex4Trunc :
    obopDist ex4TCU6.bucketMatrix ex4C < 29.1 := by
  rw [ex4TCU6_obopDist]; norm_num

/-! #### `k = 3` TCU-`k` OBOP vs. 2-Bucket `(3, 7)` vs. Coarsened OBOP -/

private def ex4TCU3Idx : Fin 10 → Fin 4 := ![3, 3, 3, 3, 2, 0, 3, 3, 1, 3]

/-- Optimal TCU-`3` bucket order: `6 | 9 | 5 || 1 2 3 4 7 8 10`. -/
def ex4TCU3 : BucketOrder 10 := BucketOrder.ofSurjective ex4TCU3Idx (by decide)

theorem ex4TCU3_hasTailSize : ex4TCU3.HasTailSize 3 :=
  hasTailSize_ofSurjective ex4TCU3Idx _ rfl (by decide) (by decide)

private lemma ex4TCU3_natCost :
    natCostOfIdx 10 ex4Mat (fun r ↦ (ex4TCU3Idx r : ℕ)) = 3010 := by decide

theorem ex4TCU3_obopDist : obopDist ex4TCU3.bucketMatrix ex4C = 30.1 := by
  rw [ex4C_def, ex4TCU3, obopDist_ofSurjective_scaledMatrix ex4Mat_isNatPairOrder,
    ex4TCU3_natCost]; norm_num

theorem ex4TCU3_isTCUOBOPOptimal : IsTCUOBOPOptimal ex4C 3 ex4TCU3 := by
  refine isTCUOBOPOptimal_iff.2 ⟨ex4TCU3_hasTailSize, fun B' hB' ↦ ?_⟩
  rw [ex4TCU3_obopDist, ex4C_def]
  have hge := ex4TCU3_obopDist_ge_cert hB'
  linarith

private def ex4TwoBkt3Idx : Fin 10 → Fin 2 := ![1, 1, 1, 1, 1, 0, 0, 1, 0, 1]

/-- Optimal prescribed-size `(3, 7)` two-bucket order: `6 7 9 | 1 2 3 4 5 8 10`. -/
def ex4TwoBkt3 : BucketOrder 10 := BucketOrder.ofSurjective ex4TwoBkt3Idx (by decide)

theorem ex4TwoBkt3_blocks : ex4TwoBkt3.toComposition.blocks = List.ofFn ![3, 7] :=
  blocks_toComposition_ofSurjective ex4TwoBkt3Idx _ rfl ![3, 7] (by decide)

private lemma ex4TwoBkt3_natCost :
    natCostOfIdx 10 ex4Mat (fun r ↦ (ex4TwoBkt3Idx r : ℕ)) = 3138 := by decide

theorem ex4TwoBkt3_obopDist : obopDist ex4TwoBkt3.bucketMatrix ex4C = 31.38 := by
  rw [ex4C_def, ex4TwoBkt3, obopDist_ofSurjective_scaledMatrix ex4Mat_isNatPairOrder,
    ex4TwoBkt3_natCost]
  norm_num

theorem ex4TwoBkt3_isPrescribedSizeOBOPOptimal :
    IsPrescribedSizeOBOPOptimal ex4C ![3, 7] ex4TwoBkt3 := by
  refine isPrescribedSizeOBOPOptimal_iff.2 ⟨ex4TwoBkt3_blocks, fun B' hB' ↦ ?_⟩
  rcases (B'.blocks_toComposition_eq_ofFn_iff ![3, 7]).1 hB' with ⟨hnum, hcard⟩
  have h0 := hcard ⟨0, by omega⟩
  have hcast : (Fin.cast hnum ⟨0, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
  rw [hcast] at h0
  rw [ex4TwoBkt3_obopDist, ex4C_def]
  have hge := ex4TwoBkt3_obopDist_ge_cert hnum h0
  linarith

private def ex4Split3Idx : Fin 10 → Fin 2 := ![1, 1, 1, 1, 0, 0, 1, 1, 0, 1]

/-- Coarsened `(3, 7)` split of the unconstrained optima: `5 6 9 | 1 2 3 4 7 8 10`. -/
def ex4Split3 : BucketOrder 10 := BucketOrder.ofSurjective ex4Split3Idx (by decide)

theorem ex4Split3_blocks : ex4Split3.toComposition.blocks = [3, 7] :=
  (blocks_toComposition_ofSurjective ex4Split3Idx _ rfl ![3, 7] (by decide)).trans (by decide)

private lemma ex4Split3_natCost :
    natCostOfIdx 10 ex4Mat (fun r ↦ (ex4Split3Idx r : ℕ)) = 3206 := by decide

theorem ex4Split3_obopDist : obopDist ex4Split3.bucketMatrix ex4C = 32.06 := by
  rw [ex4C_def, ex4Split3, obopDist_ofSurjective_scaledMatrix ex4Mat_isNatPairOrder,
    ex4Split3_natCost]
  norm_num

theorem ex4TCU3_lt_ex4TwoBkt3 :
    obopDist ex4TCU3.bucketMatrix ex4C < obopDist ex4TwoBkt3.bucketMatrix ex4C := by
  rw [ex4TCU3_obopDist, ex4TwoBkt3_obopDist]; norm_num

theorem ex4TwoBkt3_lt_ex4Split3 :
    obopDist ex4TwoBkt3.bucketMatrix ex4C < obopDist ex4Split3.bucketMatrix ex4C := by
  rw [ex4TwoBkt3_obopDist, ex4Split3_obopDist]; norm_num

/-! ### Example 5: Fairness Rounding and Cumulative Prefix Illustration -/

/-- Protected group `G₁ = {1, 2, 3}` (`{0, 1, 2}` in `Fin 6`) for the fairness illustration. -/
def ex5G : Fin 1 → Finset (Fin 6) := fun _ ↦ {0, 1, 2}

private def ex5OddPrefixIdx : Fin 6 → Fin 3 := ![0, 1, 2, 0, 2, 2]

/-- Bucket order `1 4 | 2 | 3 5 6` with odd-size cumulative prefix at `ℓ = 1`. -/
def ex5OddPrefix : BucketOrder 6 := BucketOrder.ofSurjective ex5OddPrefixIdx (by decide)

private lemma half_floor_ceil_iff (t c : ℕ) :
    (⌊(1 / 2 : ℝ) * (t : ℝ)⌋ ≤ (c : ℤ) ∧ (c : ℤ) ≤ ⌈(1 / 2 : ℝ) * (t : ℝ)⌉) ↔
      (2 * c ≤ t + 1 ∧ t ≤ 2 * c + 1) := by
  rw [Int.floor_le_iff, Int.le_ceil_iff]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    have ht1 : (t : ℕ) < 2 * c + 2 := by exact_mod_cast (by linarith : (t : ℝ) < 2 * (c : ℝ) + 2)
    have hc1 : (2 * c : ℕ) < t + 2 := by exact_mod_cast (by linarith : 2 * (c : ℝ) < (t : ℝ) + 2)
    omega
  · rintro ⟨h1, h2⟩
    constructor
    · have : (t : ℝ) < 2 * (c : ℝ) + 2 := by exact_mod_cast (by omega : t < 2 * c + 2)
      linarith
    · have : 2 * (c : ℝ) < (t : ℝ) + 2 := by exact_mod_cast (by omega : 2 * c < t + 2)
      linarith

theorem ex5OddPrefix_hasPrefixFairness :
    ex5OddPrefix.HasPrefixFairness ex5G (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) := by
  rw [BucketOrder.hasPrefixFairness_iff]
  intro i ℓ
  rw [half_floor_ceil_iff]
  fin_cases i
  have hok : ∀ ℓ : Fin 6,
      2 * #(ex5OddPrefix.prefixItems ℓ ∩ ex5G 0) ≤ #(ex5OddPrefix.prefixItems ℓ) + 1 ∧
      #(ex5OddPrefix.prefixItems ℓ) ≤ 2 * #(ex5OddPrefix.prefixItems ℓ ∩ ex5G 0) + 1 := by
    simp_rw [BucketOrder.prefixItems_def]
    dsimp [ex5OddPrefix, ex5G]
    simp_rw [BucketOrder.bucketIdx_ofSurjective]
    decide
  exact hok ℓ

theorem ex5OddPrefix_unrounded_ne :
    (#(ex5OddPrefix.prefixItems 1 ∩ ex5G 0) : ℝ) ≠
      (1 / 2 : ℝ) * (#(ex5OddPrefix.prefixItems 1) : ℝ) := by
  have h1 : #(ex5OddPrefix.prefixItems 1 ∩ ex5G 0) = 2 := by
    rw [BucketOrder.prefixItems_def]; dsimp [ex5OddPrefix, ex5G]
    simp_rw [BucketOrder.bucketIdx_ofSurjective]; decide
  have h2 : #(ex5OddPrefix.prefixItems 1) = 3 := by
    rw [BucketOrder.prefixItems_def]; dsimp [ex5OddPrefix]
    simp_rw [BucketOrder.bucketIdx_ofSurjective]; decide
  rw [h1, h2]; norm_num

private def ex5PerBucketIdx : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]

/-- Ranking `4 | 5 | 6 | 1 | 2 | 3` satisfying per-bucket `50%` rounding but failing prefix
fairness. -/
def ex5PerBucket : BucketOrder 6 := BucketOrder.ofSurjective ex5PerBucketIdx (by decide)

theorem ex5PerBucket_local_fair :
    ∀ u : Fin ex5PerBucket.numBuckets,
      ⌊(1 / 2 : ℝ) * (#(ex5PerBucket.buckets u) : ℝ)⌋ ≤
        (#(ex5PerBucket.buckets u ∩ ex5G 0) : ℤ) ∧
      (#(ex5PerBucket.buckets u ∩ ex5G 0) : ℤ) ≤
        ⌈(1 / 2 : ℝ) * (#(ex5PerBucket.buckets u) : ℝ)⌉ := by
  intro u
  rw [half_floor_ceil_iff]
  have hu1 : #(ex5PerBucket.buckets u) = 1 :=
    card_bucket_ofSurjective_eq_one ex5PerBucketIdx _ rfl (by decide) u
  have hle1 : #(ex5PerBucket.buckets u ∩ ex5G 0) ≤ 1 := by
    calc #(ex5PerBucket.buckets u ∩ ex5G 0) ≤ #(ex5PerBucket.buckets u) :=
        Finset.card_le_card Finset.inter_subset_left
      _ = 1 := hu1
  omega

theorem ex5PerBucket_prefix1_violates :
    ¬ ⌊(1 / 2 : ℝ) * (#(ex5PerBucket.prefixItems 1) : ℝ)⌋ ≤
      (#(ex5PerBucket.prefixItems 1 ∩ ex5G 0) : ℤ) := by
  have h1 : #(ex5PerBucket.prefixItems 1) = 2 := by
    rw [BucketOrder.prefixItems_def]; dsimp [ex5PerBucket]
    simp_rw [BucketOrder.bucketIdx_ofSurjective]; decide
  have h2 : #(ex5PerBucket.prefixItems 1 ∩ ex5G 0) = 0 := by
    rw [BucketOrder.prefixItems_def]; dsimp [ex5PerBucket, ex5G]
    simp_rw [BucketOrder.bucketIdx_ofSurjective]; decide
  rw [h1, h2]
  norm_num

theorem ex5PerBucket_not_hasPrefixFairness :
    ¬ ex5PerBucket.HasPrefixFairness ex5G (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) := by
  intro h
  exact ex5PerBucket_prefix1_violates ((BucketOrder.hasPrefixFairness_iff.1 h) 0 1).1

private def ex5CumFairIdx : Fin 6 → Fin 6 := ![0, 3, 4, 1, 2, 5]

/-- Ranking `1 | 4 | 5 | 2 | 3 | 6` satisfying cumulative `50%` prefix fairness. -/
def ex5CumFair : BucketOrder 6 := BucketOrder.ofSurjective ex5CumFairIdx (by decide)

theorem ex5CumFair_hasPrefixFairness :
    ex5CumFair.HasPrefixFairness ex5G (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) := by
  rw [BucketOrder.hasPrefixFairness_iff]
  intro i ℓ
  rw [half_floor_ceil_iff]
  fin_cases i
  have hok : ∀ ℓ : Fin 6,
      2 * #(ex5CumFair.prefixItems ℓ ∩ ex5G 0) ≤ #(ex5CumFair.prefixItems ℓ) + 1 ∧
      #(ex5CumFair.prefixItems ℓ) ≤ 2 * #(ex5CumFair.prefixItems ℓ ∩ ex5G 0) + 1 := by
    simp_rw [BucketOrder.prefixItems_def]
    dsimp [ex5CumFair, ex5G]
    simp_rw [BucketOrder.bucketIdx_ofSurjective]
    decide
  exact hok ℓ

/-! ### Example 7 (`ex:ejemplo_B`): Non-Unimodality and Non-Consecutive Optimal Bucket Counts -/

/-- Real pair order matrix `ex7C = scaledMatrix ex7Mat` of the 4-item non-unimodality example. -/
noncomputable def ex7C : Matrix (Fin 4) (Fin 4) ℝ := scaledMatrix ex7Mat

theorem ex7C_def : ex7C = scaledMatrix ex7Mat := by rfl

@[simp] theorem ex7C_apply (r s : Fin 4) : ex7C r s = (ex7Mat r s : ℝ) / 100 := by
  rw [ex7C_def, scaledMatrix_apply]

theorem ex7C_isPairOrderMatrix : IsPairOrderMatrix ex7C :=
  ex7Mat_isNatPairOrder.isPairOrderMatrix

private def ex7P1Idx : Fin 4 → Fin 1 := ![0, 0, 0, 0]
private def ex7P2Idx : Fin 4 → Fin 2 := ![0, 0, 0, 1]
private def ex7P3Idx : Fin 4 → Fin 3 := ![0, 1, 1, 2]
private def ex7P4Idx : Fin 4 → Fin 4 := ![0, 2, 1, 3]

/-- Optimal `1`-bucket order: `1 2 3 4` (`3.40`). -/
def ex7P1 : BucketOrder 4 := BucketOrder.ofSurjective ex7P1Idx (by decide)

/-- Optimal `2`-bucket order: `1 2 3 | 4` (`2.60`). -/
def ex7P2 : BucketOrder 4 := BucketOrder.ofSurjective ex7P2Idx (by decide)

/-- Optimal `3`-bucket order: `1 | 2 3 | 4` (`2.80`). -/
def ex7P3 : BucketOrder 4 := BucketOrder.ofSurjective ex7P3Idx (by decide)

/-- Optimal `4`-bucket order: `1 | 3 | 2 | 4` (`2.60`). -/
def ex7P4 : BucketOrder 4 := BucketOrder.ofSurjective ex7P4Idx (by decide)

private lemma ex7P1_natCost : natCostOfIdx 4 ex7Mat (fun r ↦ (ex7P1Idx r : ℕ)) = 340 := by decide
private lemma ex7P2_natCost : natCostOfIdx 4 ex7Mat (fun r ↦ (ex7P2Idx r : ℕ)) = 260 := by decide
private lemma ex7P3_natCost : natCostOfIdx 4 ex7Mat (fun r ↦ (ex7P3Idx r : ℕ)) = 280 := by decide
private lemma ex7P4_natCost : natCostOfIdx 4 ex7Mat (fun r ↦ (ex7P4Idx r : ℕ)) = 260 := by decide

theorem ex7P1_obopDist : obopDist ex7P1.bucketMatrix ex7C = 3.40 := by
  rw [ex7C_def, ex7P1, obopDist_ofSurjective_scaledMatrix ex7Mat_isNatPairOrder, ex7P1_natCost]
  norm_num

theorem ex7P2_obopDist : obopDist ex7P2.bucketMatrix ex7C = 2.60 := by
  rw [ex7C_def, ex7P2, obopDist_ofSurjective_scaledMatrix ex7Mat_isNatPairOrder, ex7P2_natCost]
  norm_num

theorem ex7P3_obopDist : obopDist ex7P3.bucketMatrix ex7C = 2.80 := by
  rw [ex7C_def, ex7P3, obopDist_ofSurjective_scaledMatrix ex7Mat_isNatPairOrder, ex7P3_natCost]
  norm_num

theorem ex7P4_obopDist : obopDist ex7P4.bucketMatrix ex7C = 2.60 := by
  rw [ex7C_def, ex7P4, obopDist_ofSurjective_scaledMatrix ex7Mat_isNatPairOrder, ex7P4_natCost]
  norm_num

theorem ex7P1_isPBucketOBOPOptimal : IsPBucketOBOPOptimal ex7C 1 ex7P1 := by
  refine isPBucketOBOPOptimal_iff.2 ⟨rfl, fun B' hB' ↦ ?_⟩
  rw [ex7P1_obopDist, ex7C_def]
  have hge := ex7_pBucket_ge_cert (Or.inl ⟨rfl, rfl⟩) hB'
  linarith

theorem ex7P2_isPBucketOBOPOptimal : IsPBucketOBOPOptimal ex7C 2 ex7P2 := by
  refine isPBucketOBOPOptimal_iff.2 ⟨rfl, fun B' hB' ↦ ?_⟩
  rw [ex7P2_obopDist, ex7C_def]
  have hge := ex7_pBucket_ge_cert (Or.inr (Or.inl ⟨rfl, rfl⟩)) hB'
  linarith

theorem ex7P3_isPBucketOBOPOptimal : IsPBucketOBOPOptimal ex7C 3 ex7P3 := by
  refine isPBucketOBOPOptimal_iff.2 ⟨rfl, fun B' hB' ↦ ?_⟩
  rw [ex7P3_obopDist, ex7C_def]
  have hge := ex7_pBucket_ge_cert (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hB'
  linarith

theorem ex7P4_isPBucketOBOPOptimal : IsPBucketOBOPOptimal ex7C 4 ex7P4 := by
  refine isPBucketOBOPOptimal_iff.2 ⟨rfl, fun B' hB' ↦ ?_⟩
  rw [ex7P4_obopDist, ex7C_def]
  have hge := ex7_pBucket_ge_cert (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hB'
  linarith

private theorem ex7_obopDist_ge (B : BucketOrder 4) : 2.60 ≤ obopDist B.bucketMatrix ex7C := by
  have h1 : 1 ≤ B.numBuckets := B.one_le_numBuckets
  have h4 : B.numBuckets ≤ 4 := B.numBuckets_le
  rcases (by omega : B.numBuckets = 1 ∨ B.numBuckets = 2 ∨ B.numBuckets = 3 ∨
      B.numBuckets = 4) with h | h | h | h
  · have := (isPBucketOBOPOptimal_iff.1 ex7P1_isPBucketOBOPOptimal).2 B h
    rw [ex7P1_obopDist] at this; linarith
  · have := (isPBucketOBOPOptimal_iff.1 ex7P2_isPBucketOBOPOptimal).2 B h
    rw [ex7P2_obopDist] at this; linarith
  · have := (isPBucketOBOPOptimal_iff.1 ex7P3_isPBucketOBOPOptimal).2 B h
    rw [ex7P3_obopDist] at this; linarith
  · have := (isPBucketOBOPOptimal_iff.1 ex7P4_isPBucketOBOPOptimal).2 B h
    rw [ex7P4_obopDist] at this; linarith

theorem ex7P2_isOBOPOptimal : IsOBOPOptimal ex7C ex7P2 := by
  rw [isOBOPOptimal_iff, ex7P2_obopDist]
  exact ex7_obopDist_ge

theorem ex7P4_isOBOPOptimal : IsOBOPOptimal ex7C ex7P4 := by
  rw [isOBOPOptimal_iff, ex7P4_obopDist]
  exact ex7_obopDist_ge

/-- Optimal bucket counts (`{2, 4}`) are non-consecutive: no globally optimal bucket order has
`3` buckets. -/
theorem ex7_nonconsecutive_numBuckets :
    ∀ B : BucketOrder 4, IsOBOPOptimal ex7C B → B.numBuckets ≠ 3 := by
  intro B hopt h3
  have hle : obopDist B.bucketMatrix ex7C ≤ obopDist ex7P2.bucketMatrix ex7C :=
    isOBOPOptimal_iff.1 hopt ex7P2
  have hge : obopDist ex7P3.bucketMatrix ex7C ≤ obopDist B.bucketMatrix ex7C :=
    (isPBucketOBOPOptimal_iff.1 ex7P3_isPBucketOBOPOptimal).2 B h3
  rw [ex7P2_obopDist] at hle
  rw [ex7P3_obopDist] at hge
  linarith

end

end Papers.arxiv_2511_19345
