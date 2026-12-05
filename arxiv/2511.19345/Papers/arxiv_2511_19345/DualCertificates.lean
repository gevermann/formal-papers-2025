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
public import Papers.arxiv_2511_19345.TailAndFairness
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer-Scaled OBOP Evaluation and LP Dual Certificates

This module provides computable `ℕ`/`ℤ` evaluation of `obopDist` on integer-scaled (`×100`)
pair order matrices (`scaledMatrix M`) and sound integer linear-programming dual certificates
(`checkDual`, `checkDualStrict`) certifying both global lower bounds and strict optimal-ordering
forcing across distinct item pairs.

## Main declarations

* `Papers.arxiv_2511_19345.scaledMatrix`, `Papers.arxiv_2511_19345.IsNatPairOrder`,
  `Papers.arxiv_2511_19345.isNatPairOrder_of_bool`,
  `Papers.arxiv_2511_19345.IsNatPairOrder.isPairOrderMatrix`: integer-scaled (`×100`) pair order
  matrices.
* `Papers.arxiv_2511_19345.natCostOfIdx`,
  `Papers.arxiv_2511_19345.obopDist_bucketMatrix_scaledMatrix_eq`,
  `Papers.arxiv_2511_19345.obopDist_ofSurjective_scaledMatrix`: exact evaluation of `100 *
  D(B, C)` via computable `Fin.foldl` sums.
* `Papers.arxiv_2511_19345.checkDual`,
  `Papers.arxiv_2511_19345.obopDist_ge_of_checkDual`,
  `Papers.arxiv_2511_19345.checkDualStrict`,
  `Papers.arxiv_2511_19345.bucketIdx_le_iff_of_checkDualStrict`: integer LP dual optimality and
  reduced-cost uniqueness certificates.

## Source correspondence

* Supports exact verification of all illustrative instances (`ex:ejemplo_1`, `ex:ejemplo_2`,
  `ex:ejemplo_6`, `ex:contraejemplo_top-k`, §4.3 fairness example, `ex:ejemplo_8`, `ex:ejemplo_B`)
  in `arXiv:2511.19345`, `main.tex`.

## Formalization Notes

None in this verification helper module.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

/-! ### Computable `Fin.foldl` sums and integer-scaled pair order matrices -/

/-- Computable sum of `f : Fin n → ℕ` over `Fin n` via `Fin.foldl`. -/
@[expose] def foldSum (n : ℕ) (f : Fin n → ℕ) : ℕ := Fin.foldl n (fun acc i ↦ acc + f i) 0

theorem foldSum_def (n : ℕ) (f : Fin n → ℕ) :
    foldSum n f = Fin.foldl n (fun acc i ↦ acc + f i) 0 := by rfl

@[simp] theorem foldSum_eq (n : ℕ) (f : Fin n → ℕ) : foldSum n f = ∑ i : Fin n, f i := by
  unfold foldSum
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    exact congrArg (· + f (Fin.last m)) (ih fun i ↦ f i.castSucc)

/-- Computable strict upper-triangular sum `∑_{r < s} f r s` over `Fin n`. -/
@[expose] def foldUpperSum (n : ℕ) (f : Fin n → Fin n → ℕ) : ℕ :=
  foldSum n fun r ↦ foldSum n fun s ↦ if r.1 < s.1 then f r s else 0

theorem foldUpperSum_def (n : ℕ) (f : Fin n → Fin n → ℕ) :
    foldUpperSum n f = foldSum n fun r ↦ foldSum n fun s ↦ if r.1 < s.1 then f r s else 0 := by
  rfl

@[simp] theorem foldUpperSum_eq (n : ℕ) (f : Fin n → Fin n → ℕ) :
    foldUpperSum n f = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), f r s := by
  unfold foldUpperSum; rw [foldSum_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [foldSum_eq, Finset.sum_filter]; rfl

/-- Integer sum over `Fin n` via `Fin.foldl`. -/
@[expose] def foldSumInt (n : ℕ) (f : Fin n → ℤ) : ℤ := Fin.foldl n (fun acc i ↦ acc + f i) 0

@[simp] theorem foldSumInt_eq (n : ℕ) (f : Fin n → ℤ) : foldSumInt n f = ∑ i : Fin n, f i := by
  unfold foldSumInt
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    exact congrArg (· + f (Fin.last m)) (ih fun i ↦ f i.castSucc)

/-- Integer strict upper-triangular sum `∑_{r < s} f r s` over `Fin n`. -/
@[expose] def foldUpperSumInt (n : ℕ) (f : Fin n → Fin n → ℤ) : ℤ :=
  foldSumInt n fun r ↦ foldSumInt n fun s ↦ if r.1 < s.1 then f r s else 0

@[simp] theorem foldUpperSumInt_eq (n : ℕ) (f : Fin n → Fin n → ℤ) :
    foldUpperSumInt n f = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), f r s := by
  unfold foldUpperSumInt; rw [foldSumInt_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [foldSumInt_eq, Finset.sum_filter]; rfl

/-- Real pair order matrix obtained by scaling `M : Fin n → Fin n → ℕ` by `1 / 100`. -/
noncomputable def scaledMatrix {n : ℕ} (M : Fin n → Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ (M r s : ℝ) / 100

@[simp] theorem scaledMatrix_apply {n : ℕ} (M : Fin n → Fin n → ℕ) (r s : Fin n) :
    scaledMatrix M r s = (M r s : ℝ) / 100 := by rfl

/-- Decidable `Bool` check verifying that `M / 100` is a valid pair order matrix. -/
@[expose] def isNatPairOrderB (n : ℕ) (M : Fin n → Fin n → ℕ) : Bool :=
  Fin.foldl n (fun acc r ↦ acc && decide (M r r = 50) &&
    Fin.foldl n (fun acc2 s ↦ acc2 && decide (M r s ≤ 100) &&
      (decide (r = s) || decide (M r s + M s r = 100))) true) true

/-- `Prop` characterization of valid integer-scaled (`×100`) pair order matrices. -/
def IsNatPairOrder {n : ℕ} (M : Fin n → Fin n → ℕ) : Prop :=
  (∀ r : Fin n, M r r = 50) ∧ (∀ r s : Fin n, M r s ≤ 100) ∧
    (∀ r s : Fin n, r ≠ s → M r s + M s r = 100)

theorem isNatPairOrder_iff {n : ℕ} {M : Fin n → Fin n → ℕ} :
    IsNatPairOrder M ↔ (∀ r : Fin n, M r r = 50) ∧ (∀ r s : Fin n, M r s ≤ 100) ∧
      (∀ r s : Fin n, r ≠ s → M r s + M s r = 100) := by rfl

theorem IsNatPairOrder.diag {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (r : Fin n) : M r r = 50 := hM.1 r

theorem IsNatPairOrder.le_hundred {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (r s : Fin n) : M r s ≤ 100 := hM.2.1 r s

theorem IsNatPairOrder.add_symm {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    {r s : Fin n} (hrs : r ≠ s) : M r s + M s r = 100 := hM.2.2 r s hrs

private lemma foldl_and_eq_true {n : ℕ} (p : Fin n → Bool) :
    Fin.foldl n (fun acc i ↦ acc && p i) true = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ_last, Bool.and_eq_true, ih fun i ↦ p i.castSucc]
    exact ⟨fun ⟨hl, hr⟩ i ↦ Fin.lastCases hr hl i, fun h ↦ ⟨fun i ↦ h _, h (Fin.last m)⟩⟩

private lemma foldl_and2_eq_true {n : ℕ} (p : Fin n → Bool) (q : Fin n → Fin n → Bool) :
    Fin.foldl n (fun acc r ↦ acc && p r &&
      Fin.foldl n (fun acc2 s ↦ acc2 && q r s) true) true = true ↔
      (∀ r, p r = true) ∧ (∀ r s, q r s = true) := by
  have h1 : ∀ (a b c : Bool), ((a && b) && c) = (a && (b && c)) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have hfold : Fin.foldl n (fun acc r ↦ acc && p r &&
      Fin.foldl n (fun acc2 s ↦ acc2 && q r s) true) true =
      Fin.foldl n (fun acc r ↦ acc && (p r && Fin.foldl n (fun acc2 s ↦ acc2 && q r s) true))
        true := by
    congr 1; funext acc r; exact h1 acc (p r) _
  rw [hfold, foldl_and_eq_true]
  simp only [Bool.and_eq_true, foldl_and_eq_true]
  exact ⟨fun h ↦ ⟨fun r ↦ (h r).1, fun r s ↦ (h r).2 s⟩, fun ⟨hp, hq⟩ r ↦ ⟨hp r, hq r⟩⟩

/-- `isNatPairOrderB n M = true` certifies `IsNatPairOrder M` and
`IsPairOrderMatrix (scaledMatrix M)`. -/
theorem isNatPairOrder_of_bool {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hb : isNatPairOrderB n M = true) : IsNatPairOrder M := by
  unfold isNatPairOrderB at hb
  have h1 : ∀ (a b c : Bool), ((a && b) && c) = (a && (b && c)) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have hrew : ∀ r, Fin.foldl n (fun acc2 s ↦ acc2 && decide (M r s ≤ 100) &&
      (decide (r = s) || decide (M r s + M s r = 100))) true =
      Fin.foldl n (fun acc2 s ↦ acc2 && (decide (M r s ≤ 100) &&
        (decide (r = s) || decide (M r s + M s r = 100)))) true :=
    fun r ↦ by congr 1; funext acc2 s; exact h1 acc2 _ _
  simp_rw [hrew] at hb
  rcases (foldl_and2_eq_true (fun r ↦ decide (M r r = 50))
    (fun r s ↦ decide (M r s ≤ 100) && (decide (r = s) || decide (M r s + M s r = 100)))).1 hb with
    ⟨hd, hrs⟩
  refine ⟨fun r ↦ of_decide_eq_true (hd r), fun r s ↦ ?_, fun r s hne ↦ ?_⟩
  · have hpair := hrs r s
    rw [Bool.and_eq_true] at hpair
    exact of_decide_eq_true hpair.1
  · have hpair := hrs r s
    rw [Bool.and_eq_true, Bool.or_eq_true] at hpair
    rcases hpair.2 with heq | hsum
    · exact absurd (of_decide_eq_true heq) hne
    · exact of_decide_eq_true hsum

/-- Every `IsNatPairOrder M` matrix scales to a valid `IsPairOrderMatrix (scaledMatrix M)`. -/
theorem IsNatPairOrder.isPairOrderMatrix {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) : IsPairOrderMatrix (scaledMatrix M) := by
  rw [isPairOrderMatrix_iff]
  refine ⟨fun r ↦ ?_, fun r s ↦ ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩,
    fun r s hrs ↦ ?_⟩
  · simp [scaledMatrix_apply, hM.1 r]; norm_num
  · rw [scaledMatrix_apply, div_le_one (by norm_num)]; exact_mod_cast hM.2.1 r s
  · rw [scaledMatrix_apply, scaledMatrix_apply, ← add_div]
    have hsum : (M r s : ℝ) + (M s r : ℝ) = 100 := by exact_mod_cast hM.2.2 r s hrs
    rw [hsum]; norm_num

/-- Absolute difference `(a - b).natAbs` on `ℕ`. -/
@[expose] def natAbsDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

theorem natAbsDiff_def (a b : ℕ) : natAbsDiff a b = if a ≤ b then b - a else a - b := by rfl

theorem natAbsDiff_fifty_symm {a b : ℕ} (hab : a + b = 100) :
    natAbsDiff 50 a = natAbsDiff 50 b := by
  unfold natAbsDiff; split_ifs <;> omega

/-- Computes `2 * ∑_{r < s} |100 * b_{rs} - M r s|` for an index function `idx : Fin n → ℕ`. -/
@[expose] def natCostOfIdx (n : ℕ) (M : Fin n → Fin n → ℕ) (idx : Fin n → ℕ) : ℕ :=
  2 * foldUpperSum n fun r s ↦
    if idx r < idx s then 100 - M r s
    else if idx r = idx s then natAbsDiff 50 (M r s)
    else M r s

theorem natCostOfIdx_def (n : ℕ) (M : Fin n → Fin n → ℕ) (idx : Fin n → ℕ) :
    natCostOfIdx n M idx = 2 * foldUpperSum n fun r s ↦
      if idx r < idx s then 100 - M r s
      else if idx r = idx s then natAbsDiff 50 (M r s)
      else M r s := by rfl

private lemma natCostOfIdx_pair_cast {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (B : BucketOrder n) {r s : Fin n} :
    ((if (B.bucketIdx r : ℕ) < (B.bucketIdx s : ℕ) then 100 - M r s
      else if (B.bucketIdx r : ℕ) = (B.bucketIdx s : ℕ) then natAbsDiff 50 (M r s)
      else M r s : ℕ) : ℝ) / 100 =
      |(B.toWeakOrderMatrix r s - B.toWeakOrderMatrix s r + 1) / 2 - scaledMatrix M r s| := by
  have hle : M r s ≤ 100 := hM.2.1 r s
  have hleR : (M r s : ℝ) ≤ 100 := by exact_mod_cast hle
  have h0R : (0 : ℝ) ≤ (M r s : ℝ) := Nat.cast_nonneg _
  simp only [BucketOrder.toWeakOrderMatrix_apply, scaledMatrix_apply]
  rcases lt_trichotomy (B.bucketIdx r : ℕ) (B.bucketIdx s : ℕ) with hlt | heq | hgt
  · have hnle : ¬ B.bucketIdx s ≤ B.bucketIdx r := not_le.2 hlt
    have hle' : B.bucketIdx r ≤ B.bucketIdx s := le_of_lt hlt
    rw [ite_eq_left_iff.2 (fun h ↦ absurd hlt h), Nat.cast_sub hle,
      ite_eq_left_iff.2 (fun h ↦ absurd hle' h), ite_eq_right_iff.2 (fun h ↦ absurd h hnle)]
    have hdiff : (1 - 0 + 1 : ℝ) / 2 - (M r s : ℝ) / 100 = (100 - (M r s : ℝ)) / 100 := by ring
    rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (by norm_num))]
    push_cast; ring
  · have hbe : B.bucketIdx r = B.bucketIdx s := Fin.ext heq
    have hlt' : ¬ (B.bucketIdx r : ℕ) < (B.bucketIdx s : ℕ) := by omega
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hlt'), ite_eq_left_iff.2 (fun h ↦ absurd heq h),
      ite_eq_left_iff.2 (fun h ↦ absurd hbe.le h), ite_eq_left_iff.2 (fun h ↦ absurd hbe.symm.le h)]
    have hmid : (1 - 1 + 1 : ℝ) / 2 - (M r s : ℝ) / 100 = (50 - (M r s : ℝ)) / 100 := by ring
    rw [hmid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    congr 1; unfold natAbsDiff
    by_cases h50 : 50 ≤ M r s
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd h50 h), Nat.cast_sub h50, abs_sub_comm, abs_of_nonneg]
      · simp
      · have h50R : (50 : ℝ) ≤ (M r s : ℝ) := by exact_mod_cast h50
        linarith
    · have h50' : M r s ≤ 50 := Nat.le_of_not_ge h50
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h h50), Nat.cast_sub h50', abs_of_nonneg]
      · simp
      · have h50R : (M r s : ℝ) ≤ 50 := by exact_mod_cast h50'
        linarith
  · have hlt' : ¬ (B.bucketIdx r : ℕ) < (B.bucketIdx s : ℕ) := not_lt.2 hgt.le
    have hne : (B.bucketIdx r : ℕ) ≠ (B.bucketIdx s : ℕ) := hgt.ne'
    have hle1 : ¬ B.bucketIdx r ≤ B.bucketIdx s := not_le.2 hgt
    have hle2 : B.bucketIdx s ≤ B.bucketIdx r := le_of_lt hgt
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hlt'), ite_eq_right_iff.2 (fun h ↦ absurd h hne),
      ite_eq_right_iff.2 (fun h ↦ absurd h hle1), ite_eq_left_iff.2 (fun h ↦ absurd hle2 h)]
    have hdiff : (0 - 1 + 1 : ℝ) / 2 - (M r s : ℝ) / 100 = -((M r s : ℝ) / 100) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]

/-- Exact rational equality
`obopDist B.bucketMatrix (scaledMatrix M) = (natCostOfIdx n M ...) / 100`. -/
theorem obopDist_bucketMatrix_scaledMatrix_eq {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) (B : BucketOrder n) :
    obopDist B.bucketMatrix (scaledMatrix M) =
      (natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) : ℝ) / 100 := by
  rw [B.obopDist_eq_obopObjectiveUpperSum hM.isPairOrderMatrix, obopObjectiveUpperSum_def,
    natCostOfIdx, foldUpperSum_eq]
  push_cast
  have hdiv : ∀ a b : ℝ, 2 * a = (2 * b) / 100 ↔ a = b / 100 := fun a b ↦ by
    constructor <;> intro h <;> linarith
  rw [hdiv, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ by
    have h := (natCostOfIdx_pair_cast hM B (r := r) (s := s)).symm
    push_cast at h
    simpa [div_eq_mul_inv] using h

/-- Evaluates `natCostOfIdx` directly for `BucketOrder.ofSurjective`. -/
theorem obopDist_ofSurjective_scaledMatrix {n p : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) (idx : Fin n → Fin p) (hsurj : Function.Surjective idx) :
    obopDist (BucketOrder.ofSurjective idx hsurj).bucketMatrix (scaledMatrix M) =
      (natCostOfIdx n M (fun r ↦ (idx r : ℕ)) : ℝ) / 100 := by
  rw [obopDist_bucketMatrix_scaledMatrix_eq hM]
  simp_rw [BucketOrder.bucketIdx_ofSurjective]

/-! ### Exact Integer LP Dual Certificates and Reduced-Cost Uniqueness -/

/-- Entrywise integer weight `2 * |50 - M r s|`. -/
@[expose] def obopPairA100 {n : ℕ} (M : Fin n → Fin n → ℕ) (r s : Fin n) : ℤ :=
  2 * |50 - (M r s : ℤ)|

/-- Exact integer affine coefficient `c100 M r s` (`r ≠ s`) satisfying
`100 * obopLinearForm (scaledMatrix M) x = obopConst100 n M + ∑_{r ≠ s} c100 M r s * x_{rs}`. -/
@[expose] def obopCoeff100 {n : ℕ} (M : Fin n → Fin n → ℕ) (r s : Fin n) : ℤ :=
  if r.1 < s.1 then -(2 * (M r s : ℤ) - obopPairA100 M r s)
  else if s.1 < r.1 then -(2 * (100 - (M s r : ℤ)) - obopPairA100 M s r)
  else 0

/-- Constant term of the integer-scaled OBOP linear form `100 * obopLinearForm`. -/
@[expose] def obopConst100 (n : ℕ) (M : Fin n → Fin n → ℕ) : ℤ :=
  foldUpperSumInt n fun r s ↦ 200 - obopPairA100 M r s

private lemma obopLinearForm_scaledMatrix_eq {n : ℕ} (M : Fin n → Fin n → ℕ)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    100 * obopLinearForm (scaledMatrix M) x =
      (obopConst100 n M : ℝ) + ∑ r : Fin n, ∑ s : Fin n, (obopCoeff100 M r s : ℝ) * x r s := by
  rw [obopLinearForm_def, Finset.mul_sum]
  have hconst : (obopConst100 n M : ℝ) = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
      (200 - (obopPairA100 M r s : ℝ)) := by
    rw [obopConst100, foldUpperSumInt_eq]; push_cast; rfl
  have hdiag : ∀ r : Fin n, (obopCoeff100 M r r : ℝ) * x r r = 0 := fun r ↦ by
    simp [obopCoeff100]
  have hsplit : (∑ r : Fin n, ∑ s : Fin n, (obopCoeff100 M r s : ℝ) * x r s) =
      (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), (obopCoeff100 M r s : ℝ) * x r s) +
      (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (· < r), (obopCoeff100 M r s : ℝ) * x r s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdisj : Disjoint (Finset.univ.filter (r < ·)) (Finset.univ.filter (· < r)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]
    have hunion : Finset.univ.filter (r < ·) ∪ Finset.univ.filter (· < r) =
        Finset.univ.erase r := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true, ne_eq]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun hne ↦ (lt_or_gt_of_ne hne).symm⟩
    rw [hunion, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hdiag r, zero_add]
  have hswap : (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (· < r), (obopCoeff100 M r s : ℝ) * x r s) =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·), (obopCoeff100 M s r : ℝ) * x s r := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simpa using hp)
      (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h ↦ by
        simp only [Sigma.mk.injEq] at h
        have hd : b = d := h.1
        subst hd
        have hc : a = c := eq_of_heq h.2
        subst hc; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hconst, hsplit, hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hlt : r.1 < s.1 := (Finset.mem_filter.1 hs).2
  have hnlt : ¬ s.1 < r.1 := not_lt.2 hlt.le
  have h1 : (obopCoeff100 M r s : ℝ) = -(2 * (M r s : ℝ) - (obopPairA100 M r s : ℝ)) := by
    rw [obopCoeff100, ite_eq_left_iff.2 fun h ↦ absurd hlt h]; push_cast; rfl
  have h2 : (obopCoeff100 M s r : ℝ) = -(2 * (100 - (M r s : ℝ)) - (obopPairA100 M r s : ℝ)) := by
    rw [obopCoeff100, ite_eq_right_iff.2 fun h ↦ absurd h hnlt,
      ite_eq_left_iff.2 fun h ↦ absurd hlt h]; push_cast; rfl
  have ha : (obopPairA100 M r s : ℝ) = 200 * |1 / 2 - (M r s : ℝ) / 100| := by
    rw [obopPairA100]; push_cast
    have : (1 / 2 - (M r s : ℝ) / 100) = (50 - (M r s : ℝ)) / 100 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]; ring
  rw [h1, h2, ha, scaledMatrix_apply]
  ring

/-- Computes `delta(r, s)` contributed to `x_{rs}` by comparability and transitivity multipliers. -/
@[expose] def dualDelta100 {n : ℕ} (comps : List (Fin n × Fin n × ℕ))
    (trans : List (Fin n × Fin n × Fin n × ℕ)) (r s : Fin n) : ℤ :=
  (comps.foldl (fun acc e ↦
    if (e.1 = r ∧ e.2.1 = s) ∨ (e.1 = s ∧ e.2.1 = r) then acc - (e.2.2 : ℤ) else acc) 0) +
  (trans.foldl (fun acc e ↦
    acc +
      (if (e.1 = r ∧ e.2.1 = s) ∨ (e.2.1 = r ∧ e.2.2.1 = s) then (e.2.2.2 : ℤ) else 0) -
      (if e.1 = r ∧ e.2.2.1 = s then (e.2.2.2 : ℤ) else 0)) 0)

/-- Sum of comparability constraint weights `(w : ℤ)`. -/
@[expose] def sumComps {n : ℕ} (comps : List (Fin n × Fin n × ℕ)) : ℤ :=
  comps.foldl (fun acc e ↦ acc + (e.2.2 : ℤ)) 0

/-- Sum of transitivity constraint weights `(w : ℤ)`. -/
@[expose] def sumTrans {n : ℕ} (trans : List (Fin n × Fin n × Fin n × ℕ)) : ℤ :=
  trans.foldl (fun acc e ↦ acc + (e.2.2.2 : ℤ)) 0

/-- Reduced coefficient `g_{rs} = obopCoeff100 M r s + dualDelta100 comps trans r s`. -/
@[expose] def dualGrad100 {n : ℕ} (M : Fin n → Fin n → ℕ) (comps : List (Fin n × Fin n × ℕ))
    (trans : List (Fin n × Fin n × Fin n × ℕ)) (r s : Fin n) : ℤ :=
  obopCoeff100 M r s + dualDelta100 comps trans r s

/-- Valid dual certificate check: validates that `comps` are strict `r < s`, `trans` are pairwise
distinct `(r, s, t)`, and `target ≤ obopConst100 + ∑ wc - ∑ wt - ∑ max(0, -g_{rs})`. -/
@[expose] def checkDual {n : ℕ} (M : Fin n → Fin n → ℕ) (comps : List (Fin n × Fin n × ℕ))
    (trans : List (Fin n × Fin n × Fin n × ℕ)) (target : ℤ) : Bool :=
  comps.all (fun e ↦ decide (e.1 < e.2.1)) &&
  trans.all (fun e ↦ decide (e.1 ≠ e.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ e.2.2.1 ≠ e.1)) &&
  decide (target ≤ obopConst100 n M + sumComps comps - sumTrans trans -
    foldSumInt n fun r ↦ foldSumInt n fun s ↦
      if r = s then 0 else max 0 (-dualGrad100 M comps trans r s))

private lemma foldl_sum_eq_sum_map {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring

private lemma sum_pair_ite {n : ℕ} (a b : Fin n) (g : Fin n → Fin n → ℝ) :
    (∑ r : Fin n, ∑ s : Fin n, if r = a ∧ s = b then g r s else 0) = g a b := by
  have h1 : ∀ r : Fin n, (∑ s : Fin n, if r = a ∧ s = b then g r s else 0) =
      if r = a then g r b else 0 := fun r ↦ by
    by_cases hr : r = a
    · subst hr
      simp [Finset.sum_ite_eq']
    · simp [hr]
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ]
  rw [ite_eq_left_iff.2 fun h ↦ absurd trivial h]

private lemma dualSum_identity {n : ℕ} (comps : List (Fin n × Fin n × ℕ))
    (trans : List (Fin n × Fin n × Fin n × ℕ))
    (hcomps : ∀ e ∈ comps, e.1 < e.2.1)
    (htrans : ∀ e ∈ trans, e.1 ≠ e.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ e.2.2.1 ≠ e.1)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    ((comps.map fun ⟨r, s, w⟩ ↦ (w : ℝ) * (x r s + x s r - 1)).sum) +
    ((trans.map fun ⟨r, s, t, w⟩ ↦ (w : ℝ) * (1 + x r t - x r s - x s t)).sum) =
      -((sumComps comps : ℝ) - (sumTrans trans : ℝ)) -
        ∑ r : Fin n, ∑ s : Fin n, (dualDelta100 comps trans r s : ℝ) * x r s := by
  have hcomp_term : ∀ a b : Fin n, ∀ w : ℕ, a < b →
      (w : ℝ) * (x a b + x b a - 1) = -(w : ℝ) -
        ∑ r : Fin n, ∑ s : Fin n,
          ((if (a = r ∧ b = s) ∨ (a = s ∧ b = r) then -(w : ℤ) else 0 : ℤ) : ℝ) * x r s := by
    intro a b w hab
    have hdisj : ∀ r s : Fin n, (if (a = r ∧ b = s) ∨ (a = s ∧ b = r) then -(w : ℤ) else 0 : ℤ) =
        (if r = a ∧ s = b then -(w : ℤ) else 0) + (if r = b ∧ s = a then -(w : ℤ) else 0) := by
      intro r s
      by_cases h1 : r = a ∧ s = b <;> by_cases h2 : r = b ∧ s = a
      · exact absurd (h1.1.symm.trans h2.1) hab.ne
      · have hor : (a = r ∧ b = s) ∨ (a = s ∧ b = r) := Or.inl ⟨h1.1.symm, h1.2.symm⟩
        rw [ite_eq_left_iff.2 (fun hn ↦ absurd hor hn),
          ite_eq_left_iff.2 (fun hn ↦ absurd h1 hn),
          ite_eq_right_iff.2 (fun hn ↦ absurd hn h2), add_zero]
      · have hor : (a = r ∧ b = s) ∨ (a = s ∧ b = r) := Or.inr ⟨h2.2.symm, h2.1.symm⟩
        rw [ite_eq_left_iff.2 (fun hn ↦ absurd hor hn),
          ite_eq_right_iff.2 (fun hn ↦ absurd hn h1),
          ite_eq_left_iff.2 (fun hn ↦ absurd h2 hn), zero_add]
      · have hor : ¬((a = r ∧ b = s) ∨ (a = s ∧ b = r)) := by
          rintro (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩)
          · exact h1 ⟨h1a.symm, h1b.symm⟩
          · exact h2 ⟨h2b.symm, h2a.symm⟩
        rw [ite_eq_right_iff.2 (fun hn ↦ absurd hn hor),
          ite_eq_right_iff.2 (fun hn ↦ absurd hn h1),
          ite_eq_right_iff.2 (fun hn ↦ absurd hn h2), add_zero]
    simp_rw [hdisj, Int.cast_add, add_mul, Finset.sum_add_distrib]
    have s1 : (∑ r : Fin n, ∑ s : Fin n,
        ((if r = a ∧ s = b then -(w : ℤ) else 0 : ℤ) : ℝ) * x r s) = -(w : ℝ) * x a b := by
      rw [← sum_pair_ite a b (fun r s ↦ (-(w : ℝ)) * x r s)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    have s2 : (∑ r : Fin n, ∑ s : Fin n,
        ((if r = b ∧ s = a then -(w : ℤ) else 0 : ℤ) : ℝ) * x r s) = -(w : ℝ) * x b a := by
      rw [← sum_pair_ite b a (fun r s ↦ (-(w : ℝ)) * x r s)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [s1, s2]; ring
  have htrans_term : ∀ a b c : Fin n, ∀ w : ℕ, a ≠ b ∧ b ≠ c ∧ c ≠ a →
      (w : ℝ) * (1 + x a c - x a b - x b c) = (w : ℝ) -
        ∑ r : Fin n, ∑ s : Fin n,
          (((if (a = r ∧ b = s) ∨ (b = r ∧ c = s) then (w : ℤ) else 0) -
            (if a = r ∧ c = s then (w : ℤ) else 0) : ℤ) : ℝ) * x r s := by
    intro a b c w ⟨hab, hbc, hca⟩
    have hdisj : ∀ r s : Fin n,
        ((if (a = r ∧ b = s) ∨ (b = r ∧ c = s) then (w : ℤ) else 0) -
          (if a = r ∧ c = s then (w : ℤ) else 0) : ℤ) =
        (if r = a ∧ s = b then (w : ℤ) else 0) + (if r = b ∧ s = c then (w : ℤ) else 0) -
          (if r = a ∧ s = c then (w : ℤ) else 0) := by
      intro r s
      have heq1 : ((a = r ∧ b = s) ∨ (b = r ∧ c = s)) ↔ (r = a ∧ s = b) ∨ (r = b ∧ s = c) := by
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h1.symm, h2.symm⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h1.symm, h2.symm⟩
      have heq2 : (a = r ∧ c = s) ↔ (r = a ∧ s = c) :=
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      simp_rw [heq1, heq2]
      by_cases h1 : r = a ∧ s = b <;> by_cases h2 : r = b ∧ s = c
      · exact absurd (h1.1.symm.trans h2.1) hab
      · rw [ite_eq_left_iff.2 (fun hn ↦ absurd (Or.inl h1) hn),
          ite_eq_left_iff.2 (fun hn ↦ absurd h1 hn),
          ite_eq_right_iff.2 (fun hn ↦ absurd hn h2), add_zero]
      · rw [ite_eq_left_iff.2 (fun hn ↦ absurd (Or.inr h2) hn),
          ite_eq_right_iff.2 (fun hn ↦ absurd hn h1),
          ite_eq_left_iff.2 (fun hn ↦ absurd h2 hn), zero_add]
      · have hor : ¬((r = a ∧ s = b) ∨ (r = b ∧ s = c)) := fun h ↦ h.elim h1 h2
        rw [ite_eq_right_iff.2 (fun hn ↦ absurd hn hor),
          ite_eq_right_iff.2 (fun hn ↦ absurd hn h1),
          ite_eq_right_iff.2 (fun hn ↦ absurd hn h2), zero_add]
    simp_rw [hdisj, Int.cast_sub, Int.cast_add, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have s1 : (∑ r : Fin n, ∑ s : Fin n,
        ((if r = a ∧ s = b then (w : ℤ) else 0 : ℤ) : ℝ) * x r s) = (w : ℝ) * x a b := by
      rw [← sum_pair_ite a b (fun r s ↦ (w : ℝ) * x r s)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    have s2 : (∑ r : Fin n, ∑ s : Fin n,
        ((if r = b ∧ s = c then (w : ℤ) else 0 : ℤ) : ℝ) * x r s) = (w : ℝ) * x b c := by
      rw [← sum_pair_ite b c (fun r s ↦ (w : ℝ) * x r s)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    have s3 : (∑ r : Fin n, ∑ s : Fin n,
        ((if r = a ∧ s = c then (w : ℤ) else 0 : ℤ) : ℝ) * x r s) = (w : ℝ) * x a c := by
      rw [← sum_pair_ite a c (fun r s ↦ (w : ℝ) * x r s)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [s1, s2, s3]; ring
  have hcomp_sum : (comps.map fun ⟨r, s, w⟩ ↦ (w : ℝ) * (x r s + x s r - 1)).sum =
      -(sumComps comps : ℝ) - ∑ r : Fin n, ∑ s : Fin n,
        ((comps.foldl (fun acc e ↦
          if (e.1 = r ∧ e.2.1 = s) ∨ (e.1 = s ∧ e.2.1 = r) then acc - (e.2.2 : ℤ) else acc)
          0 : ℤ) : ℝ) * x r s := by
    clear htrans htrans_term trans
    induction comps with
    | nil => simp [sumComps]
    | cons e tl ih =>
      rcases e with ⟨a, b, w⟩
      have hab : a < b := hcomps (a, b, w) List.mem_cons_self
      have htl := ih fun z hz ↦ hcomps z (List.mem_cons_of_mem _ hz)
      have hsc : sumComps ((a, b, w) :: tl) = (w : ℤ) + sumComps tl := by
        unfold sumComps; simp only [List.foldl_cons, zero_add]
        rw [foldl_sum_eq_sum_map, foldl_sum_eq_sum_map]; ring
      have hfold : ∀ r s : Fin n,
          ((a, b, w) :: tl).foldl (fun acc e ↦
            if (e.1 = r ∧ e.2.1 = s) ∨ (e.1 = s ∧ e.2.1 = r) then acc - (e.2.2 : ℤ) else acc) 0 =
          (if (a = r ∧ b = s) ∨ (a = s ∧ b = r) then -(w : ℤ) else 0) +
            tl.foldl (fun acc e ↦
              if (e.1 = r ∧ e.2.1 = s) ∨ (e.1 = s ∧ e.2.1 = r) then acc - (e.2.2 : ℤ) else acc)
              0 := by
        intro r s
        have hf : ∀ (l : List (Fin n × Fin n × ℕ)) (init : ℤ),
            l.foldl (fun acc e ↦
              if (e.1 = r ∧ e.2.1 = s) ∨ (e.1 = s ∧ e.2.1 = r) then acc - (e.2.2 : ℤ) else acc)
              init =
            init + (l.map fun e ↦
              if (e.1 = r ∧ e.2.1 = s) ∨ (e.1 = s ∧ e.2.1 = r) then -(e.2.2 : ℤ) else 0).sum := by
          intro l init
          induction l generalizing init with
          | nil => simp
          | cons hd tl' ih' =>
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            split_ifs <;> rw [ih'] <;> ring
        rw [List.foldl_cons, hf, hf]; split_ifs <;> ring
      have hsum_step : (∑ r : Fin n, ∑ s : Fin n,
          ((((a, b, w) :: tl).foldl (fun acc e ↦
            if (e.1 = r ∧ e.2.1 = s) ∨ (e.1 = s ∧ e.2.1 = r) then acc - (e.2.2 : ℤ) else acc)
            0 : ℤ) : ℝ) * x r s) =
          (∑ r : Fin n, ∑ s : Fin n,
            ((if (a = r ∧ b = s) ∨ (a = s ∧ b = r) then -(w : ℤ) else 0 : ℤ) : ℝ) * x r s) +
          (∑ r : Fin n, ∑ s : Fin n,
            ((tl.foldl (fun acc e ↦
              if (e.1 = r ∧ e.2.1 = s) ∨ (e.1 = s ∧ e.2.1 = r) then acc - (e.2.2 : ℤ) else acc)
              0 : ℤ) : ℝ) * x r s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hfold r s, Int.cast_add, add_mul]
      have hterm1 : (match (a, b, w) with | (r, s, w) => (w : ℝ) * (x r s + x s r - 1)) =
          (w : ℝ) * (x a b + x b a - 1) := by rfl
      rw [List.map_cons, List.sum_cons, hsc, Int.cast_add, hsum_step, htl, hterm1,
        hcomp_term a b w hab]
      push_cast; ring
  have htrans_sum : (trans.map fun ⟨r, s, t, w⟩ ↦ (w : ℝ) * (1 + x r t - x r s - x s t)).sum =
      (sumTrans trans : ℝ) - ∑ r : Fin n, ∑ s : Fin n,
        ((trans.foldl (fun acc e ↦
          acc +
            (if (e.1 = r ∧ e.2.1 = s) ∨ (e.2.1 = r ∧ e.2.2.1 = s) then (e.2.2.2 : ℤ) else 0) -
            (if e.1 = r ∧ e.2.2.1 = s then (e.2.2.2 : ℤ) else 0)) 0 : ℤ) : ℝ) * x r s := by
    clear hcomps hcomp_term hcomp_sum comps
    induction trans with
    | nil => simp [sumTrans]
    | cons e tl ih =>
      rcases e with ⟨a, b, c, w⟩
      have habc := htrans (a, b, c, w) List.mem_cons_self
      have htl := ih fun z hz ↦ htrans z (List.mem_cons_of_mem _ hz)
      have hst : sumTrans ((a, b, c, w) :: tl) = (w : ℤ) + sumTrans tl := by
        unfold sumTrans; simp only [List.foldl_cons, zero_add]
        rw [foldl_sum_eq_sum_map, foldl_sum_eq_sum_map]; ring
      have hfold : ∀ r s : Fin n,
          ((a, b, c, w) :: tl).foldl (fun acc e ↦
            acc +
              (if (e.1 = r ∧ e.2.1 = s) ∨ (e.2.1 = r ∧ e.2.2.1 = s) then (e.2.2.2 : ℤ) else 0) -
              (if e.1 = r ∧ e.2.2.1 = s then (e.2.2.2 : ℤ) else 0)) 0 =
          ((if (a = r ∧ b = s) ∨ (b = r ∧ c = s) then (w : ℤ) else 0) -
            (if a = r ∧ c = s then (w : ℤ) else 0)) +
            tl.foldl (fun acc e ↦
              acc +
                (if (e.1 = r ∧ e.2.1 = s) ∨ (e.2.1 = r ∧ e.2.2.1 = s) then (e.2.2.2 : ℤ) else 0) -
                (if e.1 = r ∧ e.2.2.1 = s then (e.2.2.2 : ℤ) else 0)) 0 := by
        intro r s
        have hf : ∀ (l : List (Fin n × Fin n × Fin n × ℕ)) (init : ℤ),
            l.foldl (fun acc e ↦
              acc +
                (if (e.1 = r ∧ e.2.1 = s) ∨ (e.2.1 = r ∧ e.2.2.1 = s) then (e.2.2.2 : ℤ) else 0) -
                (if e.1 = r ∧ e.2.2.1 = s then (e.2.2.2 : ℤ) else 0)) init =
            init + (l.map fun e ↦
              (if (e.1 = r ∧ e.2.1 = s) ∨ (e.2.1 = r ∧ e.2.2.1 = s) then (e.2.2.2 : ℤ) else 0) -
                (if e.1 = r ∧ e.2.2.1 = s then (e.2.2.2 : ℤ) else 0)).sum := by
          intro l init
          induction l generalizing init with
          | nil => simp
          | cons hd tl' ih' =>
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ih']; ring
        rw [List.foldl_cons, hf, hf]; dsimp; ring
      have hsum_step : (∑ r : Fin n, ∑ s : Fin n,
          ((((a, b, c, w) :: tl).foldl (fun acc e ↦
            acc +
              (if (e.1 = r ∧ e.2.1 = s) ∨ (e.2.1 = r ∧ e.2.2.1 = s) then (e.2.2.2 : ℤ) else 0) -
              (if e.1 = r ∧ e.2.2.1 = s then (e.2.2.2 : ℤ) else 0)) 0 : ℤ) : ℝ) * x r s) =
          (∑ r : Fin n, ∑ s : Fin n,
            (((if (a = r ∧ b = s) ∨ (b = r ∧ c = s) then (w : ℤ) else 0) -
              (if a = r ∧ c = s then (w : ℤ) else 0) : ℤ) : ℝ) * x r s) +
          (∑ r : Fin n, ∑ s : Fin n,
            ((tl.foldl (fun acc e ↦
              acc +
                (if (e.1 = r ∧ e.2.1 = s) ∨ (e.2.1 = r ∧ e.2.2.1 = s) then (e.2.2.2 : ℤ) else 0) -
                (if e.1 = r ∧ e.2.2.1 = s then (e.2.2.2 : ℤ) else 0)) 0 : ℤ) : ℝ) * x r s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hfold r s, Int.cast_add, add_mul]
      have hterm2 : (match (a, b, c, w) with
            | (r, s, t, w) => (w : ℝ) * (1 + x r t - x r s - x s t)) =
          (w : ℝ) * (1 + x a c - x a b - x b c) := by rfl
      rw [List.map_cons, List.sum_cons, hst, Int.cast_add, hsum_step, htl, hterm2,
        htrans_term a b c w habc]
      push_cast; ring
  rw [hcomp_sum, htrans_sum]
  simp only [dualDelta100, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma dual_decomp {n : ℕ} (M : Fin n → Fin n → ℕ)
    (comps : List (Fin n × Fin n × ℕ)) (trans : List (Fin n × Fin n × Fin n × ℕ))
    (hcomps : ∀ e ∈ comps, e.1 < e.2.1)
    (htrans : ∀ e ∈ trans, e.1 ≠ e.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ e.2.2.1 ≠ e.1)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    100 * obopLinearForm (scaledMatrix M) x =
      ((obopConst100 n M + sumComps comps - sumTrans trans -
        ∑ r : Fin n, ∑ s : Fin n,
          if r = s then (0 : ℤ) else max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) +
      (comps.map fun ⟨r, s, w⟩ ↦ (w : ℝ) * (x r s + x s r - 1)).sum +
      (trans.map fun ⟨r, s, t, w⟩ ↦ (w : ℝ) * (1 + x r t - x r s - x s t)).sum +
      ∑ r : Fin n, ∑ s : Fin n,
        (if r = s then 0 else ((max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) * (1 - x r s)) +
      ∑ r : Fin n, ∑ s : Fin n,
        (if r = s then 0 else
          ((dualGrad100 M comps trans r s + max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) *
            x r s) := by
  have hdiag : ∀ r : Fin n, (obopCoeff100 M r r : ℝ) = 0 := fun r ↦ by simp [obopCoeff100]
  have hdiag_dual : ∀ r : Fin n, dualDelta100 comps trans r r = 0 := by
    intro r; unfold dualDelta100
    have h1 : ∀ (l : List (Fin n × Fin n × ℕ)) (init : ℤ),
        (∀ e ∈ l, e.1 < e.2.1) →
        l.foldl (fun acc e ↦
          if (e.1 = r ∧ e.2.1 = r) ∨ (e.1 = r ∧ e.2.1 = r) then acc - (e.2.2 : ℤ) else acc)
          init = init := by
      intro l init hl; induction l generalizing init with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨a, b, w⟩
        have hab := hl (a, b, w) List.mem_cons_self
        rw [List.foldl_cons]
        have hif : ¬((a = r ∧ b = r) ∨ (a = r ∧ b = r)) := by
          rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> exact hab.ne (ha.trans hb.symm)
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hif]
        exact ih init fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
    have h2 : ∀ (l : List (Fin n × Fin n × Fin n × ℕ)) (init : ℤ),
        (∀ e ∈ l, e.1 ≠ e.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ e.2.2.1 ≠ e.1) →
        l.foldl (fun acc e ↦
          acc +
            (if (e.1 = r ∧ e.2.1 = r) ∨ (e.2.1 = r ∧ e.2.2.1 = r) then (e.2.2.2 : ℤ) else 0) -
            (if e.1 = r ∧ e.2.2.1 = r then (e.2.2.2 : ℤ) else 0)) init = init := by
      intro l init hl; induction l generalizing init with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨a, b, c, w⟩
        have ⟨hab, hbc, hca⟩ := hl (a, b, c, w) List.mem_cons_self
        rw [List.foldl_cons]
        have hf1 : ¬((a = r ∧ b = r) ∨ (b = r ∧ c = r)) := by
          rintro (⟨ha, hb⟩ | ⟨hb, hc⟩)
          · exact hab (ha.trans hb.symm)
          · exact hbc (hb.trans hc.symm)
        have hf2 : ¬(a = r ∧ c = r) := fun ⟨ha, hc⟩ ↦ hca (hc.trans ha.symm)
        have hstep : init +
            (if (a = r ∧ b = r) ∨ (b = r ∧ c = r) then (w : ℤ) else 0) -
            (if a = r ∧ c = r then (w : ℤ) else 0) = init := by
          rw [ite_eq_right_iff.2 fun h ↦ absurd h hf1,
            ite_eq_right_iff.2 fun h ↦ absurd h hf2]; ring
        dsimp at *; rw [hstep]
        exact ih init fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
    rw [h1 comps 0 hcomps, h2 trans 0 htrans]; rfl
  have hlin1 := obopLinearForm_scaledMatrix_eq M x
  have hdual1 := dualSum_identity comps trans hcomps htrans x
  have hcast : ((obopConst100 n M + sumComps comps - sumTrans trans -
      ∑ r : Fin n, ∑ s : Fin n,
        if r = s then (0 : ℤ) else max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) =
      (obopConst100 n M : ℝ) + (sumComps comps : ℝ) - (sumTrans trans : ℝ) -
      ∑ r : Fin n, ∑ s : Fin n,
        (if r = s then (0 : ℝ) else ((max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ)) := by
    simp only [Int.cast_sub, Int.cast_add, Int.cast_sum]
    have hsub : ∑ r : Fin n, ∑ s : Fin n,
        ((if r = s then (0 : ℤ) else max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) =
        ∑ r : Fin n, ∑ s : Fin n,
          (if r = s then (0 : ℝ) else ((max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [hsub]
  have hcomb : ∑ r : Fin n, ∑ s : Fin n,
      ((if r = s then (0 : ℝ) else
        ((max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) * (1 - x r s)) +
      (if r = s then (0 : ℝ) else
        ((dualGrad100 M comps trans r s + max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) *
          x r s) -
      (if r = s then (0 : ℝ) else ((max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ))) =
      ∑ r : Fin n, ∑ s : Fin n,
        ((obopCoeff100 M r s : ℝ) * x r s + (dualDelta100 comps trans r s : ℝ) * x r s) := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs; simp [hdiag r, hdiag_dual r]
    · simp only [hrs, ↓reduceIte, dualGrad100, Int.cast_add]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hcomb
  linarith

private lemma dual_all_check {n : ℕ} {M : Fin n → Fin n → ℕ} {comps : List (Fin n × Fin n × ℕ)}
    {trans : List (Fin n × Fin n × Fin n × ℕ)} {target : ℤ}
    (hc : checkDual M comps trans target = true) :
    (∀ e ∈ comps, e.1 < e.2.1) ∧
    (∀ e ∈ trans, e.1 ≠ e.2.1 ∧ e.2.1 ≠ e.2.2.1 ∧ e.2.2.1 ≠ e.1) ∧
    target ≤ obopConst100 n M + sumComps comps - sumTrans trans -
      ∑ r : Fin n, ∑ s : Fin n,
        if r = s then (0 : ℤ) else max 0 (-dualGrad100 M comps trans r s) := by
  unfold checkDual at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨hc1, hc2⟩, hc3⟩
  rw [List.all_eq_true] at hc1 hc2
  refine ⟨fun e he ↦ of_decide_eq_true (hc1 e he), fun e he ↦ of_decide_eq_true (hc2 e he), ?_⟩
  have hle := of_decide_eq_true hc3
  simpa only [foldSumInt_eq] using hle

/-- Certifies `target / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M)` for all `B : BucketOrder n`
from `checkDual M comps trans target = true`. -/
theorem obopDist_ge_of_checkDual {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) (comps : List (Fin n × Fin n × ℕ))
    (trans : List (Fin n × Fin n × Fin n × ℕ)) (target : ℤ)
    (hc : checkDual M comps trans target = true) (B : BucketOrder n) :
    (target : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M) := by
  rcases dual_all_check hc with ⟨hcomps, htrans, htar⟩
  have hwo := B.isWeakOrderFeasible_toWeakOrderMatrix
  rw [B.obopDist_eq_obopLinearForm hM.isPairOrderMatrix, div_le_iff₀ (by norm_num)]
  have hd := dual_decomp M comps trans hcomps htrans B.toWeakOrderMatrix
  have h1 : 0 ≤ (comps.map fun ⟨r, s, w⟩ ↦
      (w : ℝ) * (B.toWeakOrderMatrix r s + B.toWeakOrderMatrix s r - 1)).sum :=
    List.sum_nonneg fun z hz ↦ by
      rcases List.mem_map.1 hz with ⟨⟨r, s, w⟩, hmem, rfl⟩
      have hab := hcomps (r, s, w) hmem
      have hcomp := hasWeakOrderComparability_iff.1 hwo.comparability r s hab
      exact mul_nonneg (Nat.cast_nonneg w) (by linarith)
  have h2 : 0 ≤ (trans.map fun ⟨r, s, t, w⟩ ↦
      (w : ℝ) * (1 + B.toWeakOrderMatrix r t - B.toWeakOrderMatrix r s -
        B.toWeakOrderMatrix s t)).sum :=
    List.sum_nonneg fun z hz ↦ by
      rcases List.mem_map.1 hz with ⟨⟨r, s, t, w⟩, hmem, rfl⟩
      rcases htrans (r, s, t, w) hmem with ⟨hrs, hst, htr⟩
      have htr' := hasWeakOrderTransitivity_iff.1 hwo.transitivity r s t hrs hst htr
      exact mul_nonneg (Nat.cast_nonneg w) (by linarith)
  have h3 : 0 ≤ ∑ r : Fin n, ∑ s : Fin n,
      (if r = s then (0 : ℝ) else
        ((max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) * (1 - B.toWeakOrderMatrix r s)) :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ by
      by_cases hrs : r = s
      · simp [hrs]
      · simp only [hrs, ↓reduceIte]
        have hle := hwo.binary.le_one hrs
        have hnn : (0 : ℤ) ≤ max 0 (-dualGrad100 M comps trans r s) := le_max_left _ _
        exact mul_nonneg (Int.cast_nonneg hnn) (by linarith)
  have h4 : 0 ≤ ∑ r : Fin n, ∑ s : Fin n,
      (if r = s then (0 : ℝ) else
        ((dualGrad100 M comps trans r s + max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) *
          B.toWeakOrderMatrix r s) :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ by
      by_cases hrs : r = s
      · simp [hrs]
      · simp only [hrs, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ B.toWeakOrderMatrix r s := hwo.binary.nonneg hrs
        have hgz : 0 ≤ dualGrad100 M comps trans r s + max 0 (-dualGrad100 M comps trans r s) := by
          omega
        exact mul_nonneg (Int.cast_nonneg hgz) hnn
  have htarR : (target : ℝ) ≤ ((obopConst100 n M + sumComps comps - sumTrans trans -
      ∑ r : Fin n, ∑ s : Fin n,
        if r = s then (0 : ℤ) else max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) := by
    exact_mod_cast htar
  linarith

/-- On `n = 0` items, any passing dual certificate has nonpositive target (`target ≤ 0`). -/
theorem checkDual_zero_nonpos (M : Fin 0 → Fin 0 → ℕ) (comps : List (Fin 0 × Fin 0 × ℕ))
    (trans : List (Fin 0 × Fin 0 × Fin 0 × ℕ)) (target : ℤ)
    (hc : checkDual M comps trans target = true) : target ≤ 0 := by
  have hdu := hc
  rw [checkDual, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdu
  have hcom : sumComps comps = 0 := by
    cases comps with
    | nil => rfl
    | cons e _ => exact absurd e.1.isLt (Nat.not_lt_zero _)
  have htr : sumTrans trans = 0 := by
    cases trans with
    | nil => rfl
    | cons e _ => exact absurd e.1.isLt (Nat.not_lt_zero _)
  have hconst0 : obopConst100 0 M = 0 := by simp [obopConst100, foldUpperSumInt_eq]
  have hfsum0 : (foldSumInt 0 fun r ↦ foldSumInt 0 fun s ↦
      if r = s then 0 else max 0 (-dualGrad100 M comps trans r s)) = 0 := by
    simp [foldSumInt_eq]
  have hle0 := hdu.2
  rw [hconst0, hcom, htr, hfsum0] at hle0
  omega

/-- Checks whether a dual certificate forces every optimal `(B.bucketIdx r ≤ B.bucketIdx s)`
except possibly for pairs in `exceptions`. -/
@[expose] def checkDualStrict {n : ℕ} (M : Fin n → Fin n → ℕ) (comps : List (Fin n × Fin n × ℕ))
    (trans : List (Fin n × Fin n × Fin n × ℕ)) (target : ℤ)
    (expected : Fin n → Fin n → Bool) (exceptions : List (Fin n × Fin n)) : Bool :=
  checkDual M comps trans target &&
  Fin.foldl n (fun acc r ↦ acc && Fin.foldl n (fun acc2 s ↦ acc2 &&
    (decide (r = s) || decide ((r, s) ∈ exceptions) ||
      let g := dualGrad100 M comps trans r s
      if expected r s then decide (g < 0) else decide (0 < g))) true) true

theorem checkDualStrict_def {n : ℕ} (M : Fin n → Fin n → ℕ) (comps : List (Fin n × Fin n × ℕ))
    (trans : List (Fin n × Fin n × Fin n × ℕ)) (target : ℤ)
    (expected : Fin n → Fin n → Bool) (exceptions : List (Fin n × Fin n)) :
    checkDualStrict M comps trans target expected exceptions =
      (checkDual M comps trans target &&
        Fin.foldl n (fun acc r ↦ acc && Fin.foldl n (fun acc2 s ↦ acc2 &&
          (decide (r = s) || decide ((r, s) ∈ exceptions) ||
            let g := dualGrad100 M comps trans r s
            if expected r s then decide (g < 0) else decide (0 < g))) true) true) := by rfl

theorem checkDual_of_checkDualStrict {n : ℕ} {M : Fin n → Fin n → ℕ}
    {comps : List (Fin n × Fin n × ℕ)} {trans : List (Fin n × Fin n × Fin n × ℕ)}
    {target : ℤ} {expected : Fin n → Fin n → Bool} {exceptions : List (Fin n × Fin n)}
    (hs : checkDualStrict M comps trans target expected exceptions = true) :
    checkDual M comps trans target = true := by
  unfold checkDualStrict at hs
  exact (Eq.mp (Bool.and_eq_true _ _) hs).1

/-- Under `checkDualStrict`, any bucket order attaining `obopDist ≤ target / 100` agrees with
`expected r s` on every distinct pair `(r, s) ∉ exceptions`. -/
theorem bucketIdx_le_iff_of_checkDualStrict {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) (comps : List (Fin n × Fin n × ℕ))
    (trans : List (Fin n × Fin n × Fin n × ℕ)) (target : ℤ)
    (expected : Fin n → Fin n → Bool) (exceptions : List (Fin n × Fin n))
    (hs : checkDualStrict M comps trans target expected exceptions = true)
    {B : BucketOrder n} (hle : obopDist B.bucketMatrix (scaledMatrix M) ≤ (target : ℝ) / 100)
    {r s : Fin n} (hrs : r ≠ s) (hnot : (r, s) ∉ exceptions) :
    B.bucketIdx r ≤ B.bucketIdx s ↔ expected r s = true := by
  unfold checkDualStrict at hs
  rw [Bool.and_eq_true] at hs
  rcases dual_all_check hs.1 with ⟨hcomps, htrans, htar⟩
  have hwo := B.isWeakOrderFeasible_toWeakOrderMatrix
  have h1 : 0 ≤ (comps.map fun ⟨a, b, w⟩ ↦
      (w : ℝ) * (B.toWeakOrderMatrix a b + B.toWeakOrderMatrix b a - 1)).sum :=
    List.sum_nonneg fun z hz ↦ by
      rcases List.mem_map.1 hz with ⟨⟨a, b, w⟩, hmem, rfl⟩
      exact mul_nonneg (Nat.cast_nonneg w)
        (by linarith [hasWeakOrderComparability_iff.1 hwo.comparability a b (hcomps _ hmem)])
  have h2 : 0 ≤ (trans.map fun ⟨a, b, c, w⟩ ↦
      (w : ℝ) * (1 + B.toWeakOrderMatrix a c - B.toWeakOrderMatrix a b -
        B.toWeakOrderMatrix b c)).sum :=
    List.sum_nonneg fun z hz ↦ by
      rcases List.mem_map.1 hz with ⟨⟨a, b, c, w⟩, hmem, rfl⟩
      rcases htrans _ hmem with ⟨hab, hbc, hca⟩
      exact mul_nonneg (Nat.cast_nonneg w)
        (by linarith [hasWeakOrderTransitivity_iff.1 hwo.transitivity a b c hab hbc hca])
  have h3_term : ∀ a b : Fin n, 0 ≤ (if a = b then (0 : ℝ) else
      ((max 0 (-dualGrad100 M comps trans a b) : ℤ) : ℝ) * (1 - B.toWeakOrderMatrix a b)) := by
    intro a b; by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      have hnn : (0 : ℤ) ≤ max 0 (-dualGrad100 M comps trans a b) := le_max_left _ _
      exact mul_nonneg (Int.cast_nonneg hnn) (by linarith [hwo.binary.le_one hab])
  have h4_term : ∀ a b : Fin n, 0 ≤ (if a = b then (0 : ℝ) else
      ((dualGrad100 M comps trans a b + max 0 (-dualGrad100 M comps trans a b) : ℤ) : ℝ) *
        B.toWeakOrderMatrix a b) := by
    intro a b; by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      have hgz : 0 ≤ dualGrad100 M comps trans a b + max 0 (-dualGrad100 M comps trans a b) := by
        omega
      exact mul_nonneg (Int.cast_nonneg hgz) (hwo.binary.nonneg hab)
  have hd := dual_decomp M comps trans hcomps htrans B.toWeakOrderMatrix
  rw [B.obopDist_eq_obopLinearForm hM.isPairOrderMatrix] at hle
  have htarR : (target : ℝ) ≤ ((obopConst100 n M + sumComps comps - sumTrans trans -
      ∑ r : Fin n, ∑ s : Fin n,
        if r = s then (0 : ℤ) else max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) := by
    exact_mod_cast htar
  have hlin : 100 * obopLinearForm (scaledMatrix M) B.toWeakOrderMatrix ≤ (target : ℝ) := by
    linarith
  have hsum3 : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else
      ((max 0 (-dualGrad100 M comps trans a b) : ℤ) : ℝ) * (1 - B.toWeakOrderMatrix a b)) :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ h3_term a b
  have hsum4 : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else
      ((dualGrad100 M comps trans a b + max 0 (-dualGrad100 M comps trans a b) : ℤ) : ℝ) *
        B.toWeakOrderMatrix a b) :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ h4_term a b
  have h3_zero : (∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else
      ((max 0 (-dualGrad100 M comps trans a b) : ℤ) : ℝ) * (1 - B.toWeakOrderMatrix a b))) = 0 := by
    linarith
  have h4_zero : (∑ a : Fin n, ∑ b : Fin n, (if a = b then (0 : ℝ) else
      ((dualGrad100 M comps trans a b + max 0 (-dualGrad100 M comps trans a b) : ℤ) : ℝ) *
        B.toWeakOrderMatrix a b)) = 0 := by
    linarith
  have hrs_3 : ((max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) *
      (1 - B.toWeakOrderMatrix r s) = 0 := by
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ h3_term a b)).1 h3_zero r (Finset.mem_univ r)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ h3_term r b)).1 ha s (Finset.mem_univ s)
    simpa [hrs] using hb
  have hrs_4 : ((dualGrad100 M comps trans r s + max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) *
      B.toWeakOrderMatrix r s = 0 := by
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ h4_term a b)).1 h4_zero r (Finset.mem_univ r)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ h4_term r b)).1 ha s (Finset.mem_univ s)
    simpa [hrs] using hb
  have hcheck_all : ∀ a b : Fin n, (decide (a = b) || decide ((a, b) ∈ exceptions) ||
      let g := dualGrad100 M comps trans a b
      if expected a b then decide (g < 0) else decide (0 < g)) = true := by
    have hb2 := hs.2
    have htop := foldl_and2_eq_true (fun _ : Fin n ↦ true) (fun a b ↦
        decide (a = b) || decide ((a, b) ∈ exceptions) ||
          let g := dualGrad100 M comps trans a b
          if expected a b then decide (g < 0) else decide (0 < g))
    have hsimp : Fin.foldl n (fun acc a ↦ acc && Fin.foldl n (fun acc2 b ↦ acc2 &&
        (decide (a = b) || decide ((a, b) ∈ exceptions) ||
          let g := dualGrad100 M comps trans a b
          if expected a b then decide (g < 0) else decide (0 < g))) true) true =
        Fin.foldl n (fun acc a ↦ acc && true && Fin.foldl n (fun acc2 b ↦ acc2 &&
          (decide (a = b) || decide ((a, b) ∈ exceptions) ||
            let g := dualGrad100 M comps trans a b
            if expected a b then decide (g < 0) else decide (0 < g))) true) true := by
      congr 1; funext acc a; simp
    rw [hsimp] at hb2
    exact (htop.1 hb2).2
  have hc_rs := hcheck_all r s
  simp only [Bool.or_eq_true, decide_eq_true_eq, hrs, false_or, hnot] at hc_rs
  rcases hbool : expected r s
  · simp only [hbool, Bool.false_eq_true, ↓reduceIte] at hc_rs ⊢
    have hpos : 0 < dualGrad100 M comps trans r s := of_decide_eq_true hc_rs
    have hpos2 : (0 : ℝ) < ((dualGrad100 M comps trans r s +
        max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : 0 < dualGrad100 M comps trans r s +
        max 0 (-dualGrad100 M comps trans r s))
    have hzero : B.toWeakOrderMatrix r s = 0 := (mul_eq_zero.1 hrs_4).resolve_left hpos2.ne'
    rw [BucketOrder.toWeakOrderMatrix_apply] at hzero
    split_ifs at hzero with hle_idx
    · norm_num at hzero
    · simpa using hle_idx
  · simp only [hbool, ↓reduceIte] at hc_rs ⊢
    have hneg : dualGrad100 M comps trans r s < 0 := of_decide_eq_true hc_rs
    have hpos : (0 : ℝ) < ((max 0 (-dualGrad100 M comps trans r s) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : 0 < max 0 (-dualGrad100 M comps trans r s))
    have hzero : 1 - B.toWeakOrderMatrix r s = 0 := (mul_eq_zero.1 hrs_3).resolve_left hpos.ne'
    have h1eq : B.toWeakOrderMatrix r s = 1 := by linarith
    rw [BucketOrder.toWeakOrderMatrix_apply] at h1eq
    split_ifs at h1eq with hle_idx
    · exact iff_true_intro hle_idx
    · norm_num at h1eq

end

end Papers.arxiv_2511_19345
