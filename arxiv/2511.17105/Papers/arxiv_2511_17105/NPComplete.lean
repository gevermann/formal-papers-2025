module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import Papers.arxiv_2511_17105.Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Completeness of UJSSP and Downward-Recursive SSP

This module complements `Papers.arxiv_2511_17105.Hardness` by constructing polynomial-time
rational verifiers (`checkUJSSP`, `checkDownwardRecursiveSSP`) using `Decoder.list Decoder.unary`
and bounded-growth rational folds for `ratSeqReward` and `ratSeqCost`. Combining with `ujssp_npHard`
and `downwardRecursiveSSP_npHard` establishes full **NP-completeness** for both UJSSP and
downward-recursive SSP (Section 3.3, Theorem 3 and line 276 of `arXiv:2511.17105`), unconditionally
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2511_17105.ratSeqReward`, `Papers.arxiv_2511_17105.ratSeqCost`,
  `Papers.arxiv_2511_17105.ratSeqNetProfit`: polynomial-time rational evaluators of job sequences.
* `Papers.arxiv_2511_17105.checkUJSSP`, `Papers.arxiv_2511_17105.checkDownwardRecursiveSSP`:
  polynomial-time witness verifiers.

## Main results

* `Papers.arxiv_2511_17105.ujssp_mem_NP`, `Papers.arxiv_2511_17105.ujssp_npComplete`:
  UJSSP is in `NP` and is `NPComplete`.
* `Papers.arxiv_2511_17105.downwardRecursiveSSP_mem_NP`,
  `Papers.arxiv_2511_17105.downwardRecursiveSSP_npComplete`: downward-recursive SSP is in `NP`
  and is `NPComplete` (Section 3.3, line 276).
* `Papers.arxiv_2511_17105.ujssp_yes_witness`, `Papers.arxiv_2511_17105.ujssp_no_witness`:
  concrete non-degenerate YES and NO witnesses.
-/

public section

namespace Papers.arxiv_2511_17105

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Rational sequence evaluation -/

/-- Rational expected reward of a list of rational jobs `(π, r, c)` evaluated in order. -/
def ratSeqReward (l : List (ℚ × ℚ × ℚ)) : ℚ :=
  l.reverse.foldl (fun acc j => j.1 * (j.2.1 + acc)) 0

/-- Rational total cost of a list of rational jobs `(π, r, c)`. -/
def ratSeqCost (l : List (ℚ × ℚ × ℚ)) : ℚ :=
  l.foldl (fun acc j => acc + j.2.2) 0

/-- Rational expected net profit of a list of rational jobs `(π, r, c)`. -/
def ratSeqNetProfit (l : List (ℚ × ℚ × ℚ)) : ℚ :=
  ratSeqReward l - ratSeqCost l

private theorem ratSeqReward_nil : ratSeqReward [] = 0 := rfl

private theorem ratSeqReward_cons (j : ℚ × ℚ × ℚ) (l : List (ℚ × ℚ × ℚ)) :
    ratSeqReward (j :: l) = j.1 * (j.2.1 + ratSeqReward l) := by
  simp [ratSeqReward]

private theorem ratSeqCost_eq_sum (l : List (ℚ × ℚ × ℚ)) :
    ratSeqCost l = (l.map fun j => j.2.2).sum := by
  have hgen : ∀ (acc : ℚ) (l : List (ℚ × ℚ × ℚ)),
      l.foldl (fun a j => a + j.2.2) acc = acc + (l.map fun j => j.2.2).sum := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons j l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  simpa [ratSeqCost] using hgen 0 l

private theorem ratSeqReward_cast_eq {jobs : List (ℚ × ℚ × ℚ)} (h : ValidUJSSPJobs jobs)
    (σ : List (Fin jobs.length)) :
    (ratSeqReward (σ.map fun i => jobs[i]) : ℝ) =
      seqReward (toUJSSPInstance jobs h) σ := by
  induction σ with
  | nil => simp [ratSeqReward_nil, seqReward_nil]
  | cons i rest ih =>
    rw [List.map_cons, ratSeqReward_cons, seqReward_cons, ← ih,
      toUJSSPInstance_prob, toUJSSPInstance_reward]
    simp only [Rat.cast_mul, Rat.cast_add]

private theorem ratSeqNetProfit_cast_eq {jobs : List (ℚ × ℚ × ℚ)} (h : ValidUJSSPJobs jobs)
    (σ : List (Fin jobs.length)) :
    (ratSeqNetProfit (σ.map fun i => jobs[i]) : ℝ) =
      seqNetProfit (toUJSSPInstance jobs h) σ := by
  rw [ratSeqNetProfit, seqNetProfit_eq, Rat.cast_sub, ratSeqReward_cast_eq h, ratSeqCost_eq_sum,
    List.map_map]
  congr 1
  induction σ with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Rat.cast_add, ih,
      toUJSSPInstance_cost]

/-! ### Boolean syntax and witness checks -/

/-- Boolean check for `ValidUJSSPJobs`. -/
def validUJSSPJobsBool (jobs : List (ℚ × ℚ × ℚ)) : Bool :=
  jobs.all fun j =>
    decide (0 ≤ j.1) && decide (j.1 ≤ 1) && decide (0 ≤ j.2.1) && decide (0 ≤ j.2.2)

private theorem validUJSSPJobsBool_eq_true_iff (jobs : List (ℚ × ℚ × ℚ)) :
    validUJSSPJobsBool jobs = true ↔ ValidUJSSPJobs jobs := by
  rw [validUJSSPJobs_iff]
  simp [validUJSSPJobsBool, and_assoc]

/-- Boolean check that all success probabilities satisfy `π_j < 1`. -/
def probsLtOneBool (jobs : List (ℚ × ℚ × ℚ)) : Bool :=
  jobs.all fun j => decide (j.1 < 1)

private theorem probsLtOneBool_eq_true_iff (jobs : List (ℚ × ℚ × ℚ)) (h : ValidUJSSPJobs jobs) :
    probsLtOneBool jobs = true ↔ ∀ j : Fin jobs.length, (toUJSSPInstance jobs h).prob j < 1 := by
  simp only [probsLtOneBool, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall j
    have hlt := hall jobs[j] (List.getElem_mem _)
    rw [toUJSSPInstance_prob]
    exact_mod_cast hlt
  · intro hall j hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    have hlt := hall ⟨i, hi⟩
    rw [toUJSSPInstance_prob] at hlt
    exact_mod_cast hlt

/-- Boolean pairwise distinctness check for a list of unary indices. -/
def isNodupUnary (l : List ℕ) : Bool :=
  (List.range l.length).all fun a =>
    (List.range l.length).all fun b =>
      decide (a = b) || decide (l.getD a 0 ≠ l.getD b 0)

private theorem isNodupUnary_eq_true_iff (l : List ℕ) : isNodupUnary l = true ↔ l.Nodup := by
  simp only [isNodupUnary, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hij
    rcases h i.1 i.2 j.1 j.2 with heq | hne
    · exact Fin.ext heq
    · rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at hne
      exact (hne hij).elim
  · intro hinj a ha b hb
    by_cases hab : a = b
    · exact Or.inl hab
    · refine Or.inr fun hget => hab ?_
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hget
      exact congrArg Fin.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hget)

/-- Boolean strict-monotonicity check for a list of unary indices. -/
def isStrictMonoUnary (l : List ℕ) : Bool :=
  (List.range l.length).all fun a =>
    (List.range l.length).all fun b =>
      decide (b ≤ a) || decide (l.getD a 0 < l.getD b 0)

private theorem isStrictMonoUnary_eq_true_iff (l : List ℕ) :
    isStrictMonoUnary l = true ↔ l.Pairwise (· < ·) := by
  simp only [isStrictMonoUnary, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    rcases h i hi j hj with hle | hlt
    · omega
    · rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hlt
  · intro hpw a ha b hb
    by_cases hba : b ≤ a
    · exact Or.inl hba
    · refine Or.inr ?_
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
      exact hpw a b ha hb (by omega)

/-- Boolean check that rational jobs are Z-ordered (cross-multiplied, division-free). -/
def isZOrderedJobsBool (jobs : List (ℚ × ℚ × ℚ)) : Bool :=
  (List.range jobs.length).all fun a =>
    (List.range jobs.length).all fun b =>
      decide (b < a) ||
        let ji := jobs.getD a (0, 0, 0)
        let jj := jobs.getD b (0, 0, 0)
        decide (jj.1 * jj.2.1 * (1 - ji.1) ≤ ji.1 * ji.2.1 * (1 - jj.1))

private theorem isZOrderedJobsBool_eq_true_iff (jobs : List (ℚ × ℚ × ℚ))
    (h : ValidUJSSPJobs jobs) :
    isZOrderedJobsBool jobs = true ↔ (toUJSSPInstance jobs h).IsZOrdered := by
  simp only [isZOrderedJobsBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  rw [UJSSPInstance.isZOrdered_iff]
  constructor
  · intro hall i j hij
    rcases hall i.1 i.2 j.1 j.2 with hlt | hle
    · have : i.1 ≤ j.1 := hij
      omega
    · rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at hle
      rw [toUJSSPInstance_prob, toUJSSPInstance_prob, toUJSSPInstance_reward,
        toUJSSPInstance_reward]
      exact_mod_cast hle
  · intro hz a ha b hb
    by_cases hba : b < a
    · exact Or.inl hba
    · refine Or.inr ?_
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
      have hle := hz (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) (show a ≤ b by omega)
      rw [toUJSSPInstance_prob, toUJSSPInstance_prob, toUJSSPInstance_reward,
        toUJSSPInstance_reward] at hle
      exact_mod_cast hle

/-- Polynomial-time witness check for `UJSSPDecision` given a unary index sequence `idxs`. -/
def checkUJSSP (x : UJSSPDecisionInstance × List ℕ) : Bool :=
  validUJSSPJobsBool x.1.jobs &&
    x.2.all (fun i => decide (i < x.1.jobs.length)) &&
    isNodupUnary x.2 &&
    decide (x.1.target ≤ ratSeqNetProfit (x.2.map fun i => x.1.jobs.getD i (0, 0, 0)))

/-- Polynomial-time witness check for `DownwardRecursiveSSPDecision` given a strictly increasing
unary index list `idxs`. -/
def checkDownwardRecursiveSSP (x : UJSSPDecisionInstance × List ℕ) : Bool :=
  validUJSSPJobsBool x.1.jobs &&
    probsLtOneBool x.1.jobs &&
    isZOrderedJobsBool x.1.jobs &&
    x.2.all (fun i => decide (i < x.1.jobs.length)) &&
    isStrictMonoUnary x.2 &&
    decide (x.1.target ≤ ratSeqNetProfit (x.2.map fun i => x.1.jobs.getD i (0, 0, 0)))

/-! ### Polynomial-time certificates for the verifiers -/

section PolyTimeVerifiers

attribute [local irreducible] encRat encIntBin encNat encUnary

private theorem length_encJob_le_bounds (j : ℚ × ℚ × ℚ) {B : ℕ}
    (hB : (encJob j).length ≤ B) :
    j.1.num.natAbs < 2 ^ B ∧ j.1.den < 2 ^ B ∧
    j.2.1.num.natAbs < 2 ^ B ∧ j.2.1.den < 2 ^ B ∧
    j.2.2.num.natAbs < 2 ^ B ∧ j.2.2.den < 2 ^ B := by
  have h1 : (encRat j.1).length ≤ B :=
    (length_le_encPair_left encRat (encPair encRat encRat) j).trans hB
  have h23 : (encPair encRat encRat j.2).length ≤ B :=
    (length_le_encPair_right encRat (encPair encRat encRat) j).trans hB
  have h2 : (encRat j.2.1).length ≤ B := (length_le_encPair_left encRat encRat j.2).trans h23
  have h3 : (encRat j.2.2).length ≤ B := (length_le_encPair_right encRat encRat j.2).trans h23
  refine ⟨
    (natAbs_num_lt_two_pow_length_encRat j.1).trans_le (Nat.pow_le_pow_right (by norm_num) h1),
    (den_lt_two_pow_length_encRat j.1).trans_le (Nat.pow_le_pow_right (by norm_num) h1),
    (natAbs_num_lt_two_pow_length_encRat j.2.1).trans_le (Nat.pow_le_pow_right (by norm_num) h2),
    (den_lt_two_pow_length_encRat j.2.1).trans_le (Nat.pow_le_pow_right (by norm_num) h2),
    (natAbs_num_lt_two_pow_length_encRat j.2.2).trans_le (Nat.pow_le_pow_right (by norm_num) h3),
    (den_lt_two_pow_length_encRat j.2.2).trans_le (Nat.pow_le_pow_right (by norm_num) h3)⟩

private theorem ratSeqReward_step_bounds {acc : ℚ} {j : ℚ × ℚ × ℚ} {B i : ℕ}
    (hjB : (encJob j).length ≤ B)
    (hN : acc.num.natAbs < 2 ^ (3 * i * B + 2 * i + 1))
    (hD : acc.den < 2 ^ (2 * i * B + 1)) :
    (j.1 * (j.2.1 + acc)).num.natAbs < 2 ^ (3 * (i + 1) * B + 2 * (i + 1) + 1) ∧
    (j.1 * (j.2.1 + acc)).den < 2 ^ (2 * (i + 1) * B + 1) := by
  obtain ⟨hpN, hpD, hrN, hrD, _, _⟩ := length_encJob_le_bounds j hjB
  constructor
  · have haddN := Rat.natAbs_num_add_le j.2.1 acc
    have hmulN := Rat.natAbs_num_mul_le j.1 (j.2.1 + acc)
    have h1 : j.2.1.num.natAbs * acc.den < 2 ^ (B + (2 * i * B + 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hrN hD
    have h2 : acc.num.natAbs * j.2.1.den < 2 ^ ((3 * i * B + 2 * i + 1) + B) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hN hrD
    have hle1 : 2 ^ (B + (2 * i * B + 1)) ≤ 2 ^ ((3 * i * B + 2 * i + 1) + B) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hsumN : (j.2.1 + acc).num.natAbs < 2 ^ ((3 * i * B + 2 * i + 1) + B + 1) := by
      rw [pow_succ]; omega
    have htot : j.1.num.natAbs * (j.2.1 + acc).num.natAbs <
        2 ^ (B + ((3 * i * B + 2 * i + 1) + B + 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hpN hsumN
    exact lt_of_le_of_lt hmulN (lt_of_lt_of_le htot (Nat.pow_le_pow_right (by norm_num)
      (by nlinarith)))
  · have haddD := Rat.den_add_le j.2.1 acc
    have hmulD := Rat.den_mul_le j.1 (j.2.1 + acc)
    have h1 : j.2.1.den * acc.den < 2 ^ (B + (2 * i * B + 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hrD hD
    have h2 : j.1.den * (j.2.1 + acc).den < 2 ^ (B + (B + (2 * i * B + 1))) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hpD (lt_of_le_of_lt haddD h1)
    exact lt_of_le_of_lt hmulD (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num)
      (by nlinarith)))

private theorem ratSeqCost_step_bounds {acc : ℚ} {j : ℚ × ℚ × ℚ} {B i : ℕ}
    (hjB : (encJob j).length ≤ B)
    (hN : acc.num.natAbs < 2 ^ (2 * i * B + i + 1))
    (hD : acc.den < 2 ^ (i * B + 1)) :
    (acc + j.2.2).num.natAbs < 2 ^ (2 * (i + 1) * B + (i + 1) + 1) ∧
    (acc + j.2.2).den < 2 ^ ((i + 1) * B + 1) := by
  obtain ⟨_, _, _, _, hcN, hcD⟩ := length_encJob_le_bounds j hjB
  constructor
  · have haddN := Rat.natAbs_num_add_le acc j.2.2
    have h1 : acc.num.natAbs * j.2.2.den < 2 ^ ((2 * i * B + i + 1) + B) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hN hcD
    have h2 : j.2.2.num.natAbs * acc.den < 2 ^ (B + (i * B + 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hcN hD
    have hle2 : 2 ^ (B + (i * B + 1)) ≤ 2 ^ ((2 * i * B + i + 1) + B) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hsum : (acc + j.2.2).num.natAbs < 2 ^ ((2 * i * B + i + 1) + B + 1) := by
      rw [pow_succ]; omega
    exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  · have haddD := Rat.den_add_le acc j.2.2
    have h1 : acc.den * j.2.2.den < 2 ^ ((i * B + 1) + B) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hD hcD
    exact lt_of_le_of_lt haddD (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num)
      (by nlinarith)))

private theorem computableInPolyTime_ratSeqReward :
    ComputableInPolyTime ratSeqReward (encList encJob) encRat := by
  have hstep : ComputableInPolyTime
      (fun p : ℚ × (ℚ × ℚ × ℚ) => p.2.1 * (p.2.2.1 + p.1))
      (encPair encRat encJob) encRat :=
    rat_mul' (snd _ _).fst' (rat_add' (snd _ _).snd'.fst' (fst _ _))
  unfold ratSeqReward
  refine (foldl_spec (list := List.reverse) (init := fun _ => (0 : ℚ))
    (step := fun acc j => j.1 * (j.2.1 + acc))
    (listReverse encJob) (const 0) hstep
    (fun l consumed acc =>
      let B := (encList encJob l).length
      acc.num.natAbs < 2 ^ (3 * consumed.length * B + 2 * consumed.length + 1) ∧
      acc.den < 2 ^ (2 * consumed.length * B + 1))
    (fun _ => by simp)
    (fun l consumed acc j hpref h => by
      have hjmem : j ∈ l := List.mem_reverse.mp (hpref.subset (by simp))
      have hjB := length_le_encList_of_mem encJob hjmem
      have hlen : (consumed ++ [j]).length = consumed.length + 1 := by simp
      rw [hlen]
      exact ratSeqReward_step_bounds hjB h.1 h.2)
    (size := fun l =>
      let B := (encList encJob l).length
      12 * (B + 1) ^ 2 + 10)
    (PolyBounded.of_forall_le 22 2 fun l => by
      dsimp only
      have h1 : 1 ≤ ((encList encJob l).length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega)
    (fun l consumed acc hpref h => by
      have hclen : consumed.length ≤ (encList encJob l).length := by
        have h1 : consumed.length ≤ l.reverse.length := hpref.length_le
        rw [List.length_reverse] at h1
        exact h1.trans (length_le_length_encList encJob l)
      have hNsz := Nat.size_le.mpr h.1
      have hDsz := Nat.size_le.mpr h.2
      rw [length_encRat]
      nlinarith)).1

private theorem computableInPolyTime_ratSeqCost :
    ComputableInPolyTime ratSeqCost (encList encJob) encRat := by
  have hstep : ComputableInPolyTime (fun p : ℚ × (ℚ × ℚ × ℚ) => p.1 + p.2.2.2)
      (encPair encRat encJob) encRat :=
    rat_add' (fst _ _) (snd _ _).snd'.snd'
  unfold ratSeqCost
  refine (foldl_spec (list := id) (init := fun _ => (0 : ℚ))
    (step := fun acc j => acc + j.2.2)
    id' (const 0) hstep
    (fun l consumed acc =>
      let B := (encList encJob l).length
      acc.num.natAbs < 2 ^ (2 * consumed.length * B + consumed.length + 1) ∧
      acc.den < 2 ^ (consumed.length * B + 1))
    (fun _ => by simp)
    (fun l consumed acc j hpref h => by
      have hjmem : j ∈ l := hpref.subset (by simp)
      have hjB := length_le_encList_of_mem encJob hjmem
      have hlen : (consumed ++ [j]).length = consumed.length + 1 := by simp
      rw [hlen]
      exact ratSeqCost_step_bounds hjB h.1 h.2)
    (size := fun l =>
      let B := (encList encJob l).length
      10 * (B + 1) ^ 2 + 10)
    (PolyBounded.of_forall_le 20 2 fun l => by
      dsimp only
      have h1 : 1 ≤ ((encList encJob l).length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega)
    (fun l consumed acc hpref h => by
      have hclen : consumed.length ≤ (encList encJob l).length :=
        hpref.length_le.trans (length_le_length_encList encJob l)
      have hNsz := Nat.size_le.mpr h.1
      have hDsz := Nat.size_le.mpr h.2
      rw [length_encRat]
      nlinarith)).1

private theorem computableInPolyTime_ratSeqNetProfit :
    ComputableInPolyTime ratSeqNetProfit (encList encJob) encRat :=
  rat_sub' computableInPolyTime_ratSeqReward computableInPolyTime_ratSeqCost

private theorem computableInPolyTime_ujsspJobs :
    ComputableInPolyTime UJSSPDecisionInstance.jobs encUJSSP (encList encJob) :=
  ((fst (encList encJob) encRat).comp (of_eq (f := fun x : UJSSPDecisionInstance =>
    (x.jobs, x.target)) (encIn := encUJSSP) (encOut := encPair (encList encJob) encRat)
    fun x => (encUJSSP_apply x).symm))

private theorem computableInPolyTime_ujsspTarget :
    ComputableInPolyTime UJSSPDecisionInstance.target encUJSSP encRat :=
  ((snd (encList encJob) encRat).comp (of_eq (f := fun x : UJSSPDecisionInstance =>
    (x.jobs, x.target)) (encIn := encUJSSP) (encOut := encPair (encList encJob) encRat)
    fun x => (encUJSSP_apply x).symm))

private theorem computableInPolyTime_validUJSSPJobsBool :
    ComputableInPolyTime validUJSSPJobsBool (encList encJob) encBool := by
  unfold validUJSSPJobsBool
  refine allWithInput id' ?_
  have hpi : ComputableInPolyTime (fun p : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => p.2.1)
      (encPair (encList encJob) encJob) encRat := (snd _ _).fst'
  have hrew : ComputableInPolyTime (fun p : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => p.2.2.1)
      (encPair (encList encJob) encJob) encRat := (snd _ _).snd'.fst'
  have hcost : ComputableInPolyTime (fun p : List (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) => p.2.2.2)
      (encPair (encList encJob) encJob) encRat := (snd _ _).snd'.snd'
  exact bool_and'
    (bool_and' (bool_and' (rat_le' (const 0) hpi) (rat_le' hpi (const 1)))
      (rat_le' (const 0) hrew))
    (rat_le' (const 0) hcost)

private theorem computableInPolyTime_probsLtOneBool :
    ComputableInPolyTime probsLtOneBool (encList encJob) encBool := by
  unfold probsLtOneBool
  exact allWithInput id' (rat_lt' (snd _ _).fst' (const 1))

private theorem computableInPolyTime_isNodupUnary :
    ComputableInPolyTime isNodupUnary (encList encUnary) encBool := by
  unfold isNodupUnary
  have hr : ComputableInPolyTime (fun l : List ℕ => List.range l.length)
      (encList encUnary) (encList encUnary) :=
    range.comp (length_list encUnary)
  refine allWithInput hr ?_
  refine allWithInput (hr.comp (fst _ _)) ?_
  let enc3 := encPair (encPair (encList encUnary) encUnary) encUnary
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) enc3 (encList encUnary) :=
    (fst _ _).fst'
  have ha : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) enc3 encUnary :=
    (fst _ _).snd'
  have hb : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) enc3 encUnary := snd _ _
  have hga := listGetDWithInput hl ha 0
  have hgb := listGetDWithInput hl hb 0
  have hne : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => decide (p.1.1.getD p.1.2 0 ≠ p.1.1.getD p.2 0))
      enc3 encBool :=
    (bool_not.comp (decide_eq' hga hgb)).of_enc_eq fun p => by
      simp [decide_not]
  exact bool_or' (decide_eq' ha hb) hne

private theorem computableInPolyTime_isStrictMonoUnary :
    ComputableInPolyTime isStrictMonoUnary (encList encUnary) encBool := by
  unfold isStrictMonoUnary
  have hr : ComputableInPolyTime (fun l : List ℕ => List.range l.length)
      (encList encUnary) (encList encUnary) :=
    range.comp (length_list encUnary)
  refine allWithInput hr ?_
  refine allWithInput (hr.comp (fst _ _)) ?_
  let enc3 := encPair (encPair (encList encUnary) encUnary) encUnary
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) enc3 (encList encUnary) :=
    (fst _ _).fst'
  have ha : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) enc3 encUnary :=
    (fst _ _).snd'
  have hb : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) enc3 encUnary := snd _ _
  have hga := listGetDWithInput hl ha 0
  have hgb := listGetDWithInput hl hb 0
  exact bool_or' (unary_le' hb ha) (unary_lt' hga hgb)

private theorem computableInPolyTime_isZOrderedJobsBool :
    ComputableInPolyTime isZOrderedJobsBool (encList encJob) encBool := by
  unfold isZOrderedJobsBool
  have hr : ComputableInPolyTime (fun l : List (ℚ × ℚ × ℚ) => List.range l.length)
      (encList encJob) (encList encUnary) :=
    range.comp (length_list encJob)
  refine allWithInput hr ?_
  refine allWithInput (hr.comp (fst _ _)) ?_
  let enc3 := encPair (encPair (encList encJob) encUnary) encUnary
  have hl : ComputableInPolyTime (fun p : (List (ℚ × ℚ × ℚ) × ℕ) × ℕ => p.1.1)
      enc3 (encList encJob) := (fst _ _).fst'
  have ha : ComputableInPolyTime (fun p : (List (ℚ × ℚ × ℚ) × ℕ) × ℕ => p.1.2)
      enc3 encUnary := (fst _ _).snd'
  have hb : ComputableInPolyTime (fun p : (List (ℚ × ℚ × ℚ) × ℕ) × ℕ => p.2)
      enc3 encUnary := snd _ _
  have hji := listGetDWithInput hl ha (0, 0, 0)
  have hjj := listGetDWithInput hl hb (0, 0, 0)
  have hlhs := rat_mul' (rat_mul' hjj.fst' hjj.snd'.fst') (rat_sub' (const 1) hji.fst')
  have hrhs := rat_mul' (rat_mul' hji.fst' hji.snd'.fst') (rat_sub' (const 1) hjj.fst')
  exact bool_or' (unary_lt' hb ha) (rat_le' hlhs hrhs)

private theorem computableInPolyTime_checkUJSSP :
    ComputableInPolyTime checkUJSSP (encPair encUJSSP (encList encUnary)) encBool := by
  let encIn := encPair encUJSSP (encList encUnary)
  have hjobs : ComputableInPolyTime (fun x : UJSSPDecisionInstance × List ℕ => x.1.jobs)
      encIn (encList encJob) := computableInPolyTime_ujsspJobs.comp (fst _ _)
  have htgt : ComputableInPolyTime (fun x : UJSSPDecisionInstance × List ℕ => x.1.target)
      encIn encRat := computableInPolyTime_ujsspTarget.comp (fst _ _)
  have hidxs : ComputableInPolyTime (fun x : UJSSPDecisionInstance × List ℕ => x.2)
      encIn (encList encUnary) := snd _ _
  have hval := computableInPolyTime_validUJSSPJobsBool.comp hjobs
  have hbounds : ComputableInPolyTime
      (fun x : UJSSPDecisionInstance × List ℕ => x.2.all fun i => decide (i < x.1.jobs.length))
      encIn encBool :=
    allWithInput hidxs (unary_lt' (snd _ _) ((length_list encJob).comp (hjobs.comp (fst _ _))))
  have hnd := computableInPolyTime_isNodupUnary.comp hidxs
  have hsel : ComputableInPolyTime
      (fun x : UJSSPDecisionInstance × List ℕ => x.2.map fun i => x.1.jobs.getD i (0, 0, 0))
      encIn (encList encJob) :=
    mapWithInput hidxs (listGetDWithInput (hjobs.comp (fst _ _)) (snd _ _) (0, 0, 0))
  have hprof : ComputableInPolyTime
      (fun x : UJSSPDecisionInstance × List ℕ =>
        decide (x.1.target ≤ ratSeqNetProfit (x.2.map fun i => x.1.jobs.getD i (0, 0, 0))))
      encIn encBool :=
    rat_le' htgt (computableInPolyTime_ratSeqNetProfit.comp hsel)
  unfold checkUJSSP
  exact bool_and' (bool_and' (bool_and' hval hbounds) hnd) hprof

private theorem computableInPolyTime_checkDownwardRecursiveSSP :
    ComputableInPolyTime checkDownwardRecursiveSSP
      (encPair encUJSSP (encList encUnary)) encBool := by
  let encIn := encPair encUJSSP (encList encUnary)
  have hjobs : ComputableInPolyTime (fun x : UJSSPDecisionInstance × List ℕ => x.1.jobs)
      encIn (encList encJob) := computableInPolyTime_ujsspJobs.comp (fst _ _)
  have htgt : ComputableInPolyTime (fun x : UJSSPDecisionInstance × List ℕ => x.1.target)
      encIn encRat := computableInPolyTime_ujsspTarget.comp (fst _ _)
  have hidxs : ComputableInPolyTime (fun x : UJSSPDecisionInstance × List ℕ => x.2)
      encIn (encList encUnary) := snd _ _
  have hval := computableInPolyTime_validUJSSPJobsBool.comp hjobs
  have hlt1 := computableInPolyTime_probsLtOneBool.comp hjobs
  have hzord := computableInPolyTime_isZOrderedJobsBool.comp hjobs
  have hbounds : ComputableInPolyTime
      (fun x : UJSSPDecisionInstance × List ℕ => x.2.all fun i => decide (i < x.1.jobs.length))
      encIn encBool :=
    allWithInput hidxs (unary_lt' (snd _ _) ((length_list encJob).comp (hjobs.comp (fst _ _))))
  have hmono := computableInPolyTime_isStrictMonoUnary.comp hidxs
  have hsel : ComputableInPolyTime
      (fun x : UJSSPDecisionInstance × List ℕ => x.2.map fun i => x.1.jobs.getD i (0, 0, 0))
      encIn (encList encJob) :=
    mapWithInput hidxs (listGetDWithInput (hjobs.comp (fst _ _)) (snd _ _) (0, 0, 0))
  have hprof : ComputableInPolyTime
      (fun x : UJSSPDecisionInstance × List ℕ =>
        decide (x.1.target ≤ ratSeqNetProfit (x.2.map fun i => x.1.jobs.getD i (0, 0, 0))))
      encIn encBool :=
    rat_le' htgt (computableInPolyTime_ratSeqNetProfit.comp hsel)
  unfold checkDownwardRecursiveSSP
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hval hlt1) hzord) hbounds) hmono)
    hprof

end PolyTimeVerifiers

/-! ### NP-membership and NP-completeness -/

private theorem length_encList_unary_le (inst : UJSSPDecisionInstance) (b : List ℕ)
    (hlen : b.length ≤ inst.jobs.length) (hmem : ∀ i ∈ b, i < inst.jobs.length) :
    (encList encUnary b).length ≤
      (2 * Polynomial.X ^ 2 + Polynomial.X).eval (encUJSSP inst).length := by
  have hn : inst.jobs.length ≤ (encUJSSP inst).length := by
    have h1 := length_le_length_encList encJob inst.jobs
    have h2 : (encList encJob inst.jobs).length ≤ (encUJSSP inst).length := by
      rw [encUJSSP_apply]
      exact length_le_encPair_left (encList encJob) encRat (inst.jobs, inst.target)
    exact h1.trans h2
  have hbound : (encList encUnary b).length ≤ b.length * (2 * inst.jobs.length + 1) :=
    length_encList_le encUnary b (b := inst.jobs.length) fun i hi => by
      simp only [encUnary_apply, List.length_replicate]
      exact (hmem i hi).le
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  nlinarith

private theorem attach_map_jobs_eq (jobs : List (ℚ × ℚ × ℚ)) (b : List ℕ)
    (hlt : ∀ i ∈ b, i < jobs.length) :
    (b.attach.map fun x => jobs[(⟨x.1, hlt x.1 x.2⟩ : Fin jobs.length)]) =
      b.map (fun i => jobs.getD i (0, 0, 0)) := by
  induction b with
  | nil => simp
  | cons i l ih =>
    have hi : i < jobs.length := hlt i List.mem_cons_self
    have hl : ∀ j ∈ l, j < jobs.length := fun j hj => hlt j (List.mem_cons_of_mem _ hj)
    simp only [List.attach_cons, List.map_cons, List.map_map, List.getD_eq_getElem _ _ hi]
    congr 1
    exact ih hl

/-- `UJSSPDecision` belongs to `NP`. -/
theorem ujssp_mem_NP : UJSSPDecision ∈ NP encUJSSP := by
  refine mem_NP_of_check (Decoder.list Decoder.unary)
    (p := 2 * Polynomial.X ^ 2 + Polynomial.X)
    computableInPolyTime_checkUJSSP ?_ ?_
  · intro inst b hchk
    simp only [checkUJSSP, Bool.and_eq_true, validUJSSPJobsBool_eq_true_iff, List.all_eq_true,
      decide_eq_true_eq, isNodupUnary_eq_true_iff] at hchk
    obtain ⟨⟨⟨hvalid, hlt⟩, hnd⟩, hprof⟩ := hchk
    let σ : List (Fin inst.jobs.length) := b.attach.map fun x => ⟨x.1, hlt x.1 x.2⟩
    have hσ_nd : σ.Nodup := by
      dsimp only [σ]
      rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
      intro x _ y _ hxy
      exact Subtype.ext (congrArg Fin.val hxy)
    have hmap_eq : σ.map (fun i => inst.jobs[i]) =
        b.map (fun i => inst.jobs.getD i (0, 0, 0)) := by
      dsimp only [σ]
      rw [List.map_map]
      exact attach_map_jobs_eq inst.jobs b hlt
    rw [mem_ujsspDecision_iff]
    refine ⟨hvalid, σ, hσ_nd, ?_⟩
    rw [← ratSeqNetProfit_cast_eq hvalid σ, hmap_eq]
    exact_mod_cast hprof
  · intro inst hmem
    obtain ⟨hvalid, σ, hnd, hprof⟩ := (mem_ujsspDecision_iff inst).mp hmem
    refine ⟨σ.map Fin.val, ?_, ?_⟩
    · have hmap_eq : (σ.map Fin.val).map (fun i => inst.jobs.getD i (0, 0, 0)) =
          σ.map (fun i => inst.jobs[i]) := by
        rw [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, List.getD_eq_getElem _ _ i.2]
        rfl
      simp only [checkUJSSP, Bool.and_eq_true, validUJSSPJobsBool_eq_true_iff, List.all_eq_true,
        List.mem_map, decide_eq_true_eq, isNodupUnary_eq_true_iff]
      refine ⟨⟨⟨hvalid, ?_⟩, hnd.map Fin.val_injective⟩, ?_⟩
      · rintro _ ⟨i, _, rfl⟩; exact i.2
      · rw [hmap_eq]
        rw [← ratSeqNetProfit_cast_eq hvalid σ] at hprof
        exact_mod_cast hprof
    · refine length_encList_unary_le inst (σ.map Fin.val) ?_ ?_
      · rw [List.length_map, ← List.toFinset_card_of_nodup hnd]
        simpa using Finset.card_le_univ σ.toFinset
      · intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact i.2

/-- **UJSSP is NP-complete**, proved unconditionally under standard Lean axioms. -/
theorem ujssp_npComplete : NPComplete encUJSSP UJSSPDecision :=
  ⟨ujssp_mem_NP, ujssp_npHard⟩

/-- `DownwardRecursiveSSPDecision` belongs to `NP`. -/
theorem downwardRecursiveSSP_mem_NP : DownwardRecursiveSSPDecision ∈ NP encUJSSP := by
  refine mem_NP_of_check (Decoder.list Decoder.unary)
    (p := 2 * Polynomial.X ^ 2 + Polynomial.X)
    computableInPolyTime_checkDownwardRecursiveSSP ?_ ?_
  · intro inst b hchk
    simp only [checkDownwardRecursiveSSP, Bool.and_eq_true, validUJSSPJobsBool_eq_true_iff,
      List.all_eq_true, decide_eq_true_eq, isStrictMonoUnary_eq_true_iff] at hchk
    obtain ⟨⟨⟨⟨⟨hvalid, hlt1_b⟩, hzord_b⟩, hlt⟩, hpw⟩, hprof⟩ := hchk
    have hlt1 : ∀ j, (toUJSSPInstance inst.jobs hvalid).prob j < 1 :=
      (probsLtOneBool_eq_true_iff inst.jobs hvalid).mp hlt1_b
    have hzord : (toUJSSPInstance inst.jobs hvalid).IsZOrdered :=
      (isZOrderedJobsBool_eq_true_iff inst.jobs hvalid).mp hzord_b
    let σ : List (Fin inst.jobs.length) := b.attach.map fun x => ⟨x.1, hlt x.1 x.2⟩
    have hσ_nd : σ.Nodup := by
      have hnd : b.Nodup := hpw.imp ne_of_lt
      dsimp only [σ]
      rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
      intro x _ y _ hxy
      exact Subtype.ext (congrArg Fin.val hxy)
    have hmap_eq : σ.map (fun i => inst.jobs[i]) =
        b.map (fun i => inst.jobs.getD i (0, 0, 0)) := by
      dsimp only [σ]
      rw [List.map_map]
      exact attach_map_jobs_eq inst.jobs b hlt
    rw [mem_downwardRecursiveSSPDecision_iff]
    refine ⟨hvalid, hlt1, hzord, σ.toFinset, ?_⟩
    rw [ujsspToSSP_netProfit_eq]
    have hle := seqNetProfit_le_subsetNetProfit (toUJSSPInstance inst.jobs hvalid) hzord hσ_nd
    have hprofR : (inst.target : ℝ) ≤ seqNetProfit (toUJSSPInstance inst.jobs hvalid) σ := by
      rw [← ratSeqNetProfit_cast_eq hvalid σ, hmap_eq]
      exact_mod_cast hprof
    exact hprofR.trans hle
  · intro inst hmem
    obtain ⟨hvalid, hlt1, hzord, S, hprof⟩ := (mem_downwardRecursiveSSPDecision_iff inst).mp hmem
    rw [ujsspToSSP_netProfit_eq, ← seqNetProfit_subsetSeq] at hprof
    set σ := subsetSeq S
    have hnd : σ.Nodup := subsetSeq_nodup S
    refine ⟨σ.map Fin.val, ?_, ?_⟩
    · have hmap_eq : (σ.map Fin.val).map (fun i => inst.jobs.getD i (0, 0, 0)) =
          σ.map (fun i => inst.jobs[i]) := by
        rw [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, List.getD_eq_getElem _ _ i.2]
        rfl
      have hpw : (σ.map Fin.val).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact (subsetSeq_pairwise_lt S).imp fun h => h
      simp only [checkDownwardRecursiveSSP, Bool.and_eq_true, validUJSSPJobsBool_eq_true_iff,
        List.all_eq_true, List.mem_map, decide_eq_true_eq, isStrictMonoUnary_eq_true_iff]
      refine ⟨⟨⟨⟨⟨hvalid, (probsLtOneBool_eq_true_iff inst.jobs hvalid).mpr hlt1⟩,
        (isZOrderedJobsBool_eq_true_iff inst.jobs hvalid).mpr hzord⟩, ?_⟩, hpw⟩, ?_⟩
      · rintro _ ⟨i, _, rfl⟩; exact i.2
      · rw [hmap_eq]
        rw [← ratSeqNetProfit_cast_eq hvalid σ] at hprof
        exact_mod_cast hprof
    · refine length_encList_unary_le inst (σ.map Fin.val) ?_ ?_
      · rw [List.length_map, ← List.toFinset_card_of_nodup hnd]
        simpa using Finset.card_le_univ σ.toFinset
      · intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact i.2

/-- **Downward-recursive SSP is NP-complete** (Section 3.3, line 276), proved unconditionally under
standard Lean axioms. -/
theorem downwardRecursiveSSP_npComplete : NPComplete encUJSSP DownwardRecursiveSSPDecision :=
  ⟨downwardRecursiveSSP_mem_NP, downwardRecursiveSSP_npHard⟩

/-! ### Non-degenerate concrete witnesses -/

/-- Non-trivial YES-instance of `UJSSPDecision` and `DownwardRecursiveSSPDecision` from
`[2, 3, 6]`. -/
theorem ujssp_yes_witness :
    pppToUJSSP [2, 3, 6] ∈ UJSSPDecision ∧
      pppToUJSSP [2, 3, 6] ∈ DownwardRecursiveSSPDecision :=
  ⟨(pppToUJSSP_mem_iff [2, 3, 6]).mpr productPartition_yes_witness,
   (pppToUJSSP_mem_drSSP_iff [2, 3, 6]).mpr productPartition_yes_witness⟩

/-- Non-trivial NO-instance of `UJSSPDecision` and `DownwardRecursiveSSPDecision` from
`[2, 3, 5]`. -/
theorem ujssp_no_witness :
    pppToUJSSP [2, 3, 5] ∉ UJSSPDecision ∧
      pppToUJSSP [2, 3, 5] ∉ DownwardRecursiveSSPDecision :=
  ⟨fun h => productPartition_no_witness ((pppToUJSSP_mem_iff [2, 3, 5]).mp h),
   fun h => productPartition_no_witness ((pppToUJSSP_mem_drSSP_iff [2, 3, 5]).mp h)⟩

end Papers.arxiv_2511_17105
