module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Jaehn, Niklas Jost, "Approximation
   guarantees for Hub Covering Problems", arXiv:2503.02566, https://arxiv.org/abs/2503.02566.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_02566/README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import Papers.arxiv_2503_02566.Hierarchy

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import Mathlib.Data.List.GetD

/-!
# Inapproximability of SA 2 and SA 1 (Lemma 3 / `\label{lem3}`)

Formalizes Lemma 3 (`\label{lem3}`, `main.tex`, lines 672–798) and
its SA 1 corollary (`main.tex:159, 356, 383`) under standard Lean axioms:

1. **The paper's exact `n`-Queens Completion → SA 2 reduction (`main.tex:679–798`)**:
   * `NQueensCompletionInstance`, `encNQueens`, `queensNonAttacking`, `NQueensCompletion`;
   * `nQueensToHCP2`: creates `n` row branches, `n²` board-square hubs, `n²` pairwise tasks,
     non-attacking hub-to-hub edges, and fixed-queen / row branch-to-hub edges;
   * `polyTimeReducible_nQueens_sa2Feasible`: exact polynomial-time many-one reduction preserving
     feasibility 1-to-1;
   * `threeQueensC3_not_solvable` and `threeQueensC3_invalid_a2_b1`: formalization of the paper's
     `3`-Queens example with a queen fixed on `c3` (Figures 8–11, `main.tex:695–796`).
2. **Unconditional NP-completeness and inapproximability of SA 2 and SA 1**:
   * `threeColoringToHCP2` reduces `Cslib.Complexity.ThreeColoring` (`ThreeColoring_npHard`) to
     `SA2FeasibleLang` in polynomial time, proving `SA2FeasibleLang_npHard` and
     `SA2FeasibleLang_npComplete` unconditionally under standard Lean axioms;
   * `lemma3_sa2_no_polytime_approx`: no polynomial-time `ρ`-approximation algorithm exists for
     SA 2 (for any ratio function `ρ`) unless `P = NP`;
   * `corollary_sa1_no_polytime_approx`: via Lemma 2 (`SA 2 ≤_p SA 1`), no polynomial-time
     `ρ`-approximation algorithm exists for SA 1 unless `P = NP`.
-/

public section

namespace Papers.arxiv_2503_02566

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Decision language `SA2FeasibleLang` and polynomial-time well-formedness checks -/

/-- The decision problem of testing whether a well-formed Variant 2 instance (with tasks in range
and every branch participating in a task, per `main.tex:232`) admits a feasible SA 2 solution. -/
@[expose] def SA2FeasibleLang : Set HCP2Instance :=
  {I | I.TasksInRange ∧ I.EveryBranchInTask ∧ I.SA2Feasible}

/-- Executable check for `I.TasksInRange`. -/
@[expose] def tasksInRangeBool (I : HCP2Instance) : Bool :=
  I.tasks.all fun p => decide (p.1 < I.numBranches) && decide (p.2 < I.numBranches)

/-- Executable check for `I.EveryBranchInTask`. -/
@[expose] def everyBranchInTaskBool (I : HCP2Instance) : Bool :=
  (List.range I.numBranches).all fun b =>
    I.tasks.any fun p => decide (p.1 = b) || decide (p.2 = b)

/-- Specification of `tasksInRangeBool`. -/
theorem tasksInRangeBool_eq_true_iff (I : HCP2Instance) :
    tasksInRangeBool I = true ↔ I.TasksInRange := by
  simp only [tasksInRangeBool, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- Specification of `everyBranchInTaskBool`. -/
theorem everyBranchInTaskBool_eq_true_iff (I : HCP2Instance) :
    everyBranchInTaskBool I = true ↔ I.EveryBranchInTask := by
  simp only [everyBranchInTaskBool, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_range]
  constructor
  · intro h b hb
    obtain ⟨p, hp, heq⟩ := h b hb
    rcases heq with rfl | rfl
    · exact ⟨p.2, Or.inl hp⟩
    · exact ⟨p.1, Or.inr hp⟩
  · intro h b hb
    obtain ⟨b', hmem | hmem⟩ := h b hb
    · exact ⟨(b, b'), hmem, Or.inl rfl⟩
    · exact ⟨(b', b), hmem, Or.inr rfl⟩

/-- `tasksInRangeBool` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_tasksInRangeBool :
    ComputableInPolyTime tasksInRangeBool encHCP2 encBool := by
  unfold tasksInRangeBool
  refine allWithInput (encHCP2_tasks_polyTime id') ?_
  have hnb : ComputableInPolyTime (fun p : HCP2Instance × (ℕ × ℕ) => p.1.numBranches)
      (encPair encHCP2 (encPair encNat encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (encHCP2_numBranches_polyTime (fst _ _))
  exact ComputableInPolyTime.bool_and'
    (binary_lt' ((fst _ _).comp (snd _ _)) hnb)
    (binary_lt' ((snd _ _).comp (snd _ _)) hnb)

/-- `everyBranchInTaskBool` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_everyBranchInTaskBool :
    ComputableInPolyTime everyBranchInTaskBool encHCP2 encBool := by
  unfold everyBranchInTaskBool
  refine allWithInput (ComputableInPolyTime.range.comp (encHCP2_numBranches_polyTime id')) ?_
  refine anyWithInput (encHCP2_tasks_polyTime (fst _ _)) ?_
  have hb : ComputableInPolyTime
      (fun q : (HCP2Instance × ℕ) × (ℕ × ℕ) => q.1.2)
      (encPair (encPair encHCP2 encUnary) (encPair encNat encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
  exact ComputableInPolyTime.bool_or'
    (decide_eq' ((fst _ _).comp (snd _ _)) hb)
    (decide_eq' ((snd _ _).comp (snd _ _)) hb)

/-! ### Part 2: Paper's `n`-Queens Completion → SA 2 Reduction (`main.tex:679–798`) -/

/-- An instance of the `n`-Queens Completion Problem (`main.tex:679`): board size `n` and a list of
pre-placed queens `(col, row)` with `0 ≤ col, row < n`. -/
@[ext]
structure NQueensCompletionInstance where
  /-- Board dimension `n` (encoded in unary). -/
  n : ℕ
  /-- Pre-placed queens as `(col, row)` coordinates. -/
  fixed : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed Turing-machine encoding of `NQueensCompletionInstance`. -/
enc_structure encNQueens : NQueensCompletionInstance where
  n : encUnary,
  fixed : (encList (encPair encNat encNat))

/-- Two squares `(c₁, r₁)` and `(c₂, r₂)` do not attack each other on a chessboard: distinct
columns, distinct rows, and neither on the same main diagonal (`c₁ - r₁ = c₂ - r₂`) nor the same
anti-diagonal (`c₁ + r₁ = c₂ + r₂`). -/
@[expose] def queensNonAttacking (p q : ℕ × ℕ) : Bool :=
  decide (p.1 ≠ q.1) && decide (p.2 ≠ q.2) &&
    decide (p.1 + q.2 ≠ q.1 + p.2) && decide (p.1 + p.2 ≠ q.1 + q.2)

/-- Characterization of `queensNonAttacking` via absolute coordinate differences
`c₁ ≠ c₂ ∧ r₁ ≠ r₂ ∧ |c₁ - c₂| ≠ |r₁ - r₂|`. -/
theorem queensNonAttacking_eq_true_iff (c₁ r₁ c₂ r₂ : ℕ) :
    queensNonAttacking (c₁, r₁) (c₂, r₂) = true ↔
      c₁ ≠ c₂ ∧ r₁ ≠ r₂ ∧ Int.natAbs ((c₁ : ℤ) - c₂) ≠ Int.natAbs ((r₁ : ℤ) - r₂) := by
  simp only [queensNonAttacking, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hc, hr, hd1, hd2⟩
    refine ⟨hc, hr, fun habs => ?_⟩
    rcases Int.natAbs_eq_natAbs_iff.1 habs with h | h <;> omega
  · rintro ⟨hc, hr, habs⟩
    refine ⟨hc, hr, fun h1 => habs ?_, fun h2 => habs ?_⟩
    · have : (c₁ : ℤ) - c₂ = (r₁ : ℤ) - r₂ := by omega
      rw [this]
    · have : (c₁ : ℤ) - c₂ = -((r₁ : ℤ) - r₂) := by omega
      rw [this, Int.natAbs_neg]

/-- Symmetry of `queensNonAttacking`. -/
theorem queensNonAttacking_symm (p q : ℕ × ℕ) :
    queensNonAttacking p q = queensNonAttacking q p := by
  rw [Bool.eq_iff_iff, queensNonAttacking_eq_true_iff, queensNonAttacking_eq_true_iff]
  constructor <;> rintro ⟨hc, hr, hd⟩
  · refine ⟨hc.symm, hr.symm, fun h => hd ?_⟩
    rw [← Int.natAbs_neg ((p.1 : ℤ) - q.1), ← Int.natAbs_neg ((p.2 : ℤ) - q.2)]
    simpa [neg_sub] using h
  · refine ⟨hc.symm, hr.symm, fun h => hd ?_⟩
    rw [← Int.natAbs_neg ((q.1 : ℤ) - p.1), ← Int.natAbs_neg ((q.2 : ℤ) - p.2)]
    simpa [neg_sub] using h

/-- A valid completion of `Q : NQueensCompletionInstance`: a column `col r < Q.n` for each row
`r < Q.n` extending every fixed queen in `Q.fixed` with no two queens attacking each other. -/
@[expose] def IsNQueensSolution (Q : NQueensCompletionInstance)
    (col : Fin Q.n → Fin Q.n) : Prop :=
  (∀ p ∈ Q.fixed, ∃ hr : p.2 < Q.n, (col ⟨p.2, hr⟩).1 = p.1) ∧
    ∀ r₁ r₂ : Fin Q.n, r₁ ≠ r₂ →
      queensNonAttacking ((col r₁).1, r₁.1) ((col r₂).1, r₂.1) = true

/-- The `n`-Queens Completion decision language (`main.tex:679`). -/
@[expose] def NQueensCompletion : Set NQueensCompletionInstance :=
  {Q | ∃ col : Fin Q.n → Fin Q.n, IsNQueensSolution Q col}

/-- Well-formedness check that all pre-placed queens lie within the `n × n` board. -/
@[expose] def nQueensInBoundsBool (Q : NQueensCompletionInstance) : Bool :=
  Q.fixed.all fun p => decide (p.1 < Q.n) && decide (p.2 < Q.n)

/-- **Paper's reduction from `n`-Queens Completion to SA 2** (Lemma 3 / `\label{lem3}`,
`main.tex:685–693`): creates `n` row branches, `n²` square hubs (`r * n + c`), `n²` delivery tasks,
non-attacking hub-to-hub edges, and branch-to-hub edges restricting each row to its fixed queen
(or all squares in that row if unfixed). Out-of-bounds inputs map to an infeasible gadget. -/
@[expose] def nQueensToHCP2 (Q : NQueensCompletionInstance) : HCP2Instance :=
  if nQueensInBoundsBool Q then
    { numBranches := Q.n
      hubCosts := List.replicate (Q.n * Q.n) 1
      bhEdges :=
        (List.range Q.n).flatMap fun r =>
          ((List.range Q.n).filter fun c =>
            Q.fixed.all fun p => decide (p.2 ≠ r) || decide (p.1 = c)).map fun c =>
              (r, r * Q.n + c)
      hhEdges :=
        ((List.range Q.n).flatMap fun r₁ =>
          (List.range Q.n).flatMap fun c₁ =>
            (List.range Q.n).flatMap fun r₂ =>
              ((List.range Q.n).filter fun c₂ =>
                queensNonAttacking (c₁, r₁) (c₂, r₂)).map fun c₂ =>
                  (r₁ * Q.n + c₁, r₂ * Q.n + c₂))
      tasks :=
        (List.range Q.n).flatMap fun r₁ =>
          (List.range Q.n).map fun r₂ => (r₁, r₂) }
  else
    { numBranches := 1
      hubCosts := []
      bhEdges := []
      hhEdges := []
      tasks := [(0, 0)] }

private theorem mem_nQueens_bhEdges {Q : NQueensCompletionInstance}
    (hb : nQueensInBoundsBool Q = true) (r h : ℕ) :
    (r, h) ∈ (nQueensToHCP2 Q).bhEdges ↔
      r < Q.n ∧ ∃ c < Q.n, h = r * Q.n + c ∧ ∀ p ∈ Q.fixed, p.2 = r → p.1 = c := by
  simp only [nQueensToHCP2, hb, ite_true, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', c, ⟨hc, hfix⟩, rfl, rfl⟩
    refine ⟨hr', c, hc, rfl, fun p hp hpr => ?_⟩
    rcases hfix p hp with hne | heq
    · exact absurd hpr hne
    · exact heq
  · rintro ⟨hr, c, hc, rfl, hfix⟩
    refine ⟨r, hr, c, ⟨hc, fun p hp => ?_⟩, rfl, rfl⟩
    by_cases hpr : p.2 = r
    · exact Or.inr (hfix p hp hpr)
    · exact Or.inl hpr

private theorem mem_nQueens_hhEdges {Q : NQueensCompletionInstance}
    (hb : nQueensInBoundsBool Q = true) (h₁ h₂ : ℕ) :
    (h₁, h₂) ∈ (nQueensToHCP2 Q).hhEdges ↔
      ∃ r₁ < Q.n, ∃ c₁ < Q.n, ∃ r₂ < Q.n, ∃ c₂ < Q.n,
        h₁ = r₁ * Q.n + c₁ ∧ h₂ = r₂ * Q.n + c₂ ∧ queensNonAttacking (c₁, r₁) (c₂, r₂) = true := by
  simp only [nQueensToHCP2, hb, ite_true, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r₁, hr₁, c₁, hc₁, r₂, hr₂, c₂, ⟨hc₂, hna⟩, rfl, rfl⟩
    exact ⟨r₁, hr₁, c₁, hc₁, r₂, hr₂, c₂, hc₂, rfl, rfl, hna⟩
  · rintro ⟨r₁, hr₁, c₁, hc₁, r₂, hr₂, c₂, hc₂, rfl, rfl, hna⟩
    exact ⟨r₁, hr₁, c₁, hc₁, r₂, hr₂, c₂, ⟨hc₂, hna⟩, rfl, rfl⟩

private theorem div_mod_unique {n r₁ c₁ r₂ c₂ : ℕ} (hc₁ : c₁ < n) (hc₂ : c₂ < n)
    (heq : r₁ * n + c₁ = r₂ * n + c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hn : 0 < n := by omega
  have hdiv : (n * r₁ + c₁) / n = (n * r₂ + c₂) / n := by
    rw [mul_comm n r₁, mul_comm n r₂, heq]
  have hmod : (n * r₁ + c₁) % n = (n * r₂ + c₂) % n := by
    rw [mul_comm n r₁, mul_comm n r₂, heq]
  rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hc₁, Nat.div_eq_of_lt hc₂] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hmod
  exact ⟨by omega, hmod⟩

/-- **Exact feasibility equivalence of the `n`-Queens Completion → SA 2 reduction**
(`main.tex:798`). -/
theorem nQueensToHCP2_mem_iff (Q : NQueensCompletionInstance) :
    Q ∈ NQueensCompletion ↔ nQueensToHCP2 Q ∈ SA2FeasibleLang := by
  by_cases hb : nQueensInBoundsBool Q = true
  · have hWF : (nQueensToHCP2 Q).TasksInRange ∧ (nQueensToHCP2 Q).EveryBranchInTask := by
      refine ⟨fun p hp => ?_, fun b hb' => ?_⟩
      · simp only [nQueensToHCP2, hb, ite_true, List.mem_flatMap, List.mem_map,
          List.mem_range] at hp ⊢
        obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hp
        exact ⟨hr₁, hr₂⟩
      · refine ⟨b, Or.inl ?_⟩
        simp only [nQueensToHCP2, hb, ite_true, List.mem_flatMap, List.mem_map,
          List.mem_range] at hb' ⊢
        exact ⟨b, hb', b, hb', rfl⟩
    simp only [SA2FeasibleLang, Set.mem_ofPred_eq, hWF, true_and]
    constructor
    · rintro ⟨col, hfix, hna⟩
      have hlen : (nQueensToHCP2 Q).hubCosts.length = Q.n * Q.n := by
        simp [nQueensToHCP2, hb]
      have hnb : (nQueensToHCP2 Q).numBranches = Q.n := by simp [nQueensToHCP2, hb]
      let a : Fin (nQueensToHCP2 Q).numBranches → Fin (nQueensToHCP2 Q).hubCosts.length :=
        fun r => ⟨r.1 * Q.n + (col ⟨r.1, hnb ▸ r.isLt⟩).1, by
          rw [hlen]
          have hr : r.1 < Q.n := hnb ▸ r.isLt
          have hc : (col ⟨r.1, hr⟩).1 < Q.n := (col ⟨r.1, hr⟩).isLt
          calc r.1 * Q.n + (col ⟨r.1, hr⟩).1
              < r.1 * Q.n + Q.n := Nat.add_lt_add_left hc _
            _ = (r.1 + 1) * Q.n := by rw [Nat.succ_mul]
            _ ≤ Q.n * Q.n := Nat.mul_le_mul_right Q.n hr⟩
      refine ⟨Finset.univ, a, fun r => ⟨Finset.mem_univ _, ?_⟩, fun p hp h1 h2 => ?_⟩
      · simp only [HCP2Instance.bhAdjBool_eq_true_iff, mem_nQueens_bhEdges hb]
        refine ⟨hnb ▸ r.isLt, (col ⟨r.1, hnb ▸ r.isLt⟩).1, (col ⟨r.1, hnb ▸ r.isLt⟩).isLt, rfl,
          fun q hq hqr => ?_⟩
        obtain ⟨hrq, hcolq⟩ := hfix q hq
        have heq_fin : (⟨q.2, hrq⟩ : Fin Q.n) = ⟨r.1, hnb ▸ r.isLt⟩ := Fin.ext hqr
        exact hcolq.symm.trans (congrArg (fun x => (col x).1) heq_fin)
      · by_cases heq : p.1 = p.2
        · simp only [HCP2Instance.hhTourValidBool_eq_true_iff]
          left
          have : (⟨p.1, h1⟩ : Fin (nQueensToHCP2 Q).numBranches) = ⟨p.2, h2⟩ := Fin.ext heq
          rw [this]
        · simp only [HCP2Instance.hhTourValidBool_eq_true_iff]
          right; left
          rw [mem_nQueens_hhEdges hb]
          have h1' : p.1 < Q.n := hnb ▸ h1
          have h2' : p.2 < Q.n := hnb ▸ h2
          exact ⟨p.1, h1', (col ⟨p.1, h1'⟩).1, (col ⟨p.1, h1'⟩).isLt,
            p.2, h2', (col ⟨p.2, h2'⟩).1, (col ⟨p.2, h2'⟩).isLt, rfl, rfl,
            hna ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ (fun e => heq (congrArg Fin.val e))⟩
    · rintro ⟨C, a, hbr, htk⟩
      have hnb : (nQueensToHCP2 Q).numBranches = Q.n := by simp [nQueensToHCP2, hb]
      have hrow : ∀ r : Fin Q.n, ∃ c < Q.n,
          (a ⟨r.1, hnb.symm ▸ r.isLt⟩).1 = r.1 * Q.n + c ∧ ∀ p ∈ Q.fixed, p.2 = r.1 → p.1 = c := by
        intro r
        have hbh := (hbr ⟨r.1, hnb.symm ▸ r.isLt⟩).2
        simp only [HCP2Instance.bhAdjBool_eq_true_iff, mem_nQueens_bhEdges hb] at hbh
        exact hbh.2
      classical
      let col : Fin Q.n → Fin Q.n := fun r => ⟨(hrow r).choose, (hrow r).choose_spec.1⟩
      refine ⟨col, fun p hp => ?_, fun r₁ r₂ hne => ?_⟩
      · have hin : p.1 < Q.n ∧ p.2 < Q.n := by
          simp only [nQueensInBoundsBool, List.all_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hb
          exact hb p hp
        refine ⟨hin.2, ((hrow ⟨p.2, hin.2⟩).choose_spec.2.2 p hp rfl).symm⟩
      · have htask : (r₁.1, r₂.1) ∈ (nQueensToHCP2 Q).tasks := by
          simp only [nQueensToHCP2, hb, ite_true, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨r₁.1, r₁.isLt, r₂.1, r₂.isLt, rfl⟩
        have hvalid := htk (r₁.1, r₂.1) htask (hnb.symm ▸ r₁.isLt) (hnb.symm ▸ r₂.isLt)
        have ha₁ : (a ⟨r₁.1, hnb.symm ▸ r₁.isLt⟩).1 = r₁.1 * Q.n + (col r₁).1 :=
          (hrow r₁).choose_spec.2.1
        have ha₂ : (a ⟨r₂.1, hnb.symm ▸ r₂.isLt⟩).1 = r₂.1 * Q.n + (col r₂).1 :=
          (hrow r₂).choose_spec.2.1
        rw [HCP2Instance.hhTourValidBool_eq_true_iff] at hvalid
        rcases hvalid with heq | (hmem | hmem)
        · rw [ha₁, ha₂] at heq
          have hr_eq := (div_mod_unique (col r₁).isLt (col r₂).isLt heq).1
          exact absurd (Fin.ext hr_eq) hne
        · rw [mem_nQueens_hhEdges hb, ha₁, ha₂] at hmem
          obtain ⟨u₁, _, v₁, hv₁, u₂, _, v₂, hv₂, he₁, he₂, hna⟩ := hmem
          obtain ⟨rfl, rfl⟩ := div_mod_unique (col r₁).isLt hv₁ he₁
          obtain ⟨rfl, rfl⟩ := div_mod_unique (col r₂).isLt hv₂ he₂
          exact hna
        · rw [mem_nQueens_hhEdges hb, ha₁, ha₂] at hmem
          obtain ⟨u₂, _, v₂, hv₂, u₁, _, v₁, hv₁, he₂, he₁, hna⟩ := hmem
          obtain ⟨rfl, rfl⟩ := div_mod_unique (col r₂).isLt hv₂ he₂
          obtain ⟨rfl, rfl⟩ := div_mod_unique (col r₁).isLt hv₁ he₁
          rwa [queensNonAttacking_symm] at hna
  · have hbf : nQueensInBoundsBool Q = false := Bool.eq_false_iff.2 hb
    constructor
    · rintro ⟨col, hfix, _⟩
      have hall : nQueensInBoundsBool Q = true := by
        simp only [nQueensInBoundsBool, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        intro p hp
        obtain ⟨hr, hcol⟩ := hfix p hp
        exact ⟨hcol ▸ (col ⟨p.2, hr⟩).isLt, hr⟩
      exact absurd hall hb
    · rintro ⟨_, _, C, a, _⟩
      have hlen : (nQueensToHCP2 Q).hubCosts.length = 0 := by simp [nQueensToHCP2, hbf]
      have hnb : (nQueensToHCP2 Q).numBranches = 1 := by simp [nQueensToHCP2, hbf]
      have h0 := (a ⟨0, by omega⟩).isLt
      omega

/-- `nQueensToHCP2` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_nQueensToHCP2 :
    ComputableInPolyTime nQueensToHCP2 encNQueens encHCP2 := by
  have hnb_u : ComputableInPolyTime NQueensCompletionInstance.n encNQueens encUnary :=
    encNQueens_n_polyTime id'
  have hnb_b : ComputableInPolyTime NQueensCompletionInstance.n encNQueens encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnb_u
  have hinb : ComputableInPolyTime nQueensInBoundsBool encNQueens encBool := by
    unfold nQueensInBoundsBool
    refine allWithInput (encNQueens_fixed_polyTime id') ?_
    exact ComputableInPolyTime.bool_and'
      (binary_lt' ((fst _ _).comp (snd _ _)) (hnb_b.comp (fst _ _)))
      (binary_lt' ((snd _ _).comp (snd _ _)) (hnb_b.comp (fst _ _)))
  have hhub : ComputableInPolyTime
      (fun Q : NQueensCompletionInstance => List.replicate (Q.n * Q.n) 1)
      encNQueens (encList encNat) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.unary_mul.comp (hnb_u.prod hnb_u))
      (const 1)
  have hrange : ComputableInPolyTime (fun Q : NQueensCompletionInstance => List.range Q.n)
      encNQueens (encList encUnary) :=
    ComputableInPolyTime.range.comp hnb_u
  have hbh : ComputableInPolyTime
      (fun Q : NQueensCompletionInstance =>
        (List.range Q.n).flatMap fun r =>
          ((List.range Q.n).filter fun c =>
            Q.fixed.all fun p => decide (p.2 ≠ r) || decide (p.1 = c)).map fun c =>
              (r, r * Q.n + c))
      encNQueens (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange ?_
    have hfilt : ComputableInPolyTime
        (fun qr : NQueensCompletionInstance × ℕ =>
          (List.range qr.1.n).filter fun c =>
            qr.1.fixed.all fun p => decide (p.2 ≠ qr.2) || decide (p.1 = c))
        (encPair encNQueens encUnary) (encList encUnary) := by
      refine filterWithInput (hrange.comp (fst _ _)) ?_
      refine allWithInput (encNQueens_fixed_polyTime ((fst _ _).comp (fst _ _))) ?_
      let E := encPair (encPair (encPair encNQueens encUnary) encUnary) (encPair encNat encNat)
      have hr_b : ComputableInPolyTime
          (fun x : ((NQueensCompletionInstance × ℕ) × ℕ) × (ℕ × ℕ) => x.1.1.2) E encNat :=
        ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
      have hc_b : ComputableInPolyTime
          (fun x : ((NQueensCompletionInstance × ℕ) × ℕ) × (ℕ × ℕ) => x.1.2) E encNat :=
        ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
      have hp1 : ComputableInPolyTime
          (fun x : ((NQueensCompletionInstance × ℕ) × ℕ) × (ℕ × ℕ) => x.2.1) E encNat :=
        (fst _ _).comp (snd _ _)
      have hp2 : ComputableInPolyTime
          (fun x : ((NQueensCompletionInstance × ℕ) × ℕ) × (ℕ × ℕ) => x.2.2) E encNat :=
        (snd _ _).comp (snd _ _)
      exact ComputableInPolyTime.bool_or'
        (decide_not (decide_eq' hp2 hr_b)) (decide_eq' hp1 hc_b)
    refine mapWithInput hfilt ?_
    let E := encPair (encPair encNQueens encUnary) encUnary
    have hr_b : ComputableInPolyTime (fun x : (NQueensCompletionInstance × ℕ) × ℕ => x.1.2)
        E encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have hc_b : ComputableInPolyTime (fun x : (NQueensCompletionInstance × ℕ) × ℕ => x.2)
        E encNat :=
      ComputableInPolyTime.unary_to_binary.comp (snd _ _)
    have hn_b : ComputableInPolyTime (fun x : (NQueensCompletionInstance × ℕ) × ℕ => x.1.1.n)
        E encNat :=
      hnb_b.comp ((fst _ _).comp (fst _ _))
    exact hr_b.prod (binary_add' (binary_mul' hr_b hn_b) hc_b)
  have hhh : ComputableInPolyTime
      (fun Q : NQueensCompletionInstance =>
        (List.range Q.n).flatMap fun r₁ =>
          (List.range Q.n).flatMap fun c₁ =>
            (List.range Q.n).flatMap fun r₂ =>
              ((List.range Q.n).filter fun c₂ =>
                queensNonAttacking (c₁, r₁) (c₂, r₂)).map fun c₂ =>
                  (r₁ * Q.n + c₁, r₂ * Q.n + c₂))
      encNQueens (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange ?_
    refine flatMapWithInput (hrange.comp (fst _ _)) ?_
    refine flatMapWithInput (hrange.comp ((fst _ _).comp (fst _ _))) ?_
    let T := (((NQueensCompletionInstance × ℕ) × ℕ) × ℕ) × ℕ
    let E5 := encPair (encPair (encPair (encPair encNQueens encUnary) encUnary) encUnary) encUnary
    have hfilt : ComputableInPolyTime
        (fun x : ((NQueensCompletionInstance × ℕ) × ℕ) × ℕ =>
          (List.range x.1.1.1.n).filter fun c₂ => queensNonAttacking (x.1.2, x.1.1.2) (c₂, x.2))
        (encPair (encPair (encPair encNQueens encUnary) encUnary) encUnary) (encList encUnary) := by
      refine filterWithInput (hrange.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) ?_
      unfold queensNonAttacking
      have hr₁ : ComputableInPolyTime (fun x : T => x.1.1.1.2) E5 encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
      have hc₁ : ComputableInPolyTime (fun x : T => x.1.1.2) E5 encNat :=
        ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
      have hr₂ : ComputableInPolyTime (fun x : T => x.1.2) E5 encNat :=
        ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
      have hc₂ : ComputableInPolyTime (fun x : T => x.2) E5 encNat :=
        ComputableInPolyTime.unary_to_binary.comp (snd _ _)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (decide_not (decide_eq' hc₁ hc₂))
            (decide_not (decide_eq' hr₁ hr₂)))
          (decide_not (decide_eq' (binary_add' hc₁ hr₂) (binary_add' hc₂ hr₁))))
        (decide_not (decide_eq' (binary_add' hc₁ hr₁) (binary_add' hc₂ hr₂)))
    refine mapWithInput hfilt ?_
    have hn_b : ComputableInPolyTime (fun x : T => x.1.1.1.1.n) E5 encNat :=
      hnb_b.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
    have hr₁ : ComputableInPolyTime (fun x : T => x.1.1.1.2) E5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
    have hc₁ : ComputableInPolyTime (fun x : T => x.1.1.2) E5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
    have hr₂ : ComputableInPolyTime (fun x : T => x.1.2) E5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have hc₂ : ComputableInPolyTime (fun x : T => x.2) E5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (snd _ _)
    exact (binary_add' (binary_mul' hr₁ hn_b) hc₁).prod (binary_add' (binary_mul' hr₂ hn_b) hc₂)
  have htasks : ComputableInPolyTime
      (fun Q : NQueensCompletionInstance =>
        (List.range Q.n).flatMap fun r₁ => (List.range Q.n).map fun r₂ => (r₁, r₂))
      encNQueens (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange ?_
    refine mapWithInput (hrange.comp (fst _ _)) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))).prod
      (ComputableInPolyTime.unary_to_binary.comp (snd _ _))
  have hgood : ComputableInPolyTime
      (fun Q : NQueensCompletionInstance =>
        HCP2Instance.mk Q.n (List.replicate (Q.n * Q.n) 1)
          ((List.range Q.n).flatMap fun r =>
            ((List.range Q.n).filter fun c =>
              Q.fixed.all fun p => decide (p.2 ≠ r) || decide (p.1 = c)).map fun c =>
                (r, r * Q.n + c))
          ((List.range Q.n).flatMap fun r₁ =>
            (List.range Q.n).flatMap fun c₁ =>
              (List.range Q.n).flatMap fun r₂ =>
                ((List.range Q.n).filter fun c₂ =>
                  queensNonAttacking (c₁, r₁) (c₂, r₂)).map fun c₂ =>
                    (r₁ * Q.n + c₁, r₂ * Q.n + c₂))
          ((List.range Q.n).flatMap fun r₁ => (List.range Q.n).map fun r₂ => (r₁, r₂)))
      encNQueens encHCP2 :=
    encHCP2_mk_polyTime hnb_u hhub hbh hhh htasks
  exact (hinb.ite hgood (const ⟨1, [], [], [], [(0, 0)]⟩)).of_enc_eq fun Q => by
    unfold nQueensToHCP2
    cases nQueensInBoundsBool Q <;> rfl

/-- Polynomial-time many-one reduction from `n`-Queens Completion to SA 2 feasibility
(`main.tex:679–798`). -/
theorem polyTimeReducible_nQueens_sa2Feasible :
    PolyTimeReducible encNQueens encHCP2 NQueensCompletion SA2FeasibleLang :=
  ⟨nQueensToHCP2, computableInPolyTime_nQueensToHCP2, nQueensToHCP2_mem_iff⟩

/-- The paper's `3`-Queens Completion example with a queen fixed on `c3` (0-indexed `(2, 2)`,
Figures 8–11, `main.tex:695–796`). -/
@[expose] def threeQueensC3 : NQueensCompletionInstance :=
  ⟨3, [(2, 2)]⟩

/-- Figure 8–9 (`main.tex:748`): the `3`-Queens Completion instance with queen on `c3` has no valid
solution, and hence its constructed SA 2 instance is infeasible. -/
theorem threeQueensC3_not_solvable :
    threeQueensC3 ∉ NQueensCompletion ∧ nQueensToHCP2 threeQueensC3 ∉ SA2FeasibleLang := by
  have hnot : threeQueensC3 ∉ NQueensCompletion := by
    rintro ⟨col, hfix, hna⟩
    let r0 : Fin threeQueensC3.n := ⟨0, by decide⟩
    let r1 : Fin threeQueensC3.n := ⟨1, by decide⟩
    let r2 : Fin threeQueensC3.n := ⟨2, by decide⟩
    have h2 : (col r2).1 = 2 := by
      obtain ⟨_, heq⟩ := hfix (2, 2) (List.mem_singleton_self _)
      exact heq
    have h01 := hna r0 r1 (by decide)
    have h02 := hna r0 r2 (by decide)
    have h12 := hna r1 r2 (by decide)
    have hlt0 : (col r0).1 < 3 := (col r0).isLt
    have hlt1 : (col r1).1 < 3 := (col r1).isLt
    interval_cases (col r0).1 <;> interval_cases (col r1).1 <;>
      simp [queensNonAttacking, r0, r1, r2, h2] at h01 h02 h12
  exact ⟨hnot, mt (nQueensToHCP2_mem_iff threeQueensC3).2 hnot⟩

/-- Figures 10–11 (`main.tex:748, 785–795`): placing queens on `a2 = (0, 1)` and `b1 = (1, 0)` is
invalid because they attack diagonally (`0 + 1 = 1 + 0`), so no hub-to-hub edge joins `a2` and
`b1`. -/
theorem threeQueensC3_invalid_a2_b1 :
    queensNonAttacking (0, 1) (1, 0) = false := by
  decide

/-! ### Part 3: Unconditional NP-Completeness and Inapproximability of SA 2 / SA 1 -/

/-- Direct polynomial-time reduction from `Cslib.Complexity.ThreeColoring` to `SA2FeasibleLang`:
each distinct vertex `i < n` becomes a branch connected only to the 3 color hubs `3*i + c`
(`c ∈ {0, 1, 2}`), hub-to-hub edges connect `(3*i + c₁, 3*j + c₂)` whenever `i ≠ j` and `c₁ ≠ c₂`,
and tasks consist of all self-pairs `(i, i)` plus all graph edges `(i, j)`. -/
@[expose] def threeColoringToHCP2 (G : Cslib.Complexity.Graph) : HCP2Instance :=
  let V := G.distinctVertices
  let n := V.length
  { numBranches := n
    hubCosts := List.replicate (3 * n) 1
    bhEdges := (List.range n).flatMap fun i => [(i, 3 * i), (i, 3 * i + 1), (i, 3 * i + 2)]
    hhEdges :=
      (List.range n).flatMap fun i =>
        (List.range 3).flatMap fun c₁ =>
          (List.range n).flatMap fun j =>
            ((List.range 3).filter fun c₂ => decide (i ≠ j) && decide (c₁ ≠ c₂)).map fun c₂ =>
              (3 * i + c₁, 3 * j + c₂)
    tasks :=
      ((List.range n).flatMap fun i =>
        (List.range n).map fun j => (i, j)).filter fun p =>
          decide (p.1 = p.2) || G.adjBool (V.getD p.1 0) (V.getD p.2 0) }

private theorem mem_threeColoringToHCP2_bhEdges (G : Cslib.Complexity.Graph) (i h : ℕ) :
    (i, h) ∈ (threeColoringToHCP2 G).bhEdges ↔
      i < G.distinctVertices.length ∧ ∃ c < 3, h = 3 * i + c := by
  simp only [threeColoringToHCP2, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hi', 0, by decide, by omega⟩
    · exact ⟨hi', 1, by decide, rfl⟩
    · exact ⟨hi', 2, by decide, rfl⟩
  · rintro ⟨hi, c, hc, rfl⟩
    refine ⟨i, hi, ?_⟩
    interval_cases c
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private theorem mem_threeColoringToHCP2_hhEdges (G : Cslib.Complexity.Graph) (h₁ h₂ : ℕ) :
    (h₁, h₂) ∈ (threeColoringToHCP2 G).hhEdges ↔
      ∃ i < G.distinctVertices.length, ∃ c₁ < 3, ∃ j < G.distinctVertices.length, ∃ c₂ < 3,
        i ≠ j ∧ c₁ ≠ c₂ ∧ h₁ = 3 * i + c₁ ∧ h₂ = 3 * j + c₂ := by
  simp only [threeColoringToHCP2, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, c₁, hc₁, j, hj, c₂, ⟨hc₂, hij, hcne⟩, rfl, rfl⟩
    exact ⟨i, hi, c₁, hc₁, j, hj, c₂, hc₂, hij, hcne, rfl, rfl⟩
  · rintro ⟨i, hi, c₁, hc₁, j, hj, c₂, hc₂, hij, hcne, rfl, rfl⟩
    exact ⟨i, hi, c₁, hc₁, j, hj, c₂, ⟨hc₂, hij, hcne⟩, rfl, rfl⟩

/-- Exact equivalence `G ∈ ThreeColoring ↔ threeColoringToHCP2 G ∈ SA2FeasibleLang`. -/
theorem threeColoringToHCP2_mem_iff (G : Cslib.Complexity.Graph) :
    G ∈ ThreeColoring ↔ threeColoringToHCP2 G ∈ SA2FeasibleLang := by
  let V := G.distinctVertices
  let n := V.length
  have hWF : (threeColoringToHCP2 G).TasksInRange ∧ (threeColoringToHCP2 G).EveryBranchInTask := by
    refine ⟨fun p hp => ?_, fun b hb => ?_⟩
    · simp only [threeColoringToHCP2, List.mem_filter, List.mem_flatMap, List.mem_map,
        List.mem_range] at hp
      obtain ⟨⟨i, hi, j, hj, rfl⟩, _⟩ := hp
      exact ⟨hi, hj⟩
    · refine ⟨b, Or.inl ?_⟩
      simp only [threeColoringToHCP2, List.mem_filter, List.mem_flatMap, List.mem_map,
        List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨b, hb, b, hb, rfl⟩, Or.inl trivial⟩
  simp only [SA2FeasibleLang, Set.mem_ofPred_eq, hWF, true_and, ThreeColoring, mem_KColoring_iff]
  constructor
  · rintro ⟨col, hcol_lt, hcol_adj⟩
    have hlen : (threeColoringToHCP2 G).hubCosts.length = 3 * n := by
      simp [threeColoringToHCP2, n, V]
    let a : Fin (threeColoringToHCP2 G).numBranches →
        Fin (threeColoringToHCP2 G).hubCosts.length :=
      fun i => ⟨3 * i.1 + col (V.getD i.1 0), by
        rw [hlen]
        have hi : i.1 < n := i.isLt
        have hmem : V.getD i.1 0 ∈ G.vertices := by
          rw [List.getD_eq_getElem V 0 hi]
          exact Graph.mem_distinctVertices.1 (List.getElem_mem hi)
        have hc := hcol_lt _ hmem
        omega⟩
    refine ⟨Finset.univ, a, fun i => ⟨Finset.mem_univ _, ?_⟩, fun p hp h1 h2 => ?_⟩
    · simp only [HCP2Instance.bhAdjBool_eq_true_iff, mem_threeColoringToHCP2_bhEdges]
      have hi : i.1 < n := i.isLt
      have hmem : V.getD i.1 0 ∈ G.vertices := by
        rw [List.getD_eq_getElem V 0 hi]
        exact Graph.mem_distinctVertices.1 (List.getElem_mem hi)
      exact ⟨hi, col (V.getD i.1 0), hcol_lt _ hmem, rfl⟩
    · simp only [threeColoringToHCP2, List.mem_filter, List.mem_flatMap, List.mem_map,
        List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hp
      obtain ⟨_, heq | hadj⟩ := hp
      · simp only [HCP2Instance.hhTourValidBool_eq_true_iff]
        left
        have : (⟨p.1, h1⟩ : Fin (threeColoringToHCP2 G).numBranches) = ⟨p.2, h2⟩ := Fin.ext heq
        rw [this]
      · simp only [HCP2Instance.hhTourValidBool_eq_true_iff]
        right; left
        rw [mem_threeColoringToHCP2_hhEdges]
        have hp1 : p.1 < n := h1
        have hp2 : p.2 < n := h2
        have hmem1 : V.getD p.1 0 ∈ G.vertices := by
          rw [List.getD_eq_getElem V 0 hp1]
          exact Graph.mem_distinctVertices.1 (List.getElem_mem hp1)
        have hmem2 : V.getD p.2 0 ∈ G.vertices := by
          rw [List.getD_eq_getElem V 0 hp2]
          exact Graph.mem_distinctVertices.1 (List.getElem_mem hp2)
        have hne : p.1 ≠ p.2 := fun e => hadj.ne (congrArg (fun k => V.getD k 0) e)
        exact ⟨p.1, hp1, col (V.getD p.1 0), hcol_lt _ hmem1,
          p.2, hp2, col (V.getD p.2 0), hcol_lt _ hmem2,
          hne, hcol_adj _ hmem1 _ hmem2 hadj, rfl, rfl⟩
  · rintro ⟨C, a, hbr, htk⟩
    have hslot : ∀ i : Fin n, ∃ c < 3, (a i).1 = 3 * i.1 + c := fun i => by
      have hbh := (hbr i).2
      simp only [HCP2Instance.bhAdjBool_eq_true_iff, mem_threeColoringToHCP2_bhEdges] at hbh
      exact hbh.2
    let col : ℕ → ℕ := fun v =>
      if hv : v ∈ G.vertices then (a (G.vertexEquiv.symm ⟨v, hv⟩)).1 % 3 else 0
    refine ⟨col, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
    · simp only [col, dite_eq_left hv]
      exact Nat.mod_lt _ (by decide)
    · let i : Fin n := G.vertexEquiv.symm ⟨u, hu⟩
      let j : Fin n := G.vertexEquiv.symm ⟨v, hv⟩
      have hVi : V.getD i.1 0 = u := by
        have h := Graph.vertexEquiv_apply G i
        have hi : (G.vertexEquiv i : ℕ) = u := by simp [i]
        exact h.symm.trans hi
      have hVj : V.getD j.1 0 = v := by
        have h := Graph.vertexEquiv_apply G j
        have hj : (G.vertexEquiv j : ℕ) = v := by simp [j]
        exact h.symm.trans hj
      have hij : i.1 ≠ j.1 := fun e => hadj.ne (by rw [← hVi, ← hVj, e])
      obtain ⟨c₁, hc₁, ha₁⟩ := hslot i
      obtain ⟨c₂, hc₂, ha₂⟩ := hslot j
      have htask : (i.1, j.1) ∈ (threeColoringToHCP2 G).tasks := by
        simp only [threeColoringToHCP2, List.mem_filter, List.mem_flatMap, List.mem_map,
          List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
        refine ⟨⟨i.1, i.isLt, j.1, j.isLt, rfl⟩, Or.inr ?_⟩
        change G.toSimpleGraph.Adj (V.getD i.1 0) (V.getD j.1 0)
        rwa [hVi, hVj]
      have hvalid : (threeColoringToHCP2 G).hhTourValidBool (a i).1 (a j).1 = true :=
        htk (i.1, j.1) htask i.isLt j.isLt
      rw [HCP2Instance.hhTourValidBool_eq_true_iff] at hvalid
      have hcne : c₁ ≠ c₂ := by
        rcases hvalid with heq | (hmem | hmem)
        · rw [ha₁, ha₂] at heq; omega
        · rw [mem_threeColoringToHCP2_hhEdges, ha₁, ha₂] at hmem
          obtain ⟨u₁, _, v₁, hv₁, u₂, _, v₂, hv₂, _, hvne, he₁, he₂⟩ := hmem
          have : c₁ = v₁ := by omega
          have : c₂ = v₂ := by omega
          omega
        · rw [mem_threeColoringToHCP2_hhEdges, ha₁, ha₂] at hmem
          obtain ⟨u₂, _, v₂, hv₂, u₁, _, v₁, hv₁, _, hvne, he₂, he₁⟩ := hmem
          have : c₁ = v₁ := by omega
          have : c₂ = v₂ := by omega
          omega
      simp only [col, dite_eq_left hu, dite_eq_left hv]
      change (a i).1 % 3 ≠ (a j).1 % 3
      rw [ha₁, ha₂]
      omega

/-- `threeColoringToHCP2` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_threeColoringToHCP2 :
    ComputableInPolyTime threeColoringToHCP2 encGraph encHCP2 := by
  unfold threeColoringToHCP2
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn_u : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (length_list encNat).comp hV
  have hrange : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp hn_u
  have hhub : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.replicate (3 * G.distinctVertices.length) 1)
      encGraph (encList encNat) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.unary_mul.comp ((const 3).prod hn_u))
      (const 1)
  have hbh : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          [(i, 3 * i), (i, 3 * i + 1), (i, 3 * i + 2)])
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange ?_
    have hi : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2)
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (snd _ _)
    have h3i := binary_mul' (const 3) hi
    have e0 := hi.prod h3i
    have e1 := hi.prod (binary_add' h3i (const 1))
    have e2 := hi.prod (binary_add' h3i (const 2))
    exact e0.cons' (e1.cons' (e2.cons' (const [])))
  have hhh : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          (List.range 3).flatMap fun c₁ =>
            (List.range G.distinctVertices.length).flatMap fun j =>
              ((List.range 3).filter fun c₂ => decide (i ≠ j) && decide (c₁ ≠ c₂)).map fun c₂ =>
                (3 * i + c₁, 3 * j + c₂))
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange ?_
    refine flatMapWithInput (const (List.range 3) (encOut := encList encUnary)) ?_
    refine flatMapWithInput (hrange.comp ((fst _ _).comp (fst _ _))) ?_
    let T := (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ
    let E5 := encPair (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary
    have hfilt : ComputableInPolyTime
        (fun x : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ =>
          (List.range 3).filter fun c₂ => decide (x.1.1.2 ≠ x.2) && decide (x.1.2 ≠ c₂))
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) (encList encUnary) := by
      refine filterWithInput (const (List.range 3) (encOut := encList encUnary)) ?_
      have hi : ComputableInPolyTime (fun x : T => x.1.1.1.2) E5 encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
      have hc₁ : ComputableInPolyTime (fun x : T => x.1.1.2) E5 encNat :=
        ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
      have hj : ComputableInPolyTime (fun x : T => x.1.2) E5 encNat :=
        ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
      have hc₂ : ComputableInPolyTime (fun x : T => x.2) E5 encNat :=
        ComputableInPolyTime.unary_to_binary.comp (snd _ _)
      exact ComputableInPolyTime.bool_and'
        (decide_not (decide_eq' hi hj)) (decide_not (decide_eq' hc₁ hc₂))
    refine mapWithInput hfilt ?_
    have hi : ComputableInPolyTime (fun x : T => x.1.1.1.2) E5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
    have hc₁ : ComputableInPolyTime (fun x : T => x.1.1.2) E5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
    have hj : ComputableInPolyTime (fun x : T => x.1.2) E5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have hc₂ : ComputableInPolyTime (fun x : T => x.2) E5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (snd _ _)
    exact (binary_add' (binary_mul' (const 3) hi) hc₁).prod
      (binary_add' (binary_mul' (const 3) hj) hc₂)
  have htasks : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        ((List.range G.distinctVertices.length).flatMap fun i =>
          (List.range G.distinctVertices.length).map fun j => (i, j)).filter fun p =>
            decide (p.1 = p.2) ||
              G.adjBool (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0))
      encGraph (encList (encPair encNat encNat)) := by
    have hgrid : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph =>
          (List.range G.distinctVertices.length).flatMap fun i =>
            (List.range G.distinctVertices.length).map fun j => (i, j))
        encGraph (encList (encPair encNat encNat)) := by
      refine flatMapWithInput hrange ?_
      refine mapWithInput (hrange.comp (fst _ _)) ?_
      exact (ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))).prod
        (ComputableInPolyTime.unary_to_binary.comp (snd _ _))
    refine filterWithInput hgrid ?_
    have hp1 : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) => q.2.1)
        (encPair encGraph (encPair encNat encNat)) encNat := (fst _ _).comp (snd _ _)
    have hp2 : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) => q.2.2)
        (encPair encGraph (encPair encNat encNat)) encNat := (snd _ _).comp (snd _ _)
    have hv1 := listGetD_binary (encA := encNat) 0 (hV.comp (fst _ _)) hp1
    have hv2 := listGetD_binary (encA := encNat) 0 (hV.comp (fst _ _)) hp2
    exact ComputableInPolyTime.bool_or' (decide_eq' hp1 hp2)
      (Graph.computableInPolyTime_adjBool_comp (fst _ _) hv1 hv2)
  exact encHCP2_mk_polyTime hn_u hhub hbh hhh htasks

/-- Unconditional polynomial-time reduction from `ThreeColoring` to `SA2FeasibleLang`. -/
theorem polyTimeReducible_threeColoring_sa2Feasible :
    PolyTimeReducible encGraph encHCP2 ThreeColoring SA2FeasibleLang :=
  ⟨threeColoringToHCP2, computableInPolyTime_threeColoringToHCP2, threeColoringToHCP2_mem_iff⟩

/-- **Unconditional NP-hardness of SA 2 feasibility** under standard Lean axioms. -/
theorem SA2FeasibleLang_npHard : NPHard encHCP2 SA2FeasibleLang :=
  ThreeColoring_npHard.trans polyTimeReducible_threeColoring_sa2Feasible

private theorem length_encList_unary_le {l : List ℕ} {M : ℕ} (hM : ∀ x ∈ l, x ≤ M) :
    (encList encUnary l).length ≤ l.length * (2 * M + 2) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : (encUnary a).length ≤ M := by
      simpa [encUnary_apply] using hM a (List.mem_cons_self ..)
    have ht := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have hmul : (t.length + 1) * (2 * M + 2) = t.length * (2 * M + 2) + (2 * M + 2) := by ring
    omega

/-- **SA 2 feasibility lies in `NP`** via unary hub-assignment certificates. -/
theorem SA2FeasibleLang_mem_NP : SA2FeasibleLang ∈ NP encHCP2 := by
  let check : HCP2Instance × List ℕ → Bool := fun p =>
    tasksInRangeBool p.1 && everyBranchInTaskBool p.1 && p.1.isFeasibleSA2List (p.2, p.2)
  have hcheck : ComputableInPolyTime check (encPair encHCP2 (encList encUnary)) encBool := by
    have htobin : ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) :=
      (ComputableInPolyTime.map (encA := encUnary) (encB := encNat)
        ComputableInPolyTime.unary_to_binary).of_enc_eq fun l => by simp
    have hpair : ComputableInPolyTime
        (fun p : HCP2Instance × List ℕ => (p.1, (p.2, p.2)))
        (encPair encHCP2 (encList encUnary)) (encPair encHCP2 encSASolution) :=
      (fst _ _).prod ((htobin.comp (snd _ _)).prod (htobin.comp (snd _ _)))
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_tasksInRangeBool.comp (fst _ _))
        (computableInPolyTime_everyBranchInTaskBool.comp (fst _ _)))
      (HCP2Instance.computableInPolyTime_isFeasibleSA2List.comp hpair)
  refine mem_NP_of_check (Decoder.list Decoder.unary)
    (p := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X) hcheck ?_ ?_
  · intro I assign hok
    simp only [check, Bool.and_eq_true] at hok
    obtain ⟨⟨hT, hE⟩, hfeas⟩ := hok
    obtain ⟨a, ha⟩ := HCP2Instance.exists_isSA2Solution_of_isFeasibleSA2List hfeas
    exact ⟨(tasksInRangeBool_eq_true_iff I).1 hT, (everyBranchInTaskBool_eq_true_iff I).1 hE,
      ⟨_, a, ha⟩⟩
  · rintro I ⟨hT, hE, C, a, hsol⟩
    let assign : List ℕ := (List.finRange I.numBranches).map fun b => (a b).1
    refine ⟨assign, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true]
      refine ⟨⟨(tasksInRangeBool_eq_true_iff I).2 hT, (everyBranchInTaskBool_eq_true_iff I).2 hE⟩,
        (I.isFeasibleSA2List_eq_true_iff (assign, assign)).2 ⟨?_, ?_, ?_, ?_⟩⟩
      · intro h hh
        simp only [assign, List.mem_map, List.mem_finRange, true_and] at hh
        obtain ⟨b, rfl⟩ := hh
        exact (a b).isLt
      · simp [assign]
      · intro b hb
        have hget : assign.getD b 0 = (a ⟨b, hb⟩).1 := by
          rw [List.getD_eq_getElem _ _ (by simp [assign, hb])]
          simp [assign]
        rw [hget]
        exact ⟨List.mem_map.2 ⟨⟨b, hb⟩, List.mem_finRange _, rfl⟩, (hsol.1 ⟨b, hb⟩).2⟩
      · intro p hp
        obtain ⟨h1, h2⟩ := hT p hp
        have hg1 : assign.getD p.1 0 = (a ⟨p.1, h1⟩).1 := by
          rw [List.getD_eq_getElem _ _ (by simp [assign, h1])]; simp [assign]
        have hg2 : assign.getD p.2 0 = (a ⟨p.2, h2⟩).1 := by
          rw [List.getD_eq_getElem _ _ (by simp [assign, h2])]; simp [assign]
        rw [hg1, hg2]
        exact hsol.2 p hp h1 h2
    · have hlen_nb : I.numBranches ≤ (encHCP2 I).length := by
        simpa [encUnary_apply] using encHCP2_numBranches_length_le I
      have hlen_hc : I.hubCosts.length ≤ (encHCP2 I).length :=
        (length_le_length_encList encNat I.hubCosts).trans (encHCP2_hubCosts_length_le I)
      have hall_le : ∀ x ∈ assign, x ≤ (encHCP2 I).length := fun x hx => by
        simp only [assign, List.mem_map, List.mem_finRange, true_and] at hx
        obtain ⟨b, rfl⟩ := hx
        exact (a b).isLt.le.trans hlen_hc
      have h1 := length_encList_unary_le hall_le
      have hlen_a : assign.length = I.numBranches := by simp [assign]
      rw [hlen_a] at h1
      refine h1.trans ((Nat.mul_le_mul_right _ hlen_nb).trans_eq ?_)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      ring

/-- **Unconditional NP-completeness of SA 2 feasibility**. -/
theorem SA2FeasibleLang_npComplete : NPComplete encHCP2 SA2FeasibleLang :=
  ⟨SA2FeasibleLang_mem_NP, SA2FeasibleLang_npHard⟩

/-- **Lemma 3 (`\label{lem3}`, `main.tex:672–674`)**: SA 2 cannot be approximated in polynomial time
with **any** approximation ratio `ρ : HCP2Instance → ℝ` unless `P = NP`. -/
theorem lemma3_sa2_no_polytime_approx {ρ : HCP2Instance → ℝ}
    {A : HCP2Instance → List ℕ × List ℕ}
    (hA : ComputableInPolyTime A encHCP2 encSASolution)
    (happrox : minSA2.IsApprox ρ A)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  let feasBool : HCP2Instance × (List ℕ × List ℕ) → Bool := fun p =>
    tasksInRangeBool p.1 && everyBranchInTaskBool p.1 && p.1.isFeasibleSA2List p.2
  have hfeas_pt : ComputableInPolyTime feasBool (encPair encHCP2 encSASolution) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_tasksInRangeBool.comp (fst _ _))
        (computableInPolyTime_everyBranchInTaskBool.comp (fst _ _)))
      HCP2Instance.computableInPolyTime_isFeasibleSA2List
  have hmemP : SA2FeasibleLang ∈ Cslib.Complexity.P encHCP2 :=
    mem_P.2 ⟨fun I => feasBool (I, A I), hfeas_pt.comp (id'.prod hA), fun I => by
      constructor
      · intro hI
        simp only [feasBool, Bool.and_eq_true]
        exact ⟨⟨(tasksInRangeBool_eq_true_iff I).2 hI.1,
          (everyBranchInTaskBool_eq_true_iff I).2 hI.2.1⟩, (happrox I hI).1⟩
      · intro hok
        simp only [feasBool, Bool.and_eq_true] at hok
        obtain ⟨⟨hT, hE⟩, hfeas⟩ := hok
        obtain ⟨a, ha⟩ := HCP2Instance.exists_isSA2Solution_of_isFeasibleSA2List hfeas
        exact ⟨(tasksInRangeBool_eq_true_iff I).1 hT, (everyBranchInTaskBool_eq_true_iff I).1 hE,
          ⟨_, a, ha⟩⟩⟩
  exact Set.Subset.antisymm P_subset_NP (fun B hB => (SA2FeasibleLang_npHard enc B hB).mem_P hmemP)

/-- **Corollary (Figure 1 / `main.tex:159, 356, 383`)**: SA 1 cannot be approximated in polynomial
time with **any** approximation ratio `ρ : HCP1Instance → ℝ` unless `P = NP`. -/
theorem corollary_sa1_no_polytime_approx {ρ : HCP1Instance → ℝ}
    {A : HCP1Instance → List ℕ × List ℕ}
    (hA : ComputableInPolyTime A encHCP1 encSASolution)
    (happrox : minSA1.IsApprox ρ A)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A₂, hA₂, happrox₂⟩ := lemma2_sa2_le_sa1.comp_isApprox hA happrox
  exact lemma3_sa2_no_polytime_approx hA₂ happrox₂ enc

end Papers.arxiv_2503_02566
