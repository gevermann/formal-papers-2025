module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.TransferAutomaton

import Mathlib.Tactic.FinCases

/-!
# Fifteen-State Transfer Automaton and Canonical `v2` Graham Matrix Stipulations

Formalizes the canonical `v2` symmetry-breaking stipulations on $4 \times n$ Graham matrices, the
$15$-state finite state machine and $15 \times 15$ transfer matrix from `decoupage.tex`
(`arXiv:2510.16153v2`) and Figure 1 (`fsm.pdf`, `fsm-small.pdf`, `legend.pdf`), walk counting for
`fsm15WalkCount`, block separation, and projection `proj9` onto the $9$-state automaton under
standard Lean axioms.

## Main declarations
- `StipulationFirstUnbalancedColZeroMajority`, `StipulationHalfBottomMiddleRowTieBreak`,
  `IsCanonicalGraham4`, `IsCanonicalGraham4.toStipulated`, `canonicalGraham4Matrices`,
  `canonicalGraham4Count`: canonical `v2` stipulations and enumeration.
- `transferMatrix15Nat`, `transferMatrix15`, `stateCol15`, `isStartState15`, `isGreenState15`,
  `isPurpleState15`, `isEvenAcceptState15`, `fsm15WalkCount`, `IsTransferWalk15`, `IsValidWalk15`,
  `fsm15WalkCount_succ_eq_card_validWalks`: $15$-state automaton and walk counting.
- `proj9`, `stateCol_proj9`, `transferMatrixNat_proj9`, `IsValidWalk15.toValidWalk`,
  `transferMatrix15Nat_block_left`, `transferMatrix15Nat_block_right`: block separation and
  `Fin 9` projection (in `Papers.arxiv_2510_16153`).

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Figure 1 (lines 317–327,
  `fsm.pdf`, `fsm-small.pdf`, `legend.pdf`), Section "The grammar" (lines 331–360), and Section
  "Maple packages and asymptotics" (lines 522–554).
-/

public section

namespace Papers.arxiv_2510_16153

open scoped Finset Matrix

section CanonicalStipulations

/-- Canonical `v2` column stipulation: the first column whose $0$-count and $1$-count differ
has at least as many $0$'s as $1$'s. -/
@[expose] def StipulationFirstUnbalancedColZeroMajority {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Prop :=
  ∀ j : Fin n,
    (∀ j' : Fin n, (j' : ℕ) < j →
      #(Finset.univ.filter fun i : Fin 4 ↦ M i j' = 1) =
        #(Finset.univ.filter fun i : Fin 4 ↦ M i j' = 0)) →
    #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 0)

/-- Definitional unfolding of `StipulationFirstUnbalancedColZeroMajority`. -/
lemma stipulationFirstUnbalancedColZeroMajority_def {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    StipulationFirstUnbalancedColZeroMajority M ↔
      ∀ j : Fin n,
        (∀ j' : Fin n, (j' : ℕ) < j →
          #(Finset.univ.filter fun i : Fin 4 ↦ M i j' = 1) =
            #(Finset.univ.filter fun i : Fin 4 ↦ M i j' = 0)) →
        #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 1) ≤
          #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 0) := Iff.rfl

/-- Decidability of `StipulationFirstUnbalancedColZeroMajority`. -/
instance instDecidablePredStipulationFirstUnbalancedColZeroMajority {n : ℕ} :
    DecidablePred (StipulationFirstUnbalancedColZeroMajority (n := n)) :=
  fun M ↦ decidable_of_iff _ (stipulationFirstUnbalancedColZeroMajority_def M).symm

/-- `StipulationFirstUnbalancedColZeroMajority` implies `StipulationFirstColZeroMajority`. -/
lemma StipulationFirstUnbalancedColZeroMajority.toFirstColZeroMajority {n : ℕ}
    {M : Matrix (Fin 4) (Fin n) (Fin 2)} (h : StipulationFirstUnbalancedColZeroMajority M) :
    StipulationFirstColZeroMajority M :=
  fun j _ ↦ h j fun _ hj' ↦ False.elim (by omega)

/-- Canonical `v2` middle-row tie-breaking stipulation: when both rows $0$ and $3$ start with
$0$'s on the strict left half ($2 j < n$), the first column $j$ where $M_{1, j} \ne M_{2, j}$
satisfies $M_{1, j} = 1$ (and hence $M_{2, j} = 0$). -/
@[expose] def StipulationHalfBottomMiddleRowTieBreak {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Prop :=
  (∀ j : Fin n, 2 * (j : ℕ) < n → M 0 j = 0 ∧ M 3 j = 0) →
    ∀ j : Fin n, (∀ j' : Fin n, (j' : ℕ) < j → M 1 j' = M 2 j') →
      M 1 j = 1 ∨ M 1 j = M 2 j

/-- Definitional unfolding of `StipulationHalfBottomMiddleRowTieBreak`. -/
lemma stipulationHalfBottomMiddleRowTieBreak_def {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    StipulationHalfBottomMiddleRowTieBreak M ↔
      (∀ j : Fin n, 2 * (j : ℕ) < n → M 0 j = 0 ∧ M 3 j = 0) →
        ∀ j : Fin n, (∀ j' : Fin n, (j' : ℕ) < j → M 1 j' = M 2 j') →
          M 1 j = 1 ∨ M 1 j = M 2 j := Iff.rfl

/-- Equivalent formulation of `StipulationHalfBottomMiddleRowTieBreak` via `M 2 j ≤ M 1 j`. -/
lemma stipulationHalfBottomMiddleRowTieBreak_iff_le {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    StipulationHalfBottomMiddleRowTieBreak M ↔
      (∀ j : Fin n, 2 * (j : ℕ) < n → M 0 j = 0 ∧ M 3 j = 0) →
        ∀ j : Fin n, (∀ j' : Fin n, (j' : ℕ) < j → M 1 j' = M 2 j') → M 2 j ≤ M 1 j :=
  forall_congr' fun _ ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦
    (by decide : ∀ a b : Fin 2, (a = 1 ∨ a = b) ↔ b ≤ a) (M 1 j) (M 2 j)

/-- Decidability of `StipulationHalfBottomMiddleRowTieBreak`. -/
instance instDecidablePredStipulationHalfBottomMiddleRowTieBreak {n : ℕ} :
    DecidablePred (StipulationHalfBottomMiddleRowTieBreak (n := n)) :=
  fun M ↦ decidable_of_iff _ (stipulationHalfBottomMiddleRowTieBreak_def M).symm

/-- Canonical `v2` stipulated $4 \times n$ Graham matrices. -/
@[expose] def IsCanonicalGraham4 {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Prop :=
  IsGrahamMatrix M ∧ StipulationBottomLeftHalfZero M ∧
    StipulationFirstUnbalancedColZeroMajority M ∧ StipulationHalfBottomMiddleRowTieBreak M

/-- Definitional unfolding of `IsCanonicalGraham4`. -/
lemma isCanonicalGraham4_def {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    IsCanonicalGraham4 M ↔
      IsGrahamMatrix M ∧ StipulationBottomLeftHalfZero M ∧
        StipulationFirstUnbalancedColZeroMajority M ∧
        StipulationHalfBottomMiddleRowTieBreak M := Iff.rfl

/-- Decidability of `IsCanonicalGraham4`. -/
instance instDecidablePredIsCanonicalGraham4 {n : ℕ} :
    DecidablePred (IsCanonicalGraham4 (n := n)) :=
  fun M ↦ decidable_of_iff _ (isCanonicalGraham4_def M).symm

/-- Every canonical `v2` $4 \times n$ Graham matrix is a stipulated Graham matrix. -/
theorem IsCanonicalGraham4.toStipulated {n : ℕ} {M : Matrix (Fin 4) (Fin n) (Fin 2)}
    (hM : IsCanonicalGraham4 M) : IsStipulatedGrahamMatrix M :=
  (isStipulatedGrahamMatrix_def M).mpr ⟨hM.1, hM.2.1, hM.2.2.1.toFirstColZeroMajority⟩

/-- Computable `Finset` of all canonical `v2` $4 \times n$ Graham matrices. -/
@[expose] def canonicalGraham4Matrices (n : ℕ) : Finset (Matrix (Fin 4) (Fin n) (Fin 2)) :=
  Finset.univ.filter IsCanonicalGraham4

/-- Membership in `canonicalGraham4Matrices` is equivalent to `IsCanonicalGraham4`. -/
@[simp, grind =] lemma mem_canonicalGraham4Matrices {n : ℕ}
    {M : Matrix (Fin 4) (Fin n) (Fin 2)} :
    M ∈ canonicalGraham4Matrices n ↔ IsCanonicalGraham4 M := by
  simp [canonicalGraham4Matrices]

/-- Number of canonical `v2` $4 \times n$ Graham matrices. -/
@[expose] def canonicalGraham4Count (n : ℕ) : ℕ := #(canonicalGraham4Matrices n)

/-- Definitional unfolding of `canonicalGraham4Count`. -/
lemma canonicalGraham4Count_def (n : ℕ) :
    canonicalGraham4Count n = #(canonicalGraham4Matrices n) := rfl

end CanonicalStipulations

section TransferAutomaton15

/-- The $15 \times 15$ integer transfer matrix of the `v2` finite state machine (`decoupage.tex`,
lines 522–554). -/
@[expose] def transferMatrix15Nat : Matrix (Fin 15) (Fin 15) ℕ :=
  Matrix.of fun (i j : Fin 15) ↦ match (i : ℕ), (j : ℕ) with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 9 | 1, 1 | 1, 3 | 1, 5 | 1, 6
    | 2, 2 | 2, 3 | 2, 5 | 2, 9 | 3, 1 | 3, 2 | 3, 3 | 3, 5 | 3, 6 | 4, 4 | 4, 5 | 4, 6 | 4, 9
    | 5, 4 | 5, 5 | 5, 6 | 5, 8 | 6, 4 | 6, 5 | 6, 6 | 7, 4 | 7, 7 | 8, 4 | 8, 8 | 9, 5 | 9, 9
    | 10, 10 | 10, 12 | 11, 10 | 11, 11 | 11, 12 | 12, 12 | 12, 13 | 13, 12 | 13, 13 | 13, 14
    | 14, 13 | 14, 14 => 1
    | _, _ => 0

/-- Definitional unfolding of `transferMatrix15Nat`. -/
lemma transferMatrix15Nat_def :
    transferMatrix15Nat =
      Matrix.of fun (i j : Fin 15) ↦ match (i : ℕ), (j : ℕ) with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 9 | 1, 1 | 1, 3 | 1, 5 | 1, 6
        | 2, 2 | 2, 3 | 2, 5 | 2, 9 | 3, 1 | 3, 2 | 3, 3 | 3, 5 | 3, 6 | 4, 4 | 4, 5 | 4, 6
        | 4, 9 | 5, 4 | 5, 5 | 5, 6 | 5, 8 | 6, 4 | 6, 5 | 6, 6 | 7, 4 | 7, 7 | 8, 4 | 8, 8
        | 9, 5 | 9, 9 | 10, 10 | 10, 12 | 11, 10 | 11, 11 | 11, 12 | 12, 12 | 12, 13 | 13, 12
        | 13, 13 | 13, 14 | 14, 13 | 14, 14 => 1
        | _, _ => 0 := rfl

/-- Entry evaluation for `transferMatrix15Nat`. -/
@[simp, grind =] lemma transferMatrix15Nat_apply (i j : Fin 15) :
    transferMatrix15Nat i j =
      match (i : ℕ), (j : ℕ) with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 9 | 1, 1 | 1, 3 | 1, 5 | 1, 6
      | 2, 2 | 2, 3 | 2, 5 | 2, 9 | 3, 1 | 3, 2 | 3, 3 | 3, 5 | 3, 6 | 4, 4 | 4, 5 | 4, 6 | 4, 9
      | 5, 4 | 5, 5 | 5, 6 | 5, 8 | 6, 4 | 6, 5 | 6, 6 | 7, 4 | 7, 7 | 8, 4 | 8, 8 | 9, 5 | 9, 9
      | 10, 10 | 10, 12 | 11, 10 | 11, 11 | 11, 12 | 12, 12 | 12, 13 | 13, 12 | 13, 13 | 13, 14
      | 14, 13 | 14, 14 => 1
      | _, _ => 0 := rfl

/-- Every entry of `transferMatrix15Nat` is either $0$ or $1$. -/
lemma transferMatrix15Nat_entry_zero_or_one (i j : Fin 15) :
    transferMatrix15Nat i j = 0 ∨ transferMatrix15Nat i j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Rational-valued $15 \times 15$ transfer matrix for generating function computations. -/
@[expose] def transferMatrix15 : Matrix (Fin 15) (Fin 15) ℚ := transferMatrix15Nat.map Nat.cast
/-- Definitional unfolding of `transferMatrix15`. -/
lemma transferMatrix15_def : transferMatrix15 = transferMatrix15Nat.map Nat.cast := rfl
/-- Entry evaluation for `transferMatrix15`. -/
@[simp, grind =] lemma transferMatrix15_apply (i j : Fin 15) :
    transferMatrix15 i j = (transferMatrix15Nat i j : ℚ) := rfl

/-- Decoding of each state $s \in \mathrm{Fin}\,15$ into its $4$-entry column vector. -/
@[expose] def stateCol15 (s : Fin 15) : Fin 4 → Fin 2 :=
  ![ ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 0, 0, 0],
     ![1, 1, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 0],
     ![0, 1, 1, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 0] ] s

/-- Definitional unfolding of `stateCol15`. -/
lemma stateCol15_def :
    stateCol15 = fun s : Fin 15 ↦
      ![ ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 0, 0, 0],
         ![1, 1, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 0],
         ![0, 1, 1, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 0] ] s := rfl

/-- Every state column of `stateCol15` has bottom entry $0$. -/
@[simp, grind =] lemma stateCol15_bottom (s : Fin 15) : stateCol15 s 3 = 0 := by revert s; decide

/-- Rectangular start states $\{0, 4, 7, 11\}$ of the $15$-state automaton. -/
@[expose] def isStartState15 (s : Fin 15) : Prop := s = 0 ∨ s = 4 ∨ s = 7 ∨ s = 11
/-- Definitional unfolding of `isStartState15`. -/
lemma isStartState15_def : isStartState15 = fun s ↦ s = 0 ∨ s = 4 ∨ s = 7 ∨ s = 11 := rfl
/-- Logical characterization of `isStartState15`. -/
@[simp, grind =] lemma isStartState15_iff {s : Fin 15} :
    isStartState15 s ↔ s = 0 ∨ s = 4 ∨ s = 7 ∨ s = 11 := Iff.rfl
/-- Decidability of `isStartState15`. -/
instance instDecidablePredIsStartState15 : DecidablePred isStartState15 :=
  fun s ↦ inferInstanceAs (Decidable (s = 0 ∨ s = 4 ∨ s = 7 ∨ s = 11))

/-- Green accepting states $\{6, 7, 8, 9\}$ accepting words of any length parity. -/
@[expose] def isGreenState15 (s : Fin 15) : Prop := s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9
/-- Definitional unfolding of `isGreenState15`. -/
lemma isGreenState15_def : isGreenState15 = fun s ↦ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := rfl
/-- Logical characterization of `isGreenState15`. -/
@[simp, grind =] lemma isGreenState15_iff {s : Fin 15} :
    isGreenState15 s ↔ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := Iff.rfl
/-- Decidability of `isGreenState15`. -/
instance instDecidablePredIsGreenState15 : DecidablePred isGreenState15 :=
  fun s ↦ inferInstanceAs (Decidable (s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9))

/-- Purple accepting states $\{4, 5, 11, 12, 14\}$ accepting only when $n$ is even. -/
@[expose] def isPurpleState15 (s : Fin 15) : Prop := s = 4 ∨ s = 5 ∨ s = 11 ∨ s = 12 ∨ s = 14
/-- Definitional unfolding of `isPurpleState15`. -/
lemma isPurpleState15_def :
    isPurpleState15 = fun s : Fin 15 ↦ s = 4 ∨ s = 5 ∨ s = 11 ∨ s = 12 ∨ s = 14 := rfl
/-- Logical characterization of `isPurpleState15`. -/
@[simp, grind =] lemma isPurpleState15_iff {s : Fin 15} :
    isPurpleState15 s ↔ s = 4 ∨ s = 5 ∨ s = 11 ∨ s = 12 ∨ s = 14 := Iff.rfl
/-- Decidability of `isPurpleState15`. -/
instance instDecidablePredIsPurpleState15 : DecidablePred isPurpleState15 :=
  fun s ↦ inferInstanceAs (Decidable (s = 4 ∨ s = 5 ∨ s = 11 ∨ s = 12 ∨ s = 14))

/-- States accepting when $n$ is even: the union of purple and green states. -/
@[expose] def isEvenAcceptState15 (s : Fin 15) : Prop := isPurpleState15 s ∨ isGreenState15 s
/-- Definitional unfolding of `isEvenAcceptState15`. -/
lemma isEvenAcceptState15_def :
    isEvenAcceptState15 = fun s : Fin 15 ↦ isPurpleState15 s ∨ isGreenState15 s := rfl
/-- Logical characterization of `isEvenAcceptState15`. -/
@[simp, grind =] lemma isEvenAcceptState15_iff {s : Fin 15} :
    isEvenAcceptState15 s ↔ isPurpleState15 s ∨ isGreenState15 s := Iff.rfl
/-- Decidability of `isEvenAcceptState15`. -/
instance instDecidablePredIsEvenAcceptState15 : DecidablePred isEvenAcceptState15 :=
  fun s ↦ inferInstanceAs (Decidable (isPurpleState15 s ∨ isGreenState15 s))

/-- Number of accepted walks in the $15$-state finite state machine corresponding to $4 \times n$
canonical `v2` Graham matrices. -/
@[expose] def fsm15WalkCount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if Even (n + 1) then
      ∑ i ∈ ({0, 4, 7, 11} : Finset (Fin 15)),
        ∑ j ∈ ({4, 5, 6, 7, 8, 9, 11, 12, 14} : Finset (Fin 15)),
          (transferMatrix15Nat ^ (n / 2)) i j
    else
      ∑ i ∈ ({0, 4, 7, 11} : Finset (Fin 15)),
        ∑ j ∈ ({6, 7, 8, 9} : Finset (Fin 15)), (transferMatrix15Nat ^ (n / 2)) i j

/-- Base value `fsm15WalkCount 0 = 0`. -/
@[simp, grind =] lemma fsm15WalkCount_zero : fsm15WalkCount 0 = 0 := rfl

/-- Step formula for `fsm15WalkCount (n + 1)`. -/
lemma fsm15WalkCount_succ (n : ℕ) :
    fsm15WalkCount (n + 1) =
      if Even (n + 1) then
        ∑ i ∈ ({0, 4, 7, 11} : Finset (Fin 15)),
          ∑ j ∈ ({4, 5, 6, 7, 8, 9, 11, 12, 14} : Finset (Fin 15)),
            (transferMatrix15Nat ^ (n / 2)) i j
      else
        ∑ i ∈ ({0, 4, 7, 11} : Finset (Fin 15)),
          ∑ j ∈ ({6, 7, 8, 9} : Finset (Fin 15)), (transferMatrix15Nat ^ (n / 2)) i j := rfl

end TransferAutomaton15

section WalkCounting15

/-- A walk `w : Fin (k + 1) → Fin 15` is a transfer walk if every step has entry $1$. -/
@[expose] def IsTransferWalk15 {k : ℕ} (w : Fin (k + 1) → Fin 15) : Prop :=
  ∀ t : Fin k, transferMatrix15Nat (w t.castSucc) (w t.succ) = 1

/-- Definitional unfolding of `IsTransferWalk15`. -/
lemma isTransferWalk15_def {k : ℕ} (w : Fin (k + 1) → Fin 15) :
    IsTransferWalk15 w ↔
      ∀ t : Fin k, transferMatrix15Nat (w t.castSucc) (w t.succ) = 1 := Iff.rfl

/-- Decidability of `IsTransferWalk15`. -/
instance instDecidablePredIsTransferWalk15 (k : ℕ) :
    DecidablePred (IsTransferWalk15 (k := k)) :=
  fun w ↦ decidable_of_iff _ (isTransferWalk15_def w).symm

/-- Valid accepting walk of length `n / 2 + 1` in the $15$-state automaton for width $n + 1$. -/
@[expose] def IsValidWalk15 (n : ℕ) (w : Fin (n / 2 + 1) → Fin 15) : Prop :=
  isStartState15 (w 0) ∧ IsTransferWalk15 w ∧
    if Even (n + 1) then isEvenAcceptState15 (w (Fin.last (n / 2)))
    else isGreenState15 (w (Fin.last (n / 2)))

/-- Definitional unfolding of `IsValidWalk15`. -/
lemma isValidWalk15_def (n : ℕ) (w : Fin (n / 2 + 1) → Fin 15) :
    IsValidWalk15 n w ↔
      isStartState15 (w 0) ∧ IsTransferWalk15 w ∧
        if Even (n + 1) then isEvenAcceptState15 (w (Fin.last (n / 2)))
        else isGreenState15 (w (Fin.last (n / 2))) := Iff.rfl

/-- Decidability of `IsValidWalk15`. -/
instance instDecidablePredIsValidWalk15 (n : ℕ) : DecidablePred (IsValidWalk15 n) :=
  fun w ↦ decidable_of_iff _ (isValidWalk15_def n w).symm

private def appendState15 {k : ℕ} (w : Fin (k + 1) → Fin 15) (s : Fin 15)
    (t : Fin (k + 2)) : Fin 15 :=
  if h : (t : ℕ) < k + 1 then w ⟨t, h⟩ else s

private lemma appendState15_castSucc {k : ℕ} (w : Fin (k + 1) → Fin 15) (s : Fin 15)
    (t : Fin (k + 1)) : appendState15 w s t.castSucc = w t := by simp [appendState15, t.isLt]

private lemma appendState15_last {k : ℕ} (w : Fin (k + 1) → Fin 15) (s : Fin 15) :
    appendState15 w s (Fin.last (k + 1)) = s := by simp [appendState15]

private lemma matrixPow15_eq_card_walks :
    ∀ (k : ℕ) (i j : Fin 15),
      (transferMatrix15Nat ^ k) i j =
        #(Finset.univ.filter fun w : Fin (k + 1) → Fin 15 ↦
          w 0 = i ∧ w (Fin.last k) = j ∧ IsTransferWalk15 w)
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Eq.comm, Finset.card_eq_one]
      refine ⟨fun _ ↦ i, ?_⟩; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h0, _, _⟩ ↦ funext fun t ↦ by fin_cases t; exact h0,
        fun h ↦ h ▸ ⟨rfl, rfl, fun t ↦ Fin.elim0 t⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), Eq.comm, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hij (hw.1.symm.trans hw.2.1)
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    have hsplit : ∀ mid : Fin 15,
        (transferMatrix15Nat ^ k) i mid * transferMatrix15Nat mid j =
          #(Finset.univ.filter fun w : Fin (k + 2) → Fin 15 ↦
            w 0 = i ∧ w (Fin.last k).castSucc = mid ∧ w (Fin.last (k + 1)) = j ∧
              IsTransferWalk15 w) := fun mid ↦ by
      rw [matrixPow15_eq_card_walks k i mid]
      rcases transferMatrix15Nat_entry_zero_or_one mid j with h0 | h1
      · rw [h0, mul_zero, Eq.comm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hstep := hw.2.2.2 (Fin.last k)
        rw [hw.2.1, Fin.succ_last, hw.2.2.1, h0] at hstep; omega
      · rw [h1, mul_one]
        refine Finset.card_bij (fun (w : Fin (k + 1) → Fin 15) _ ↦ appendState15 w j) ?_ ?_ ?_
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          refine ⟨by rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl,
            appendState15_castSucc]; exact hw.1,
            by rw [appendState15_castSucc]; exact hw.2.1, appendState15_last w j,
            Fin.lastCases (by rw [Fin.succ_last, appendState15_last,
              appendState15_castSucc, hw.2.1]; exact h1) fun t₀ ↦ by
              rw [appendState15_castSucc, show (t₀.castSucc.succ : Fin (k + 2)) =
                t₀.succ.castSucc from rfl, appendState15_castSucc]; exact hw.2.2 t₀⟩
        · intro w₁ _ w₂ _ heq; funext t
          exact (appendState15_castSucc w₁ j t).symm.trans
            ((congrFun heq t.castSucc).trans (appendState15_castSucc w₂ j t))
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨fun t ↦ w t.castSucc, ?_, funext (Fin.lastCases ?_ fun t₀ ↦ ?_)⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hw.1, hw.2.1, fun t ↦ hw.2.2.2 t.castSucc⟩
          · rw [appendState15_last, hw.2.2.1]
          · exact appendState15_castSucc (fun s : Fin (k + 1) ↦ w s.castSucc) j t₀
    simp_rw [hsplit]; rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨_, h0, _, hlast, hwalk⟩ ↦ ⟨h0, hlast, hwalk⟩,
        fun ⟨h0, hlast, hwalk⟩ ↦ ⟨w (Fin.last k).castSucc, h0, rfl, hlast, hwalk⟩⟩
    · intro m₁ _ m₂ _ hne; refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      simp only [Finset.mem_filter] at hw1 hw2; exact hne (hw1.2.2.1.symm.trans hw2.2.2.1)

private lemma isEvenAcceptState15_iff_mem (s : Fin 15) :
    isEvenAcceptState15 s ↔ s ∈ ({4, 5, 6, 7, 8, 9, 11, 12, 14} : Finset (Fin 15)) := by
  revert s; decide

/-- `fsm15WalkCount (n + 1)` equals the cardinality of `Finset.univ.filter (IsValidWalk15 n)`. -/
theorem fsm15WalkCount_succ_eq_card_validWalks (n : ℕ) :
    fsm15WalkCount (n + 1) = #(Finset.univ.filter (IsValidWalk15 n)) := by
  rw [fsm15WalkCount_succ]
  set k := n / 2
  let accSet : Finset (Fin 15) :=
    if Even (n + 1) then {4, 5, 6, 7, 8, 9, 11, 12, 14} else {6, 7, 8, 9}
  have hacc : ∀ s : Fin 15, s ∈ accSet ↔
      if Even (n + 1) then isEvenAcceptState15 s else isGreenState15 s := fun s ↦ by
    by_cases hev : Even (n + 1)
    · simp only [accSet, hev, ↓reduceIte, isEvenAcceptState15_iff_mem]
    · simp [accSet, hev]
  have hstart : ∀ s : Fin 15, s ∈ ({0, 4, 7, 11} : Finset (Fin 15)) ↔ isStartState15 s :=
    fun s ↦ by simp only [isStartState15_iff, Finset.mem_insert, Finset.mem_singleton]
  have hinner : ∀ i ∈ ({0, 4, 7, 11} : Finset (Fin 15)),
      ∑ j ∈ accSet, (transferMatrix15Nat ^ k) i j =
        #(Finset.univ.filter fun w : Fin (k + 1) → Fin 15 ↦
          w 0 = i ∧ w (Fin.last k) ∈ accSet ∧ IsTransferWalk15 w) := fun i _ ↦ by
    simp_rw [matrixPow15_eq_card_walks k i]; rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨j, hj, h0, hlast, hwalk⟩ ↦ ⟨h0, hlast ▸ hj, hwalk⟩,
        fun ⟨h0, hlast, hwalk⟩ ↦ ⟨w (Fin.last k), hlast, h0, rfl, hwalk⟩⟩
    · intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      simp only [Finset.mem_filter] at hw1 hw2; exact hne (hw1.2.2.1.symm.trans hw2.2.2.1)
  have houter :
      ∑ i ∈ ({0, 4, 7, 11} : Finset (Fin 15)), ∑ j ∈ accSet, (transferMatrix15Nat ^ k) i j =
        #(Finset.univ.filter (IsValidWalk15 n)) := by
    rw [Finset.sum_congr rfl hinner, ← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        isValidWalk15_def, hstart, hacc]
      exact ⟨fun ⟨i, hi, h0, hlast, hwalk⟩ ↦ ⟨h0 ▸ hi, hwalk, hlast⟩,
        fun ⟨h0, hwalk, hlast⟩ ↦ ⟨w 0, h0, rfl, hlast, hwalk⟩⟩
    · intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      simp only [Finset.mem_filter] at hw1 hw2; exact hne (hw1.2.1.symm.trans hw2.2.1)
  by_cases hev : Even (n + 1) <;> simpa [accSet, hev] using houter

end WalkCounting15

section ProjectionToNineState

/-- Projection from the $15$-state `v2` automaton to the $9$-state automaton. -/
@[expose] def proj9 (s : Fin 15) : Fin 9 :=
  ![0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 3, 0, 1, 3, 2] s

/-- Definitional unfolding of `proj9`. -/
lemma proj9_def :
    proj9 = fun s : Fin 15 ↦ ![0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 3, 0, 1, 3, 2] s := rfl

/-- Evaluation of `proj9` at a state `s : Fin 15`. -/
@[simp, grind =] lemma proj9_apply (s : Fin 15) :
    proj9 s = ![0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 3, 0, 1, 3, 2] s := rfl

/-- `proj9` preserves the decoded $4$-entry state column. -/
theorem stateCol_proj9 (s : Fin 15) : stateCol (proj9 s) = stateCol15 s := by
  fin_cases s <;> decide

/-- `proj9` maps every valid edge of `transferMatrix15Nat` to one of `transferMatrixNat`. -/
theorem transferMatrixNat_proj9 {s₁ s₂ : Fin 15} (h : transferMatrix15Nat s₁ s₂ = 1) :
    transferMatrixNat (proj9 s₁) (proj9 s₂) = 1 := by
  revert h; fin_cases s₁ <;> fin_cases s₂ <;> decide

/-- `proj9` maps $15$-state start states to $9$-state start states. -/
theorem isStartState_proj9 {s : Fin 15} (h : isStartState15 s) :
    isStartState (proj9 s) := by revert s h; decide

/-- `proj9` maps $15$-state green states to $9$-state green states. -/
theorem isGreenState_proj9 {s : Fin 15} (h : isGreenState15 s) :
    isGreenState (proj9 s) := by revert s h; decide

/-- `proj9` maps $15$-state even-accepting states to $9$-state even-accepting states. -/
theorem isEvenAcceptState_proj9 {s : Fin 15} (h : isEvenAcceptState15 s) :
    isEvenAcceptState (proj9 s) := by revert s h; decide

/-- `proj9` maps valid accepting walks of the $15$-state automaton to those of the $9$-state
automaton. -/
theorem IsValidWalk15.toValidWalk {n : ℕ} {w : Fin (n / 2 + 1) → Fin 15}
    (hw : IsValidWalk15 n w) : IsValidWalk n (proj9 ∘ w) := by
  rcases hw with ⟨hstart, hwalk, hacc⟩
  refine ⟨isStartState_proj9 hstart, fun t ↦ transferMatrixNat_proj9 (hwalk t), ?_⟩
  by_cases hev : Even (n + 1)
  · simp only [hev, ↓reduceIte] at hacc ⊢; exact isEvenAcceptState_proj9 hacc
  · simp only [hev, ↓reduceIte] at hacc ⊢; exact isGreenState_proj9 hacc

/-- Transitions from states $0..9$ (`fsm.pdf`) stay in states $0..9$. -/
theorem transferMatrix15Nat_block_left {s₁ s₂ : Fin 15} (hs₁ : (s₁ : ℕ) < 10)
    (h : transferMatrix15Nat s₁ s₂ = 1) : (s₂ : ℕ) < 10 := by
  revert hs₁ h; fin_cases s₁ <;> fin_cases s₂ <;> decide

/-- Transitions from states $10..14$ (`fsm-small.pdf`) stay in states $10..14$. -/
theorem transferMatrix15Nat_block_right {s₁ s₂ : Fin 15} (hs₁ : 10 ≤ (s₁ : ℕ))
    (h : transferMatrix15Nat s₁ s₂ = 1) : 10 ≤ (s₂ : ℕ) := by
  revert hs₁ h; fin_cases s₁ <;> fin_cases s₂ <;> decide

end ProjectionToNineState

end Papers.arxiv_2510_16153
