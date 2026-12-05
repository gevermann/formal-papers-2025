module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.OVMinimality
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Cycle Equivalence, Edge Bounds, and Lemma 9 (`lemma: reduction`, Section 4.2)

This module completes Lemma 9 (`lemma: reduction`, `main.tex:577-598`) of `arXiv:2504.19537`
directly under standard Lean axioms:

* **Cycle synchronization & Property (1) (`ovCoreDFA_common_cycle_iff`)**:
  Using the acyclic entry rank `ovEntryRank`, core cycle position `ovCyclePos` mod
  `P = d + 4 k + 15`, and the unique 5-`#` run for `d ≥ 1` (plus vacuous orthogonality for
  `d = 0`), two distinct states of `ovCoreDFA` share a nonempty cycle iff `(A, B) ∈ OV`, and in
  that case `â_i` and `b̂_j` share a cycle with `â_i ⋈ b̂_j`.
* **Edge count bounds (`ovCoreDFA_numEdges_le`, `ovCoreDFA_numEdges_ge`)**:
  `(n₁ + n₂) (d + 2 k + 11) ≤ m ≤ 2 ((n₁ + n₂) (d + 5 k + 18) + 5)`, i.e.
  `m = Θ(N (d + log N))`.
* **Unified minimum trimmed DFA `ovDFA` and Lemma 9**:
  Extends `ovCoreDFA` to all instances `p : List (List Bool) × List (List Bool)` via a 1-state
  minimum trimmed DFA recognizing `{[]}` when `p.1` or `p.2` is empty, proving
  `ovDFA_isMinimalTrimmed`, `ov_iff_exists_intertwined_cycle`,
  `ov_iff_not_isUniversallyWheeler`, and concrete YES/NO witnesses.

## Main definitions

* `Papers.arxiv_2504_19537.OVFullState`
* `Papers.arxiv_2504_19537.ovDFA`

## Main results

* `Papers.arxiv_2504_19537.ovCoreDFA_common_cycle_iff`
* `Papers.arxiv_2504_19537.ovCoreDFA_numEdges_le`
* `Papers.arxiv_2504_19537.ovCoreDFA_numEdges_ge`
* `Papers.arxiv_2504_19537.ovDFA_isMinimalTrimmed`
* `Papers.arxiv_2504_19537.ov_iff_exists_intertwined_cycle`
* `Papers.arxiv_2504_19537.ov_iff_not_isUniversallyWheeler`
-/

public section

namespace Papers.arxiv_2504_19537

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Cycle synchronization and Property (1) (`main.tex:593-595`) -/

section CycleEquiv

variable (A B : List (List Bool)) (hA : 0 < A.length) (hB : 0 < B.length)

private def ovInCore {n₁ n₂ d k : ℕ} : OVState n₁ n₂ d k → Bool
  | .start | .entA .. | .entALeaf _ | .entAP _ | .entAQ _ | .entAZ _ |
    .entB .. | .entBLeaf _ | .entBP _ | .entBZ _ => false
  | .vecA .. | .revA .. | .sepA2 | .fwdA .. | .tailA .. |
    .vecB .. | .midB .. | .revB .. | .sepB4 _ | .fwdB .. | .sepB5 .. => true

private def ovEntryRank {n₁ n₂ d k : ℕ} : OVState n₁ n₂ d k → ℕ
  | .start => k + 5
  | .entA len _ _ _ => k + 4 - len
  | .entALeaf _ => 4
  | .entAP _ => 3
  | .entAQ _ => 3
  | .entAZ _ => 2
  | .entB len _ _ _ => k + 4 - len
  | .entBLeaf _ => 4
  | .entBP _ => 3
  | .entBZ _ => 2
  | _ => 0

private def ovCyclePeriod (d k : ℕ) : ℕ := d + 4 * k + 15

private def ovCyclePos {n₁ n₂ d k : ℕ} : OVState n₁ n₂ d k → ℕ
  | .vecA _ r => r.1
  | .revA h _ _ _ _ => d + 1 + (k - h)
  | .sepA2 => d + k + 2
  | .fwdA len _ _ _ => d + k + 3 + len
  | .tailA _ t => d + 2 * k + 3 + t.1
  | .vecB _ r => r.1
  | .midB _ t => d + 1 + t.1
  | .revB h _ _ _ _ => d + 2 * k + 6 + (k - h)
  | .sepB4 t => d + 3 * k + 7 + t.1
  | .fwdB len _ _ _ => d + 3 * k + 10 + len
  | .sepB5 _ t => d + 4 * k + 10 + t.1
  | _ => 0

private def ovCorePosIsHash (d k pos : ℕ) : Bool :=
  decide (pos = d ∨
    (d + k + 1 ≤ pos ∧ pos < d + k + 3) ∨
    (d + 2 * k + 3 ≤ pos ∧ pos < d + 2 * k + 6) ∨
    (d + 3 * k + 6 ≤ pos ∧ pos < d + 3 * k + 10) ∨
    (d + 4 * k + 10 ≤ pos ∧ pos < d + 4 * k + 15))

private theorem ovCyclePos_lt {n₁ n₂ d k : ℕ} (s : OVState n₁ n₂ d k) :
    ovCyclePos s < ovCyclePeriod d k := by
  cases s <;> simp only [ovCyclePos, ovCyclePeriod] <;> omega

private theorem ovEntryRank_step
    {s s' : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)} {c : OVAlpha}
    (hs : (ovCoreDFA A B hA hB).step s c = some s') :
    ovEntryRank s' ≤ ovEntryRank s ∧ (ovInCore s = false → ovEntryRank s' < ovEntryRank s) := by
  cases s with
  | start =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_start, Option.some.injEq, reduceCtorEq] at hs <;>
      subst hs <;> simp [ovEntryRank, ovInCore]
  | entA len val hlen hval =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_entA] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovEntryRank, ovInCore] <;> omega
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovEntryRank, ovInCore] <;> omega
  | entB len val hlen hval =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_entB] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovEntryRank, ovInCore] <;> omega
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovEntryRank, ovInCore] <;> omega
  | entALeaf _ | entAP _ | entAQ _ | entAZ _ | entBLeaf _ | entBP _ | entBZ _ =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_entALeaf, ovCoreStep_entAP,
      ovCoreStep_entAQ, ovCoreStep_entAZ, ovCoreStep_entBLeaf, ovCoreStep_entBP,
      ovCoreStep_entBZ, Option.some.injEq, reduceCtorEq] at hs <;>
      subst hs <;> simp [ovEntryRank, ovInCore]
  | vecA _ r | vecB _ r =>
    simp only [ovCoreDFA_step, ovCoreStep_vecA, ovCoreStep_vecB] at hs
    by_cases hr : r.1 < OV.dim (A, B)
    · simp only [hr, ↓reduceDIte] at hs
      cases c <;> dsimp only at hs
      · cases hs
      · try (split_ifs at hs)
        simp only [Option.some.injEq] at hs; subst hs; simp [ovEntryRank, ovInCore]
      · try (split_ifs at hs)
        simp only [Option.some.injEq] at hs; subst hs; simp [ovEntryRank, ovInCore]
    · simp only [hr, ↓reduceDIte] at hs
      cases c <;> simp only [Option.some.injEq, reduceCtorEq] at hs
      subst hs; simp [ovEntryRank, ovInCore]
  | revA h _ _ _ _ | revB h _ _ _ _ =>
    cases h with
    | zero =>
      cases c <;> simp only [ovCoreDFA_step, ovCoreStep_revA_zero, ovCoreStep_revB_zero,
        Option.some.injEq, reduceCtorEq] at hs
      subst hs; simp [ovEntryRank, ovInCore]
    | succ _ =>
      simp only [ovCoreDFA_step, ovCoreStep_revA_succ, ovCoreStep_revB_succ] at hs
      split_ifs at hs
      simp only [Option.some.injEq] at hs; subst hs; simp [ovEntryRank, ovInCore]
  | sepA2 =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_sepA2, Option.some.injEq, reduceCtorEq] at hs
    subst hs; simp [ovEntryRank, ovInCore]
  | fwdA _ _ _ _ | fwdB _ _ _ _ =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_fwdA, ovCoreStep_fwdB] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovEntryRank, ovInCore]
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovEntryRank, ovInCore]
  | tailA _ _ | midB _ _ =>
    simp only [ovCoreDFA_step, ovCoreStep_tailA, ovCoreStep_midB] at hs
    split_ifs at hs <;> cases c <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;>
      subst hs <;> simp [ovEntryRank, ovInCore]
  | sepB4 _ | sepB5 _ _ =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_sepB4, ovCoreStep_sepB5] at hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovEntryRank, ovInCore]
    · cases hs
    · cases hs

private theorem ovInCore_of_cycle
    {u : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)} {γ : List OVAlpha}
    (hγ : γ ≠ []) (hcyc : (ovCoreDFA A B hA hB).evalFrom u γ = some u) :
    ovInCore u = true := by
  have hmono : ∀ {s s' : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
      {w : List OVAlpha},
      (ovCoreDFA A B hA hB).evalFrom s w = some s' → ovEntryRank s' ≤ ovEntryRank s := by
    intro s s' w hw
    induction w generalizing s with
    | nil => cases Option.some.inj hw; exact le_rfl
    | cons c ws ih =>
      rw [PDFA.evalFrom_cons, Option.bind_eq_some_iff] at hw
      rcases hw with ⟨s₁, hs₁, hws⟩
      exact le_trans (ih hws) (ovEntryRank_step A B hA hB hs₁).1
  cases γ with
  | nil => exact absurd rfl hγ
  | cons c ws =>
    rw [PDFA.evalFrom_cons, Option.bind_eq_some_iff] at hcyc
    rcases hcyc with ⟨s₁, hs₁, hws⟩
    by_contra hnot
    have hf : ovInCore u = false := by cases h : ovInCore u <;> simp_all
    have hlt := (ovEntryRank_step A B hA hB hs₁).2 hf
    have hle := hmono hws
    omega

private theorem ovCoreStep_cycle
    {s s' : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)} {c : OVAlpha}
    (hcore : ovInCore s = true) (hs : (ovCoreDFA A B hA hB).step s c = some s') :
    ovInCore s' = true ∧
      ovIsSideB s' = ovIsSideB s ∧
      ovCyclePos s' = (ovCyclePos s + 1) % ovCyclePeriod (OV.dim (A, B)) (ovK A.length B.length) ∧
      c.isHash = ovCorePosIsHash (OV.dim (A, B)) (ovK A.length B.length) (ovCyclePos s) := by
  cases s with
  | start | entA _ _ _ _ | entALeaf _ | entAP _ | entAQ _ | entAZ _ =>
    simp [ovInCore] at hcore
  | entB _ _ _ _ | entBLeaf _ | entBP _ | entBZ _ =>
    simp [ovInCore] at hcore
  | vecA i r =>
    simp only [ovCoreDFA_step, ovCoreStep_vecA] at hs
    by_cases hr : r.1 < OV.dim (A, B)
    · simp only [hr, ↓reduceDIte] at hs
      cases c with
      | hash => cases hs
      | zero =>
        simp only [Option.some.injEq] at hs; subst hs
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
      | one =>
        split_ifs at hs
        simp only [Option.some.injEq] at hs; subst hs
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
    · simp only [hr, ↓reduceDIte] at hs
      cases c with
      | hash =>
        simp only [Option.some.injEq] at hs; subst hs
        have hreq : r.1 = OV.dim (A, B) := by omega
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos, hreq]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp [hreq]
      | zero | one => cases hs
  | revA h val hh hval1 hval2 =>
    cases h with
    | zero =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_revA_zero, Option.some.injEq, reduceCtorEq] at hs
      subst hs
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp only [ovCyclePos, Nat.sub_zero]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · unfold ovCorePosIsHash ovCyclePos; simp; omega
    | succ h' =>
      simp only [ovCoreDFA_step, ovCoreStep_revA_succ] at hs
      split_ifs at hs with hc
      simp only [Option.some.injEq] at hs; subst hs; subst hc
      have hnh : (ovBit (Nat.testBit val h')).isHash = false := by
        cases Nat.testBit val h' <;> rfl
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · unfold ovCorePosIsHash ovCyclePos; simp [hnh]; omega
  | sepA2 =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_sepA2, Option.some.injEq, reduceCtorEq] at hs
    subst hs
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [ovCyclePos]
      rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]
    · unfold ovCorePosIsHash ovCyclePos; simp
  | fwdA len val hlen hval =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_fwdA] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
  | tailA i t =>
    simp only [ovCoreDFA_step, ovCoreStep_tailA] at hs
    cases hth : tailAIsHash (ovK A.length B.length) t.1 <;> rw [hth] at hs <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
    · have hfalse : ovCorePosIsHash (OV.dim (A, B)) (ovK A.length B.length)
          (OV.dim (A, B) + 2 * ovK A.length B.length + 3 + t.1) = false := by
        rw [tailAIsHash_eq_decide] at hth; unfold ovCorePosIsHash
        simp only [decide_eq_false_iff_not] at hth ⊢; omega
      cases c <;> simp only [reduceCtorEq] at hs <;>
        split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, by simpa [ovCyclePos] using hfalse.symm⟩
        simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · exfalso; rw [tailAIsHash_eq_decide] at hth; simp at hth; omega
      · refine ⟨rfl, rfl, ?_, by simpa [ovCyclePos] using hfalse.symm⟩
        simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · exfalso; rw [tailAIsHash_eq_decide] at hth; simp at hth; omega
    · have htrue : ovCorePosIsHash (OV.dim (A, B)) (ovK A.length B.length)
          (OV.dim (A, B) + 2 * ovK A.length B.length + 3 + t.1) = true := by
        rw [tailAIsHash_eq_decide] at hth; unfold ovCorePosIsHash
        simp only [decide_eq_true_eq] at hth ⊢; omega
      cases c <;> simp only [reduceCtorEq] at hs
      split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, by simpa [ovCyclePos] using htrue.symm⟩
        simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · refine ⟨rfl, rfl, ?_, by simpa [ovCyclePos] using htrue.symm⟩
        simp only [ovCyclePos]
        have heq : OV.dim (A, B) + 2 * ovK A.length B.length + 3 + t.1 + 1 =
            ovCyclePeriod (OV.dim (A, B)) (ovK A.length B.length) := by
          unfold ovCyclePeriod; omega
        rw [heq, Nat.mod_self]
  | vecB j r =>
    simp only [ovCoreDFA_step, ovCoreStep_vecB] at hs
    by_cases hr : r.1 < OV.dim (A, B)
    · simp only [hr, ↓reduceDIte] at hs
      cases c with
      | hash => cases hs
      | zero =>
        split_ifs at hs; simp only [Option.some.injEq] at hs; subst hs
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
      | one =>
        simp only [Option.some.injEq] at hs; subst hs
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
    · simp only [hr, ↓reduceDIte] at hs
      cases c with
      | hash =>
        simp only [Option.some.injEq] at hs; subst hs
        have hreq : r.1 = OV.dim (A, B) := by omega
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos, hreq]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]
        · unfold ovCorePosIsHash ovCyclePos; simp [hreq]
      | zero | one => cases hs
  | midB j t =>
    simp only [ovCoreDFA_step, ovCoreStep_midB] at hs
    cases hth : midBIsHash (ovK A.length B.length) t.1 <;> rw [hth] at hs <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
    · have hfalse : ovCorePosIsHash (OV.dim (A, B)) (ovK A.length B.length)
          (OV.dim (A, B) + 1 + t.1) = false := by
        rw [midBIsHash_eq_decide] at hth; unfold ovCorePosIsHash
        simp only [decide_eq_false_iff_not] at hth ⊢; omega
      cases c <;> simp only [reduceCtorEq] at hs <;>
        split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, by simpa [ovCyclePos] using hfalse.symm⟩
        simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · exfalso; rw [midBIsHash_eq_decide] at hth; simp at hth; omega
      · refine ⟨rfl, rfl, ?_, by simpa [ovCyclePos] using hfalse.symm⟩
        simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · exfalso; rw [midBIsHash_eq_decide] at hth; simp at hth; omega
    · have htrue : ovCorePosIsHash (OV.dim (A, B)) (ovK A.length B.length)
          (OV.dim (A, B) + 1 + t.1) = true := by
        rw [midBIsHash_eq_decide] at hth; unfold ovCorePosIsHash
        simp only [decide_eq_true_eq] at hth ⊢; omega
      cases c <;> simp only [reduceCtorEq] at hs
      split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, by simpa [ovCyclePos] using htrue.symm⟩
        simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · refine ⟨rfl, rfl, ?_, by simpa [ovCyclePos] using htrue.symm⟩
        simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
  | revB h val hh hval1 hval2 =>
    cases h with
    | zero =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_revB_zero, Option.some.injEq, reduceCtorEq] at hs
      subst hs
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp only [ovCyclePos, Nat.sub_zero]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · unfold ovCorePosIsHash ovCyclePos; simp; omega
    | succ h' =>
      simp only [ovCoreDFA_step, ovCoreStep_revB_succ] at hs
      split_ifs at hs with hc
      simp only [Option.some.injEq] at hs; subst hs; subst hc
      have hnh : (ovBit (Nat.testBit val h')).isHash = false := by
        cases Nat.testBit val h' <;> rfl
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp only [ovCyclePos]
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
      · unfold ovCorePosIsHash ovCyclePos; simp [hnh]; omega
  | sepB4 t =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_sepB4] at hs
    · split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
    · cases hs
    · cases hs
  | fwdB len val hlen hval =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_fwdB] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
  | sepB5 j t =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_sepB5] at hs
    · split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod; omega)]; omega
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · simp only [ovCyclePos]
          have heq : OV.dim (A, B) + 4 * ovK A.length B.length + 10 + t.1 + 1 =
              ovCyclePeriod (OV.dim (A, B)) (ovK A.length B.length) := by
            unfold ovCyclePeriod; omega
          rw [heq, Nat.mod_self]
        · unfold ovCorePosIsHash ovCyclePos; simp; omega
    · cases hs
    · cases hs

private theorem ovCoreEvalFrom_cycle
    {s s' : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)} {w : List OVAlpha}
    (hcore : ovInCore s = true) (hw : (ovCoreDFA A B hA hB).evalFrom s w = some s') :
    ovInCore s' = true ∧
      ovIsSideB s' = ovIsSideB s ∧
      ovCyclePos s' =
        (ovCyclePos s + w.length) % ovCyclePeriod (OV.dim (A, B)) (ovK A.length B.length) ∧
      ∀ t (ht : t < w.length),
        (w[t]'ht).isHash = ovCorePosIsHash (OV.dim (A, B)) (ovK A.length B.length)
          ((ovCyclePos s + t) % ovCyclePeriod (OV.dim (A, B)) (ovK A.length B.length)) := by
  induction w generalizing s with
  | nil =>
    cases Option.some.inj hw
    refine ⟨hcore, rfl, ?_, fun t ht => by simp at ht⟩
    simp [Nat.mod_eq_of_lt (ovCyclePos_lt s')]
  | cons c ws ih =>
    rw [PDFA.evalFrom_cons, Option.bind_eq_some_iff] at hw
    rcases hw with ⟨s₁, hs₁, hws⟩
    rcases ovCoreStep_cycle A B hA hB hcore hs₁ with ⟨hc1, hside1, hpos1, hhash1⟩
    rcases ih hc1 hws with ⟨hc', hside', hpos', hmask'⟩
    refine ⟨hc', hside'.trans hside1, ?_, fun t ht => ?_⟩
    · rw [hpos', hpos1, List.length_cons, Nat.mod_add_mod]
      congr 1; omega
    · cases t with
      | zero =>
        simpa [Nat.mod_eq_of_lt (ovCyclePos_lt s)] using hhash1
      | succ t' =>
        have h := hmask' t' (by simpa using ht)
        rw [hpos1, Nat.mod_add_mod] at h
        simpa [Nat.add_assoc, Nat.add_comm 1 t'] using h

private theorem unique_five_hash_run {d k p : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hp : p < ovCyclePeriod d k)
    (h5 : ∀ r < 5, ovCorePosIsHash d k ((p + r) % ovCyclePeriod d k) = true) :
    p = d + 4 * k + 10 := by
  have h0 := h5 0 (by omega)
  have h1 := h5 1 (by omega)
  have h2 := h5 2 (by omega)
  have h3 := h5 3 (by omega)
  have h4 := h5 4 (by omega)
  have hmod : ∀ r, r < 5 → (p + r) % ovCyclePeriod d k =
      if p + r < ovCyclePeriod d k then p + r else p + r - ovCyclePeriod d k := by
    intro r hr
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by unfold ovCyclePeriod at *; omega)]
  rw [hmod 0 (by omega)] at h0
  rw [hmod 1 (by omega)] at h1
  rw [hmod 2 (by omega)] at h2
  rw [hmod 3 (by omega)] at h3
  rw [hmod 4 (by omega)] at h4
  unfold ovCyclePeriod at hp
  unfold ovCorePosIsHash ovCyclePeriod at h0 h1 h2 h3 h4
  simp only [decide_eq_true_eq] at h0 h1 h2 h3 h4
  split_ifs at h0 h1 h2 h3 h4 <;> omega

private theorem ovCore_pos_zero_cases
    {s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
    (hcore : ovInCore s = true) (hpos : ovCyclePos s = 0) :
    (∃ i, s = ovAHat i) ∨ (∃ j, s = ovBHat j) := by
  cases s with
  | vecA i r =>
    simp only [ovCyclePos] at hpos
    have hr0 : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hpos
    subst hr0; exact Or.inl ⟨i, rfl⟩
  | vecB j r =>
    simp only [ovCyclePos] at hpos
    have hr0 : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hpos
    subst hr0; exact Or.inr ⟨j, rfl⟩
  | start | entA _ _ _ _ | entALeaf _ | entAP _ | entAQ _ | entAZ _ =>
    simp [ovInCore] at hcore
  | entB _ _ _ _ | entBLeaf _ | entBP _ | entBZ _ =>
    simp [ovInCore] at hcore
  | revA _ _ _ _ _ | sepA2 | fwdA _ _ _ _ | tailA _ _ | midB _ _ =>
    simp [ovCyclePos] at hpos
  | revB _ _ _ _ _ | sepB4 _ | fwdB _ _ _ _ | sepB5 _ _ =>
    simp [ovCyclePos] at hpos

private theorem ovCore_sideA_bottleneck
    {s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
    (hcore : ovInCore s = true) (hside : ovIsSideB s = false)
    (hpos : ovCyclePos s = OV.dim (A, B) + ovK A.length B.length + 1) :
    s = ovHA hA := by
  cases s with
  | revA h val hh hv1 hv2 =>
    simp only [ovCyclePos] at hpos
    have hh0 : h = 0 := by omega
    subst hh0
    have hv0 : val = 0 := by simp at hv2; omega
    subst hv0; rfl
  | vecA _ r | fwdA _ _ _ _ | tailA _ _ | sepA2 => simp only [ovCyclePos] at hpos; omega
  | _ => simp [ovInCore] at hcore hside

private theorem ovCore_sideB_bottleneck
    {s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
    (hcore : ovInCore s = true) (hside : ovIsSideB s = true)
    (hpos : ovCyclePos s = OV.dim (A, B) + 3 * ovK A.length B.length + 6) :
    s = ovHB hB := by
  cases s with
  | revB h val hh hv1 hv2 =>
    simp only [ovCyclePos] at hpos
    have hh0 : h = 0 := by omega
    subst hh0
    have hv0 : val = 0 := by simp at hv2; omega
    subst hv0; rfl
  | vecB _ r | midB _ _ | sepB4 _ | fwdB _ _ _ _ | sepB5 _ _ =>
    simp only [ovCyclePos] at hpos; omega
  | _ => simp [ovInCore] at hcore hside

private theorem evalFrom_vecA_orth_bits (i : Fin A.length) :
    ∀ (r m : ℕ) (hrm : r + m ≤ OV.dim (A, B)) (w : List OVAlpha) (hw : w.length = m)
      (q : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)),
      (ovCoreDFA A B hA hB).evalFrom (.vecA i ⟨r, by omega⟩) w = some q →
      ∀ s (hs : s < m), (A[i.1]'i.2).getD (r + s) false = true → w[s]'(by omega) = .zero := by
  intro r m
  induction m generalizing r with
  | zero => intro _ _ _ _ _ s hs; omega
  | succ m ih =>
    intro hrm w hw q hq s hs
    cases w with
    | nil => simp at hw
    | cons c ws =>
      rw [PDFA.evalFrom_cons, Option.bind_eq_some_iff] at hq
      rcases hq with ⟨s₁, hs₁, hws⟩
      have hr : r < OV.dim (A, B) := by omega
      simp only [ovCoreDFA_step, ovCoreStep_vecA, hr, ↓reduceDIte] at hs₁
      have hs₁_eq : s₁ = .vecA i ⟨r + 1, by omega⟩ ∧
          ((A[i.1]'i.2).getD r false = true → c = .zero) := by
        cases c with
        | hash => cases hs₁
        | zero => simp only [Option.some.injEq] at hs₁; exact ⟨hs₁.symm, fun _ => rfl⟩
        | one =>
          split_ifs at hs₁ with hbit
          simp only [Option.some.injEq] at hs₁
          exact ⟨hs₁.symm, fun ht => by rw [ht] at hbit; cases hbit⟩
      rcases hs₁_eq with ⟨rfl, hbit⟩
      cases s with
      | zero =>
        simpa using hbit
      | succ s' =>
        simpa [Nat.add_assoc, Nat.add_comm 1 s'] using
          ih (r + 1) (by omega) ws (by simp at hw; omega) q hws s' (by omega)

private theorem evalFrom_vecB_orth_bits (j : Fin B.length) :
    ∀ (r m : ℕ) (hrm : r + m ≤ OV.dim (A, B)) (w : List OVAlpha) (hw : w.length = m)
      (q : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)),
      (ovCoreDFA A B hA hB).evalFrom (.vecB j ⟨r, by omega⟩) w = some q →
      ∀ s (hs : s < m), (B[j.1]'j.2).getD (r + s) false = true → w[s]'(by omega) = .one := by
  intro r m
  induction m generalizing r with
  | zero => intro _ _ _ _ _ s hs; omega
  | succ m ih =>
    intro hrm w hw q hq s hs
    cases w with
    | nil => simp at hw
    | cons c ws =>
      rw [PDFA.evalFrom_cons, Option.bind_eq_some_iff] at hq
      rcases hq with ⟨s₁, hs₁, hws⟩
      have hr : r < OV.dim (A, B) := by omega
      simp only [ovCoreDFA_step, ovCoreStep_vecB, hr, ↓reduceDIte] at hs₁
      have hs₁_eq : s₁ = .vecB j ⟨r + 1, by omega⟩ ∧
          ((B[j.1]'j.2).getD r false = true → c = .one) := by
        cases c with
        | hash => cases hs₁
        | one => simp only [Option.some.injEq] at hs₁; exact ⟨hs₁.symm, fun _ => rfl⟩
        | zero =>
          split_ifs at hs₁ with hbit
          simp only [Option.some.injEq] at hs₁
          exact ⟨hs₁.symm, fun ht => by rw [ht] at hbit; cases hbit⟩
      rcases hs₁_eq with ⟨rfl, hbit⟩
      cases s with
      | zero =>
        simpa using hbit
      | succ s' =>
        simpa [Nat.add_assoc, Nat.add_comm 1 s'] using
          ih (r + 1) (by omega) ws (by simp at hw; omega) q hws s' (by omega)

private theorem evalFrom_vecA_of_orth (i : Fin A.length) (j : Fin B.length)
    (horth : OV.Orthogonal (A[i.1]'i.2) (B[j.1]'j.2)) :
    let wvec : List OVAlpha :=
      (List.range (OV.dim (A, B))).map (fun r => ovBit ((B[j.1]'j.2).getD r false))
    (ovCoreDFA A B hA hB).evalFrom (ovAHat i) wvec =
      some (.vecA i ⟨OV.dim (A, B), Nat.lt_succ_self _⟩) ∧
    (ovCoreDFA A B hA hB).evalFrom (ovBHat j) wvec =
      some (.vecB j ⟨OV.dim (A, B), Nat.lt_succ_self _⟩) := by
  suffices ∀ (r m : ℕ) (hrm : r + m ≤ OV.dim (A, B)),
      let w := (List.range' r m).map (fun s => ovBit ((B[j.1]'j.2).getD s false))
      (ovCoreDFA A B hA hB).evalFrom (.vecA i ⟨r, by omega⟩) w =
        some (.vecA i ⟨r + m, by omega⟩) ∧
      (ovCoreDFA A B hA hB).evalFrom (.vecB j ⟨r, by omega⟩) w =
        some (.vecB j ⟨r + m, by omega⟩) by
    simpa [List.range_eq_range', ovAHat_eq_vecA, ovBHat_eq_vecB] using
      this 0 (OV.dim (A, B)) (by omega)
  intro r m
  induction m generalizing r with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro hrm
    simp only [List.range'_succ, List.map_cons, PDFA.evalFrom_cons]
    have hr : r < OV.dim (A, B) := by omega
    have hstA : (ovCoreDFA A B hA hB).step (.vecA i ⟨r, by omega⟩)
        (ovBit ((B[j.1]'j.2).getD r false)) = some (.vecA i ⟨r + 1, by omega⟩) := by
      simp only [ovCoreDFA_step, ovCoreStep_vecA, hr, ↓reduceDIte]
      cases hb : (B[j.1]'j.2).getD r false with
      | false => rfl
      | true =>
        have ha : (A[i.1]'i.2).getD r false = false := by
          rcases horth r with h | h
          · exact h
          · rw [hb] at h; cases h
        simp only [ovBit_true, ha, ↓reduceIte]
    have hstB : (ovCoreDFA A B hA hB).step (.vecB j ⟨r, by omega⟩)
        (ovBit ((B[j.1]'j.2).getD r false)) = some (.vecB j ⟨r + 1, by omega⟩) := by
      simp only [ovCoreDFA_step, ovCoreStep_vecB, hr, ↓reduceDIte]
      cases hb : (B[j.1]'j.2).getD r false with
      | false => simp
      | true => rfl
    rw [hstA, hstB, Option.bind_some, Option.bind_some]
    rcases ih (r + 1) (by omega) with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · convert h1 using 2; exact OVState.toNat_injective (by simp; omega)
    · convert h2 using 2; exact OVState.toNat_injective (by simp; omega)

private theorem evalFrom_wordPow_cycle {α Q : Type*} (M : PDFA α Q) {u : Q} {γ : List α}
    (hcyc : M.evalFrom u γ = some u) (n : ℕ) :
    M.evalFrom u (wordPow γ n) = some u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordPow_succ, PDFA.evalFrom_append, hcyc, Option.bind_some]
    exact ih

/-- Property (1) and cycle characterization of `ovCoreDFA` (`main.tex:593-595`). -/
theorem ovCoreDFA_common_cycle_iff :
    (A, B) ∈ OV ↔
      ∃ u v, u ≠ v ∧ (ovCoreDFA A B hA hB).Intertwined u v ∧
        ∃ γ : List OVAlpha, γ ≠ [] ∧
          (ovCoreDFA A B hA hB).prod.evalFrom (u, v) γ = some (u, v) := by
  have hk := ovK_pos A.length B.length
  constructor
  · rintro ⟨a, ha, b, hb, horth⟩
    obtain ⟨i_n, hi_lt, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j_n, hj_lt, rfl⟩ := List.getElem_of_mem hb
    let i : Fin A.length := ⟨i_n, hi_lt⟩
    let j : Fin B.length := ⟨j_n, hj_lt⟩
    let k := ovK A.length B.length
    let wvec : List OVAlpha :=
      (List.range (OV.dim (A, B))).map (fun r => ovBit ((B[j.1]'j.2).getD r false))
    let wi := ovBinWord k i.1
    let wj := ovBinWord k j.1
    let γ : List OVAlpha :=
      wvec ++ [.hash] ++ wi ++ [.hash, .hash] ++ wi ++ [.hash, .hash, .hash] ++
        wj ++ [.hash, .hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash, .hash]
    refine ⟨ovAHat i, ovBHat j, (by intro h; cases h),
      ovCoreDFA_aHat_intertwined_bHat A B hA hB i j, γ, by simp [γ], ?_⟩
    rw [PDFA.evalFrom_prod_eq_some]
    rcases evalFrom_vecA_of_orth A B hA hB i j horth with ⟨hvA, hvB⟩
    have hlt_i := lt_two_pow_ovK_left (n₂ := B.length) i.2
    have hlt_j := lt_two_pow_ovK_right (n₁ := A.length) j.2
    have hwi_nh : ∀ s (hs : s < wi.length), (wi[s]'hs).isHash = false := fun s hs => by
      have hmem : (wi[s]'hs).isHash ∈ wi.map OVAlpha.isHash :=
        List.mem_map.mpr ⟨wi[s]'hs, List.getElem_mem hs, rfl⟩
      rw [ovBinWord_noHash] at hmem
      exact List.eq_of_mem_replicate hmem
    have hwj_nh : ∀ s (hs : s < wj.length), (wj[s]'hs).isHash = false := fun s hs => by
      have hmem : (wj[s]'hs).isHash ∈ wj.map OVAlpha.isHash :=
        List.mem_map.mpr ⟨wj[s]'hs, List.getElem_mem hs, rfl⟩
      rw [ovBinWord_noHash] at hmem
      exact List.eq_of_mem_replicate hmem
    constructor
    · have htail_w : (ovCoreDFA A B hA hB).evalFrom (.tailA i ⟨0, by omega⟩)
          ([.hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash] ++ wj ++
            [.hash, .hash, .hash, .hash, .hash]) = some (ovAHat i) := by
        apply evalFrom_tailA_of_mask
        · simp [wj, ovBinWord_length]; omega
        · intro s hs
          simp only [List.length_append, List.length_cons, List.length_nil, wj,
            ovBinWord_length] at hs
          rw [tailAIsHash_eq_decide]
          simp only [Nat.zero_add]
          by_cases h1 : s < 3
          · have : ([.hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash] ++ wj ++
                [.hash, .hash, .hash, .hash, .hash])[s]'(by simp [wj, ovBinWord_length]; omega) =
                ([.hash, .hash, .hash] : List OVAlpha)[s]'(by simp; omega) := by
              simp only [List.append_assoc]
              rw [List.getElem_append_left (by simp; omega)]
            rw [this]; rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;>
              simp
          · by_cases h2 : s < 3 + k
            · have : ([.hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash] ++ wj ++
                  [.hash, .hash, .hash, .hash, .hash])[s]'(by simp [wj, ovBinWord_length]; omega) =
                  wj[s - 3]'(by simp [wj, ovBinWord_length]; omega) := by
                simp only [List.append_assoc]
                rw [List.getElem_append_right (by simp; omega)]
                rw [List.getElem_append_left (by simp [wj, ovBinWord_length]; omega)]
                simp
              rw [this, hwj_nh]; simp; omega
            · by_cases h3 : s < 7 + k
              · have : ([.hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash] ++ wj ++
                    [.hash, .hash, .hash, .hash, .hash])[s]'(by
                      simp [wj, ovBinWord_length]; omega) =
                    ([.hash, .hash, .hash, .hash] : List OVAlpha)[s - (3 + k)]'(by
                      simp; omega) := by
                  simp only [List.append_assoc]
                  rw [List.getElem_append_right (by simp; omega)]
                  rw [List.getElem_append_right (by simp [wj, ovBinWord_length]; omega)]
                  rw [List.getElem_append_left (by simp [wj, ovBinWord_length]; omega)]
                  congr 1; simp [wj, ovBinWord_length]; omega
                rw [this]
                rcases (show s - (3 + k) = 0 ∨ s - (3 + k) = 1 ∨ s - (3 + k) = 2 ∨
                    s - (3 + k) = 3 by omega) with hq | hq | hq | hq <;>
                  simp [hq] <;> omega
              · by_cases h4 : s < 7 + 2 * k
                · have : ([.hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash] ++ wj ++
                      [.hash, .hash, .hash, .hash, .hash])[s]'(by
                        simp [wj, ovBinWord_length]; omega) =
                      wj[s - (7 + k)]'(by simp [wj, ovBinWord_length]; omega) := by
                    simp only [List.append_assoc]
                    rw [List.getElem_append_right (by simp; omega)]
                    rw [List.getElem_append_right (by simp [wj, ovBinWord_length]; omega)]
                    rw [List.getElem_append_right (by simp [wj, ovBinWord_length]; omega)]
                    rw [List.getElem_append_left (by simp [wj, ovBinWord_length]; omega)]
                    congr 1; simp [wj, ovBinWord_length]; omega
                  rw [this, hwj_nh]; simp; omega
                · have : ([.hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash] ++ wj ++
                      [.hash, .hash, .hash, .hash, .hash])[s]'(by
                        simp [wj, ovBinWord_length]; omega) =
                      ([.hash, .hash, .hash, .hash, .hash] : List OVAlpha)[s - (7 + 2 * k)]'(by
                        simp; omega) := by
                    simp only [List.append_assoc]
                    rw [List.getElem_append_right (by simp; omega)]
                    rw [List.getElem_append_right (by simp [wj, ovBinWord_length]; omega)]
                    rw [List.getElem_append_right (by simp [wj, ovBinWord_length]; omega)]
                    rw [List.getElem_append_right (by simp [wj, ovBinWord_length]; omega)]
                    congr 1; simp [wj, ovBinWord_length]; omega
                  rw [this]
                  rcases (show s - (7 + 2 * k) = 0 ∨ s - (7 + 2 * k) = 1 ∨
                      s - (7 + 2 * k) = 2 ∨ s - (7 + 2 * k) = 3 ∨
                      s - (7 + 2 * k) = 4 by omega) with hq | hq | hq | hq | hq <;>
                    simp [hq] <;> omega
      have hsplitA : γ = (wvec ++ [.hash] ++ wi ++ [.hash, .hash] ++ wi) ++
          ([.hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash] ++ wj ++
            [.hash, .hash, .hash, .hash, .hash]) := by simp [γ, List.append_assoc]
      rw [hsplitA, PDFA.evalFrom_append, PDFA.evalFrom_append, PDFA.evalFrom_append,
        PDFA.evalFrom_append, PDFA.evalFrom_append, hvA, Option.bind_some]
      have hs1 : (ovCoreDFA A B hA hB).evalFrom (.vecA i ⟨OV.dim (A, B), Nat.lt_succ_self _⟩)
          [.hash] = some (.revA k i.1 le_rfl i.2 hlt_i) := by
        simp [PDFA.evalFrom_cons, k]
      rw [hs1, Option.bind_some, evalFrom_revA A B hA hB k i.1 le_rfl i.2 hlt_i, Option.bind_some]
      have hs2 : (ovCoreDFA A B hA hB).evalFrom (ovHA hA) [.hash, .hash] =
          some (.fwdA 0 0 hk (by simpa using hA)) := rfl
      rw [hs2, Option.bind_some]
      have hs3 := evalFrom_fwdA_to_tail A B hA hB i (ovK A.length B.length) le_rfl hk
      dsimp only at hs3
      simp only [Nat.sub_self, Nat.div_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_i] at hs3
      rw [hs3, Option.bind_some]
      exact htail_w
    · have hmid_w : (ovCoreDFA A B hA hB).evalFrom (.midB j ⟨0, by omega⟩)
          (wi ++ [.hash, .hash] ++ wi ++ [.hash, .hash, .hash]) =
          some (.revB k j.1 le_rfl j.2 hlt_j) := by
        apply evalFrom_midB_of_mask
        · simp [wi, ovBinWord_length]; omega
        · intro s hs
          simp only [List.length_append, List.length_cons, List.length_nil, wi,
            ovBinWord_length] at hs
          rw [midBIsHash_eq_decide]
          simp only [Nat.zero_add]
          by_cases h1 : s < k
          · have : (wi ++ [.hash, .hash] ++ wi ++ [.hash, .hash, .hash])[s]'(by
                simp [wi, ovBinWord_length]; omega) =
                wi[s]'(by simp [wi, ovBinWord_length]; omega) := by
              simp only [List.append_assoc]
              rw [List.getElem_append_left (by simp [wi, ovBinWord_length]; omega)]
            rw [this, hwi_nh]; simp; omega
          · by_cases h2 : s < k + 2
            · have : (wi ++ [.hash, .hash] ++ wi ++ [.hash, .hash, .hash])[s]'(by
                  simp [wi, ovBinWord_length]; omega) =
                  ([.hash, .hash] : List OVAlpha)[s - k]'(by simp; omega) := by
                simp only [List.append_assoc]
                rw [List.getElem_append_right (by simp [wi, ovBinWord_length]; omega)]
                rw [List.getElem_append_left (by simp [wi, ovBinWord_length]; omega)]
                congr 1; simp [wi, ovBinWord_length]
              rw [this]
              rcases (show s - k = 0 ∨ s - k = 1 by omega) with hq | hq <;>
                simp [hq] <;> omega
            · by_cases h3 : s < 2 * k + 2
              · have : (wi ++ [.hash, .hash] ++ wi ++ [.hash, .hash, .hash])[s]'(by
                    simp [wi, ovBinWord_length]; omega) =
                    wi[s - (k + 2)]'(by simp [wi, ovBinWord_length]; omega) := by
                  simp only [List.append_assoc]
                  rw [List.getElem_append_right (by simp [wi, ovBinWord_length]; omega)]
                  rw [List.getElem_append_right (by simp [wi, ovBinWord_length]; omega)]
                  rw [List.getElem_append_left (by simp [wi, ovBinWord_length]; omega)]
                  congr 1; simp [wi, ovBinWord_length]; omega
                rw [this, hwi_nh]; simp; omega
              · have : (wi ++ [.hash, .hash] ++ wi ++ [.hash, .hash, .hash])[s]'(by
                    simp [wi, ovBinWord_length]; omega) =
                    ([.hash, .hash, .hash] : List OVAlpha)[s - (2 * k + 2)]'(by simp; omega) := by
                  simp only [List.append_assoc]
                  rw [List.getElem_append_right (by simp [wi, ovBinWord_length]; omega)]
                  rw [List.getElem_append_right (by simp [wi, ovBinWord_length]; omega)]
                  rw [List.getElem_append_right (by simp [wi, ovBinWord_length]; omega)]
                  congr 1; simp [wi, ovBinWord_length]; omega
                rw [this]
                rcases (show s - (2 * k + 2) = 0 ∨ s - (2 * k + 2) = 1 ∨
                    s - (2 * k + 2) = 2 by omega) with hq | hq | hq <;>
                  simp [hq] <;> omega
      have hsplitB : γ = wvec ++ [.hash] ++ (wi ++ [.hash, .hash] ++ wi ++ [.hash, .hash, .hash]) ++
          wj ++ [.hash, .hash, .hash, .hash] ++ wj ++ [.hash, .hash, .hash, .hash, .hash] := by
        simp [γ, List.append_assoc]
      rw [hsplitB, PDFA.evalFrom_append, PDFA.evalFrom_append, PDFA.evalFrom_append,
        PDFA.evalFrom_append, PDFA.evalFrom_append, PDFA.evalFrom_append, hvB, Option.bind_some]
      have hs1 : (ovCoreDFA A B hA hB).evalFrom (.vecB j ⟨OV.dim (A, B), Nat.lt_succ_self _⟩)
          [.hash] = some (.midB j ⟨0, by omega⟩) := by
        simp [PDFA.evalFrom_cons]
      rw [hs1, Option.bind_some, hmid_w, Option.bind_some,
        evalFrom_revB A B hA hB k j.1 le_rfl j.2 hlt_j, Option.bind_some]
      have hs2 : (ovCoreDFA A B hA hB).evalFrom (ovHB hB) [.hash, .hash, .hash, .hash] =
          some (.fwdB 0 0 hk (by simpa using hB)) := rfl
      rw [hs2, Option.bind_some]
      have hs3 := evalFrom_fwdB_to_sepB5 A B hA hB j (ovK A.length B.length) le_rfl hk
      dsimp only at hs3
      simp only [Nat.sub_self, Nat.div_eq_of_lt hlt_j, Nat.mod_eq_of_lt hlt_j] at hs3
      rw [hs3, Option.bind_some]
      simpa using evalFrom_sepB5 A B hA hB j ⟨0, by omega⟩
  · rintro ⟨u, v, huv, _, γ, hγ, hcyc⟩
    by_cases hd : OV.dim (A, B) = 0
    · refine ⟨A[0]'hA, List.getElem_mem hA, B[0]'hB, List.getElem_mem hB, fun r => ?_⟩
      left
      have hlen : (A[0]'hA).length ≤ OV.dim (A, B) :=
        le_listMax (List.mem_append_left _ (List.getElem_mem hA))
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    · have hd_pos : 1 ≤ OV.dim (A, B) := by omega
      rw [PDFA.evalFrom_prod_eq_some] at hcyc
      rcases hcyc with ⟨hcu, hcv⟩
      have hcore_u := ovInCore_of_cycle A B hA hB hγ hcu
      have hcore_v := ovInCore_of_cycle A B hA hB hγ hcv
      let P := ovCyclePeriod (OV.dim (A, B)) (ovK A.length B.length)
      let w := wordPow γ P
      have hP_pos : 0 < P := by unfold P ovCyclePeriod; omega
      have hγ_pos : 1 ≤ γ.length := by
        cases γ with | nil => exact absurd rfl hγ | cons _ _ => simp
      have hw_len : P ≤ w.length := by
        rw [wordPow_length]
        exact le_mul_of_one_le_right (Nat.zero_le P) hγ_pos
      have hwu : (ovCoreDFA A B hA hB).evalFrom u w = some u :=
        evalFrom_wordPow_cycle (ovCoreDFA A B hA hB) hcu P
      have hwv : (ovCoreDFA A B hA hB).evalFrom v w = some v :=
        evalFrom_wordPow_cycle (ovCoreDFA A B hA hB) hcv P
      rcases ovCoreEvalFrom_cycle A B hA hB hcore_u hwu with ⟨_, _, _, hmask_u⟩
      rcases ovCoreEvalFrom_cycle A B hA hB hcore_v hwv with ⟨_, _, _, hmask_v⟩
      have hpos_eq : ovCyclePos u = ovCyclePos v := by
        let t₀ := (OV.dim (A, B) + 4 * ovK A.length B.length + 10 + P - ovCyclePos u) % P
        let p' := (ovCyclePos v + t₀) % P
        have hp'_lt : p' < P := Nat.mod_lt _ hP_pos
        have hpu_lt : ovCyclePos u < P := ovCyclePos_lt u
        have hpv_lt : ovCyclePos v < P := ovCyclePos_lt v
        have h5 : ∀ r < 5, ovCorePosIsHash (OV.dim (A, B)) (ovK A.length B.length)
            ((p' + r) % P) = true := by
          intro r hr
          let t := (t₀ + r) % P
          have ht_lt : t < w.length := lt_of_lt_of_le (Nat.mod_lt _ hP_pos) hw_len
          have hmv := hmask_v t ht_lt
          have hmu := hmask_u t ht_lt
          have hmod_v : (ovCyclePos v + t) % P = (p' + r) % P := by
            simp only [t, p', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
          have hmod_u : (ovCyclePos u + t) % P =
              (OV.dim (A, B) + 4 * ovK A.length B.length + 10 + r) % P := by
            have h1 : (ovCyclePos u + t) % P =
                (ovCyclePos u + (OV.dim (A, B) + 4 * ovK A.length B.length + 10 + P -
                  ovCyclePos u) + r) % P := by
              simp only [t, t₀, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
            rw [h1]
            have hcancel : ovCyclePos u +
                (OV.dim (A, B) + 4 * ovK A.length B.length + 10 + P - ovCyclePos u) =
                OV.dim (A, B) + 4 * ovK A.length B.length + 10 + P := by omega
            rw [hcancel, Nat.add_right_comm, Nat.add_mod_right]
          rw [← hmod_v, ← hmv, hmu, hmod_u]
          have hltP : OV.dim (A, B) + 4 * ovK A.length B.length + 10 + r < P := by
            unfold P ovCyclePeriod; omega
          rw [Nat.mod_eq_of_lt hltP]
          unfold ovCorePosIsHash; simp only [decide_eq_true_eq]; omega
        have hp'_eq := unique_five_hash_run hd_pos hk hp'_lt h5
        have hpu_t0 : (ovCyclePos u + t₀) % P = OV.dim (A, B) + 4 * ovK A.length B.length + 10 := by
          simp only [t₀]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hcancel : ovCyclePos u +
              (OV.dim (A, B) + 4 * ovK A.length B.length + 10 + P - ovCyclePos u) =
              OV.dim (A, B) + 4 * ovK A.length B.length + 10 + P := by omega
          rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold P ovCyclePeriod; omega)]
        have hmod_eq : (ovCyclePos u + t₀) % P = (ovCyclePos v + t₀) % P := hpu_t0.trans hp'_eq.symm
        have ht0_lt : t₀ < P := Nat.mod_lt _ hP_pos
        have hdiv_mod : ∀ a, a < P → (a + t₀) % P =
            if a + t₀ < P then a + t₀ else a + t₀ - P := fun a ha => by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hdiv_mod (ovCyclePos u) hpu_lt, hdiv_mod (ovCyclePos v) hpv_lt] at hmod_eq
        split_ifs at hmod_eq <;> omega
      let sh := (P - ovCyclePos u) % P
      have hsh_le : sh ≤ w.length := le_trans (le_of_lt (Nat.mod_lt _ hP_pos)) hw_len
      have hsplit : w = w.take sh ++ w.drop sh := (List.take_append_drop sh w).symm
      rw [hsplit, PDFA.evalFrom_append, Option.bind_eq_some_iff] at hwu hwv
      rcases hwu with ⟨u₁, hu₁_pre, hu₁_post⟩
      rcases hwv with ⟨v₁, hv₁_pre, hv₁_post⟩
      have huv₁ : u₁ ≠ v₁ := fun heq => huv (Option.some.inj (by rw [← hu₁_post, heq, hv₁_post]))
      let γ₁ := w.drop sh ++ w.take sh
      have hγ₁_len : P ≤ γ₁.length := by
        have : γ₁.length = w.length := by
          simp only [γ₁, List.length_append, List.length_drop, List.length_take]
          omega
        omega
      have hcu₁ : (ovCoreDFA A B hA hB).evalFrom u₁ γ₁ = some u₁ := by
        rw [PDFA.evalFrom_append, hu₁_post, Option.bind_some]; exact hu₁_pre
      have hcv₁ : (ovCoreDFA A B hA hB).evalFrom v₁ γ₁ = some v₁ := by
        rw [PDFA.evalFrom_append, hv₁_post, Option.bind_some]; exact hv₁_pre
      rcases ovCoreEvalFrom_cycle A B hA hB hcore_u hu₁_pre with ⟨hcore_u₁, _, hpos_u₁, _⟩
      rcases ovCoreEvalFrom_cycle A B hA hB hcore_v hv₁_pre with ⟨hcore_v₁, _, hpos_v₁, _⟩
      have hpos_zero : (ovCyclePos u + sh) % P = 0 := by
        have hpu_lt : ovCyclePos u < P := ovCyclePos_lt u
        simp only [sh]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (le_of_lt hpu_lt),
          Nat.mod_self]
      have htake_len : (w.take sh).length = sh := by simp [hsh_le]
      rw [htake_len, hpos_zero] at hpos_u₁
      rw [htake_len, ← hpos_eq, hpos_zero] at hpos_v₁
      have hcross : ∀ (i : Fin A.length) (j : Fin B.length),
          (ovCoreDFA A B hA hB).evalFrom (ovAHat i) γ₁ = some (ovAHat i) →
          (ovCoreDFA A B hA hB).evalFrom (ovBHat j) γ₁ = some (ovBHat j) →
          (A, B) ∈ OV := by
        intro i j hAi hBj
        have hd_le : OV.dim (A, B) ≤ γ₁.length :=
          le_trans (by unfold P ovCyclePeriod; omega) hγ₁_len
        have hsp : γ₁ = γ₁.take (OV.dim (A, B)) ++ γ₁.drop (OV.dim (A, B)) :=
          (List.take_append_drop _ _).symm
        rw [hsp, PDFA.evalFrom_append, Option.bind_eq_some_iff] at hAi hBj
        rcases hAi with ⟨qA, hqA, _⟩
        rcases hBj with ⟨qB, hqB, _⟩
        have hbitA := evalFrom_vecA_orth_bits A B hA hB i 0 (OV.dim (A, B)) (by omega)
          (γ₁.take (OV.dim (A, B))) (by simp [hd_le]) qA hqA
        have hbitB := evalFrom_vecB_orth_bits A B hA hB j 0 (OV.dim (A, B)) (by omega)
          (γ₁.take (OV.dim (A, B))) (by simp [hd_le]) qB hqB
        refine ⟨A[i.1]'i.2, List.getElem_mem i.2, B[j.1]'j.2, List.getElem_mem j.2, fun r => ?_⟩
        by_cases hr : r < OV.dim (A, B)
        · cases ha_r : (A[i.1]'i.2).getD r false
          · exact Or.inl rfl
          · cases hb_r : (B[j.1]'j.2).getD r false
            · exact Or.inr rfl
            · exfalso
              have h0 := hbitA r hr (by simpa using ha_r)
              have h1 := hbitB r hr (by simpa using hb_r)
              rw [h0] at h1; cases h1
        · left
          have hlen_a : (A[i.1]'i.2).length ≤ OV.dim (A, B) :=
            le_listMax (List.mem_append_left _ (List.getElem_mem i.2))
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
      rcases ovCore_pos_zero_cases A B hcore_u₁ hpos_u₁ with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
        rcases ovCore_pos_zero_cases A B hcore_v₁ hpos_v₁ with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
      · exfalso
        let mA := OV.dim (A, B) + ovK A.length B.length + 1
        have hmA : mA ≤ γ₁.length := le_trans (by unfold P ovCyclePeriod mA; omega) hγ₁_len
        have hsp : γ₁ = γ₁.take mA ++ γ₁.drop mA := (List.take_append_drop _ _).symm
        rw [hsp, PDFA.evalFrom_append, Option.bind_eq_some_iff] at hcu₁ hcv₁
        rcases hcu₁ with ⟨q₁, hq₁, hpost₁⟩
        rcases hcv₁ with ⟨q₂, hq₂, hpost₂⟩
        rcases ovCoreEvalFrom_cycle A B hA hB rfl hq₁ with ⟨hc₁, hs₁, hp₁, _⟩
        rcases ovCoreEvalFrom_cycle A B hA hB rfl hq₂ with ⟨hc₂, hs₂, hp₂, _⟩
        have hlen_t : (γ₁.take mA).length = mA := by simp [hmA]
        simp only [hlen_t, ovAHat_eq_vecA, ovCyclePos, Nat.zero_add] at hp₁ hp₂
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod mA; omega)] at hp₁ hp₂
        have hq₁_eq := ovCore_sideA_bottleneck A B hA hc₁ hs₁ hp₁
        have hq₂_eq := ovCore_sideA_bottleneck A B hA hc₂ hs₂ hp₂
        subst hq₁_eq; subst hq₂_eq
        exact huv₁ (Option.some.inj (hpost₁.symm.trans hpost₂))
      · exact hcross i₁ j₂ hcu₁ hcv₁
      · exact hcross i₂ j₁ hcv₁ hcu₁
      · exfalso
        let mB := OV.dim (A, B) + 3 * ovK A.length B.length + 6
        have hmB : mB ≤ γ₁.length := le_trans (by unfold P ovCyclePeriod mB; omega) hγ₁_len
        have hsp : γ₁ = γ₁.take mB ++ γ₁.drop mB := (List.take_append_drop _ _).symm
        rw [hsp, PDFA.evalFrom_append, Option.bind_eq_some_iff] at hcu₁ hcv₁
        rcases hcu₁ with ⟨q₁, hq₁, hpost₁⟩
        rcases hcv₁ with ⟨q₂, hq₂, hpost₂⟩
        rcases ovCoreEvalFrom_cycle A B hA hB rfl hq₁ with ⟨hc₁, hs₁, hp₁, _⟩
        rcases ovCoreEvalFrom_cycle A B hA hB rfl hq₂ with ⟨hc₂, hs₂, hp₂, _⟩
        have hlen_t : (γ₁.take mB).length = mB := by simp [hmB]
        simp only [hlen_t, ovBHat_eq_vecB, ovCyclePos, Nat.zero_add] at hp₁ hp₂
        rw [Nat.mod_eq_of_lt (by unfold ovCyclePeriod mB; omega)] at hp₁ hp₂
        have hq₁_eq := ovCore_sideB_bottleneck A B hB hc₁ hs₁ hp₁
        have hq₂_eq := ovCore_sideB_bottleneck A B hB hc₂ hs₂ hp₂
        subst hq₁_eq; subst hq₂_eq
        exact huv₁ (Option.some.inj (hpost₁.symm.trans hpost₂))

end CycleEquiv

/-! ### Edge count bounds `m = Θ(N (d + log N))` (`main.tex:587`) -/

private def ovStateUpperCode {n₁ n₂ d k : ℕ} (s : OVState n₁ n₂ d k) :
    Fin 5 ⊕ (Fin n₁ × Fin (d + 5 * k + 18)) ⊕ (Fin n₂ × Fin (d + 5 * k + 15)) :=
  match s with
  | .start => Sum.inl ⟨0, by omega⟩
  | .sepA2 => Sum.inl ⟨1, by omega⟩
  | .sepB4 t => Sum.inl ⟨2 + t.1, by omega⟩
  | .entA len val hlen hval =>
    have hv : val < n₁ := lt_of_le_of_lt (Nat.le_mul_of_pos_right val (Nat.two_pow_pos _)) hval
    Sum.inr (Sum.inl (⟨val, hv⟩, ⟨len, by omega⟩))
  | .entALeaf i => Sum.inr (Sum.inl (i, ⟨k, by omega⟩))
  | .entAP i => Sum.inr (Sum.inl (i, ⟨k + 1, by omega⟩))
  | .entAQ i => Sum.inr (Sum.inl (i, ⟨k + 2, by omega⟩))
  | .entAZ i => Sum.inr (Sum.inl (i, ⟨k + 3, by omega⟩))
  | .vecA i r => Sum.inr (Sum.inl (i, ⟨k + 4 + r.1, by omega⟩))
  | .revA h val hh hv1 _ => Sum.inr (Sum.inl (⟨val, hv1⟩, ⟨d + k + 5 + h, by omega⟩))
  | .fwdA len val hlen hval =>
    have hv : val < n₁ := lt_of_le_of_lt (Nat.le_mul_of_pos_right val (Nat.two_pow_pos _)) hval
    Sum.inr (Sum.inl (⟨val, hv⟩, ⟨d + 2 * k + 6 + len, by omega⟩))
  | .tailA i t => Sum.inr (Sum.inl (i, ⟨d + 3 * k + 6 + t.1, by omega⟩))
  | .entB len val hlen hval =>
    have hv : val < n₂ := lt_of_le_of_lt (Nat.le_mul_of_pos_right val (Nat.two_pow_pos _)) hval
    Sum.inr (Sum.inr (⟨val, hv⟩, ⟨len, by omega⟩))
  | .entBLeaf j => Sum.inr (Sum.inr (j, ⟨k, by omega⟩))
  | .entBP j => Sum.inr (Sum.inr (j, ⟨k + 1, by omega⟩))
  | .entBZ j => Sum.inr (Sum.inr (j, ⟨k + 2, by omega⟩))
  | .vecB j r => Sum.inr (Sum.inr (j, ⟨k + 3 + r.1, by omega⟩))
  | .midB j t => Sum.inr (Sum.inr (j, ⟨d + k + 4 + t.1, by omega⟩))
  | .revB h val hh hv1 _ => Sum.inr (Sum.inr (⟨val, hv1⟩, ⟨d + 3 * k + 9 + h, by omega⟩))
  | .fwdB len val hlen hval =>
    have hv : val < n₂ := lt_of_le_of_lt (Nat.le_mul_of_pos_right val (Nat.two_pow_pos _)) hval
    Sum.inr (Sum.inr (⟨val, hv⟩, ⟨d + 4 * k + 10 + len, by omega⟩))
  | .sepB5 j t => Sum.inr (Sum.inr (j, ⟨d + 5 * k + 10 + t.1, by omega⟩))

private theorem ovStateUpperCode_injective {n₁ n₂ d k : ℕ} :
    Function.Injective (ovStateUpperCode (n₁ := n₁) (n₂ := n₂) (d := d) (k := k)) := by
  intro s₁ s₂ h
  refine OVState.toNat_injective ?_
  cases s₁ <;> cases s₂ <;> simp only [ovStateUpperCode, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, Fin.ext_iff, reduceCtorEq] at h
  all_goals
    simp only [OVState.toNat_start, OVState.toNat_entA, OVState.toNat_entALeaf, OVState.toNat_entAP,
      OVState.toNat_entAQ, OVState.toNat_entAZ, OVState.toNat_entB, OVState.toNat_entBLeaf,
      OVState.toNat_entBP, OVState.toNat_entBZ, OVState.toNat_vecA, OVState.toNat_revA,
      OVState.toNat_sepA2, OVState.toNat_fwdA, OVState.toNat_tailA, OVState.toNat_vecB,
      OVState.toNat_midB, OVState.toNat_revB, OVState.toNat_sepB4, OVState.toNat_fwdB,
      OVState.toNat_sepB5]
  all_goals
    first
    | omega
    | (rcases h with ⟨h1, h2⟩; first | omega | (rw [h1]; omega))

section EdgeBounds

variable (A B : List (List Bool)) (hA : 0 < A.length) (hB : 0 < B.length)

private theorem ovCoreStep_not_both_hash_and_zero
    (s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)) :
    ¬ (((ovCoreDFA A B hA hB).step s .hash).isSome ∧
        ((ovCoreDFA A B hA hB).step s .zero).isSome) := by
  rintro ⟨hh, hz⟩
  cases s with
  | start | entA _ _ _ _ | entALeaf _ | entAP _ | entAQ _ | entAZ _ =>
    simp at hh hz
  | entB _ _ _ _ | entBLeaf _ | entBP _ | entBZ _ =>
    simp at hh hz
  | sepA2 | fwdA _ _ _ _ | sepB4 _ | fwdB _ _ _ _ | sepB5 _ _ =>
    simp at hh hz
  | vecA i r =>
    simp only [ovCoreDFA_step, ovCoreStep_vecA] at hh hz
    by_cases hr : r.1 < OV.dim (A, B) <;> simp [hr] at hh hz
  | vecB j r =>
    simp only [ovCoreDFA_step, ovCoreStep_vecB] at hh hz
    by_cases hr : r.1 < OV.dim (A, B) <;> simp [hr] at hh hz
  | revA h val hh' hv1 hv2 | revB h val hh' hv1 hv2 =>
    cases h with
    | zero => simp at hz
    | succ h' =>
      simp only [ovCoreDFA_step, ovCoreStep_revA_succ, ovCoreStep_revB_succ] at hh
      have hne : OVAlpha.hash ≠ ovBit (Nat.testBit val h') := by
        cases Nat.testBit val h' <;> decide
      simp [hne] at hh
  | tailA i t =>
    simp only [ovCoreDFA_step, ovCoreStep_tailA] at hh hz
    cases hth : tailAIsHash (ovK A.length B.length) t.1 <;> rw [hth] at hh hz <;> simp at hh hz
  | midB j t =>
    simp only [ovCoreDFA_step, ovCoreStep_midB] at hh hz
    cases hth : midBIsHash (ovK A.length B.length) t.1 <;> rw [hth] at hh hz <;> simp at hh hz

/-- Upper bound `m ≤ 2 ((n₁ + n₂) (d + 5 k + 18) + 5)` on the edges of `ovCoreDFA`. -/
theorem ovCoreDFA_numEdges_le [Fintype (OVState A.length B.length (OV.dim (A, B))
    (ovK A.length B.length))] :
    (ovCoreDFA A B hA hB).numEdges ≤
      2 * ((A.length + B.length) * (OV.dim (A, B) + 5 * ovK A.length B.length + 18) + 5) := by
  classical
  let E := {p : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length) × OVAlpha //
    ((ovCoreDFA A B hA hB).step p.1 p.2).isSome}
  have hcardE : (ovCoreDFA A B hA hB).numEdges = Fintype.card E := by
    rw [PDFA.numEdges_eq_ncard, Set.ncard_eq_toFinset_card']
    simpa [E] using (Fintype.card_subtype _).symm
  let f : E → OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length) × Bool :=
    fun e => (e.1.1, match e.1.2 with | .one => true | _ => false)
  have hf : Function.Injective f := by
    rintro ⟨⟨s₁, c₁⟩, h₁⟩ ⟨⟨s₂, c₂⟩, h₂⟩ heq
    simp only [f, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hc⟩
    cases c₁ <;> cases c₂ <;> simp at hc
    · rfl
    · exact absurd ⟨h₁, h₂⟩ (ovCoreStep_not_both_hash_and_zero A B hA hB s₁)
    · exact absurd ⟨h₂, h₁⟩ (ovCoreStep_not_both_hash_and_zero A B hA hB s₁)
    · rfl
    · rfl
  have h1 : Fintype.card E ≤ Fintype.card (OVState A.length B.length (OV.dim (A, B))
      (ovK A.length B.length)) * 2 := by
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hf
  have h2 : Fintype.card (OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)) ≤
      5 + A.length * (OV.dim (A, B) + 5 * ovK A.length B.length + 18) +
        B.length * (OV.dim (A, B) + 5 * ovK A.length B.length + 15) := by
    have hle := Fintype.card_le_of_injective
      (ovStateUpperCode (n₁ := A.length) (n₂ := B.length) (d := OV.dim (A, B))
        (k := ovK A.length B.length))
      ovStateUpperCode_injective
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hle
    omega
  rw [hcardE]
  have h3 : B.length * (OV.dim (A, B) + 5 * ovK A.length B.length + 15) ≤
      B.length * (OV.dim (A, B) + 5 * ovK A.length B.length + 18) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- Lower bound `(n₁ + n₂) (d + 2 k + 11) ≤ m` on the edges of `ovCoreDFA`. -/
theorem ovCoreDFA_numEdges_ge [Fintype (OVState A.length B.length (OV.dim (A, B))
    (ovK A.length B.length))] :
    (A.length + B.length) * (OV.dim (A, B) + 2 * ovK A.length B.length + 11) ≤
      (ovCoreDFA A B hA hB).numEdges := by
  classical
  let d := OV.dim (A, B)
  let k := ovK A.length B.length
  let E := {p : OVState A.length B.length d k × OVAlpha //
    ((ovCoreDFA A B hA hB).step p.1 p.2).isSome}
  have hcardE : (ovCoreDFA A B hA hB).numEdges = Fintype.card E := by
    rw [PDFA.numEdges_eq_ncard, Set.ncard_eq_toFinset_card']
    simpa [E] using (Fintype.card_subtype _).symm
  let g : (Fin A.length × Fin (d + 2 * k + 11)) ⊕ (Fin B.length × Fin (d + 2 * k + 11)) → E
    | Sum.inl (i, x) =>
      if hx : x.1 < d then
        ⟨(.vecA i ⟨x.1, by omega⟩, .zero), by simp [hx, d]⟩
      else if hx' : x.1 = d then
        ⟨(.vecA i ⟨d, Nat.lt_succ_self d⟩, .hash), by simp [d]⟩
      else
        let t : Fin (2 * k + 12) := ⟨x.1 - (d + 1), by omega⟩
        ⟨(.tailA i t, if tailAIsHash k t.1 then .hash else .zero), by
          simp only [ovCoreDFA_step, ovCoreStep_tailA]
          cases hth : tailAIsHash k t.1 <;> simp <;> split_ifs <;> rfl⟩
    | Sum.inr (j, x) =>
      if hx : x.1 < d then
        ⟨(.vecB j ⟨x.1, by omega⟩, .one), by simp [hx, d]⟩
      else if hx' : x.1 = d then
        ⟨(.vecB j ⟨d, Nat.lt_succ_self d⟩, .hash), by simp [d]⟩
      else if hx'' : x.1 < d + 2 * k + 6 then
        let t : Fin (2 * k + 5) := ⟨x.1 - (d + 1), by omega⟩
        ⟨(.midB j t, if midBIsHash k t.1 then .hash else .zero), by
          simp only [ovCoreDFA_step, ovCoreStep_midB]
          cases hth : midBIsHash k t.1 <;> simp <;> split_ifs <;> rfl⟩
      else
        let t : Fin 5 := ⟨x.1 - (d + 2 * k + 6), by omega⟩
        ⟨(.sepB5 j t, .hash), by
          simp only [ovCoreDFA_step, ovCoreStep_sepB5]; split_ifs <;> rfl⟩
  have hg : Function.Injective g := by
    intro a b heq
    have hst : (g a).1.1 = (g b).1.1 := congrArg (fun e : E => e.1.1) heq
    cases a with
    | inl p₁ =>
      rcases p₁ with ⟨i₁, x₁⟩
      cases b with
      | inl p₂ =>
        rcases p₂ with ⟨i₂, x₂⟩
        simp only [g, apply_dite Subtype.val, apply_dite Prod.fst] at hst
        split_ifs at hst <;> simp only [OVState.vecA.injEq, OVState.tailA.injEq,
          Fin.ext_iff] at hst
        · rcases hst with ⟨hi, hx⟩; cases Fin.ext hi; cases Fin.ext hx; rfl
        · omega
        · omega
        · rcases hst with ⟨hi, _⟩; cases Fin.ext hi; cases Fin.ext (by omega : x₁.1 = x₂.1); rfl
        · rcases hst with ⟨hi, hx⟩; cases Fin.ext hi; cases Fin.ext (by omega : x₁.1 = x₂.1); rfl
      | inr p₂ =>
        rcases p₂ with ⟨j₂, x₂⟩
        simp only [g, apply_dite Subtype.val, apply_dite Prod.fst] at hst
        split_ifs at hst
    | inr p₁ =>
      rcases p₁ with ⟨j₁, x₁⟩
      cases b with
      | inl p₂ =>
        rcases p₂ with ⟨i₂, x₂⟩
        simp only [g, apply_dite Subtype.val, apply_dite Prod.fst] at hst
        split_ifs at hst
      | inr p₂ =>
        rcases p₂ with ⟨j₂, x₂⟩
        simp only [g, apply_dite Subtype.val, apply_dite Prod.fst] at hst
        split_ifs at hst <;> simp only [OVState.vecB.injEq, OVState.midB.injEq,
          OVState.sepB5.injEq, Fin.ext_iff] at hst
        · rcases hst with ⟨hj, hx⟩; cases Fin.ext hj; cases Fin.ext hx; rfl
        · omega
        · omega
        · rcases hst with ⟨hj, _⟩; cases Fin.ext hj; cases Fin.ext (by omega : x₁.1 = x₂.1); rfl
        · rcases hst with ⟨hj, hx⟩; cases Fin.ext hj; cases Fin.ext (by omega : x₁.1 = x₂.1); rfl
        · rcases hst with ⟨hj, hx⟩; cases Fin.ext hj; cases Fin.ext (by omega : x₁.1 = x₂.1); rfl
  have hle := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hle
  rw [hcardE]
  nlinarith

end EdgeBounds

/-! ### Unified OV reduction `ovDFA` and Lemma 9 (`lemma: reduction`, `main.tex:577-598`) -/

/-- State type of the unified OV reduction DFA `ovDFA p` for any
`p : List (List Bool) × List (List Bool)`. -/
inductive OVFullState (p : List (List Bool) × List (List Bool)) : Type where
  | core (hA : 0 < p.1.length) (hB : 0 < p.2.length)
      (s : OVState p.1.length p.2.length (OV.dim p) (ovK p.1.length p.2.length)) :
      OVFullState p
  | empty (hempty : ¬ (0 < p.1.length ∧ 0 < p.2.length)) : OVFullState p

instance (p : List (List Bool) × List (List Bool)) : DecidableEq (OVFullState p) := by
  intro a b
  cases a with
  | core hA hB s₁ =>
    cases b with
    | core _ _ s₂ =>
      by_cases h : s₁ = s₂
      · exact isTrue (by subst h; rfl)
      · exact isFalse (fun heq => h (by cases heq; rfl))
    | empty he => exact absurd ⟨hA, hB⟩ he
  | empty he =>
    cases b with
    | core hA hB _ => exact absurd ⟨hA, hB⟩ he
    | empty _ => exact isTrue rfl

instance (p : List (List Bool) × List (List Bool)) : Finite (OVFullState p) := by
  by_cases h : 0 < p.1.length ∧ 0 < p.2.length
  · exact Finite.of_surjective (OVFullState.core h.1 h.2) (fun q => by
      cases q with
      | core _ _ s => exact ⟨s, rfl⟩
      | empty he => exact absurd h he)
  · exact Finite.of_surjective (fun _ : Unit => OVFullState.empty h) (fun q => by
      cases q with
      | core hA hB _ => exact absurd ⟨hA, hB⟩ h
      | empty _ => exact ⟨(), rfl⟩)

/-- The unified 3-letter minimum trimmed partial DFA of Lemma 9 for any OV instance `p`. -/
@[expose]
def ovDFA (p : List (List Bool) × List (List Bool)) : PDFA OVAlpha (OVFullState p) where
  start := if h : 0 < p.1.length ∧ 0 < p.2.length then some (.core h.1 h.2 .start)
           else some (.empty h)
  step
    | .core hA hB s, c => (ovCoreStep p.1 p.2 hA hB s c).map (.core hA hB)
    | .empty _, _ => none
  accept := {q | match q with | .core _ _ s => ovCoreAccept s | .empty _ => True}

@[simp] theorem ovDFA_start (p : List (List Bool) × List (List Bool)) :
    (ovDFA p).start =
      if h : 0 < p.1.length ∧ 0 < p.2.length then some (.core h.1 h.2 .start)
      else some (.empty h) := rfl

@[simp] theorem ovDFA_step_core (p : List (List Bool) × List (List Bool))
    (hA : 0 < p.1.length) (hB : 0 < p.2.length) (s) (c : OVAlpha) :
    (ovDFA p).step (.core hA hB s) c = ((ovCoreDFA p.1 p.2 hA hB).step s c).map (.core hA hB) :=
  rfl

@[simp] theorem ovDFA_step_empty (p : List (List Bool) × List (List Bool)) (he) (c : OVAlpha) :
    (ovDFA p).step (.empty he) c = none := rfl

@[simp] theorem mem_ovDFA_accept_core (p : List (List Bool) × List (List Bool))
    (hA : 0 < p.1.length) (hB : 0 < p.2.length) (s) :
    OVFullState.core hA hB s ∈ (ovDFA p).accept ↔ s ∈ (ovCoreDFA p.1 p.2 hA hB).accept := Iff.rfl

@[simp] theorem mem_ovDFA_accept_empty (p : List (List Bool) × List (List Bool)) (he) :
    OVFullState.empty he ∈ (ovDFA p).accept := trivial

/-- When both lists of `p` are nonempty, `ovCoreDFA` is isomorphic to `ovDFA p`. -/
def ovCoreDFA_iso_ovDFA (p : List (List Bool) × List (List Bool))
    (hA : 0 < p.1.length) (hB : 0 < p.2.length) :
    PDFA.Iso (ovCoreDFA p.1 p.2 hA hB) (ovDFA p) where
  toEquiv :=
    { toFun := .core hA hB
      invFun := fun q => match q with
        | .core _ _ s => s
        | .empty he => absurd ⟨hA, hB⟩ he
      left_inv := fun _ => rfl
      right_inv := fun q => by
        cases q with
        | core _ _ _ => rfl
        | empty he => exact absurd ⟨hA, hB⟩ he }
  map_start := by simp [hA, hB]
  map_step := fun _ _ => rfl
  map_accept := fun _ => Iff.rfl

/-- Partial DFA isomorphism preserves `IsMinimalTrimmed`. -/
theorem PDFA.Iso.isMinimalTrimmed {α Q Q' : Type*} {M₁ : PDFA α Q} {M₂ : PDFA α Q'}
    (e : PDFA.Iso M₁ M₂) (hM : M₁.IsMinimalTrimmed) : M₂.IsMinimalTrimmed := by
  have hacc : ∀ (x' : Q') (w : List α),
      w ∈ M₁.acceptsFrom (e.toEquiv.symm x') ↔ w ∈ M₂.acceptsFrom x' := fun x' w => by
    simp only [PDFA.mem_acceptsFrom]
    constructor
    · rintro ⟨q, hq, hqacc⟩
      refine ⟨e.toEquiv q, ?_, (e.map_accept q).mp hqacc⟩
      have hm := e.map_evalFrom (e.toEquiv.symm x') w
      simpa [hq] using hm.symm
    · rintro ⟨q', hq', hqacc⟩
      refine ⟨e.toEquiv.symm q', ?_, (e.map_accept _).mpr (by simpa using hqacc)⟩
      have hm := e.map_evalFrom (e.toEquiv.symm x') w
      simp only [Equiv.apply_symm_apply, hq'] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨q, hq, hqq'⟩
      simpa [← hqq'] using hq
  refine ⟨⟨fun q' => ?_, fun q' => ?_⟩, fun u' v' huv => ?_⟩
  · obtain ⟨w, hw⟩ := hM.isTrimmed.reachable (e.toEquiv.symm q')
    have hr := e.reaching_eq (e.toEquiv.symm q')
    simp only [Equiv.apply_symm_apply] at hr
    exact ⟨w, hr.symm ▸ hw⟩
  · obtain ⟨w, hw⟩ := hM.isTrimmed.coreachable (e.toEquiv.symm q')
    exact ⟨w, (hacc q' w).mp hw⟩
  · have hEq : M₁.acceptsFrom (e.toEquiv.symm u') = M₁.acceptsFrom (e.toEquiv.symm v') := by
      ext w
      rw [hacc u' w, hacc v' w, huv]
    exact e.toEquiv.symm.injective (hM.injective_acceptsFrom _ _ hEq)

/-- For every OV instance `p`, `ovDFA p` is a minimum trimmed partial DFA (`main.tex:589`). -/
theorem ovDFA_isMinimalTrimmed (p : List (List Bool) × List (List Bool)) :
    (ovDFA p).IsMinimalTrimmed := by
  by_cases h : 0 < p.1.length ∧ 0 < p.2.length
  · exact (ovCoreDFA_iso_ovDFA p h.1 h.2).isMinimalTrimmed
      (ovCoreDFA_isMinimalTrimmed p.1 p.2 h.1 h.2)
  · refine ⟨⟨fun q => ?_, fun q => ?_⟩, fun u v _ => ?_⟩
    · cases q with
      | core hA hB _ => exact absurd ⟨hA, hB⟩ h
      | empty _ => exact ⟨[], by simp [PDFA.mem_reaching, PDFA.eval_nil, h]⟩
    · cases q with
      | core hA hB _ => exact absurd ⟨hA, hB⟩ h
      | empty he => exact ⟨[], (PDFA.mem_acceptsFrom _).mpr ⟨.empty he, rfl, trivial⟩⟩
    · cases u with
      | core hA hB _ => exact absurd ⟨hA, hB⟩ h
      | empty _ =>
        cases v with
        | core hA hB _ => exact absurd ⟨hA, hB⟩ h
        | empty _ => rfl

/-- **Lemma 9 (`lemma: reduction`, `main.tex:577-598`)**: `p ∈ OV` if and only if the minimum
trimmed DFA `ovDFA p` contains distinct intertwined states sharing a nonempty cycle. -/
theorem ov_iff_exists_intertwined_cycle (p : List (List Bool) × List (List Bool)) :
    p ∈ OV ↔
      ∃ u v : OVFullState p, u ≠ v ∧ (ovDFA p).Intertwined u v ∧
        ∃ γ : List OVAlpha, γ ≠ [] ∧ (ovDFA p).prod.evalFrom (u, v) γ = some (u, v) := by
  by_cases h : 0 < p.1.length ∧ 0 < p.2.length
  · rcases h with ⟨hA, hB⟩
    let e := ovCoreDFA_iso_ovDFA p hA hB
    rw [ovCoreDFA_common_cycle_iff p.1 p.2 hA hB]
    have hint_iff : ∀ u v, (ovCoreDFA p.1 p.2 hA hB).Intertwined u v ↔
        (ovDFA p).Intertwined (e.toEquiv u) (e.toEquiv v) := fun u v => by
      simp only [PDFA.intertwined_iff, PDFA.intertwinedAt_iff, e.reaching_eq]
    constructor
    · rintro ⟨u, v, huv, hint, γ, hγ, hcyc⟩
      rw [PDFA.evalFrom_prod_eq_some] at hcyc
      refine ⟨e.toEquiv u, e.toEquiv v, fun hEq => huv (e.toEquiv.injective hEq),
        (hint_iff u v).mp hint, γ, hγ, ?_⟩
      rw [PDFA.evalFrom_prod_eq_some]
      exact ⟨by simpa [hcyc.1] using (e.map_evalFrom u γ).symm,
             by simpa [hcyc.2] using (e.map_evalFrom v γ).symm⟩
    · rintro ⟨u', v', huv', hint', γ, hγ, hcyc⟩
      rw [PDFA.evalFrom_prod_eq_some] at hcyc
      let u := e.toEquiv.symm u'
      let v := e.toEquiv.symm v'
      have hu : e.toEquiv u = u' := e.toEquiv.apply_symm_apply u'
      have hv : e.toEquiv v = v' := e.toEquiv.apply_symm_apply v'
      refine ⟨u, v, fun hEq => huv' (by rw [← hu, ← hv, hEq]),
        (hint_iff u v).mpr (by simpa [hu, hv] using hint'), γ, hγ, ?_⟩
      rw [PDFA.evalFrom_prod_eq_some]
      have h1 := e.map_evalFrom u γ
      have h2 := e.map_evalFrom v γ
      rw [hu, hcyc.1] at h1
      rw [hv, hcyc.2] at h2
      rcases Option.map_eq_some_iff.mp h1 with ⟨u₁, hu₁, hu₁e⟩
      rcases Option.map_eq_some_iff.mp h2 with ⟨v₁, hv₁, hv₁e⟩
      exact ⟨by simpa [e.toEquiv.injective (hu₁e.trans hu.symm)] using hu₁,
             by simpa [e.toEquiv.injective (hv₁e.trans hv.symm)] using hv₁⟩
  · constructor
    · rintro ⟨a, ha, b, hb, _⟩
      exfalso
      exact h ⟨List.length_pos_of_mem ha, List.length_pos_of_mem hb⟩
    · rintro ⟨u, v, huv, _, _, _, _⟩
      exfalso
      cases u with
      | core hA hB _ => exact h ⟨hA, hB⟩
      | empty _ =>
        cases v with
        | core hA hB _ => exact h ⟨hA, hB⟩
        | empty _ => exact huv rfl

/-- **Lemma 9 (`lemma: reduction`, `main.tex:577-598`, language form)**: `p ∈ OV` if and only if
the language recognized by the minimum trimmed DFA `ovDFA p` is not universally Wheeler. -/
theorem ov_iff_not_isUniversallyWheeler (p : List (List Bool) × List (List Bool)) :
    p ∈ OV ↔ ¬ IsUniversallyWheeler (ovDFA p).accepts := by
  rw [ov_iff_exists_intertwined_cycle,
    not_isUniversallyWheeler_iff_prod_cycle_of_minimal (ovDFA p) (ovDFA_isMinimalTrimmed p)]

/-! ### Non-vacuity concrete YES and NO witnesses for `ovDFA` -/

/-- Concrete YES-instance witness (`([10], [01]) ∈ OV`): `ovDFA` is minimal trimmed and its
language is not universally Wheeler. -/
theorem ovDFA_yes_witness :
    let p : List (List Bool) × List (List Bool) := ([[true, false]], [[false, true]])
    p ∈ OV ∧ (ovDFA p).IsMinimalTrimmed ∧ ¬ IsUniversallyWheeler (ovDFA p).accepts := by
  let p : List (List Bool) × List (List Bool) := ([[true, false]], [[false, true]])
  have hmem : p ∈ OV := by
    refine ⟨[true, false], by simp [p], [false, true], by simp [p], fun i => ?_⟩
    match i with
    | 0 => exact Or.inr rfl
    | 1 => exact Or.inl rfl
    | n + 2 => exact Or.inl rfl
  exact ⟨hmem, ovDFA_isMinimalTrimmed p, (ov_iff_not_isUniversallyWheeler p).mp hmem⟩

/-- Concrete NO-instance witness (`([1], [1]) ∉ OV`): `ovDFA` is minimal trimmed and its
language is universally Wheeler. -/
theorem ovDFA_no_witness :
    let p : List (List Bool) × List (List Bool) := ([[true]], [[true]])
    p ∉ OV ∧ (ovDFA p).IsMinimalTrimmed ∧ IsUniversallyWheeler (ovDFA p).accepts := by
  let p : List (List Bool) × List (List Bool) := ([[true]], [[true]])
  have hnot : p ∉ OV := by
    rintro ⟨a, ha, b, hb, horth⟩
    simp only [p, List.mem_singleton] at ha hb
    subst ha; subst hb
    rcases horth 0 with h | h <;> cases h
  have hUW : IsUniversallyWheeler (ovDFA p).accepts := by
    by_contra hnotUW
    exact hnot ((ov_iff_not_isUniversallyWheeler p).mpr hnotUW)
  exact ⟨hnot, ovDFA_isMinimalTrimmed p, hUW⟩

end Papers.arxiv_2504_19537
