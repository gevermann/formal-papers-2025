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

public import Papers.arxiv_2504_19537.OVChains
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith

/-!
# Trimmedness and Minimality of the OV Reduction DFA `ovCoreDFA` (Section 4.2)

This module proves that the 5-separator arithmetic-trie partial DFA `ovCoreDFA` (`OVReduction.lean`)
is trimmed (`ovCoreDFA_isTrimmed`) and Myhill–Nerode minimal (`ovCoreDFA_isMinimalTrimmed`),
directly under standard Lean axioms. Pairwise distinguishability is established via three
step-invariant quantities on shortest accepting words:

* `ovDistToF`: exact minimum accepting word length from each state,
* `ovIsSideB`: which accepting bottleneck (`h_A` vs `h_B`) every shortest accepting word reaches
  (separated by `[#] ++ ovMinWord .sepA2`), and
* `ovHashCountToF`: exact `#`-count of every shortest accepting word,

combined with the unique binary index suffix `ovBinWord k i` accepted from `revA` / `revB`.

## Main results

* `Papers.arxiv_2504_19537.ovCoreDFA_isTrimmed`
* `Papers.arxiv_2504_19537.ovCoreDFA_isMinimalTrimmed`
-/

public section

namespace Papers.arxiv_2504_19537

open Cslib.Complexity

section Minimality

variable (A B : List (List Bool)) (hA : 0 < A.length) (hB : 0 < B.length)

private def tailAHashesLeft (k t : ℕ) : ℕ :=
  if t < 3 then 12 - t
  else if t < 3 + k then 9
  else if t < 7 + k then 12 + k - t
  else if t < 7 + 2 * k then 5
  else 12 + 2 * k - t

private theorem tailAHashesLeft_step (k t : ℕ) (ht : t < 2 * k + 12) :
    tailAHashesLeft k t =
      (if tailAIsHash k t then 1 else 0) +
        (if t + 1 < 2 * k + 12 then tailAHashesLeft k (t + 1) else 0) := by
  rw [tailAIsHash_eq_decide]
  unfold tailAHashesLeft
  split_ifs <;> simp_all <;> omega

private def midBHashesLeft (k t : ℕ) : ℕ :=
  if t < k then 5
  else if t < k + 2 then k + 5 - t
  else if t < 2 * k + 2 then 3
  else 2 * k + 5 - t

private theorem midBHashesLeft_step (k t : ℕ) (ht : t < 2 * k + 5) :
    midBHashesLeft k t =
      (if midBIsHash k t then 1 else 0) +
        (if t + 1 < 2 * k + 5 then midBHashesLeft k (t + 1) else 0) := by
  rw [midBIsHash_eq_decide]
  unfold midBHashesLeft
  split_ifs <;> simp_all <;> omega

private def ovDistToF {n₁ n₂ d k : ℕ} : OVState n₁ n₂ d k → ℕ
  | .start => d + 2 * k + 5
  | .entA len _ _ _ => d + 2 * k + 4 - len
  | .entALeaf _ => d + k + 4
  | .entAP _ => d + k + 3
  | .entAQ _ => d + k + 3
  | .entAZ _ => d + k + 2
  | .entB len _ _ _ => d + 4 * k + 9 - len
  | .entBLeaf _ => d + 3 * k + 9
  | .entBP _ => d + 3 * k + 8
  | .entBZ _ => d + 3 * k + 7
  | .vecA _ r => d + k + 1 - r.1
  | .revA h _ _ _ _ => h
  | .sepA2 => d + 4 * k + 14
  | .fwdA len _ _ _ => d + 4 * k + 13 - len
  | .tailA _ t => d + 3 * k + 13 - t.1
  | .vecB _ r => d + 3 * k + 6 - r.1
  | .midB _ t => 3 * k + 5 - t.1
  | .revB h _ _ _ _ => h
  | .sepB4 t => d + 4 * k + 14 - t.1
  | .fwdB len _ _ _ => d + 4 * k + 11 - len
  | .sepB5 _ t => d + 3 * k + 11 - t.1

private def ovHashCountToF {n₁ n₂ d k : ℕ} : OVState n₁ n₂ d k → ℕ
  | .start => 1
  | .entA _ _ _ _ => 1
  | .entALeaf _ => 1
  | .entAP _ => 1
  | .entAQ _ => 1
  | .entAZ _ => 1
  | .entB _ _ _ _ => 6
  | .entBLeaf _ => 6
  | .entBP _ => 6
  | .entBZ _ => 6
  | .vecA _ _ => 1
  | .revA _ _ _ _ _ => 0
  | .sepA2 => 14
  | .fwdA _ _ _ _ => 13
  | .tailA _ t => tailAHashesLeft k t.1 + 1
  | .vecB _ _ => 6
  | .midB _ t => midBHashesLeft k t.1
  | .revB _ _ _ _ _ => 0
  | .sepB4 t => 14 - t.1
  | .fwdB _ _ _ _ => 11
  | .sepB5 _ t => 11 - t.1

/-- Side indicator (`false` for Side A / `start`, `true` for Side B). -/
@[expose]
def ovIsSideB {n₁ n₂ d k : ℕ} : OVState n₁ n₂ d k → Bool
  | .start | .entA .. | .entALeaf _ | .entAP _ | .entAQ _ | .entAZ _ | .vecA .. | .revA .. |
    .sepA2 | .fwdA .. | .tailA .. => false
  | .entB .. | .entBLeaf _ | .entBP _ | .entBZ _ | .vecB .. | .midB .. | .revB .. | .sepB4 _ |
    .fwdB .. | .sepB5 .. => true

@[simp] theorem ovIsSideB_start {n₁ n₂ d k : ℕ} :
    ovIsSideB (OVState.start (n₁ := n₁) (n₂ := n₂) (d := d) (k := k)) = false := rfl
@[simp] theorem ovIsSideB_entA {n₁ n₂ d k len val : ℕ} {h1 h2} :
    ovIsSideB (OVState.entA (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) len val h1 h2) = false := rfl
@[simp] theorem ovIsSideB_entALeaf {n₁ n₂ d k : ℕ} {i : Fin n₁} :
    ovIsSideB (OVState.entALeaf (n₂ := n₂) (d := d) (k := k) i) = false := rfl
@[simp] theorem ovIsSideB_entAP {n₁ n₂ d k : ℕ} {i : Fin n₁} :
    ovIsSideB (OVState.entAP (n₂ := n₂) (d := d) (k := k) i) = false := rfl
@[simp] theorem ovIsSideB_entAQ {n₁ n₂ d k : ℕ} {i : Fin n₁} :
    ovIsSideB (OVState.entAQ (n₂ := n₂) (d := d) (k := k) i) = false := rfl
@[simp] theorem ovIsSideB_entAZ {n₁ n₂ d k : ℕ} {i : Fin n₁} :
    ovIsSideB (OVState.entAZ (n₂ := n₂) (d := d) (k := k) i) = false := rfl
@[simp] theorem ovIsSideB_vecA {n₁ n₂ d k : ℕ} {i : Fin n₁} {r : Fin (d + 1)} :
    ovIsSideB (OVState.vecA (n₂ := n₂) (k := k) i r) = false := rfl
@[simp] theorem ovIsSideB_revA {n₁ n₂ d k h val : ℕ} {hh h1 h2} :
    ovIsSideB (OVState.revA (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) h val hh h1 h2) = false := rfl
@[simp] theorem ovIsSideB_sepA2 {n₁ n₂ d k : ℕ} :
    ovIsSideB (OVState.sepA2 (n₁ := n₁) (n₂ := n₂) (d := d) (k := k)) = false := rfl
@[simp] theorem ovIsSideB_fwdA {n₁ n₂ d k len val : ℕ} {h1 h2} :
    ovIsSideB (OVState.fwdA (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) len val h1 h2) = false := rfl
@[simp] theorem ovIsSideB_tailA {n₁ n₂ d k : ℕ} {i : Fin n₁} {t : Fin (2 * k + 12)} :
    ovIsSideB (OVState.tailA (n₂ := n₂) (d := d) i t) = false := rfl
@[simp] theorem ovIsSideB_entB {n₁ n₂ d k len val : ℕ} {h1 h2} :
    ovIsSideB (OVState.entB (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) len val h1 h2) = true := rfl
@[simp] theorem ovIsSideB_entBLeaf {n₁ n₂ d k : ℕ} {j : Fin n₂} :
    ovIsSideB (OVState.entBLeaf (n₁ := n₁) (d := d) (k := k) j) = true := rfl
@[simp] theorem ovIsSideB_entBP {n₁ n₂ d k : ℕ} {j : Fin n₂} :
    ovIsSideB (OVState.entBP (n₁ := n₁) (d := d) (k := k) j) = true := rfl
@[simp] theorem ovIsSideB_entBZ {n₁ n₂ d k : ℕ} {j : Fin n₂} :
    ovIsSideB (OVState.entBZ (n₁ := n₁) (d := d) (k := k) j) = true := rfl
@[simp] theorem ovIsSideB_vecB {n₁ n₂ d k : ℕ} {j : Fin n₂} {r : Fin (d + 1)} :
    ovIsSideB (OVState.vecB (n₁ := n₁) (k := k) j r) = true := rfl
@[simp] theorem ovIsSideB_midB {n₁ n₂ d k : ℕ} {j : Fin n₂} {t : Fin (2 * k + 5)} :
    ovIsSideB (OVState.midB (n₁ := n₁) (d := d) j t) = true := rfl
@[simp] theorem ovIsSideB_revB {n₁ n₂ d k h val : ℕ} {hh h1 h2} :
    ovIsSideB (OVState.revB (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) h val hh h1 h2) = true := rfl
@[simp] theorem ovIsSideB_sepB4 {n₁ n₂ d k : ℕ} {t : Fin 3} :
    ovIsSideB (OVState.sepB4 (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) t) = true := rfl
@[simp] theorem ovIsSideB_fwdB {n₁ n₂ d k len val : ℕ} {h1 h2} :
    ovIsSideB (OVState.fwdB (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) len val h1 h2) = true := rfl
@[simp] theorem ovIsSideB_sepB5 {n₁ n₂ d k : ℕ} {j : Fin n₂} {t : Fin 5} :
    ovIsSideB (OVState.sepB5 (n₁ := n₁) (d := d) (k := k) j t) = true := rfl

private theorem ovCoreStep_invariants
    {s s' : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)} {c : OVAlpha}
    (hs : (ovCoreDFA A B hA hB).step s c = some s') :
    ovDistToF s ≤ ovDistToF s' + 1 ∧
      (ovDistToF s = ovDistToF s' + 1 →
        ovIsSideB s' = ovIsSideB s ∧
        ovHashCountToF s' + (if c.isHash then 1 else 0) = ovHashCountToF s) := by
  have hk := ovK_pos A.length B.length
  cases s with
  | start =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_start, Option.some.injEq, reduceCtorEq] at hs
    · subst hs; simp [ovDistToF, ovIsSideB, ovHashCountToF]
    · subst hs; simp [ovDistToF]; omega
  | entA len val hlen hval =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_entA] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF] <;> omega
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF] <;> omega
  | entALeaf i =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_entALeaf, Option.some.injEq, reduceCtorEq] at hs <;>
      subst hs <;> simp [ovDistToF, ovIsSideB, ovHashCountToF]
  | entAP i =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_entAP, Option.some.injEq, reduceCtorEq] at hs
    subst hs; simp [ovDistToF, ovIsSideB, ovHashCountToF]
  | entAQ i =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_entAQ, Option.some.injEq, reduceCtorEq] at hs
    subst hs; simp [ovDistToF, ovIsSideB, ovHashCountToF]
  | entAZ i =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_entAZ, Option.some.injEq, reduceCtorEq] at hs
    subst hs; simp [ovDistToF, ovIsSideB, ovHashCountToF]
  | entB len val hlen hval =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_entB] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF] <;> omega
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF] <;> omega
  | entBLeaf j =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_entBLeaf, Option.some.injEq, reduceCtorEq] at hs
    subst hs; simp [ovDistToF, ovIsSideB, ovHashCountToF]
  | entBP j =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_entBP, Option.some.injEq, reduceCtorEq] at hs
    subst hs; simp [ovDistToF, ovIsSideB, ovHashCountToF]
  | entBZ j =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_entBZ, Option.some.injEq, reduceCtorEq] at hs
    subst hs; simp [ovDistToF, ovIsSideB, ovHashCountToF]
  | vecA i r =>
    simp only [ovCoreDFA_step, ovCoreStep_vecA] at hs
    by_cases hr : r.1 < OV.dim (A, B)
    · simp only [hr, ↓reduceDIte] at hs
      cases c with
      | hash => cases hs
      | zero =>
        simp only [Option.some.injEq] at hs; subst hs
        simp [ovDistToF, ovIsSideB, ovHashCountToF]; omega
      | one =>
        split_ifs at hs
        simp only [Option.some.injEq] at hs; subst hs
        simp [ovDistToF, ovIsSideB, ovHashCountToF]; omega
    · simp only [hr, ↓reduceDIte] at hs
      cases c with
      | hash =>
        simp only [Option.some.injEq] at hs; subst hs
        have hreq : r.1 = OV.dim (A, B) := by omega
        simp [ovDistToF, ovIsSideB, ovHashCountToF, hreq]; omega
      | zero | one => cases hs
  | revA h val hh hval1 hval2 =>
    cases h with
    | zero =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_revA_zero, Option.some.injEq, reduceCtorEq] at hs
      subst hs; simp [ovDistToF]
    | succ h' =>
      simp only [ovCoreDFA_step, ovCoreStep_revA_succ] at hs
      split_ifs at hs with hc
      simp only [Option.some.injEq] at hs
      subst hs; subst hc
      have hnh : (ovBit (Nat.testBit val h')).isHash = false := by
        cases Nat.testBit val h' <;> rfl
      simp [ovDistToF, ovIsSideB, ovHashCountToF, hnh]
  | sepA2 =>
    cases c <;>
      simp only [ovCoreDFA_step, ovCoreStep_sepA2, Option.some.injEq, reduceCtorEq] at hs
    subst hs; simp [ovDistToF, ovIsSideB, ovHashCountToF]
  | fwdA len val hlen hval =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_fwdA] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF, tailAHashesLeft] <;> omega
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF, tailAHashesLeft] <;> omega
  | tailA i t =>
    have hstepH := tailAHashesLeft_step (ovK A.length B.length) t.1 t.2
    simp only [ovCoreDFA_step, ovCoreStep_tailA] at hs
    cases hth : tailAIsHash (ovK A.length B.length) t.1 <;> rw [hth] at hs hstepH <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs hstepH
    · cases c <;> simp only [reduceCtorEq] at hs
      · split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
          simp [ovDistToF, ovIsSideB, ovHashCountToF, ht] at hstepH ⊢ <;> omega
      · split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
          simp [ovDistToF, ovIsSideB, ovHashCountToF, ht] at hstepH ⊢ <;> omega
    · cases c <;> simp only [reduceCtorEq] at hs
      split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF, ht] at hstepH ⊢ <;> omega
  | vecB j r =>
    simp only [ovCoreDFA_step, ovCoreStep_vecB] at hs
    by_cases hr : r.1 < OV.dim (A, B)
    · simp only [hr, ↓reduceDIte] at hs
      cases c with
      | hash => cases hs
      | zero =>
        split_ifs at hs
        simp only [Option.some.injEq] at hs; subst hs
        simp [ovDistToF, ovIsSideB, ovHashCountToF]; omega
      | one =>
        simp only [Option.some.injEq] at hs; subst hs
        simp [ovDistToF, ovIsSideB, ovHashCountToF]; omega
    · simp only [hr, ↓reduceDIte] at hs
      cases c with
      | hash =>
        simp only [Option.some.injEq] at hs; subst hs
        have hreq : r.1 = OV.dim (A, B) := by omega
        have hmid0 : midBHashesLeft (ovK A.length B.length) 0 = 5 := by
          unfold midBHashesLeft; simp
        simp [ovDistToF, ovIsSideB, ovHashCountToF, hreq, hmid0]; omega
      | zero | one => cases hs
  | midB j t =>
    have hstepH := midBHashesLeft_step (ovK A.length B.length) t.1 t.2
    simp only [ovCoreDFA_step, ovCoreStep_midB] at hs
    cases hth : midBIsHash (ovK A.length B.length) t.1 <;> rw [hth] at hs hstepH <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs hstepH
    · cases c <;> simp only [reduceCtorEq] at hs
      · split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
          simp [ovDistToF, ovIsSideB, ovHashCountToF, ht] at hstepH ⊢ <;> omega
      · split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
          simp [ovDistToF, ovIsSideB, ovHashCountToF, ht] at hstepH ⊢ <;> omega
    · cases c <;> simp only [reduceCtorEq] at hs
      split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF, ht] at hstepH ⊢ <;> omega
  | revB h val hh hval1 hval2 =>
    cases h with
    | zero =>
      cases c <;>
        simp only [ovCoreDFA_step, ovCoreStep_revB_zero, Option.some.injEq, reduceCtorEq] at hs
      subst hs; simp [ovDistToF]
    | succ h' =>
      simp only [ovCoreDFA_step, ovCoreStep_revB_succ] at hs
      split_ifs at hs with hc
      simp only [Option.some.injEq] at hs
      subst hs; subst hc
      have hnh : (ovBit (Nat.testBit val h')).isHash = false := by
        cases Nat.testBit val h' <;> rfl
      simp [ovDistToF, ovIsSideB, ovHashCountToF, hnh]
  | sepB4 t =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_sepB4] at hs
    · split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF] <;> omega
    · cases hs
    · cases hs
  | fwdB len val hlen hval =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_fwdB] at hs
    · cases hs
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF] <;> omega
    · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF] <;> omega
  | sepB5 j t =>
    cases c <;> simp only [ovCoreDFA_step, ovCoreStep_sepB5] at hs
    · split_ifs at hs with ht <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        simp [ovDistToF, ovIsSideB, ovHashCountToF] <;> omega
    · cases hs
    · cases hs

private theorem ovDistToF_le_of_acceptsFrom
    {s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)} {w : List OVAlpha}
    (hw : w ∈ (ovCoreDFA A B hA hB).acceptsFrom s) :
    ovDistToF s ≤ w.length := by
  induction w generalizing s with
  | nil =>
    rcases (PDFA.mem_acceptsFrom _).mp hw with ⟨q, hq, hacc⟩
    simp only [PDFA.evalFrom_nil, Option.some.injEq] at hq
    subst hq
    rcases mem_ovCoreDFA_accept_iff.mp hacc with rfl | rfl <;>
      simp [ovDistToF, ovHA_eq_revA, ovHB_eq_revB]
  | cons c ws ih =>
    rcases (PDFA.mem_acceptsFrom _).mp hw with ⟨q, hq, hacc⟩
    rw [PDFA.evalFrom_cons, Option.bind_eq_some_iff] at hq
    rcases hq with ⟨s', hs', hws⟩
    have h1 := (ovCoreStep_invariants A B hA hB hs').1
    have h2 := ih ((PDFA.mem_acceptsFrom _).mpr ⟨q, hws, hacc⟩)
    simp only [List.length_cons]
    omega

private theorem ovMinWord_props
    {s q : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)} {w : List OVAlpha}
    (hq : (ovCoreDFA A B hA hB).evalFrom s w = some q) (hacc : q ∈ (ovCoreDFA A B hA hB).accept)
    (hlen : w.length = ovDistToF s) :
    q = (if ovIsSideB s then ovHB hB else ovHA hA) ∧
      (w.filter OVAlpha.isHash).length = ovHashCountToF s := by
  induction w generalizing s with
  | nil =>
    simp only [PDFA.evalFrom_nil, Option.some.injEq] at hq
    subst hq
    rcases mem_ovCoreDFA_accept_iff.mp hacc with rfl | rfl <;>
      simp [ovIsSideB, ovHashCountToF, ovHA_eq_revA, ovHB_eq_revB]
  | cons c ws ih =>
    rw [PDFA.evalFrom_cons, Option.bind_eq_some_iff] at hq
    rcases hq with ⟨s', hs', hws⟩
    have hinv := ovCoreStep_invariants A B hA hB hs'
    have hle := ovDistToF_le_of_acceptsFrom A B hA hB
      ((PDFA.mem_acceptsFrom _).mpr ⟨q, hws, hacc⟩)
    have hdeq : ovDistToF s = ovDistToF s' + 1 := by simp only [List.length_cons] at hlen; omega
    have hwslen : ws.length = ovDistToF s' := by simp only [List.length_cons] at hlen; omega
    rcases hinv.2 hdeq with ⟨hside, hhash⟩
    rcases ih hws hwslen with ⟨hqeq, hcnt⟩
    refine ⟨by simpa [hside] using hqeq, ?_⟩
    cases hc : c.isHash <;> simp [hc, hcnt] at hhash ⊢ <;> omega

private def ovMinWordA_suf (d k idx : ℕ) : List OVAlpha :=
  (List.replicate d .zero ++ [.hash]) ++ ovBinWord k idx

private def ovMinWordB_suf (d k idx : ℕ) : List OVAlpha :=
  (List.replicate d .one ++ [.hash] ++ midBWord k 0 (2 * k + 5)) ++ ovBinWord k idx

/-- Canonical shortest accepting word from any state `s` of `ovCoreDFA`. -/
private def ovMinWord (s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)) :
    List OVAlpha :=
  let d := OV.dim (A, B)
  let k := ovK A.length B.length
  match s with
  | .start => ([.zero] ++ List.replicate k .zero ++ [.zero, .zero, .zero]) ++ ovMinWordA_suf d k 0
  | .entA len val _ _ =>
    (List.replicate (k - len) .zero ++ [.zero, .zero, .zero]) ++
      ovMinWordA_suf d k (val * 2 ^ (k - len))
  | .entALeaf i => [.zero, .zero, .zero] ++ ovMinWordA_suf d k i.1
  | .entAP i => [.zero, .zero] ++ ovMinWordA_suf d k i.1
  | .entAQ i => [.one, .zero] ++ ovMinWordA_suf d k i.1
  | .entAZ i => [.zero] ++ ovMinWordA_suf d k i.1
  | .entB len val _ _ =>
    (List.replicate (k - len) .zero ++ [.zero, .one, .zero]) ++
      ovMinWordB_suf d k (val * 2 ^ (k - len))
  | .entBLeaf j => [.zero, .one, .zero] ++ ovMinWordB_suf d k j.1
  | .entBP j => [.one, .zero] ++ ovMinWordB_suf d k j.1
  | .entBZ j => [.zero] ++ ovMinWordB_suf d k j.1
  | .vecA i r => (List.replicate (d - r.1) .zero ++ [.hash]) ++ ovBinWord k i.1
  | .revA h val _ _ _ => ovBinWord h val
  | .sepA2 =>
    ([.hash] ++ List.replicate k .zero ++ tailAWord k 0 (2 * k + 12)) ++ ovMinWordA_suf d k 0
  | .fwdA len val _ _ =>
    (List.replicate (k - len) .zero ++ tailAWord k 0 (2 * k + 12)) ++
      ovMinWordA_suf d k (val * 2 ^ (k - len))
  | .tailA i t => tailAWord k t.1 (2 * k + 12 - t.1) ++ ovMinWordA_suf d k i.1
  | .vecB j r =>
    (List.replicate (d - r.1) .one ++ [.hash] ++ midBWord k 0 (2 * k + 5)) ++ ovBinWord k j.1
  | .midB j t => midBWord k t.1 (2 * k + 5 - t.1) ++ ovBinWord k j.1
  | .revB h val _ _ _ => ovBinWord h val
  | .sepB4 t =>
    (List.replicate (3 - t.1) .hash ++ List.replicate k .zero ++ List.replicate 5 .hash) ++
      ovMinWordB_suf d k 0
  | .fwdB len val _ _ =>
    (List.replicate (k - len) .zero ++ List.replicate 5 .hash) ++
      ovMinWordB_suf d k (val * 2 ^ (k - len))
  | .sepB5 j t => List.replicate (5 - t.1) .hash ++ ovMinWordB_suf d k j.1

private theorem ovMinWord_length
    (s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)) :
    (ovMinWord A B s).length = ovDistToF s := by
  cases s <;>
    simp [ovMinWord, ovMinWordA_suf, ovMinWordB_suf, ovDistToF, ovBinWord_length, tailAWord_length,
      midBWord_length] <;> omega

private theorem ovMinWord_evalFrom_vecA (i : Fin A.length) (r : Fin (OV.dim (A, B) + 1)) :
    (ovCoreDFA A B hA hB).evalFrom (.vecA i r) (ovMinWord A B (.vecA i r)) = some (ovHA hA) := by
  simp only [ovMinWord]
  rw [PDFA.evalFrom_append, PDFA.evalFrom_append, evalFrom_vecA_zeros A B hA hB i r,
    Option.bind_some]
  have hst : (ovCoreDFA A B hA hB).evalFrom (.vecA i ⟨OV.dim (A, B), Nat.lt_succ_self _⟩) [.hash] =
      some (.revA (ovK A.length B.length) i.1 le_rfl i.2 (lt_two_pow_ovK_left i.2)) := by
    simp [PDFA.evalFrom_cons]
  rw [hst, Option.bind_some]
  exact evalFrom_revA A B hA hB _ _ _ _ _

private theorem ovMinWord_evalFrom_vecB (j : Fin B.length) (r : Fin (OV.dim (A, B) + 1)) :
    (ovCoreDFA A B hA hB).evalFrom (.vecB j r) (ovMinWord A B (.vecB j r)) = some (ovHB hB) := by
  simp only [ovMinWord]
  rw [PDFA.evalFrom_append, PDFA.evalFrom_append, PDFA.evalFrom_append,
    evalFrom_vecB_ones A B hA hB j r, Option.bind_some]
  have hst : (ovCoreDFA A B hA hB).evalFrom (.vecB j ⟨OV.dim (A, B), Nat.lt_succ_self _⟩) [.hash] =
      some (.midB j ⟨0, by omega⟩) := by
    simp [PDFA.evalFrom_cons]
  rw [hst, Option.bind_some]
  have hmid := evalFrom_midB_of_mask A B hA hB j ⟨0, by omega⟩
    (midBWord (ovK A.length B.length) 0 (2 * ovK A.length B.length + 5))
    (by simp [midBWord_length])
    (fun s hs => by
      simpa [midBWord_length] using
        midBWord_getElem_isHash (ovK A.length B.length) 0 (2 * ovK A.length B.length + 5) s
          (by simpa [midBWord_length] using hs))
  rw [hmid, Option.bind_some]
  exact evalFrom_revB A B hA hB _ _ _ _ _

private theorem ovMinWord_evalFrom
    (s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)) :
    (ovCoreDFA A B hA hB).evalFrom s (ovMinWord A B s) =
      some (if ovIsSideB s then ovHB hB else ovHA hA) := by
  have htailA : ∀ (i : Fin A.length) (t : Fin (2 * ovK A.length B.length + 12)),
      (ovCoreDFA A B hA hB).evalFrom (.tailA i t)
        (tailAWord (ovK A.length B.length) t.1 (2 * ovK A.length B.length + 12 - t.1)) =
        some (ovAHat i) := fun i t =>
    evalFrom_tailA_of_mask A B hA hB i t _ (tailAWord_length ..)
      (fun s hs => by
        simpa [tailAWord_length] using
          tailAWord_getElem_isHash (ovK A.length B.length) t.1
            (2 * ovK A.length B.length + 12 - t.1) s (by simpa [tailAWord_length] using hs))
  have hmidB : ∀ (j : Fin B.length) (t : Fin (2 * ovK A.length B.length + 5)),
      (ovCoreDFA A B hA hB).evalFrom (.midB j t)
        (midBWord (ovK A.length B.length) t.1 (2 * ovK A.length B.length + 5 - t.1)) =
        some (.revB (ovK A.length B.length) j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2)) := fun j t =>
    evalFrom_midB_of_mask A B hA hB j t _ (midBWord_length ..)
      (fun s hs => by
        simpa [midBWord_length] using
          midBWord_getElem_isHash (ovK A.length B.length) t.1
            (2 * ovK A.length B.length + 5 - t.1) s (by simpa [midBWord_length] using hs))
  have hvA0 : ∀ i : Fin A.length,
      (ovCoreDFA A B hA hB).evalFrom (ovAHat i)
        (ovMinWordA_suf (OV.dim (A, B)) (ovK A.length B.length) i.1) = some (ovHA hA) := fun i => by
    simpa [ovMinWord, ovMinWordA_suf, ovAHat_eq_vecA] using
      ovMinWord_evalFrom_vecA A B hA hB i ⟨0, Nat.zero_lt_succ _⟩
  have hvB0 : ∀ j : Fin B.length,
      (ovCoreDFA A B hA hB).evalFrom (ovBHat j)
        (ovMinWordB_suf (OV.dim (A, B)) (ovK A.length B.length) j.1) = some (ovHB hB) := fun j => by
    simpa [ovMinWord, ovMinWordB_suf, ovBHat_eq_vecB] using
      ovMinWord_evalFrom_vecB A B hA hB j ⟨0, Nat.zero_lt_succ _⟩
  cases s with
  | start =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append, PDFA.evalFrom_append, PDFA.evalFrom_append]
    have h0 : (ovCoreDFA A B hA hB).evalFrom .start [.zero] =
        some (.entA 0 0 (ovK_pos _ _) (by simpa using hA)) := rfl
    rw [h0, Option.bind_some]
    have h1 := evalFrom_entA_zeros A B hA hB 0 0 (ovK_pos _ _) (by simpa using hA)
    simp only [Nat.sub_zero, zero_mul] at h1
    rw [h1, Option.bind_some]
    have h2 : (ovCoreDFA A B hA hB).evalFrom (.entALeaf ⟨0, hA⟩) [.zero, .zero, .zero] =
        some (ovAHat ⟨0, hA⟩) := rfl
    rw [h2, Option.bind_some]
    exact hvA0 ⟨0, hA⟩
  | entA len val hlen hval =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append, PDFA.evalFrom_append,
      evalFrom_entA_zeros A B hA hB len val hlen hval, Option.bind_some]
    have h2 : (ovCoreDFA A B hA hB).evalFrom
        (.entALeaf ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩) [.zero, .zero, .zero] =
        some (ovAHat ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩) := rfl
    rw [h2, Option.bind_some]
    exact hvA0 ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩
  | entALeaf i =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append]
    have h2 : (ovCoreDFA A B hA hB).evalFrom (.entALeaf i) [.zero, .zero, .zero] =
        some (ovAHat i) := rfl
    rw [h2, Option.bind_some]
    exact hvA0 i
  | entAP i =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append]
    have h2 : (ovCoreDFA A B hA hB).evalFrom (.entAP i) [.zero, .zero] = some (ovAHat i) := rfl
    rw [h2, Option.bind_some]
    exact hvA0 i
  | entAQ i =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append]
    have h2 : (ovCoreDFA A B hA hB).evalFrom (.entAQ i) [.one, .zero] = some (ovAHat i) := rfl
    rw [h2, Option.bind_some]
    exact hvA0 i
  | entAZ i =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append]
    have h2 : (ovCoreDFA A B hA hB).evalFrom (.entAZ i) [.zero] = some (ovAHat i) := rfl
    rw [h2, Option.bind_some]
    exact hvA0 i
  | entB len val hlen hval =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    rw [PDFA.evalFrom_append, PDFA.evalFrom_append,
      evalFrom_entB_zeros A B hA hB len val hlen hval, Option.bind_some]
    have h2 : (ovCoreDFA A B hA hB).evalFrom
        (.entBLeaf ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩) [.zero, .one, .zero] =
        some (ovBHat ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩) := rfl
    rw [h2, Option.bind_some]
    exact hvB0 ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩
  | entBLeaf j =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    rw [PDFA.evalFrom_append]
    have h2 : (ovCoreDFA A B hA hB).evalFrom (.entBLeaf j) [.zero, .one, .zero] =
        some (ovBHat j) := rfl
    rw [h2, Option.bind_some]
    exact hvB0 j
  | entBP j =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    rw [PDFA.evalFrom_append]
    have h2 : (ovCoreDFA A B hA hB).evalFrom (.entBP j) [.one, .zero] = some (ovBHat j) := rfl
    rw [h2, Option.bind_some]
    exact hvB0 j
  | entBZ j =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    rw [PDFA.evalFrom_append]
    have h2 : (ovCoreDFA A B hA hB).evalFrom (.entBZ j) [.zero] = some (ovBHat j) := rfl
    rw [h2, Option.bind_some]
    exact hvB0 j
  | vecA i r =>
    simp only [ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    exact ovMinWord_evalFrom_vecA A B hA hB i r
  | revA h val hh hval1 hval2 =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    exact evalFrom_revA A B hA hB h val hh hval1 hval2
  | sepA2 =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append, PDFA.evalFrom_append, PDFA.evalFrom_append]
    have h0 : (ovCoreDFA A B hA hB).evalFrom .sepA2 [.hash] =
        some (.fwdA 0 0 (ovK_pos _ _) (by simpa using hA)) := rfl
    rw [h0, Option.bind_some]
    have h1 := evalFrom_fwdA_zeros A B hA hB 0 0 (ovK_pos _ _) (by simpa using hA)
    simp only [Nat.sub_zero, zero_mul] at h1
    rw [h1, Option.bind_some]
    have h2 := htailA ⟨0, hA⟩ ⟨0, by omega⟩
    simp only [Nat.sub_zero] at h2
    rw [h2, Option.bind_some]
    exact hvA0 ⟨0, hA⟩
  | fwdA len val hlen hval =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append, PDFA.evalFrom_append,
      evalFrom_fwdA_zeros A B hA hB len val hlen hval, Option.bind_some]
    have h2 := htailA ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩ ⟨0, by omega⟩
    simp only [Nat.sub_zero] at h2
    rw [h2, Option.bind_some]
    exact hvA0 ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩
  | tailA i t =>
    simp only [ovMinWord, ovIsSideB, Bool.false_eq_true, ↓reduceIte]
    rw [PDFA.evalFrom_append, htailA i t, Option.bind_some]
    exact hvA0 i
  | vecB j r =>
    simp only [ovIsSideB, ↓reduceIte]
    exact ovMinWord_evalFrom_vecB A B hA hB j r
  | midB j t =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    rw [PDFA.evalFrom_append, hmidB j t, Option.bind_some]
    exact evalFrom_revB A B hA hB _ _ _ _ _
  | revB h val hh hval1 hval2 =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    exact evalFrom_revB A B hA hB h val hh hval1 hval2
  | sepB4 t =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    rw [PDFA.evalFrom_append, PDFA.evalFrom_append, PDFA.evalFrom_append,
      evalFrom_sepB4 A B hA hB t, Option.bind_some]
    have h1 := evalFrom_fwdB_zeros A B hA hB 0 0 (ovK_pos _ _) (by simpa using hB)
    simp only [Nat.sub_zero, zero_mul] at h1
    rw [h1, Option.bind_some]
    have h2 := evalFrom_sepB5 A B hA hB ⟨0, hB⟩ ⟨0, by omega⟩
    simp only [Nat.sub_zero] at h2
    rw [h2, Option.bind_some]
    exact hvB0 ⟨0, hB⟩
  | fwdB len val hlen hval =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    rw [PDFA.evalFrom_append, PDFA.evalFrom_append,
      evalFrom_fwdB_zeros A B hA hB len val hlen hval, Option.bind_some]
    have h2 := evalFrom_sepB5 A B hA hB ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩
      ⟨0, by omega⟩
    simp only [Nat.sub_zero] at h2
    rw [h2, Option.bind_some]
    exact hvB0 ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩
  | sepB5 j t =>
    simp only [ovMinWord, ovIsSideB, ↓reduceIte]
    rw [PDFA.evalFrom_append, evalFrom_sepB5 A B hA hB j t, Option.bind_some]
    exact hvB0 j

private theorem ovMinWord_mem_acceptsFrom
    (s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)) :
    ovMinWord A B s ∈ (ovCoreDFA A B hA hB).acceptsFrom s := by
  rw [PDFA.mem_acceptsFrom]
  refine ⟨if ovIsSideB s then ovHB hB else ovHA hA, ovMinWord_evalFrom A B hA hB s, ?_⟩
  rw [mem_ovCoreDFA_accept_iff]
  cases ovIsSideB s <;> simp

/-- Every state of `ovCoreDFA` is reachable and coreachable. -/
theorem ovCoreDFA_isTrimmed : (ovCoreDFA A B hA hB).IsTrimmed := by
  refine ⟨fun s => ?_, fun s => ⟨ovMinWord A B s, ovMinWord_mem_acceptsFrom A B hA hB s⟩⟩
  have hAleaf : ∀ i : Fin A.length,
      (ovCoreDFA A B hA hB).eval (.zero :: ovBinWord (ovK A.length B.length) i.1) =
        some (.entALeaf i) := by
    intro i
    have hk := ovK_pos A.length B.length
    have hlt := lt_two_pow_ovK_left (n₂ := B.length) i.2
    have hev := evalFrom_entA_to_leaf A B hA hB i (ovK A.length B.length) le_rfl hk
    simp only [Nat.sub_self, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt] at hev
    rw [PDFA.eval_eq_some_iff]
    refine ⟨.start, rfl, ?_⟩
    rw [PDFA.evalFrom_cons]
    have h0 : (ovCoreDFA A B hA hB).step .start .zero =
        some (.entA 0 0 hk (by simpa using hA)) := rfl
    rw [h0, Option.bind_some]
    exact hev
  have hBleaf : ∀ j : Fin B.length,
      (ovCoreDFA A B hA hB).eval (.one :: ovBinWord (ovK A.length B.length) j.1) =
        some (.entBLeaf j) := by
    intro j
    have hk := ovK_pos A.length B.length
    have hlt := lt_two_pow_ovK_right (n₁ := A.length) j.2
    have hev := evalFrom_entB_to_leaf A B hA hB j (ovK A.length B.length) le_rfl hk
    simp only [Nat.sub_self, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt] at hev
    rw [PDFA.eval_eq_some_iff]
    refine ⟨.start, rfl, ?_⟩
    rw [PDFA.evalFrom_cons]
    have h0 : (ovCoreDFA A B hA hB).step .start .one =
        some (.entB 0 0 hk (by simpa using hB)) := rfl
    rw [h0, Option.bind_some]
    exact hev
  have hReachA0 : ∀ i : Fin A.length, ∃ w, (ovCoreDFA A B hA hB).eval w = some (ovAHat i) :=
    fun i => ⟨_, (PDFA.mem_reaching _).mp (ovCoreDFA_aHat_reaching_000_110 A B hA hB i).1⟩
  have hReachB0 : ∀ j : Fin B.length, ∃ w, (ovCoreDFA A B hA hB).eval w = some (ovBHat j) :=
    fun j => ⟨_, (PDFA.mem_reaching _).mp (ovCoreDFA_bHat_reaching_010 A B hA hB j)⟩
  have hReachHA : ∃ w, (ovCoreDFA A B hA hB).eval w = some (ovHA hA) := by
    obtain ⟨w, hw⟩ := hReachA0 ⟨0, hA⟩
    refine ⟨w ++ ovMinWord A B (ovAHat ⟨0, hA⟩), ?_⟩
    rw [PDFA.eval_append_eq_some]
    exact ⟨ovAHat ⟨0, hA⟩, hw, ovMinWord_evalFrom_vecA A B hA hB ⟨0, hA⟩ ⟨0, Nat.zero_lt_succ _⟩⟩
  have hReachHB : ∃ w, (ovCoreDFA A B hA hB).eval w = some (ovHB hB) := by
    obtain ⟨w, hw⟩ := hReachB0 ⟨0, hB⟩
    refine ⟨w ++ ovMinWord A B (ovBHat ⟨0, hB⟩), ?_⟩
    rw [PDFA.eval_append_eq_some]
    exact ⟨ovBHat ⟨0, hB⟩, hw, ovMinWord_evalFrom_vecB A B hA hB ⟨0, hB⟩ ⟨0, Nat.zero_lt_succ _⟩⟩
  cases s with
  | start => exact ⟨[], by simp [PDFA.mem_reaching, PDFA.eval_nil]⟩
  | entA len val hlen hval =>
    refine ⟨.zero :: ovBinWord len val, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_eq_some_iff]
    refine ⟨.start, rfl, ?_⟩
    rw [PDFA.evalFrom_cons]
    have h0 : (ovCoreDFA A B hA hB).step .start .zero =
        some (.entA 0 0 (ovK_pos _ _) (by simpa using hA)) := rfl
    rw [h0, Option.bind_some]
    exact evalFrom_entA_prefix A B hA hB len val hlen hval
  | entALeaf i => exact ⟨_, (PDFA.mem_reaching _).mpr (hAleaf i)⟩
  | entAP i =>
    refine ⟨(.zero :: ovBinWord (ovK A.length B.length) i.1) ++ [.zero], ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨.entALeaf i, hAleaf i, rfl⟩
  | entAQ i =>
    refine ⟨(.zero :: ovBinWord (ovK A.length B.length) i.1) ++ [.one], ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨.entALeaf i, hAleaf i, rfl⟩
  | entAZ i =>
    refine ⟨(.zero :: ovBinWord (ovK A.length B.length) i.1) ++ [.zero, .zero], ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨.entALeaf i, hAleaf i, rfl⟩
  | entB len val hlen hval =>
    refine ⟨.one :: ovBinWord len val, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_eq_some_iff]
    refine ⟨.start, rfl, ?_⟩
    rw [PDFA.evalFrom_cons]
    have h0 : (ovCoreDFA A B hA hB).step .start .one =
        some (.entB 0 0 (ovK_pos _ _) (by simpa using hB)) := rfl
    rw [h0, Option.bind_some]
    exact evalFrom_entB_prefix A B hA hB len val hlen hval
  | entBLeaf j => exact ⟨_, (PDFA.mem_reaching _).mpr (hBleaf j)⟩
  | entBP j =>
    refine ⟨(.one :: ovBinWord (ovK A.length B.length) j.1) ++ [.zero], ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨.entBLeaf j, hBleaf j, rfl⟩
  | entBZ j =>
    refine ⟨(.one :: ovBinWord (ovK A.length B.length) j.1) ++ [.zero, .one], ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨.entBLeaf j, hBleaf j, rfl⟩
  | vecA i r =>
    obtain ⟨w, hw⟩ := hReachA0 i
    refine ⟨w ++ List.replicate r.1 .zero, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨ovAHat i, hw, by
      simpa [ovAHat_eq_vecA] using evalFrom_vecA_zeros_step A B hA hB i 0 r.1 (by omega)⟩
  | revA h val hh hval1 hval2 =>
    obtain ⟨w, hw⟩ := hReachA0 ⟨val, hval1⟩
    refine ⟨w ++ List.replicate (OV.dim (A, B)) .zero ++ [.hash] ++
        List.replicate (ovK A.length B.length - h) .zero, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    refine ⟨.revA (ovK A.length B.length) val le_rfl hval1 (lt_two_pow_ovK_left hval1), ?_,
      evalFrom_revA_zeros A B hA hB h val hh hval1 hval2⟩
    rw [PDFA.eval_append_eq_some]
    refine ⟨.vecA ⟨val, hval1⟩ ⟨OV.dim (A, B), Nat.lt_succ_self _⟩, ?_, by
      simp [PDFA.evalFrom_cons]⟩
    rw [PDFA.eval_append_eq_some]
    exact ⟨ovAHat ⟨val, hval1⟩, hw, by
      simpa [ovAHat_eq_vecA] using
        evalFrom_vecA_zeros A B hA hB ⟨val, hval1⟩ ⟨0, Nat.zero_lt_succ _⟩⟩
  | sepA2 =>
    obtain ⟨w, hw⟩ := hReachHA
    refine ⟨w ++ [.hash], ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨ovHA hA, hw, rfl⟩
  | fwdA len val hlen hval =>
    obtain ⟨w, hw⟩ := hReachHA
    refine ⟨w ++ [.hash, .hash] ++ ovBinWord len val, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    refine ⟨.fwdA 0 0 (ovK_pos _ _) (by simpa using hA), ?_,
      evalFrom_fwdA_prefix A B hA hB len val hlen hval⟩
    rw [PDFA.eval_append_eq_some]
    exact ⟨ovHA hA, hw, rfl⟩
  | tailA i t =>
    obtain ⟨w, hw⟩ := hReachHA
    refine ⟨w ++ [.hash, .hash] ++ ovBinWord (ovK A.length B.length) i.1 ++
        tailAWord (ovK A.length B.length) 0 t.1, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    refine ⟨.tailA i ⟨0, by omega⟩, ?_, ?_⟩
    · rw [PDFA.eval_append_eq_some]
      refine ⟨.fwdA 0 0 (ovK_pos _ _) (by simpa using hA), ?_, ?_⟩
      · rw [PDFA.eval_append_eq_some]; exact ⟨ovHA hA, hw, rfl⟩
      · have hlt := lt_two_pow_ovK_left (n₂ := B.length) i.2
        have h := evalFrom_fwdA_to_tail A B hA hB i (ovK A.length B.length) le_rfl (ovK_pos _ _)
        simpa [Nat.sub_self, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt] using h
    · simpa using evalFrom_tailA_step A B hA hB i 0 t.1 (by omega)
        (tailAWord (ovK A.length B.length) 0 t.1) (tailAWord_length ..)
        (tailAWord_getElem_isHash (ovK A.length B.length) 0 t.1)
  | vecB j r =>
    obtain ⟨w, hw⟩ := hReachB0 j
    refine ⟨w ++ List.replicate r.1 .one, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    exact ⟨ovBHat j, hw, by
      simpa [ovBHat_eq_vecB] using evalFrom_vecB_ones_step A B hA hB j 0 r.1 (by omega)⟩
  | midB j t =>
    obtain ⟨w, hw⟩ := hReachB0 j
    refine ⟨w ++ List.replicate (OV.dim (A, B)) .one ++ [.hash] ++
        midBWord (ovK A.length B.length) 0 t.1, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    refine ⟨.midB j ⟨0, by omega⟩, ?_, ?_⟩
    · rw [PDFA.eval_append_eq_some]
      refine ⟨.vecB j ⟨OV.dim (A, B), Nat.lt_succ_self _⟩, ?_, by
        simp [PDFA.evalFrom_cons]⟩
      rw [PDFA.eval_append_eq_some]
      exact ⟨ovBHat j, hw, by
        simpa [ovBHat_eq_vecB] using evalFrom_vecB_ones A B hA hB j ⟨0, Nat.zero_lt_succ _⟩⟩
    · simpa using evalFrom_midB_step A B hA hB j 0 t.1 (by omega)
        (midBWord (ovK A.length B.length) 0 t.1) (midBWord_length ..)
        (midBWord_getElem_isHash (ovK A.length B.length) 0 t.1)
  | revB h val hh hval1 hval2 =>
    obtain ⟨w, hw⟩ := hReachB0 ⟨val, hval1⟩
    refine ⟨w ++ List.replicate (OV.dim (A, B)) .one ++ [.hash] ++
        midBWord (ovK A.length B.length) 0 (2 * ovK A.length B.length + 5) ++
        List.replicate (ovK A.length B.length - h) .zero, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    refine ⟨.revB (ovK A.length B.length) val le_rfl hval1 (lt_two_pow_ovK_right hval1), ?_,
      evalFrom_revB_zeros A B hA hB h val hh hval1 hval2⟩
    rw [PDFA.eval_append_eq_some]
    refine ⟨.midB ⟨val, hval1⟩ ⟨0, by omega⟩, ?_,
      evalFrom_midB_of_mask A B hA hB ⟨val, hval1⟩ ⟨0, by omega⟩ _ (by simp [midBWord_length])
        (fun s hs => by
          simpa [midBWord_length] using
            midBWord_getElem_isHash (ovK A.length B.length) 0 (2 * ovK A.length B.length + 5) s
              (by simpa [midBWord_length] using hs))⟩
    rw [PDFA.eval_append_eq_some]
    refine ⟨.vecB ⟨val, hval1⟩ ⟨OV.dim (A, B), Nat.lt_succ_self _⟩, ?_, by
      simp [PDFA.evalFrom_cons]⟩
    rw [PDFA.eval_append_eq_some]
    exact ⟨ovBHat ⟨val, hval1⟩, hw, by
      simpa [ovBHat_eq_vecB] using
        evalFrom_vecB_ones A B hA hB ⟨val, hval1⟩ ⟨0, Nat.zero_lt_succ _⟩⟩
  | sepB4 t =>
    obtain ⟨w, hw⟩ := hReachHB
    refine ⟨w ++ List.replicate (t.1 + 1) .hash, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    refine ⟨ovHB hB, hw, ?_⟩
    fin_cases t <;> rfl
  | fwdB len val hlen hval =>
    obtain ⟨w, hw⟩ := hReachHB
    refine ⟨w ++ [.hash, .hash, .hash, .hash] ++ ovBinWord len val, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    refine ⟨.fwdB 0 0 (ovK_pos _ _) (by simpa using hB), ?_,
      evalFrom_fwdB_prefix A B hA hB len val hlen hval⟩
    rw [PDFA.eval_append_eq_some]
    exact ⟨ovHB hB, hw, rfl⟩
  | sepB5 j t =>
    obtain ⟨w, hw⟩ := hReachHB
    refine ⟨w ++ [.hash, .hash, .hash, .hash] ++ ovBinWord (ovK A.length B.length) j.1 ++
        List.replicate t.1 .hash, ?_⟩
    rw [PDFA.mem_reaching, PDFA.eval_append_eq_some]
    refine ⟨.sepB5 j ⟨0, by omega⟩, ?_, ?_⟩
    · rw [PDFA.eval_append_eq_some]
      refine ⟨.fwdB 0 0 (ovK_pos _ _) (by simpa using hB), ?_, ?_⟩
      · rw [PDFA.eval_append_eq_some]; exact ⟨ovHB hB, hw, rfl⟩
      · have hlt := lt_two_pow_ovK_right (n₁ := A.length) j.2
        have h := evalFrom_fwdB_to_sepB5 A B hA hB j (ovK A.length B.length) le_rfl (ovK_pos _ _)
        simpa [Nat.sub_self, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt] using h
    · fin_cases t <;> rfl

private theorem ovHA_accepts_cycle_ne_ovHB :
    let w := [.hash] ++ ovMinWord A B .sepA2
    w ∈ (ovCoreDFA A B hA hB).acceptsFrom (ovHA hA) ∧
      w ∉ (ovCoreDFA A B hA hB).acceptsFrom (ovHB hB) := by
  dsimp only
  constructor
  · rw [PDFA.mem_acceptsFrom]
    refine ⟨ovHA hA, ?_, mem_ovCoreDFA_accept_iff.mpr (Or.inl rfl)⟩
    rw [PDFA.evalFrom_append]
    have h0 : (ovCoreDFA A B hA hB).evalFrom (ovHA hA) [.hash] = some .sepA2 := rfl
    rw [h0, Option.bind_some]
    simpa [ovIsSideB] using ovMinWord_evalFrom A B hA hB .sepA2
  · intro hmem
    rcases (PDFA.mem_acceptsFrom _).mp hmem with ⟨q, hq, _⟩
    have hk := ovK_pos A.length B.length
    cases hk_eq : ovK A.length B.length with
    | zero => omega
    | succ k' =>
      simp only [ovMinWord, hk_eq, List.replicate_succ, List.cons_append, List.nil_append,
        PDFA.evalFrom_cons] at hq
      have h1 : (ovCoreDFA A B hA hB).step (ovHB hB) .hash = some (.sepB4 ⟨0, by omega⟩) := rfl
      have h2 : (ovCoreDFA A B hA hB).step (.sepB4 ⟨0, by omega⟩) .hash =
          some (.sepB4 ⟨1, by omega⟩) := rfl
      have h3 : (ovCoreDFA A B hA hB).step (.sepB4 ⟨1, by omega⟩) .zero = none := rfl
      rw [h1, Option.bind_some, h2, Option.bind_some, h3] at hq
      simp at hq

private theorem ovMin_invariants_eq
    {u v : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
    (h : (ovCoreDFA A B hA hB).acceptsFrom u = (ovCoreDFA A B hA hB).acceptsFrom v) :
    ovDistToF u = ovDistToF v ∧ ovIsSideB u = ovIsSideB v ∧
      ovHashCountToF u = ovHashCountToF v := by
  have hu_mem := ovMinWord_mem_acceptsFrom A B hA hB u
  have hv_mem := ovMinWord_mem_acceptsFrom A B hA hB v
  have hdu : ovDistToF v ≤ ovDistToF u := by
    rw [← ovMinWord_length A B u]
    exact ovDistToF_le_of_acceptsFrom A B hA hB (h ▸ hu_mem)
  have hdv : ovDistToF u ≤ ovDistToF v := by
    rw [← ovMinWord_length A B v]
    exact ovDistToF_le_of_acceptsFrom A B hA hB (h.symm ▸ hv_mem)
  have hdist : ovDistToF u = ovDistToF v := le_antisymm hdv hdu
  rcases (PDFA.mem_acceptsFrom _).mp (h ▸ hu_mem) with ⟨qv, hqv, hqv_acc⟩
  have hv_props := ovMinWord_props A B hA hB hqv hqv_acc
    (by rw [ovMinWord_length, hdist])
  have hu_props := ovMinWord_props A B hA hB (ovMinWord_evalFrom A B hA hB u)
    (by rw [mem_ovCoreDFA_accept_iff]; cases ovIsSideB u <;> simp)
    (ovMinWord_length A B u)
  have hhash : ovHashCountToF u = ovHashCountToF v :=
    hu_props.2.symm.trans hv_props.2
  have hside : ovIsSideB u = ovIsSideB v := by
    have ⟨hAacc, hBrej⟩ := ovHA_accepts_cycle_ne_ovHB A B hA hB
    have hiff : ovMinWord A B u ++ ([.hash] ++ ovMinWord A B .sepA2) ∈
          (ovCoreDFA A B hA hB).acceptsFrom u ↔
        ovMinWord A B u ++ ([.hash] ++ ovMinWord A B .sepA2) ∈
          (ovCoreDFA A B hA hB).acceptsFrom v := by rw [h]
    have hL : ovMinWord A B u ++ ([.hash] ++ ovMinWord A B .sepA2) ∈
        (ovCoreDFA A B hA hB).acceptsFrom u ↔ ovIsSideB u = false := by
      rw [PDFA.mem_acceptsFrom]
      have hev : ∀ q', (ovCoreDFA A B hA hB).evalFrom u
          (ovMinWord A B u ++ ([.hash] ++ ovMinWord A B .sepA2)) = some q' ↔
          (ovCoreDFA A B hA hB).evalFrom (if ovIsSideB u then ovHB hB else ovHA hA)
            ([.hash] ++ ovMinWord A B .sepA2) = some q' := fun q' => by
        rw [PDFA.evalFrom_append, ovMinWord_evalFrom A B hA hB u, Option.bind_some]
      simp only [hev]
      cases ovIsSideB u
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
        exact (PDFA.mem_acceptsFrom _).mp hAacc
      · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
        exact fun h => hBrej ((PDFA.mem_acceptsFrom _).mpr h)
    have hR : ovMinWord A B u ++ ([.hash] ++ ovMinWord A B .sepA2) ∈
        (ovCoreDFA A B hA hB).acceptsFrom v ↔ ovIsSideB v = false := by
      rw [PDFA.mem_acceptsFrom]
      have hev : ∀ q', (ovCoreDFA A B hA hB).evalFrom v
          (ovMinWord A B u ++ ([.hash] ++ ovMinWord A B .sepA2)) = some q' ↔
          (ovCoreDFA A B hA hB).evalFrom (if ovIsSideB v then ovHB hB else ovHA hA)
            ([.hash] ++ ovMinWord A B .sepA2) = some q' := fun q' => by
        rw [PDFA.evalFrom_append, hqv, Option.bind_some, hv_props.1]
      simp only [hev]
      cases ovIsSideB v
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]
        exact (PDFA.mem_acceptsFrom _).mp hAacc
      · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
        exact fun h => hBrej ((PDFA.mem_acceptsFrom _).mpr h)
    rw [hL, hR] at hiff
    cases huB : ovIsSideB u <;> cases hvB : ovIsSideB v <;> simp_all
  exact ⟨hdist, hside, hhash⟩

private theorem noHash_ovBinWord (h val : ℕ) :
    ∀ c ∈ ovBinWord h val, c ≠ .hash := by
  intro c hc hEq
  subst hEq
  have hmem : true ∈ (ovBinWord h val).map OVAlpha.isHash :=
    List.mem_map.mpr ⟨.hash, hc, rfl⟩
  rw [ovBinWord_noHash] at hmem
  exact Bool.false_ne_true (List.eq_of_mem_replicate hmem).symm

private theorem eq_of_revA_accepts_ovBinWord {i₁ i₂ : Fin A.length}
    (h : ovBinWord (ovK A.length B.length) i₁.1 ∈ (ovCoreDFA A B hA hB).acceptsFrom
      (.revA (ovK A.length B.length) i₂.1 le_rfl i₂.2 (lt_two_pow_ovK_left i₂.2))) :
    i₁ = i₂ := by
  rcases (PDFA.mem_acceptsFrom _).mp h with ⟨q, hq, hacc⟩
  have hp := ovMinWord_props A B hA hB hq hacc (by simp [ovBinWord_length, ovDistToF])
  simp only [ovIsSideB, Bool.false_eq_true, ↓reduceIte] at hp
  rw [hp.1] at hq
  have heq := (evalFrom_revA_eq_hA_iff A B hA hB (noHash_ovBinWord _ _)).mp hq
  exact Fin.ext (ovBinWord_injective (lt_two_pow_ovK_left i₁.2) (lt_two_pow_ovK_left i₂.2) heq)

private theorem eq_of_revB_accepts_ovBinWord {j₁ j₂ : Fin B.length}
    (h : ovBinWord (ovK A.length B.length) j₁.1 ∈ (ovCoreDFA A B hA hB).acceptsFrom
      (.revB (ovK A.length B.length) j₂.1 le_rfl j₂.2 (lt_two_pow_ovK_right j₂.2))) :
    j₁ = j₂ := by
  rcases (PDFA.mem_acceptsFrom _).mp h with ⟨q, hq, hacc⟩
  have hp := ovMinWord_props A B hA hB hq hacc (by simp [ovBinWord_length, ovDistToF])
  simp only [ovIsSideB, ↓reduceIte] at hp
  rw [hp.1] at hq
  have heq := (evalFrom_revB_eq_hB_iff A B hA hB (noHash_ovBinWord _ _)).mp hq
  exact Fin.ext (ovBinWord_injective (lt_two_pow_ovK_right j₁.2) (lt_two_pow_ovK_right j₂.2) heq)

private theorem tailAHashesLeft_bounds (k t : ℕ) (ht : t < 2 * k + 12) :
    1 ≤ tailAHashesLeft k t ∧ tailAHashesLeft k t ≤ 12 := by
  unfold tailAHashesLeft
  split_ifs <;> omega

private theorem midBHashesLeft_bounds (k t : ℕ) (ht : t < 2 * k + 5) :
    1 ≤ midBHashesLeft k t ∧ midBHashesLeft k t ≤ 5 := by
  unfold midBHashesLeft
  split_ifs <;> omega

/-- `ovCoreDFA` is a minimum trimmed partial DFA (`main.tex:589`). -/
theorem ovCoreDFA_isMinimalTrimmed : (ovCoreDFA A B hA hB).IsMinimalTrimmed := by
  refine ⟨ovCoreDFA_isTrimmed A B hA hB, fun u v huv => ?_⟩
  have hk := ovK_pos A.length B.length
  rcases ovMin_invariants_eq A B hA hB huv with ⟨hdist, hside, hhash⟩
  have hu_in_v : ovMinWord A B u ∈ (ovCoreDFA A B hA hB).acceptsFrom v :=
    huv ▸ ovMinWord_mem_acceptsFrom A B hA hB u
  have hprefix_A : ∀ {s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
      {pre : List OVAlpha} {i₁ i₂ : Fin A.length},
      (ovCoreDFA A B hA hB).evalFrom s pre =
        some (.revA (ovK A.length B.length) i₂.1 le_rfl i₂.2 (lt_two_pow_ovK_left i₂.2)) →
      pre ++ ovBinWord (ovK A.length B.length) i₁.1 ∈ (ovCoreDFA A B hA hB).acceptsFrom s →
      i₁ = i₂ := by
    intro s pre i₁ i₂ hpre hmem
    rcases (PDFA.mem_acceptsFrom _).mp hmem with ⟨q, hq, hacc⟩
    rw [PDFA.evalFrom_append, hpre, Option.bind_some] at hq
    exact eq_of_revA_accepts_ovBinWord A B hA hB ((PDFA.mem_acceptsFrom _).mpr ⟨q, hq, hacc⟩)
  have hprefix_B : ∀ {s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
      {pre : List OVAlpha} {j₁ j₂ : Fin B.length},
      (ovCoreDFA A B hA hB).evalFrom s pre =
        some (.revB (ovK A.length B.length) j₂.1 le_rfl j₂.2 (lt_two_pow_ovK_right j₂.2)) →
      pre ++ ovBinWord (ovK A.length B.length) j₁.1 ∈ (ovCoreDFA A B hA hB).acceptsFrom s →
      j₁ = j₂ := by
    intro s pre j₁ j₂ hpre hmem
    rcases (PDFA.mem_acceptsFrom _).mp hmem with ⟨q, hq, hacc⟩
    rw [PDFA.evalFrom_append, hpre, Option.bind_some] at hq
    exact eq_of_revB_accepts_ovBinWord A B hA hB ((PDFA.mem_acceptsFrom _).mpr ⟨q, hq, hacc⟩)
  have hvecA_to_revA : ∀ (i : Fin A.length) (r : Fin (OV.dim (A, B) + 1)),
      (ovCoreDFA A B hA hB).evalFrom (.vecA i r)
        (List.replicate (OV.dim (A, B) - r.1) .zero ++ [.hash]) =
        some (.revA (ovK A.length B.length) i.1 le_rfl i.2 (lt_two_pow_ovK_left i.2)) := by
    intro i r
    rw [PDFA.evalFrom_append, evalFrom_vecA_zeros A B hA hB i r, Option.bind_some]
    simp [PDFA.evalFrom_cons]
  have hvecB_to_revB : ∀ (j : Fin B.length) (r : Fin (OV.dim (A, B) + 1)),
      (ovCoreDFA A B hA hB).evalFrom (.vecB j r)
        (List.replicate (OV.dim (A, B) - r.1) .one ++ [.hash] ++
          midBWord (ovK A.length B.length) 0 (2 * ovK A.length B.length + 5)) =
        some (.revB (ovK A.length B.length) j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2)) := by
    intro j r
    rw [PDFA.evalFrom_append, PDFA.evalFrom_append, evalFrom_vecB_ones A B hA hB j r,
      Option.bind_some]
    have hst : (ovCoreDFA A B hA hB).evalFrom (.vecB j ⟨OV.dim (A, B), Nat.lt_succ_self _⟩)
        [.hash] = some (.midB j ⟨0, by omega⟩) := by
      simp [PDFA.evalFrom_cons]
    rw [hst, Option.bind_some]
    exact evalFrom_midB_of_mask A B hA hB j ⟨0, by omega⟩ _ (by simp [midBWord_length])
      (fun s hs => by
        simpa [midBWord_length] using
          midBWord_getElem_isHash (ovK A.length B.length) 0 (2 * ovK A.length B.length + 5) s
            (by simpa [midBWord_length] using hs))
  have hsuf_A : ∀ {s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
      {pre : List OVAlpha} {i₁ i₂ : Fin A.length},
      (ovCoreDFA A B hA hB).evalFrom s pre = some (ovAHat i₂) →
      pre ++ ovMinWordA_suf (OV.dim (A, B)) (ovK A.length B.length) i₁.1 ∈
        (ovCoreDFA A B hA hB).acceptsFrom s → i₁ = i₂ := by
    intro s pre i₁ i₂ hpre hmem
    apply hprefix_A (pre := pre ++ (List.replicate (OV.dim (A, B)) .zero ++ [.hash]))
    · rw [PDFA.evalFrom_append, hpre, Option.bind_some]
      simpa [ovAHat_eq_vecA] using hvecA_to_revA i₂ ⟨0, Nat.zero_lt_succ _⟩
    · simpa [ovMinWordA_suf, List.append_assoc] using hmem
  have hsuf_B : ∀ {s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length)}
      {pre : List OVAlpha} {j₁ j₂ : Fin B.length},
      (ovCoreDFA A B hA hB).evalFrom s pre = some (ovBHat j₂) →
      pre ++ ovMinWordB_suf (OV.dim (A, B)) (ovK A.length B.length) j₁.1 ∈
        (ovCoreDFA A B hA hB).acceptsFrom s → j₁ = j₂ := by
    intro s pre j₁ j₂ hpre hmem
    apply hprefix_B (pre := pre ++
      (List.replicate (OV.dim (A, B)) .one ++ [.hash] ++
        midBWord (ovK A.length B.length) 0 (2 * ovK A.length B.length + 5)))
    · rw [PDFA.evalFrom_append, hpre, Option.bind_some]
      simpa [ovBHat_eq_vecB] using hvecB_to_revB j₂ ⟨0, Nat.zero_lt_succ _⟩
    · simpa [ovMinWordB_suf, List.append_assoc] using hmem
  have hbounds : ∀ s : OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length),
      match s with
      | .tailA _ t => 1 ≤ tailAHashesLeft (ovK A.length B.length) t.1 ∧
          tailAHashesLeft (ovK A.length B.length) t.1 ≤ 12
      | .midB _ t => 1 ≤ midBHashesLeft (ovK A.length B.length) t.1 ∧
          midBHashesLeft (ovK A.length B.length) t.1 ≤ 5
      | _ => True := by
    intro s
    cases s with
    | tailA _ t => exact tailAHashesLeft_bounds _ t.1 t.2
    | midB _ t => exact midBHashesLeft_bounds _ t.1 t.2
    | _ => trivial
  have hbu := hbounds u
  have hbv := hbounds v
  cases u <;> cases v
  all_goals
    simp only [ovIsSideB, reduceCtorEq] at hside
  all_goals
    try (simp only [ovDistToF, ovHashCountToF] at hdist hhash hbu hbv; omega)
  · rfl
  · rename_i len₁ val₁ hlen₁ hval₁ len₂ val₂ hlen₂ hval₂
    simp only [ovDistToF] at hdist
    have hlen_eq : len₁ = len₂ := by omega
    subst hlen_eq
    have hi := hsuf_A
      (pre := List.replicate (ovK A.length B.length - len₁) .zero ++ [.zero, .zero, .zero])
      (i₁ := ⟨val₁ * 2 ^ (ovK A.length B.length - len₁), hval₁⟩)
      (i₂ := ⟨val₂ * 2 ^ (ovK A.length B.length - len₁), hval₂⟩)
      (by
        rw [PDFA.evalFrom_append, evalFrom_entA_zeros A B hA hB len₁ val₂ hlen₂ hval₂,
          Option.bind_some]; rfl)
      (by simpa only [ovMinWord] using hu_in_v)
    have hval_eq : val₁ = val₂ :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (congrArg Fin.val hi)
    subst hval_eq; rfl
  · rename_i i₁ i₂
    have hi := hsuf_A (pre := [.zero, .zero, .zero]) (i₁ := i₁) (i₂ := i₂) rfl
      (by simpa only [ovMinWord] using hu_in_v)
    subst hi; rfl
  · rename_i i₁ i₂
    have hi := hsuf_A (pre := [.zero, .zero]) (i₁ := i₁) (i₂ := i₂) rfl
      (by simpa only [ovMinWord] using hu_in_v)
    subst hi; rfl
  · rename_i i₁ i₂
    rcases (PDFA.mem_acceptsFrom _).mp hu_in_v with ⟨q, hq, _⟩
    simp [ovMinWord, PDFA.evalFrom_cons] at hq
  · rename_i i₁ i₂
    rcases (PDFA.mem_acceptsFrom _).mp hu_in_v with ⟨q, hq, _⟩
    simp [ovMinWord, PDFA.evalFrom_cons] at hq
  · rename_i i₁ i₂
    have hi := hsuf_A (pre := [.one, .zero]) (i₁ := i₁) (i₂ := i₂) rfl
      (by simpa only [ovMinWord] using hu_in_v)
    subst hi; rfl
  · rename_i i₁ i₂
    have hi := hsuf_A (pre := [.zero]) (i₁ := i₁) (i₂ := i₂) rfl
      (by simpa only [ovMinWord] using hu_in_v)
    subst hi; rfl
  · rename_i len₁ val₁ hlen₁ hval₁ len₂ val₂ hlen₂ hval₂
    simp only [ovDistToF] at hdist
    have hlen_eq : len₁ = len₂ := by omega
    subst hlen_eq
    have hj := hsuf_B
      (pre := List.replicate (ovK A.length B.length - len₁) .zero ++ [.zero, .one, .zero])
      (j₁ := ⟨val₁ * 2 ^ (ovK A.length B.length - len₁), hval₁⟩)
      (j₂ := ⟨val₂ * 2 ^ (ovK A.length B.length - len₁), hval₂⟩)
      (by
        rw [PDFA.evalFrom_append, evalFrom_entB_zeros A B hA hB len₁ val₂ hlen₂ hval₂,
          Option.bind_some]; rfl)
      (by simpa only [ovMinWord] using hu_in_v)
    have hval_eq : val₁ = val₂ :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (congrArg Fin.val hj)
    subst hval_eq; rfl
  · rename_i j₁ j₂
    have hj := hsuf_B (pre := [.zero, .one, .zero]) (j₁ := j₁) (j₂ := j₂) rfl
      (by simpa only [ovMinWord] using hu_in_v)
    subst hj; rfl
  · rename_i j₁ j₂
    have hj := hsuf_B (pre := [.one, .zero]) (j₁ := j₁) (j₂ := j₂) rfl
      (by simpa only [ovMinWord] using hu_in_v)
    subst hj; rfl
  · rename_i j₁ j₂
    have hj := hsuf_B (pre := [.zero]) (j₁ := j₁) (j₂ := j₂) rfl
      (by simpa only [ovMinWord] using hu_in_v)
    subst hj; rfl
  · rename_i i₁ r₁ i₂ r₂
    simp only [ovDistToF] at hdist
    have hr : r₁ = r₂ := Fin.ext (by omega)
    subst hr
    have hi := hprefix_A (hvecA_to_revA i₂ r₁) (by simpa only [ovMinWord] using hu_in_v)
    subst hi; rfl
  · rename_i h₁ val₁ hh₁ hv1₁ hv2₁ h₂ val₂ hh₂ hv1₂ hv2₂
    simp only [ovDistToF] at hdist
    subst hdist
    rcases (PDFA.mem_acceptsFrom _).mp hu_in_v with ⟨q, hq, hacc⟩
    have hp := ovMinWord_props A B hA hB hq hacc (by simp [ovMinWord, ovBinWord_length, ovDistToF])
    simp only [ovIsSideB, Bool.false_eq_true, ↓reduceIte] at hp
    rw [hp.1] at hq
    have heq := (evalFrom_revA_eq_hA_iff A B hA hB (noHash_ovBinWord _ _)).mp hq
    have hveq := ovBinWord_injective hv2₁ hv2₂ heq
    subst hveq; rfl
  · rfl
  · rename_i len₁ val₁ hlen₁ hval₁ len₂ val₂ hlen₂ hval₂
    simp only [ovDistToF] at hdist
    have hlen_eq : len₁ = len₂ := by omega
    subst hlen_eq
    have hi := hsuf_A
      (pre := List.replicate (ovK A.length B.length - len₁) .zero ++
        tailAWord (ovK A.length B.length) 0 (2 * ovK A.length B.length + 12))
      (i₁ := ⟨val₁ * 2 ^ (ovK A.length B.length - len₁), hval₁⟩)
      (i₂ := ⟨val₂ * 2 ^ (ovK A.length B.length - len₁), hval₂⟩)
      (by
        rw [PDFA.evalFrom_append, evalFrom_fwdA_zeros A B hA hB len₁ val₂ hlen₂ hval₂,
          Option.bind_some]
        exact evalFrom_tailA_of_mask A B hA hB _ ⟨0, by omega⟩ _ (by simp [tailAWord_length])
          (fun s hs => by
            simpa [tailAWord_length] using
              tailAWord_getElem_isHash (ovK A.length B.length) 0 (2 * ovK A.length B.length + 12) s
                (by simpa [tailAWord_length] using hs)))
      (by simpa only [ovMinWord] using hu_in_v)
    have hval_eq : val₁ = val₂ :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (congrArg Fin.val hi)
    subst hval_eq; rfl
  · rename_i i₁ t₁ i₂ t₂
    simp only [ovDistToF] at hdist
    have ht : t₁ = t₂ := Fin.ext (by omega)
    subst ht
    have hi := hsuf_A
      (pre := tailAWord (ovK A.length B.length) t₁.1 (2 * ovK A.length B.length + 12 - t₁.1))
      (i₁ := i₁) (i₂ := i₂)
      (evalFrom_tailA_of_mask A B hA hB i₂ t₁ _ (tailAWord_length ..)
        (fun s hs => by
          simpa [tailAWord_length] using
            tailAWord_getElem_isHash (ovK A.length B.length) t₁.1
              (2 * ovK A.length B.length + 12 - t₁.1) s (by simpa [tailAWord_length] using hs)))
      (by simpa only [ovMinWord] using hu_in_v)
    subst hi; rfl
  · rename_i j₁ r₁ j₂ r₂
    simp only [ovDistToF] at hdist
    have hr : r₁ = r₂ := Fin.ext (by omega)
    subst hr
    have hj := hprefix_B (hvecB_to_revB j₂ r₁) (by simpa only [ovMinWord] using hu_in_v)
    subst hj; rfl
  · rename_i j₁ t₁ j₂ t₂
    simp only [ovDistToF] at hdist
    have ht : t₁ = t₂ := Fin.ext (by omega)
    subst ht
    have hpre : (ovCoreDFA A B hA hB).evalFrom (.midB j₂ t₁)
        (midBWord (ovK A.length B.length) t₁.1 (2 * ovK A.length B.length + 5 - t₁.1)) =
        some (.revB (ovK A.length B.length) j₂.1 le_rfl j₂.2 (lt_two_pow_ovK_right j₂.2)) :=
      evalFrom_midB_of_mask A B hA hB j₂ t₁ _ (midBWord_length ..)
        (fun s hs => by
          simpa [midBWord_length] using
            midBWord_getElem_isHash (ovK A.length B.length) t₁.1
              (2 * ovK A.length B.length + 5 - t₁.1) s (by simpa [midBWord_length] using hs))
    have hj := hprefix_B hpre (by simpa only [ovMinWord] using hu_in_v)
    subst hj; rfl
  · rename_i h₁ val₁ hh₁ hv1₁ hv2₁ h₂ val₂ hh₂ hv1₂ hv2₂
    simp only [ovDistToF] at hdist
    subst hdist
    rcases (PDFA.mem_acceptsFrom _).mp hu_in_v with ⟨q, hq, hacc⟩
    have hp := ovMinWord_props A B hA hB hq hacc (by simp [ovMinWord, ovBinWord_length, ovDistToF])
    simp only [ovIsSideB, ↓reduceIte] at hp
    rw [hp.1] at hq
    have heq := (evalFrom_revB_eq_hB_iff A B hA hB (noHash_ovBinWord _ _)).mp hq
    have hveq := ovBinWord_injective hv2₁ hv2₂ heq
    subst hveq; rfl
  · rename_i t₁ t₂
    simp only [ovDistToF] at hdist
    have ht : t₁ = t₂ := Fin.ext (by omega)
    subst ht; rfl
  · rename_i len₁ val₁ hlen₁ hval₁ len₂ val₂ hlen₂ hval₂
    simp only [ovDistToF] at hdist
    have hlen_eq : len₁ = len₂ := by omega
    subst hlen_eq
    have hj := hsuf_B
      (pre := List.replicate (ovK A.length B.length - len₁) .zero ++ List.replicate 5 .hash)
      (j₁ := ⟨val₁ * 2 ^ (ovK A.length B.length - len₁), hval₁⟩)
      (j₂ := ⟨val₂ * 2 ^ (ovK A.length B.length - len₁), hval₂⟩)
      (by
        rw [PDFA.evalFrom_append, evalFrom_fwdB_zeros A B hA hB len₁ val₂ hlen₂ hval₂,
          Option.bind_some]
        simpa using evalFrom_sepB5 A B hA hB _ ⟨0, by omega⟩)
      (by simpa only [ovMinWord] using hu_in_v)
    have hval_eq : val₁ = val₂ :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (congrArg Fin.val hj)
    subst hval_eq; rfl
  · rename_i j₁ t₁ j₂ t₂
    simp only [ovDistToF] at hdist
    have ht : t₁ = t₂ := Fin.ext (by omega)
    subst ht
    have hj := hsuf_B (pre := List.replicate (5 - t₁.1) .hash) (j₁ := j₁) (j₂ := j₂)
      (evalFrom_sepB5 A B hA hB j₂ t₁)
      (by simpa only [ovMinWord] using hu_in_v)
    subst hj; rfl

end Minimality

end Papers.arxiv_2504_19537
