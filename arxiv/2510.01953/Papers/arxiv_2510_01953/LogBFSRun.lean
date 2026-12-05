module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.LogBFS

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4, Part 1: Multi-Round Log-BFS Execution & Logarithmic `Qic` Lower Bound

This module completes the proof of **Theorem 4, Part 1** (`thm:qic_hard_sat` item 1):
* `isQuantum_of_exists_uniform_logBFS`: if `(encCNF '' SAT)` admits a logarithmic fixed-gap
  upper bound `QicTimeBoundedWithGap ... ≤ C * log |x|` for all sufficiently long satisfiable
  CNFs, then `(encCNF '' SAT) ∈ BQP encBits`.
* `SAT_mem_BQP_of_qicWithGap_le_log`: wrapper returning `SAT ∈ BQP encCNF`.
* `qicWithGap_sat_omega_log_of_not_NP_subset_BQP`: if `NP ⊈ BQP`, then for every constant `C`,
  polynomial-time bound `t`, and gap `ε₀ > 0`, infinitely many CNF formulas `φ` satisfy
  `C * Nat.log 2 (encCNF φ).length < QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ)`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

private theorem computableInPolyTime_evalListMem {α : Type} {enc : α ↪ List Bool}
    (xs : List (List Bool)) {y : α → List Bool} (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => decide (y a ∈ xs)) enc encBool := by
  induction xs with
  | nil => exact (ComputableInPolyTime.const (encOut := encBool) false).of_enc_eq fun _ => by simp
  | cons u us ih =>
    have heq : ComputableInPolyTime (fun a => decide (y a = u)) enc encBool :=
      hy.decide_eq' (.const u)
    exact (ComputableInPolyTime.bool_or.comp (heq.prod ih)).of_enc_eq fun a =>
      congrArg encBool (by simp [Function.comp_apply, List.mem_cons])

private lemma getElem_flatMap_uniform {α β γ : Type*} (cands : List β) (k : ℕ)
    (hc : cands.length = k) (f : α → β → γ)
    (ps : List α) {p0 : ℕ} (hp0 : p0 < ps.length) {j0 : ℕ} (hj0 : j0 < k) :
    (ps.flatMap fun P => cands.map fun cand => f P cand)[p0 * k + j0]'(by
      simp only [List.length_flatMap, List.length_map, hc, List.map_const',
        List.sum_replicate, smul_eq_mul]; nlinarith) =
      f (ps[p0]'hp0) (cands[j0]'(hc.symm ▸ hj0)) := by
  induction ps generalizing p0 with
  | nil => cases hp0
  | cons P0 ps ih =>
    cases p0 with
    | zero => simp [List.getElem_append_left, hj0, hc]
    | succ p0 =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : cands.length ≤ (p0 + 1) * k + j0 := by rw [hc, Nat.succ_mul]; omega
      rw [List.getElem_append_right (by simpa [List.length_map] using hge)]
      have heq_idx : (p0 + 1) * k + j0 - (cands.map fun cand => f P0 cand).length =
          p0 * k + j0 := by rw [List.length_map, hc, Nat.succ_mul]; omega
      simpa only [heq_idx] using ih (Nat.succ_lt_succ_iff.mp hp0)

section LogBFSHelpers

private abbrev bfsS (C n : ℕ) : ℕ := logProgsLen C n
private abbrev bfsStateLen (C n : ℕ) : ℕ := bfsS C n * n
private abbrev bfsQ (C n : ℕ) : ℕ := bfsS C n * (2 * bfsS C n)
private abbrev bfsM (n : ℕ) : ℕ := satPadLen n
private abbrev bfsK (t : ℕ → ℕ) (n : ℕ) : ℕ := t (bfsM n)
private abbrev bfsW (t : ℕ → ℕ) (n : ℕ) : ℕ := max 2 (bfsM n + bfsK t n)
private abbrev bfsBase (t : ℕ → ℕ) (n : ℕ) : ℕ := scBase (bfsW t n) (bfsK t n)
private noncomputable abbrev bfsKRep (δ₀ : ℝ) : ℕ := Nat.ceil (1 / (2 * δ₀ ^ 2))
private noncomputable abbrev bfsR (C : ℕ) (δ₀ : ℝ) (n : ℕ) : ℕ :=
  bfsKRep δ₀ * (Nat.log 2 (bfsQ C n * (n + 1)) + 7)
private noncomputable abbrev bfsW0 (C : ℕ) (t : ℕ → ℕ) (δ₀ : ℝ) (n : ℕ) : ℕ :=
  simQueryWidth (bfsW t n) (bfsK t n) (bfsR C δ₀ n)
private abbrev bfsInW (C n : ℕ) : ℕ := 2 * n + bfsStateLen C n
private abbrev bfsSelInW (C n : ℕ) : ℕ := bfsInW C n + 2 * bfsQ C n

private lemma bfsS_pos (C n : ℕ) : 0 < bfsS C n := by
  dsimp only [bfsS]; rw [logProgsLen_eq, logProgs_eq]; exact length_allEnumBitsLe_pos _

private lemma bfsQ_pos (C n : ℕ) : 0 < bfsQ C n :=
  Nat.mul_pos (bfsS_pos C n) (by have := bfsS_pos C n; omega)

private lemma bfsBase_pos (t : ℕ → ℕ) (n : ℕ) : 0 < bfsBase t n := by
  have := simWidth_pos (bfsW t n) (bfsK t n); simp only [bfsBase, scBase_eq, bfsW]; omega

private lemma bfsBase_le_w0 (C : ℕ) (t : ℕ → ℕ) (δ₀ : ℝ) (n : ℕ) :
    bfsBase t n ≤ bfsW0 C t δ₀ n := by
  have h1 := Nat.le_mul_of_pos_left (simWidth (bfsW t n) (bfsK t n))
    (show 0 < 2 * bfsR C δ₀ n + 1 by omega)
  simp only [bfsW0, simQueryWidth_eq, Amplify.width, Amplify.base] at *
  exact (scBase_le_simWidth _ _).trans (by omega)

private lemma bfsW0_pos (C : ℕ) (t : ℕ → ℕ) (δ₀ : ℝ) (n : ℕ) : 0 < bfsW0 C t δ₀ n :=
  lt_of_lt_of_le (bfsBase_pos t n) (bfsBase_le_w0 C t δ₀ n)

private structure LogBFSCircs (C : ℕ) (t : ℕ → ℕ) where
  prepCirc : (a : ℕ) → Circuits.Circuit signature (bfsInW C a) (bfsQ C a * bfsBase t a)
  hprepCode : ComputableInPolyTime (fun a => (prepCirc a).code) encUnary encCode
  hprepEval : ∀ a (x : Fin (bfsInW C a) → Bool) (j : Fin (bfsQ C a * bfsBase t a)),
    (prepCirc a).eval interpretation x j = (bfsPrepFn C t a (List.ofFn x)).getD j.1 false
  selCirc : (a : ℕ) → Circuits.Circuit signature (bfsSelInW C a) (bfsStateLen C a)
  hselCode : ComputableInPolyTime (fun a => (selCirc a).code) encUnary encCode
  hselEval : ∀ a (x : Fin (bfsSelInW C a) → Bool) (j : Fin (bfsStateLen C a)),
    (selCirc a).eval interpretation x j = (bfsSelFn C a (List.ofFn x)).getD j.1 false
  finCirc : (a : ℕ) → Circuits.Circuit signature (a + bfsStateLen C a) 1
  hfinCode : ComputableInPolyTime (fun a => (finCirc a).code) encUnary encCode
  hfinEval : ∀ a (x : Fin (a + bfsStateLen C a) → Bool) (j : Fin 1),
    (finCirc a).eval interpretation x j = (bfsFinalFn C a (List.ofFn x)).getD j.1 false

private lemma computableInPolyTime_bfsS (C : ℕ) :
    ComputableInPolyTime (bfsS C) encUnary encUnary := computableInPolyTime_logProgsLen C
private lemma computableInPolyTime_bfsStateLen (C : ℕ) :
    ComputableInPolyTime (bfsStateLen C) encUnary encUnary :=
  (computableInPolyTime_bfsS C).unary_mul' .id'
private lemma computableInPolyTime_bfsQ (C : ℕ) :
    ComputableInPolyTime (bfsQ C) encUnary encUnary :=
  (computableInPolyTime_bfsS C).unary_mul'
    ((ComputableInPolyTime.const 2).unary_mul' (computableInPolyTime_bfsS C))
private lemma computableInPolyTime_bfsK {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (bfsK t) encUnary encUnary := ht.comp computableInPolyTime_satPadLen
private lemma computableInPolyTime_bfsW {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (bfsW t) encUnary encUnary := by
  have hsum := computableInPolyTime_satPadLen.unary_add' (computableInPolyTime_bfsK ht)
  have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hsum)
  exact (ComputableInPolyTime.ite' hlt hsum (.const 2)).of_enc_eq fun n => by
    by_cases h : 2 < bfsM n + bfsK t n
    · simp [bfsW, h, max_eq_right h.le]
    · simp [bfsW, h, max_eq_left (Nat.le_of_not_lt h)]
private lemma computableInPolyTime_bfsBase {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (bfsBase t) encUnary encUnary := by
  change ComputableInPolyTime (fun n => bfsW t n + bfsK t n * (3 * bfsW t n + 4)) encUnary encUnary
  exact (computableInPolyTime_bfsW ht).unary_add' ((computableInPolyTime_bfsK ht).unary_mul'
    (((ComputableInPolyTime.const 3).unary_mul' (computableInPolyTime_bfsW ht)).unary_add'
      (.const 4)))
private lemma computableInPolyTime_bfsR (C : ℕ) (δ₀ : ℝ) :
    ComputableInPolyTime (bfsR C δ₀) encUnary encUnary := by
  have hqn1 :=
    (computableInPolyTime_bfsQ C).unary_mul' (ComputableInPolyTime.id'.unary_add' (.const 1))
  have hlog := computableInPolyTime_natLog2 hqn1
    (fun n => Nat.mul_pos (bfsQ_pos C n) (Nat.succ_pos n))
  exact (ComputableInPolyTime.const (bfsKRep δ₀)).unary_mul' (hlog.unary_add' (.const 7))
private lemma computableInPolyTime_bfsW0 (C : ℕ) {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary) (δ₀ : ℝ) :
    ComputableInPolyTime (bfsW0 C t δ₀) encUnary encUnary :=
  computableInPolyTime_simQueryWidth (computableInPolyTime_bfsW ht)
    (computableInPolyTime_bfsK ht) (computableInPolyTime_bfsR C δ₀)
private lemma computableInPolyTime_bfsInW (C : ℕ) :
    ComputableInPolyTime (bfsInW C) encUnary encUnary :=
  ((ComputableInPolyTime.const 2).unary_mul' .id').unary_add' (computableInPolyTime_bfsStateLen C)
private lemma computableInPolyTime_bfsSelInW (C : ℕ) :
    ComputableInPolyTime (bfsSelInW C) encUnary encUnary :=
  (computableInPolyTime_bfsInW C).unary_add'
    ((ComputableInPolyTime.const 2).unary_mul' (computableInPolyTime_bfsQ C))

private noncomputable def mkLogBFSCircs (C : ℕ) (t : ℕ → ℕ)
    (ht : ComputableInPolyTime t encUnary encUnary) : LogBFSCircs C t := by
  classical
  have hp := CircuitValue.exists_uniformCircuitFamily (computableInPolyTime_bfsInW C)
    ((computableInPolyTime_bfsQ C).unary_mul' (computableInPolyTime_bfsBase ht))
    (computableInPolyTime_bfsPrepFn C ht)
  have hs := CircuitValue.exists_uniformCircuitFamily (computableInPolyTime_bfsSelInW C)
    (computableInPolyTime_bfsStateLen C) (computableInPolyTime_bfsSelFn C)
  have hf := CircuitValue.exists_uniformCircuitFamily
    (ComputableInPolyTime.id'.unary_add' (computableInPolyTime_bfsStateLen C)) (.const 1)
    (computableInPolyTime_bfsFinalFn C)
  exact
    { prepCirc := Classical.choose hp, hprepCode := (Classical.choose_spec hp).1
      hprepEval := fun a x j => by simpa using (Classical.choose_spec hp).2 a x j
      selCirc := Classical.choose hs, hselCode := (Classical.choose_spec hs).1
      hselEval := fun a x j => by simpa using (Classical.choose_spec hs).2 a x j
      finCirc := Classical.choose hf, hfinCode := (Classical.choose_spec hf).1
      hfinEval := fun a x j => by simpa using (Classical.choose_spec hf).2 a x j }

private def bfsZPrep {C : ℕ} {t : ℕ → ℕ} (cc : LogBFSCircs C t) (n : ℕ) : ℕ :=
  bfsInW C n + (cc.prepCirc n).code.1.length
private def bfsZSel {C : ℕ} {t : ℕ → ℕ} (cc : LogBFSCircs C t) (n : ℕ) : ℕ :=
  bfsSelInW C n + (cc.selCirc n).code.1.length
private def bfsZFin {C : ℕ} {t : ℕ → ℕ} (cc : LogBFSCircs C t) (n : ℕ) : ℕ :=
  (n + bfsStateLen C n) + (cc.finCirc n).code.1.length
private lemma bfsZPrep_poly {C : ℕ} {t : ℕ → ℕ} (cc : LogBFSCircs C t) :
    ComputableInPolyTime (bfsZPrep cc) encUnary encUnary :=
  (computableInPolyTime_bfsInW C).unary_add'
    ((ComputableInPolyTime.length_list encGate).comp cc.hprepCode.fst')
private lemma bfsZSel_poly {C : ℕ} {t : ℕ → ℕ} (cc : LogBFSCircs C t) :
    ComputableInPolyTime (bfsZSel cc) encUnary encUnary :=
  (computableInPolyTime_bfsSelInW C).unary_add'
    ((ComputableInPolyTime.length_list encGate).comp cc.hselCode.fst')
private lemma bfsZFin_poly {C : ℕ} {t : ℕ → ℕ} (cc : LogBFSCircs C t) :
    ComputableInPolyTime (bfsZFin cc) encUnary encUnary :=
  (ComputableInPolyTime.id'.unary_add' (computableInPolyTime_bfsStateLen C)).unary_add'
    ((ComputableInPolyTime.length_list encGate).comp cc.hfinCode.fst')

private noncomputable def bfsRoundFrame {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n : ℕ) : ℕ :=
  bfsStateLen C n + bfsZPrep cc n + 1 + bfsQ C n * bfsBase t n +
    2 * bfsQ C n * bfsW0 C t δ₀ n + bfsZSel cc n + 1
private noncomputable def bfsInOff {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : ℕ := n + k * bfsRoundFrame δ₀ cc n
private noncomputable def bfsRBase {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : ℕ := bfsInOff δ₀ cc n k + bfsStateLen C n
private noncomputable def bfsOutBuf {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : ℕ := bfsRBase δ₀ cc n k + bfsZPrep cc n + 1
private noncomputable def bfsO1 {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : ℕ := bfsOutBuf δ₀ cc n k + bfsQ C n * bfsBase t n
private noncomputable def bfsO2 {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : ℕ := bfsO1 δ₀ cc n k + bfsQ C n * bfsW0 C t δ₀ n
private noncomputable def bfsSelectIn {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : ℕ := bfsO2 δ₀ cc n k + bfsQ C n * bfsW0 C t δ₀ n
private noncomputable def bfsOutOff {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : ℕ := bfsSelectIn δ₀ cc n k + bfsZSel cc n + 1
private lemma bfsOutOff_eq {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t) (n k : ℕ) :
    bfsOutOff δ₀ cc n k = bfsInOff δ₀ cc n (k + 1) := by
  simp only [bfsOutOff, bfsSelectIn, bfsO2, bfsO1, bfsOutBuf, bfsRBase, bfsInOff, bfsRoundFrame]
  ring
private noncomputable def bfsFinOff {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n : ℕ) : ℕ := bfsInOff δ₀ cc n n + bfsStateLen C n
private noncomputable def bfsResBit {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n : ℕ) : ℕ := bfsFinOff δ₀ cc n + bfsZFin cc n + 1
private noncomputable def bfsWidthMain {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n : ℕ) : ℕ := bfsResBit δ₀ cc n + 1
private noncomputable def bfsRoundAt {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : List GateCode :=
  roundStepCodes n (bfsStateLen C n) (bfsInOff δ₀ cc n k) (bfsRBase δ₀ cc n k) k
    (bfsInW C n) (bfsZPrep cc n) (bfsOutBuf δ₀ cc n k) (bfsO1 δ₀ cc n k) (bfsO2 δ₀ cc n k)
    (bfsW0 C t δ₀ n) (bfsBase t n) (bfsQ C n) (bfsW t n) (bfsK t n) (bfsR C δ₀ n)
    (bfsSelectIn δ₀ cc n k) (bfsSelInW C n) (bfsZSel cc n) (bfsOutOff δ₀ cc n k)
    (cc.prepCirc n).code (cc.selCirc n).code
private noncomputable def bfsRoundsUpTo {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n k : ℕ) : List GateCode := (List.range k).flatMap (bfsRoundAt δ₀ cc n)
private noncomputable def bfsFinStage {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n : ℕ) : List GateCode :=
  copyRangeCodes 0 (bfsFinOff δ₀ cc n) n ++
    copyRangeCodes (bfsInOff δ₀ cc n n) (bfsFinOff δ₀ cc n + n) (bfsStateLen C n) ++
    (Reversible.codes (n + bfsStateLen C n) (bfsZFin cc n) (cc.finCirc n).code.1).map
      (shift (bfsFinOff δ₀ cc n)) ++
    [(false, bfsResBit δ₀ cc n,
      [bfsFinOff δ₀ cc n + Reversible.outQubit (bfsZFin cc n)
        ((cc.finCirc n).code.2.getD 0 0)])] ++
    swapCodes (bfsResBit δ₀ cc n)
private noncomputable def bfsGatesMain {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (n : ℕ) : List GateCode := bfsRoundsUpTo δ₀ cc n n ++ bfsFinStage δ₀ cc n
private lemma bfsRoundFrame_poly {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (bfsRoundFrame δ₀ cc) encUnary encUnary := by
  have t1 := (computableInPolyTime_bfsStateLen C).unary_add'
    (bfsZPrep_poly cc) |>.unary_add' (.const 1)
  have t2 := t1.unary_add'
    ((computableInPolyTime_bfsQ C).unary_mul' (computableInPolyTime_bfsBase ht))
  have t3 := t2.unary_add' (((ComputableInPolyTime.const 2).unary_mul'
    (computableInPolyTime_bfsQ C)).unary_mul' (computableInPolyTime_bfsW0 C ht δ₀))
  exact t3.unary_add' (bfsZSel_poly cc) |>.unary_add' (.const 1)
private lemma bfsFinOff_poly {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (bfsFinOff δ₀ cc) encUnary encUnary :=
  (ComputableInPolyTime.id'.unary_add'
    (ComputableInPolyTime.id'.unary_mul' (bfsRoundFrame_poly δ₀ cc ht))).unary_add'
    (computableInPolyTime_bfsStateLen C)
private lemma bfsResBit_poly {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (bfsResBit δ₀ cc) encUnary encUnary :=
  ((bfsFinOff_poly δ₀ cc ht).unary_add' (bfsZFin_poly cc)).unary_add' (.const 1)
private lemma bfsWidthMain_poly {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (bfsWidthMain δ₀ cc) encUnary encUnary :=
  (bfsResBit_poly δ₀ cc ht).unary_add' (.const 1)

private lemma mapShift_poly {α : Type} {enc : α ↪ List Bool}
    {gates : α → List GateCode} {off : α → ℕ}
    (hg : ComputableInPolyTime gates enc (encList encGateCode))
    (ho : ComputableInPolyTime off enc encUnary) :
    ComputableInPolyTime (fun a => (gates a).map (shift (off a))) enc (encList encGateCode) := by
  refine (ComputableInPolyTime.mapWithInput hg ?_).of_enc_eq fun _ => rfl
  have hq := ho.comp (.fst enc encGateCode)
  have gc := ComputableInPolyTime.snd enc encGateCode
  exact ((gc.fst').prod (((gc.snd'.fst').unary_add' hq).prod
    (ComputableInPolyTime.mapWithInput gc.snd'.snd'
      ((ComputableInPolyTime.snd _ _).unary_add' (hq.comp (.fst _ _)))))).of_enc_eq fun _ => rfl

private lemma bfsRoundAt_poly {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × ℕ => bfsRoundAt δ₀ cc p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  let encNN := encPair encUnary encUnary
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encNN encUnary := .fst _ _
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encNN encUnary := .snd _ _
  have hS_p := (computableInPolyTime_bfsStateLen C).comp hn
  have hQ_p := (computableInPolyTime_bfsQ C).comp hn
  have hb_p := (computableInPolyTime_bfsBase ht).comp hn
  have hw0_p := (computableInPolyTime_bfsW0 C ht δ₀).comp hn
  have hZp_p := (bfsZPrep_poly cc).comp hn
  have hZs_p := (bfsZSel_poly cc).comp hn
  have hinW_p := (computableInPolyTime_bfsInW C).comp hn
  have hinOff_p := hn.unary_add' (hk.unary_mul' ((bfsRoundFrame_poly δ₀ cc ht).comp hn))
  have hrBase_p := hinOff_p.unary_add' hS_p
  have houtBuf_p := (hrBase_p.unary_add' hZp_p).unary_add' (.const 1)
  have ho1_p := houtBuf_p.unary_add' (hQ_p.unary_mul' hb_p)
  have ho2_p := ho1_p.unary_add' (hQ_p.unary_mul' hw0_p)
  have hselIn_p := ho2_p.unary_add' (hQ_p.unary_mul' hw0_p)
  have houtOff_p := (hselIn_p.unary_add' hZs_p).unary_add' (.const 1)
  have hp_shift := mapShift_poly (Reversible.computableInPolyTime_codes hinW_p hZp_p
    (cc.hprepCode.fst'.comp hn)) hrBase_p
  have hs_shift := mapShift_poly (Reversible.computableInPolyTime_codes
    ((computableInPolyTime_bfsSelInW C).comp hn) hZs_p (cc.hselCode.fst'.comp hn)) hselIn_p
  have hc1 := computableInPolyTime_copyRangeCodes (.const 0) hrBase_p hn
  have hc2 := computableInPolyTime_unaryPrefixCodes (hrBase_p.unary_add' hn) hk
  have hc3 := computableInPolyTime_copyRangeCodes hinOff_p
    (hrBase_p.unary_add' ((ComputableInPolyTime.const 2).unary_mul' hn)) hS_p
  have hc4 := computableInPolyTime_revBufOutCodes hrBase_p hZp_p houtBuf_p
    (hQ_p.unary_mul' hb_p) (cc.hprepCode.snd'.comp hn)
  have hc5 := computableInPolyTime_copyBlocksCodes houtBuf_p ho1_p hw0_p hb_p hQ_p
  have hconf := computableInPolyTime_parCopiesCodes ho1_p hw0_p hQ_p
    (computableInPolyTime_simConfCodes ((computableInPolyTime_bfsW ht).comp hn)
      ((computableInPolyTime_bfsK ht).comp hn) ((computableInPolyTime_bfsR C δ₀).comp hn))
  have hc6 := computableInPolyTime_copyBlocksCodes houtBuf_p ho2_p hw0_p hb_p hQ_p
  have hans := computableInPolyTime_parCopiesCodes ho2_p hw0_p hQ_p
    (computableInPolyTime_simAnsCodes ((computableInPolyTime_bfsW ht).comp hn)
      ((computableInPolyTime_bfsK ht).comp hn) ((computableInPolyTime_bfsR C δ₀).comp hn))
  have hs1 := computableInPolyTime_copyRangeCodes hrBase_p hselIn_p hinW_p
  have hs2 := computableInPolyTime_gatherStrideCodes ho1_p hw0_p (hselIn_p.unary_add' hinW_p) hQ_p
  have hs3 := computableInPolyTime_gatherStrideCodes ho2_p hw0_p
    ((hselIn_p.unary_add' hinW_p).unary_add' hQ_p) hQ_p
  have hs4 := computableInPolyTime_revBufOutCodes hselIn_p hZs_p houtOff_p hS_p
    (cc.hselCode.snd'.comp hn)
  have hpre := ((((hc1.listAppend' hc2).listAppend' hc3).listAppend' hp_shift).listAppend'
    hc4).listAppend' hc5
  have hpost := (((hs1.listAppend' hs2).listAppend' hs3).listAppend' hs_shift).listAppend' hs4
  refine (((((hpre.listAppend' hconf).listAppend' hc6).listAppend' hans).listAppend'
    hpost)).of_enc_eq fun p => congrArg (encList encGateCode) ?_
  simp only [bfsRoundAt, roundStepCodes_eq, roundPreCodes_eq, roundPostCodes_eq,
    Function.comp_apply, bfsInOff, bfsRBase, bfsOutBuf, bfsO1, bfsO2, bfsSelectIn,
    bfsOutOff, List.append_assoc]

private lemma bfsGatesMain_poly {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (bfsGatesMain δ₀ cc) encUnary (encList encGateCode) := by
  have hrounds := ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp .id')
    (bfsRoundAt_poly δ₀ cc ht)
  have hfinStage : ComputableInPolyTime (bfsFinStage δ₀ cc) encUnary (encList encGateCode) := by
    have hfinOff := bfsFinOff_poly δ₀ cc ht
    have hZfin := bfsZFin_poly cc
    have hresBit := bfsResBit_poly δ₀ cc ht
    have hf1 := computableInPolyTime_copyRangeCodes (.const 0) hfinOff .id'
    have hf2 := computableInPolyTime_copyRangeCodes
      (ComputableInPolyTime.id'.unary_add'
        (ComputableInPolyTime.id'.unary_mul' (bfsRoundFrame_poly δ₀ cc ht)))
      (hfinOff.unary_add' .id') (computableInPolyTime_bfsStateLen C)
    have hf3 := mapShift_poly (Reversible.computableInPolyTime_codes
      (ComputableInPolyTime.id'.unary_add' (computableInPolyTime_bfsStateLen C))
      hZfin cc.hfinCode.fst') hfinOff
    have houtQ := hfinOff.unary_add' ((ComputableInPolyTime.binary_min_unary' hZfin
      (ComputableInPolyTime.listGetDWithInput cc.hfinCode.snd' (.const 0) 0)).of_enc_eq fun _ =>
        rfl)
    have hg0 : ComputableInPolyTime (fun n => [((false, bfsResBit δ₀ cc n,
        [bfsFinOff δ₀ cc n +
          Reversible.outQubit (bfsZFin cc n) ((cc.finCirc n).code.2.getD 0 0)]) : GateCode)])
        encUnary (encList encGateCode) :=
      (ComputableInPolyTime.cons encGateCode).comp
        (((ComputableInPolyTime.const false).prod (hresBit.prod
          ((ComputableInPolyTime.cons encUnary).comp (houtQ.prod (.const []))))).prod (.const []))
    refine ((((hf1.listAppend' hf2).listAppend' hf3).listAppend' hg0).listAppend'
      (computableInPolyTime_swapCodes hresBit)).of_enc_eq fun n =>
        congrArg (encList encGateCode) ?_
    simp only [bfsFinStage, bfsInOff, List.append_assoc]
  exact hrounds.listAppend' hfinStage

private lemma bfsRound_wf {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t) (n k : ℕ)
    (hk : k < n) :
    ∀ g ∈ bfsRoundAt δ₀ cc n k, g.WellFormed (bfsWidthMain δ₀ cc n) ∧
      bfsRBase δ₀ cc n k ≤ g.target ∧ g.target < bfsOutOff δ₀ cc n k + bfsStateLen C n := by
  intro g hg
  have h1 : bfsOutOff δ₀ cc n k + bfsStateLen C n ≤ bfsWidthMain δ₀ cc n := by
    rw [bfsOutOff_eq]
    have hle1 : bfsInOff δ₀ cc n (k + 1) ≤ bfsInOff δ₀ cc n n := by
      dsimp only [bfsInOff]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) n
    dsimp only [bfsWidthMain, bfsResBit, bfsFinOff]
    omega
  exact ⟨wellFormed_roundStepCodes hk.le (bfsBase_le_w0 C t δ₀ n) (bfsW0_pos C t δ₀ n) rfl
      le_rfl (by dsimp [bfsInOff]; omega) rfl rfl le_rfl le_rfl le_rfl le_rfl rfl rfl le_rfl h1
      g hg,
    target_ge_roundStepCodes le_rfl le_rfl le_rfl le_rfl le_rfl g hg,
    target_lt_roundStepCodes hk.le (bfsBase_le_w0 C t δ₀ n) (bfsW0_pos C t δ₀ n) rfl le_rfl
      (by dsimp [bfsInOff]; omega) rfl rfl le_rfl le_rfl le_rfl le_rfl rfl rfl le_rfl h1 g hg⟩

private lemma bfsFinStage_cl {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t) (n : ℕ) :
    IsClassical (bfsWidthMain δ₀ cc n) (bfsFinStage δ₀ cc n) := by
  have c1 : IsClassical (bfsWidthMain δ₀ cc n) (copyRangeCodes 0 (bfsFinOff δ₀ cc n) n) :=
    isClassical_copyRangeCodes (Or.inl (by dsimp [bfsFinOff, bfsInOff]; omega))
      (by dsimp [bfsWidthMain, bfsResBit, bfsFinOff, bfsInOff]; omega)
      (by dsimp [bfsWidthMain, bfsResBit, bfsZFin]; omega)
  have c2 : IsClassical (bfsWidthMain δ₀ cc n)
      (copyRangeCodes (bfsInOff δ₀ cc n n) (bfsFinOff δ₀ cc n + n) (bfsStateLen C n)) :=
    isClassical_copyRangeCodes (Or.inl (by dsimp [bfsFinOff]; omega))
      (by dsimp [bfsWidthMain, bfsResBit, bfsFinOff]; omega)
      (by dsimp [bfsWidthMain, bfsResBit, bfsZFin]; omega)
  have c3 : IsClassical (bfsWidthMain δ₀ cc n)
      ((Reversible.codes (n + bfsStateLen C n) (bfsZFin cc n) (cc.finCirc n).code.1).map
        (shift (bfsFinOff δ₀ cc n))) :=
    isClassical_revShiftCodes le_rfl (by dsimp [bfsWidthMain, bfsResBit]; omega)
  have c4 : IsClassical (bfsWidthMain δ₀ cc n)
      [(false, bfsResBit δ₀ cc n,
        [bfsFinOff δ₀ cc n +
          Reversible.outQubit (bfsZFin cc n) ((cc.finCirc n).code.2.getD 0 0)])] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    have hoq : Reversible.outQubit (bfsZFin cc n) ((cc.finCirc n).code.2.getD 0 0) ≤
        bfsZFin cc n := Nat.min_le_left _ _
    refine ⟨rfl, by simp, ?_, fun q hq => ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true]; dsimp only [bfsResBit]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> (dsimp only [bfsWidthMain, bfsResBit] at *; omega)
  have c5 : IsClassical (bfsWidthMain δ₀ cc n) (swapCodes (bfsResBit δ₀ cc n)) :=
    isClassical_swapCodes
      (by dsimp [bfsResBit, bfsFinOff, bfsInOff]; omega)
      (by dsimp [bfsWidthMain]; omega)
  exact IsClassical.append.mpr
    ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨c1, c2⟩, c3⟩, c4⟩,
      c5⟩

private lemma bfsGatesMain_wf {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t) (n : ℕ) :
    ∀ g ∈ bfsGatesMain δ₀ cc n, g.WellFormed (bfsWidthMain δ₀ cc n) := by
  intro g hg
  rcases List.mem_append.mp hg with hg_r | hg_f
  · obtain ⟨k, hk, hgk⟩ := List.mem_flatMap.mp hg_r
    exact (bfsRound_wf δ₀ cc n k (List.mem_range.mp hk) g hgk).1
  · exact (bfsFinStage_cl δ₀ cc n g hg_f).2

private lemma bfsFinEval_prob {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (x : List Bool) (Z : Fin (bfsWidthMain δ₀ cc x.length) → Bool)
    (hZx : ∀ i < x.length, readBit Z i = x.getD i false)
    (hZ_ge : ∀ q, bfsFinOff δ₀ cc x.length ≤ q → readBit Z q = false) :
    classicalRun (bfsFinStage δ₀ cc x.length) Z ∈ accepting (bfsWidthMain δ₀ cc x.length) ↔
      bfsFinalFn C x.length
        (x ++ List.ofFn fun i : Fin (bfsStateLen C x.length) =>
          readBit Z (bfsInOff δ₀ cc x.length x.length + i.1)) = [true] := by
  let n := x.length
  let N := bfsWidthMain δ₀ cc n
  have hZx' : ∀ i < n, readBit Z i = x.getD i false := hZx
  have hZ_ge' : ∀ q, bfsFinOff δ₀ cc n ≤ q → readBit Z q = false := hZ_ge
  let finIn := x ++ List.ofFn fun i : Fin (bfsStateLen C n) => readBit Z (bfsInOff δ₀ cc n n + i.1)
  have hfinIn_len : finIn.length = n + bfsStateLen C n := by simp [finIn, n]
  let g1 := copyRangeCodes 0 (bfsFinOff δ₀ cc n) n
  let g2 := copyRangeCodes (bfsInOff δ₀ cc n n) (bfsFinOff δ₀ cc n + n) (bfsStateLen C n)
  let g3 := (Reversible.codes (n + bfsStateLen C n) (bfsZFin cc n) (cc.finCirc n).code.1).map
    (shift (bfsFinOff δ₀ cc n))
  let outW := bfsFinOff δ₀ cc n +
    Reversible.outQubit (bfsZFin cc n) ((cc.finCirc n).code.2.getD 0 0)
  let g4 : List GateCode := [(false, bfsResBit δ₀ cc n, [outW])]
  let Z1 := classicalRun g1 Z
  let Z2 := classicalRun g2 Z1
  let Z3 := classicalRun g3 Z2
  let Z4 := classicalRun g4 Z3
  let Z5 := classicalRun (swapCodes (bfsResBit δ₀ cc n)) Z4
  have hZ5_eq : classicalRun (bfsFinStage δ₀ cc n) Z = Z5 := by
    simp only [bfsFinStage, classicalRun_append, Z1, Z2, Z3, Z4, Z5, g1, g2, g3, g4, outW]
  have hinOff_ge : n ≤ bfsInOff δ₀ cc n n := by dsimp [bfsInOff]; omega
  have hfin_eq : bfsFinOff δ₀ cc n = bfsInOff δ₀ cc n n + bfsStateLen C n := rfl
  have hres_eq : bfsResBit δ₀ cc n = bfsFinOff δ₀ cc n + bfsZFin cc n + 1 := rfl
  have hN_eq : N = bfsResBit δ₀ cc n + 1 := rfl
  have hZ_fin_ge : n + bfsStateLen C n ≤ bfsZFin cc n := by dsimp [bfsZFin]; omega
  have h1_r := readBit_classicalRun_copyRangeCodes (N := N) (src := 0) (dst := bfsFinOff δ₀ cc n)
    (len := n) (Or.inl (by omega)) (by omega) (by omega) Z (fun i hi => hZ_ge' _ (by omega))
  have h2_r := readBit_classicalRun_copyRangeCodes (N := N) (src := bfsInOff δ₀ cc n n)
    (dst := bfsFinOff δ₀ cc n + n) (len := bfsStateLen C n) (Or.inl (by omega))
    (by omega) (by omega) Z1 (fun i hi => by
      dsimp only [Z1]; rw [h1_r.2 _ (fun j hj => by omega)]; exact hZ_ge' _ (by omega))
  have hZ2_in : ∀ i < n + bfsStateLen C n, readBit Z2 (bfsFinOff δ₀ cc n + i) =
      finIn.getD i false := by
    intro i hi
    by_cases hin : i < n
    · dsimp only [Z2, Z1]
      rw [h2_r.2 (bfsFinOff δ₀ cc n + i) (fun j hj => by omega), h1_r.1 i hin, zero_add, hZx' i hin,
        List.getD_append _ _ _ _ (by simp [n, hin])]
    · have his : i - n < bfsStateLen C n := by omega
      dsimp only [Z2, Z1]
      rw [show bfsFinOff δ₀ cc n + i = bfsFinOff δ₀ cc n + n + (i - n) by omega,
        h2_r.1 (i - n) his, h1_r.2 (bfsInOff δ₀ cc n n + (i - n)) (fun j hj => by omega),
        List.getD_append_right _ _ _ _ (by change n ≤ i; omega)]
      change readBit Z (bfsInOff δ₀ cc n n + (i - n)) = (List.ofFn fun i : Fin (bfsStateLen C n) =>
        readBit Z (bfsInOff δ₀ cc n n + i.1)).getD (i - n) false
      rw [List.getD_eq_getElem _ _ (by simp [his])]; simp
  have hZ2_ge : ∀ q, bfsFinOff δ₀ cc n + (n + bfsStateLen C n) ≤ q → readBit Z2 q = false :=
    fun q hq => by
      dsimp only [Z2, Z1]
      rw [h2_r.2 q (fun j hj => by omega),
        h1_r.2 q (fun j hj => by omega)]; exact hZ_ge' q (by omega)
  have h3_r := readBit_classicalRun_revShiftCodes (o := bfsFinOff δ₀ cc n)
    (inW := n + bfsStateLen C n) (z := bfsZFin cc n) (N := N) (gates := (cc.finCirc n).code.1)
    le_rfl (by omega) hfinIn_len hZ2_in (fun q hq _ => hZ2_ge (bfsFinOff δ₀ cc n + q) (by omega))
  have hZ3_out : readBit Z3 outW = (bfsFinalFn C n finIn).getD 0 false := by
    dsimp only [Z3, g3, outW]
    rw [h3_r.1 (Reversible.outQubit (bfsZFin cc n) ((cc.finCirc n).code.2.getD 0 0))
      (Nat.lt_succ_of_le (Nat.min_le_left _ _))]
    have hev := cc.hfinEval n (fun i => finIn[i.1]'(by omega)) 0
    have hout : (cc.finCirc n).code.2.getD 0 0 = ((cc.finCirc n).outputs 0).toNat := by
      simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD]
    have houtz : ((cc.finCirc n).outputs 0).toNat ≤ bfsZFin cc n := by
      rw [show bfsZFin cc n = n + bfsStateLen C n + (cc.finCirc n).code.1.length from rfl,
        Circuits.Circuit.length_code_fst]
      exact ((cc.finCirc n).outputs 0).toNat_lt.le
    rw [hout, Reversible.outQubit, min_eq_right houtz]
    have hlist : List.ofFn (fun i : Fin (n + bfsStateLen C n) => finIn[i.1]'(by omega)) = finIn :=
      List.ext_getElem (by simp [hfinIn_len]) (fun _ _ _ => by simp)
    rw [Circuits.Circuit.eval_eq_getD _ _ false, hlist] at hev; exact hev
  have hZ3_res : readBit Z3 (bfsResBit δ₀ cc n) = false := by
    dsimp only [Z3, g3]
    rw [h3_r.2 (bfsResBit δ₀ cc n) (Or.inr (by omega)), hZ2_ge _ (by omega)]
  have hZ4_res : readBit Z4 (bfsResBit δ₀ cc n) = (bfsFinalFn C n finIn).getD 0 false := by
    have hlt_r : bfsResBit δ₀ cc n < N := by omega
    have hnr : ∀ g ∈ g4, ∀ g' ∈ g4, GateCode.target g ∉ GateCode.controls g' := by
      intro g hg g' hg'; simp only [g4, List.mem_singleton] at hg hg'; subst hg; subst hg'
      have hoq : Reversible.outQubit (bfsZFin cc n) ((cc.finCirc n).code.2.getD 0 0) ≤
          bfsZFin cc n := Nat.min_le_left _ _
      simp only [GateCode.target, GateCode.controls, List.mem_singleton, outW]; omega
    have hm := readBit_classicalRun_of_mem (m := N) (fun g hg => by
      simp only [g4, List.mem_singleton] at hg; subst hg; exact hlt_r) (by simp [g4]) hnr Z3
      (List.mem_singleton.mpr rfl)
    simp only [g4, GateCode.target, GateCode.controls, List.all_cons, List.all_nil, Bool.and_true,
      hZ3_res, hZ3_out, Bool.false_xor] at hm
    exact hm
  have hZ5_0 : readBit Z5 0 = (bfsFinalFn C n finIn).getD 0 false := by
    dsimp only [Z5]
    rw [readBit_classicalRun_swapCodes (by dsimp only [n, bfsResBit]; omega)
        (by dsimp only [n, N, bfsWidthMain, bfsResBit]; omega),
      readBit_of_lt _ (by dsimp only [n, N, bfsWidthMain, bfsResBit]; omega),
      show Z4 ⟨bfsResBit δ₀ cc x.length, _⟩ = readBit Z4 (bfsResBit δ₀ cc x.length) from
        (readBit_fin Z4 _).symm, hZ4_res]
  rw [hZ5_eq, mem_accepting (by dsimp only [n, N, bfsWidthMain, bfsResBit]; omega),
    ← readBit_fin Z5 ⟨0, by dsimp only [n, N, bfsWidthMain, bfsResBit]; omega⟩]
  change readBit Z5 0 = true ↔ bfsFinalFn C n finIn = [true]
  rw [hZ5_0, bfsFinalFn_eq]; dsimp only
  generalize (decide (encCNF (cnfDecoder.decode (finIn.take n)) = finIn.take n) &&
    (List.range (logProgsLen C n)).any fun p =>
      evalDistinctVars (cnfDecoder.decode (finIn.take n))
        (((finIn.drop n).drop (p * n)).take n |>.take
          (cnfDecoder.decode (finIn.take n)).distinctVars.length)) = b
  cases b <;> simp

private lemma bfsParseSim_eq {t : ℕ → ℕ} {P y : List Bool} {n : ℕ} {U' : QuantumCircuitDesc}
    (_hy_len : y.length = bfsM n)
    (hgen : GeneratesCircuitWithinFor P y (bfsK t n) U' (max 2 (bfsM n))) :
    U'.WellFormed (max 2 (bfsM n)) ∧ U'.1 ≤ bfsW t n ∧ U'.2.length ≤ bfsK t n ∧
      parseSimCircuit P y (bfsK t n) (max 2 (bfsM n)) (bfsW t n) (bfsK t n) = U' := by
  have ⟨_, hout', hdec', hwf'⟩ := hgen
  have hUW' : U'.1 ≤ bfsW t n := (le_length_of_decodeQuantumCircuit? hdec').1.trans
    ((length_mem_condUniversalTMRunFor_le hout').trans
      (le_trans (Nat.le_add_left _ _) (le_max_right 2 _)))
  have hUK' : U'.2.length ≤ bfsK t n :=
    (le_length_of_decodeQuantumCircuit? hdec').2.trans (length_mem_condUniversalTMRunFor_le hout')
  exact ⟨hwf', hUW', hUK', parseSimCircuit_eq_of_generates hgen hUW' hUK'⟩

private def bfsInv {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (φ : CNF ℕ) (b_max : List Bool) (n k' : ℕ)
    (Z : Fin (bfsWidthMain δ₀ cc n) → Bool) : Prop :=
  (∀ i < n, readBit Z i = (encCNF φ).getD i false) ∧
  (∀ q, bfsRBase δ₀ cc n k' ≤ q → readBit Z q = false) ∧
  ∃ p < bfsS C n,
    (List.ofFn fun i : Fin n => readBit Z (bfsInOff δ₀ cc n k' + p * n + i.1)).take
      (min k' φ.distinctVars.length) = b_max.take (min k' φ.distinctVars.length)

private lemma bfsStep_succ_done {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2) (φ : CNF ℕ) (b_max : List Bool) {n k : ℕ}
    (hk_lt : k < n) (hk_vars : φ.distinctVars.length ≤ k)
    (Z : Fin (bfsWidthMain δ₀ cc n) → Bool) (hZx : ∀ i < n, readBit Z i = (encCNF φ).getD i false)
    (hZ_ge : ∀ q, bfsRBase δ₀ cc n k ≤ q → readBit Z q = false)
    {hp_prev : ℕ} (hp_lt : hp_prev < bfsS C n)
    (hslot_prev : (List.ofFn fun i : Fin n =>
      readBit Z (bfsInOff δ₀ cc n k + hp_prev * n + i.1)).take (min k φ.distinctVars.length) =
        b_max.take (min k φ.distinctVars.length))
    (inBits : List Bool) (hinBits_eq : inBits = (List.ofFn fun i : Fin n => readBit Z i.1) ++
      bitSelector n k ++ (List.ofFn fun i : Fin (bfsStateLen C n) =>
        readBit Z (bfsInOff δ₀ cc n k + i.1)))
    (hinBits_take : inBits.take n = encCNF φ)
    (hdrop_k : (inBits.drop n).take n = bitSelector n k)
    (hcount_k : ((inBits.drop n).take n).count true = k)
    (stateBits : List Bool) (hstateBits_drop : stateBits = inBits.drop (2 * n))
    (hstateBits_eq : stateBits =
      List.ofFn fun i : Fin (bfsStateLen C n) => readBit Z (bfsInOff δ₀ cc n k + i.1))
    (hstateBits_len : stateBits.length = bfsStateLen C n)
    (inp : Fin (bfsQ C n) → List Bool)
    (hprep_inp : ∀ q : Fin (bfsQ C n), ∀ i < bfsBase t n,
      (bfsPrepFn C t n inBits).getD (q.1 * bfsBase t n + i) false = (inp q).getD i false)
    (hinp_len : ∀ q : Fin (bfsQ C n), (inp q).length ≤ bfsBase t n)
    (hq_err_le : (bfsQ C n : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n) ≤ 1 / 32) :
    (1 - (bfsQ C n : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n)) ^ 2 ≤
      measureProb (Circuit.eval (Circuit.ofCodes (bfsWidthMain δ₀ cc n) (bfsRoundAt δ₀ cc n k))
        (ket Z)) (@Finset.filter _ (bfsInv δ₀ cc φ b_max n (k + 1))
          (Classical.decPred _) univ) := by
  classical
  let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n)
  have herr_nn : 0 ≤ err := pow_nonneg (by nlinarith) _
  have hr := roundStep_prob (N := bfsWidthMain δ₀ cc n) (n := n) (stateLen := bfsStateLen C n)
    (inOff := bfsInOff δ₀ cc n k) (rBase := bfsRBase δ₀ cc n k) (k := k) (inW := bfsInW C n)
    (Z_prep := bfsZPrep cc n) (outBuf := bfsOutBuf δ₀ cc n k) (o₁ := bfsO1 δ₀ cc n k)
    (o₂ := bfsO2 δ₀ cc n k) (w₀ := bfsW0 C t δ₀ n) (base := bfsBase t n) (Q := bfsQ C n)
    (W := bfsW t n) (K := bfsK t n) (r := bfsR C δ₀ n) (err := err)
    (selectIn := bfsSelectIn δ₀ cc n k) (selInW := bfsSelInW C n) (Z_sel := bfsZSel cc n)
    (outOff := bfsOutOff δ₀ cc n k) (cc.prepCirc n) (cc.selCirc n) hk_lt.le (bfsQ_pos C n)
    (bfsBase_le_w0 C t δ₀ n) (bfsW0_pos C t δ₀ n) rfl (by dsimp [bfsInOff]; omega) le_rfl rfl rfl
    le_rfl le_rfl le_rfl le_rfl rfl rfl le_rfl (by
      have h1 : bfsInOff δ₀ cc n (k + 1) ≤ bfsInOff δ₀ cc n n := by
        dsimp [bfsInOff]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk_lt) n
      rw [bfsOutOff_eq]; dsimp [bfsWidthMain, bfsResBit, bfsFinOff]; omega)
    Z hZ_ge inBits hinBits_eq (bfsPrepFn C t n) (fun v j => cc.hprepEval n v j) (bfsSelFn C n)
    (fun v j => cc.hselEval n v j) inp hprep_inp hinp_len ∅ ∅ (fun _ => false) (fun _ => false)
    (by simp) (by simp) (by simp) (bfsInv δ₀ cc φ b_max n (k + 1)) (by
      intro cBits aBits _ _ Z' hZ'_lt hZ'_out hZ'_ge
      refine ⟨fun i hi => by
        rw [hZ'_lt i (by dsimp [bfsRBase, bfsInOff]; omega), hZx i hi],
        fun q hq => hZ'_ge q (by rw [bfsOutOff_eq]; exact hq), hp_prev, hp_lt, ?_⟩
      have hsel_eq : bfsSelFn C n (inBits ++ List.ofFn cBits ++ List.ofFn aBits) = stateBits := by
        rw [bfsSelFn_eq]; dsimp only
        have hin_len : inBits.length = bfsInW C n := by
          have hbs : (bitSelector n k).length = n := by simp [bitSelector_eq]; omega
          rw [hinBits_eq, List.length_append, List.length_append, List.length_ofFn,
            List.length_ofFn, hbs]; dsimp only [bfsInW, bfsStateLen]; ring
        rw [List.append_assoc, List.take_append_of_le_length hin_len.ge,
          List.take_of_length_le hin_len.le, hinBits_take, hdrop_k, count_true_bitSelector,
          cnfDecoder.decode_enc, ite_eq_right (by simp [Nat.not_lt.mpr hk_vars]), ← hstateBits_drop,
          show stateBits.take (logProgsLen C n * n) = stateBits from
            List.take_of_length_le hstateBits_len.le,
          List.take_append_of_le_length hstateBits_len.ge, List.take_of_length_le hstateBits_len.le]
      rw [show min (k + 1) φ.distinctVars.length = min k φ.distinctVars.length by omega]
      refine Eq.trans (congrArg (List.take _) (List.ext_getElem (by simp) fun i hi1 _ => ?_))
        hslot_prev
      have hin_i : hp_prev * n + i < bfsStateLen C n := by
        have := Nat.mul_le_mul_right n (show hp_prev + 1 ≤ bfsS C n from hp_lt)
        rw [Nat.add_mul, Nat.one_mul] at this
        simp only [List.length_ofFn] at hi1; dsimp only [bfsStateLen]; omega
      simp only [List.getElem_ofFn]; rw [bfsOutOff_eq] at hZ'_out
      rw [add_assoc, hZ'_out (hp_prev * n + i) hin_i, hsel_eq, hstateBits_eq,
        List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hin_i)]
      simp [add_assoc])
  exact (show (1 - (bfsQ C n : ℝ) * err) ^ 2 ≤
      (1 - (∅ : Finset (Fin (bfsQ C n))).card * err) *
        (1 - (∅ : Finset (Fin (bfsQ C n))).card * err) by
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, mul_one]
    have : 0 ≤ (bfsQ C n : ℝ) * err := by positivity
    nlinarith).trans hr.2

private lemma bfsQ_idx_lt {C n p j : ℕ} (hp : p < bfsS C n) (hj : j < 2 * bfsS C n) :
    p * (2 * bfsS C n) + j < bfsQ C n := by
  have h := Nat.mul_le_mul_right (2 * bfsS C n) hp; rw [Nat.succ_mul] at h; dsimp [bfsQ]; omega

private lemma bfsStep_succ_post {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (φ : CNF ℕ) {n k : ℕ} (hk_lt : k < n) (b_max : List Bool)
    (hb_len : b_max.length = φ.distinctVars.length)
    (hmax : ∀ k' ≤ b_max.length, ∀ b' : List Bool, b'.length = k' →
      lexLt (b_max.take k') b' = true → ¬ (assignPrefix φ b').Satisfiable)
    (hk_dv : k < φ.distinctVars.length) (Z : Fin (bfsWidthMain δ₀ cc n) → Bool)
    (hZx : ∀ i < n, readBit Z i = (encCNF φ).getD i false)
    {hp_prev : ℕ} (hp_lt : hp_prev < bfsS C n)
    (hslot_prev : (List.ofFn fun i : Fin n =>
      readBit Z (bfsInOff δ₀ cc n k + hp_prev * n + i.1)).take (min k φ.distinctVars.length) =
        b_max.take (min k φ.distinctVars.length))
    (inBits : List Bool) (hinBits_eq : inBits = (List.ofFn fun i : Fin n => readBit Z i.1) ++
      bitSelector n k ++ (List.ofFn fun i : Fin (bfsStateLen C n) =>
        readBit Z (bfsInOff δ₀ cc n k + i.1)))
    (hinBits_take : inBits.take n = encCNF φ) (hdrop_k : (inBits.drop n).take n = bitSelector n k)
    (stateBits : List Bool) (hstateBits_drop : stateBits = inBits.drop (2 * n))
    (hstateBits_eq : stateBits =
      List.ofFn fun i : Fin (bfsStateLen C n) => readBit Z (bfsInOff δ₀ cc n k + i.1))
    (hstateBits_len : stateBits.length = bfsStateLen C n)
    (cands : List (List Bool)) (hcands_eq : cands = bfsCandidates n k (bfsS C n) stateBits)
    (p_star : ℕ) (hp_star_lt : p_star < bfsS C n)
    (hsat_y : encCNF (padCNFTo (assignPrefix φ (b_max.take (k + 1))) (bfsM n)) ∈ encCNF '' SAT)
    (M_conf : Finset (Fin (bfsQ C n))) (goodConf : Fin (bfsQ C n) → Bool)
    (hq_conf : ∀ j : Fin (2 * bfsS C n), (⟨p_star * (2 * bfsS C n) + j.1,
      bfsQ_idx_lt hp_star_lt j.2⟩ : Fin (bfsQ C n)) ∈ M_conf)
    (hq_mod : ∀ (q : Fin (bfsQ C n)) (j : Fin (2 * bfsS C n)),
      q.1 = p_star * (2 * bfsS C n) + j.1 → q.1 % (2 * bfsS C n) = j.1)
    (hqGood_prob : ∀ j : Fin (2 * bfsS C n),
      (bfsCandidates n k (bfsS C n) stateBits)[j.1]'(by rw [length_bfsCandidates]; exact j.2) =
        b_max.take (k + 1) →
      goodConf ⟨p_star * (2 * bfsS C n) + j.1, bfsQ_idx_lt hp_star_lt j.2⟩ = true)
    (cBits aBits : Fin (bfsQ C n) → Bool) (hc_good : ∀ q ∈ M_conf, cBits q = goodConf q)
    (ha_good : ∀ q ∈ M_conf.filter (fun q => goodConf q = true),
      aBits q = @decide (encCNF (padCNFTo (assignPrefix φ
        (cands.getD (q.1 % (2 * bfsS C n)) [])) (bfsM n)) ∈ encCNF '' SAT)
        (Classical.propDecidable _))
    (Z' : Fin (bfsWidthMain δ₀ cc n) → Bool)
    (hZ'_lt : ∀ i < bfsRBase δ₀ cc n k, readBit Z' i = readBit Z i)
    (hZ'_out : ∀ i < bfsStateLen C n, readBit Z' (bfsOutOff δ₀ cc n k + i) =
      (bfsSelFn C n (inBits ++ List.ofFn cBits ++ List.ofFn aBits)).getD i false)
    (hZ'_ge : ∀ q, bfsOutOff δ₀ cc n k + bfsStateLen C n ≤ q → readBit Z' q = false) :
    bfsInv δ₀ cc φ b_max n (k + 1) Z' := by
  subst hcands_eq
  have hcands_len : (bfsCandidates n k (bfsS C n) stateBits).length = 2 * bfsS C n :=
    length_bfsCandidates n k (bfsS C n) stateBits
  refine ⟨fun i hi => by rw [hZ'_lt i (by dsimp [bfsRBase, bfsInOff]; omega), hZx i hi],
    fun q hq => hZ'_ge q (by rw [bfsOutOff_eq]; exact hq), p_star, hp_star_lt, ?_⟩
  let b_next := b_max.take (k + 1)
  have hb_next_len : b_next.length = k + 1 := by simp [b_next, hb_len, hk_dv]
  let bk := b_max[k]'(hb_len.symm ▸ hk_dv)
  let j_good : ℕ := 2 * hp_prev + (if bk then 1 else 0)
  have hj_good_lt : j_good < 2 * bfsS C n := by
    have : (if bk then 1 else 0) ≤ 1 := by split_ifs <;> omega
    dsimp only [j_good]; omega
  have hpref_prev : slotPref n k stateBits hp_prev = b_max.take k := by
    rw [min_eq_left hk_dv.le] at hslot_prev
    have hsub : (List.ofFn fun i : Fin n =>
        readBit Z (bfsInOff δ₀ cc n k + hp_prev * n + i.1)).take k =
        slotPref n k stateBits hp_prev := by
      rw [slotPref_eq]; congr 1
      have hdrop : n ≤ (stateBits.drop (hp_prev * n)).length := by
        rw [List.length_drop, hstateBits_len]
        have hmul := Nat.mul_le_mul_right n (show hp_prev + 1 ≤ bfsS C n from hp_lt)
        rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp only [bfsStateLen]; omega
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_take, min_eq_left hdrop])
          fun i hi1 _ => ?_
      have hin_st : hp_prev * n + i < bfsStateLen C n := by
        have hmul := Nat.mul_le_mul_right n hp_lt; simp only [List.length_ofFn] at hi1
        rw [Nat.succ_mul] at hmul; dsimp only [bfsStateLen]; omega
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        ← List.getD_eq_getElem stateBits false (by rw [hstateBits_len]; exact hin_st),
        hstateBits_eq, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hin_st),
        List.getElem_ofFn, add_assoc]
    rw [← hsub, hslot_prev]
  have hcand_good : (bfsCandidates n k (bfsS C n) stateBits)[j_good]'(by
      rw [hcands_len]; exact hj_good_lt) = b_next := by
    rw [show b_next = b_max.take k ++ [bk] from
      List.take_succ_eq_append_getElem (hb_len.symm ▸ hk_dv), ← hpref_prev]
    cases hb' : bk
    · simpa [j_good, hb'] using bfsCandidates_getElem_even (S := bfsS C n) hp_lt
    · simpa [j_good, hb'] using bfsCandidates_getElem_odd (S := bfsS C n) hp_lt
  let selIn := inBits ++ List.ofFn cBits ++ List.ofFn aBits
  let cB := (selIn.drop (bfsInW C n)).take (bfsQ C n)
  let aB := (selIn.drop (bfsInW C n + bfsQ C n)).take (bfsQ C n)
  have hin_len : inBits.length = bfsInW C n := by
    have hbs : (bitSelector n k).length = n := by simp [bitSelector_eq]; omega
    rw [hinBits_eq, List.length_append, List.length_append, List.length_ofFn,
      List.length_ofFn, hbs]; dsimp only [bfsInW, bfsStateLen]; ring
  have hcB_eq : ∀ q : Fin (bfsQ C n), cB.getD q.1 false = cBits q := fun q => by
    dsimp only [cB, selIn]
    rw [List.append_assoc, List.drop_append_of_le_length hin_len.ge,
      List.drop_of_length_le hin_len.le, List.nil_append,
      List.take_append_of_le_length (by rw [List.length_ofFn]),
      List.take_of_length_le (by rw [List.length_ofFn]),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact q.2), List.getElem_ofFn]
  have haB_eq : ∀ q : Fin (bfsQ C n), aB.getD q.1 false = aBits q := fun q => by
    have hlen_in_c : (inBits ++ List.ofFn cBits).length = bfsInW C n + bfsQ C n := by
      rw [List.length_append, hin_len, List.length_ofFn]
    dsimp only [aB, selIn]
    rw [List.drop_append_of_le_length hlen_in_c.ge, List.drop_of_length_le hlen_in_c.le,
      List.nil_append, List.take_of_length_le (by rw [List.length_ofFn]),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact q.2), List.getElem_ofFn]
  let mkQ (j : ℕ) (hj : j < 2 * bfsS C n) : Fin (bfsQ C n) :=
    ⟨p_star * (2 * bfsS C n) + j, bfsQ_idx_lt hp_star_lt hj⟩
  let qGood := mkQ j_good hj_good_lt
  have hqGood_conf : qGood ∈ M_conf := hq_conf ⟨j_good, hj_good_lt⟩
  have hqGood_good : goodConf qGood = true := hqGood_prob ⟨j_good, hj_good_lt⟩ hcand_good
  have hcB_good : cB.getD (p_star * (2 * bfsS C n) + j_good) false = true := by
    rw [hcB_eq qGood, hc_good qGood hqGood_conf, hqGood_good]
  have haB_good : aB.getD (p_star * (2 * bfsS C n) + j_good) false = true := by
    rw [haB_eq qGood, ha_good qGood (mem_filter.mpr ⟨hqGood_conf, hqGood_good⟩),
      hq_mod qGood ⟨j_good, hj_good_lt⟩ rfl,
      List.getD_eq_getElem _ _ (by rw [hcands_len]; exact hj_good_lt), hcand_good]
    exact @decide_eq_true _ (Classical.propDecidable _) hsat_y
  let accList := ((List.range (2 * bfsS C n)).filter fun j =>
    cB.getD (p_star * (2 * bfsS C n) + j) false &&
    aB.getD (p_star * (2 * bfsS C n) + j) false).map fun j =>
      (bfsCandidates n k (bfsS C n) stateBits).getD j []
  have hbnext_in : b_next ∈ accList := by
    rw [← hcand_good, ← List.getD_eq_getElem _ [] (by rw [hcands_len]; exact hj_good_lt)]
    exact List.mem_map.mpr ⟨j_good, List.mem_filter.mpr
      ⟨List.mem_range.mpr hj_good_lt, Bool.and_eq_true_iff.mpr ⟨hcB_good, haB_good⟩⟩, rfl⟩
  have hacc_len : ∀ b ∈ accList, b.length = k + 1 := by
    intro b hb; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have hjlt : j < 2 * bfsS C n := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [List.getD_eq_getElem _ _ (by rw [hcands_len]; exact hjlt)]
    exact getElem_bfsCandidates_length_eq hk_lt.le hstateBits_len (List.getElem_mem _)
  have hacc_max : ∀ b ∈ accList, lexLt b_next b = false := by
    intro b hb; by_contra hnt
    have hlt_b : lexLt b_next b = true := Bool.eq_true_of_not_eq_false hnt
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hj_rng, hba⟩ := List.mem_filter.mp hj
    have hjlt : j < 2 * bfsS C n := List.mem_range.mp hj_rng
    simp only [Bool.and_eq_true] at hba
    let qj := mkQ j hjlt; have hqj_conf : qj ∈ M_conf := hq_conf ⟨j, hjlt⟩
    have hc_j : goodConf qj = true := by rw [← hc_good qj hqj_conf, ← hcB_eq qj]; exact hba.1
    have ha_true : @decide (encCNF (padCNFTo (assignPrefix φ
        ((bfsCandidates n k (bfsS C n) stateBits).getD (qj.1 % (2 * bfsS C n)) []))
        (bfsM n)) ∈ encCNF '' SAT) (Classical.propDecidable _) = true := by
      rw [← ha_good qj (mem_filter.mpr ⟨hqj_conf, hc_j⟩), ← haB_eq qj]; exact hba.2
    rw [hq_mod qj ⟨j, hjlt⟩ rfl] at ha_true
    obtain ⟨ψ, hψ_sat, hψ_eq⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ha_true
    have hsat_cand : (assignPrefix φ
        ((bfsCandidates n k (bfsS C n) stateBits).getD j [])).Satisfiable :=
      (mem_SAT_padCNFTo_iff ..).mp (by rw [← encCNF.injective hψ_eq]; exact hψ_sat)
    have hclen : ((bfsCandidates n k (bfsS C n) stateBits).getD j []).length = k + 1 := by
      rw [List.getD_eq_getElem _ _ (by rw [hcands_len]; exact hjlt)]
      exact getElem_bfsCandidates_length_eq hk_lt.le hstateBits_len (List.getElem_mem _)
    exact hmax (k + 1) (by omega) _ hclen hlt_b hsat_cand
  have hfold_eq : accList.foldl pickWordMax none = some b_next :=
    foldl_pickWordMax_eq_some_of_max hacc_len hbnext_in hacc_max
  have hsel_eq : bfsSelFn C n selIn =
      ((List.range (bfsS C n)).map (bfsSelSlot n (bfsS C n)
        (bfsCandidates n k (bfsS C n) stateBits) cB aB)).flatten := by
    rw [bfsSelFn_eq]; dsimp only
    have htake_inW : selIn.take (bfsInW C n) = inBits := by
      dsimp only [selIn]
      rw [List.append_assoc, List.take_append_of_le_length hin_len.ge,
        List.take_of_length_le hin_len.le]
    rw [htake_inW, hinBits_take, hdrop_k, count_true_bitSelector, cnfDecoder.decode_enc]
    have hst_take : (inBits.drop (2 * n)).take (bfsS C n * n) = stateBits := by
      rw [← hstateBits_drop]; exact List.take_of_length_le hstateBits_len.le
    rw [decide_eq_true ⟨rfl, hk_dv⟩]; simp only [ite_true, hst_take]; rfl
  have hslot_out : ∀ i < n, ((bfsSelFn C n selIn).getD (p_star * n + i) false) =
      (b_next ++ List.replicate n false).getD i false := by
    intro i hi
    have hmap_len : ∀ z ∈ (List.range (bfsS C n)).map (bfsSelSlot n (bfsS C n)
        (bfsCandidates n k (bfsS C n) stateBits) cB aB), z.length = n := fun z hz => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz; rw [bfsSelSlot_eq]; dsimp only
      cases (((List.range (2 * bfsS C n)).filter _).map _).foldl pickWordMax none with
      | none => simp | some b' => simp [List.length_take]
    rw [hsel_eq, getD_flatten_uniform _ hmap_len
      (by simp only [List.length_map, List.length_range]; exact hp_star_lt) hi]
    simp only [List.getElem_map, List.getElem_range]
    change (bfsSelSlot n (bfsS C n) _ cB aB p_star).getD i false = _; rw [bfsSelSlot_eq]
    dsimp only
    change (match accList.foldl pickWordMax none with
      | none => List.replicate n false | some b => (b ++ List.replicate n false).take n).getD
        i false = _
    rw [hfold_eq]
    have hlen_bn : n ≤ (b_next ++ List.replicate n false).length := by
      rw [List.length_append, List.length_replicate]; omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, min_eq_left hlen_bn]; exact hi),
      List.getD_eq_getElem _ _ (lt_of_lt_of_le hi hlen_bn), List.getElem_take]
  rw [show min (k + 1) φ.distinctVars.length = k + 1 from min_eq_left hk_dv]
  refine List.ext_getElem (by
    rw [List.length_take, List.length_ofFn, List.length_take, hb_len,
      min_eq_left (Nat.succ_le_of_lt hk_dv), min_eq_left (Nat.succ_le_of_lt hk_lt)])
    fun i hi1 _ => ?_
  have hik : i < k + 1 := by
    rw [List.length_take, List.length_ofFn, min_eq_left (Nat.succ_le_of_lt hk_lt)] at hi1; exact hi1
  simp only [List.getElem_take, List.getElem_ofFn]; rw [bfsOutOff_eq] at hZ'_out
  rw [add_assoc, hZ'_out (p_star * n + i) (by
    have hmul := Nat.mul_le_mul_right n (show p_star + 1 ≤ bfsS C n from hp_star_lt)
    rw [Nat.succ_mul] at hmul; dsimp [bfsStateLen]; omega), hslot_out i (lt_of_lt_of_le hik hk_lt),
    List.getD_append _ _ _ _ (by rw [hb_next_len]; exact hik),
    List.getD_eq_getElem _ _ (by rw [hb_next_len]; exact hik)]
  simp only [b_next, List.getElem_take]

private lemma bfsStep_succ_step {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    {N₀ : ℕ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hle : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length → φ ∈ SAT →
      QicTimeBoundedWithGap (encCNF '' SAT) t δ₀ (encCNF φ) ≤ C * Nat.log 2 (encCNF φ).length)
    (φ : CNF ℕ) {n : ℕ} (hn : (encCNF φ).length = n) (hNx : N₀ ≤ n) (b_max : List Bool)
    (hb_len : b_max.length = φ.distinctVars.length) (hbsat : (assignPrefix φ b_max).Satisfiable)
    (hmax : ∀ k ≤ b_max.length, ∀ b' : List Bool, b'.length = k →
      lexLt (b_max.take k) b' = true → ¬ (assignPrefix φ b').Satisfiable)
    {k : ℕ} (hk_lt : k < n) (hk_dv : k < φ.distinctVars.length)
    (Z : Fin (bfsWidthMain δ₀ cc n) → Bool) (hZx : ∀ i < n, readBit Z i = (encCNF φ).getD i false)
    (hZ_ge : ∀ q, bfsRBase δ₀ cc n k ≤ q → readBit Z q = false)
    {hp_prev : ℕ} (hp_lt : hp_prev < bfsS C n)
    (hslot_prev : (List.ofFn fun i : Fin n =>
      readBit Z (bfsInOff δ₀ cc n k + hp_prev * n + i.1)).take (min k φ.distinctVars.length) =
        b_max.take (min k φ.distinctVars.length))
    (inBits : List Bool) (hinBits_eq : inBits = (List.ofFn fun i : Fin n => readBit Z i.1) ++
      bitSelector n k ++ (List.ofFn fun i : Fin (bfsStateLen C n) =>
        readBit Z (bfsInOff δ₀ cc n k + i.1)))
    (hinBits_take : inBits.take n = encCNF φ) (hdrop_k : (inBits.drop n).take n = bitSelector n k)
    (stateBits : List Bool) (hstateBits_drop : stateBits = inBits.drop (2 * n))
    (hstateBits_eq : stateBits =
      List.ofFn fun i : Fin (bfsStateLen C n) => readBit Z (bfsInOff δ₀ cc n k + i.1))
    (hstateBits_len : stateBits.length = bfsStateLen C n)
    (cands : List (List Bool)) (hcands_eq : cands = bfsCandidates n k (bfsS C n) stateBits)
    (hcands_len : cands.length = 2 * bfsS C n)
    (progs : List (List Bool)) (hprogs_eq : progs = logProgs C n)
    (hprogs_len : progs.length = bfsS C n) (inp : Fin (bfsQ C n) → List Bool)
    (hprep_inp : ∀ q : Fin (bfsQ C n), ∀ i < bfsBase t n,
      (bfsPrepFn C t n inBits).getD (q.1 * bfsBase t n + i) false = (inp q).getD i false)
    (hinp_len : ∀ q : Fin (bfsQ C n), (inp q).length ≤ bfsBase t n)
    (hp_get : ∀ (p : Fin (bfsS C n)) (j : Fin (2 * bfsS C n)),
      inp ⟨p.1 * (2 * bfsS C n) + j.1, bfsQ_idx_lt p.2 j.2⟩ =
        (let y := encCNF (padCNFTo (assignPrefix φ (cands[j.1]'(hcands_len.symm ▸ j.2))) (bfsM n))
         simQueryInp (bfsW t n) (bfsK t n)
          (parseSimCircuit (progs[p.1]'(hprogs_len.symm ▸ p.2)) y (bfsK t n)
            (max 2 (bfsM n)) (bfsW t n) (bfsK t n)).2 y))
    (hq_err_le : (bfsQ C n : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n) ≤ 1 / 32) :
    (1 - (bfsQ C n : ℝ) * (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n)) ^ 2 ≤
      measureProb (Circuit.eval (Circuit.ofCodes (bfsWidthMain δ₀ cc n) (bfsRoundAt δ₀ cc n k))
        (ket Z)) (@Finset.filter _ (bfsInv δ₀ cc φ b_max n (k + 1))
          (Classical.decPred _) univ) := by
  classical
  let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n)
  have herr_nn : 0 ≤ err := pow_nonneg (by nlinarith) _
  let b_next : List Bool := b_max.take (k + 1)
  have hsat_next : assignPrefix φ b_next ∈ SAT := by
    obtain ⟨σ, hφσ, hbits⟩ := (mem_SAT_assignPrefix_iff φ b_max).mp hbsat
    refine (mem_SAT_assignPrefix_iff φ b_next).mpr ⟨σ, hφσ, fun i hi => ?_⟩
    have hi_dv : i < min φ.distinctVars.length b_max.length := by rw [hb_len, min_self]; omega
    simpa [b_next, List.getElem_take] using hbits i hi_dv
  let y_next : List Bool := encCNF (padCNFTo (assignPrefix φ b_next) (bfsM n))
  have hy_next_len : y_next.length = bfsM n :=
    length_encCNF_padCNFTo ((length_encCNF_assignPrefix_le φ b_next).trans_eq (congrArg bfsM hn))
  have hy_next_sat : y_next ∈ encCNF '' SAT := ⟨_, (mem_SAT_padCNFTo_iff ..).mpr hsat_next, rfl⟩
  have hN₀_le_M : N₀ ≤ y_next.length := by
    have hn_sq : n ≤ (n + 1) ^ 2 := by
      rw [sq]; exact Nat.le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    rw [hy_next_len]; dsimp [bfsM]; rw [satPadLen_eq]; omega
  have hqic_next := hle (padCNFTo (assignPrefix φ b_next) (bfsM n)) hN₀_le_M
    ((mem_SAT_padCNFTo_iff ..).mpr hsat_next)
  rw [show (encCNF (padCNFTo (assignPrefix φ b_next) (bfsM n))).length = bfsM n from
    hy_next_len] at hqic_next
  obtain ⟨P_star, hP_len, hP_cons, U_star, hU_gen, hU_true⟩ :=
    QicTimeBoundedWithGap_le_natCast_iff.mp hqic_next
  change GeneratesCircuitWithinFor P_star y_next (t y_next.length) U_star
    (max 2 y_next.length) at hU_gen
  rw [hy_next_len] at hU_gen; change 1 / 2 + δ₀ < U_star.qubitProb y_next 0 true at hU_true
  have hP_mem : P_star ∈ progs := by
    rw [hprogs_eq, logProgs_eq]; exact mem_allEnumBitsLe.mpr hP_len
  obtain ⟨p_star, hp_star_lt, hp_star_eq⟩ := List.getElem_of_mem hP_mem
  have hpStarS : p_star < bfsS C n := hprogs_len ▸ hp_star_lt
  let pStarFin : Fin (bfsS C n) := ⟨p_star, hpStarS⟩
  let M_conf : Finset (Fin (bfsQ C n)) :=
    univ.filter fun q => ∃ j : Fin (2 * bfsS C n), q.1 = p_star * (2 * bfsS C n) + j.1
  let goodConf : Fin (bfsQ C n) → Bool := fun q =>
    let y := encCNF (padCNFTo (assignPrefix φ (cands.getD (q.1 % (2 * bfsS C n)) [])) (bfsM n))
    decide (1 / 2 + δ₀ < (parseSimCircuit P_star y (bfsK t n) (max 2 (bfsM n))
      (bfsW t n) (bfsK t n)).qubitProb y 0 true)
  let M_ans : Finset (Fin (bfsQ C n)) := M_conf.filter fun q => goodConf q = true
  have hM_ans_card : M_ans.card ≤ bfsQ C n := (Finset.card_le_univ _).trans (by simp)
  have hq_pair : ∀ (q : Fin (bfsQ C n)) (j : Fin (2 * bfsS C n)),
      q.1 = p_star * (2 * bfsS C n) + j.1 → q.1 % (2 * bfsS C n) = j.1 ∧
        cands.getD (q.1 % (2 * bfsS C n)) [] = cands[j.1]'(by rw [hcands_len]; exact j.2) ∧
        inp q = (let y := encCNF (padCNFTo (assignPrefix φ
          (cands[j.1]'(by rw [hcands_len]; exact j.2))) (bfsM n))
          simQueryInp (bfsW t n) (bfsK t n)
            (parseSimCircuit P_star y (bfsK t n) (max 2 (bfsM n)) (bfsW t n) (bfsK t n)).2 y) := by
    intro q j hjq
    have hjmod : q.1 % (2 * bfsS C n) = j.1 := by
      rw [hjq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    have hqeq : q = ⟨pStarFin.1 * (2 * bfsS C n) + j.1, bfsQ_idx_lt pStarFin.2 j.2⟩ := Fin.ext hjq
    refine ⟨hjmod, by rw [hjmod, List.getD_eq_getElem _ _ (by rw [hcands_len]; exact j.2)], ?_⟩
    rw [hqeq, hp_get pStarFin j, hp_star_eq]
  have hparse_j : ∀ j : Fin (2 * bfsS C n),
      let y := encCNF (padCNFTo (assignPrefix φ (cands[j.1]'(hcands_len.symm ▸ j.2))) (bfsM n))
      ∃ U' : QuantumCircuitDesc, U'.WellFormed (max 2 (bfsM n)) ∧ U'.1 ≤ bfsW t n ∧
        U'.2.length ≤ bfsK t n ∧ y.length = bfsM n ∧ y.length ≤ U'.1 ∧ 2 ≤ U'.1 ∧
        parseSimCircuit P_star y (bfsK t n) (max 2 (bfsM n)) (bfsW t n) (bfsK t n) = U' ∧
        (1 / 2 + δ₀ < U'.qubitProb y 0 true ∨ 1 / 2 + δ₀ < U'.qubitProb y 0 false) ∧
        (1 / 2 + δ₀ < U'.qubitProb y 0 true →
          1 / 2 + δ₀ < U'.qubitProb y 1 (charBit (encCNF '' SAT) y)) := by
    intro j y
    have hy_len : y.length = bfsM n :=
      length_encCNF_padCNFTo ((length_encCNF_assignPrefix_le _ _).trans_eq (congrArg bfsM hn))
    have hU := hP_cons y; rw [hy_len] at hU; obtain ⟨U', hgen', h1', h2'⟩ := hU
    obtain ⟨hwf'', hUW', hUK', hUeq⟩ := bfsParseSim_eq hy_len hgen'
    exact ⟨U', hwf'', hUW', hUK', hy_len, hy_len ▸ (le_max_right 2 _).trans hwf''.2.1,
      (le_max_left 2 _).trans hwf''.2.1, hUeq, h1', h2'⟩
  have hconf_err : ∀ q ∈ M_conf,
      (if goodConf q then acceptProb (bfsW0 C t δ₀ n)
          (simConfCodes (bfsW t n) (bfsK t n) (bfsR C δ₀ n)) (inp q)
       else 1 - acceptProb (bfsW0 C t δ₀ n)
          (simConfCodes (bfsW t n) (bfsK t n) (bfsR C δ₀ n)) (inp q)) ≥ 1 - err := by
    intro q hq; obtain ⟨j, hjq⟩ := (mem_filter.mp hq).2
    obtain ⟨_, hcget, hq_inp⟩ := hq_pair q j hjq
    let y := encCNF (padCNFTo (assignPrefix φ (cands[j.1]'(hcands_len.symm ▸ j.2))) (bfsM n))
    obtain ⟨U', hwf'', hUW', hUK', _, hwf'_req, _, hUeq, h1', _⟩ := hparse_j j
    have hgc : goodConf q = decide (1 / 2 + δ₀ < U'.qubitProb y 0 true) := by
      dsimp only [goodConf]; rw [hcget]
      change decide (1 / 2 + δ₀ < (parseSimCircuit P_star y (bfsK t n) (max 2 (bfsM n))
        (bfsW t n) (bfsK t n)).qubitProb y 0 true) = _; rw [hUeq]
    rw [hq_inp, hgc]; dsimp only; rw [hUeq]
    by_cases hgt : 1 / 2 + δ₀ < U'.qubitProb y 0 true
    · simp only [decide_eq_true hgt, ↓reduceIte]
      exact one_sub_le_acceptProb_simConfCodes hwf'' hUW' hUK' hwf'_req hδ0 hδ1 hgt.le
    · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
      rcases h1' with htrue | hfalse
      · exact absurd htrue hgt
      · have hbound := acceptProb_simConfCodes_le (r := bfsR C δ₀ n) hwf'' hUW' hUK'
          hwf'_req hδ0 hδ1 hfalse.le; linarith
  have hans_err : ∀ q ∈ M_ans,
      (if @decide (encCNF (padCNFTo (assignPrefix φ (cands.getD (q.1 % (2 * bfsS C n)) []))
          (bfsM n)) ∈ encCNF '' SAT) (Classical.propDecidable _)
       then acceptProb (bfsW0 C t δ₀ n) (simAnsCodes (bfsW t n) (bfsK t n) (bfsR C δ₀ n)) (inp q)
       else 1 - acceptProb (bfsW0 C t δ₀ n)
          (simAnsCodes (bfsW t n) (bfsK t n) (bfsR C δ₀ n)) (inp q)) ≥ 1 - err := by
    intro q hq; obtain ⟨hq_m, hq_g⟩ := mem_filter.mp hq
    obtain ⟨j, hjq⟩ := (mem_filter.mp hq_m).2; obtain ⟨_, hcget, hq_inp⟩ := hq_pair q j hjq
    let y := encCNF (padCNFTo (assignPrefix φ (cands[j.1]'(hcands_len.symm ▸ j.2))) (bfsM n))
    obtain ⟨U', hwf'', hUW', hUK', _, hwf'_req, hU2, hUeq, _, h2'⟩ := hparse_j j
    have hgc : 1 / 2 + δ₀ < U'.qubitProb y 0 true := by
      dsimp only [goodConf] at hq_g; rw [hcget] at hq_g
      change decide (1 / 2 + δ₀ < (parseSimCircuit P_star y (bfsK t n)
        (max 2 (bfsM n)) (bfsW t n) (bfsK t n)).qubitProb y 0 true) = true at hq_g
      rwa [hUeq, decide_eq_true_eq] at hq_g
    have hprob := h2' hgc; rw [hcget, hq_inp]; dsimp only; rw [hUeq]
    change (if @decide (y ∈ encCNF '' SAT) (Classical.propDecidable _) then _ else _) ≥ 1 - err
    by_cases hy_mem : y ∈ encCNF '' SAT
    · rw [show charBit (encCNF '' SAT) y = true by simp [charBit_eq, hy_mem]] at hprob
      simp only [@decide_eq_true _ (Classical.propDecidable _) hy_mem, ↓reduceIte]
      exact one_sub_le_acceptProb_simAnsCodes hwf'' hUW' hUK' hU2 hwf'_req hδ0 hδ1 hprob.le
    · rw [show charBit (encCNF '' SAT) y = false by simp [charBit_eq, hy_mem]] at hprob
      simp only [@decide_eq_false _ (Classical.propDecidable _) hy_mem,
        Bool.false_eq_true, ↓reduceIte]
      have hbound := acceptProb_simAnsCodes_le (r := bfsR C δ₀ n) hwf'' hUW' hUK' hU2
        hwf'_req hδ0 hδ1 hprob.le; linarith
  have hqGood_prob : ∀ j : Fin (2 * bfsS C n),
      (bfsCandidates n k (bfsS C n) stateBits)[j.1]'(by rw [length_bfsCandidates]; exact j.2) =
        b_next → goodConf ⟨p_star * (2 * bfsS C n) + j.1, bfsQ_idx_lt hpStarS j.2⟩ = true := by
    intro j hj_eq; have hcget := (hq_pair ⟨p_star * (2 * bfsS C n) + j.1,
      bfsQ_idx_lt hpStarS j.2⟩ j rfl).2.1
    rw [show cands[j.1]'(hcands_len.symm ▸ j.2) = b_next from hcands_eq ▸ hj_eq] at hcget
    dsimp only [goodConf]; rw [hcget]
    change decide (1 / 2 + δ₀ < (parseSimCircuit P_star y_next (bfsK t n) (max 2 (bfsM n))
      (bfsW t n) (bfsK t n)).qubitProb y_next 0 true) = true
    rw [(bfsParseSim_eq hy_next_len hU_gen).2.2.2, decide_eq_true_eq]; exact hU_true
  have hr := roundStep_prob (N := bfsWidthMain δ₀ cc n) (n := n) (stateLen := bfsStateLen C n)
    (inOff := bfsInOff δ₀ cc n k) (rBase := bfsRBase δ₀ cc n k) (k := k) (inW := bfsInW C n)
    (Z_prep := bfsZPrep cc n) (outBuf := bfsOutBuf δ₀ cc n k) (o₁ := bfsO1 δ₀ cc n k)
    (o₂ := bfsO2 δ₀ cc n k) (w₀ := bfsW0 C t δ₀ n) (base := bfsBase t n) (Q := bfsQ C n)
    (W := bfsW t n) (K := bfsK t n) (r := bfsR C δ₀ n) (err := err)
    (selectIn := bfsSelectIn δ₀ cc n k) (selInW := bfsSelInW C n) (Z_sel := bfsZSel cc n)
    (outOff := bfsOutOff δ₀ cc n k) (cc.prepCirc n) (cc.selCirc n) hk_lt.le (bfsQ_pos C n)
    (bfsBase_le_w0 C t δ₀ n) (bfsW0_pos C t δ₀ n) rfl (by dsimp [bfsInOff]; omega) le_rfl rfl rfl
    le_rfl le_rfl le_rfl le_rfl rfl rfl le_rfl (by
      have h1 : bfsInOff δ₀ cc n (k + 1) ≤ bfsInOff δ₀ cc n n := by
        dsimp [bfsInOff]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk_lt) n
      rw [bfsOutOff_eq]; dsimp [bfsWidthMain, bfsResBit, bfsFinOff]; omega)
    Z hZ_ge inBits hinBits_eq (bfsPrepFn C t n) (fun v j => cc.hprepEval n v j)
    (bfsSelFn C n) (fun v j => cc.hselEval n v j) inp hprep_inp hinp_len M_conf M_ans goodConf
    (fun q => @decide (encCNF (padCNFTo (assignPrefix φ
      (cands.getD (q.1 % (2 * bfsS C n)) [])) (bfsM n)) ∈ encCNF '' SAT)
      (Classical.propDecidable _))
    (le_trans (le_trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hM_ans_card) herr_nn) hq_err_le) (by norm_num))
    hconf_err hans_err (bfsInv δ₀ cc φ b_max n (k + 1))
    (fun cBits aBits hc_good ha_good Z' hZ'_lt hZ'_out hZ'_ge =>
      bfsStep_succ_post δ₀ cc φ hk_lt b_max hb_len hmax hk_dv Z hZx hp_lt hslot_prev inBits
        hinBits_eq hinBits_take hdrop_k stateBits hstateBits_drop hstateBits_eq hstateBits_len cands
        hcands_eq p_star hpStarS hy_next_sat M_conf goodConf
        (fun j => mem_filter.mpr ⟨mem_univ _, j, rfl⟩) (fun q j hjq => (hq_pair q j hjq).1)
        hqGood_prob cBits aBits hc_good ha_good Z' hZ'_lt hZ'_out hZ'_ge)
  have hp2 : (1 - (bfsQ C n : ℝ) * err) ^ 2 ≤
      (1 - (M_conf.card : ℝ) * err) * (1 - (M_ans.card : ℝ) * err) := by
    have h1 : 1 - (bfsQ C n : ℝ) * err ≤ 1 - (M_conf.card : ℝ) * err := by
      gcongr; exact (Finset.card_le_univ _).trans (by simp)
    have h2 : 1 - (bfsQ C n : ℝ) * err ≤ 1 - (M_ans.card : ℝ) * err := by gcongr
    rw [sq]; exact mul_le_mul h1 h2 (by linarith) (by linarith)
  exact hp2.trans hr.2

private lemma bfsStep_succ {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    {N₀ : ℕ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hle : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length → φ ∈ SAT →
      QicTimeBoundedWithGap (encCNF '' SAT) t δ₀ (encCNF φ) ≤ C * Nat.log 2 (encCNF φ).length)
    (φ : CNF ℕ) (_hφ : φ ∈ SAT) (hNx : N₀ ≤ (encCNF φ).length) (b_max : List Bool)
    (hb_len : b_max.length = φ.distinctVars.length) (hbsat : (assignPrefix φ b_max).Satisfiable)
    (hmax : ∀ k ≤ b_max.length, ∀ b' : List Bool, b'.length = k →
      lexLt (b_max.take k) b' = true → ¬ (assignPrefix φ b').Satisfiable)
    (k : ℕ) (hk_lt : k < (encCNF φ).length) :
    let n := (encCNF φ).length
    let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n)
    (bfsQ C n : ℝ) * err ≤ 1 / 32 →
    ∀ Z ∈ @Finset.filter _ (bfsInv δ₀ cc φ b_max n k) (Classical.decPred _) univ,
      (1 - (bfsQ C n : ℝ) * err) ^ 2 ≤
        measureProb (Circuit.eval (Circuit.ofCodes (bfsWidthMain δ₀ cc n)
          (bfsRoundAt δ₀ cc n k)) (ket Z))
          (@Finset.filter _ (bfsInv δ₀ cc φ b_max n (k + 1)) (Classical.decPred _) univ) := by
  classical
  intro n err hq_err_le Z hZ
  obtain ⟨hZx, hZ_ge, hp_prev, hp_lt, hslot_prev⟩ := (mem_filter.mp hZ).2
  let inBits : List Bool := (List.ofFn fun i : Fin n => readBit Z i.1) ++ bitSelector n k ++
    (List.ofFn fun i : Fin (bfsStateLen C n) => readBit Z (bfsInOff δ₀ cc n k + i.1))
  have hinBits_take : inBits.take n = encCNF φ := by
    rw [show inBits = (List.ofFn fun i : Fin n => readBit Z i.1) ++
      (bitSelector n k ++ List.ofFn fun i : Fin (bfsStateLen C n) =>
        readBit Z (bfsInOff δ₀ cc n k + i.1)) by simp [inBits, List.append_assoc],
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    refine List.ext_getElem (by simp [n]) fun i hi1 _ => ?_
    simp only [List.getElem_ofFn]; rw [hZx i (by simpa using hi1), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [n] using hi1)]; rfl
  have hdrop_k : (inBits.drop n).take n = bitSelector n k := by
    have hlen_bs : (bitSelector n k).length = n := by simp [bitSelector_eq]; omega
    rw [show inBits = (List.ofFn fun i : Fin n => readBit Z i.1) ++
      (bitSelector n k ++ List.ofFn fun i : Fin (bfsStateLen C n) =>
        readBit Z (bfsInOff δ₀ cc n k + i.1)) by simp [inBits, List.append_assoc],
      List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
      List.nil_append, List.take_append_of_le_length hlen_bs.ge, List.take_of_length_le hlen_bs.le]
  have hcount_k : ((inBits.drop n).take n).count true = k := by rw [hdrop_k, count_true_bitSelector]
  let stateBits : List Bool := inBits.drop (2 * n)
  have hstateBits_eq : stateBits =
      List.ofFn fun i : Fin (bfsStateLen C n) => readBit Z (bfsInOff δ₀ cc n k + i.1) := by
    have hlen2 : (bitSelector n k).length = n := by simp [bitSelector_eq]; omega
    dsimp only [stateBits, inBits]
    rw [List.drop_append_of_le_length (by simp [hlen2]; omega),
      List.drop_of_length_le (by simp [hlen2]; omega), List.nil_append]
  have hstateBits_len : stateBits.length = bfsStateLen C n :=
    by rw [hstateBits_eq, List.length_ofFn]
  let cands := bfsCandidates n k (bfsS C n) stateBits; let progs := logProgs C n
  have hcands_len : cands.length = 2 * bfsS C n := length_bfsCandidates n k (bfsS C n) stateBits
  have hprogs_len : progs.length = bfsS C n := (logProgsLen_eq C n).symm
  let pairFn : List Bool → List Bool → List Bool := fun P cand =>
    let y := encCNF (padCNFTo (assignPrefix φ cand) (bfsM n))
    simQueryInp (bfsW t n) (bfsK t n)
      (parseSimCircuit P y (bfsK t n) (max 2 (bfsM n)) (bfsW t n) (bfsK t n)).2 y
  let L_pairs := progs.flatMap fun P => cands.map fun cand => pairFn P cand
  have hL_len : L_pairs.length = bfsQ C n := by
    simp only [L_pairs, List.length_flatMap, List.length_map, hcands_len,
      List.map_const', List.sum_replicate, hprogs_len, smul_eq_mul, bfsQ]
  let inp : Fin (bfsQ C n) → List Bool := fun q => L_pairs.getD q.1 []
  have hinp_len : ∀ q : Fin (bfsQ C n), (inp q).length ≤ bfsBase t n := fun q => by
    change (L_pairs.getD q.1 []).length ≤ bfsBase t n; rw [List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨P, _, cand, _, hmem⟩ := by
      have h := List.getElem_mem (l := L_pairs) (n := q.1) (by omega)
      simpa only [L_pairs, List.mem_flatMap, List.mem_map] using h
    rw [← hmem]; exact (length_simQueryInp ..).le
  have hprep_inp : ∀ q : Fin (bfsQ C n), ∀ i < bfsBase t n,
      (bfsPrepFn C t n inBits).getD (q.1 * bfsBase t n + i) false = (inp q).getD i false := by
    intro q i hi
    have hbfs : bfsPrepFn C t n inBits = L_pairs.flatten := by
      rw [bfsPrepFn_eq, bfsQueryYs_eq]; dsimp only
      rw [hinBits_take, hcount_k, cnfDecoder.decode_enc]
      simp [progs, bfsS, cands, stateBits, bfsM, bfsW, bfsK, L_pairs, pairFn,
        List.map_map, Function.comp_def]
    rw [hbfs, getD_flatten_uniform L_pairs (fun z hz => by
      simp only [L_pairs, List.mem_flatMap, List.mem_map] at hz
      obtain ⟨P, _, cand, _, rfl⟩ := hz; exact length_simQueryInp ..) (by omega) hi]
    dsimp only [inp]; rw [List.getD_eq_getElem L_pairs [] (by omega)]
  by_cases hk_vars : φ.distinctVars.length ≤ k
  · exact bfsStep_succ_done δ₀ cc hδ0 hδ1 φ b_max hk_lt hk_vars Z hZx hZ_ge hp_lt hslot_prev
      inBits rfl hinBits_take hdrop_k hcount_k stateBits rfl hstateBits_eq hstateBits_len
      inp hprep_inp hinp_len hq_err_le
  · have hk_dv : k < φ.distinctVars.length := Nat.lt_of_not_le hk_vars
    have hp_get : ∀ (p : Fin (bfsS C n)) (j : Fin (2 * bfsS C n)),
        inp ⟨p.1 * (2 * bfsS C n) + j.1, bfsQ_idx_lt p.2 j.2⟩ =
          pairFn (progs[p.1]'(hprogs_len.symm ▸ p.2)) (cands[j.1]'(hcands_len.symm ▸ j.2)) := by
      intro p j; have hq_lt : p.1 * (2 * bfsS C n) + j.1 < L_pairs.length :=
        hL_len.symm ▸ bfsQ_idx_lt p.2 j.2
      change L_pairs.getD (p.1 * (2 * bfsS C n) + j.1) [] = _; rw [List.getD_eq_getElem _ _ hq_lt]
      exact getElem_flatMap_uniform cands (2 * bfsS C n) hcands_len pairFn progs
        (hprogs_len.symm ▸ p.2) j.2
    exact bfsStep_succ_step δ₀ cc hδ0 hδ1 hle φ rfl hNx b_max hb_len hbsat hmax hk_lt hk_dv Z hZx
      hZ_ge hp_lt hslot_prev inBits rfl hinBits_take hdrop_k stateBits rfl hstateBits_eq
      hstateBits_len cands rfl hcands_len progs rfl hprogs_len inp hprep_inp hinp_len hp_get
      hq_err_le

private lemma bfsMain_ind {C N₀ : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hle : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length → φ ∈ SAT →
      QicTimeBoundedWithGap (encCNF '' SAT) t δ₀ (encCNF φ) ≤ C * Nat.log 2 (encCNF φ).length)
    (φ : CNF ℕ) (hφ : φ ∈ SAT) (hNx : N₀ ≤ (encCNF φ).length) (b_max : List Bool)
    (hb_len : b_max.length = φ.distinctVars.length) (hbsat : (assignPrefix φ b_max).Satisfiable)
    (hmax : ∀ k ≤ b_max.length, ∀ b' : List Bool, b'.length = k →
      lexLt (b_max.take k) b' = true → ¬ (assignPrefix φ b').Satisfiable)
    (hq_err_le : (bfsQ C (encCNF φ).length : ℝ) *
      (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ (encCNF φ).length) ≤ 1 / 32) :
    ∀ k ≤ (encCNF φ).length, (∀ Y : Fin (bfsWidthMain δ₀ cc (encCNF φ).length) → Bool,
        (∃ j : Fin (bfsWidthMain δ₀ cc (encCNF φ).length),
          bfsRBase δ₀ cc (encCNF φ).length k ≤ j.1 ∧ Y j = true) →
        (Circuit.eval (Circuit.ofCodes (bfsWidthMain δ₀ cc (encCNF φ).length)
          (bfsRoundsUpTo δ₀ cc (encCNF φ).length k)) (ket (inputState _ (encCNF φ)))).ofLp Y =
          0) ∧
      (1 - (bfsQ C (encCNF φ).length : ℝ) *
        (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ (encCNF φ).length)) ^ (2 * k) ≤
        measureProb (Circuit.eval (Circuit.ofCodes (bfsWidthMain δ₀ cc (encCNF φ).length)
          (bfsRoundsUpTo δ₀ cc (encCNF φ).length k)) (ket (inputState _ (encCNF φ))))
          (@Finset.filter _ (bfsInv δ₀ cc φ b_max (encCNF φ).length k) (Classical.decPred _)
            univ) := by
  classical
  let n := (encCNF φ).length; let N := bfsWidthMain δ₀ cc n; let X0 := inputState N (encCNF φ)
  let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n)
  intro k hk_le
  change (∀ Y : Fin N → Bool, (∃ j : Fin N, bfsRBase δ₀ cc n k ≤ j.1 ∧ Y j = true) →
        (Circuit.eval (Circuit.ofCodes N (bfsRoundsUpTo δ₀ cc n k)) (ket X0)).ofLp Y = 0) ∧
      (1 - (bfsQ C n : ℝ) * err) ^ (2 * k) ≤
        measureProb (Circuit.eval (Circuit.ofCodes N (bfsRoundsUpTo δ₀ cc n k)) (ket X0))
          (univ.filter (bfsInv δ₀ cc φ b_max n k))
  induction k with
  | zero =>
    refine ⟨fun Y ⟨j, hj, hYt⟩ => ?_, ?_⟩
    · have hX0_j : X0 j = false := by
        rw [← readBit_fin X0 j]
        exact readBit_inputState_of_le (by dsimp only [bfsRBase, bfsInOff, n] at hj; omega)
      have hne : Y ≠ X0 := fun heq => by rw [heq, hX0_j] at hYt; cases hYt
      simp only [bfsRoundsUpTo, List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil,
        Circuit.eval_nil, ket_apply, hne, ↓reduceIte]
    · have hinv0 : bfsInv δ₀ cc φ b_max n 0 X0 := by
        have hxn : (encCNF φ).length ≤ N := by
          dsimp only [N, bfsWidthMain, bfsResBit, bfsFinOff, bfsInOff]; omega
        exact ⟨fun i _ => readBit_inputState hxn i, fun q hq =>
          readBit_inputState_of_le (by dsimp only [bfsRBase, bfsInOff] at hq; omega),
          0, bfsS_pos C n, by simp only [Nat.zero_min, List.take_zero]⟩
      simp only [bfsRoundsUpTo, List.range_zero, List.flatMap_nil, Nat.mul_zero, pow_zero]
      refine le_of_eq (Eq.symm ?_); simp only [Circuit.ofCodes_nil, Circuit.eval_nil, measureProb]
      rw [Finset.sum_eq_single X0]
      · simp only [ket_apply, ↓reduceIte, norm_one, sq, mul_one]
      · intro Y _ hne; simp only [ket_apply, hne, ↓reduceIte, norm_zero, sq, mul_zero]
      · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ _, hinv0⟩) hnot
  | succ k ih =>
    obtain ⟨ih_supp, ih_prob⟩ := ih (Nat.le_of_succ_le hk_le)
    have hk_lt : k < n := hk_le
    have hround_split : bfsRoundsUpTo δ₀ cc n (k + 1) =
        bfsRoundsUpTo δ₀ cc n k ++ bfsRoundAt δ₀ cc n k := by
      simp only [bfsRoundsUpTo, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    have hstep_all :=
      bfsStep_succ δ₀ cc hδ0 hδ1 hle φ hφ hNx b_max hb_len hbsat hmax k hk_lt hq_err_le
    have hpow_mul : (1 - (bfsQ C n : ℝ) * err) ^ (2 * (k + 1)) =
        (1 - (bfsQ C n : ℝ) * err) ^ (2 * k) * (1 - (bfsQ C n : ℝ) * err) ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    have hk_step := measureProb_append_zeroAbove (k := bfsRBase δ₀ cc n k) (N := N)
      (c1 := bfsRoundsUpTo δ₀ cc n k) (c2 := bfsRoundAt δ₀ cc n k) (X := X0) ih_supp
      (fun g hg => (bfsRound_wf δ₀ cc n k hk_lt g hg).2.1) (univ.filter (bfsInv δ₀ cc φ b_max n k))
      (fun Z hZ j hj => (readBit_fin Z j).symm.trans ((mem_filter.mp hZ).2.2.1 j.1 hj))
      (bfsInv δ₀ cc φ b_max n (k + 1)) ih_prob hstep_all (sq_nonneg _)
    refine ⟨fun Y ⟨j, hj, hYt⟩ => ?_, by rw [hround_split, hpow_mul]; exact hk_step⟩
    refine eval_ofCodes_eq_zero_of_target_lt (k := bfsRBase δ₀ cc n (k + 1)) (fun g hg => ?_)
      (ket X0) (fun Y' ⟨j', hj', hY't⟩ => ?_) ⟨j, hj, hYt⟩
    · obtain ⟨k', hk', hgk⟩ := List.mem_flatMap.mp hg
      have hwf := (bfsRound_wf δ₀ cc n k' (by have := List.mem_range.mp hk'; omega) g hgk).2.2
      rw [bfsOutOff_eq] at hwf
      have hle1 : bfsRBase δ₀ cc n (k' + 1) ≤ bfsRBase δ₀ cc n (k + 1) := by
        dsimp only [bfsRBase, bfsInOff]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
          (List.mem_range.mp hk')) n) _
      exact lt_of_lt_of_le hwf hle1
    · have hX0_j : X0 j' = false := by
        rw [← readBit_fin X0 j']
        exact readBit_inputState_of_le (by dsimp only [bfsRBase, bfsInOff, n] at hj'; omega)
      have hne : Y' ≠ X0 := fun heq => by rw [heq, hX0_j] at hY't; cases hY't
      simp only [ket_apply, hne, ↓reduceIte]

private lemma bfs_q_err_le (C n : ℕ) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2) :
    let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n)
    (2 * (n : ℝ)) * ((bfsQ C n : ℝ) * err) ≤ 1 / 32 ∧ (bfsQ C n : ℝ) * err ≤ 1 / 32 := by
  intro err; have herr_nn : 0 ≤ err := pow_nonneg (by nlinarith) _
  have h2n : (2 * (n : ℝ)) * ((bfsQ C n : ℝ) * err) ≤ 1 / 32 := by
    dsimp only [err, bfsR, bfsKRep]; rw [← mul_assoc]
    exact two_mul_log_error_bound hδ0 hδ1 (bfsQ_pos C n) (n := n)
  refine ⟨h2n, ?_⟩
  by_cases hn0 : n = 0
  · have herr_le : err ≤ ((2 : ℝ) ^ (Nat.log 2 (bfsQ C n * 1) + 7))⁻¹ := by
      dsimp only [err, bfsR]; rw [hn0, Nat.zero_add]
      exact one_sub_two_mul_sq_pow_le_inv_two_pow hδ0 hδ1 _
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (bfsQ C n * 1)
    have h64 : 64 * bfsQ C n ≤ 2 ^ (Nat.log 2 (bfsQ C n * 1) + 7) := by
      rw [Nat.succ_eq_add_one] at hlt
      rw [show Nat.log 2 (bfsQ C n * 1) + 7 =
        (Nat.log 2 (bfsQ C n * 1) + 1) + 6 by omega, pow_add]; omega
    have hle1 : (bfsQ C n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (bfsQ C n * 1) + 7) / 64 := by
      have : (64 : ℝ) * (bfsQ C n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (bfsQ C n * 1) + 7) := by
        exact_mod_cast h64
      linarith
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (bfsQ C n * 1) + 7) := by positivity
    have hprod : (bfsQ C n : ℝ) * err ≤ 1 / 64 :=
      (mul_le_mul hle1 herr_le herr_nn (by positivity)).trans_eq (by field_simp)
    linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    nlinarith [mul_nonneg (Nat.cast_nonneg (bfsQ C n)) herr_nn]

private lemma bfsFin_of_inv {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (φ : CNF ℕ) (b_max : List Bool) (hb_len : b_max.length = φ.distinctVars.length)
    (hbsat : (assignPrefix φ b_max).Satisfiable)
    (Z : Fin (bfsWidthMain δ₀ cc (encCNF φ).length) → Bool)
    (hZ : bfsInv δ₀ cc φ b_max (encCNF φ).length (encCNF φ).length Z) :
    classicalRun (bfsFinStage δ₀ cc (encCNF φ).length) Z ∈
      accepting (bfsWidthMain δ₀ cc (encCNF φ).length) := by
  let n := (encCNF φ).length; have hv_le : φ.distinctVars.length ≤ n := length_distinctVars_le φ
  obtain ⟨hZx, hZ_ge, p, hp, hslot⟩ := hZ
  refine (bfsFinEval_prob δ₀ cc (encCNF φ) Z hZx (fun q hq =>
    hZ_ge q (by dsimp only [bfsRBase, bfsFinOff]; exact hq))).mpr ?_
  let st := List.ofFn fun i : Fin (bfsStateLen C n) => readBit Z (bfsInOff δ₀ cc n n + i.1)
  change bfsFinalFn C n (encCNF φ ++ st) = [true]; rw [bfsFinalFn_eq]; dsimp only
  have hlen_l : (encCNF φ).length = n := rfl
  rw [List.take_append_of_le_length hlen_l.ge, List.take_of_length_le hlen_l.le,
    List.drop_append_of_le_length hlen_l.ge, List.drop_of_length_le hlen_l.le, List.nil_append,
    cnfDecoder.decode_enc]
  have hok : ((List.range (logProgsLen C n)).any fun q =>
      evalDistinctVars φ (((st.drop (q * n)).take n).take φ.distinctVars.length)) = true := by
    refine List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, ?_⟩
    have hslot_eq : ((st.drop (p * n)).take n).take φ.distinctVars.length = b_max := by
      have hst_sub : (st.drop (p * n)).take n =
          List.ofFn fun i : Fin n => readBit Z (bfsInOff δ₀ cc n n + p * n + i.1) := by
        have hdrop : (st.drop (p * n)).length ≥ n := by
          rw [List.length_drop, show st.length = bfsStateLen C n from List.length_ofFn]
          have hmul := Nat.mul_le_mul_right n (show p + 1 ≤ bfsS C n from hp)
          rw [Nat.succ_mul] at hmul; dsimp only [bfsStateLen]; omega
        refine List.ext_getElem (by
          simp only [List.length_take, List.length_ofFn, min_eq_left hdrop]) fun i _ _ => by
          simp only [List.getElem_take, List.getElem_drop, st, List.getElem_ofFn, add_assoc]
      rw [hst_sub, ← min_eq_right hv_le]
      change (List.ofFn fun i : Fin n =>
        readBit Z (bfsInOff δ₀ cc n n + p * n + i.1)).take (min n φ.distinctVars.length) = _
      rw [hslot, min_eq_right hv_le, List.take_of_length_le hb_len.le]
    rw [hslot_eq]; obtain ⟨σ, hφσ, hbits⟩ := (mem_SAT_assignPrefix_iff φ b_max).mp hbsat
    refine (CNF.eval_congr fun u hu => ?_).trans hφσ
    have hidx := List.idxOf_lt_length_iff.mpr (CNF.mem_distinctVars.mpr hu)
    have hidx_bm : List.idxOf u φ.distinctVars < min φ.distinctVars.length b_max.length := by
      rw [hb_len, min_self]; exact hidx
    rw [List.getD_eq_getElem _ _ (hb_len.symm ▸ hidx), ← hbits _ hidx_bm, List.getElem_idxOf]
  simp only [hok, decide_true, Bool.true_and]

private lemma bfsMain_accept {C N₀ : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hle : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length → φ ∈ SAT →
      QicTimeBoundedWithGap (encCNF '' SAT) t δ₀ (encCNF φ) ≤ C * Nat.log 2 (encCNF φ).length)
    (φ : CNF ℕ) (hφ : φ ∈ SAT) (hNx : N₀ ≤ (encCNF φ).length) :
    (2 / 3 : ℝ) ≤ acceptProb (bfsWidthMain δ₀ cc (encCNF φ).length)
      (bfsGatesMain δ₀ cc (encCNF φ).length) (encCNF φ) := by
  classical
  set n := (encCNF φ).length; set N := bfsWidthMain δ₀ cc n
  obtain ⟨b_max, hb_len, hbsat, hmax⟩ := exists_lexMaxSatAssign φ hφ
  obtain ⟨_, hq_err_le⟩ := bfs_q_err_le C n hδ0 hδ1
  let err : ℝ := (1 - 2 * δ₀ ^ 2) ^ (bfsR C δ₀ n)
  obtain ⟨_, hn_prob⟩ := bfsMain_ind δ₀ cc hδ0 hδ1 hle φ hφ hNx b_max hb_len hbsat hmax
    hq_err_le n le_rfl
  have hpow_ge : (2 / 3 : ℝ) ≤ (1 - (bfsQ C n : ℝ) * err) ^ (2 * n) := by
    have hbern := one_sub_le_pow_two_mul (a := (bfsQ C n : ℝ) * err)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by nlinarith) _)) (by linarith) n
    linarith
  rw [Cslib.Quantum.acceptProb, Circuit.run, show bfsGatesMain δ₀ cc n =
    bfsRoundsUpTo δ₀ cc n n ++ bfsFinStage δ₀ cc n from rfl, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append, Circuit.measureProb_eval_ofCodes (bfsFinStage_cl δ₀ cc n),
    ← sum_filter, ← measureProb]
  have hmono := measureProb_mono
    (Circuit.eval (Circuit.ofCodes N (bfsRoundsUpTo δ₀ cc n n)) (ket (inputState N (encCNF φ))))
    (S := univ.filter (bfsInv δ₀ cc φ b_max (encCNF φ).length n))
    (fun Z hZ => mem_filter.mpr ⟨mem_univ _,
      bfsFin_of_inv δ₀ cc φ b_max hb_len hbsat Z (mem_filter.mp hZ).2⟩)
  exact hpow_ge.trans (hn_prob.trans hmono)

private lemma bfsMain_reject {C : ℕ} {t : ℕ → ℕ} (δ₀ : ℝ) (cc : LogBFSCircs C t)
    (x : List Bool) (hx_nmem : x ∉ encCNF '' SAT) :
    acceptProb (bfsWidthMain δ₀ cc x.length) (bfsGatesMain δ₀ cc x.length) x ≤ 1 / 3 := by
  classical
  set n := x.length; set N := bfsWidthMain δ₀ cc n
  have hrounds_bounds : ∀ g ∈ bfsRoundsUpTo δ₀ cc n n,
      n ≤ g.target ∧ g.target < bfsFinOff δ₀ cc n := by
    intro g hg; obtain ⟨k, hk, hgk⟩ := List.mem_flatMap.mp hg
    have hlt_n := List.mem_range.mp hk; have hwf := bfsRound_wf δ₀ cc n k hlt_n g hgk
    have h2 : bfsOutOff δ₀ cc n k + bfsStateLen C n ≤ bfsFinOff δ₀ cc n := by
      rw [bfsOutOff_eq]
      have : bfsInOff δ₀ cc n (k + 1) ≤ bfsInOff δ₀ cc n n := by
        dsimp [bfsInOff]; gcongr; exact hlt_n
      dsimp [bfsFinOff]; omega
    exact ⟨(by dsimp [bfsRBase, bfsInOff]; omega : n ≤ bfsRBase δ₀ cc n k).trans hwf.2.1,
      hwf.2.2.trans_le h2⟩
  have hrounds_supp : ∀ Z : Fin N → Bool, (∃ i < n, readBit Z i ≠ x.getD i false) ∨
      (∃ q, bfsFinOff δ₀ cc n ≤ q ∧ readBit Z q = true) →
      (Circuit.eval (Circuit.ofCodes N (bfsRoundsUpTo δ₀ cc n n))
        (ket (inputState N x))).ofLp Z = 0 := by
    intro Z hbad; rcases hbad with ⟨i, hi, hne⟩ | ⟨q, hq_ge, hqt⟩
    · have hN : x.length ≤ N ∧ i < N := by
        dsimp [N, bfsWidthMain, bfsResBit, bfsFinOff, bfsInOff]; omega
      have hne' : Z ⟨i, hN.2⟩ ≠ (inputState N x) ⟨i, hN.2⟩ := by
        rw [← readBit_fin Z ⟨i, hN.2⟩, ← readBit_fin (inputState N x) ⟨i, hN.2⟩]
        simpa [readBit_inputState hN.1 i] using hne
      exact eval_ofCodes_ket_eq_zero_of_target_ne
        (fun g hg => by have := (hrounds_bounds g hg).1; dsimp only; omega) hne'
    · have hqN : q < N := by
        by_contra hnot; rw [readBit_of_le Z (Nat.le_of_not_lt hnot)] at hqt; cases hqt
      refine eval_ofCodes_eq_zero_of_target_lt (k := bfsFinOff δ₀ cc n)
        (fun g hg => (hrounds_bounds g hg).2) (ket (inputState N x)) (fun Y ⟨j, hj, hYt⟩ => ?_)
        ⟨⟨q, hqN⟩, hq_ge, (readBit_fin Z ⟨q, hqN⟩).symm.trans hqt⟩
      have hX_j : inputState N x j = false := (readBit_fin (inputState N x) j).symm.trans
        (readBit_inputState_of_le (by dsimp [bfsFinOff, bfsInOff, n] at hj; omega))
      simp [ket_apply, show Y ≠ inputState N x from fun h => by rw [h, hX_j] at hYt; cases hYt]
  rw [Cslib.Quantum.acceptProb, Circuit.run, show bfsGatesMain δ₀ cc n =
    bfsRoundsUpTo δ₀ cc n n ++ bfsFinStage δ₀ cc n from rfl, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append, Circuit.measureProb_eval_ofCodes (bfsFinStage_cl δ₀ cc n)]
  have hzero_amp : ∀ Z ∈ univ.filter (fun Z : Fin N → Bool =>
      classicalRun (bfsFinStage δ₀ cc n) Z ∈ accepting N), ‖(Circuit.eval (Circuit.ofCodes N
        (bfsRoundsUpTo δ₀ cc n n)) (ket (inputState N x))).ofLp Z‖ ^ 2 = 0 := by
    intro Z hZ
    have hbad : (∃ i < n, readBit Z i ≠ x.getD i false) ∨
        (∃ q, bfsFinOff δ₀ cc n ≤ q ∧ readBit Z q = true) := by
      by_contra hgood; push Not at hgood
      have hfin := (bfsFinEval_prob δ₀ cc x Z hgood.1
        (fun q hq => Bool.eq_false_iff.mpr (hgood.2 q hq))).mp (mem_filter.mp hZ).2
      rw [bfsFinalFn_eq] at hfin
      rw [List.take_append_of_le_length (le_refl n), List.take_of_length_le (le_refl n),
        List.drop_append_of_le_length (le_refl n), List.drop_of_length_le (le_refl n),
        List.nil_append] at hfin
      have hdec_and := Bool.and_eq_true_iff.mp (by simpa using hfin :
        decide (encCNF (cnfDecoder.decode x) = x) && ((List.range (logProgsLen C n)).any fun p =>
          evalDistinctVars (cnfDecoder.decode x) ((((List.ofFn fun i : Fin (bfsStateLen C n) =>
            readBit Z (bfsInOff δ₀ cc n n + i.1)).drop (p * n)).take n).take
              (cnfDecoder.decode x).distinctVars.length)) = true)
      obtain ⟨p, _, hp_eval⟩ := List.any_eq_true.mp hdec_and.2
      exact hx_nmem ⟨cnfDecoder.decode x, ⟨_, hp_eval⟩, of_decide_eq_true hdec_and.1⟩
    rw [hrounds_supp Z hbad, norm_zero, sq, mul_zero]
  rw [Finset.sum_eq_zero fun Z _ => by
    split_ifs with hacc <;> [exact hzero_amp Z (mem_filter.mpr ⟨mem_univ _, hacc⟩); rfl]]; norm_num

end LogBFSHelpers

theorem isQuantum_of_exists_uniform_logBFS {C N₀ : ℕ} {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hle : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length → φ ∈ SAT →
      QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) ≤ C * Nat.log 2 (encCNF φ).length) :
    (encCNF '' SAT) ∈ BQP encBits := by
  classical
  let δ₀ : ℝ := min ε₀ (1 / 2)
  have hδ0 : 0 < δ₀ := lt_min hε₀ (by norm_num); have hδ1 : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hle' : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length → φ ∈ SAT →
      QicTimeBoundedWithGap (encCNF '' SAT) t δ₀ (encCNF φ) ≤ C * Nat.log 2 (encCNF φ).length :=
    fun φ hN hφ => (QicTimeBoundedWithGap_mono_eps hδ0.le (min_le_left _ _) _).trans (hle φ hN hφ)
  let table : List (List Bool) :=
    (allBitsLe N₀).filter fun x => decide (x.length < N₀ ∧ x ∈ encCNF '' SAT)
  have htable_iff : ∀ x : List Bool, x.length < N₀ → (x ∈ table ↔ x ∈ encCNF '' SAT) :=
    fun x hx => by simp [table, mem_allBitsLe_of_length_le hx.le, hx]
  let smallPred : ℕ × List Bool → Bool := fun p => decide (p.2 ∈ table)
  have hsmallBits : ComputableInPolyTime (fun p : ℕ × List Bool => [smallPred p])
      (encPair encUnary encBits) encBits :=
    (ComputableInPolyTime.ite (computableInPolyTime_evalListMem table (.snd _ _))
      (.const (encOut := encBits) [true]) (.const (encOut := encBits) [false])).of_enc_eq
        fun p => by dsimp only [smallPred]; cases hsp : decide (p.2 ∈ table) <;> simp
  obtain ⟨smallCirc, hsmallCircCode, hsmallCircEval⟩ := CircuitValue.exists_uniformCircuitFamily
    ComputableInPolyTime.id' (ComputableInPolyTime.const 1) hsmallBits
  let smallF := UniformCircuitFamily.ofBooleanCircuits (fun n => smallCirc n) hsmallCircCode
  let cc : LogBFSCircs C t := mkLogBFSCircs C t ht_comp
  have hltN₀ : ComputableInPolyTime (fun n => decide (n < N₀)) encUnary encBool :=
    ComputableInPolyTime.unary_lt.comp (ComputableInPolyTime.id'.prod (.const N₀))
  have hW_ge (n : ℕ) : n ≤ bfsWidthMain δ₀ cc n ∧ 0 < bfsWidthMain δ₀ cc n := by
    dsimp [bfsWidthMain, bfsResBit, bfsFinOff, bfsInOff]; omega
  let F : UniformCircuitFamily :=
    { width := fun n => if decide (n < N₀) = true then smallF.width n else bfsWidthMain δ₀ cc n
      gates := fun n => if decide (n < N₀) = true then smallF.gates n else bfsGatesMain δ₀ cc n
      computableInPolyTime_width := ComputableInPolyTime.ite' hltN₀
        smallF.computableInPolyTime_width (bfsWidthMain_poly δ₀ cc ht_comp)
      computableInPolyTime_gates := ComputableInPolyTime.ite' hltN₀
        smallF.computableInPolyTime_gates (bfsGatesMain_poly δ₀ cc ht_comp)
      le_width := fun n => by by_cases h : n < N₀ <;> simp [h, smallF.le_width n, (hW_ge n).1]
      width_pos := fun n => by by_cases h : n < N₀ <;> simp [h, smallF.width_pos n, (hW_ge n).2]
      wellFormed := fun n g hg => by
        by_cases h : n < N₀ <;> simp only [h, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte] at hg ⊢
        · exact smallF.wellFormed n g hg
        · exact bfsGatesMain_wf δ₀ cc n g hg }
  refine ⟨F, fun x => ?_⟩; simp only [encBits_apply]
  by_cases hxN₀ : x.length < N₀
  · have hprob : F.acceptProb x = if x ∈ table then 1 else 0 := by
      have hsmall : F.acceptProb x = smallF.acceptProb x := by
        simp [UniformCircuitFamily.acceptProb, F, hxN₀]
      rw [hsmall, UniformCircuitFamily.acceptProb_ofBooleanCircuits _ hsmallCircCode]
      have heval := hsmallCircEval x.length (fun i => x[i]) 0
      rw [show (List.ofFn fun i : Fin x.length => x[i]) = x from List.ofFn_getElem] at heval
      by_cases hx' : x ∈ table <;> simp [smallPred, hx'] at heval <;> simp [heval, hx']
    rw [hprob]; refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp [(htable_iff x hxN₀).mpr hx]; norm_num
    · have hnt : x ∉ table := fun h => hx ((htable_iff x hxN₀).mp h); simp [hnt]
  · have hF_acc : F.acceptProb x = acceptProb (bfsWidthMain δ₀ cc x.length)
        (bfsGatesMain δ₀ cc x.length) x := by rw [UniformCircuitFamily.acceptProb]; simp [F, hxN₀]
    rw [hF_acc]
    exact ⟨fun ⟨φ, hφ, hx_eq⟩ => hx_eq ▸ bfsMain_accept δ₀ cc hδ0 hδ1 hle' φ hφ
        (hx_eq ▸ Nat.le_of_not_lt hxN₀), fun hx_nmem => bfsMain_reject δ₀ cc x hx_nmem⟩

/-- **Theorem 4, Part 1 (`SAT ∈ BQP` helper)**: if fixed-gap `Qic^t(encCNF φ : SAT)` is
logarithmically bounded for all sufficiently long satisfiable CNF formulas `φ` (where `t` is
polytime-computable in unary), then `SAT ∈ BQP encCNF`. -/
theorem SAT_mem_BQP_of_qicWithGap_le_log {C N₀ : ℕ} {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hle : ∀ φ : CNF ℕ, N₀ ≤ (encCNF φ).length → φ ∈ SAT →
      QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) ≤ C * Nat.log 2 (encCNF φ).length) :
    SAT ∈ BQP encCNF :=
  SAT_mem_BQP_of_encCNF_image (isQuantum_of_exists_uniform_logBFS ht_comp hε₀ hle)

/-- **Theorem 4, Part 1**: if `NP ⊈ BQP`, then for every constant `C : ℕ`, every length threshold
`N₀ : ℕ`, every polytime-computable time bound `t : ℕ → ℕ`, and every fixed gap `ε₀ > 0`, there
exists a satisfiable CNF formula `φ` with `N₀ ≤ (encCNF φ).length` and
`C * Nat.log 2 (encCNF φ).length < QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ)`. -/
theorem qicWithGap_sat_omega_log_of_not_NP_subset_BQP
    (hNP : ¬ NP encBits ⊆ BQP encBits) (C N₀ : ℕ) {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ φ : CNF ℕ, N₀ ≤ (encCNF φ).length ∧ φ ∈ SAT ∧
      (C * Nat.log 2 (encCNF φ).length : ℕ∞) <
        QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) := by
  by_contra hnot; push Not at hnot
  exact (not_NP_subset_BQP_implies_SAT_not_mem_BQP hNP)
    (SAT_mem_BQP_of_qicWithGap_le_log ht_comp hε₀ hnot)

end Papers.arxiv_2510_01953
