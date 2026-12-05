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

public import Papers.arxiv_2510_01953.QueasySat

import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extend-and-Prune Lemma and Queasy SAT Instances (Lemma 3 & Theorem 3)

This module completes the formalization of Section 5.1 of
"Formal Framework for Quantum Advantage":
1. The extend-and-prune factoring machine `pruneFactor`, its loop invariant, and its
   sub-exponential time bound assuming low classical instance complexity on `FAC`.
2. **Lemma 3 (`lemma:pruning`)**: `factoring_infinitely_many_high_ic` and
   `factoring_infinitely_many_deltaIc`.
3. **Theorem 3 (`thm:infqueasy`)**: `infinitely_many_queasy_sat` assuming `FactoringHard ε` and
   `FAC ∈ BQP encFAC`, together with joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

theorem qMainComputableInO_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ d : ℕ, ComputableInO f encIn encOut
      (fun a => ((encIn a).length + 1) ^ d) (fun a => ((encIn a).length + 1) ^ d) := by
  obtain ⟨t, s, ht, hs, k, State, _, tm, htm⟩ := hf
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨max dt ds, max ct cs + 1, ⟨k, State, inferInstance, tm, fun a => ?_⟩, fun a => ?_⟩
  · have hpow_t : ((encIn a).length + 1) ^ dt ≤ ((encIn a).length + 1) ^ max dt ds + 1 :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans (Nat.le_succ _)
    have hpow_s : ((encIn a).length + 1) ^ ds ≤ ((encIn a).length + 1) ^ max dt ds + 1 :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)).trans (Nat.le_succ _)
    refine ⟨(htm a).1, (htm a).2.1.mono ?_, (htm a).2.2.mono ?_⟩
    · exact (hct (encIn a).length).trans
        (Nat.mul_le_mul ((le_max_left ct cs).trans (Nat.le_succ _)) hpow_t)
    · exact (hcs (encIn a).length).trans
        (Nat.mul_le_mul ((le_max_right ct cs).trans (Nat.le_succ _)) hpow_s)
  · have hpow_t : ((encIn a).length + 1) ^ dt ≤ ((encIn a).length + 1) ^ max dt ds + 1 :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans (Nat.le_succ _)
    exact (htm a).length_output_le.trans
      ((hct (encIn a).length).trans
        (Nat.mul_le_mul ((le_max_left ct cs).trans (Nat.le_succ _)) hpow_t))

private theorem computableInPolyTime_ofBits :
    ComputableInPolyTime ofBits encBits encNat :=
  ComputableInPolyTime.bitsToNat

private theorem computableInPolyTime_listReverse :
    ComputableInPolyTime (List.reverse (α := Bool)) encBits encBits :=
  ComputableInPolyTime.bitsReverse

/-! ### Section 1: Extend-and-Prune Algorithm and Contradiction -/

/-- State tuple `(x, rem, good, pos, best)` of the extend-and-prune loop. -/
abbrev PruneState : Type :=
  Option (ℕ × ℕ × List (List Bool) × List (List Bool) × ℕ)

/-- Binary string encoding for `PruneState`. -/
abbrev encPrune : PruneState ↪ List Bool :=
  encOption (encPair encNat (encPair encUnary
    (encPair (encList encBits) (encPair (encList encBits) encNat))))

/-- Update the best prime divisor of `x` from surviving candidate bitstrings `pos`. -/
@[expose] def pruneBestStep (primeB : ℕ → Bool) (x best : ℕ)
    (pos : List (List Bool)) : ℕ :=
  pos.foldl (fun acc b =>
    let q := ofBits b
    if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
        decide (acc < q) then q else acc) best

theorem pruneBestStep_le_max {primeB : ℕ → Bool} (x best : ℕ)
    (pos : List (List Bool)) : pruneBestStep primeB x best pos ≤ max x best := by
  have hgen (l : List (List Bool)) (acc : ℕ) (hax : acc ≤ max x best) :
      l.foldl (fun acc b =>
        let q := ofBits b
        if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
            decide (acc < q) then q else acc) acc ≤ max x best := by
    induction l generalizing acc with
    | nil => exact hax
    | cons hd tl ih =>
      refine ih _ ?_
      dsimp only
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1.1.2.trans (le_max_left _ _)
      · exact hax
  exact hgen pos best (le_max_right _ _)

theorem pruneBestStep_le {primeB : ℕ → Bool} {x best : ℕ} (hbx : best ≤ x)
    (pos : List (List Bool)) : pruneBestStep primeB x best pos ≤ x := by
  have hgen (l : List (List Bool)) (acc : ℕ) (hax : acc ≤ x) :
      l.foldl (fun acc b =>
        let q := ofBits b
        if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
            decide (acc < q) then q else acc) acc ≤ x := by
    induction l generalizing acc with
    | nil => exact hax
    | cons hd tl ih =>
      refine ih _ ?_
      dsimp only
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1.1.2
      · exact hax
  exact hgen pos best hbx

theorem pruneBestStep_mono_le {primeB : ℕ → Bool} {x best : ℕ}
    (pos : List (List Bool)) : best ≤ pruneBestStep primeB x best pos := by
  have hgen (l : List (List Bool)) (acc : ℕ) :
      acc ≤ l.foldl (fun acc b =>
        let q := ofBits b
        if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
            decide (acc < q) then q else acc) acc := by
    induction l generalizing acc with
    | nil => exact le_rfl
    | cons hd tl ih =>
      have hstep : acc ≤
          if decide (2 ≤ ofBits hd) && decide (ofBits hd ≤ x) && primeB (ofBits hd) &&
              decide (x % ofBits hd = 0) && decide (acc < ofBits hd)
          then ofBits hd else acc := by
        split_ifs with h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.2.le
        · exact le_rfl
      exact hstep.trans (ih _)
  exact hgen pos best

theorem pruneBestStep_ok {primeB : ℕ → Bool}
    (hprime_spec : ∀ n, n.Prime ↔ primeB n = true) {x best : ℕ}
    (hb_ok : best = 0 ∨ (best.Prime ∧ best ∣ x)) (pos : List (List Bool)) :
    pruneBestStep primeB x best pos = 0 ∨
      ((pruneBestStep primeB x best pos).Prime ∧ pruneBestStep primeB x best pos ∣ x) := by
  have hgen (l : List (List Bool)) (acc : ℕ) (ha_ok : acc = 0 ∨ (acc.Prime ∧ acc ∣ x)) :
      l.foldl (fun acc b =>
        let q := ofBits b
        if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
            decide (acc < q) then q else acc) acc = 0 ∨
        ((l.foldl (fun acc b =>
          let q := ofBits b
          if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
              decide (acc < q) then q else acc) acc).Prime ∧
         (l.foldl (fun acc b =>
          let q := ofBits b
          if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
              decide (acc < q) then q else acc) acc) ∣ x) := by
    induction l generalizing acc with
    | nil => exact ha_ok
    | cons hd tl ih =>
      refine ih _ ?_
      dsimp only
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact Or.inr ⟨(hprime_spec _).mpr h.1.1.2, Nat.dvd_of_mod_eq_zero h.1.2⟩
      · exact ha_ok
  exact hgen pos best hb_ok

theorem pruneBestStep_ge_of_mem {primeB : ℕ → Bool}
    (hprime_spec : ∀ n, n.Prime ↔ primeB n = true) {x best : ℕ}
    (hx : 2 ≤ x) (pos : List (List Bool)) {b : List Bool} (hb : b ∈ pos)
    (hp : (ofBits b).Prime) (hdvd : ofBits b ∣ x) :
    ofBits b ≤ pruneBestStep primeB x best pos := by
  have hgen (l : List (List Bool)) (acc : ℕ) (hmem : b ∈ l) :
      ofBits b ≤ l.foldl (fun acc c =>
        let q := ofBits c
        if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
            decide (acc < q) then q else acc) acc := by
    induction l generalizing acc with
    | nil => cases hmem
    | cons hd tl ih =>
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hle : ofBits b ≤
            (if decide (2 ≤ ofBits b) && decide (ofBits b ≤ x) && primeB (ofBits b) &&
                decide (x % ofBits b = 0) && decide (acc < ofBits b)
            then ofBits b else acc) := by
          have h2 : 2 ≤ ofBits b := hp.two_le
          have hqx : ofBits b ≤ x := Nat.le_of_dvd (by omega) hdvd
          have hpb : primeB (ofBits b) = true := (hprime_spec _).mp hp
          have hmod : x % ofBits b = 0 := Nat.mod_eq_zero_of_dvd hdvd
          by_cases hac : acc < ofBits b
          · simp [h2, hqx, hpb, hmod, hac]
          · simp [h2, hqx, hpb, hmod, hac]; omega
        refine hle.trans ?_
        have hstep_mono : ∀ (tl' : List (List Bool)) (a₀ : ℕ),
            a₀ ≤ tl'.foldl (fun acc c =>
              let q := ofBits c
              if decide (2 ≤ q) && decide (q ≤ x) && primeB q && decide (x % q = 0) &&
                  decide (acc < q) then q else acc) a₀ := fun tl' a₀ =>
          pruneBestStep_mono_le tl'
        exact hstep_mono tl _
      · exact ih _ htl
  exact hgen pos best hb

private theorem computableInPolyTime_pruneBestStep {primeB : ℕ → Bool}
    (hprime : ComputableInPolyTime primeB encNat encBool) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List Bool) => pruneBestStep primeB q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) (encList encBits)) encNat := by
  let encP := encPair (encPair encNat encNat) (encList encBits)
  let encStep := encPair (encPair (encPair encNat encNat) encNat) encBits
  have hx0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List Bool => p.1.1.1)
      encStep encNat :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hacc0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List Bool => p.1.2)
      encStep encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hb0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List Bool => p.2)
      encStep encBits :=
    ComputableInPolyTime.snd _ _
  have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List Bool => ofBits p.2)
      encStep encNat :=
    computableInPolyTime_ofBits.comp hb0
  have h2le : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List Bool => decide (2 ≤ ofBits p.2))
      encStep encBool :=
    ComputableInPolyTime.binary_le.comp ((ComputableInPolyTime.const 2).prod hq)
  have hqx : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool => decide (ofBits p.2 ≤ p.1.1.1)) encStep encBool :=
    ComputableInPolyTime.binary_le.comp (hq.prod hx0)
  have hpr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List Bool => primeB (ofBits p.2))
      encStep encBool :=
    hprime.comp hq
  have hmod : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool => decide (p.1.1.1 % ofBits p.2 = 0))
      encStep encBool :=
    (ComputableInPolyTime.binary_mod.comp (hx0.prod hq)).decide_eq' (.const 0)
  have hlt : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool => decide (p.1.2 < ofBits p.2)) encStep encBool :=
    ComputableInPolyTime.binary_lt.comp (hacc0.prod hq)
  have hcond : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool =>
        decide (2 ≤ ofBits p.2) && decide (ofBits p.2 ≤ p.1.1.1) &&
          primeB (ofBits p.2) && decide (p.1.1.1 % ofBits p.2 = 0) &&
          decide (p.1.2 < ofBits p.2))
      encStep encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (h2le.prod hqx)).prod hpr)).prod hmod)).prod hlt)
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool =>
        if decide (2 ≤ ofBits p.2) && decide (ofBits p.2 ≤ p.1.1.1) &&
            primeB (ofBits p.2) && decide (p.1.1.1 % ofBits p.2 = 0) &&
            decide (p.1.2 < ofBits p.2)
        then ofBits p.2 else p.1.2)
      encStep encNat :=
    ComputableInPolyTime.ite' hcond hq hacc0
  let parF : (ℕ × ℕ) × List (List Bool) → ℕ × ℕ := fun p => p.1
  let listF : (ℕ × ℕ) × List (List Bool) → List (List Bool) := fun p => p.2
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encP) (encP := encPair encNat encNat) (encA := encBits)
    (encL := encList encBits) (encB := encNat)
    (par := parF) (list := listF) (init := fun p => p.1.2)
    (step := fun xb acc b =>
      let q := ofBits b
      if decide (2 ≤ q) && decide (q ≤ xb.1) && primeB q && decide (xb.1 % q = 0) &&
          decide (acc < q) then q else acc)
    (ComputableInPolyTime.fst (encPair encNat encNat) (encList encBits))
    (ComputableInPolyTime.snd (encPair encNat encNat) (encList encBits))
    ((ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.fst (encPair encNat encNat) (encList encBits)))
    (by simpa only [Function.comp_def] using hstep)
    (growth := fun p => (encP p).length) PolyBounded.self
    (fun p acc b _ => by
      dsimp only
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hqle : ofBits b ≤ p.1.1 := h.1.1.1.2
        have hsz : (encNat (ofBits b)).length ≤ (encNat p.1.1).length := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact Nat.size_le_size hqle
        simp only [encP, length_encPair]
        omega
      · exact Nat.le_add_right _ _)
  simpa only [pruneBestStep, parF, listF] using hfold

/-- Single extend-and-prune iteration filtering consistent programs and surviving prefixes. -/
@[expose] def pruneStep (t : ℕ → ℕ) (primeB : ℕ → Bool) (s : PruneState) : PruneState :=
  match s with
  | none => none
  | some (x, rem, good, pos, best) =>
    if rem = 0 then none
    else
      let good' := good.filter fun P =>
        (pos.filter fun b => acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty
      let pos1 := pos.filter fun b =>
        (good'.find? fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome
      let best' := pruneBestStep primeB x best pos1
      some (x, rem - 1, good', extendBits pos1, best')

theorem listMax_length_le_encList (l : List (List Bool)) :
    listMax List.length l ≤ (encList encBits l).length := by
  refine listMax_le fun b hb => ?_
  have h := length_le_encList_of_mem encBits hb
  simpa only [encBits_apply] using h

private theorem computableInO_acceptsTest {t : ℕ → ℕ} (htc : TimeConstructible t) :
    ∃ D_t : ℕ, 1 ≤ D_t ∧ ComputableInO
      (fun q : (List Bool × ℕ) × List Bool => acceptsInTime t q.1.1 (encFAC (q.1.2, q.2.reverse)))
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t) := by
  obtain ⟨D_a, hacc_O⟩ := computableInO_acceptsInTime htc
  let encXB := encPair encNat encBits
  have hencFAC_poly : ComputableInPolyTime (fun xb : ℕ × List Bool => (encFAC xb : List Bool))
      encXB encBits :=
    ComputableInPolyTime.of_eq (f := fun xb : ℕ × List Bool => encFAC xb) fun _ => rfl
  have hrev_poly : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, p.2.reverse))
      encXB encXB :=
    (ComputableInPolyTime.fst encNat encBits).prod
      (computableInPolyTime_listReverse.comp (ComputableInPolyTime.snd encNat encBits))
  have hfac_rev : ComputableInPolyTime
      (fun p : ℕ × List Bool => (encFAC (p.1, p.2.reverse) : List Bool)) encXB encBits :=
    hencFAC_poly.comp hrev_poly
  obtain ⟨D_f, hfac_O⟩ := qMainComputableInO_of_polyTime hfac_rev
  let encQ := encPair (encPair encBits encNat) encBits
  let D_t := D_a + D_f + 2
  have hP := (ComputableInO.fst encBits encNat).comp
    (ComputableInO.fst (encPair encBits encNat) encBits)
  have hX := (ComputableInO.snd encBits encNat).comp
    (ComputableInO.fst (encPair encBits encNat) encBits)
  have hB := ComputableInO.snd (encPair encBits encNat) encBits
  have hW := hfac_O.comp (hX.prod hB)
  have hcomp := (hacc_O.comp (hP.prod hW)).of_enc_eq
    (g := fun q : (List Bool × ℕ) × List Bool =>
      acceptsInTime t q.1.1 (encFAC (q.1.2, q.2.reverse)))
    fun _ => rfl
  refine ⟨D_t, by omega, hcomp.mono 34 (fun q => ?_) (fun q => ?_)⟩
  all_goals
    · dsimp only [Function.comp_def]
      have hw_len : (encFAC (q.1.2, q.2.reverse)).length =
          2 * (encNat q.1.2).length + 1 + q.2.length := by
        simp only [encFAC_apply, length_encPair, encBits_apply, List.length_reverse]
      let L := 2 * (encNat q.1.2).length + 1 + q.2.length
      let A := q.1.1.length + L + 2
      let T := t L + 1
      have hA1 : 1 ≤ A := by omega
      have hT1 : 1 ≤ T := by omega
      have h1T : 1 ≤ T ^ D_t := Nat.one_le_pow _ _ hT1
      have hA_pow : A ^ D_a ≤ A ^ D_t := Nat.pow_le_pow_right hA1 (by omega)
      have hT_pow : T ^ D_a ≤ T ^ D_t := Nat.pow_le_pow_right hT1 (by omega)
      have hprod : A ^ D_a * T ^ D_a ≤ A ^ D_t * T ^ D_t := Nat.mul_le_mul hA_pow hT_pow
      have hxb_len : (encPair encNat encBits (q.1.2, q.2)).length + 1 ≤ A := by
        simp only [length_encPair, encBits_apply]; omega
      have hxb_pow : ((encPair encNat encBits (q.1.2, q.2)).length + 1) ^ D_f ≤
          A ^ D_t * T ^ D_t :=
        ((Nat.pow_le_pow_left hxb_len D_f).trans
          (Nat.pow_le_pow_right hA1 (by omega : D_f ≤ D_t))).trans
          (Nat.le_mul_of_pos_right _ h1T)
      have hq_len : (encQ q).length ≤ 6 * A := by
        simp only [encQ, length_encPair, encBits_apply]; omega
      have hq1_len : (encPair encBits encNat q.1).length ≤ (encQ q).length := by
        simp only [encQ, length_encPair]; omega
      have hq_pow : (encQ q).length ≤ 6 * (A ^ D_t * T ^ D_t) := by
        have hA_self : A ≤ A ^ D_t := Nat.le_self_pow (by omega) _
        have hA_at : A ≤ A ^ D_t * T ^ D_t := hA_self.trans (Nat.le_mul_of_pos_right _ h1T)
        omega
      rw [hw_len]
      have hsum : (encQ q).length + (encPair encBits encNat q.1).length +
          ((encQ q).length + (encPair encBits encNat q.1).length + (encQ q).length +
          ((encXB (q.1.2, q.2)).length + 1) ^ D_f) +
          A ^ D_a * T ^ D_a ≤ 34 * (A ^ D_t * T ^ D_t) := by
        dsimp only [A, L, T, encQ, encXB] at hq_pow hq1_len hxb_pow hprod ⊢
        omega
      dsimp only [A, L, T, encQ, encXB] at hsum ⊢
      exact hsum.trans (Nat.mul_le_mul_left 34 (Nat.le_add_right _ 1))

private lemma add_head_inner {a b c d A B : ℕ} (ha : a ≤ A) (hbc : b + c + d ≤ B) :
    a + b + c + d ≤ A + B := by
  omega

private theorem atMostOne_hpar :
    ComputableInO (fun q : (ℕ × List (List Bool)) × List Bool => (q.2, q.1.1))
      (encPair (encPair encNat (encList encBits)) encBits) (encPair encBits encNat)
      (fun q => 3 * ((encPair (encPair encNat (encList encBits)) encBits q).length + 1))
      (fun q => 3 * ((encPair (encPair encNat (encList encBits)) encBits q).length + 1)) := by
  have hp := (ComputableInO.snd (encPair encNat (encList encBits)) encBits).prod
    ((ComputableInO.fst encNat (encList encBits)).comp
      (ComputableInO.fst (encPair encNat (encList encBits)) encBits))
  exact hp.mono 3
    (by rintro ⟨⟨x, pos⟩, P⟩; simp only [length_encPair]; omega)
    (by rintro ⟨⟨x, pos⟩, P⟩; simp only [length_encPair]; omega)

private theorem atMostOne_hcommon {t : ℕ → ℕ} (ht_mono : Monotone t) {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (q : (ℕ × List (List Bool)) × List Bool) {M T : ℕ}
    (hM : M = (encPair (encPair encNat (encList encBits)) encBits q).length + 1)
    (hT : T = t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1) :
    (encList encBits q.1.2).length ≤ M ∧
    ((encPair encBits encNat (q.2, q.1.1)).length + (encList encBits q.1.2).length +
      listMax (fun b =>
        (q.2.length + (2 * (encNat q.1.1).length + 1 + b.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.1).length + 1 + b.length) + 1) ^ D_t) q.1.2 ≤
      (3 + 4 ^ D_t) * (M ^ D_t * T ^ D_t)) := by
  have hM1 : 1 ≤ M := by omega
  have hT1 : 1 ≤ T := by omega
  have h1Td : 1 ≤ T ^ D_t := Nat.one_le_pow _ _ hT1
  have hM_mt : M ≤ M ^ D_t * T ^ D_t :=
    (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ h1Td)
  have hencPos : (encList encBits q.1.2).length ≤ M := by
    rw [hM]; simp only [length_encPair]; omega
  have hencPar : (encPair encBits encNat (q.2, q.1.1)).length ≤ 2 * M := by
    rw [hM]; simp only [length_encPair, encBits_apply]; omega
  have hlmax : listMax (fun b =>
      (q.2.length + (2 * (encNat q.1.1).length + 1 + b.length) + 2) ^ D_t *
      (t (2 * (encNat q.1.1).length + 1 + b.length) + 1) ^ D_t) q.1.2 ≤
      4 ^ D_t * (M ^ D_t * T ^ D_t) := by
    refine listMax_le fun b hb => ?_
    have hbl : b.length ≤ (encList encBits q.1.2).length := by
      simpa only [encBits_apply] using length_le_encList_of_mem encBits hb
    have hQbound : q.2.length + 2 * (encNat q.1.1).length +
        (encList encBits q.1.2).length + 4 ≤ M := by
      rw [hM]; simp only [length_encPair, encBits_apply]; omega
    have hbm : b.length ≤ listMax List.length q.1.2 := le_listMax (f := List.length) hb
    have hbase : q.2.length + (2 * (encNat q.1.1).length + 1 + b.length) + 2 ≤ 4 * M := by omega
    have ht : t (2 * (encNat q.1.1).length + 1 + b.length) + 1 ≤ T := by
      rw [hT]; exact Nat.add_le_add_right (ht_mono (by omega)) 1
    calc (q.2.length + (2 * (encNat q.1.1).length + 1 + b.length) + 2) ^ D_t *
          (t (2 * (encNat q.1.1).length + 1 + b.length) + 1) ^ D_t
        ≤ (4 * M) ^ D_t * T ^ D_t :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.pow_le_pow_left ht _)
      _ = 4 ^ D_t * (M ^ D_t * T ^ D_t) := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hinner : (encPair encBits encNat (q.2, q.1.1)).length + (encList encBits q.1.2).length +
      listMax (fun b =>
        (q.2.length + (2 * (encNat q.1.1).length + 1 + b.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.1).length + 1 + b.length) + 1) ^ D_t) q.1.2 ≤
      (3 + 4 ^ D_t) * (M ^ D_t * T ^ D_t) := by
    have h3 : (encPair encBits encNat (q.2, q.1.1)).length + (encList encBits q.1.2).length ≤
        3 * (M ^ D_t * T ^ D_t) := by omega
    calc _ ≤ 3 * (M ^ D_t * T ^ D_t) + 4 ^ D_t * (M ^ D_t * T ^ D_t) :=
          Nat.add_le_add h3 hlmax
      _ = (3 + 4 ^ D_t) * (M ^ D_t * T ^ D_t) := by ring
  exact ⟨hencPos, hinner⟩

private theorem atMostOne_hlist :
    ComputableInO (fun q : (ℕ × List (List Bool)) × List Bool => q.1.2)
      (encPair (encPair encNat (encList encBits)) encBits) (encList encBits)
      (fun q => 2 * ((encPair (encPair encNat (encList encBits)) encBits q).length + 1))
      (fun q => 2 * ((encPair (encPair encNat (encList encBits)) encBits q).length + 1)) := by
  have hp := (ComputableInO.snd encNat (encList encBits)).comp
    (ComputableInO.fst (encPair encNat (encList encBits)) encBits)
  exact hp.mono 2
    (by rintro ⟨⟨x, l⟩, b⟩; simp only [length_encPair]; omega)
    (by rintro ⟨⟨x, l⟩, b⟩; simp only [length_encPair]; omega)

private lemma list_MT_pack (M T D : ℕ) (hM : 1 ≤ M) (hT : 1 ≤ T) :
    M ≤ M ^ (D + 2) * T ^ (D + 2) ∧
      M ^ (D + 1) * T ^ D ≤ M ^ (D + 2) * T ^ (D + 2) ∧
      M ^ D * T ^ D ≤ M ^ (D + 2) * T ^ (D + 2) := by
  have h1 : M ≤ M ^ (D + 2) * T ^ (D + 2) :=
    (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hT))
  have h2 : M ^ (D + 1) * T ^ D ≤ M ^ (D + 2) * T ^ (D + 2) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hM (by omega)) (Nat.pow_le_pow_right hT (by omega))
  have h3 : M ^ D * T ^ D ≤ M ^ (D + 2) * T ^ (D + 2) :=
    ((Nat.le_mul_of_pos_left _ hM).trans_eq (by rw [← mul_assoc, ← pow_succ'])).trans h2
  exact ⟨h1, h2, h3⟩

private lemma enc_head_le_six (L : ℕ) : L + 3 * (L + 1) + 2 * (L + 1) ≤ 6 * (L + 1) := by
  omega

private theorem computableInO_atMostOne {t : ℕ → ℕ} (ht_mono : Monotone t)
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)) :
    ∃ D₁ : ℕ, 1 ≤ D₁ ∧ ComputableInO
      (fun q : (ℕ × List (List Bool)) × List Bool =>
        (q.1.2.filter fun b => acc q.2 q.1.1 b).tail.isEmpty)
      (encPair (encPair encNat (encList encBits)) encBits) encBool
      (fun q => ((encPair (encPair encNat (encList encBits)) encBits q).length + 1) ^ D₁ *
        (t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1) ^ D₁)
      (fun q => ((encPair (encPair encNat (encList encBits)) encBits q).length + 1) ^ D₁ *
        (t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1) ^ D₁) := by
  let encQ := encPair (encPair encNat (encList encBits)) encBits
  have htail := (ComputableInO.isEmpty' (ComputableInO.tail'.comp'
    (ComputableInO.filterWith htest atMostOne_hpar atMostOne_hlist))).of_enc_eq
      (g := fun q : (ℕ × List (List Bool)) × List Bool =>
        (q.1.2.filter fun b => acc q.2 q.1.1 b).tail.isEmpty) fun _ => rfl
  have htail_le : ∀ l : List (List Bool),
      (encList encBits l.tail).length ≤ (encList encBits l).length := fun
    | [] => le_rfl
    | _ :: _ => by rw [List.tail_cons, encList_cons, List.length_append]; omega
  let D₁ := D_t + 2
  refine ⟨D₁, by omega, htail.mono (2 * 4 ^ D_t + 25) ?_ ?_⟩
  · intro q
    set M := (encQ q).length + 1 with hM_eq
    set T := t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1 with hT_eq
    obtain ⟨hencPos, hinner⟩ := atMostOne_hcommon ht_mono hDt1 q hM_eq hT_eq
    obtain ⟨hM_le1, hMT_le, -⟩ := list_MT_pack M T D_t (by omega) (by omega)
    have hpos_len : q.1.2.length ≤ (encList encBits q.1.2).length :=
      length_le_length_encList encBits q.1.2
    have hmul : (q.1.2.length + 1) * _ ≤ (2 * M) * ((3 + 4 ^ D_t) * (M ^ D_t * T ^ D_t)) :=
      Nat.mul_le_mul (by omega) hinner
    have hhead : (encQ q).length + 3 * ((encQ q).length + 1) +
        2 * ((encQ q).length + 1) ≤ 6 * M := enc_head_le_six _
    dsimp only [Function.comp_def]
    refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hhead hmul)
      ((ComputableInDegree.length_encList_filter_le encBits _ _).trans hencPos))
      ((htail_le _).trans
        ((ComputableInDegree.length_encList_filter_le encBits _ _).trans hencPos))) ?_
    have h8M : 6 * M + M + M ≤ 8 * (M ^ D₁ * T ^ D₁) :=
      (by omega : 6 * M + M + M ≤ 8 * M).trans (Nat.mul_le_mul_left 8 hM_le1)
    have h2eq : (2 * M) * ((3 + 4 ^ D_t) * (M ^ D_t * T ^ D_t)) =
        2 * (3 + 4 ^ D_t) * (M ^ (D_t + 1) * T ^ D_t) := by rw [pow_succ']; ring
    calc 6 * M + (2 * M) * ((3 + 4 ^ D_t) * (M ^ D_t * T ^ D_t)) + M + M
        = (6 * M + M + M) + 2 * (3 + 4 ^ D_t) * (M ^ (D_t + 1) * T ^ D_t) := by
            rw [h2eq]; ring
      _ ≤ 8 * (M ^ D₁ * T ^ D₁) + 2 * (3 + 4 ^ D_t) * (M ^ D₁ * T ^ D₁) :=
          Nat.add_le_add h8M (Nat.mul_le_mul_left _ hMT_le)
      _ = (8 + 2 * (3 + 4 ^ D_t)) * (M ^ D₁ * T ^ D₁) := by ring
      _ ≤ (2 * 4 ^ D_t + 25) * (M ^ D₁ * T ^ D₁ + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)
  · intro q
    set M := (encQ q).length + 1 with hM_eq
    set T := t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1 with hT_eq
    obtain ⟨hencPos, hinner⟩ := atMostOne_hcommon ht_mono hDt1 q hM_eq hT_eq
    obtain ⟨hM_le1, -, hMT_d⟩ := list_MT_pack M T D_t (by omega) (by omega)
    have hhead : (encQ q).length + 3 * ((encQ q).length + 1) +
        2 * ((encQ q).length + 1) ≤ 6 * M := enc_head_le_six _
    dsimp only [Function.comp_def]
    refine le_trans (Nat.add_le_add (Nat.add_le_add (add_head_inner hhead hinner)
      ((ComputableInDegree.length_encList_filter_le encBits _ _).trans hencPos))
      ((htail_le _).trans
        ((ComputableInDegree.length_encList_filter_le encBits _ _).trans hencPos))) ?_
    have h8M : 6 * M + M + M ≤ 8 * (M ^ D₁ * T ^ D₁) :=
      (by omega : 6 * M + M + M ≤ 8 * M).trans (Nat.mul_le_mul_left 8 hM_le1)
    have hMT_c := Nat.mul_le_mul_left (3 + 4 ^ D_t) hMT_d
    calc 6 * M + (3 + 4 ^ D_t) * (M ^ D_t * T ^ D_t) + M + M
        = (6 * M + M + M) + (3 + 4 ^ D_t) * (M ^ D_t * T ^ D_t) := by ring
      _ ≤ 8 * (M ^ D₁ * T ^ D₁) + (3 + 4 ^ D_t) * (M ^ D₁ * T ^ D₁) :=
          Nat.add_le_add h8M hMT_c
      _ = (8 + (3 + 4 ^ D_t)) * (M ^ D₁ * T ^ D₁) := by ring
      _ ≤ (2 * 4 ^ D_t + 25) * (M ^ D₁ * T ^ D₁ + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)

private theorem computableInO_goodFilter {t : ℕ → ℕ} (ht_mono : Monotone t)
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)) :
    ∃ D₂ : ℕ, 1 ≤ D₂ ∧ ComputableInO
      (fun q : (ℕ × List (List Bool)) × List (List Bool) =>
        q.2.filter fun P => (q.1.2.filter fun b => acc P q.1.1 b).tail.isEmpty)
      (encPair (encPair encNat (encList encBits)) (encList encBits)) (encList encBits)
      (fun q => ((encPair (encPair encNat (encList encBits)) (encList encBits) q).length + 1) ^ D₂ *
        (t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1) ^ D₂)
      (fun q => ((encPair (encPair encNat (encList encBits)) (encList encBits) q).length + 1) ^ D₂ *
        (t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1) ^ D₂) := by
  obtain ⟨D₁, hD1, hat⟩ := computableInO_atMostOne ht_mono hDt1 htest
  let encQ := encPair (encPair encNat (encList encBits)) (encList encBits)
  have hfil := ComputableInO.filterWith hat (ComputableInO.fst _ _) (ComputableInO.snd _ _)
  let D₂ := D₁ + 2
  refine ⟨D₂, by omega, hfil.mono (2 * 3 ^ D₁ + 8) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    · let M := (encQ q).length + 1
      let L := 2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2
      let T := t L + 1
      have hM1 : 1 ≤ M := by omega
      have hT1 : 1 ≤ T := by omega
      have hM_le : M ≤ M ^ D₁ * T ^ D₁ :=
        (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hT1))
      have hM_le2 : M ≤ M ^ D₂ * T ^ D₂ :=
        (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hT1))
      have hMT_12 : M ^ (D₁ + 1) * T ^ D₁ ≤ M ^ D₂ * T ^ D₂ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hM1 (by omega)) (Nat.pow_le_pow_right hT1 (by omega))
      have hMT_d : M ^ D₁ * T ^ D₁ ≤ M ^ D₂ * T ^ D₂ :=
        (Nat.le_mul_of_pos_left _ hM1).trans_eq (by rw [← mul_assoc, ← pow_succ']) |>.trans hMT_12
      have hgood_len : q.2.length ≤ (encList encBits q.2).length :=
        length_le_length_encList encBits q.2
      have hencGood : (encList encBits q.2).length ≤ M := by
        simp only [M, encQ, length_encPair]; omega
      have hencPar : (encPair encNat (encList encBits) q.1).length ≤ M := by
        simp only [M, encQ, length_encPair]; omega
      have hencSum : 2 * (encPair encNat (encList encBits) q.1).length +
          (encList encBits q.2).length ≤ M := by
        simp only [M, encQ, length_encPair]; omega
      have hlmax : listMax (fun P =>
          ((encPair (encPair encNat (encList encBits)) encBits (q.1, P)).length + 1) ^ D₁ *
          T ^ D₁) q.2 ≤ 3 ^ D₁ * (M ^ D₁ * T ^ D₁) := by
        refine listMax_le fun P hP => ?_
        have hPl : P.length ≤ (encList encBits q.2).length := by
          simpa only [encBits_apply] using length_le_encList_of_mem encBits hP
        have hbase : (encPair (encPair encNat (encList encBits)) encBits (q.1, P)).length + 1 ≤
            3 * M := by
          rw [length_encPair, encBits_apply]; dsimp only; omega
        calc ((encPair (encPair encNat (encList encBits)) encBits (q.1, P)).length + 1) ^ D₁ *
              T ^ D₁
            ≤ (3 * M) ^ D₁ * T ^ D₁ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
          _ = 3 ^ D₁ * (M ^ D₁ * T ^ D₁) := by rw [Nat.mul_pow, Nat.mul_assoc]
      have hinner : (encPair encNat (encList encBits) q.1).length + (encList encBits q.2).length +
          listMax (fun P =>
            ((encPair (encPair encNat (encList encBits)) encBits (q.1, P)).length + 1) ^ D₁ *
            T ^ D₁) q.2 ≤ (2 + 3 ^ D₁) * (M ^ D₁ * T ^ D₁) := by
        calc _ ≤ 2 * M + 3 ^ D₁ * (M ^ D₁ * T ^ D₁) := by omega
          _ ≤ 2 * (M ^ D₁ * T ^ D₁) + 3 ^ D₁ * (M ^ D₁ * T ^ D₁) := by omega
          _ = (2 + 3 ^ D₁) * (M ^ D₁ * T ^ D₁) := by ring
      first
      | calc _ ≤ 3 * M + (2 * M) * ((2 + 3 ^ D₁) * (M ^ D₁ * T ^ D₁)) := by
              have hmul : (q.2.length + 1) * _ ≤ (2 * M) * ((2 + 3 ^ D₁) * (M ^ D₁ * T ^ D₁)) :=
                Nat.mul_le_mul (by omega) hinner
              dsimp only [M, L, T, encQ] at hencPar hencGood hmul ⊢; omega
          _ ≤ 3 * (M ^ D₂ * T ^ D₂) + 2 * (2 + 3 ^ D₁) * (M ^ (D₁ + 1) * T ^ D₁) := by
              have h2eq : (2 * M) * ((2 + 3 ^ D₁) * (M ^ D₁ * T ^ D₁)) =
                  2 * (2 + 3 ^ D₁) * (M ^ (D₁ + 1) * T ^ D₁) := by
                rw [pow_succ']; ring
              omega
          _ ≤ (3 + 2 * (2 + 3 ^ D₁)) * (M ^ D₂ * T ^ D₂) := by
              calc 3 * (M ^ D₂ * T ^ D₂) + 2 * (2 + 3 ^ D₁) * (M ^ (D₁ + 1) * T ^ D₁)
                  ≤ 3 * (M ^ D₂ * T ^ D₂) + 2 * (2 + 3 ^ D₁) * (M ^ D₂ * T ^ D₂) :=
                      Nat.add_le_add_left (Nat.mul_le_mul_left _ hMT_12) _
                _ = (3 + 2 * (2 + 3 ^ D₁)) * (M ^ D₂ * T ^ D₂) := by ring
          _ ≤ (2 * 3 ^ D₁ + 8) * (M ^ D₂ * T ^ D₂ + 1) :=
              Nat.mul_le_mul (by omega) (Nat.le_succ _)
      | calc _ ≤ 3 * M + (2 + 3 ^ D₁) * (M ^ D₁ * T ^ D₁) := by
              dsimp only [M, L, T, encQ] at hencPar hencGood hinner ⊢; omega
          _ ≤ (3 + (2 + 3 ^ D₁)) * (M ^ D₂ * T ^ D₂) := by
              have := Nat.mul_le_mul_left (2 + 3 ^ D₁) hMT_d
              calc _ ≤ 3 * (M ^ D₂ * T ^ D₂) + (2 + 3 ^ D₁) * (M ^ D₂ * T ^ D₂) := by omega
                _ = (3 + (2 + 3 ^ D₁)) * (M ^ D₂ * T ^ D₂) := by ring
          _ ≤ (2 * 3 ^ D₁ + 8) * (M ^ D₂ * T ^ D₂ + 1) :=
              Nat.mul_le_mul (by omega) (Nat.le_succ _)

private theorem computableInO_acceptsTestSwap {t : ℕ → ℕ}
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)) :
    ComputableInO
      (fun r : (ℕ × List Bool) × List Bool => acc r.2 r.1.1 r.1.2)
      (encPair (encPair encNat encBits) encBits) encBool
      (fun r => 11 * ((r.2.length + (2 * (encNat r.1.1).length + 1 + r.1.2.length) + 2) ^ D_t *
        (t (2 * (encNat r.1.1).length + 1 + r.1.2.length) + 1) ^ D_t + 1))
      (fun r => 11 * ((r.2.length + (2 * (encNat r.1.1).length + 1 + r.1.2.length) + 2) ^ D_t *
        (t (2 * (encNat r.1.1).length + 1 + r.1.2.length) + 1) ^ D_t + 1)) := by
  have hP := ComputableInO.snd (encPair encNat encBits) encBits
  have hX := (ComputableInO.fst encNat encBits).comp
    (ComputableInO.fst (encPair encNat encBits) encBits)
  have hB := (ComputableInO.snd encNat encBits).comp
    (ComputableInO.fst (encPair encNat encBits) encBits)
  have hcomp := (htest.comp ((hP.prod hX).prod hB)).of_enc_eq
    (g := fun r : (ℕ × List Bool) × List Bool => acc r.2 r.1.1 r.1.2) fun _ => rfl
  refine hcomp.mono 1 (fun r => ?_) (fun r => ?_)
  all_goals
    · let A := r.2.length + (2 * (encNat r.1.1).length + 1 + r.1.2.length) + 2
      let T := t (2 * (encNat r.1.1).length + 1 + r.1.2.length) + 1
      have hA1 : 1 ≤ A := by omega
      have hT1 : 1 ≤ T := by omega
      have h1T : 1 ≤ T ^ D_t := Nat.one_le_pow _ _ hT1
      have hR_le : (encPair (encPair encNat encBits) encBits r).length ≤ 2 * A := by
        simp only [length_encPair, encBits_apply]; omega
      have hR1_le : (encPair encNat encBits r.1).length ≤
          (encPair (encPair encNat encBits) encBits r).length := by
        simp only [length_encPair]; omega
      have hR_pow : (encPair (encPair encNat encBits) encBits r).length ≤
          2 * (A ^ D_t * T ^ D_t) := by
        have h1 : A ≤ A ^ D_t := Nat.le_self_pow (by omega) A
        have h2 : A ≤ A ^ D_t * T ^ D_t := h1.trans (Nat.le_mul_of_pos_right _ h1T)
        omega
      dsimp only [Function.comp_def]
      have hsum : (encPair (encPair encNat encBits) encBits r).length +
          ((encPair (encPair encNat encBits) encBits r).length +
            (encPair encNat encBits r.1).length) +
          ((encPair (encPair encNat encBits) encBits r).length +
            (encPair encNat encBits r.1).length) +
          A ^ D_t * T ^ D_t ≤ 11 * (A ^ D_t * T ^ D_t) := by
        dsimp only [A, T] at hR_pow hR1_le ⊢; omega
      dsimp only [A, T] at hsum ⊢
      exact hsum.trans (by omega)

private theorem anyAccepted_hpar :
    ComputableInO (fun q : (ℕ × List (List Bool)) × List Bool => (q.1.1, q.2))
      (encPair (encPair encNat (encList encBits)) encBits) (encPair encNat encBits)
      (fun q => 3 * ((encPair (encPair encNat (encList encBits)) encBits q).length + 1))
      (fun q => 3 * ((encPair (encPair encNat (encList encBits)) encBits q).length + 1)) := by
  have hp := ((ComputableInO.fst encNat (encList encBits)).comp
    (ComputableInO.fst (encPair encNat (encList encBits)) encBits)).prod
    (ComputableInO.snd (encPair encNat (encList encBits)) encBits)
  exact hp.mono 3
    (by rintro ⟨⟨x, good⟩, b⟩; simp only [length_encPair]; omega)
    (by rintro ⟨⟨x, good⟩, b⟩; simp only [length_encPair]; omega)

private theorem anyAccepted_hcommon {t : ℕ → ℕ} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (q : (ℕ × List (List Bool)) × List Bool) {M T : ℕ}
    (hM : M = (encPair (encPair encNat (encList encBits)) encBits q).length + 1)
    (hT : T = t (2 * (encNat q.1.1).length + 1 + q.2.length) + 1) :
    (encPair encNat encBits (q.1.1, q.2)).length + (encList encBits q.1.2).length +
      listMax (fun P =>
        11 * ((P.length + (2 * (encNat q.1.1).length + 1 + q.2.length) + 2) ^ D_t *
          (t (2 * (encNat q.1.1).length + 1 + q.2.length) + 1) ^ D_t + 1)) q.1.2 ≤
      (14 + 22 * 3 ^ D_t) * (M ^ D_t * T ^ D_t) := by
  have hM1 : 1 ≤ M := by omega
  have hT1 : 1 ≤ T := by omega
  have h1Td : 1 ≤ T ^ D_t := Nat.one_le_pow _ _ hT1
  have hM_mt : M ≤ M ^ D_t * T ^ D_t :=
    (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ h1Td)
  have hencGood : (encList encBits q.1.2).length ≤ M := by
    rw [hM]; simp only [length_encPair]; omega
  have hencPar : (encPair encNat encBits (q.1.1, q.2)).length ≤ 2 * M := by
    rw [hM]; simp only [length_encPair, encBits_apply]; omega
  have hlmax : listMax (fun P =>
      11 * ((P.length + (2 * (encNat q.1.1).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.1).length + 1 + q.2.length) + 1) ^ D_t + 1)) q.1.2 ≤
      (11 + 11 * 3 ^ D_t) * (M ^ D_t * T ^ D_t) := by
    refine listMax_le fun P hP => ?_
    have hPl : P.length ≤ (encList encBits q.1.2).length := by
      simpa only [encBits_apply] using length_le_encList_of_mem encBits hP
    have hQbound : q.2.length + 2 * (encNat q.1.1).length +
        (encList encBits q.1.2).length + 4 ≤ M := by
      rw [hM]; simp only [length_encPair, encBits_apply]; omega
    have hbase : P.length + (2 * (encNat q.1.1).length + 1 + q.2.length) + 2 ≤ 3 * M := by omega
    have hpow : (P.length + (2 * (encNat q.1.1).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.1).length + 1 + q.2.length) + 1) ^ D_t ≤
        3 ^ D_t * (M ^ D_t * T ^ D_t) := by
      rw [← hT]
      calc _ ≤ (3 * M) ^ D_t * T ^ D_t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
        _ = 3 ^ D_t * (M ^ D_t * T ^ D_t) := by rw [Nat.mul_pow, Nat.mul_assoc]
    have h1MT : 1 ≤ M ^ D_t * T ^ D_t := by omega
    calc 11 * (_ + 1) ≤ 11 * (3 ^ D_t * (M ^ D_t * T ^ D_t) + M ^ D_t * T ^ D_t) :=
          Nat.mul_le_mul_left 11 (Nat.add_le_add hpow h1MT)
      _ = (11 + 11 * 3 ^ D_t) * (M ^ D_t * T ^ D_t) := by ring
  have h3 : (encPair encNat encBits (q.1.1, q.2)).length + (encList encBits q.1.2).length ≤
      3 * (M ^ D_t * T ^ D_t) := by omega
  calc _ ≤ 3 * (M ^ D_t * T ^ D_t) + (11 + 11 * 3 ^ D_t) * (M ^ D_t * T ^ D_t) :=
        Nat.add_le_add h3 hlmax
    _ ≤ (14 + 22 * 3 ^ D_t) * (M ^ D_t * T ^ D_t) := by
        nlinarith [Nat.one_le_pow D_t 3 (by omega : 1 ≤ 3)]

private theorem computableInO_anyAccepted {t : ℕ → ℕ}
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)) :
    ∃ D₃ : ℕ, 1 ≤ D₃ ∧ ComputableInO
      (fun q : (ℕ × List (List Bool)) × List Bool =>
        (q.1.2.find? fun P => acc P q.1.1 q.2).isSome)
      (encPair (encPair encNat (encList encBits)) encBits) encBool
      (fun q => ((encPair (encPair encNat (encList encBits)) encBits q).length + 1) ^ D₃ *
        (t (2 * (encNat q.1.1).length + 1 + q.2.length) + 1) ^ D₃)
      (fun q => ((encPair (encPair encNat (encList encBits)) encBits q).length + 1) ^ D₃ *
        (t (2 * (encNat q.1.1).length + 1 + q.2.length) + 1) ^ D₃) := by
  have hswap := computableInO_acceptsTestSwap hDt1 htest
  let encQ := encPair (encPair encNat (encList encBits)) encBits
  have hfind := (ComputableInO.optionIsSome
    (ComputableInO.findWith hswap anyAccepted_hpar atMostOne_hlist)).of_enc_eq
      (g := fun q : (ℕ × List (List Bool)) × List Bool =>
        (q.1.2.find? fun P => acc P q.1.1 q.2).isSome) fun _ => rfl
  let D₃ := D_t + 2
  refine ⟨D₃, by omega, hfind.mono (44 * 3 ^ D_t + 40) ?_ ?_⟩
  · intro q
    set M := (encQ q).length + 1 with hM_eq
    set T := t (2 * (encNat q.1.1).length + 1 + q.2.length) + 1 with hT_eq
    have hinner := anyAccepted_hcommon hDt1 q hM_eq hT_eq
    obtain ⟨hM_le1, hMT_le, -⟩ := list_MT_pack M T D_t (by omega) (by omega)
    have hgood_len : q.1.2.length ≤ (encList encBits q.1.2).length :=
      length_le_length_encList encBits q.1.2
    have hencGood : (encList encBits q.1.2).length ≤ M := by
      rw [hM_eq]; simp only [encQ, length_encPair]; omega
    have hmul : (q.1.2.length + 1) * _ ≤ (2 * M) * ((14 + 22 * 3 ^ D_t) * (M ^ D_t * T ^ D_t)) :=
      Nat.mul_le_mul (by omega) hinner
    have hhead : (encQ q).length + 3 * ((encQ q).length + 1) +
        2 * ((encQ q).length + 1) ≤ 6 * M := enc_head_le_six _
    dsimp only [Function.comp_def]
    refine le_trans (Nat.add_le_add hhead hmul) ?_
    have h6M : 6 * M ≤ 6 * (M ^ D₃ * T ^ D₃) := Nat.mul_le_mul_left 6 hM_le1
    have h2eq : (2 * M) * ((14 + 22 * 3 ^ D_t) * (M ^ D_t * T ^ D_t)) =
        2 * (14 + 22 * 3 ^ D_t) * (M ^ (D_t + 1) * T ^ D_t) := by rw [pow_succ']; ring
    calc 6 * M + (2 * M) * ((14 + 22 * 3 ^ D_t) * (M ^ D_t * T ^ D_t))
        ≤ 6 * (M ^ D₃ * T ^ D₃) + 2 * (14 + 22 * 3 ^ D_t) * (M ^ (D_t + 1) * T ^ D_t) := by
            rw [h2eq]; exact Nat.add_le_add_right h6M _
      _ ≤ 6 * (M ^ D₃ * T ^ D₃) + 2 * (14 + 22 * 3 ^ D_t) * (M ^ D₃ * T ^ D₃) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hMT_le) _
      _ = (34 + 44 * 3 ^ D_t) * (M ^ D₃ * T ^ D₃) := by ring
      _ ≤ (44 * 3 ^ D_t + 40) * (M ^ D₃ * T ^ D₃ + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)
  · intro q
    set M := (encQ q).length + 1 with hM_eq
    set T := t (2 * (encNat q.1.1).length + 1 + q.2.length) + 1 with hT_eq
    have hinner := anyAccepted_hcommon hDt1 q hM_eq hT_eq
    obtain ⟨hM_le1, -, hMT_d⟩ := list_MT_pack M T D_t (by omega) (by omega)
    have hhead : (encQ q).length + 3 * ((encQ q).length + 1) +
        2 * ((encQ q).length + 1) ≤ 6 * M := enc_head_le_six _
    dsimp only [Function.comp_def]
    refine le_trans (add_head_inner hhead hinner) ?_
    have h6M : 6 * M ≤ 6 * (M ^ D₃ * T ^ D₃) := Nat.mul_le_mul_left 6 hM_le1
    have hMT_c := Nat.mul_le_mul_left (14 + 22 * 3 ^ D_t) hMT_d
    calc 6 * M + (14 + 22 * 3 ^ D_t) * (M ^ D_t * T ^ D_t)
        ≤ 6 * (M ^ D₃ * T ^ D₃) + (14 + 22 * 3 ^ D_t) * (M ^ D₃ * T ^ D₃) :=
            Nat.add_le_add h6M hMT_c
      _ = (20 + 22 * 3 ^ D_t) * (M ^ D₃ * T ^ D₃) := by ring
      _ ≤ (44 * 3 ^ D_t + 40) * (M ^ D₃ * T ^ D₃ + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)

private theorem posFilter_hpar :
    ComputableInO (fun q : (ℕ × List (List Bool)) × List (List Bool) => (q.1.1, q.2))
      (encPair (encPair encNat (encList encBits)) (encList encBits))
      (encPair encNat (encList encBits))
      (fun q => 3 * ((encPair (encPair encNat (encList encBits)) (encList encBits) q).length + 1))
      (fun q => 3 *
        ((encPair (encPair encNat (encList encBits)) (encList encBits) q).length + 1)) := by
  have hp := ((ComputableInO.fst encNat (encList encBits)).comp
    (ComputableInO.fst (encPair encNat (encList encBits)) (encList encBits))).prod
    (ComputableInO.snd (encPair encNat (encList encBits)) (encList encBits))
  exact hp.mono 3
    (by rintro ⟨⟨x, pos⟩, good⟩; simp only [length_encPair]; omega)
    (by rintro ⟨⟨x, pos⟩, good⟩; simp only [length_encPair]; omega)

private theorem posFilter_hcommon {t : ℕ → ℕ} (ht_mono : Monotone t) {D₃ : ℕ} (hD3 : 1 ≤ D₃)
    (q : (ℕ × List (List Bool)) × List (List Bool)) {M T : ℕ}
    (hM : M = (encPair (encPair encNat (encList encBits)) (encList encBits) q).length + 1)
    (hT : T = t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1) :
    (encList encBits q.1.2).length ≤ M ∧
    ((encPair encNat (encList encBits) (q.1.1, q.2)).length + (encList encBits q.1.2).length +
      listMax (fun b =>
        ((encPair (encPair encNat (encList encBits)) encBits
          ((q.1.1, q.2), b)).length + 1) ^ D₃ *
        (t (2 * (encNat q.1.1).length + 1 + b.length) + 1) ^ D₃) q.1.2 ≤
      (3 + 3 ^ D₃) * (M ^ D₃ * T ^ D₃)) := by
  have hM1 : 1 ≤ M := by omega
  have hT1 : 1 ≤ T := by omega
  have h1Td : 1 ≤ T ^ D₃ := Nat.one_le_pow _ _ hT1
  have hM_mt : M ≤ M ^ D₃ * T ^ D₃ :=
    (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ h1Td)
  have hencPos : (encList encBits q.1.2).length ≤ M := by
    rw [hM]; simp only [length_encPair]; omega
  have hencPar : (encPair encNat (encList encBits) (q.1.1, q.2)).length ≤ 2 * M := by
    rw [hM]; simp only [length_encPair]; omega
  have hlmax : listMax (fun b =>
      ((encPair (encPair encNat (encList encBits)) encBits ((q.1.1, q.2), b)).length + 1) ^ D₃ *
      (t (2 * (encNat q.1.1).length + 1 + b.length) + 1) ^ D₃) q.1.2 ≤
      3 ^ D₃ * (M ^ D₃ * T ^ D₃) := by
    refine listMax_le fun b hb => ?_
    have hbl : b.length ≤ (encList encBits q.1.2).length := by
      simpa only [encBits_apply] using length_le_encList_of_mem encBits hb
    have hbm : b.length ≤ listMax List.length q.1.2 := le_listMax (f := List.length) hb
    have hQbound : 4 * (encNat q.1.1).length + 2 * (encList encBits q.1.2).length +
        (encList encBits q.2).length + 4 ≤ M := by
      rw [hM]; simp only [length_encPair]; omega
    have hbase :
        (encPair (encPair encNat (encList encBits)) encBits ((q.1.1, q.2), b)).length + 1 ≤
          3 * M := by
      rw [length_encPair, length_encPair, encBits_apply]; dsimp only; omega
    have ht : t (2 * (encNat q.1.1).length + 1 + b.length) + 1 ≤ T := by
      rw [hT]; exact Nat.add_le_add_right (ht_mono (by omega)) 1
    calc ((encPair (encPair encNat (encList encBits)) encBits
            ((q.1.1, q.2), b)).length + 1) ^ D₃ *
          (t (2 * (encNat q.1.1).length + 1 + b.length) + 1) ^ D₃
        ≤ (3 * M) ^ D₃ * T ^ D₃ :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.pow_le_pow_left ht _)
      _ = 3 ^ D₃ * (M ^ D₃ * T ^ D₃) := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hinner : (encPair encNat (encList encBits) (q.1.1, q.2)).length +
      (encList encBits q.1.2).length +
      listMax (fun b =>
        ((encPair (encPair encNat (encList encBits)) encBits
          ((q.1.1, q.2), b)).length + 1) ^ D₃ *
        (t (2 * (encNat q.1.1).length + 1 + b.length) + 1) ^ D₃) q.1.2 ≤
      (3 + 3 ^ D₃) * (M ^ D₃ * T ^ D₃) := by
    have h3 : (encPair encNat (encList encBits) (q.1.1, q.2)).length +
        (encList encBits q.1.2).length ≤ 3 * (M ^ D₃ * T ^ D₃) := by omega
    calc _ ≤ 3 * (M ^ D₃ * T ^ D₃) + 3 ^ D₃ * (M ^ D₃ * T ^ D₃) :=
          Nat.add_le_add h3 hlmax
      _ = (3 + 3 ^ D₃) * (M ^ D₃ * T ^ D₃) := by ring
  exact ⟨hencPos, hinner⟩

private theorem posFilter_hlist :
    ComputableInO (fun q : (ℕ × List (List Bool)) × List (List Bool) => q.1.2)
      (encPair (encPair encNat (encList encBits)) (encList encBits)) (encList encBits)
      (fun q => 2 * ((encPair (encPair encNat (encList encBits))
        (encList encBits) q).length + 1))
      (fun q => 2 * ((encPair (encPair encNat (encList encBits))
        (encList encBits) q).length + 1)) := by
  have hp := (ComputableInO.snd encNat (encList encBits)).comp
    (ComputableInO.fst (encPair encNat (encList encBits)) (encList encBits))
  exact hp.mono 2
    (by rintro ⟨⟨x, l⟩, g⟩; simp only [length_encPair]; omega)
    (by rintro ⟨⟨x, l⟩, g⟩; simp only [length_encPair]; omega)

private theorem computableInO_posFilter {t : ℕ → ℕ} (ht_mono : Monotone t)
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)) :
    ∃ D₄ : ℕ, 1 ≤ D₄ ∧ ComputableInO
      (fun q : (ℕ × List (List Bool)) × List (List Bool) =>
        q.1.2.filter fun b => (q.2.find? fun P => acc P q.1.1 b).isSome)
      (encPair (encPair encNat (encList encBits)) (encList encBits)) (encList encBits)
      (fun q => ((encPair (encPair encNat (encList encBits)) (encList encBits) q).length + 1) ^ D₄ *
        (t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1) ^ D₄)
      (fun q => ((encPair (encPair encNat (encList encBits)) (encList encBits) q).length + 1) ^ D₄ *
        (t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1) ^ D₄) := by
  obtain ⟨D₃, hD3, hany⟩ := computableInO_anyAccepted hDt1 htest
  let encQ := encPair (encPair encNat (encList encBits)) (encList encBits)
  have hfil := (ComputableInO.filterWith hany posFilter_hpar posFilter_hlist).of_enc_eq
    (g := fun q : (ℕ × List (List Bool)) × List (List Bool) =>
      q.1.2.filter fun b => (q.2.find? fun P => acc P q.1.1 b).isSome) fun _ => rfl
  let D₄ := D₃ + 2
  refine ⟨D₄, by omega, hfil.mono (2 * 3 ^ D₃ + 20) ?_ ?_⟩
  · intro q
    set M := (encQ q).length + 1 with hM_eq
    set T := t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1 with hT_eq
    obtain ⟨hencPos, hinner⟩ := posFilter_hcommon ht_mono hD3 q hM_eq hT_eq
    obtain ⟨hM_le1, hMT_le, -⟩ := list_MT_pack M T D₃ (by omega) (by omega)
    have hpos_len : q.1.2.length ≤ (encList encBits q.1.2).length :=
      length_le_length_encList encBits q.1.2
    have hmul : (q.1.2.length + 1) * _ ≤ (2 * M) * ((3 + 3 ^ D₃) * (M ^ D₃ * T ^ D₃)) :=
      Nat.mul_le_mul (by omega) hinner
    have hhead : (encQ q).length + 3 * ((encQ q).length + 1) +
        2 * ((encQ q).length + 1) ≤ 6 * M := enc_head_le_six _
    dsimp only [Function.comp_def]
    refine le_trans (Nat.add_le_add hhead hmul) ?_
    have h6M : 6 * M ≤ 6 * (M ^ D₄ * T ^ D₄) := Nat.mul_le_mul_left 6 hM_le1
    have h2eq : (2 * M) * ((3 + 3 ^ D₃) * (M ^ D₃ * T ^ D₃)) =
        2 * (3 + 3 ^ D₃) * (M ^ (D₃ + 1) * T ^ D₃) := by rw [pow_succ']; ring
    calc 6 * M + (2 * M) * ((3 + 3 ^ D₃) * (M ^ D₃ * T ^ D₃))
        ≤ 6 * (M ^ D₄ * T ^ D₄) + 2 * (3 + 3 ^ D₃) * (M ^ (D₃ + 1) * T ^ D₃) := by
            rw [h2eq]; exact Nat.add_le_add_right h6M _
      _ ≤ 6 * (M ^ D₄ * T ^ D₄) + 2 * (3 + 3 ^ D₃) * (M ^ D₄ * T ^ D₄) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hMT_le) _
      _ = (6 + 2 * (3 + 3 ^ D₃)) * (M ^ D₄ * T ^ D₄) := by ring
      _ ≤ (2 * 3 ^ D₃ + 20) * (M ^ D₄ * T ^ D₄ + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)
  · intro q
    set M := (encQ q).length + 1 with hM_eq
    set T := t (2 * (encNat q.1.1).length + 1 + listMax List.length q.1.2) + 1 with hT_eq
    obtain ⟨hencPos, hinner⟩ := posFilter_hcommon ht_mono hD3 q hM_eq hT_eq
    obtain ⟨hM_le1, -, hMT_d⟩ := list_MT_pack M T D₃ (by omega) (by omega)
    have hhead : (encQ q).length + 3 * ((encQ q).length + 1) +
        2 * ((encQ q).length + 1) ≤ 6 * M := enc_head_le_six _
    dsimp only [Function.comp_def]
    refine le_trans (add_head_inner hhead hinner) ?_
    have h6M : 6 * M ≤ 6 * (M ^ D₄ * T ^ D₄) := Nat.mul_le_mul_left 6 hM_le1
    have hMT_c := Nat.mul_le_mul_left (3 + 3 ^ D₃) hMT_d
    calc 6 * M + (3 + 3 ^ D₃) * (M ^ D₃ * T ^ D₃)
        ≤ 6 * (M ^ D₄ * T ^ D₄) + (3 + 3 ^ D₃) * (M ^ D₄ * T ^ D₄) :=
            Nat.add_le_add h6M hMT_c
      _ = (6 + (3 + 3 ^ D₃)) * (M ^ D₄ * T ^ D₄) := by ring
      _ ≤ (2 * 3 ^ D₃ + 20) * (M ^ D₄ * T ^ D₄ + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)

private abbrev PruneBody : Type :=
  ℕ × ℕ × List (List Bool) × List (List Bool) × ℕ

private abbrev encPrune3 : List (List Bool) × ℕ ↪ List Bool :=
  encPair (encList encBits) encNat

private abbrev encPrune2 : List (List Bool) × List (List Bool) × ℕ ↪ List Bool :=
  encPair (encList encBits) encPrune3

private abbrev encPrune1 : ℕ × List (List Bool) × List (List Bool) × ℕ ↪ List Bool :=
  encPair encUnary encPrune2

private abbrev encPruneBody : PruneBody ↪ List Bool :=
  encPair encNat encPrune1

private def pruneGoodFn (acc : List Bool → ℕ → List Bool → Bool) (q : PruneBody) :
    List (List Bool) :=
  q.2.2.1.filter fun P => (q.2.2.2.1.filter fun b => acc P q.1 b).tail.isEmpty

private def prunePosFn (acc : List Bool → ℕ → List Bool → Bool) (q : PruneBody) :
    List (List Bool) :=
  q.2.2.2.1.filter fun b => ((pruneGoodFn acc q).find? fun P => acc P q.1 b).isSome

private lemma pruneGoodFn_len_le (acc : List Bool → ℕ → List Bool → Bool) (q : PruneBody) :
    (encList encBits (pruneGoodFn acc q)).length ≤ (encList encBits q.2.2.1).length :=
  ComputableInDegree.length_encList_filter_le encBits _ _

private lemma prunePosFn_len_le (acc : List Bool → ℕ → List Bool → Bool) (q : PruneBody) :
    (encList encBits (prunePosFn acc q)).length ≤ (encList encBits q.2.2.2.1).length :=
  ComputableInDegree.length_encList_filter_le encBits _ _

private theorem pruneBody_hx :
    ComputableInO (fun q : PruneBody => q.1) encPruneBody encNat
      (fun q => (encPruneBody q).length) (fun q => (encPruneBody q).length) :=
  ComputableInO.fst encNat encPrune1

private theorem pruneBody_hrem :
    ComputableInO (fun q : PruneBody => q.2.1) encPruneBody encUnary
      (fun q => 4 * (encPruneBody q).length) (fun q => 4 * (encPruneBody q).length) := by
  have h0 := ((ComputableInO.fst encUnary encPrune2).comp
    (ComputableInO.snd encNat encPrune1)).of_enc_eq (g := fun q : PruneBody => q.2.1) fun _ => rfl
  refine h0.mono 1 ?_ ?_ <;> rintro ⟨x, rem, good, pos, best⟩ <;>
    · simp only [encPruneBody, encPrune1, length_encPair]; omega

private theorem pruneBody_hgoodL :
    ComputableInO (fun q : PruneBody => q.2.2.1) encPruneBody (encList encBits)
      (fun q => 4 * (encPruneBody q).length) (fun q => 4 * (encPruneBody q).length) := by
  have h0 := ((ComputableInO.fst (encList encBits) encPrune3).comp
    ((ComputableInO.snd encUnary encPrune2).comp
      (ComputableInO.snd encNat encPrune1))).of_enc_eq
    (g := fun q : PruneBody => q.2.2.1) fun _ => rfl
  refine h0.mono 1 ?_ ?_ <;> rintro ⟨x, rem, good, pos, best⟩ <;>
    · simp only [Function.comp_def, encPruneBody, encPrune1, encPrune2, length_encPair]; omega

private theorem pruneBody_hposL :
    ComputableInO (fun q : PruneBody => q.2.2.2.1) encPruneBody (encList encBits)
      (fun q => 4 * (encPruneBody q).length) (fun q => 4 * (encPruneBody q).length) := by
  have hsnd3 := (ComputableInO.snd (encList encBits) encPrune3).comp
    ((ComputableInO.snd encUnary encPrune2).comp (ComputableInO.snd encNat encPrune1))
  have h0 := ((ComputableInO.fst (encList encBits) encNat).comp hsnd3).of_enc_eq
    (g := fun q : PruneBody => q.2.2.2.1) fun _ => rfl
  refine h0.mono 1 ?_ ?_ <;> rintro ⟨x, rem, good, pos, best⟩ <;>
    · simp only [Function.comp_def, encPruneBody, encPrune1, encPrune2, encPrune3,
        length_encPair]
      omega

private theorem pruneBody_hbestN :
    ComputableInO (fun q : PruneBody => q.2.2.2.2) encPruneBody encNat
      (fun q => 4 * (encPruneBody q).length) (fun q => 4 * (encPruneBody q).length) := by
  have hsnd3 := (ComputableInO.snd (encList encBits) encPrune3).comp
    ((ComputableInO.snd encUnary encPrune2).comp (ComputableInO.snd encNat encPrune1))
  have h0 := ((ComputableInO.snd (encList encBits) encNat).comp hsnd3).of_enc_eq
    (g := fun q : PruneBody => q.2.2.2.2) fun _ => rfl
  refine h0.mono 1 ?_ ?_ <;> rintro ⟨x, rem, good, pos, best⟩ <;>
    · simp only [Function.comp_def, encPruneBody, encPrune1, encPrune2, encPrune3,
        length_encPair]
      omega

private lemma pruneBody_M_le_pow (t : ℕ → ℕ) (q : PruneBody) {D : ℕ} (hD : 1 ≤ D) :
    (encPruneBody q).length + 1 ≤
      ((encPruneBody q).length + 1) ^ D *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D :=
  (Nat.le_self_pow (by omega) _).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))

private lemma pruneBody_pow_mono (t : ℕ → ℕ) (q : PruneBody) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    ((encPruneBody q).length + 1) ^ D₁ *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D₁ ≤
      ((encPruneBody q).length + 1) ^ D₂ *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D₂ :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) hD)
    (Nat.pow_le_pow_right (Nat.succ_pos _) hD)

private theorem computableInO_pruneGoodFn {t : ℕ → ℕ} (ht_mono : Monotone t)
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)) :
    ∃ D_g : ℕ, 1 ≤ D_g ∧ ComputableInO (pruneGoodFn acc) encPruneBody (encList encBits)
      (fun q => ((encPruneBody q).length + 1) ^ D_g *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D_g)
      (fun q => ((encPruneBody q).length + 1) ^ D_g *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D_g) := by
  obtain ⟨D₂, hD2, hgood⟩ := computableInO_goodFilter ht_mono hDt1 htest
  have hcomp := (hgood.comp ((pruneBody_hx.prod pruneBody_hposL).prod pruneBody_hgoodL)).of_enc_eq
    (g := pruneGoodFn acc) fun _ => rfl
  refine ⟨D₂, hD2, hcomp.mono (2 ^ D₂ + 12) ?_ ?_⟩
  all_goals
    · rintro ⟨x, rem, good, pos, best⟩
      dsimp only [Function.comp_def]
      set M := (encPruneBody (x, rem, good, pos, best)).length + 1 with hM_eq
      set T := t (2 * (encNat x).length + 1 + listMax List.length pos) + 1
      have hM_mt := pruneBody_M_le_pow t (x, rem, good, pos, best) hD2
      have hq1_le : (encPair (encPair encNat (encList encBits)) (encList encBits)
          ((x, pos), good)).length + 1 ≤ 2 * M := by
        rw [hM_eq]; simp only [encPruneBody, encPrune1, encPrune2, encPrune3, length_encPair]; omega
      have hq1_pow : ((encPair (encPair encNat (encList encBits)) (encList encBits)
          ((x, pos), good)).length + 1) ^ D₂ * T ^ D₂ ≤ 2 ^ D₂ * (M ^ D₂ * T ^ D₂) := by
        calc _ ≤ (2 * M) ^ D₂ * T ^ D₂ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq1_le D₂)
          _ = 2 ^ D₂ * (M ^ D₂ * T ^ D₂) := by rw [Nat.mul_pow, Nat.mul_assoc]
      have hhead : (M - 1) + 4 * (M - 1) + 4 * (M - 1) ≤ 9 * M := by omega
      calc _ ≤ 9 * M + 2 ^ D₂ * (M ^ D₂ * T ^ D₂) := Nat.add_le_add hhead hq1_pow
        _ ≤ 9 * (M ^ D₂ * T ^ D₂) + 2 ^ D₂ * (M ^ D₂ * T ^ D₂) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 9 hM_mt) _
        _ = (9 + 2 ^ D₂) * (M ^ D₂ * T ^ D₂) := by ring
        _ ≤ (2 ^ D₂ + 12) * (M ^ D₂ * T ^ D₂ + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)

private theorem computableInO_prunePosFn {t : ℕ → ℕ} (ht_mono : Monotone t)
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)) :
    ∃ D_p : ℕ, 1 ≤ D_p ∧ ComputableInO (prunePosFn acc) encPruneBody (encList encBits)
      (fun q => ((encPruneBody q).length + 1) ^ D_p *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D_p)
      (fun q => ((encPruneBody q).length + 1) ^ D_p *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D_p) := by
  obtain ⟨D₄, hD4, hpos⟩ := computableInO_posFilter ht_mono hDt1 htest
  obtain ⟨D_g, hDg, hgood⟩ := computableInO_pruneGoodFn ht_mono hDt1 htest
  have hcomp := (hpos.comp ((pruneBody_hx.prod pruneBody_hposL).prod hgood)).of_enc_eq
    (g := prunePosFn acc) fun _ => rfl
  let D_p := max D₄ D_g
  refine ⟨D_p, by omega, hcomp.mono (2 ^ D₄ + 10) ?_ ?_⟩
  all_goals
    · rintro ⟨x, rem, good, pos, best⟩
      dsimp only [Function.comp_def]
      set M := (encPruneBody (x, rem, good, pos, best)).length + 1 with hM_eq
      set T := t (2 * (encNat x).length + 1 + listMax List.length pos) + 1
      have hM_mt : M ≤ M ^ D_p * T ^ D_p :=
        pruneBody_M_le_pow t (x, rem, good, pos, best) (D := D_p) (by omega)
      have hMT_g := pruneBody_pow_mono t (x, rem, good, pos, best) (le_max_right D₄ D_g)
      have hMT_4 := pruneBody_pow_mono t (x, rem, good, pos, best) (le_max_left D₄ D_g)
      have hgood_sub := pruneGoodFn_len_le acc (x, rem, good, pos, best)
      have hq2_le : (encPair (encPair encNat (encList encBits)) (encList encBits)
          ((x, pos), pruneGoodFn acc (x, rem, good, pos, best))).length + 1 ≤ 2 * M := by
        rw [hM_eq]
        simp only [encPruneBody, encPrune1, encPrune2, encPrune3, length_encPair] at hgood_sub ⊢
        omega
      have hq2_pow : ((encPair (encPair encNat (encList encBits)) (encList encBits)
          ((x, pos), pruneGoodFn acc (x, rem, good, pos, best))).length + 1) ^ D₄ * T ^ D₄ ≤
          2 ^ D₄ * (M ^ D_p * T ^ D_p) := by
        calc _ ≤ (2 * M) ^ D₄ * T ^ D₄ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq2_le D₄)
          _ = 2 ^ D₄ * (M ^ D₄ * T ^ D₄) := by rw [Nat.mul_pow, Nat.mul_assoc]
          _ ≤ 2 ^ D₄ * (M ^ D_p * T ^ D_p) := Nat.mul_le_mul_left _ hMT_4
      have hhead : (M - 1) + 4 * (M - 1) ≤ 5 * M := by omega
      have h5M : 5 * M ≤ 5 * (M ^ D_p * T ^ D_p) := Nat.mul_le_mul_left 5 hM_mt
      calc _ ≤ 5 * M + M ^ D_p * T ^ D_p + 2 ^ D₄ * (M ^ D_p * T ^ D_p) :=
            Nat.add_le_add (Nat.add_le_add hhead hMT_g) hq2_pow
        _ ≤ 5 * (M ^ D_p * T ^ D_p) + M ^ D_p * T ^ D_p + 2 ^ D₄ * (M ^ D_p * T ^ D_p) :=
            Nat.add_le_add_right (Nat.add_le_add_right h5M _) _
        _ = (6 + 2 ^ D₄) * (M ^ D_p * T ^ D_p) := by ring
        _ ≤ (2 ^ D₄ + 10) * (M ^ D_p * T ^ D_p + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)

private theorem computableInO_pruneBestFn {t : ℕ → ℕ} (ht_mono : Monotone t)
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t))
    {primeB : ℕ → Bool} (hprime : ComputableInPolyTime primeB encNat encBool) :
    ∃ D_b : ℕ, 1 ≤ D_b ∧ ComputableInO
      (fun q : PruneBody => pruneBestStep primeB q.1 q.2.2.2.2 (prunePosFn acc q))
      encPruneBody encNat
      (fun q => ((encPruneBody q).length + 1) ^ D_b *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D_b)
      (fun q => ((encPruneBody q).length + 1) ^ D_b *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D_b) := by
  obtain ⟨D₁, hbest⟩ := qMainComputableInO_of_polyTime (computableInPolyTime_pruneBestStep hprime)
  obtain ⟨D_p, hDp, hpos⟩ := computableInO_prunePosFn ht_mono hDt1 htest
  have hcomp := (hbest.comp ((pruneBody_hx.prod pruneBody_hbestN).prod hpos)).of_enc_eq
    (g := fun q : PruneBody => pruneBestStep primeB q.1 q.2.2.2.2 (prunePosFn acc q))
    fun _ => rfl
  let D_b := max D₁ D_p
  refine ⟨D_b, by omega, hcomp.mono (3 ^ D₁ + 10) ?_ ?_⟩
  all_goals
    · rintro ⟨x, rem, good, pos, best⟩
      dsimp only [Function.comp_def]
      set M := (encPruneBody (x, rem, good, pos, best)).length + 1 with hM_eq
      set T := t (2 * (encNat x).length + 1 + listMax List.length pos) + 1
      have hM_mt : M ≤ M ^ D_b * T ^ D_b :=
        pruneBody_M_le_pow t (x, rem, good, pos, best) (D := D_b) (by omega)
      have hMT_p := pruneBody_pow_mono t (x, rem, good, pos, best) (le_max_right D₁ D_p)
      have hpos_sub := prunePosFn_len_le acc (x, rem, good, pos, best)
      have hqb_le : (encPair (encPair encNat encNat) (encList encBits)
          ((x, best), prunePosFn acc (x, rem, good, pos, best))).length + 1 ≤ 3 * M := by
        rw [hM_eq]
        simp only [encPruneBody, encPrune1, encPrune2, encPrune3, length_encPair] at hpos_sub ⊢
        omega
      have hqb_pow : ((encPair (encPair encNat encNat) (encList encBits)
          ((x, best), prunePosFn acc (x, rem, good, pos, best))).length + 1) ^ D₁ ≤
          3 ^ D₁ * (M ^ D_b * T ^ D_b) :=
        ((Nat.pow_le_pow_left hqb_le D₁).trans_eq (Nat.mul_pow 3 M D₁) |>.trans
          (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left D₁ D_p)))).trans
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))))
      have hhead : (M - 1) + 4 * (M - 1) ≤ 5 * M := by omega
      have h5M : 5 * M ≤ 5 * (M ^ D_b * T ^ D_b) := Nat.mul_le_mul_left 5 hM_mt
      calc _ ≤ 5 * M + M ^ D_b * T ^ D_b + 3 ^ D₁ * (M ^ D_b * T ^ D_b) :=
            Nat.add_le_add (Nat.add_le_add hhead hMT_p) hqb_pow
        _ ≤ 5 * (M ^ D_b * T ^ D_b) + M ^ D_b * T ^ D_b + 3 ^ D₁ * (M ^ D_b * T ^ D_b) :=
            Nat.add_le_add_right (Nat.add_le_add_right h5M _) _
        _ = (6 + 3 ^ D₁) * (M ^ D_b * T ^ D_b) := by ring
        _ ≤ (3 ^ D₁ + 10) * (M ^ D_b * T ^ D_b + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)

private theorem computableInO_pruneExtFn {t : ℕ → ℕ} (ht_mono : Monotone t)
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)) :
    ∃ D_e : ℕ, 1 ≤ D_e ∧ ComputableInO
      (fun q : PruneBody => extendBits (prunePosFn acc q))
      encPruneBody (encList encBits)
      (fun q => ((encPruneBody q).length + 1) ^ D_e *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D_e)
      (fun q => ((encPruneBody q).length + 1) ^ D_e *
        (t (2 * (encNat q.1).length + 1 + listMax List.length q.2.2.2.1) + 1) ^ D_e) := by
  have hext_poly : ComputableInPolyTime extendBits (encList encBits) (encList encBits) := by
    rw [show extendBits = fun l => l.flatMap fun w => [false :: w, true :: w] from
      funext extendBits_eq]
    fun_prop
  obtain ⟨D₁, hext⟩ := qMainComputableInO_of_polyTime hext_poly
  obtain ⟨D_p, hDp, hpos⟩ := computableInO_prunePosFn ht_mono hDt1 htest
  have hcomp := (hext.comp hpos).of_enc_eq
    (g := fun q : PruneBody => extendBits (prunePosFn acc q)) fun _ => rfl
  let D_e := max D₁ D_p
  refine ⟨D_e, by omega, hcomp.mono 4 ?_ ?_⟩
  all_goals
    · rintro ⟨x, rem, good, pos, best⟩
      dsimp only [Function.comp_def]
      set M := (encPruneBody (x, rem, good, pos, best)).length + 1 with hM_eq
      set T := t (2 * (encNat x).length + 1 + listMax List.length pos) + 1
      have hMT_p := pruneBody_pow_mono t (x, rem, good, pos, best) (le_max_right D₁ D_p)
      have hpos_sub := prunePosFn_len_le acc (x, rem, good, pos, best)
      have hencP : (encList encBits (prunePosFn acc (x, rem, good, pos, best))).length + 1 ≤
          M := by
        rw [hM_eq]
        simp only [encPruneBody, encPrune1, encPrune2, encPrune3, length_encPair] at hpos_sub ⊢
        omega
      have he_pow : ((encList encBits (prunePosFn acc (x, rem, good, pos, best))).length + 1) ^
          D₁ ≤ M ^ D_e * T ^ D_e :=
        ((Nat.pow_le_pow_left hencP D₁).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left D₁ D_p))).trans
          (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
      calc _ ≤ M ^ D_e * T ^ D_e + M ^ D_e * T ^ D_e := Nat.add_le_add hMT_p he_pow
        _ ≤ 4 * (M ^ D_e * T ^ D_e + 1) := by omega

private def pruneStepAcc (acc : List Bool → ℕ → List Bool → Bool) (primeB : ℕ → Bool)
    (s : PruneState) : PruneState :=
  match s with
  | none => none
  | some (x, rem, good, pos, best) =>
    if rem = 0 then none
    else
      let good' := pruneGoodFn acc (x, rem, good, pos, best)
      let pos1 := prunePosFn acc (x, rem, good, pos, best)
      let best' := pruneBestStep primeB x best pos1
      some (x, rem - 1, good', extendBits pos1, best')

private theorem computableInO_pruneStepAcc {t : ℕ → ℕ} (ht_mono : Monotone t)
    {acc : List Bool → ℕ → List Bool → Bool} {D_t : ℕ} (hDt1 : 1 ≤ D_t)
    (htest : ComputableInO
      (fun q : (List Bool × ℕ) × List Bool => acc q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encNat) encBits) encBool
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t)
      (fun q => (q.1.1.length + (2 * (encNat q.1.2).length + 1 + q.2.length) + 2) ^ D_t *
        (t (2 * (encNat q.1.2).length + 1 + q.2.length) + 1) ^ D_t))
    {primeB : ℕ → Bool} (hprime : ComputableInPolyTime primeB encNat encBool) :
    ∃ D_s : ℕ, 1 ≤ D_s ∧ ComputableInO (pruneStepAcc acc primeB) encPrune encPrune
      (fun s => match s with
        | none => 1
        | some (x, _, _, pos, _) =>
          ((encPrune s).length + 1) ^ D_s *
            (t (2 * (encNat x).length + 1 + listMax List.length pos) + 1) ^ D_s)
      (fun s => match s with
        | none => 1
        | some (x, _, _, pos, _) =>
          ((encPrune s).length + 1) ^ D_s *
            (t (2 * (encNat x).length + 1 + listMax List.length pos) + 1) ^ D_s) := by
  obtain ⟨D_g, hDg, hg_comp⟩ := computableInO_pruneGoodFn ht_mono hDt1 htest
  obtain ⟨D_e, hDe, he_comp⟩ := computableInO_pruneExtFn ht_mono hDt1 htest
  obtain ⟨D_b, hDb, hb_comp⟩ := computableInO_pruneBestFn ht_mono hDt1 htest hprime
  have hzero_poly : ComputableInPolyTime (fun n : ℕ => n == 0) encUnary encBool :=
    ComputableInPolyTime.unary_beq (α := ℕ) (input := encUnary) .id' (.const 0)
  obtain ⟨D_z, hzero_u⟩ := qMainComputableInO_of_polyTime hzero_poly
  have hr_comp := ComputableInO.unaryPred'.comp pruneBody_hrem
  have hz_comp := hzero_u.comp pruneBody_hrem
  have hsome_out := (ComputableInO.some' (enc := encPruneBody)).comp
    (pruneBody_hx.prod (hr_comp.prod (hg_comp.prod (he_comp.prod hb_comp))))
  let bodyFn : PruneState → PruneBody → PruneState := fun _ q =>
    if (q.2.1 == 0) = true then none else
      some (q.1, q.2.1 - 1, pruneGoodFn acc q, extendBits (prunePosFn acc q),
        pruneBestStep primeB q.1 q.2.2.2.2 (prunePosFn acc q))
  have hbranch := hz_comp.ite (.const (encMid := encPrune) none) hsome_out
  have hbody := (hbranch.comp (ComputableInO.snd encPrune encPruneBody)).of_enc_eq
    (g := fun p : PruneState × PruneBody => bodyFn p.1 p.2) fun _ => rfl
  have helim := ComputableInO.optionElimWithInput (body := bodyFn)
    (ComputableInO.id' (encMid := encPrune)) (.const (encMid := encPrune) none) hbody
  have hfn : (fun s : PruneState => Option.elim s (none : PruneState) (bodyFn s)) =
      pruneStepAcc acc primeB := by
    funext s
    cases s with
    | none => rfl
    | some q =>
      rcases q with ⟨x, rem, good, pos, best⟩
      by_cases hr : rem = 0 <;> simp [pruneStepAcc, bodyFn, hr]
  rw [hfn] at helim
  let D_s := max (max D_g D_e) (max D_b D_z) + 1
  have hbound (s : PruneState) :
      (2 * (encPrune s).length + (encPrune s).length +
        Option.elim s ((encPrune s).length) fun q =>
          (encPair encPrune encPruneBody (s, q)).length +
            ((4 * (encPruneBody q).length + ((encUnary q.2.1).length + 1) ^ D_z) +
              if (q.2.1 == 0) = true then (encPruneBody q).length
              else
                ((encPruneBody q).length +
                  ((4 * (encPruneBody q).length + (encUnary q.2.1).length) +
                    ((((encPruneBody q).length + 1) ^ D_g * (t (2 * (encNat q.1).length + 1 +
                      listMax List.length q.2.2.2.1) + 1) ^ D_g) +
                    ((((encPruneBody q).length + 1) ^ D_e * (t (2 * (encNat q.1).length + 1 +
                      listMax List.length q.2.2.2.1) + 1) ^ D_e) +
                    (((encPruneBody q).length + 1) ^ D_b * (t (2 * (encNat q.1).length + 1 +
                      listMax List.length q.2.2.2.1) + 1) ^ D_b))))) +
                  (encPruneBody (q.1, q.2.1 - 1, pruneGoodFn acc q, extendBits (prunePosFn acc q),
                    pruneBestStep primeB q.1 q.2.2.2.2 (prunePosFn acc q))).length)) ≤
      200 * ((match s with
        | none => 1
        | some (x, _, _, pos, _) =>
          ((encPrune s).length + 1) ^ D_s *
            (t (2 * (encNat x).length + 1 + listMax List.length pos) + 1) ^ D_s) + 1) := by
    cases s with
    | none => simp [encPrune]
    | some q =>
      rcases q with ⟨x, rem, good, pos, best⟩
      dsimp only [Option.elim_some]
      set M := (encPrune (some (x, rem, good, pos, best))).length + 1 with hM_eq
      set T := t (2 * (encNat x).length + 1 + listMax List.length pos) + 1 with hT_eq
      have hM1 : 1 ≤ M := by omega
      have hT1 : 1 ≤ T := by omega
      have h1T : 1 ≤ T ^ D_s := Nat.one_le_pow _ _ hT1
      have hM_mt : M ≤ M ^ D_s * T ^ D_s :=
        (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ h1T)
      have hS_le : (encPrune (some (x, rem, good, pos, best))).length ≤ M := by rw [hM_eq]; omega
      have hB1 : (encPruneBody (x, rem, good, pos, best)).length + 1 ≤ M := by
        rw [hM_eq]; dsimp only [encPrune, encPruneBody, encPrune1, encPrune2, encPrune3]
        simp only [encOption_some, List.length_cons]; omega
      have hB_le : (encPruneBody (x, rem, good, pos, best)).length ≤ M := by omega
      have hrem_M : (encUnary rem).length + 1 ≤ M := by
        rw [hM_eq]; dsimp only [encPrune, encPruneBody, encPrune1]
        simp only [encOption_some, List.length_cons, length_encPair]; omega
      have hrem_le : ((encUnary rem).length + 1) ^ D_z ≤ M ^ D_s * T ^ D_s :=
        ((Nat.pow_le_pow_left hrem_M D_z).trans
          (Nat.pow_le_pow_right hM1 (by omega))).trans (Nat.le_mul_of_pos_right _ h1T)
      have hg_mt : ((encPruneBody (x, rem, good, pos, best)).length + 1) ^ D_g * T ^ D_g ≤
          M ^ D_s * T ^ D_s :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hB1 D_g).trans (Nat.pow_le_pow_right hM1 (by omega)))
          (Nat.pow_le_pow_right hT1 (by omega))
      have he_mt : ((encPruneBody (x, rem, good, pos, best)).length + 1) ^ D_e * T ^ D_e ≤
          M ^ D_s * T ^ D_s :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hB1 D_e).trans (Nat.pow_le_pow_right hM1 (by omega)))
          (Nat.pow_le_pow_right hT1 (by omega))
      have hb_mt : ((encPruneBody (x, rem, good, pos, best)).length + 1) ^ D_b * T ^ D_b ≤
          M ^ D_s * T ^ D_s :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hB1 D_b).trans (Nat.pow_le_pow_right hM1 (by omega)))
          (Nat.pow_le_pow_right hT1 (by omega))
      have hencSub : (encNat x).length + (encUnary rem).length + (encList encBits good).length +
          (encList encBits pos).length + (encNat best).length ≤ M := by
        rw [hM_eq]; dsimp only [encPrune, encPruneBody, encPrune1, encPrune2, encPrune3]
        simp only [encOption_some, List.length_cons, length_encPair]; omega
      have hencRem1 : (encUnary (rem - 1)).length ≤ M := by
        have h1 : (encUnary (rem - 1)).length ≤ (encUnary rem).length := by
          simp only [encUnary_apply, List.length_replicate]; omega
        omega
      have hlen_ext : (encList encBits (extendBits (prunePosFn acc
          (x, rem, good, pos, best)))).length ≤ 6 * M := by
        have hgen (l : List (List Bool)) :
            (encList encBits (extendBits l)).length ≤ 6 * (encList encBits l).length := by
          induction l with
          | nil => simp [extendBits_eq]
          | cons w tl ih =>
            have hw : extendBits (w :: tl) = (false :: w) :: (true :: w) :: extendBits tl :=
              extendBits_eq _
            rw [hw, encList_cons, encList_cons, encList_cons]
            simp only [encBits_apply, List.length_append, length_frame, List.length_cons]
            omega
        have hpos_len := prunePosFn_len_le acc (x, rem, good, pos, best)
        dsimp only at hpos_len
        exact (hgen _).trans (Nat.mul_le_mul_left 6 (hpos_len.trans (by omega)))
      have hlen_best : (encNat (pruneBestStep primeB x best
          (prunePosFn acc (x, rem, good, pos, best)))).length ≤ 2 * M := by
        have hle := pruneBestStep_le_max (primeB := primeB) x best
          (prunePosFn acc (x, rem, good, pos, best))
        have hnb : (encNat (pruneBestStep primeB x best
            (prunePosFn acc (x, rem, good, pos, best)))).length ≤
            (encNat x).length + (encNat best).length := by
          rw [encNat_apply, encNat_apply, encNat_apply, Nat.size_eq_bits_len,
            Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          rcases le_total x best with h | h
          · rw [max_eq_right h] at hle; exact (Nat.size_le_size hle).trans (Nat.le_add_left _ _)
          · rw [max_eq_left h] at hle; exact (Nat.size_le_size hle).trans (Nat.le_add_right _ _)
        omega
      have hgood_len := pruneGoodFn_len_le acc (x, rem, good, pos, best)
      dsimp only at hgood_len
      have hlen_good' : (encList encBits (pruneGoodFn acc (x, rem, good, pos, best))).length ≤
          M := hgood_len.trans (by omega)
      have hlen_eb_p : (encPruneBody (x, rem - 1, pruneGoodFn acc (x, rem, good, pos, best),
          extendBits (prunePosFn acc (x, rem, good, pos, best)),
          pruneBestStep primeB x best (prunePosFn acc (x, rem, good, pos, best)))).length ≤
          150 * M := by
        dsimp only [encPruneBody, encPrune1, encPrune2, encPrune3]
        simp only [length_encPair]; omega
      have hpairLen : (encPair encPrune encPruneBody
          (some (x, rem, good, pos, best), (x, rem, good, pos, best))).length ≤ 3 * M := by
        rw [length_encPair]; dsimp only; omega
      split_ifs
      · calc _ ≤ 11 * M + (M ^ D_s * T ^ D_s) := by omega
          _ ≤ 200 * (M ^ D_s * T ^ D_s + 1) := by omega
      · calc _ ≤ 166 * M + 4 * (M ^ D_s * T ^ D_s) := by omega
          _ ≤ 200 * (M ^ D_s * T ^ D_s + 1) := by omega
  refine ⟨D_s, by omega, helim.mono 200 (fun s => ?_) (fun s => ?_)⟩
  all_goals · simpa only [Function.comp_def] using hbound s

theorem computableInO_pruneStep {t : ℕ → ℕ} (htc : TimeConstructible t)
    (ht_mono : Monotone t)
    {primeB : ℕ → Bool} (hprime : ComputableInPolyTime primeB encNat encBool) :
    ∃ D_s : ℕ, 1 ≤ D_s ∧ ComputableInO (pruneStep t primeB) encPrune encPrune
      (fun s => match s with
        | none => 1
        | some (x, _, _, pos, _) =>
          ((encPrune s).length + 1) ^ D_s *
            (t (2 * (encNat x).length + 1 + listMax List.length pos) + 1) ^ D_s)
      (fun s => match s with
        | none => 1
        | some (x, _, _, pos, _) =>
          ((encPrune s).length + 1) ^ D_s *
            (t (2 * (encNat x).length + 1 + listMax List.length pos) + 1) ^ D_s) := by
  obtain ⟨D_t, hDt1, htest⟩ := computableInO_acceptsTest htc
  obtain ⟨D_s, hDs, hcomp⟩ := computableInO_pruneStepAcc
    (acc := fun P x b => acceptsInTime t P (encFAC (x, b.reverse))) ht_mono hDt1 htest hprime
  have hfn : pruneStepAcc (fun P x b => acceptsInTime t P (encFAC (x, b.reverse))) primeB =
      pruneStep t primeB := by
    funext s
    cases s <;> rfl
  rw [hfn] at hcomp
  exact ⟨D_s, hDs, hcomp⟩

/-- Equation lemma for `encPrune`. -/
theorem encPrune_eq :
    encPrune = encOption (encPair encNat (encPair encUnary
      (encPair (encList encBits) (encPair (encList encBits) encNat)))) := rfl

/-- Evaluation equation for `encPrune`. -/
theorem encPrune_apply (s : PruneState) :
    encPrune s = encOption (encPair encNat (encPair encUnary
      (encPair (encList encBits) (encPair (encList encBits) encNat)))) s := rfl

/-- Equation lemma for `pruneStep`. -/
theorem pruneStep_eq (t : ℕ → ℕ) (primeB : ℕ → Bool) (s : PruneState) :
    pruneStep t primeB s =
      match s with
      | none => none
      | some (x, rem, good, pos, best) =>
        if rem = 0 then none
        else
          let good' := good.filter fun P =>
            (pos.filter fun b => acceptsInTime t P (encFAC (x, b.reverse))).tail.isEmpty
          let pos1 := pos.filter fun b =>
            (good'.find? fun P => acceptsInTime t P (encFAC (x, b.reverse))).isSome
          let best' := pruneBestStep primeB x best pos1
          some (x, rem - 1, good', extendBits pos1, best') := rfl

end Papers.arxiv_2510_01953
