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

public import Papers.arxiv_2510_01953.Defs
public import CslibFrontier.Computability.Complexity.Classes.Constructible

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Kolmogorov.Conditional
import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Windowed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instance Complexity Bounds, Buhrman–Fortnow Hashing, and Algorithmic Utility

This module formalizes Remarks 2–5, Lemma 2 (the Buhrman–Fortnow 1997 prime-hashing distinguishing
bound), and Theorem 2 (classical and quantum algorithmic utility, together with a counterexample to
the literal subtraction error bound in the source text).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

/-! ### Conditional Universal Machine Helpers & Remarks 2–4 -/

private noncomputable def condHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) : List Bool :=
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  frame (eDesc (desc eS eBit tm))

private theorem condUniversalTMRunFor_condHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (w y : List Bool) (s : ℕ) :
    condUniversalTMRunFor (condHdr tm ++ w) y s =
      tm.runFor (encPair encBits encBits (w, y)) s := by
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hprog : condUniversalTMProgram (condHdr tm ++ w) y =
      frame (eDesc (desc eS eBit tm)) ++ encPair encBits encBits (w, y) := by
    simp [condUniversalTMProgram, condHdr, eS]
  rw [condUniversalTMRunFor, hprog, universalTMRunFor_frame_eDesc_append]

theorem icTimeBounded_le_timeBoundedC_add_of_ge :
    ∃ c C d : ℕ, ∀ (L : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool) (C' d' : ℕ),
      C ≤ C' → d ≤ d' → x.length + 1 ≤ t x.length →
      icTimeBounded L (fun n => C' * (t n + 1) ^ d') x ≤ timeBoundedC t x + c := by
  let encS := encOption (encPair (encPair encBool (encPair encBits encBits)) encUnary)
  let initFn : List Bool × List Bool → Option ((Bool × List Bool × List Bool) × ℕ) :=
    fun wy => some ((wy.1.headD false, wy.1.tail, wy.2), 1)
  let stepFn : Option ((Bool × List Bool × List Bool) × ℕ) →
      Option ((Bool × List Bool × List Bool) × ℕ)
    | some ((b, P, y), s) =>
      if (universalTMRunFor P s).isSome then none else some ((b, P, y), s + 1)
    | none => none
  let finFn : Option ((Bool × List Bool × List Bool) × ℕ) → List Bool
    | some ((b, P, y), s) =>
      match universalTMRunFor P s with
      | some out => if out == y then [b] else []
      | none => []
    | none => []
  have hinit : ComputableInPolyTime initFn (encPair encBits encBits) encS := by
    unfold initFn
    have hw : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst encBits encBits
    have hy : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
    have hh : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1.headD false)
        (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hw
    have ht : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1.tail)
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hw
    exact (ComputableInPolyTime.optionSome _).comp ((hh.prod (ht.prod hy)).prod (.const 1))
  have hstep : ComputableInPolyTime stepFn encS encS := by
    let encB := encPair (encPair encBool (encPair encBits encBits)) encUnary
    have htest : ComputableInPolyTime
        (fun a : (Bool × List Bool × List Bool) × ℕ => (universalTMRunFor a.1.2.1 a.2).isSome)
        encB encBool := by fun_prop
    have hnext : ComputableInPolyTime
        (fun a : (Bool × List Bool × List Bool) × ℕ => some (a.1, a.2 + 1))
        encB encS := by fun_prop
    have hsome : ComputableInPolyTime
        (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
            ((Bool × List Bool × List Bool) × ℕ) =>
          if (universalTMRunFor p.2.1.2.1 p.2.2).isSome then none
          else some (p.2.1, p.2.2 + 1))
        (encPair encS encB) encS :=
      ComputableInPolyTime.ite' (htest.comp (ComputableInPolyTime.snd encS encB))
        (.const none) (hnext.comp (ComputableInPolyTime.snd encS encB))
    have hfn : (fun s => Option.elim s none fun a =>
        if (universalTMRunFor a.1.2.1 a.2).isSome then none else some (a.1, a.2 + 1)) =
        stepFn := by
      funext s; rcases s with _ | ⟨⟨⟨b, P⟩, y⟩, s⟩ <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (.const none) hsome
  have hfin : ComputableInPolyTime finFn encS encBits := by
    let encB := encPair (encPair encBool (encPair encBits encBits)) encUnary
    have hrun : ComputableInPolyTime
        (fun a : (Bool × List Bool × List Bool) × ℕ => universalTMRunFor a.1.2.1 a.2)
        encB (encOption encBits) := by fun_prop
    have hsub : ComputableInPolyTime
        (fun p : ((Option ((Bool × List Bool × List Bool) × ℕ)) ×
            ((Bool × List Bool × List Bool) × ℕ)) × List Bool =>
          if p.2 == p.1.2.1.2.2 then [p.1.2.1.1] else [])
        (encPair (encPair encS encB) encBits) encBits := by fun_prop
    have hsome : ComputableInPolyTime
        (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
            ((Bool × List Bool × List Bool) × ℕ) =>
          match universalTMRunFor p.2.1.2.1 p.2.2 with
          | some out => if out == p.2.1.2.2 then [p.2.1.1] else []
          | none => [])
        (encPair encS encB) encBits := by
      have hfn : (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
            ((Bool × List Bool × List Bool) × ℕ) =>
          Option.elim (universalTMRunFor p.2.1.2.1 p.2.2) []
            fun out => if out == p.2.1.2.2 then [p.2.1.1] else []) =
          (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
              ((Bool × List Bool × List Bool) × ℕ) =>
            match universalTMRunFor p.2.1.2.1 p.2.2 with
            | some out => if out == p.2.1.2.2 then [p.2.1.1] else []
            | none => []) := by
        funext p; cases universalTMRunFor p.2.1.2.1 p.2.2 <;> rfl
      rw [← hfn]
      exact ComputableInPolyTime.optionElimWithInput
        (hrun.comp (ComputableInPolyTime.snd encS encB)) (.const []) hsub
    have hfn : (fun s => Option.elim s [] fun a =>
        match universalTMRunFor a.1.2.1 a.2 with
        | some out => if out == a.1.2.2 then [a.1.1] else []
        | none => []) = finFn := by
      funext s; rcases s with _ | ⟨⟨⟨b, P⟩, y⟩, s⟩ <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (.const []) hsome
  obtain ⟨k, State, _, tm, c0, d0, hiter, _⟩ := exists_partial_iterateWhile hinit hstep hfin
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := condHdr tm
  let C1 := 2 * copyOverhead + 10
  refine ⟨hdr.length + 1, c0 * (3 * C1 + 10) ^ d0 + 1, d0 + 1,
    fun L t x C' d' hC' hd' ht => ?_⟩
  have hne : timeBounded t x ≠ ⊤ := timeBounded_ne_top ht
  obtain ⟨P, hPx, hPlen⟩ := exists_length_eq_timeBoundedNat hne
  have hP_le : P.length ≤ x.length + copyOverhead := by
    rw [hPlen]; exact timeBoundedNat_le_length_add ht
  have hR : ∃ s ≥ 1, (universalTMRunFor P s).isSome :=
    ⟨t x.length, by omega, Option.isSome_iff_exists.mpr ⟨x, hPx⟩⟩
  have hfind := Nat.find_spec hR
  have hfind_le : Nat.find hR ≤ t x.length :=
    Nat.find_le ⟨by omega, Option.isSome_iff_exists.mpr ⟨x, hPx⟩⟩
  have hfind_eq : universalTMRunFor P (Nat.find hR) = some x := by
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hfind.2
    have hout_t : out ∈ universalTMRunFor P (t x.length) :=
      universalTMRunFor_mono P hfind_le hout
    have huniq := Option.some.inj (hout_t.symm.trans hPx)
    rw [hout, huniq]
  let b := charBit L x
  let Q := hdr ++ (b :: P)
  have htm_run (y : List Bool) (hy_len : y.length ≤ t x.length) :
      tm.ComputesInTimeAndSpace (encPair encBits encBits (b :: P, y))
        (encBits (if x == y then [b] else []))
        (C' * (t x.length + 1) ^ d')
        (c0 * ((2 * (2 * (b :: P).length + y.length + 5) + 4 * t x.length + 20) +
          (encPair encBits encBits (b :: P, y)).length + 1) ^ d0) := by
    let r := Nat.find hR - 1
    let w0 := b :: P
    have hw0_len : w0.length = P.length + 1 := rfl
    have hstep_n : ∀ m ≤ r, stepFn^[m] (initFn (w0, y)) = some ((b, P, y), m + 1) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hnot : ¬ (m + 1 ≥ 1 ∧ (universalTMRunFor P (m + 1)).isSome = true) :=
          Nat.find_min hR (by omega)
        have hf : (universalTMRunFor P (m + 1)).isSome = false := by
          cases hb : (universalTMRunFor P (m + 1)).isSome
          · rfl
          · exact absurd ⟨by omega, hb⟩ hnot
        simp [stepFn, hf]
    have hne_nil : ∀ m < r, encS (stepFn^[m + 1] (initFn (w0, y))) ≠ [] := by
      intro m hm
      rw [Function.iterate_succ_apply', hstep_n m (by omega)]
      have hnot : ¬ (m + 1 ≥ 1 ∧ (universalTMRunFor P (m + 1)).isSome = true) :=
        Nat.find_min hR (by omega)
      have hf : (universalTMRunFor P (m + 1)).isSome = false := by
        cases hb : (universalTMRunFor P (m + 1)).isSome
        · rfl
        · exact absurd ⟨by omega, hb⟩ hnot
      simp [stepFn, hf, encS]
    have hnil_r : encS (stepFn^[r + 1] (initFn (w0, y))) = [] := by
      rw [Function.iterate_succ_apply', hstep_n r le_rfl]
      have hs : (universalTMRunFor P (r + 1)).isSome = true := by
        simpa [r, Nat.sub_add_cancel hfind.1] using hfind.2
      simp [stepFn, hs, encS]
    have hl : ∀ m ≤ r, (encS (stepFn^[m] (initFn (w0, y)))).length ≤
        2 * (2 * w0.length + y.length + 5) + 4 * t x.length + 20 := by
      intro m hm
      rw [hstep_n m hm]
      simp only [encS, encOption_some, encPair_apply, encBool_apply, encBits_apply, encUnary_apply,
        length_frame, List.length_cons, List.length_nil, List.length_append, List.length_replicate]
      omega
    have hc := hiter (w0, y) r _ hl hne_nil hnil_r
    rw [hstep_n r le_rfl, Nat.sub_add_cancel hfind.1] at hc
    dsimp only [finFn] at hc
    rw [hfind_eq] at hc
    refine ⟨hc.1, hc.2.1.mono ?_, hc.2.2⟩
    have hr1 : Nat.find hR ≤ t x.length + 1 := by omega
    have hin_len : (encPair encBits encBits (w0, y)).length ≤ 3 * t x.length + C1 := by
      simp only [encPair_apply, encBits_apply, w0, C1]
      rw [List.length_append, length_frame, List.length_cons]
      omega
    have hl_bound : 2 * (2 * w0.length + y.length + 5) + 4 * t x.length + 20 +
        (encPair encBits encBits (w0, y)).length + 1 ≤ (3 * C1 + 10) * (t x.length + 1) := by
      simp only [w0, List.length_cons, C1] at hin_len ⊢
      nlinarith
    have hpow_d : (t x.length + 1) ^ (d0 + 1) ≤ (t x.length + 1) ^ d' :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hd'
    calc c0 * Nat.find hR * _ ^ d0 ≤ c0 * (t x.length + 1) *
          ((3 * C1 + 10) ^ d0 * (t x.length + 1) ^ d0) := by
            rw [Nat.mul_assoc, Nat.mul_assoc]
            exact Nat.mul_le_mul_left c0
              (Nat.mul_le_mul hr1 (Nat.pow_le_pow_left hl_bound d0 |>.trans_eq (Nat.mul_pow _ _ _)))
      _ = c0 * (3 * C1 + 10) ^ d0 * (t x.length + 1) ^ (d0 + 1) := by ring
      _ ≤ (c0 * (3 * C1 + 10) ^ d0 + 1) * (t x.length + 1) ^ (d0 + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
      _ ≤ C' * (t x.length + 1) ^ d' := Nat.mul_le_mul hC' hpow_d
  have hcons : LConsistent L (fun n => C' * (t n + 1) ^ d') Q := by
    intro y out h_eval
    rw [evalInTime_eq] at h_eval
    rw [condUniversalTMRunFor_condHdr] at h_eval
    rcases eq_or_ne y x with rfl | hyx
    · have hmem : [b] ∈ tm.runFor (encPair encBits encBits (b :: P, y))
          (C' * (t y.length + 1) ^ d') := by
        simpa [encBits_apply] using
          (Turing.MultiTapeTM.mem_runFor_iff tm).mpr ((htm_run y (by omega)).runFrom_of_le le_rfl)
      rw [Option.mem_def.mp hmem] at h_eval
      cases hb : b <;> simp only [hb, Option.some.injEq] at h_eval <;>
        [rw [← h_eval]; rw [← h_eval]] <;> simpa [b, charBit_eq] using hb
    · change (match tm.runFor (encPair encBits encBits (b :: P, y))
          (C' * (t y.length + 1) ^ d') with
        | some [true] => some true
        | some [false] => some false
        | _ => none) = some out at h_eval
      cases hrun : tm.runFor (encPair encBits encBits (b :: P, y))
          (C' * (t y.length + 1) ^ d') with
      | none => rw [hrun] at h_eval; simp at h_eval
      | some v =>
        exfalso
        have hdone : tm.Computes (encPair encBits encBits (b :: P, y)) [] := by
          let l_y := 2 * (2 * (b :: P).length + y.length + 5) + 4 * t x.length + 20
          have hw0_len : (b :: P).length = P.length + 1 := rfl
          have hstep_n : ∀ m ≤ Nat.find hR - 1,
              stepFn^[m] (initFn (b :: P, y)) = some ((b, P, y), m + 1) := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [Function.iterate_succ_apply', ih (by omega)]
              have hnot := Nat.find_min hR (show m + 1 < Nat.find hR by omega)
              have hf : (universalTMRunFor P (m + 1)).isSome = false := by
                cases hb' : (universalTMRunFor P (m + 1)).isSome
                · rfl
                · exact absurd ⟨by omega, hb'⟩ hnot
              simp [stepFn, hf]
          have hne_nil : ∀ m < Nat.find hR - 1,
              encS (stepFn^[m + 1] (initFn (b :: P, y))) ≠ [] := by
            intro m hm
            rw [Function.iterate_succ_apply', hstep_n m (by omega)]
            have hnot := Nat.find_min hR (show m + 1 < Nat.find hR by omega)
            have hf : (universalTMRunFor P (m + 1)).isSome = false := by
              cases hb' : (universalTMRunFor P (m + 1)).isSome
              · rfl
              · exact absurd ⟨by omega, hb'⟩ hnot
            simp [stepFn, hf, encS]
          have hnil_r : encS (stepFn^[Nat.find hR - 1 + 1] (initFn (b :: P, y))) = [] := by
            rw [Function.iterate_succ_apply', hstep_n _ le_rfl]
            dsimp only [stepFn]
            rw [Nat.sub_add_cancel hfind.1, hfind.2]
            simp [encS]
          have hl : ∀ m ≤ Nat.find hR - 1,
              (encS (stepFn^[m] (initFn (b :: P, y)))).length ≤ l_y := by
            intro m hm
            rw [hstep_n m hm]
            simp only [encS, encOption_some, encPair_apply, encBool_apply, encBits_apply,
              encUnary_apply, length_frame, List.length_cons, List.length_nil, List.length_append,
              List.length_replicate, l_y]
            omega
          have hc := hiter (b :: P, y) (Nat.find hR - 1) l_y hl hne_nil hnil_r
          rw [hstep_n _ le_rfl, Nat.sub_add_cancel hfind.1] at hc
          dsimp only [finFn] at hc
          rw [hfind_eq] at hc
          dsimp only at hc
          rw [beq_false_of_ne hyx.symm] at hc
          simpa [encBits_apply] using hc.1
        obtain ⟨u, hu, hout⟩ := hdone
        obtain ⟨hv_halted, hv_out⟩ := (Turing.MultiTapeTM.mem_runFor_iff tm).mp hrun
        have hv_eq : v = [] := by
          rcases le_total u (C' * (t y.length + 1) ^ d') with hle | hle
          · have hcfg := tm.runFrom_eq_of_halt _ hle hu
            rw [← hv_out, hcfg, hout]
          · have hcfg := tm.runFrom_eq_of_halt _ hle hv_halted
            rw [← hv_out, ← hcfg, hout]
        rw [hrun, hv_eq] at h_eval
        simp at h_eval
  have hdec : (evalInTime Q (fun n => C' * (t n + 1) ^ d') x).isSome = true := by
    rw [evalInTime_eq]
    rw [condUniversalTMRunFor_condHdr]
    have hmem : [b] ∈ tm.runFor (encPair encBits encBits (b :: P, x))
        (C' * (t x.length + 1) ^ d') := by
      simpa [encBits_apply] using
        (Turing.MultiTapeTM.mem_runFor_iff tm).mpr ((htm_run x (by omega)).runFrom_of_le le_rfl)
    rw [Option.mem_def.mp hmem]
    cases b <;> rfl
  refine (icTimeBounded_le_natCast_iff.mpr ⟨Q, le_rfl, hcons, hdec⟩).trans ?_
  rw [timeBoundedC_eq]
  rw [show Q.length = hdr.length + 1 + P.length by simp [Q]; omega, hPlen,
    ← natCast_timeBoundedNat hne]
  exact_mod_cast show hdr.length + 1 + timeBoundedNat t x ≤ timeBoundedNat t x + (hdr.length + 1) by
    omega

/-- **Remark 2 (`rem:icleqC`)**: For every language `L` and time bound `t` satisfying
`x.length + 1 ≤ t x.length`, time-bounded instance complexity is upper bounded by time-bounded
Kolmogorov complexity up to a polynomial simulation overhead in time and an additive constant in
description length: `ic^{t'}(x : L) ≤ C^t(x) + O(1)`. -/
theorem icTimeBounded_le_timeBoundedC_add :
    ∃ c C d : ℕ, ∀ (L : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool),
      x.length + 1 ≤ t x.length →
      icTimeBounded L (fun n => C * (t n + 1) ^ d) x ≤ timeBoundedC t x + c :=
  let ⟨c, C, d, h⟩ := icTimeBounded_le_timeBoundedC_add_of_ge
  ⟨c, C, d, fun L t x => h L t x C d le_rfl le_rfl⟩

/-! ### Remark 3: `ic^t(x:L) ≤ CD^t(x) ≤ C^t(x)` -/

/-- **Remark 3 (part 1, `rem:icleqCD`)**: For any language `L`, time bound `t` with
`x.length + 1 ≤ t x.length`, and string `x`, time-bounded instance complexity is bounded by
distinguishing complexity up to polynomial simulation time and an additive constant:
`ic^{t'}(x : L) ≤ CD^t(x) + O(1)`. -/
theorem icTimeBounded_le_CDTimeBounded_add :
    ∃ c C d : ℕ, ∀ (L : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool),
      x.length + 1 ≤ t x.length →
      icTimeBounded L (fun n => C * (t n + 1) ^ d) x ≤ CDTimeBounded t x + c := by
  obtain ⟨c2, C2, d2, hrem2⟩ := icTimeBounded_le_timeBoundedC_add_of_ge
  let encS := encOption (encPair (encPair encBool (encPair encBits encBits)) encUnary)
  let initFn : List Bool × List Bool → Option ((Bool × List Bool × List Bool) × ℕ) :=
    fun wy => some ((wy.1.headD false, wy.1.tail, wy.2), 1)
  let stepFn : Option ((Bool × List Bool × List Bool) × ℕ) →
      Option ((Bool × List Bool × List Bool) × ℕ)
    | some ((b, P, y), s) =>
      if (condUniversalTMRunFor P y s).isSome then none else some ((b, P, y), s + 1)
    | none => none
  let finFn : Option ((Bool × List Bool × List Bool) × ℕ) → List Bool
    | some ((b, P, y), s) =>
      match condUniversalTMRunFor P y s with
      | some [true] => [b]
      | _ => []
    | none => []
  have hinit : ComputableInPolyTime initFn (encPair encBits encBits) encS := by
    unfold initFn
    have hw := ComputableInPolyTime.fst encBits encBits
    have hy := ComputableInPolyTime.snd encBits encBits
    have hh := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hw
    have ht := (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hw
    exact (ComputableInPolyTime.optionSome _).comp ((hh.prod (ht.prod hy)).prod (.const 1))
  have hstep : ComputableInPolyTime stepFn encS encS := by
    let encB := encPair (encPair encBool (encPair encBits encBits)) encUnary
    have htest : ComputableInPolyTime
        (fun a : (Bool × List Bool × List Bool) × ℕ =>
          (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2).isSome)
        encB encBool := by fun_prop
    have hnext : ComputableInPolyTime
        (fun a : (Bool × List Bool × List Bool) × ℕ => some (a.1, a.2 + 1))
        encB encS := by fun_prop
    have hsome : ComputableInPolyTime
        (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
            ((Bool × List Bool × List Bool) × ℕ) =>
          if (condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2).isSome then none
          else some (p.2.1, p.2.2 + 1))
        (encPair encS encB) encS :=
      ComputableInPolyTime.ite' (htest.comp (ComputableInPolyTime.snd encS encB))
        (.const none) (hnext.comp (ComputableInPolyTime.snd encS encB))
    have hfn : (fun s => Option.elim s none fun a =>
        if (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2).isSome then none
        else some (a.1, a.2 + 1)) = stepFn := by
      funext s; rcases s with _ | ⟨⟨⟨b, P⟩, y⟩, s⟩ <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (.const none) hsome
  have hfin : ComputableInPolyTime finFn encS encBits := by
    let encB := encPair (encPair encBool (encPair encBits encBits)) encUnary
    have hrun : ComputableInPolyTime
        (fun a : (Bool × List Bool × List Bool) × ℕ => condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2)
        encB (encOption encBits) := by fun_prop
    have hsub : ComputableInPolyTime
        (fun p : ((Option ((Bool × List Bool × List Bool) × ℕ)) ×
            ((Bool × List Bool × List Bool) × ℕ)) × List Bool =>
          if p.2 == [true] then [p.1.2.1.1] else [])
        (encPair (encPair encS encB) encBits) encBits := by fun_prop
    have hsome : ComputableInPolyTime
        (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
            ((Bool × List Bool × List Bool) × ℕ) =>
          match condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2 with
          | some [true] => [p.2.1.1]
          | _ => [])
        (encPair encS encB) encBits := by
      have hfn : (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
            ((Bool × List Bool × List Bool) × ℕ) =>
          Option.elim (condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2) []
            fun out => if out == [true] then [p.2.1.1] else []) =
          (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
              ((Bool × List Bool × List Bool) × ℕ) =>
            match condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2 with
            | some [true] => [p.2.1.1]
            | _ => []) := by
        funext p
        cases h : condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2 with
        | none => rfl
        | some out =>
          rcases out with _ | ⟨hd, _ | _⟩
          · rfl
          · cases hd <;> rfl
          · simp
      rw [← hfn]
      exact ComputableInPolyTime.optionElimWithInput
        (hrun.comp (ComputableInPolyTime.snd encS encB)) (.const []) hsub
    have hfn : (fun s => Option.elim s [] fun a =>
        match condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2 with
        | some [true] => [a.1.1]
        | _ => []) = finFn := by
      funext s; rcases s with _ | ⟨⟨⟨b, P⟩, y⟩, s⟩ <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (.const []) hsome
  obtain ⟨k, State, _, tm, c0, d0, hiter, _⟩ := exists_partial_iterateWhile hinit hstep hfin
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := condHdr tm
  let C1 := 2 * (copyOverhead + c2) + 10
  let C_sim := c0 * (3 * C1 + 10) ^ d0 + 1
  let c_max := max (hdr.length + 1) (copyOverhead + c2)
  let C_max := max C2 C_sim
  let d_max := max d2 (d0 + 1)
  refine ⟨c_max, C_max, d_max, fun L t x ht => ?_⟩
  by_cases htop : CDTimeBounded t x = ⊤
  · simp [htop]
  · set k := (CDTimeBounded t x).toNat
    have hk_eq : CDTimeBounded t x = k := (ENat.natCast_toNat htop).symm
    rw [hk_eq]
    by_cases hk_big : x.length + copyOverhead + c2 ≤ k
    · have hC_le : timeBoundedC t x ≤ x.length + copyOverhead := by
        rw [timeBoundedC_eq]
        have hne := timeBounded_ne_top ht
        rw [← natCast_timeBoundedNat hne]
        exact_mod_cast timeBoundedNat_le_length_add ht
      have hic := hrem2 L t x C_max d_max (le_max_left _ _) (le_max_left _ _) ht
      refine hic.trans ?_
      have h1 : timeBoundedC t x + c2 ≤ (x.length + copyOverhead : ℕ∞) + c2 :=
        add_le_add hC_le le_rfl
      have h2 : (x.length + copyOverhead : ℕ∞) + c2 ≤ k + c_max := by
        exact_mod_cast show x.length + copyOverhead + c2 ≤ k + c_max by omega
      exact h1.trans h2
    · obtain ⟨P, hPlen, hPx, hPy⟩ := CDTimeBounded_le_natCast_iff.mp hk_eq.le
      have hPlen_lt : P.length < x.length + copyOverhead + c2 := by omega
      have hPx_true : [true] ∈ condUniversalTMRunFor P x (t x.length) := by
        rw [evalInTime_eq] at hPx
        cases hrun : condUniversalTMRunFor P x (t x.length) with
        | none => rw [hrun] at hPx; simp at hPx
        | some out =>
          rw [hrun] at hPx
          rcases out with _ | ⟨hd, _ | _⟩ <;> try (simp at hPx)
          cases hd <;> simp_all [Option.mem_def]
      have ht_pos : 1 ≤ t x.length := by omega
      have hRx : ∃ s ≥ 1, (condUniversalTMRunFor P x s).isSome :=
        ⟨t x.length, ht_pos, Option.isSome_iff_exists.mpr ⟨[true], hPx_true⟩⟩
      let b := charBit L x
      let Q := hdr ++ (b :: P)
      have hcons : LConsistent L (fun n => C_max * (t n + 1) ^ d_max) Q := by
        intro y out h_eval
        rw [evalInTime_eq] at h_eval
        rw [condUniversalTMRunFor_condHdr] at h_eval
        rcases eq_or_ne y x with rfl | hyx
        · have hfindx := Nat.find_spec hRx
          have hfindx_le : Nat.find hRx ≤ t y.length :=
            Nat.find_le ⟨ht_pos, Option.isSome_iff_exists.mpr ⟨[true], hPx_true⟩⟩
          have hfindx_eq : condUniversalTMRunFor P y (Nat.find hRx) = some [true] := by
            obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hfindx.2
            have hout'_t : out' ∈ condUniversalTMRunFor P y (t y.length) :=
              condUniversalTMRunFor_mono P y hfindx_le hout'
            have huniq := Option.some.inj (hout'_t.symm.trans hPx_true)
            rw [hout', huniq]
          let rx := Nat.find hRx - 1
          let w0 := b :: P
          have hw0_len : w0.length = P.length + 1 := rfl
          have hstep_n : ∀ m ≤ rx, stepFn^[m] (initFn (w0, y)) = some ((b, P, y), m + 1) := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ih =>
              rw [Function.iterate_succ_apply', ih (by omega)]
              have hnot := Nat.find_min hRx (show m + 1 < Nat.find hRx by omega)
              have hf : (condUniversalTMRunFor P y (m + 1)).isSome = false := by
                cases hb' : (condUniversalTMRunFor P y (m + 1)).isSome
                · rfl
                · exact absurd ⟨by omega, hb'⟩ hnot
              simp [stepFn, hf]
          have hne_nil : ∀ m < rx, encS (stepFn^[m + 1] (initFn (w0, y))) ≠ [] := by
            intro m hm
            rw [Function.iterate_succ_apply', hstep_n m (by omega)]
            have hnot := Nat.find_min hRx (show m + 1 < Nat.find hRx by omega)
            have hf : (condUniversalTMRunFor P y (m + 1)).isSome = false := by
              cases hb' : (condUniversalTMRunFor P y (m + 1)).isSome
              · rfl
              · exact absurd ⟨by omega, hb'⟩ hnot
            simp [stepFn, hf, encS]
          have hnil_r : encS (stepFn^[rx + 1] (initFn (w0, y))) = [] := by
            rw [Function.iterate_succ_apply', hstep_n rx le_rfl]
            dsimp only [stepFn, rx]
            rw [Nat.sub_add_cancel hfindx.1, hfindx.2]
            simp [encS]
          have hl : ∀ m ≤ rx, (encS (stepFn^[m] (initFn (w0, y)))).length ≤
              2 * (2 * w0.length + y.length + 5) + 4 * t y.length + 20 := by
            intro m hm
            rw [hstep_n m hm]
            simp only [encS, encOption_some, encPair_apply, encBool_apply, encBits_apply,
              encUnary_apply, length_frame, List.length_cons, List.length_nil, List.length_append,
              List.length_replicate]
            omega
          have hc := hiter (w0, y) rx _ hl hne_nil hnil_r
          rw [hstep_n rx le_rfl, Nat.sub_add_cancel hfindx.1] at hc
          dsimp only [finFn] at hc
          rw [hfindx_eq] at hc
          have htm_le : c0 * Nat.find hRx *
              (2 * (2 * w0.length + y.length + 5) + 4 * t y.length + 20 +
                (encPair encBits encBits (w0, y)).length + 1) ^ d0 ≤
              C_max * (t y.length + 1) ^ d_max := by
            have hin_len : (encPair encBits encBits (w0, y)).length ≤ 3 * t y.length + C1 := by
              simp only [encPair_apply, encBits_apply, w0, C1]
              rw [List.length_append, length_frame, List.length_cons]
              omega
            have hl_bound : 2 * (2 * w0.length + y.length + 5) + 4 * t y.length + 20 +
                (encPair encBits encBits (w0, y)).length + 1 ≤
                (3 * C1 + 10) * (t y.length + 1) := by
              simp only [w0, List.length_cons, C1] at hin_len ⊢
              nlinarith
            have hpow_d : (t y.length + 1) ^ (d0 + 1) ≤ (t y.length + 1) ^ d_max :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
            calc c0 * Nat.find hRx * _ ^ d0 ≤ c0 * (t y.length + 1) *
                  ((3 * C1 + 10) ^ d0 * (t y.length + 1) ^ d0) := by
                    rw [Nat.mul_assoc, Nat.mul_assoc]
                    exact Nat.mul_le_mul_left c0 (Nat.mul_le_mul
                      (hfindx_le.trans (Nat.le_succ _))
                      (Nat.pow_le_pow_left hl_bound d0 |>.trans_eq (Nat.mul_pow _ _ _)))
              _ = c0 * (3 * C1 + 10) ^ d0 * (t y.length + 1) ^ (d0 + 1) := by ring
              _ ≤ C_sim * (t y.length + 1) ^ (d0 + 1) :=
                    Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
              _ ≤ C_max * (t y.length + 1) ^ d_max :=
                    Nat.mul_le_mul (le_max_right _ _) hpow_d
          have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (w0, y))
              (encBits [b]) (C_max * (t y.length + 1) ^ d_max) _ :=
            ⟨hc.1, hc.2.1.mono htm_le, hc.2.2⟩
          have hmem : [b] ∈ tm.runFor (encPair encBits encBits (w0, y))
              (C_max * (t y.length + 1) ^ d_max) := by
            simpa [encBits_apply] using
              (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
          rw [Option.mem_def.mp hmem] at h_eval
          cases hb : b <;> simp only [hb, Option.some.injEq] at h_eval <;>
            [rw [← h_eval]; rw [← h_eval]] <;> simpa [b, charBit_eq] using hb
        · change (match tm.runFor (encPair encBits encBits (b :: P, y))
              (C_max * (t y.length + 1) ^ d_max) with
            | some [true] => some true
            | some [false] => some false
            | _ => none) = some out at h_eval
          cases hrun : tm.runFor (encPair encBits encBits (b :: P, y))
              (C_max * (t y.length + 1) ^ d_max) with
          | none => rw [hrun] at h_eval; simp at h_eval
          | some v =>
            exfalso
            have hPy_f := hPy y hyx
            have hPy_false : [false] ∈ condUniversalTMRunFor P y (t y.length) := by
              rw [evalInTime_eq] at hPy_f
              cases hr : condUniversalTMRunFor P y (t y.length) with
              | none => rw [hr] at hPy_f; simp at hPy_f
              | some out' =>
                rw [hr] at hPy_f
                rcases out' with _ | ⟨hd, _ | _⟩ <;> try (simp at hPy_f)
                cases hd <;> simp_all [Option.mem_def]
            have ht_y_pos : 1 ≤ t y.length := by
              by_contra! h0
              have : t y.length = 0 := by omega
              rw [this, condUniversalTMRunFor_zero] at hPy_false
              cases hPy_false
            have hRy : ∃ s ≥ 1, (condUniversalTMRunFor P y s).isSome :=
              ⟨t y.length, ht_y_pos, Option.isSome_iff_exists.mpr ⟨[false], hPy_false⟩⟩
            have hfindy := Nat.find_spec hRy
            have hfindy_le : Nat.find hRy ≤ t y.length :=
              Nat.find_le ⟨ht_y_pos, Option.isSome_iff_exists.mpr ⟨[false], hPy_false⟩⟩
            have hfindy_eq : condUniversalTMRunFor P y (Nat.find hRy) = some [false] := by
              obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hfindy.2
              have hout'_t : out' ∈ condUniversalTMRunFor P y (t y.length) :=
                condUniversalTMRunFor_mono P y hfindy_le hout'
              have huniq := Option.some.inj (hout'_t.symm.trans hPy_false)
              rw [hout', huniq]
            have hdone : tm.Computes (encPair encBits encBits (b :: P, y)) [] := by
              let l_y := 2 * (2 * (b :: P).length + y.length + 5) + 4 * Nat.find hRy + 20
              have hstep_n : ∀ m ≤ Nat.find hRy - 1,
                  stepFn^[m] (initFn (b :: P, y)) = some ((b, P, y), m + 1) := by
                intro m hm
                induction m with
                | zero => rfl
                | succ m ih =>
                  rw [Function.iterate_succ_apply', ih (by omega)]
                  have hnot := Nat.find_min hRy (show m + 1 < Nat.find hRy by omega)
                  have hf : (condUniversalTMRunFor P y (m + 1)).isSome = false := by
                    cases hb' : (condUniversalTMRunFor P y (m + 1)).isSome
                    · rfl
                    · exact absurd ⟨by omega, hb'⟩ hnot
                  simp [stepFn, hf]
              have hne_nil : ∀ m < Nat.find hRy - 1,
                  encS (stepFn^[m + 1] (initFn (b :: P, y))) ≠ [] := by
                intro m hm
                rw [Function.iterate_succ_apply', hstep_n m (by omega)]
                have hnot := Nat.find_min hRy (show m + 1 < Nat.find hRy by omega)
                have hf : (condUniversalTMRunFor P y (m + 1)).isSome = false := by
                  cases hb' : (condUniversalTMRunFor P y (m + 1)).isSome
                  · rfl
                  · exact absurd ⟨by omega, hb'⟩ hnot
                simp [stepFn, hf, encS]
              have hnil_r : encS (stepFn^[Nat.find hRy - 1 + 1] (initFn (b :: P, y))) = [] := by
                rw [Function.iterate_succ_apply', hstep_n _ le_rfl]
                dsimp only [stepFn]
                rw [Nat.sub_add_cancel hfindy.1, hfindy.2]
                simp [encS]
              have hl : ∀ m ≤ Nat.find hRy - 1,
                  (encS (stepFn^[m] (initFn (b :: P, y)))).length ≤ l_y := by
                intro m hm
                rw [hstep_n m hm]
                simp only [encS, encOption_some, encPair_apply, encBool_apply, encBits_apply,
                  encUnary_apply, length_frame, List.length_cons, List.length_nil,
                  List.length_append, List.length_replicate, l_y]
                omega
              have hc := hiter (b :: P, y) (Nat.find hRy - 1) l_y hl hne_nil hnil_r
              rw [hstep_n _ le_rfl, Nat.sub_add_cancel hfindy.1] at hc
              dsimp only [finFn] at hc
              rw [hfindy_eq] at hc
              simpa [encBits_apply] using hc.1
            obtain ⟨u, hu, hout⟩ := hdone
            obtain ⟨hv_halted, hv_out⟩ := (Turing.MultiTapeTM.mem_runFor_iff tm).mp hrun
            have hv_eq : v = [] := by
              rcases le_total u (C_max * (t y.length + 1) ^ d_max) with hle | hle
              · have hcfg := tm.runFrom_eq_of_halt _ hle hu
                rw [← hv_out, hcfg, hout]
              · have hcfg := tm.runFrom_eq_of_halt _ hle hv_halted
                rw [← hv_out, ← hcfg, hout]
            rw [hrun, hv_eq] at h_eval
            simp at h_eval
      have hdec : (evalInTime Q (fun n => C_max * (t n + 1) ^ d_max) x).isSome = true := by
        have hfindx := Nat.find_spec hRx
        have hfindx_le : Nat.find hRx ≤ t x.length :=
          Nat.find_le ⟨ht_pos, Option.isSome_iff_exists.mpr ⟨[true], hPx_true⟩⟩
        have hfindx_eq : condUniversalTMRunFor P x (Nat.find hRx) = some [true] := by
          obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hfindx.2
          have hout'_t : out' ∈ condUniversalTMRunFor P x (t x.length) :=
            condUniversalTMRunFor_mono P x hfindx_le hout'
          have huniq := Option.some.inj (hout'_t.symm.trans hPx_true)
          rw [hout', huniq]
        let rx := Nat.find hRx - 1
        let w0 := b :: P
        have hw0_len : w0.length = P.length + 1 := rfl
        have hstep_n : ∀ m ≤ rx, stepFn^[m] (initFn (w0, x)) = some ((b, P, x), m + 1) := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih (by omega)]
            have hnot := Nat.find_min hRx (show m + 1 < Nat.find hRx by omega)
            have hf : (condUniversalTMRunFor P x (m + 1)).isSome = false := by
              cases hb' : (condUniversalTMRunFor P x (m + 1)).isSome
              · rfl
              · exact absurd ⟨by omega, hb'⟩ hnot
            simp [stepFn, hf]
        have hne_nil : ∀ m < rx, encS (stepFn^[m + 1] (initFn (w0, x))) ≠ [] := by
          intro m hm
          rw [Function.iterate_succ_apply', hstep_n m (by omega)]
          have hnot := Nat.find_min hRx (show m + 1 < Nat.find hRx by omega)
          have hf : (condUniversalTMRunFor P x (m + 1)).isSome = false := by
            cases hb' : (condUniversalTMRunFor P x (m + 1)).isSome
            · rfl
            · exact absurd ⟨by omega, hb'⟩ hnot
          simp [stepFn, hf, encS]
        have hnil_r : encS (stepFn^[rx + 1] (initFn (w0, x))) = [] := by
          rw [Function.iterate_succ_apply', hstep_n rx le_rfl]
          dsimp only [stepFn, rx]
          rw [Nat.sub_add_cancel hfindx.1, hfindx.2]
          simp [encS]
        have hl : ∀ m ≤ rx, (encS (stepFn^[m] (initFn (w0, x)))).length ≤
            2 * (2 * w0.length + x.length + 5) + 4 * t x.length + 20 := by
          intro m hm
          rw [hstep_n m hm]
          simp only [encS, encOption_some, encPair_apply, encBool_apply, encBits_apply,
            encUnary_apply, length_frame, List.length_cons, List.length_nil, List.length_append,
            List.length_replicate]
          omega
        have hc := hiter (w0, x) rx _ hl hne_nil hnil_r
        rw [hstep_n rx le_rfl, Nat.sub_add_cancel hfindx.1] at hc
        dsimp only [finFn] at hc
        rw [hfindx_eq] at hc
        have htm_le : c0 * Nat.find hRx *
            (2 * (2 * w0.length + x.length + 5) + 4 * t x.length + 20 +
              (encPair encBits encBits (w0, x)).length + 1) ^ d0 ≤
            C_max * (t x.length + 1) ^ d_max := by
          have hin_len : (encPair encBits encBits (w0, x)).length ≤ 3 * t x.length + C1 := by
            simp only [encPair_apply, encBits_apply, w0, C1]
            rw [List.length_append, length_frame, List.length_cons]
            omega
          have hl_bound : 2 * (2 * w0.length + x.length + 5) + 4 * t x.length + 20 +
              (encPair encBits encBits (w0, x)).length + 1 ≤ (3 * C1 + 10) * (t x.length + 1) := by
            simp only [w0, List.length_cons, C1] at hin_len ⊢
            nlinarith
          have hpow_d : (t x.length + 1) ^ (d0 + 1) ≤ (t x.length + 1) ^ d_max :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
          calc c0 * Nat.find hRx *
                (2 * (2 * w0.length + x.length + 5) + 4 * t x.length + 20 +
                  (encPair encBits encBits (w0, x)).length + 1) ^ d0 ≤
                c0 * (t x.length + 1) * ((3 * C1 + 10) ^ d0 * (t x.length + 1) ^ d0) := by
                  rw [Nat.mul_assoc, Nat.mul_assoc]
                  exact Nat.mul_le_mul_left c0 (Nat.mul_le_mul
                    (hfindx_le.trans (Nat.le_succ _))
                    (Nat.pow_le_pow_left hl_bound d0 |>.trans_eq (Nat.mul_pow _ _ _)))
            _ = c0 * (3 * C1 + 10) ^ d0 * (t x.length + 1) ^ (d0 + 1) := by ring
            _ ≤ C_sim * (t x.length + 1) ^ (d0 + 1) :=
                  Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
            _ ≤ C_max * (t x.length + 1) ^ d_max :=
                  Nat.mul_le_mul (le_max_right _ _) hpow_d
        have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (w0, x))
            (encBits [b]) (C_max * (t x.length + 1) ^ d_max) _ :=
          ⟨hc.1, hc.2.1.mono htm_le, hc.2.2⟩
        have hmem : [b] ∈ tm.runFor (encPair encBits encBits (w0, x))
            (C_max * (t x.length + 1) ^ d_max) := by
          simpa [encBits_apply] using
            (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
        rw [evalInTime_eq]
        rw [condUniversalTMRunFor_condHdr, Option.mem_def.mp hmem]
        cases b <;> rfl
      refine (icTimeBounded_le_natCast_iff.mpr ⟨Q, le_rfl, hcons, hdec⟩).trans ?_
      rw [show Q.length = hdr.length + 1 + P.length by simp [Q]; omega]
      exact_mod_cast show hdr.length + 1 + P.length ≤ k + c_max by
        dsimp only [c_max]; omega

private theorem computableInO_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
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

/-- **Remark 3 (part 2, `rem:icleqCD`)**: For any time-constructible bound `t` satisfying
`∀ n, n + 1 ≤ t n`, time-bounded distinguishing complexity is bounded by time-bounded Kolmogorov
complexity up to polynomial simulation time (including `|x|`) and an additive constant:
`CD^{t'}(x) ≤ C^t(x) + O(1)`. -/
theorem CDTimeBounded_le_timeBoundedC_add {t : ℕ → ℕ} (htc : TimeConstructible t)
    (ht : ∀ n, n + 1 ≤ t n) :
    ∃ c C d : ℕ, ∀ x : List Bool,
      CDTimeBounded (fun n => C * (t n + x.length + 1) ^ d) x ≤ timeBoundedC t x + c := by
  obtain ⟨dd, ed, hdeg_d⟩ := Universal.exists_computableInDegree_decodeDesc
  let encPY := encPair encBits encBits
  have hdec_poly : ComputableInPolyTime
      (fun py : List Bool × List Bool => Universal.decodeDesc (unframe py.1))
      encPY Universal.eDesc :=
    hdeg_d.computableInPolyTime.comp
      (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.fst encBits encBits))
  have hebit_poly : ComputableInPolyTime (⇑eBit) encBool encUnary := by
    rw [show ⇑eBit = fun b : Bool => if b then 1 else 0 from
      funext fun b => by cases b <;> rfl]
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.id' (encIn := encBool))
      (.const (1 : ℕ)) (.const (0 : ℕ))
  have hdrop_list : ComputableInPolyTime (fun py : List Bool × List Bool => dropFrame py.1)
      encPY (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp
      (ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.fst encBits encBits))
  have hinp_poly : ComputableInPolyTime
      (fun py : List Bool × List Bool => (dropFrame py.1).map eBit)
      encPY (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hdrop_list
      (hebit_poly.comp (ComputableInPolyTime.snd encPY encBool))
  obtain ⟨D1, h_pre⟩ := computableInO_of_polyTime (hdec_poly.prod hinp_poly)
  have h_d : ComputableInO
      (fun py : List Bool × List Bool => Universal.decodeDesc (unframe py.1))
      encPY Universal.eDesc
      (fun py => ((encPY py).length + 1) ^ D1) (fun py => ((encPY py).length + 1) ^ D1) :=
    ComputableInO.fst' h_pre
  have h_inp : ComputableInO
      (fun py : List Bool × List Bool => (dropFrame py.1).map eBit)
      encPY (encList encUnary)
      (fun py => ((encPY py).length + 1) ^ D1) (fun py => ((encPY py).length + 1) ^ D1) :=
    ComputableInO.snd' h_pre
  have h_t : ComputableInO (fun py : List Bool × List Bool => t py.2.length)
      encPY encNat (fun py => (encPY py).length + t py.2.length)
      (fun py => (encPY py).length + t py.2.length) :=
    htc.computableInO.comp (ComputableInO.snd encBits encBits)
  let T_arg : List Bool × List Bool → ℕ := fun py =>
    ((encPY py).length + 1) ^ D1 +
      (((encPY py).length + 1) ^ D1 + ((encPY py).length + t py.2.length))
  have h_arg : ComputableInO
      (fun py : List Bool × List Bool =>
        (Universal.decodeDesc (unframe py.1), (dropFrame py.1).map eBit, t py.2.length))
      encPY Universal.eIn T_arg T_arg :=
    h_d.prod (h_inp.prod h_t)
  have h_univ := Universal.computableInO_universal_nlogn.comp h_arg
  have h_both := (ComputableInO.snd encBits encBits).prod h_univ
  have hnz_poly : ComputableInPolyTime (fun n : ℕ => n != 0) encUnary encBool := by
    have hbeq := ComputableInPolyTime.unary_beq (α := ℕ) (input := encUnary)
      ComputableInPolyTime.id' (.const 0)
    have hnot : ComputableInPolyTime Bool.not encBool encBool := ComputableInPolyTime.bool_not
    rw [show (fun n : ℕ => n != 0) = fun n : ℕ => !decide (n = 0) from
      funext fun n => by cases n <;> rfl]
    exact hnot.comp hbeq
  have hmap_poly : ComputableInPolyTime (fun l : List ℕ => l.map (· != 0))
      (encList encUnary) encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.id' (encIn := encList encUnary))
        (hnz_poly.comp (ComputableInPolyTime.snd (encList encUnary) encUnary)))
  let postFn : List Bool × (List ℕ × Bool) → List Bool := fun q =>
    if q.2.2 && (q.2.1.map (· != 0) == q.1) then [true] else [false]
  have hpost_poly : ComputableInPolyTime postFn (encPair encBits Universal.eOut) encBits := by
    let encQ := encPair encBits Universal.eOut
    have hq1 : ComputableInPolyTime (fun q : List Bool × (List ℕ × Bool) => q.1) encQ encBits :=
      ComputableInPolyTime.fst encBits Universal.eOut
    have hq2 : ComputableInPolyTime (fun q : List Bool × (List ℕ × Bool) => q.2)
        encQ Universal.eOut :=
      ComputableInPolyTime.snd encBits Universal.eOut
    have hq21 : ComputableInPolyTime (fun q : List Bool × (List ℕ × Bool) => q.2.1)
        encQ (encList encUnary) :=
      (ComputableInPolyTime.fst (encList encUnary) encBool).comp hq2
    have hq22 : ComputableInPolyTime (fun q : List Bool × (List ℕ × Bool) => q.2.2)
        encQ encBool :=
      (ComputableInPolyTime.snd (encList encUnary) encBool).comp hq2
    have heq : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × Bool) => decide (q.2.1.map (· != 0) = q.1))
        encQ encBool :=
      (hmap_poly.comp hq21).decide_eq' hq1
    have hand : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × Bool) => q.2.2 && (q.2.1.map (· != 0) == q.1))
        encQ encBool := by
      have hlist_eq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
        by_cases h : a = b <;> simp [h]
      rw [show (fun q : List Bool × (List ℕ × Bool) => q.2.2 && (q.2.1.map (· != 0) == q.1)) =
        fun q => q.2.2 && decide (q.2.1.map (· != 0) = q.1) from funext fun q => by
          rw [hlist_eq]]
      exact ComputableInPolyTime.bool_and.comp (hq22.prod heq)
    exact ComputableInPolyTime.ite' hand (.const [true]) (.const [false])
  obtain ⟨D3, h_post⟩ := computableInO_of_polyTime hpost_poly
  have h_all := h_post.comp h_both
  obtain ⟨c_all, ⟨k, State, _, tm, htm⟩, -⟩ := h_all
  obtain ⟨c_arg, -, harg_len⟩ := h_arg
  obtain ⟨c_both, -, hboth_len⟩ := h_both
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := condHdr tm
  let D12 := D1 + 1
  let B0 := 2 * copyOverhead + 4
  let C_arg := 2 * B0 ^ D1 + B0 + 1
  let C_in := c_arg * (C_arg + 1)
  let C_univ := (C_in + 3) ^ 6 + C_in + 1
  let C_both := c_both * (B0 + C_arg + C_univ + 1)
  let D_max := (D12 * 6 + 2) * (D3 + 1)
  let C_max := c_all * ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) + 1
  refine ⟨hdr.length, C_max, D_max, fun x => ?_⟩
  have hx_t : x.length + 1 ≤ t x.length := ht x.length
  have hne : timeBounded t x ≠ ⊤ := timeBounded_ne_top hx_t
  obtain ⟨P, hPx, hPlen⟩ := exists_length_eq_timeBoundedNat hne
  have hP_le : P.length ≤ x.length + copyOverhead := by
    rw [hPlen]; exact timeBoundedNat_le_length_add hx_t
  let Q := hdr ++ P
  have htime_bound (y : List Bool) :
      c_all * (((encPY (P, y)).length + (T_arg (P, y) +
        ((Universal.eIn (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length)).length +
          (Universal.descLen (Universal.decodeDesc (unframe P)) +
            listMax id ((dropFrame P).map eBit) + 2) ^ 6 *
            ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1))))) +
        ((encPair encBits Universal.eOut
          (y, Universal.universal (Universal.decodeDesc (unframe P),
            (dropFrame P).map eBit, t y.length))).length + 1) ^ D3 + 1) ≤
        C_max * (t y.length + x.length + 1) ^ D_max := by
    let N := t y.length + x.length + 1
    have hN_pos : 1 ≤ N := by omega
    have hy_t : y.length + 1 ≤ t y.length := ht y.length
    have hpy_len : (encPY (P, y)).length + 1 ≤ B0 * N := by
      simp only [encPY, encPair_apply, encBits_apply, List.length_append, length_frame, B0, N]
      nlinarith [hx_t, hy_t, hP_le]
    have hTarg_le : T_arg (P, y) ≤ C_arg * N ^ D12 := by
      have hp1 : ((encPY (P, y)).length + 1) ^ D1 ≤ B0 ^ D1 * N ^ D12 := by
        refine (Nat.pow_le_pow_left hpy_len D1).trans ?_
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos (by omega))
      have hp3 : (encPY (P, y)).length + t y.length ≤ (B0 + 1) * N ^ D12 := by
        have hN_le : N ≤ N ^ D12 := Nat.le_self_pow (by omega) N
        have hsum : (encPY (P, y)).length + t y.length ≤ (B0 + 1) * N := by
          have : t y.length ≤ N := by dsimp [N]; omega
          nlinarith
        exact hsum.trans (Nat.mul_le_mul_left (B0 + 1) hN_le)
      dsimp only [T_arg, C_arg]
      nlinarith
    have hein_le : (Universal.eIn (Universal.decodeDesc (unframe P),
        (dropFrame P).map eBit, t y.length)).length ≤ C_in * N ^ D12 := by
      have h1 := harg_len (P, y)
      have h2 : T_arg (P, y) + 1 ≤ (C_arg + 1) * N ^ D12 := by
        have h1N : 1 ≤ N ^ D12 := Nat.one_le_pow _ _ hN_pos
        nlinarith
      exact h1.trans ((Nat.mul_le_mul_left c_arg h2).trans_eq (by dsimp [C_in]; ring))
    have hdesc_le : Universal.descLen (Universal.decodeDesc (unframe P)) ≤ C_in * N ^ D12 := by
      have h1 : Universal.descLen (Universal.decodeDesc (unframe P)) ≤
          (Universal.eIn (Universal.decodeDesc (unframe P),
            (dropFrame P).map eBit, t y.length)).length := by
        simp only [Universal.descLen, Universal.eIn, length_encPair]
        omega
      exact h1.trans hein_le
    have hlmax : listMax id ((dropFrame P).map eBit) ≤ 1 := by
      refine listMax_le fun n hn => ?_
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
      cases b <;> decide
    have hlog_le : (t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1) ≤ N ^ 2 := by
      have h1 : Nat.log 2 (t y.length + 1) < t y.length + 1 := Nat.log_lt_self 2 (by omega)
      have h2 : Nat.log 2 (t y.length + 1) + 1 ≤ N := by dsimp [N]; omega
      have h3 : t y.length + 1 ≤ N := by dsimp [N]; omega
      nlinarith
    have huniv_term :
        (Universal.eIn (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length)).length +
        (Universal.descLen (Universal.decodeDesc (unframe P)) +
          listMax id ((dropFrame P).map eBit) + 2) ^ 6 *
          ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)) ≤
          C_univ * N ^ (D12 * 6 + 2) := by
      have hbase : Universal.descLen (Universal.decodeDesc (unframe P)) +
          listMax id ((dropFrame P).map eBit) + 2 ≤ (C_in + 3) * N ^ D12 := by
        have h1N : 1 ≤ N ^ D12 := Nat.one_le_pow _ _ hN_pos
        nlinarith
      have hpow6 : (Universal.descLen (Universal.decodeDesc (unframe P)) +
          listMax id ((dropFrame P).map eBit) + 2) ^ 6 ≤ (C_in + 3) ^ 6 * N ^ (D12 * 6) := by
        refine (Nat.pow_le_pow_left hbase 6).trans ?_
        rw [Nat.mul_pow, ← Nat.pow_mul]
      have hmul := Nat.mul_le_mul hpow6 hlog_le
      have hpow_eq : N ^ (D12 * 6) * N ^ 2 = N ^ (D12 * 6 + 2) := by rw [← Nat.pow_add]
      have hein2 : (Universal.eIn (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length)).length ≤ C_in * N ^ (D12 * 6 + 2) :=
        hein_le.trans (Nat.mul_le_mul_left C_in (Nat.pow_le_pow_right hN_pos (by omega)))
      calc _ ≤ C_in * N ^ (D12 * 6 + 2) + ((C_in + 3) ^ 6 * N ^ (D12 * 6)) * N ^ 2 :=
              Nat.add_le_add hein2 hmul
        _ = (C_in + (C_in + 3) ^ 6) * N ^ (D12 * 6 + 2) := by
              rw [Nat.mul_assoc ((C_in + 3) ^ 6), hpow_eq, ← Nat.add_mul]
        _ ≤ C_univ * N ^ (D12 * 6 + 2) :=
              Nat.mul_le_mul_right _ (by dsimp [C_univ]; omega)
    have hpre_all : (encPY (P, y)).length + (T_arg (P, y) +
        ((Universal.eIn (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length)).length +
          (Universal.descLen (Universal.decodeDesc (unframe P)) +
            listMax id ((dropFrame P).map eBit) + 2) ^ 6 *
            ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)))) ≤
        (B0 + C_arg + C_univ) * N ^ (D12 * 6 + 2) := by
      have hpy2 : (encPY (P, y)).length ≤ B0 * N ^ (D12 * 6 + 2) :=
        (Nat.le_succ _).trans (hpy_len.trans
          (Nat.mul_le_mul_left B0 (Nat.le_self_pow (by omega) N)))
      have hTarg2 : T_arg (P, y) ≤ C_arg * N ^ (D12 * 6 + 2) :=
        hTarg_le.trans (Nat.mul_le_mul_left C_arg (Nat.pow_le_pow_right hN_pos (by omega)))
      refine (Nat.add_le_add hpy2 (Nat.add_le_add hTarg2 huniv_term)).trans_eq ?_
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_assoc]
    have hboth_le : (encPair encBits Universal.eOut
        (y, Universal.universal (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length))).length + 1 ≤
        (C_both + 1) * N ^ (D12 * 6 + 2) := by
      have h1 := hboth_len (P, y)
      dsimp only at h1
      have h1N : 1 ≤ N ^ (D12 * 6 + 2) := Nat.one_le_pow _ _ hN_pos
      have hsum : (encPY (P, y)).length + (T_arg (P, y) +
          ((Universal.eIn (Universal.decodeDesc (unframe P),
            (dropFrame P).map eBit, t y.length)).length +
            (Universal.descLen (Universal.decodeDesc (unframe P)) +
              listMax id ((dropFrame P).map eBit) + 2) ^ 6 *
              ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)))) + 1 ≤
          (B0 + C_arg + C_univ + 1) * N ^ (D12 * 6 + 2) :=
        (Nat.add_le_add hpre_all h1N).trans_eq
          ((Nat.add_mul (B0 + C_arg + C_univ) 1 _).trans (congrArg _ (Nat.one_mul _))).symm
      have h2' : (encPair encBits Universal.eOut
          (y, Universal.universal (Universal.decodeDesc (unframe P),
            (dropFrame P).map eBit, t y.length))).length ≤
          C_both * N ^ (D12 * 6 + 2) :=
        (h1.trans (Nat.mul_le_mul_left c_both hsum)).trans_eq (Nat.mul_assoc _ _ _).symm
      exact (Nat.add_le_add h2' h1N).trans_eq
        ((Nat.add_mul C_both 1 _).trans (congrArg _ (Nat.one_mul _))).symm
    have hpost_pow : ((encPair encBits Universal.eOut
        (y, Universal.universal (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length))).length + 1) ^ D3 ≤
        (C_both + 1) ^ D3 * N ^ D_max := by
      refine (Nat.pow_le_pow_left hboth_le D3).trans ?_
      rw [Nat.mul_pow, ← Nat.pow_mul]
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos ?_)
      have hmul_d : (D12 * 6 + 2) * D3 ≤ (D12 * 6 + 2) * (D3 + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)
      exact hmul_d
    have hD_le : D12 * 6 + 2 ≤ D_max := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hpre_Dmax : (encPY (P, y)).length + (T_arg (P, y) +
        ((Universal.eIn (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length)).length +
          (Universal.descLen (Universal.decodeDesc (unframe P)) +
            listMax id ((dropFrame P).map eBit) + 2) ^ 6 *
            ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)))) ≤
        (B0 + C_arg + C_univ) * N ^ D_max :=
      hpre_all.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos hD_le))
    have h1N : 1 ≤ N ^ D_max := Nat.one_le_pow _ _ hN_pos
    have hsum2 : (encPY (P, y)).length + (T_arg (P, y) +
        ((Universal.eIn (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length)).length +
          (Universal.descLen (Universal.decodeDesc (unframe P)) +
            listMax id ((dropFrame P).map eBit) + 2) ^ 6 *
            ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)))) +
        ((encPair encBits Universal.eOut
          (y, Universal.universal (Universal.decodeDesc (unframe P),
            (dropFrame P).map eBit, t y.length))).length + 1) ^ D3 + 1 ≤
        ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_max := by
      have hcalc : (B0 + C_arg + C_univ) * N ^ D_max + (C_both + 1) ^ D3 * N ^ D_max + 1 ≤
          ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_max := by
        calc (B0 + C_arg + C_univ) * N ^ D_max + (C_both + 1) ^ D3 * N ^ D_max + 1
            ≤ (B0 + C_arg + C_univ) * N ^ D_max + (C_both + 1) ^ D3 * N ^ D_max + N ^ D_max :=
              Nat.add_le_add_left h1N _
          _ = ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3) * N ^ D_max + N ^ D_max := by
              rw [← Nat.add_mul]
          _ = ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_max := by
              rw [Nat.add_mul _ 1, Nat.one_mul]
      exact (Nat.add_le_add (Nat.add_le_add hpre_Dmax hpost_pow) le_rfl).trans hcalc
    refine (Nat.mul_le_mul_left c_all hsum2).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by dsimp [C_max]; exact Nat.le_succ _)
  have htm_run (y : List Bool) :
      ∃ s, tm.ComputesInTimeAndSpace (encPair encBits encBits (P, y))
        (encBits (if y == x then [true] else [false]))
        (C_max * (t y.length + x.length + 1) ^ D_max) s := by
    have hc := htm (P, y)
    have heq_out :
        postFn (y, Universal.universal (Universal.decodeDesc (unframe P),
          (dropFrame P).map eBit, t y.length)) = if y == x then [true] else [false] := by
      dsimp only [postFn, Universal.universal]
      rcases eq_or_ne y x with rfl | hyx
      · obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp hPx
        rw [hout]
        simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
      · cases hsim : Universal.simulate (Universal.decodeDesc (unframe P))
            ((dropFrame P).map eBit) (t y.length) with
        | mk out halted =>
          cases halted
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hyx]
          · have hmem_y : out.map (· != 0) ∈ universalTMRunFor P (t y.length) :=
              mem_universalTMRunFor_iff.mpr ⟨out, hsim, rfl⟩
            have hout_x : out.map (· != 0) = x := by
              rcases le_total (t y.length) (t x.length) with hle | hle
              · exact Option.some.inj ((universalTMRunFor_mono P hle hmem_y).symm.trans hPx)
              · exact (Option.some.inj
                  ((universalTMRunFor_mono P hle hPx).symm.trans hmem_y)).symm
            rw [hout_x, beq_false_of_ne hyx.symm, beq_false_of_ne hyx]
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Function.comp_def] at hc
    rw [heq_out] at hc
    exact ⟨_, hc.1, hc.2.1.mono (htime_bound y), hc.2.2⟩
  have hx_eval : evalInTime Q (fun n => C_max * (t n + x.length + 1) ^ D_max) x = some true := by
    rw [evalInTime_eq]
    rw [condUniversalTMRunFor_condHdr]
    obtain ⟨_, hcx⟩ := htm_run x
    have hmem : [true] ∈ tm.runFor (encPair encBits encBits (P, x))
        (C_max * (t x.length + x.length + 1) ^ D_max) := by
      simpa [encBits_apply] using
        (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hcx.runFrom_of_le le_rfl)
    rw [Option.mem_def.mp hmem]
  have hy_eval (y : List Bool) (hyx : y ≠ x) :
      evalInTime Q (fun n => C_max * (t n + x.length + 1) ^ D_max) y = some false := by
    rw [evalInTime_eq]
    rw [condUniversalTMRunFor_condHdr]
    obtain ⟨_, hcy⟩ := htm_run y
    have hmem : [false] ∈ tm.runFor (encPair encBits encBits (P, y))
        (C_max * (t y.length + x.length + 1) ^ D_max) := by
      simpa [encBits_apply, beq_false_of_ne hyx] using
        (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hcy.runFrom_of_le le_rfl)
    rw [Option.mem_def.mp hmem]
  refine (CDTimeBounded_le_natCast_iff.mpr ⟨Q, le_rfl, hx_eval, hy_eval⟩).trans ?_
  rw [timeBoundedC_eq]
  rw [show Q.length = hdr.length + P.length by simp [Q], hPlen, ← natCast_timeBoundedNat hne]
  exact_mod_cast show hdr.length + timeBoundedNat t x ≤ timeBoundedNat t x + hdr.length by omega

/-- Trivial linear-length upper bound on distinguishing complexity: for every `x`,
`CD^{C * (n + |x| + 1)^d}(x) ≤ |x| + c`. -/
theorem CDTimeBounded_le_length_add :
    ∃ c C d : ℕ, ∀ x : List Bool,
      CDTimeBounded (fun n => C * (n + 1 + x.length + 1) ^ d) x ≤ x.length + c := by
  obtain ⟨c, C, d, h⟩ := CDTimeBounded_le_timeBoundedC_add timeConstructible_succ (fun _ => le_rfl)
  refine ⟨c + copyOverhead, C, d, fun x => (h x).trans ?_⟩
  have hne := timeBounded_ne_top (t := fun n => n + 1) (x := x) le_rfl
  rw [timeBoundedC_eq]
  rw [← natCast_timeBoundedNat hne]
  have hle := timeBoundedNat_le_length_add (t := fun n => n + 1) (x := x) le_rfl
  exact_mod_cast show timeBoundedNat (fun n => n + 1) x + c ≤ x.length + (c + copyOverhead) by
    omega

end Papers.arxiv_2510_01953
