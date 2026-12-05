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

public import Papers.arxiv_2504_19537.OVEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Multi-Tape Turing Machine Running-Time Analysis of `ovToEncDFA`

This module proves that the two-pass streaming reduction `ovToEncDFA : List (List Bool) ×
List (List Bool) → EncDFA` defined in `OVEncoding.lean` is computable on a multi-tape Turing
machine in time `O((L + 1) * (d + log L + 1)^D)`, where `L = (encOV p).length` and
`d = OV.dim p`:

* **Pass 1 (`exists_computableInO_ovScanParams`)**: streams `ovScanStep` via
  `ComputableInTimeAndSpace.foldl_bits_stream`, maintaining the monotonicity invariant
  `cur ≤ dMax ≤ ovScanMaxLen x` on every bitstring `x`.
* **Pass 2 (`computableInO_ovParseRun`)**: runs `ComputableTidilyInTimeAndSpace.streamFold`
  initialized with `ovScanParams x` to stream the state and transition lists of `ovToEncDFABits x`.
* **Combined reduction (`exists_computableInO_ovToEncDFA`)**: pairs the streamed states, start
  state, streamed transitions, and accepting states into `encDFA (ovToEncDFA p)`.

## Main results

* `Papers.arxiv_2504_19537.exists_computableInO_ovToEncDFA`
-/

public section

namespace Papers.arxiv_2504_19537

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Internal encodings for Pass 1 and Pass 2 -/

private abbrev encOVScanState : OVScanState ↪ List Bool :=
  encPair (encPair (encPair (encPair OV.encParseState encNat) encNat) encUnary) encUnary

private abbrev encOVParams : OVParams ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) encUnary) encUnary

private abbrev encOVEmitState : (OVParams × OV.ParseState) ↪ List Bool :=
  encPair encOVParams OV.encParseState

private def ovEmitStep (p : (OVParams × OV.ParseState) × Bool) : OVParams × OV.ParseState :=
  (p.1.1, OV.parseStep (p.1.2, p.2))

/-! ### Pass 1: streaming time and space bounds for `ovScanParams` -/

private theorem foldl_ovScanStep_inv (st : OVScanState) (l : List Bool) (hcd : st.1.2 ≤ st.2) :
    let st' := l.foldl ovScanStep st
    st'.1.1.1.1.1.2 + st'.1.1.1.1.2 ≤ st.1.1.1.1.1.2 + st.1.1.1.1.2 + l.length ∧
      st'.1.1.1.2 + st'.1.1.2 ≤ st.1.1.1.2 + st.1.1.2 + l.length ∧
      st'.1.2 ≤ st'.2 ∧ st.2 ≤ st'.2 := by
  induction l generalizing st with
  | nil => exact ⟨by simp, by simp, hcd, le_rfl⟩
  | cons b l ih =>
    rcases ovScanStep_bounds st b hcd with ⟨h1, h2, h3, h4⟩
    rcases ih (ovScanStep st b) h3 with ⟨ih1, ih2, ih3, ih4⟩
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨by omega, by omega, ih3, le_trans h4 ih4⟩

private theorem length_encParseState_local (ps : OV.ParseState) :
    (OV.encParseState ps).length = 43 + 2 * Nat.size ps.1.2 + Nat.size ps.2 := by
  enc_len [encNat_apply, Nat.size_eq_bits_len, List.length_singleton]

private theorem length_encOVScanState (st : OVScanState) :
    (encOVScanState st).length =
      703 + 32 * Nat.size st.1.1.1.1.1.2 + 16 * Nat.size st.1.1.1.1.2 +
        8 * Nat.size st.1.1.1.2 + 4 * Nat.size st.1.1.2 + 2 * st.1.2 + st.2 := by
  enc_len [encNat_apply, encUnary_apply, Nat.size_eq_bits_len, List.length_singleton,
    List.length_replicate]

private theorem length_encOVParams (params : OVParams) :
    (encOVParams params).length =
      7 + 8 * Nat.size params.1.1.1 + 4 * Nat.size params.1.1.2 + 2 * params.1.2 + params.2 := by
  enc_len [encNat_apply, encUnary_apply, Nat.size_eq_bits_len, List.length_replicate]

private theorem length_encOVScanState_take_le (x : List Bool) (i : ℕ) :
    (encOVScanState ((x.take i).foldl ovScanStep ovScanInit)).length ≤
      703 + 60 * Nat.size x.length + 3 * ovScanMaxLen x := by
  set st := (x.take i).foldl ovScanStep ovScanInit
  have hinv := foldl_ovScanStep_inv ovScanInit (x.take i) (le_rfl)
  have h1 : st.1.1.1.1.1.2 + st.1.1.1.1.2 ≤ min i x.length := by
    simpa only [st, ovScanInit_parse, List.length_take, Nat.zero_add] using hinv.1
  have h2 : st.1.1.1.2 + st.1.1.2 ≤ min i x.length := by
    simpa only [st, ovScanInit_n1, ovScanInit_n2, List.length_take, Nat.zero_add] using hinv.2.1
  have h3 : st.1.2 ≤ st.2 := hinv.2.2.1
  have htake : min i x.length ≤ x.length := min_le_right _ _
  have hdrop : st.2 ≤ ovScanMaxLen x := by
    have hsplit : x = x.take i ++ x.drop i := (List.take_append_drop i x).symm
    have heq : ovScanRun x = (x.drop i).foldl ovScanStep st := by
      rw [ovScanRun_eq_foldl]
      conv_lhs => rw [hsplit]
      rw [List.foldl_append]
    rw [ovScanMaxLen_eq_snd, heq]
    exact (foldl_ovScanStep_inv st (x.drop i) h3).2.2.2
  have hs1 := Nat.size_le_size (show st.1.1.1.1.1.2 ≤ x.length by omega)
  have hs2 := Nat.size_le_size (show st.1.1.1.1.2 ≤ x.length by omega)
  have hs3 := Nat.size_le_size (show st.1.1.1.2 ≤ x.length by omega)
  have hs4 := Nat.size_le_size (show st.1.1.2 ≤ x.length by omega)
  rw [length_encOVScanState]
  omega

private theorem length_encOVParams_scan_le (x : List Bool) :
    (encOVParams (ovScanParams x)).length ≤
      9 + 13 * Nat.size x.length + 2 * ovScanMaxLen x := by
  rcases foldl_ovScanStep_inv ovScanInit x (le_rfl) with ⟨_, h2, _, _⟩
  simp only [ovScanInit_n1, ovScanInit_n2, Nat.zero_add] at h2
  have h2' : (ovScanRun x).1.1.1.2 + (ovScanRun x).1.1.2 ≤ x.length := by
    rw [ovScanRun_eq_foldl]; exact h2
  have hs1 := Nat.size_le_size (show (ovScanRun x).1.1.1.2 ≤ x.length by omega)
  have hs2 := Nat.size_le_size (show (ovScanRun x).1.1.2 ≤ x.length by omega)
  have hs12 := Nat.size_le_size (show (ovScanRun x).1.1.1.2 + (ovScanRun x).1.1.2 ≤ x.length by
    omega)
  rw [length_encOVParams, ovScanParams_eq_ofScan, ovParamsOfScan_n1, ovParamsOfScan_n2,
    ovParamsOfScan_d, ovParamsOfScan_k, ovScanMaxLen_eq_snd]
  omega

private theorem length_encParseState_stream_le (x : List Bool) (j : ℕ) :
    (OV.encParseState (streamState ((((false, false), false), 0), 0) OV.parseStep x j)).length ≤
      43 + 3 * Nat.size x.length := by
  have hstep : ∀ (ps : OV.ParseState) (b : Bool),
      (OV.parseStep (ps, b)).1.2 + (OV.parseStep (ps, b)).2 ≤ ps.1.2 + ps.2 + 1 := fun ps b => by
    unfold OV.parseStep; split_ifs <;> simp only <;> omega
  have hfold : ∀ (ps : OV.ParseState) (l : List Bool),
      (l.foldl (fun s b => OV.parseStep (s, b)) ps).1.2 +
        (l.foldl (fun s b => OV.parseStep (s, b)) ps).2 ≤ ps.1.2 + ps.2 + l.length := by
    intro ps l
    induction l generalizing ps with
    | nil => simp
    | cons b l ih =>
      have := ih (OV.parseStep (ps, b))
      have := hstep ps b
      simp only [List.foldl_cons, List.length_cons]
      omega
  have h1 : (streamState ((((false, false), false), 0), 0) OV.parseStep x j).1.2 +
      (streamState ((((false, false), false), 0), 0) OV.parseStep x j).2 ≤ x.length := by
    have := hfold ((((false, false), false), 0), 0) (x.take j)
    simp only [List.length_take, Nat.zero_add] at this
    exact this.trans (min_le_right _ _)
  have hs1 := Nat.size_le_size (show
    (streamState ((((false, false), false), 0), 0) OV.parseStep x j).1.2 ≤ x.length by omega)
  have hs2 := Nat.size_le_size (show
    (streamState ((((false, false), false), 0), 0) OV.parseStep x j).2 ≤ x.length by omega)
  rw [length_encParseState_local]
  omega

open ComputableInPolyTime in
private theorem computableInPolyTime_ovScanStep :
    ComputableInPolyTime (fun p : OVScanState × Bool => ovScanStep p.1 p.2)
      (encPair encOVScanState encBool) encOVScanState := by
  have hps : ComputableInPolyTime (fun p : OVScanState × Bool => OV.parseStep (p.1.1.1.1.1, p.2))
      (encPair encOVScanState encBool) OV.encParseState :=
    OV.computableInPolyTime_parseStep.comp
      ((((((fst encOVScanState encBool).fst').fst').fst').fst').prod (snd encOVScanState encBool))
  have hn1 : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.1.1.1.2)
      (encPair encOVScanState encBool) encNat := by fun_prop
  have hn2 : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.1.1.2)
      (encPair encOVScanState encBool) encNat := by fun_prop
  have hcur : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.1.2)
      (encPair encOVScanState encBool) encUnary := by fun_prop
  have hdMax : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.2)
      (encPair encOVScanState encBool) encUnary := by fun_prop
  have hc1 : ComputableInPolyTime
      (fun p : OVScanState × Bool => !p.1.1.1.1.1.1.1.1.1 && !p.1.1.1.1.1.1.1.1.2)
      (encPair encOVScanState encBool) encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.1.1.1.1.1.1.2)
      (encPair encOVScanState encBool) encBool := by fun_prop
  have hc3 : ComputableInPolyTime (fun p : OVScanState × Bool => p.2)
      (encPair encOVScanState encBool) encBool := by fun_prop
  have hc4 : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.1.1.1.1.1.1.1.1)
      (encPair encOVScanState encBool) encBool := by fun_prop
  have hbKeep : ComputableInPolyTime
      (fun p : OVScanState × Bool =>
        ((((OV.parseStep (p.1.1.1.1.1, p.2), p.1.1.1.1.2), p.1.1.1.2), p.1.1.2), p.1.2))
      (encPair encOVScanState encBool) encOVScanState :=
    (((hps.prod hn1).prod hn2).prod hcur).prod hdMax
  have hcur1 : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.1.2 + 1)
      (encPair encOVScanState encBool) encUnary := unary_add' hcur (const 1)
  have hdMax1 : ComputableInPolyTime (fun p : OVScanState × Bool => max p.1.2 (p.1.1.2 + 1))
      (encPair encOVScanState encBool) encUnary := unary_max.comp (hdMax.prod hcur1)
  have hbBit : ComputableInPolyTime
      (fun p : OVScanState × Bool =>
        ((((OV.parseStep (p.1.1.1.1.1, p.2), p.1.1.1.1.2), p.1.1.1.2), p.1.1.2 + 1),
          max p.1.2 (p.1.1.2 + 1)))
      (encPair encOVScanState encBool) encOVScanState :=
    (((hps.prod hn1).prod hn2).prod hcur1).prod hdMax1
  have hn1s : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.1.1.1.2 + 1)
      (encPair encOVScanState encBool) encNat := binary_add' hn1 (const 1)
  have hn2s : ComputableInPolyTime (fun p : OVScanState × Bool => p.1.1.1.2 + 1)
      (encPair encOVScanState encBool) encNat := binary_add' hn2 (const 1)
  have hbEndB : ComputableInPolyTime
      (fun p : OVScanState × Bool =>
        ((((OV.parseStep (p.1.1.1.1.1, p.2), p.1.1.1.1.2), p.1.1.1.2 + 1), 0), p.1.2))
      (encPair encOVScanState encBool) encOVScanState :=
    (((hps.prod hn1).prod hn2s).prod (const 0)).prod hdMax
  have hbEndA : ComputableInPolyTime
      (fun p : OVScanState × Bool =>
        ((((OV.parseStep (p.1.1.1.1.1, p.2), p.1.1.1.1.2 + 1), p.1.1.1.2), 0), p.1.2))
      (encPair encOVScanState encBool) encOVScanState :=
    (((hps.prod hn1s).prod hn2).prod (const 0)).prod hdMax
  exact ite' hc1 hbKeep (ite' hc2 hbBit (ite' hc3 hbKeep (ite' hc4 hbEndB hbEndA)))

open ComputableInPolyTime in
private theorem computableInPolyTime_ovParamsOfScan :
    ComputableInPolyTime ovParamsOfScan encOVScanState encOVParams := by
  have hn1 : ComputableInPolyTime (fun st : OVScanState => st.1.1.1.2) encOVScanState encNat := by
    fun_prop
  have hn2 : ComputableInPolyTime (fun st : OVScanState => st.1.1.2) encOVScanState encNat := by
    fun_prop
  have hd : ComputableInPolyTime (fun st : OVScanState => st.2) encOVScanState encUnary := by
    fun_prop
  have hk : ComputableInPolyTime (fun st : OVScanState => max (Nat.size (st.1.1.1.2 + st.1.1.2)) 1)
      encOVScanState encUnary :=
    unary_max.comp ((binary_size.comp (binary_add' hn1 hn2)).prod (const 1))
  exact ((hn1.prod hn2).prod hd).prod hk

private theorem exists_computableInO_ovScanParams :
    ∃ D₁, ComputableInO ovScanParams encBits encOVParams
      (fun x => (x.length + 1) * (ovScanMaxLen x + Nat.size x.length + 1) ^ D₁)
      (fun x => (ovScanMaxLen x + Nat.size x.length + 1) ^ D₁) := by
  obtain ⟨dS, _, hS_deg⟩ := computableInPolyTime_ovScanStep.exists_degree
  obtain ⟨tS, sS, ⟨cS, htS⟩, ⟨cS', hsS⟩, hS_tm⟩ := Internal.NormalForm.degree hS_deg
  have hS : ComputableInTimeAndSpace (fun p : OVScanState × Bool => ovScanStep p.1 p.2)
      (encPair encOVScanState encBool) encOVScanState tS sS :=
    ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hS_tm
  let Y (x : List Bool) : ℕ := ovScanMaxLen x + Nat.size x.length + 1
  have hY_pos (x : List Bool) : 1 ≤ Y x := by simp only [Y]; omega
  have hB (x : List Bool) (i : ℕ) (_hi : i ≤ x.length) :
      (encOVScanState ((x.take i).foldl ovScanStep ovScanInit)).length ≤ 703 * Y x := by
    have h := length_encOVScanState_take_le x i
    simp only [Y]; omega
  have hE (x : List Bool) (i : ℕ) (hi : i < x.length) :
      (encPair encOVScanState encBool ((x.take i).foldl ovScanStep ovScanInit, x[i])).length + 1 ≤
        1409 * Y x := by
    rw [length_encPair, encBool_apply, List.length_singleton]
    dsimp only
    have h := hB x i hi.le
    have hY := hY_pos x
    omega
  obtain ⟨cRun, hRun⟩ := hS.foldl_bits_stream ovScanInit
    (R := fun x => cS * (1409 * Y x) ^ dS)
    (Q := fun x => cS' * (1409 * Y x) ^ dS)
    (B := fun x => 703 * Y x)
    (fun x i hi => (htS _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE x i hi) _)))
    (fun x i hi => (hsS _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE x i hi) _)))
    hB
  have hRunO : ComputableInO ovScanRun encBits encOVScanState
      (fun x => (x.length + 1) * (Y x) ^ (dS + 1))
      (fun x => (Y x) ^ (dS + 1)) := by
    set C := cRun * (cS * 1409 ^ dS + cS' * 1409 ^ dS + 1500) + 704
    refine ComputableInO.of_bounds hRun C (fun x => ?_) (fun x => ?_) (fun x => ?_)
    · have hY := hY_pos x
      have hpow1 : (1409 * Y x) ^ dS = 1409 ^ dS * (Y x) ^ dS := Nat.mul_pow _ _ _
      have hpow2 : (Y x) ^ dS ≤ (Y x) ^ (dS + 1) := Nat.pow_le_pow_right hY (Nat.le_succ _)
      have hY1 : Y x ≤ (Y x) ^ (dS + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (Y x)
      have h1 : 1 ≤ (Y x) ^ (dS + 1) := Nat.one_le_pow _ _ hY
      rw [hpow1]
      have hmulA : cS * (1409 ^ dS * (Y x) ^ dS) ≤ cS * 1409 ^ dS * (Y x) ^ (dS + 1) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpow2
      have hR : cS * (1409 ^ dS * (Y x) ^ dS) + 703 * Y x + 1 ≤
          (cS * 1409 ^ dS + 1500) * (Y x) ^ (dS + 1) := by
        rw [Nat.add_mul]; omega
      have hL : x.length * (cS * (1409 ^ dS * (Y x) ^ dS) + 703 * Y x + 1) + 703 * Y x + 1 ≤
          (cS * 1409 ^ dS + 1500) * ((x.length + 1) * (Y x) ^ (dS + 1) + 1) := by
        have hL1 : x.length * (cS * (1409 ^ dS * (Y x) ^ dS) + 703 * Y x + 1) ≤
            (cS * 1409 ^ dS + 1500) * (x.length * (Y x) ^ (dS + 1)) := by
          calc _ ≤ x.length * ((cS * 1409 ^ dS + 1500) * (Y x) ^ (dS + 1)) :=
                Nat.mul_le_mul_left _ hR
            _ = (cS * 1409 ^ dS + 1500) * (x.length * (Y x) ^ (dS + 1)) := by ring
        have h704 : 703 * Y x + 1 ≤ 704 * (Y x) ^ (dS + 1) := by
          calc 703 * Y x + 1 ≤ 703 * (Y x) ^ (dS + 1) + 1 * (Y x) ^ (dS + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hY1) (by simpa using h1)
            _ = 704 * (Y x) ^ (dS + 1) := by rw [← Nat.add_mul]
        have hL2 : 703 * Y x + 1 ≤ (cS * 1409 ^ dS + 1500) * (Y x) ^ (dS + 1) :=
          h704.trans (Nat.mul_le_mul_right _
            ((Nat.le_of_ble_eq_true rfl : 704 ≤ 1500).trans (Nat.le_add_left _ _)))
        rw [Nat.add_assoc]
        calc _ ≤ (cS * 1409 ^ dS + 1500) * (x.length * (Y x) ^ (dS + 1)) +
              (cS * 1409 ^ dS + 1500) * (Y x) ^ (dS + 1) := Nat.add_le_add hL1 hL2
          _ = (cS * 1409 ^ dS + 1500) * ((x.length + 1) * (Y x) ^ (dS + 1)) := by
              rw [← Nat.mul_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]
          _ ≤ (cS * 1409 ^ dS + 1500) * ((x.length + 1) * (Y x) ^ (dS + 1) + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
      calc cRun * (x.length * (cS * (1409 ^ dS * (Y x) ^ dS) + 703 * Y x + 1) + 703 * Y x + 1)
          ≤ cRun * ((cS * 1409 ^ dS + 1500) * ((x.length + 1) * (Y x) ^ (dS + 1) + 1)) :=
            Nat.mul_le_mul_left _ hL
        _ ≤ C * ((x.length + 1) * (Y x) ^ (dS + 1) + 1) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _
              ((Nat.mul_le_mul_left cRun
                (Nat.add_le_add_right (Nat.le_add_right _ _) 1500)).trans (Nat.le_add_right _ _))
    · have hY := hY_pos x
      have hpow1 : (1409 * Y x) ^ dS = 1409 ^ dS * (Y x) ^ dS := Nat.mul_pow _ _ _
      have hpow2 : (Y x) ^ dS ≤ (Y x) ^ (dS + 1) := Nat.pow_le_pow_right hY (Nat.le_succ _)
      have hY1 : Y x ≤ (Y x) ^ (dS + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (Y x)
      have h1 : 1 ≤ (Y x) ^ (dS + 1) := Nat.one_le_pow _ _ hY
      rw [hpow1]
      have hmulA : cS' * (1409 ^ dS * (Y x) ^ dS) ≤ cS' * 1409 ^ dS * (Y x) ^ (dS + 1) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpow2
      have hQ : cS' * (1409 ^ dS * (Y x) ^ dS) + 703 * Y x + 1 ≤
          (cS' * 1409 ^ dS + 1500) * ((Y x) ^ (dS + 1) + 1) := by
        have hQ1 : cS' * (1409 ^ dS * (Y x) ^ dS) + 703 * Y x + 1 ≤
            (cS' * 1409 ^ dS + 1500) * (Y x) ^ (dS + 1) := by
          rw [Nat.add_mul]; omega
        exact hQ1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      calc cRun * (cS' * (1409 ^ dS * (Y x) ^ dS) + 703 * Y x + 1)
          ≤ cRun * ((cS' * 1409 ^ dS + 1500) * ((Y x) ^ (dS + 1) + 1)) :=
            Nat.mul_le_mul_left _ hQ
        _ ≤ C * ((Y x) ^ (dS + 1) + 1) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _
              ((Nat.mul_le_mul_left cRun
                (Nat.add_le_add_right (Nat.le_add_left _ _) 1500)).trans (Nat.le_add_right _ _))
    · have h := hB x x.length le_rfl
      simp only [List.take_length] at h
      have hY1 : Y x ≤ (Y x) ^ (dS + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (Y x)
      have h703 : 703 * Y x ≤ C * ((Y x) ^ (dS + 1) + 1) := by
        calc 703 * Y x ≤ 704 * (Y x) ^ (dS + 1) := by omega
          _ ≤ C * ((Y x) ^ (dS + 1) + 1) :=
              Nat.mul_le_mul (by simp only [C]; omega) (Nat.le_succ _)
      exact h.trans h703
  obtain ⟨dP, _, hP_deg⟩ := computableInPolyTime_ovParamsOfScan.exists_degree
  obtain ⟨tP, sP, ⟨cP, htP⟩, ⟨cP', hsP⟩, hP_tm⟩ := Internal.NormalForm.degree hP_deg
  have hPO : ComputableInO ovParamsOfScan encOVScanState encOVParams
      (fun st => ((encOVScanState st).length + 1) ^ dP)
      (fun st => ((encOVScanState st).length + 1) ^ dP) := by
    have hP_ts : ComputableInTimeAndSpace ovParamsOfScan encOVScanState encOVParams tP sP :=
      ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hP_tm
    refine ComputableInO.of_bounds hP_ts (cP + cP' + 1)
      (fun st => (htP st).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _)))
      (fun st => (hsP st).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _)))
      (fun st => (ComputableTidilyInTimeAndSpace.length_le hP_tm st).trans
        ((htP st).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))))
  have hComp := hPO.comp hRunO
  have hPbound (x : List Bool) :
      ((encOVScanState (ovScanRun x)).length + 1) ^ dP ≤ 704 ^ dP * (Y x) ^ (dS + 1 + dP) := by
    have hY := hY_pos x
    have hst : (encOVScanState (ovScanRun x)).length + 1 ≤ 704 * Y x := by
      have h : (encOVScanState (ovScanRun x)).length ≤ 703 * Y x := by
        simpa only [ovScanRun_eq_foldl, List.take_length] using hB x x.length le_rfl
      omega
    calc _ ≤ (704 * Y x) ^ dP := Nat.pow_le_pow_left hst _
      _ = 704 ^ dP * (Y x) ^ dP := Nat.mul_pow _ _ _
      _ ≤ 704 ^ dP * (Y x) ^ (dS + 1 + dP) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY (Nat.le_add_left _ _))
  refine ⟨(dS + 1) + dP, hComp.mono (704 ^ dP + 2) (fun x => ?_) (fun x => ?_)⟩
  · set P := (x.length + 1) * (Y x) ^ (dS + 1 + dP)
    have hmul : (Y x) ^ (dS + 1 + dP) ≤ P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hA : (x.length + 1) * (Y x) ^ (dS + 1) ≤ P :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hY_pos x) (Nat.le_add_right _ _))
    have hB' : ((encOVScanState (ovScanRun x)).length + 1) ^ dP ≤ 704 ^ dP * P :=
      (hPbound x).trans (Nat.mul_le_mul_left _ hmul)
    change (x.length + 1) * (Y x) ^ (dS + 1) + ((encOVScanState (ovScanRun x)).length + 1) ^ dP ≤
      (704 ^ dP + 2) * (P + 1)
    conv_rhs => rw [Nat.mul_add, Nat.add_mul]
    omega
  · set P := (Y x) ^ (dS + 1 + dP)
    have hA : (Y x) ^ (dS + 1) ≤ P := Nat.pow_le_pow_right (hY_pos x) (Nat.le_add_right _ _)
    have hB' : ((encOVScanState (ovScanRun x)).length + 1) ^ dP ≤ 704 ^ dP * P := hPbound x
    change (Y x) ^ (dS + 1) + ((encOVScanState (ovScanRun x)).length + 1) ^ dP ≤
      (704 ^ dP + 2) * (P + 1)
    conv_rhs => rw [Nat.mul_add, Nat.add_mul]
    omega

/-! ### Polynomial-time certificates for Pass-2 emitters -/

section PolyEmitters

open ComputableInPolyTime

private abbrev encOVTrans : ((ℕ × OVAlpha) × ℕ) ↪ List Bool :=
  encPair (encPair encNat encOVAlpha) encNat

private theorem poly_ovBit : ComputableInPolyTime ovBit encBool encOVAlpha :=
  of_finite _

private theorem poly_ovStride_nat {α : Type} {encIn : α ↪ List Bool} {d k : α → ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => ovStride (d x) (k x)) encIn encNat := by
  simp_rw [ovStride_eq_add]
  have h2k : ComputableInPolyTime (fun x => 2 * k x) encIn encUnary :=
    unary_mul.comp ((const 2).prod hk)
  have hsum : ComputableInPolyTime (fun x => 2 * k x + d x + 16) encIn encUnary :=
    unary_add' (unary_add' h2k hd) (const 16)
  exact unary_to_binary.comp hsum

private theorem poly_code2 {α : Type} {encIn : α ↪ List Bool} (tag : ℕ)
    {d k : α → ℕ} {a b : α → ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => tag + 22 * (a x * ovStride (d x) (k x) + b x)) encIn encNat :=
  binary_add' (const tag)
    (binary_mul' (const 22) (binary_add' (binary_mul' ha (poly_ovStride_nat hd hk)) hb))

private theorem poly_code1 {α : Type} {encIn : α ↪ List Bool} (tag : ℕ) {a : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => tag + 22 * a x) encIn encNat :=
  binary_add' (const tag) (binary_mul' (const 22) ha)

private theorem poly_tailAIsHash {α : Type} {encIn : α ↪ List Bool} {k t : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => tailAIsHash (k x) (t x)) encIn encBool := by
  have heq : (fun x => tailAIsHash (k x) (t x)) =
      (fun x => decide (t x < 3) || (decide (3 + k x ≤ t x) && decide (t x < 7 + k x)) ||
        decide (7 + 2 * k x ≤ t x)) := by
    funext x; rw [tailAIsHash_eq_decide]; cases h1 : decide (t x < 3) <;>
      cases h2 : decide (3 + k x ≤ t x) <;> cases h3 : decide (t x < 7 + k x) <;>
      cases h4 : decide (7 + 2 * k x ≤ t x) <;> simp_all
  rw [heq]
  have h1 : ComputableInPolyTime (fun x => decide (t x < 3)) encIn encBool :=
    unary_lt' ht (const 3)
  have h2 : ComputableInPolyTime (fun x => decide (3 + k x ≤ t x)) encIn encBool :=
    unary_le' (unary_add' (const 3) hk) ht
  have h3 : ComputableInPolyTime (fun x => decide (t x < 7 + k x)) encIn encBool :=
    unary_lt' ht (unary_add' (const 7) hk)
  have h4 : ComputableInPolyTime (fun x => decide (7 + 2 * k x ≤ t x)) encIn encBool :=
    unary_le' (unary_add' (const 7) (unary_mul.comp ((const 2).prod hk))) ht
  exact bool_or.comp ((bool_or.comp (h1.prod (bool_and.comp (h2.prod h3)))).prod h4)

private theorem poly_midBIsHash {α : Type} {encIn : α ↪ List Bool} {k t : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => midBIsHash (k x) (t x)) encIn encBool := by
  have heq : (fun x => midBIsHash (k x) (t x)) =
      (fun x => (decide (k x ≤ t x) && decide (t x < k x + 2)) ||
        decide (2 * k x + 2 ≤ t x)) := by
    funext x; rw [midBIsHash_eq_decide]; cases h1 : decide (k x ≤ t x) <;>
      cases h2 : decide (t x < k x + 2) <;> cases h3 : decide (2 * k x + 2 ≤ t x) <;> simp_all
  rw [heq]
  have h1 : ComputableInPolyTime (fun x => decide (k x ≤ t x)) encIn encBool := unary_le' hk ht
  have h2 : ComputableInPolyTime (fun x => decide (t x < k x + 2)) encIn encBool :=
    unary_lt' ht (unary_add' hk (const 2))
  have h3 : ComputableInPolyTime (fun x => decide (2 * k x + 2 ≤ t x)) encIn encBool :=
    unary_le' (unary_add' (unary_mul.comp ((const 2).prod hk)) (const 2)) ht
  exact bool_or.comp ((bool_and.comp (h1.prod h2)).prod h3)

private theorem poly_ovTrieNodeTrans {α : Type} {encIn : α ↪ List Bool}
    (isFwd : Bool) (tagInt tagLeaf : ℕ)
    {n d k len val : α → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hval : ComputableInPolyTime val encIn encNat) :
    ComputableInPolyTime (fun x => ovTrieNodeTrans isFwd tagInt tagLeaf (n x) (d x) (k x)
      (len x) (val x)) encIn (encList encOVTrans) := by
  have hsrc : ComputableInPolyTime
      (fun x => tagInt + 22 * (val x * ovStride (d x) (k x) + len x)) encIn encNat :=
    poly_code2 tagInt hd hk hval (unary_to_binary.comp hlen)
  have hlen1 : ComputableInPolyTime (fun x => len x + 1) encIn encUnary :=
    unary_add' hlen (const 1)
  have hlt : ComputableInPolyTime (fun x => decide (len x + 1 < k x)) encIn encBool :=
    unary_lt' hlen1 hk
  have hpow : ComputableInPolyTime (fun x => 2 ^ (k x - (len x + 1))) encIn encNat :=
    binary_two_pow.comp (unary_sub.comp (hk.prod hlen1))
  have hbranch : ∀ (c : OVAlpha) (v' : α → ℕ),
      ComputableInPolyTime v' encIn encNat →
      ComputableInPolyTime (fun x =>
        if len x + 1 < k x then
          if v' x * 2 ^ (k x - (len x + 1)) < n x then
            [((tagInt + 22 * (val x * ovStride (d x) (k x) + len x), c),
              tagInt + 22 * (v' x * ovStride (d x) (k x) + (len x + 1)))]
          else []
        else if v' x < n x then
          [((tagInt + 22 * (val x * ovStride (d x) (k x) + len x), c),
            if isFwd then tagLeaf + 22 * (v' x * ovStride (d x) (k x))
            else tagLeaf + 22 * v' x)]
        else []) encIn (encList encOVTrans) := fun c v' hv' => by
    have hdstInt : ComputableInPolyTime
        (fun x => tagInt + 22 * (v' x * ovStride (d x) (k x) + (len x + 1))) encIn encNat :=
      poly_code2 tagInt hd hk hv' (unary_to_binary.comp hlen1)
    have hdstLeaf : ComputableInPolyTime
        (fun x => if isFwd then tagLeaf + 22 * (v' x * ovStride (d x) (k x))
                  else tagLeaf + 22 * v' x) encIn encNat := by
      cases isFwd
      · simpa using poly_code1 tagLeaf hv'
      · simpa using binary_add' (const tagLeaf)
          (binary_mul' (const 22) (binary_mul' hv' (poly_ovStride_nat hd hk)))
    have hcond1 : ComputableInPolyTime
        (fun x => decide (v' x * 2 ^ (k x - (len x + 1)) < n x)) encIn encBool :=
      binary_lt' (binary_mul' hv' hpow) hn
    have hcond2 : ComputableInPolyTime (fun x => decide (v' x < n x)) encIn encBool :=
      binary_lt' hv' hn
    have h1 : ComputableInPolyTime
        (fun x => [((tagInt + 22 * (val x * ovStride (d x) (k x) + len x), c),
          tagInt + 22 * (v' x * ovStride (d x) (k x) + (len x + 1)))])
        encIn (encList encOVTrans) :=
      ((hsrc.prod (const (encOut := encOVAlpha) c)).prod hdstInt).cons' (const [])
    have h2 : ComputableInPolyTime
        (fun x => [((tagInt + 22 * (val x * ovStride (d x) (k x) + len x), c),
          if isFwd then tagLeaf + 22 * (v' x * ovStride (d x) (k x)) else tagLeaf + 22 * v' x)])
        encIn (encList encOVTrans) :=
      ((hsrc.prod (const (encOut := encOVAlpha) c)).prod hdstLeaf).cons' (const [])
    simpa only [decide_eq_true_eq] using
      ite' hlt (ite' hcond1 h1 (const [])) (ite' hcond2 h2 (const []))
  have hb0 := hbranch .zero (fun x => 2 * val x) (binary_mul' (const 2) hval)
  have hb1 := hbranch .one (fun x => 2 * val x + 1)
    (binary_add' (binary_mul' (const 2) hval) (const 1))
  exact listAppend' hb0 hb1

private theorem poly_ovRevNodeTrans {α : Type} {encIn : α ↪ List Bool}
    (tag zeroDst : ℕ) {d k h idx : α → ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hh : ComputableInPolyTime h encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => ovRevNodeTrans tag zeroDst (d x) (k x) (h x) (idx x))
      encIn (encList encOVTrans) := by
  have hsrc : ComputableInPolyTime
      (fun x => tag + 22 * (idx x * ovStride (d x) (k x) + h x)) encIn encNat :=
    poly_code2 tag hd hk hidx (unary_to_binary.comp hh)
  have hcond : ComputableInPolyTime (fun x => h x == 0) encIn encBool :=
    unary_beq hh (const 0)
  have hzero : ComputableInPolyTime
      (fun x => [((tag + 22 * (idx x * ovStride (d x) (k x) + h x), OVAlpha.hash), zeroDst)])
      encIn (encList encOVTrans) :=
    ((hsrc.prod (const OVAlpha.hash)).prod (const zeroDst)).cons' (const [])
  have hh' : ComputableInPolyTime (fun x => h x - 1) encIn encUnary :=
    unary_sub.comp (hh.prod (const 1))
  have hpow : ComputableInPolyTime (fun x => 2 ^ (h x - 1)) encIn encNat :=
    binary_two_pow.comp hh'
  have hmod : ComputableInPolyTime (fun x => idx x % 2 ^ (h x - 1)) encIn encNat :=
    binary_mod' hidx hpow
  have hdst : ComputableInPolyTime
      (fun x => tag + 22 * ((idx x % 2 ^ (h x - 1)) * ovStride (d x) (k x) + (h x - 1)))
      encIn encNat :=
    poly_code2 tag hd hk hmod (unary_to_binary.comp hh')
  have hlet : ComputableInPolyTime (fun x => ovBit ((idx x).testBit (h x - 1)))
      encIn encOVAlpha :=
    poly_ovBit.comp (binary_testBit hidx hh')
  have hsucc : ComputableInPolyTime
      (fun x => [((tag + 22 * (idx x * ovStride (d x) (k x) + h x),
        ovBit ((idx x).testBit (h x - 1))),
        tag + 22 * ((idx x % 2 ^ (h x - 1)) * ovStride (d x) (k x) + (h x - 1)))])
      encIn (encList encOVTrans) :=
    ((hsrc.prod hlet).prod hdst).cons' (const [])
  exact ite' hcond hzero hsucc

private theorem poly_ovParseEmit {β : Type} {enc : β ↪ List Bool}
    {f : OVParams → Bool → ℕ → ℕ → Bool → List β}
    {g : OVParams → Bool → ℕ → ℕ → List β}
    (hf : ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        f p.1.1 p.1.2.1.1.1.1 p.1.2.2 p.1.2.1.2 p.2)
      (encPair encOVEmitState encBool) (encList enc))
    (hg : ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        g p.1.1 p.1.2.1.1.1.1 p.1.2.2 p.1.2.1.2)
      (encPair encOVEmitState encBool) (encList enc)) :
    ComputableInPolyTime (ovParseEmit f g) (encPair encOVEmitState encBool) (encList enc) := by
  have hnil : ComputableInPolyTime (fun _ : (OVParams × OV.ParseState) × Bool => ([] : List β))
      (encPair encOVEmitState encBool) (encList enc) := const []
  have hc1 : ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool => !p.1.2.1.1.1.1 && !p.1.2.1.1.1.2)
      (encPair encOVEmitState encBool) encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool => p.1.2.1.1.2)
      (encPair encOVEmitState encBool) encBool := by fun_prop
  have hc3 : ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool => p.2)
      (encPair encOVEmitState encBool) encBool := by fun_prop
  exact ite' hc1 hnil (ite' hc2 hf (ite' hc3 hnil hg))

private abbrev encEmitIn : ((OVParams × OV.ParseState) × Bool) ↪ List Bool :=
  encPair encOVEmitState encBool

private theorem poly_emit_n1 :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool => p.1.1.1.1.1)
      encEmitIn encNat := by fun_prop

private theorem poly_emit_n2 :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool => p.1.1.1.1.2)
      encEmitIn encNat := by fun_prop

private theorem poly_emit_d :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool => p.1.1.1.2)
      encEmitIn encUnary := by fun_prop

private theorem poly_emit_k :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool => p.1.1.2)
      encEmitIn encUnary := by fun_prop

private theorem poly_emit_idx :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool => p.1.2.2)
      encEmitIn encNat := by fun_prop

private theorem poly_emit_r :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool => p.1.2.1.2)
      encEmitIn encNat := by fun_prop

private theorem poly_emit_j :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool => p.1.2.2 - p.1.1.1.1.1)
      encEmitIn encNat :=
  binary_sub' poly_emit_idx poly_emit_n1

private theorem poly_emit_guard :
    ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        decide (0 < p.1.1.1.1.1) && decide (0 < p.1.1.1.1.2))
      encEmitIn encBool :=
  bool_and.comp ((binary_lt' (const 0) poly_emit_n1).prod (binary_lt' (const 0) poly_emit_n2))

private theorem poly_emit_side :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool => !p.1.2.1.1.1.1)
      encEmitIn encBool := by fun_prop

private theorem poly_ovStateBit :
    ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        ovStateBit p.1.1 p.1.2.1.1.1.1 p.1.2.2 p.1.2.1.2 p.2)
      encEmitIn (encList encNat) := by
  have hA := (poly_code2 10 poly_emit_d poly_emit_k poly_emit_idx poly_emit_r).cons' (const [])
  have hB := (poly_code2 15 poly_emit_d poly_emit_k poly_emit_j poly_emit_r).cons' (const [])
  exact ite' poly_emit_guard (ite' poly_emit_side hA hB) (const [])

private theorem poly_ovStateEnd :
    ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        ovStateEnd p.1.1 p.1.2.1.1.1.1 p.1.2.2 p.1.2.1.2)
      encEmitIn (encList encNat) := by
  have hpad : ∀ (tag : ℕ) (idxF : ((OVParams × OV.ParseState) × Bool) → ℕ),
      ComputableInPolyTime idxF encEmitIn encNat →
      ComputableInPolyTime (fun p =>
        ((List.range p.1.1.1.2).filter (fun r' => decide (p.1.2.1.2 ≤ r'))).map
          (fun r' => tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + r')))
        encEmitIn (encList encNat) := fun tag idxF hidxF => by
    have hfilt := filterWithInput (test := fun p r' => decide (p.1.2.1.2 ≤ r'))
      (range.comp poly_emit_d)
      (by
        simpa only [Function.comp_def] using
          binary_le' (poly_emit_r.comp (fst encEmitIn encUnary))
            (unary_to_binary.comp (snd encEmitIn encUnary)))
    exact mapWithInput (f := fun p r' => tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + r'))
      hfilt (by
        simpa only [Function.comp_def] using
          poly_code2 tag (poly_emit_d.comp (fst encEmitIn encUnary))
            (poly_emit_k.comp (fst encEmitIn encUnary))
            (hidxF.comp (fst encEmitIn encUnary)) (unary_to_binary.comp (snd encEmitIn encUnary)))
  have htries : ∀ (t1 t2 : ℕ) (idxF : ((OVParams × OV.ParseState) × Bool) → ℕ),
      ComputableInPolyTime idxF encEmitIn encNat →
      ComputableInPolyTime (fun p =>
        ((List.range p.1.1.2).filter (fun len => idxF p % 2 ^ (p.1.1.2 - len) == 0)).flatMap
          (fun len =>
            [t1 + 22 * (idxF p / 2 ^ (p.1.1.2 - len) * ovStride p.1.1.1.2 p.1.1.2 + len),
             t2 + 22 * (idxF p / 2 ^ (p.1.1.2 - len) * ovStride p.1.1.1.2 p.1.1.2 + len)]))
        encEmitIn (encList encNat) := fun t1 t2 idxF hidxF => by
    have hpow : ComputableInPolyTime
        (fun q : ((OVParams × OV.ParseState) × Bool) × ℕ => 2 ^ (q.1.1.1.2 - q.2))
        (encPair encEmitIn encUnary) encNat :=
      binary_two_pow.comp (unary_sub.comp
        ((poly_emit_k.comp (fst encEmitIn encUnary)).prod (snd encEmitIn encUnary)))
    have hfilt := filterWithInput (test := fun p len => idxF p % 2 ^ (p.1.1.2 - len) == 0)
      (range.comp poly_emit_k)
      (by simpa only [Function.comp_def] using
        beq (binary_mod' (hidxF.comp (fst encEmitIn encUnary)) hpow) (const 0))
    have hdiv := binary_div' (hidxF.comp (fst encEmitIn encUnary)) hpow
    have hlenB := unary_to_binary.comp (snd encEmitIn encUnary)
    have hc1 := poly_code2 t1 (poly_emit_d.comp (fst encEmitIn encUnary))
      (poly_emit_k.comp (fst encEmitIn encUnary)) hdiv hlenB
    have hc2 := poly_code2 t2 (poly_emit_d.comp (fst encEmitIn encUnary))
      (poly_emit_k.comp (fst encEmitIn encUnary)) hdiv hlenB
    exact flatMapWithInput (f := fun p len =>
        [t1 + 22 * (idxF p / 2 ^ (p.1.1.2 - len) * ovStride p.1.1.1.2 p.1.1.2 + len),
         t2 + 22 * (idxF p / 2 ^ (p.1.1.2 - len) * ovStride p.1.1.1.2 p.1.1.2 + len)])
      hfilt (by simpa only [Function.comp_def] using hc1.cons' (hc2.cons' (const [])))
  have hrevs : ∀ (tag : ℕ) (idxF : ((OVParams × OV.ParseState) × Bool) → ℕ),
      ComputableInPolyTime idxF encEmitIn encNat →
      ComputableInPolyTime (fun p =>
        ((List.range (p.1.1.2 + 1)).filter (fun h => decide (idxF p < 2 ^ h))).map
          (fun h => tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + h)))
        encEmitIn (encList encNat) := fun tag idxF hidxF => by
    have hfilt := filterWithInput (test := fun p h => decide (idxF p < 2 ^ h))
      (range.comp (unary_add' poly_emit_k (const 1)))
      (by
        simpa only [Function.comp_def] using
          binary_lt' (hidxF.comp (fst encEmitIn encUnary))
            (binary_two_pow.comp (snd encEmitIn encUnary)))
    exact mapWithInput (f := fun p h => tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + h))
      hfilt (by
        simpa only [Function.comp_def] using
          poly_code2 tag (poly_emit_d.comp (fst encEmitIn encUnary))
            (poly_emit_k.comp (fst encEmitIn encUnary))
            (hidxF.comp (fst encEmitIn encUnary)) (unary_to_binary.comp (snd encEmitIn encUnary)))
  have hA_fixed : ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      [10 + 22 * (p.1.2.2 * ovStride p.1.1.1.2 p.1.1.2 + p.1.1.1.2),
       2 + 22 * p.1.2.2, 3 + 22 * p.1.2.2, 4 + 22 * p.1.2.2, 5 + 22 * p.1.2.2])
      encEmitIn (encList encNat) :=
    (poly_code2 10 poly_emit_d poly_emit_k poly_emit_idx (unary_to_binary.comp poly_emit_d)).cons'
      ((poly_code1 2 poly_emit_idx).cons' ((poly_code1 3 poly_emit_idx).cons'
        ((poly_code1 4 poly_emit_idx).cons' ((poly_code1 5 poly_emit_idx).cons' (const [])))))
  have hA_tail := mapWithInput
    (f := fun p t => 14 + 22 * (p.1.2.2 * ovStride p.1.1.1.2 p.1.1.2 + t))
    (range.comp (unary_add' (unary_mul.comp ((const 2).prod poly_emit_k)) (const 12)))
    (by
      simpa only [Function.comp_def] using
        poly_code2 14 (poly_emit_d.comp (fst encEmitIn encUnary))
          (poly_emit_k.comp (fst encEmitIn encUnary))
          (poly_emit_idx.comp (fst encEmitIn encUnary))
          (unary_to_binary.comp (snd encEmitIn encUnary)))
  have hA := listAppend' (listAppend' (listAppend'
    (listAppend' (hpad 10 _ poly_emit_idx) hA_fixed) hA_tail) (htries 1 13 _ poly_emit_idx))
    (hrevs 11 _ poly_emit_idx)
  have hB_fixed : ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      [15 + 22 * ((p.1.2.2 - p.1.1.1.1.1) * ovStride p.1.1.1.2 p.1.1.2 + p.1.1.1.2),
       7 + 22 * (p.1.2.2 - p.1.1.1.1.1), 8 + 22 * (p.1.2.2 - p.1.1.1.1.1),
       9 + 22 * (p.1.2.2 - p.1.1.1.1.1)])
      encEmitIn (encList encNat) :=
    (poly_code2 15 poly_emit_d poly_emit_k poly_emit_j (unary_to_binary.comp poly_emit_d)).cons'
      ((poly_code1 7 poly_emit_j).cons' ((poly_code1 8 poly_emit_j).cons'
        ((poly_code1 9 poly_emit_j).cons' (const []))))
  have hB_mid := mapWithInput
    (f := fun p t => 16 + 22 * ((p.1.2.2 - p.1.1.1.1.1) * ovStride p.1.1.1.2 p.1.1.2 + t))
    (range.comp (unary_add' (unary_mul.comp ((const 2).prod poly_emit_k)) (const 5)))
    (by
      simpa only [Function.comp_def] using
        poly_code2 16 (poly_emit_d.comp (fst encEmitIn encUnary))
          (poly_emit_k.comp (fst encEmitIn encUnary))
          (poly_emit_j.comp (fst encEmitIn encUnary))
          (unary_to_binary.comp (snd encEmitIn encUnary)))
  have hB_sep := mapWithInput
    (f := fun (p : (OVParams × OV.ParseState) × Bool) t =>
      20 + 22 * ((p.1.2.2 - p.1.1.1.1.1) * ovStride p.1.1.1.2 p.1.1.2 + t))
    (range.comp (const (encIn := encEmitIn) 5))
    (by
      simpa only [Function.comp_def] using
        poly_code2 20 (poly_emit_d.comp (fst encEmitIn encUnary))
          (poly_emit_k.comp (fst encEmitIn encUnary))
          (poly_emit_j.comp (fst encEmitIn encUnary))
          (unary_to_binary.comp (snd encEmitIn encUnary)))
  have hB := listAppend' (listAppend' (listAppend' (listAppend'
    (listAppend' (hpad 15 _ poly_emit_j) hB_fixed) hB_mid) hB_sep) (htries 6 19 _ poly_emit_j))
    (hrevs 17 _ poly_emit_j)
  exact ite' poly_emit_guard (ite' poly_emit_side hA hB) (const [])

private theorem poly_ovStateFin :
    ComputableInPolyTime ovStateFin encOVParams (encList encNat) := by
  have hn1 : ComputableInPolyTime (fun p : OVParams => p.1.1.1) encOVParams encNat := by fun_prop
  have hn2 : ComputableInPolyTime (fun p : OVParams => p.1.1.2) encOVParams encNat := by fun_prop
  have hguard := bool_and.comp ((binary_lt' (const 0) hn1).prod (binary_lt' (const 0) hn2))
  exact ite' hguard (const _) (const _)

private theorem poly_ovAcceptsOfParams :
    ComputableInPolyTime ovAcceptsOfParams encOVParams (encList encNat) := by
  have hn1 : ComputableInPolyTime (fun p : OVParams => p.1.1.1) encOVParams encNat := by fun_prop
  have hn2 : ComputableInPolyTime (fun p : OVParams => p.1.1.2) encOVParams encNat := by fun_prop
  have hguard := bool_and.comp ((binary_lt' (const 0) hn1).prod (binary_lt' (const 0) hn2))
  exact ite' hguard (const _) (const _)

private theorem poly_ovTransBit :
    ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        ovTransBit p.1.1 p.1.2.1.1.1.1 p.1.2.2 p.1.2.1.2 p.2)
      encEmitIn (encList encOVTrans) := by
  have hr1 := binary_add' poly_emit_r (const 1)
  have hnb : ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool => !p.2) encEmitIn encBool := by fun_prop
  have hsrcA := poly_code2 10 poly_emit_d poly_emit_k poly_emit_idx poly_emit_r
  have hdstA := poly_code2 10 poly_emit_d poly_emit_k poly_emit_idx hr1
  have hA := ((hsrcA.prod (const (encOut := encOVAlpha) OVAlpha.zero)).prod hdstA).cons'
    (ite' hnb
      (((hsrcA.prod (const (encOut := encOVAlpha) OVAlpha.one)).prod hdstA).cons' (const []))
      (const []))
  have hsrcB := poly_code2 15 poly_emit_d poly_emit_k poly_emit_j poly_emit_r
  have hdstB := poly_code2 15 poly_emit_d poly_emit_k poly_emit_j hr1
  have hB := ((hsrcB.prod (const (encOut := encOVAlpha) OVAlpha.one)).prod hdstB).cons'
    (ite' hnb
      (((hsrcB.prod (const (encOut := encOVAlpha) OVAlpha.zero)).prod hdstB).cons' (const []))
      (const []))
  exact ite' poly_emit_guard (ite' poly_emit_side hA hB) (const [])

private theorem poly_ovTransEnd_pad (tag : ℕ) (c₁ c₂ : OVAlpha)
    (idxF : ((OVParams × OV.ParseState) × Bool) → ℕ)
    (hidxF : ComputableInPolyTime idxF encEmitIn encNat) :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      ((List.range p.1.1.1.2).filter (fun r' => decide (p.1.2.1.2 ≤ r'))).flatMap (fun r' =>
        let src := tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + r')
        let dst := tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + (r' + 1))
        [((src, c₁), dst), ((src, c₂), dst)]))
      encEmitIn (encList encOVTrans) := by
  have hfilt := filterWithInput (test := fun p r' => decide (p.1.2.1.2 ≤ r'))
    (range.comp poly_emit_d)
    (by
      simpa only [Function.comp_def] using
        binary_le' (poly_emit_r.comp (fst encEmitIn encUnary))
          (unary_to_binary.comp (snd encEmitIn encUnary)))
  have hsrc := poly_code2 tag (poly_emit_d.comp (fst encEmitIn encUnary))
    (poly_emit_k.comp (fst encEmitIn encUnary))
    (hidxF.comp (fst encEmitIn encUnary)) (unary_to_binary.comp (snd encEmitIn encUnary))
  have hdst := poly_code2 tag (poly_emit_d.comp (fst encEmitIn encUnary))
    (poly_emit_k.comp (fst encEmitIn encUnary))
    (hidxF.comp (fst encEmitIn encUnary))
    (unary_to_binary.comp (unary_add' (snd encEmitIn encUnary) (const 1)))
  exact flatMapWithInput (f := fun p r' =>
      [((tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + r'), c₁),
          tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + (r' + 1))),
       ((tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + r'), c₂),
          tag + 22 * (idxF p * ovStride p.1.1.1.2 p.1.1.2 + (r' + 1)))])
    hfilt (by
      simpa only [Function.comp_def] using
        ((hsrc.prod (const (encOut := encOVAlpha) c₁)).prod hdst).cons'
          (((hsrc.prod (const (encOut := encOVAlpha) c₂)).prod hdst).cons' (const [])))

private theorem poly_ovTransEnd_tries (ti1 tl1 ti2 tl2 : ℕ)
    (nF idxF : ((OVParams × OV.ParseState) × Bool) → ℕ)
    (hnF : ComputableInPolyTime nF encEmitIn encNat)
    (hidxF : ComputableInPolyTime idxF encEmitIn encNat) :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      ((List.range p.1.1.2).filter (fun len => idxF p % 2 ^ (p.1.1.2 - len) == 0)).flatMap
        (fun len =>
          ovTrieNodeTrans false ti1 tl1 (nF p) p.1.1.1.2 p.1.1.2 len
              (idxF p / 2 ^ (p.1.1.2 - len)) ++
            ovTrieNodeTrans true ti2 tl2 (nF p) p.1.1.1.2 p.1.1.2 len
              (idxF p / 2 ^ (p.1.1.2 - len))))
      encEmitIn (encList encOVTrans) := by
  have hpow : ComputableInPolyTime
      (fun q : ((OVParams × OV.ParseState) × Bool) × ℕ => 2 ^ (q.1.1.1.2 - q.2))
      (encPair encEmitIn encUnary) encNat :=
    binary_two_pow.comp (unary_sub.comp
      ((poly_emit_k.comp (fst encEmitIn encUnary)).prod (snd encEmitIn encUnary)))
  have hfilt := filterWithInput (test := fun p len => idxF p % 2 ^ (p.1.1.2 - len) == 0)
    (range.comp poly_emit_k)
    (by simpa only [Function.comp_def] using
      beq (binary_mod' (hidxF.comp (fst encEmitIn encUnary)) hpow) (const 0))
  have hdiv := binary_div' (hidxF.comp (fst encEmitIn encUnary)) hpow
  have ht1 := poly_ovTrieNodeTrans false ti1 tl1 (hnF.comp (fst encEmitIn encUnary))
    (poly_emit_d.comp (fst encEmitIn encUnary)) (poly_emit_k.comp (fst encEmitIn encUnary))
    (snd encEmitIn encUnary) hdiv
  have ht2 := poly_ovTrieNodeTrans true ti2 tl2 (hnF.comp (fst encEmitIn encUnary))
    (poly_emit_d.comp (fst encEmitIn encUnary)) (poly_emit_k.comp (fst encEmitIn encUnary))
    (snd encEmitIn encUnary) hdiv
  exact flatMapWithInput (f := fun p len =>
      ovTrieNodeTrans false ti1 tl1 (nF p) p.1.1.1.2 p.1.1.2 len (idxF p / 2 ^ (p.1.1.2 - len)) ++
        ovTrieNodeTrans true ti2 tl2 (nF p) p.1.1.1.2 p.1.1.2 len (idxF p / 2 ^ (p.1.1.2 - len)))
    hfilt (by simpa only [Function.comp_def] using listAppend' ht1 ht2)

private theorem poly_ovTransEnd_revs (tag zeroDst : ℕ)
    (idxF : ((OVParams × OV.ParseState) × Bool) → ℕ)
    (hidxF : ComputableInPolyTime idxF encEmitIn encNat) :
    ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      ((List.range (p.1.1.2 + 1)).filter (fun h => decide (idxF p < 2 ^ h))).flatMap
        (fun h => ovRevNodeTrans tag zeroDst p.1.1.1.2 p.1.1.2 h (idxF p)))
      encEmitIn (encList encOVTrans) := by
  have hrange : ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      List.range (p.1.1.2 + 1)) encEmitIn (encList encUnary) :=
    range.comp (unary_add' poly_emit_k (const 1))
  have htest : ComputableInPolyTime (fun q : ((OVParams × OV.ParseState) × Bool) × ℕ =>
      decide (idxF q.1 < 2 ^ q.2)) (encPair encEmitIn encUnary) encBool :=
    binary_lt' (hidxF.comp (fst encEmitIn encUnary)) (binary_two_pow.comp (snd encEmitIn encUnary))
  have hfilt : ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      (List.range (p.1.1.2 + 1)).filter (fun h => decide (idxF p < 2 ^ h)))
      encEmitIn (encList encUnary) :=
    filterWithInput (test := fun p h => decide (idxF p < 2 ^ h)) hrange htest
  have hbody : ComputableInPolyTime (fun q : ((OVParams × OV.ParseState) × Bool) × ℕ =>
      ovRevNodeTrans tag zeroDst q.1.1.1.1.2 q.1.1.1.2 q.2 (idxF q.1))
      (encPair encEmitIn encUnary) (encList encOVTrans) :=
    poly_ovRevNodeTrans tag zeroDst (poly_emit_d.comp (fst encEmitIn encUnary))
      (poly_emit_k.comp (fst encEmitIn encUnary))
      (snd encEmitIn encUnary) (hidxF.comp (fst encEmitIn encUnary))
  exact @flatMapWithInput ℕ ((ℕ × OVAlpha) × ℕ) ((OVParams × OV.ParseState) × Bool)
    encUnary encOVTrans encEmitIn
    (fun p h => ovRevNodeTrans tag zeroDst p.1.1.1.2 p.1.1.2 h (idxF p))
    (fun p => (List.range (p.1.1.2 + 1)).filter (fun h => decide (idxF p < 2 ^ h)))
    hfilt hbody

private theorem poly_ovTransEndA :
    ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        let n₁ := p.1.1.1.1.1
        let d := p.1.1.1.2
        let k := p.1.1.2
        let idx := p.1.2.2
        let r := p.1.2.1.2
        let pad := ((List.range d).filter (fun r' => decide (r ≤ r'))).flatMap fun r' =>
          let src := ovCodeVecA d k idx r'
          let dst := ovCodeVecA d k idx (r' + 1)
          [((src, OVAlpha.zero), dst), ((src, OVAlpha.one), dst)]
        let fixed :=
          [((ovCodeVecA d k idx d, OVAlpha.hash), ovCodeRevA d k k idx),
           ((ovCodeEntALeaf idx, OVAlpha.zero), ovCodeEntAP idx),
           ((ovCodeEntALeaf idx, OVAlpha.one), ovCodeEntAQ idx),
           ((ovCodeEntAP idx, OVAlpha.zero), ovCodeEntAZ idx),
           ((ovCodeEntAQ idx, OVAlpha.one), ovCodeEntAZ idx),
           ((ovCodeEntAZ idx, OVAlpha.zero), ovCodeVecA d k idx 0)]
        let tail := (List.range (2 * k + 12)).flatMap fun t =>
          let src := ovCodeTailA d k idx t
          let dst := if t + 1 < 2 * k + 12 then ovCodeTailA d k idx (t + 1)
            else ovCodeVecA d k idx 0
          if tailAIsHash k t then [((src, OVAlpha.hash), dst)]
          else [((src, OVAlpha.zero), dst), ((src, OVAlpha.one), dst)]
        let tries := ((List.range k).filter (fun len => idx % 2 ^ (k - len) == 0)).flatMap
          fun len =>
            let val := idx / 2 ^ (k - len)
            ovTrieNodeTrans false 1 2 n₁ d k len val ++
              ovTrieNodeTrans true 13 14 n₁ d k len val
        let revs := ((List.range (k + 1)).filter (fun h => decide (idx < 2 ^ h))).flatMap fun h =>
          ovRevNodeTrans 11 ovCodeSepA2 d k h idx
        pad ++ fixed ++ tail ++ tries ++ revs)
      encEmitIn (encList encOVTrans) := by
  have hA_fixed : ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      [((10 + 22 * (p.1.2.2 * ovStride p.1.1.1.2 p.1.1.2 + p.1.1.1.2), OVAlpha.hash),
          11 + 22 * (p.1.2.2 * ovStride p.1.1.1.2 p.1.1.2 + p.1.1.2)),
       ((2 + 22 * p.1.2.2, OVAlpha.zero), 3 + 22 * p.1.2.2),
       ((2 + 22 * p.1.2.2, OVAlpha.one), 4 + 22 * p.1.2.2),
       ((3 + 22 * p.1.2.2, OVAlpha.zero), 5 + 22 * p.1.2.2),
       ((4 + 22 * p.1.2.2, OVAlpha.one), 5 + 22 * p.1.2.2),
       ((5 + 22 * p.1.2.2, OVAlpha.zero),
          10 + 22 * (p.1.2.2 * ovStride p.1.1.1.2 p.1.1.2 + 0))])
      encEmitIn (encList encOVTrans) := by
    have e1 := ((poly_code2 10 poly_emit_d poly_emit_k poly_emit_idx
        (unary_to_binary.comp poly_emit_d)).prod
      (const (encOut := encOVAlpha) OVAlpha.hash)).prod
      (poly_code2 11 poly_emit_d poly_emit_k poly_emit_idx (unary_to_binary.comp poly_emit_k))
    have e2 := ((poly_code1 2 poly_emit_idx).prod
      (const (encOut := encOVAlpha) OVAlpha.zero)).prod (poly_code1 3 poly_emit_idx)
    have e3 := ((poly_code1 2 poly_emit_idx).prod
      (const (encOut := encOVAlpha) OVAlpha.one)).prod (poly_code1 4 poly_emit_idx)
    have e4 := ((poly_code1 3 poly_emit_idx).prod
      (const (encOut := encOVAlpha) OVAlpha.zero)).prod (poly_code1 5 poly_emit_idx)
    have e5 := ((poly_code1 4 poly_emit_idx).prod
      (const (encOut := encOVAlpha) OVAlpha.one)).prod (poly_code1 5 poly_emit_idx)
    have e6 := ((poly_code1 5 poly_emit_idx).prod
      (const (encOut := encOVAlpha) OVAlpha.zero)).prod
      (poly_code2 10 poly_emit_d poly_emit_k poly_emit_idx (const 0))
    exact e1.cons' (e2.cons' (e3.cons' (e4.cons' (e5.cons' (e6.cons' (const []))))))
  have hA_tail := flatMapWithInput
    (f := fun p t =>
      let src := 14 + 22 * (p.1.2.2 * ovStride p.1.1.1.2 p.1.1.2 + t)
      let dst := if t + 1 < 2 * p.1.1.2 + 12 then
        14 + 22 * (p.1.2.2 * ovStride p.1.1.1.2 p.1.1.2 + (t + 1))
        else 10 + 22 * (p.1.2.2 * ovStride p.1.1.1.2 p.1.1.2 + 0)
      if tailAIsHash p.1.1.2 t then [((src, OVAlpha.hash), dst)]
      else [((src, OVAlpha.zero), dst), ((src, OVAlpha.one), dst)])
    (range.comp (unary_add' (unary_mul.comp ((const 2).prod poly_emit_k)) (const 12))) (by
      have hd' := poly_emit_d.comp (fst encEmitIn encUnary)
      have hk' := poly_emit_k.comp (fst encEmitIn encUnary)
      have hidx' := poly_emit_idx.comp (fst encEmitIn encUnary)
      have ht := snd encEmitIn encUnary
      have hsrc := poly_code2 14 hd' hk' hidx' (unary_to_binary.comp ht)
      have hlt := unary_lt' (unary_add' ht (const 1))
        (unary_add' (unary_mul.comp ((const 2).prod hk')) (const 12))
      have hdst : ComputableInPolyTime
          (fun q : ((OVParams × OV.ParseState) × Bool) × ℕ =>
            if q.2 + 1 < 2 * q.1.1.1.2 + 12 then
              14 + 22 * (q.1.1.2.2 * ovStride q.1.1.1.1.2 q.1.1.1.2 + (q.2 + 1))
            else 10 + 22 * (q.1.1.2.2 * ovStride q.1.1.1.1.2 q.1.1.1.2 + 0))
          (encPair encEmitIn encUnary) encNat := by
        simpa only [Function.comp_def, decide_eq_true_eq] using ite' hlt
          (poly_code2 14 hd' hk' hidx' (unary_to_binary.comp (unary_add' ht (const 1))))
          (poly_code2 10 hd' hk' hidx' (const 0))
      simpa only [Function.comp_def] using ite' (poly_tailAIsHash hk' ht)
        (((hsrc.prod (const (encOut := encOVAlpha) OVAlpha.hash)).prod hdst).cons' (const []))
        (((hsrc.prod (const (encOut := encOVAlpha) OVAlpha.zero)).prod hdst).cons'
          (((hsrc.prod (const (encOut := encOVAlpha) OVAlpha.one)).prod hdst).cons' (const []))))
  exact listAppend' (listAppend' (listAppend'
    (listAppend' (poly_ovTransEnd_pad 10 .zero .one _ poly_emit_idx) hA_fixed) hA_tail)
    (poly_ovTransEnd_tries 1 2 13 14 _ _ poly_emit_n1 poly_emit_idx))
    (poly_ovTransEnd_revs 11 ovCodeSepA2 _ poly_emit_idx)

private theorem poly_ovTransEndB :
    ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        let n₁ := p.1.1.1.1.1
        let n₂ := p.1.1.1.1.2
        let d := p.1.1.1.2
        let k := p.1.1.2
        let j := p.1.2.2 - n₁
        let r := p.1.2.1.2
        let pad := ((List.range d).filter (fun r' => decide (r ≤ r'))).flatMap fun r' =>
          let src := ovCodeVecB d k j r'
          let dst := ovCodeVecB d k j (r' + 1)
          [((src, OVAlpha.one), dst), ((src, OVAlpha.zero), dst)]
        let fixed :=
          [((ovCodeVecB d k j d, OVAlpha.hash), ovCodeMidB d k j 0),
           ((ovCodeEntBLeaf j, OVAlpha.zero), ovCodeEntBP j),
           ((ovCodeEntBP j, OVAlpha.one), ovCodeEntBZ j),
           ((ovCodeEntBZ j, OVAlpha.zero), ovCodeVecB d k j 0)]
        let mid := (List.range (2 * k + 5)).flatMap fun t =>
          let src := ovCodeMidB d k j t
          let dst := if t + 1 < 2 * k + 5 then ovCodeMidB d k j (t + 1) else ovCodeRevB d k k j
          if midBIsHash k t then [((src, OVAlpha.hash), dst)]
          else [((src, OVAlpha.zero), dst), ((src, OVAlpha.one), dst)]
        let sep := (List.range 5).map fun t =>
          let src := ovCodeSepB5 d k j t
          let dst := if t + 1 < 5 then ovCodeSepB5 d k j (t + 1) else ovCodeVecB d k j 0
          ((src, OVAlpha.hash), dst)
        let tries := ((List.range k).filter (fun len => j % 2 ^ (k - len) == 0)).flatMap
          fun len =>
            let val := j / 2 ^ (k - len)
            ovTrieNodeTrans false 6 7 n₂ d k len val ++
              ovTrieNodeTrans true 19 20 n₂ d k len val
        let revs := ((List.range (k + 1)).filter (fun h => decide (j < 2 ^ h))).flatMap fun h =>
          ovRevNodeTrans 17 (ovCodeSepB4 0) d k h j
        pad ++ fixed ++ mid ++ sep ++ tries ++ revs)
      encEmitIn (encList encOVTrans) := by
  have hB_fixed : ComputableInPolyTime (fun p : (OVParams × OV.ParseState) × Bool =>
      [((15 + 22 * ((p.1.2.2 - p.1.1.1.1.1) * ovStride p.1.1.1.2 p.1.1.2 + p.1.1.1.2),
          OVAlpha.hash),
          16 + 22 * ((p.1.2.2 - p.1.1.1.1.1) * ovStride p.1.1.1.2 p.1.1.2 + 0)),
       ((7 + 22 * (p.1.2.2 - p.1.1.1.1.1), OVAlpha.zero), 8 + 22 * (p.1.2.2 - p.1.1.1.1.1)),
       ((8 + 22 * (p.1.2.2 - p.1.1.1.1.1), OVAlpha.one), 9 + 22 * (p.1.2.2 - p.1.1.1.1.1)),
       ((9 + 22 * (p.1.2.2 - p.1.1.1.1.1), OVAlpha.zero),
          15 + 22 * ((p.1.2.2 - p.1.1.1.1.1) * ovStride p.1.1.1.2 p.1.1.2 + 0))])
      encEmitIn (encList encOVTrans) := by
    have e1 := ((poly_code2 15 poly_emit_d poly_emit_k poly_emit_j
        (unary_to_binary.comp poly_emit_d)).prod
      (const (encOut := encOVAlpha) OVAlpha.hash)).prod
      (poly_code2 16 poly_emit_d poly_emit_k poly_emit_j (const 0))
    have e2 := ((poly_code1 7 poly_emit_j).prod
      (const (encOut := encOVAlpha) OVAlpha.zero)).prod (poly_code1 8 poly_emit_j)
    have e3 := ((poly_code1 8 poly_emit_j).prod
      (const (encOut := encOVAlpha) OVAlpha.one)).prod (poly_code1 9 poly_emit_j)
    have e4 := ((poly_code1 9 poly_emit_j).prod
      (const (encOut := encOVAlpha) OVAlpha.zero)).prod
      (poly_code2 15 poly_emit_d poly_emit_k poly_emit_j (const 0))
    exact e1.cons' (e2.cons' (e3.cons' (e4.cons' (const []))))
  have hB_mid := flatMapWithInput
    (f := fun p t =>
      let j := p.1.2.2 - p.1.1.1.1.1
      let src := 16 + 22 * (j * ovStride p.1.1.1.2 p.1.1.2 + t)
      let dst := if t + 1 < 2 * p.1.1.2 + 5 then
        16 + 22 * (j * ovStride p.1.1.1.2 p.1.1.2 + (t + 1))
        else 17 + 22 * (j * ovStride p.1.1.1.2 p.1.1.2 + p.1.1.2)
      if midBIsHash p.1.1.2 t then [((src, OVAlpha.hash), dst)]
      else [((src, OVAlpha.zero), dst), ((src, OVAlpha.one), dst)])
    (range.comp (unary_add' (unary_mul.comp ((const 2).prod poly_emit_k)) (const 5))) (by
      have hd' := poly_emit_d.comp (fst encEmitIn encUnary)
      have hk' := poly_emit_k.comp (fst encEmitIn encUnary)
      have hj' := poly_emit_j.comp (fst encEmitIn encUnary)
      have ht := snd encEmitIn encUnary
      have hsrc := poly_code2 16 hd' hk' hj' (unary_to_binary.comp ht)
      have hlt := unary_lt' (unary_add' ht (const 1))
        (unary_add' (unary_mul.comp ((const 2).prod hk')) (const 5))
      have hdst : ComputableInPolyTime
          (fun q : ((OVParams × OV.ParseState) × Bool) × ℕ =>
            if q.2 + 1 < 2 * q.1.1.1.2 + 5 then
              16 + 22 * ((q.1.1.2.2 - q.1.1.1.1.1.1) * ovStride q.1.1.1.1.2 q.1.1.1.2 + (q.2 + 1))
            else 17 + 22 * ((q.1.1.2.2 - q.1.1.1.1.1.1) * ovStride q.1.1.1.1.2 q.1.1.1.2 +
              q.1.1.1.2))
          (encPair encEmitIn encUnary) encNat := by
        simpa only [Function.comp_def, decide_eq_true_eq] using ite' hlt
          (poly_code2 16 hd' hk' hj' (unary_to_binary.comp (unary_add' ht (const 1))))
          (poly_code2 17 hd' hk' hj' (unary_to_binary.comp hk'))
      simpa only [Function.comp_def] using ite' (poly_midBIsHash hk' ht)
        (((hsrc.prod (const (encOut := encOVAlpha) OVAlpha.hash)).prod hdst).cons' (const []))
        (((hsrc.prod (const (encOut := encOVAlpha) OVAlpha.zero)).prod hdst).cons'
          (((hsrc.prod (const (encOut := encOVAlpha) OVAlpha.one)).prod hdst).cons' (const []))))
  have hB_sep := mapWithInput
    (f := fun (p : (OVParams × OV.ParseState) × Bool) t =>
      let j := p.1.2.2 - p.1.1.1.1.1
      let src := 20 + 22 * (j * ovStride p.1.1.1.2 p.1.1.2 + t)
      let dst := if t + 1 < 5 then
        20 + 22 * (j * ovStride p.1.1.1.2 p.1.1.2 + (t + 1))
        else 15 + 22 * (j * ovStride p.1.1.1.2 p.1.1.2 + 0)
      ((src, OVAlpha.hash), dst))
    (range.comp (const (encIn := encEmitIn) 5)) (by
      have hd' := poly_emit_d.comp (fst encEmitIn encUnary)
      have hk' := poly_emit_k.comp (fst encEmitIn encUnary)
      have hj' := poly_emit_j.comp (fst encEmitIn encUnary)
      have ht := snd encEmitIn encUnary
      have hsrc := poly_code2 20 hd' hk' hj' (unary_to_binary.comp ht)
      have hlt := unary_lt' (unary_add' ht (const 1)) (const 5)
      have hdst : ComputableInPolyTime
          (fun q : ((OVParams × OV.ParseState) × Bool) × ℕ =>
            if q.2 + 1 < 5 then
              20 + 22 * ((q.1.1.2.2 - q.1.1.1.1.1.1) * ovStride q.1.1.1.1.2 q.1.1.1.2 + (q.2 + 1))
            else 15 + 22 * ((q.1.1.2.2 - q.1.1.1.1.1.1) * ovStride q.1.1.1.1.2 q.1.1.1.2 + 0))
          (encPair encEmitIn encUnary) encNat := by
        simpa only [Function.comp_def, decide_eq_true_eq] using ite' hlt
          (poly_code2 20 hd' hk' hj' (unary_to_binary.comp (unary_add' ht (const 1))))
          (poly_code2 15 hd' hk' hj' (const 0))
      simpa only [Function.comp_def] using
        (hsrc.prod (const (encOut := encOVAlpha) OVAlpha.hash)).prod hdst)
  exact listAppend' (listAppend' (listAppend' (listAppend'
    (listAppend' (poly_ovTransEnd_pad 15 .one .zero _ poly_emit_j) hB_fixed) hB_mid) hB_sep)
    (poly_ovTransEnd_tries 6 7 19 20 _ _ poly_emit_n2 poly_emit_j))
    (poly_ovTransEnd_revs 17 (ovCodeSepB4 0) _ poly_emit_j)

private theorem poly_ovTransEnd :
    ComputableInPolyTime
      (fun p : (OVParams × OV.ParseState) × Bool =>
        ovTransEnd p.1.1 p.1.2.1.1.1.1 p.1.2.2 p.1.2.1.2)
      encEmitIn (encList encOVTrans) :=
  ite' poly_emit_guard (ite' poly_emit_side poly_ovTransEndA poly_ovTransEndB) (const [])

private theorem poly_ovTransFin :
    ComputableInPolyTime ovTransFin encOVParams (encList encOVTrans) := by
  have hn1 : ComputableInPolyTime (fun p : OVParams => p.1.1.1) encOVParams encNat := by fun_prop
  have hn2 : ComputableInPolyTime (fun p : OVParams => p.1.1.2) encOVParams encNat := by fun_prop
  have hd : ComputableInPolyTime (fun p : OVParams => p.1.2) encOVParams encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun p : OVParams => p.2) encOVParams encUnary := by fun_prop
  have hguard := bool_and.comp ((binary_lt' (const 0) hn1).prod (binary_lt' (const 0) hn2))
  have e1 := ((const (encOut := encNat) 0).prod (const (encOut := encOVAlpha) OVAlpha.zero)).prod
    (poly_code2 1 hd hk (const 0) (const 0))
  have e2 := ((const (encOut := encNat) 0).prod (const (encOut := encOVAlpha) OVAlpha.one)).prod
    (poly_code2 6 hd hk (const 0) (const 0))
  have e3 := ((const (encOut := encNat) 12).prod (const (encOut := encOVAlpha) OVAlpha.hash)).prod
    (poly_code2 13 hd hk (const 0) (const 0))
  have e4 := const (encIn := encOVParams) (encOut := encOVTrans)
    ((18 + 22 * 0, OVAlpha.hash), 18 + 22 * 1)
  have e5 := const (encIn := encOVParams) (encOut := encOVTrans)
    ((18 + 22 * 1, OVAlpha.hash), 18 + 22 * 2)
  have e6 := ((const (encOut := encNat) (18 + 22 * 2)).prod
    (const (encOut := encOVAlpha) OVAlpha.hash)).prod (poly_code2 19 hd hk (const 0) (const 0))
  exact ite' hguard
    (e1.cons' (e2.cons' (e3.cons' (e4.cons' (e5.cons' (e6.cons' (const []))))))) (const [])

end PolyEmitters

/-! ### Pass 2: streaming fold bound `computableInO_ovParseRun` -/

private theorem streamState_ovEmitStep (params : OVParams) (ps : OV.ParseState)
    (l : List Bool) (j : ℕ) :
    streamState (params, ps) ovEmitStep l j = (params, streamState ps OV.parseStep l j) := by
  have hfold : ∀ (ps : OV.ParseState) (w : List Bool),
      w.foldl (fun s b => ovEmitStep (s, b)) (params, ps) =
        (params, w.foldl (fun s b => OV.parseStep (s, b)) ps) := by
    intro ps w
    induction w generalizing ps with
    | nil => rfl
    | cons b w ih =>
      simp only [List.foldl_cons]
      exact ih (OV.parseStep (ps, b))
  exact hfold ps (l.take j)

private theorem streamEmit_eq_ovParseRun {β : Type} {enc : β ↪ List Bool}
    {f : OVParams → Bool → ℕ → ℕ → Bool → List β}
    {g : OVParams → Bool → ℕ → ℕ → List β}
    (params : OVParams) (ps : OV.ParseState) (l : List Bool) :
    streamEmit ovEmitStep (fun p => encList enc (ovParseEmit f g p)) (params, ps) l =
      encList enc (ovParseRun f g params ps l) := by
  induction l generalizing ps with
  | nil => rfl
  | cons b l ih => rw [streamEmit, ovEmitStep, ih, ovParseRun_cons, encList_append]

open ComputableInPolyTime in
private theorem computableInO_ovParseRun {β : Type} {enc : β ↪ List Bool}
    {f : OVParams → Bool → ℕ → ℕ → Bool → List β}
    {g : OVParams → Bool → ℕ → ℕ → List β}
    {fin : OVParams → List β}
    (hfg : ComputableInPolyTime (ovParseEmit f g) (encPair encOVEmitState encBool) (encList enc))
    (hfin : ComputableInPolyTime fin encOVParams (encList enc)) :
    ∃ D, ComputableInO
      (fun x : List Bool =>
        ovParseRun f g (ovScanParams x) ((((false, false), false), 0), 0) x ++
          fin (ovScanParams x))
      encBits (encList enc)
      (fun x => (x.length + 1) * (ovScanMaxLen x + Nat.size x.length + 1) ^ D)
      (fun x => (x.length + 1) * (ovScanMaxLen x + Nat.size x.length + 1) ^ D) := by
  let Y (x : List Bool) : ℕ := ovScanMaxLen x + Nat.size x.length + 1
  let ps0 : OV.ParseState := ((((false, false), false), 0), 0)
  have hY_pos (x : List Bool) : 1 ≤ Y x := by simp only [Y]; omega
  obtain ⟨D₁, hScan⟩ := exists_computableInO_ovScanParams
  have hInitO : ComputableInO
      (fun x : List Bool => (ovScanParams x, ps0))
      encBits encOVEmitState
      (fun x => (x.length + 1) * (Y x) ^ D₁ + x.length)
      (fun x => (Y x) ^ D₁ + 0) :=
    hScan.prod (ComputableInO.constZero ps0)
  obtain ⟨cI, hI_tidy, _⟩ := Internal.NormalForm.inO hInitO
  have hN_poly : ComputableInPolyTime ovEmitStep (encPair encOVEmitState encBool) encOVEmitState :=
    ((fst encOVEmitState encBool).fst').prod
      (OV.computableInPolyTime_parseStep.comp
        (((fst encOVEmitState encBool).snd').prod (snd encOVEmitState encBool)))
  obtain ⟨dN, _, hN_deg⟩ := hN_poly.exists_degree
  obtain ⟨tN, sN, ⟨cN, htN⟩, ⟨cN', hsN⟩, hN⟩ := Internal.NormalForm.degree hN_deg
  obtain ⟨dE, _, hE_deg⟩ := hfg.exists_degree
  obtain ⟨tE, sE, ⟨cE, htE⟩, ⟨cE', hsE⟩, hE⟩ := Internal.NormalForm.degree hE_deg
  have hF_poly : ComputableInPolyTime (fun s : OVParams × OV.ParseState => fin s.1)
      encOVEmitState (encList enc) := hfin.comp (fst encOVParams OV.encParseState)
  obtain ⟨dF, _, hF_deg⟩ := hF_poly.exists_degree
  obtain ⟨tF, sF, ⟨cF, htF⟩, ⟨cF', hsF⟩, hF⟩ := Internal.NormalForm.degree hF_deg
  have hS_le (x : List Bool) (j : ℕ) :
      (encOVEmitState (streamState (ovScanParams x, ps0) ovEmitStep x j)).length ≤ 62 * Y x := by
    rw [streamState_ovEmitStep, length_encPair]
    dsimp only [ps0]
    have h1 := length_encOVParams_scan_le x
    have h2 := length_encParseState_stream_le x j
    simp only [Y]; omega
  let D := D₁ + dN + dE + dF + 1
  have hPair_le : ∀ (st : OVParams × OV.ParseState) (b : Bool) (n : ℕ),
      (encOVEmitState st).length ≤ 62 * n → 1 ≤ n →
      (encPair encOVEmitState encBool (st, b)).length + 1 ≤ 127 * n := by
    intro st b n hs hn
    rw [length_encPair, encBool_apply, List.length_singleton]
    dsimp only
    omega
  have hround (x : List Bool) (j : ℕ) (hj : j < x.length) (c₁ c₂ : ℕ)
      (u₁ u₂ : (OVParams × OV.ParseState) × Bool → ℕ)
      (h₁ : ∀ a, u₁ a ≤ c₁ * ((encPair encOVEmitState encBool a).length + 1) ^ dN)
      (h₂ : ∀ a, u₂ a ≤ c₂ * ((encPair encOVEmitState encBool a).length + 1) ^ dE) :
      u₁ (streamState (ovScanParams x, ps0) ovEmitStep x j, x[j]'hj) +
        u₂ (streamState (ovScanParams x, ps0) ovEmitStep x j, x[j]'hj) ≤
      c₁ * (127 * Y x) ^ dN + c₂ * (127 * Y x) ^ dE := by
    have he := hPair_le (streamState (ovScanParams x, ps0) ovEmitStep x j) (x[j]'hj) (Y x)
      (hS_le x j) (hY_pos x)
    exact Nat.add_le_add ((h₁ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)))
      ((h₂ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)))
  let reader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  obtain ⟨c, h⟩ := ComputableTidilyInTimeAndSpace.streamFold reader (fun b => [b])
    (fun _ => List.cons_ne_nil _ _) (fun a rest => by simp [reader, InputReader.read])
    (encA := encBool) (fun x => x) (fun x => by simp) hI_tidy hN hE hF
    (g := fun x : List Bool =>
      ovParseRun f g (ovScanParams x) ps0 x ++ fin (ovScanParams x))
    (fun x => by
      rw [encList_append, streamEmit_eq_ovParseRun, streamState_ovEmitStep])
    (tMax := fun x => cN * (127 * Y x) ^ dN + cE * (127 * Y x) ^ dE)
    (sMax := fun x => cN' * (127 * Y x) ^ dN + cE' * (127 * Y x) ^ dE)
    (lMax := fun x => 62 * Y x)
    (fun x j hj => hround x j hj cN cE tN tE htN htE)
    (fun x j hj => hround x j hj cN' cE' sN sE hsN hsE)
    (fun x j _ => hS_le x j)
    (fun x j hj => by rw [encBool_apply, List.length_singleton]; have := hY_pos x; omega)
  have hpow (x : List Bool) (d : ℕ) (hd : d ≤ D) (K : ℕ) :
      (K * Y x) ^ d ≤ K ^ d * (Y x) ^ D := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hY_pos x) hd)
  have hFinT (x : List Bool) :
      tF (streamState (ovScanParams x, ps0) ovEmitStep x x.length) ≤
        cF * 63 ^ dF * (Y x) ^ D := by
    have h1 := htF (streamState (ovScanParams x, ps0) ovEmitStep x x.length)
    dsimp only at h1
    have h2 : (encOVEmitState (streamState (ovScanParams x, ps0) ovEmitStep x x.length)).length +
        1 ≤ 63 * Y x := by
      have := hS_le x x.length; have := hY_pos x; omega
    calc tF _ ≤ cF * (63 * Y x) ^ dF := h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
      _ ≤ cF * (63 ^ dF * (Y x) ^ D) := Nat.mul_le_mul_left _ (hpow x dF (by omega) 63)
      _ = cF * 63 ^ dF * (Y x) ^ D := by ring
  have hFinS (x : List Bool) :
      sF (streamState (ovScanParams x, ps0) ovEmitStep x x.length) ≤
        cF' * 63 ^ dF * (Y x) ^ D := by
    have h1 := hsF (streamState (ovScanParams x, ps0) ovEmitStep x x.length)
    dsimp only at h1
    have h2 : (encOVEmitState (streamState (ovScanParams x, ps0) ovEmitStep x x.length)).length +
        1 ≤ 63 * Y x := by
      have := hS_le x x.length; have := hY_pos x; omega
    calc sF _ ≤ cF' * (63 * Y x) ^ dF := h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
      _ ≤ cF' * (63 ^ dF * (Y x) ^ D) := Nat.mul_le_mul_left _ (hpow x dF (by omega) 63)
      _ = cF' * 63 ^ dF * (Y x) ^ D := by ring
  set M := 3 * cI + cF * 63 ^ dF + cF' * 63 ^ dF +
    cN * 127 ^ dN + cE * 127 ^ dE + cN' * 127 ^ dN + cE' * 127 ^ dE + 200
  have hts := ComputableTidilyInTimeAndSpace.computableInTimeAndSpace h
  have hTbound (x : List Bool) :
      c * (cI * ((x.length + 1) * (Y x) ^ D₁ + x.length + 1) +
        tF (streamState (ovScanParams x, ps0) ovEmitStep x x.length) +
        (encBits x).length +
        x.length * (cN * (127 * Y x) ^ dN + cE * (127 * Y x) ^ dE + 62 * Y x + 1) +
        62 * Y x + 1) ≤ c * M * ((x.length + 1) * (Y x) ^ D + 1) := by
    rw [Nat.mul_assoc, encBits_apply]
    apply Nat.mul_le_mul_left
    have hY := hY_pos x
    have hY1 : Y x ≤ (Y x) ^ D := Nat.le_self_pow (by omega) (Y x)
    have h1 : 1 ≤ (Y x) ^ D := Nat.one_le_pow _ _ hY
    have hYD1 : (Y x) ^ D₁ ≤ (Y x) ^ D := Nat.pow_le_pow_right hY (by omega)
    have hpN := hpow x dN (by omega) 127
    have hpE := hpow x dE (by omega) 127
    have hft := hFinT x
    set P := (x.length + 1) * (Y x) ^ D
    have hInit_le : cI * ((x.length + 1) * (Y x) ^ D₁ + x.length + 1) ≤ 3 * cI * P := by
      have hmul1 : (x.length + 1) * (Y x) ^ D₁ ≤ P := Nat.mul_le_mul_left _ hYD1
      have hmul2 : x.length + 1 ≤ P := Nat.le_mul_of_pos_right _ h1
      calc cI * ((x.length + 1) * (Y x) ^ D₁ + x.length + 1)
          ≤ cI * (3 * P) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * cI * P := by ring
    have hRound_le :
        cN * (127 * Y x) ^ dN + cE * (127 * Y x) ^ dE + 62 * Y x + 1 ≤
          (cN * 127 ^ dN + cE * 127 ^ dE + 63) * (Y x) ^ D := by
      have hmN : cN * (127 * Y x) ^ dN ≤ cN * 127 ^ dN * (Y x) ^ D := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpN
      have hmE : cE * (127 * Y x) ^ dE ≤ cE * 127 ^ dE * (Y x) ^ D := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpE
      rw [Nat.add_mul, Nat.add_mul]; omega
    have hLoop_le :
        x.length * (cN * (127 * Y x) ^ dN + cE * (127 * Y x) ^ dE + 62 * Y x + 1) ≤
          (cN * 127 ^ dN + cE * 127 ^ dE + 63) * P := by
      calc _ ≤ x.length * ((cN * 127 ^ dN + cE * 127 ^ dE + 63) * (Y x) ^ D) :=
            Nat.mul_le_mul_left _ hRound_le
        _ = (cN * 127 ^ dN + cE * 127 ^ dE + 63) * (x.length * (Y x) ^ D) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hYD_le : (Y x) ^ D ≤ P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hft' : tF (streamState (ovScanParams x, ps0) ovEmitStep x x.length) ≤
        cF * 63 ^ dF * P :=
      hft.trans (Nat.mul_le_mul_left _ hYD_le)
    have hL_le : x.length ≤ P :=
      (Nat.le_succ x.length).trans (Nat.le_mul_of_pos_right _ h1)
    have hM : 3 * cI + cF * 63 ^ dF + (cN * 127 ^ dN + cE * 127 ^ dE + 63) + 64 ≤ M := by
      simp only [M]; omega
    have hSum : cI * ((x.length + 1) * (Y x) ^ D₁ + x.length + 1) +
        tF (streamState (ovScanParams x, ps0) ovEmitStep x x.length) +
        x.length +
        x.length * (cN * (127 * Y x) ^ dN + cE * (127 * Y x) ^ dE + 62 * Y x + 1) +
        62 * Y x + 1 ≤
        (3 * cI + cF * 63 ^ dF + (cN * 127 ^ dN + cE * 127 ^ dE + 63) + 64) * P := by
      have h62 : 62 * Y x + 1 ≤ 63 * P := by omega
      conv_rhs => rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      omega
    exact hSum.trans (Nat.mul_le_mul hM (Nat.le_succ _))
  refine ⟨D, ComputableInO.of_bounds hts (c * M) hTbound (fun x => ?_)
    (fun x => (hts.length_le x).trans (hTbound x))⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hY := hY_pos x
  have hY1 : Y x ≤ (Y x) ^ D := Nat.le_self_pow (by omega) (Y x)
  have h1 : 1 ≤ (Y x) ^ D := Nat.one_le_pow _ _ hY
  have hYD1 : (Y x) ^ D₁ ≤ (Y x) ^ D := Nat.pow_le_pow_right hY (by omega)
  have hpN := hpow x dN (by omega) 127
  have hpE := hpow x dE (by omega) 127
  have hfs := hFinS x
  have hYD_le : (Y x) ^ D ≤ (x.length + 1) * (Y x) ^ D := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hM : 2 * cI + cF' * 63 ^ dF + cN' * 127 ^ dN + cE' * 127 ^ dE + 63 ≤ M := by
    simp only [M]; omega
  have hI_le : cI * ((Y x) ^ D₁ + 0 + 1) ≤ 2 * cI * (Y x) ^ D := by
    calc cI * ((Y x) ^ D₁ + 0 + 1) ≤ cI * (2 * (Y x) ^ D) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * cI * (Y x) ^ D := by ring
  have hmN' : cN' * (127 * Y x) ^ dN ≤ cN' * 127 ^ dN * (Y x) ^ D := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpN
  have hmE' : cE' * (127 * Y x) ^ dE ≤ cE' * 127 ^ dE * (Y x) ^ D := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpE
  have hSum : cI * ((Y x) ^ D₁ + 0 + 1) +
      sF (streamState (ovScanParams x, ps0) ovEmitStep x x.length) +
      (cN' * (127 * Y x) ^ dN + cE' * (127 * Y x) ^ dE) + 62 * Y x + 1 ≤
      (2 * cI + cF' * 63 ^ dF + cN' * 127 ^ dN + cE' * 127 ^ dE + 63) * (Y x) ^ D := by
    simp only [Nat.add_mul]; omega
  exact hSum.trans (Nat.mul_le_mul hM (hYD_le.trans (Nat.le_succ _)))

/-! ### Main reduction running-time theorem -/

/-- **Running time of the binary-encoded OV reduction**: `ovToEncDFA` is computable on a multi-tape
Turing machine in time and space `O((L + 1) * (d + log L + 1)^D)`, where `L = (encOV p).length` and
`d = OV.dim p`. -/
theorem exists_computableInO_ovToEncDFA :
    ∃ D, ComputableInO ovToEncDFA encOV encDFA
      (fun p => ((encOV p).length + 1) * (OV.dim p + Nat.size (encOV p).length + 1) ^ D)
      (fun p => ((encOV p).length + 1) * (OV.dim p + Nat.size (encOV p).length + 1) ^ D) := by
  obtain ⟨Ds, hStates⟩ := computableInO_ovParseRun (enc := encNat)
    (poly_ovParseEmit poly_ovStateBit poly_ovStateEnd) poly_ovStateFin
  obtain ⟨Dt, hTrans⟩ := computableInO_ovParseRun (enc := encOVTrans)
    (poly_ovParseEmit poly_ovTransBit poly_ovTransEnd) poly_ovTransFin
  obtain ⟨D1, hScan⟩ := exists_computableInO_ovScanParams
  obtain ⟨da, _, ha_deg⟩ := poly_ovAcceptsOfParams.exists_degree
  obtain ⟨ta, sa, ⟨ca, hta⟩, ⟨ca', hsa⟩, ha_tm⟩ := Internal.NormalForm.degree ha_deg
  have haO : ComputableInO ovAcceptsOfParams encOVParams (encList encNat)
      (fun params => ((encOVParams params).length + 1) ^ da)
      (fun params => ((encOVParams params).length + 1) ^ da) :=
    ComputableInO.of_bounds
      (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace ha_tm) (ca + ca' + 1)
      (fun a => (hta a).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _)))
      (fun a => (hsa a).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _)))
      (fun a => (ComputableTidilyInTimeAndSpace.length_le ha_tm a).trans
        ((hta a).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))))
  have hAccepts : ComputableInO (fun x => ovAcceptsOfParams (ovScanParams x)) encBits
      (encList encNat)
      (fun x => (x.length + 1) * (ovScanMaxLen x + Nat.size x.length + 1) ^ (D1 + da))
      (fun x => (x.length + 1) * (ovScanMaxLen x + Nat.size x.length + 1) ^ (D1 + da)) := by
    have hAbound (x : List Bool) :
        ((encOVParams (ovScanParams x)).length + 1) ^ da ≤
          14 ^ da * ((x.length + 1) * (ovScanMaxLen x + Nat.size x.length + 1) ^ (D1 + da)) := by
      set Y := ovScanMaxLen x + Nat.size x.length + 1
      have hY : 1 ≤ Y := by omega
      have hlen : (encOVParams (ovScanParams x)).length + 1 ≤ 14 * Y := by
        have := length_encOVParams_scan_le x; omega
      calc _ ≤ (14 * Y) ^ da := Nat.pow_le_pow_left hlen _
        _ = 14 ^ da * Y ^ da := Nat.mul_pow _ _ _
        _ ≤ 14 ^ da * Y ^ (D1 + da) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY (Nat.le_add_left _ _))
        _ ≤ 14 ^ da * ((x.length + 1) * Y ^ (D1 + da)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    refine (haO.comp hScan).mono (14 ^ da + 2) (fun x => ?_) (fun x => ?_)
    · set Y := ovScanMaxLen x + Nat.size x.length + 1
      set P := (x.length + 1) * Y ^ (D1 + da)
      have hA : (x.length + 1) * Y ^ D1 ≤ P :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
      have hB' : ((encOVParams (ovScanParams x)).length + 1) ^ da ≤ 14 ^ da * P := hAbound x
      change (x.length + 1) * Y ^ D1 + ((encOVParams (ovScanParams x)).length + 1) ^ da ≤
        (14 ^ da + 2) * (P + 1)
      conv_rhs => rw [Nat.mul_add, Nat.add_mul]
      omega
    · set Y := ovScanMaxLen x + Nat.size x.length + 1
      set P := (x.length + 1) * Y ^ (D1 + da)
      have hA : Y ^ D1 ≤ P :=
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hB' : ((encOVParams (ovScanParams x)).length + 1) ^ da ≤ 14 ^ da * P := hAbound x
      change Y ^ D1 + ((encOVParams (ovScanParams x)).length + 1) ^ da ≤
        (14 ^ da + 2) * (P + 1)
      conv_rhs => rw [Nat.mul_add, Nat.add_mul]
      omega
  have hStart : ComputableInO (fun _ : List Bool => some (0 : ℕ)) encBits (encOption encNat)
      (fun x => x.length) (fun _ => 0) :=
    ComputableInO.constZero (some 0)
  have hAll := hStates.prod (hStart.prod (hTrans.prod hAccepts))
  have hOV := (hAll.of_encIn_eq (encD := encOV) (fun p => encOV p) (fun _ => rfl)).of_enc_eq
    (g := ovToEncDFA) (encC := encDFA) (fun p => rfl)
  set D := Ds + Dt + D1 + da
  refine ⟨D, hOV.mono 4 (fun p => ?_) (fun p => ?_)⟩ <;>
  · simp only [Function.comp_apply, ovScanMaxLen_encOV]
    set L := (encOV p).length
    set Y := OV.dim p + Nat.size L + 1
    have hY : 1 ≤ Y := by omega
    have h1 := Nat.mul_le_mul_left (L + 1) (Nat.pow_le_pow_right hY (show Ds ≤ D by omega))
    have h2 := Nat.mul_le_mul_left (L + 1) (Nat.pow_le_pow_right hY (show Dt ≤ D by omega))
    have h3 := Nat.mul_le_mul_left (L + 1) (Nat.pow_le_pow_right hY (show D1 + da ≤ D by omega))
    have h4 : L ≤ (L + 1) * Y ^ D :=
      (Nat.le_succ L).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hY))
    omega

end Papers.arxiv_2504_19537
