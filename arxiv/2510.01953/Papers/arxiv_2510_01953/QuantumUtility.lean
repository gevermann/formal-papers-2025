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

public import Papers.arxiv_2510_01953.InstanceAndUtility

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Kolmogorov.Conditional
import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Quantum Instance Complexity Upper Bounds (Remarks 4–5)

This module formalizes Remark 4 (`Qic^{t'}(x : L) ≤ QCD^t(x) + O(1)`) and Remark 5
(`Qic^{t'}(x : L) ≤ ic^t(x : L) + O(1)`), together with the linear-length upper bound
`QicTimeBounded_le_length_add`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

/-! ### Conditional Universal TM, Classical Circuit Execution, and Trivial Qic Upper Bound -/

private noncomputable def qCondHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) : List Bool :=
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  frame (eDesc (desc eS eBit tm))

private theorem condUniversalTMRunFor_qCondHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (w y : List Bool) (s : ℕ) :
    condUniversalTMRunFor (qCondHdr tm ++ w) y s =
      tm.runFor (encPair encBits encBits (w, y)) s := by
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hprog : condUniversalTMProgram (qCondHdr tm ++ w) y =
      frame (eDesc (desc eS eBit tm)) ++ encPair encBits encBits (w, y) := by
    simp [condUniversalTMProgram, qCondHdr, eS]
  rw [condUniversalTMRunFor, hprog, universalTMRunFor_frame_eDesc_append]

private theorem qComputableInO_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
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

private theorem qubitProb_eq_ite_of_isClassical {m : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical m gs) (y : List Bool) {i : ℕ} (hi : i < m) (b : Bool) :
    QuantumCircuitDesc.qubitProb (m, gs) y i b =
      if readBit (GateCode.classicalRun gs (inputState m y)) i = b then 1 else 0 := by
  rw [QuantumCircuitDesc.qubitProb_eq]; unfold patternProb
  rw [Circuit.run_ofCodes hgs (inputState m y), measureProb_ket]
  simp only [mem_patternAt, List.mem_singleton, forall_eq, hi, true_and]

private theorem acceptProb_eq_ite_of_isClassical {m : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical m gs) (y : List Bool) (hm : 0 < m) :
    QuantumCircuitDesc.acceptProb (m, gs) y =
      if readBit (GateCode.classicalRun gs (inputState m y)) 0 = true then 1 else 0 := by
  rw [QuantumCircuitDesc.acceptProb_eq_qubitProb _ y hm]
  exact qubitProb_eq_ite_of_isClassical hgs y hm true

/-- A deterministic two-qubit circuit on `max 2 y.length` wires setting qubit `0` to `q0` and
qubit `1` to `q1` starting from `inputState (max 2 y.length) y`. -/
private def det2Circuit (y : List Bool) (q0 q1 : Bool) : QuantumCircuitDesc :=
  (max 2 y.length,
    (if y.getD 0 false != q0 then [(false, 0, [])] else []) ++
    (if y.getD 1 false != q1 then [(false, 1, [])] else []))

private theorem det2Circuit_isClassical (y : List Bool) (q0 q1 : Bool) :
    GateCode.IsClassical (max 2 y.length) (det2Circuit y q0 q1).2 := by
  have hm : 2 ≤ max 2 y.length := le_max_left 2 y.length
  intro g hg
  simp only [det2Circuit, List.mem_append] at hg
  rcases hg with h | h <;> split_ifs at h with hb
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · simp at h
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · simp at h

private theorem det2Circuit_wellFormed (y : List Bool) (q0 q1 : Bool) :
    (det2Circuit y q0 q1).WellFormed (max 2 y.length) :=
  ⟨by simp [det2Circuit], by simp [det2Circuit],
    fun g hg => (det2Circuit_isClassical y q0 q1 g hg).2⟩

private theorem readBit_det2Circuit (y : List Bool) (q0 q1 : Bool) :
    readBit (GateCode.classicalRun (det2Circuit y q0 q1).2 (inputState (max 2 y.length) y)) 0 =
        q0 ∧
      readBit (GateCode.classicalRun (det2Circuit y q0 q1).2
        (inputState (max 2 y.length) y)) 1 = q1 := by
  have hlen : y.length ≤ max 2 y.length := le_max_right 2 y.length
  have hm0 : 0 < max 2 y.length := by omega
  have hm1 : 1 < max 2 y.length := by omega
  simp only [det2Circuit, GateCode.classicalRun_append]
  set mid := GateCode.classicalRun (if y.getD 0 false != q0 then [(false, 0, [])] else [])
    (inputState (max 2 y.length) y)
  have h0_mid : readBit mid 0 = q0 := by
    dsimp only [mid]
    split_ifs with h0
    · simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, hm0,
        List.all_nil, Bool.and_true, readBit_inputState hlen 0]
      cases hq : q0 <;> cases hy : y.getD 0 false <;> simp_all
    · simp only [GateCode.classicalRun_nil, readBit_inputState hlen 0]
      cases hq : q0 <;> cases hy : y.getD 0 false <;> simp_all
  have h1_mid : readBit mid 1 = y.getD 1 false := by
    dsimp only [mid]
    split_ifs with h0
    · simp [GateCode.readBit_classicalStep, readBit_inputState hlen 1]
    · simp [readBit_inputState hlen 1]
  have h0_end : readBit (GateCode.classicalRun
      (if y.getD 1 false != q1 then [(false, 1, [])] else []) mid) 0 = readBit mid 0 := by
    split_ifs <;> simp [GateCode.readBit_classicalStep]
  have h1_end : readBit (GateCode.classicalRun
      (if y.getD 1 false != q1 then [(false, 1, [])] else []) mid) 1 = q1 := by
    split_ifs with h1
    · simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, hm1,
        List.all_nil, Bool.and_true, h1_mid]
      cases hq : q1 <;> cases hy : y.getD 1 false <;> simp_all
    · simp only [GateCode.classicalRun_nil, h1_mid]
      cases hq : q1 <;> cases hy : y.getD 1 false <;> simp_all
  exact ⟨h0_end.trans h0_mid, h1_end⟩

private theorem det2Circuit_qubitProb (y : List Bool) (q0 q1 : Bool) :
    (det2Circuit y q0 q1).qubitProb y 0 q0 = 1 ∧
      (det2Circuit y q0 q1).qubitProb y 1 q1 = 1 := by
  have hm0 : 0 < max 2 y.length := by omega
  have hm1 : 1 < max 2 y.length := by omega
  obtain ⟨h0, h1⟩ := readBit_det2Circuit y q0 q1
  refine ⟨?_, ?_⟩
  · exact (qubitProb_eq_ite_of_isClassical (det2Circuit_isClassical y q0 q1) y hm0 q0).trans
      (by simp [h0])
  · exact (qubitProb_eq_ite_of_isClassical (det2Circuit_isClassical y q0 q1) y hm1 q1).trans
      (by simp [h1])

private theorem computableInPolyTime_det2Circuit {α : Type} {encIn : α ↪ List Bool}
    {y : α → List Bool} {q0 q1 : α → Bool}
    (hy : ComputableInPolyTime y encIn encBits)
    (hq0 : ComputableInPolyTime q0 encIn encBool)
    (hq1 : ComputableInPolyTime q1 encIn encBool) :
    ComputableInPolyTime (fun a => det2Circuit (y a) (q0 a) (q1 a))
      encIn encQuantumCircuit := by
  have hlen : ComputableInPolyTime (fun a => (y a).length) encIn encUnary :=
    (ComputableInPolyTime.length encBool).comp ((bits_encList_polyTime encBool).1.comp hy)
  have hm : ComputableInPolyTime (fun a => max 2 (y a).length) encIn encUnary := by
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const (2 : ℕ)).prod hlen)
    rw [show (fun a => max 2 (y a).length) =
        fun a => if decide (2 < (y a).length) then (y a).length else 2 from
      funext fun a => by
        by_cases h : 2 < (y a).length
        · simp [h, le_of_lt h]
        · simp [h, Nat.le_of_not_lt h]]
    exact ComputableInPolyTime.ite' hlt hlen (.const 2)
  have hb0 : ComputableInPolyTime (fun a => (y a).getD 0 false) encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hy (.const 0) false
  have hb1 : ComputableInPolyTime (fun a => (y a).getD 1 false) encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hy (.const 1) false
  have hc0 : ComputableInPolyTime (fun a => (y a).getD 0 false != q0 a) encIn encBool :=
    ComputableInPolyTime.bne hb0 hq0
  have hc1 : ComputableInPolyTime (fun a => (y a).getD 1 false != q1 a) encIn encBool :=
    ComputableInPolyTime.bne hb1 hq1
  have hg0 : ComputableInPolyTime
      (fun a => if (y a).getD 0 false != q0 a then [(false, 0, [])] else ([] : List GateCode))
      encIn (encList encGateCode) :=
    ComputableInPolyTime.ite' hc0 (.const [(false, 0, [])]) (.const [])
  have hg1 : ComputableInPolyTime
      (fun a => if (y a).getD 1 false != q1 a then [(false, 1, [])] else ([] : List GateCode))
      encIn (encList encGateCode) :=
    ComputableInPolyTime.ite' hc1 (.const [(false, 1, [])]) (.const [])
  have hgs : ComputableInPolyTime
      (fun a => (if (y a).getD 0 false != q0 a then [(false, 0, [])] else []) ++
        (if (y a).getD 1 false != q1 a then [(false, 1, [])] else []))
      encIn (encList encGateCode) :=
    (ComputableInPolyTime.listAppend encGateCode).comp (hg0.prod hg1)
  exact hm.prod hgs

private theorem QicTimeBounded_le_length_add_of_ge :
    ∃ c C d : ℕ, ∀ (L : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool) (C' d' : ℕ),
      C ≤ C' → d ≤ d' → (∀ n, n + 1 ≤ t n) →
      QicTimeBounded L (fun n => C' * (t n + x.length + 1) ^ d') x ≤ x.length + c := by
  let fn : List Bool × List Bool → List Bool := fun wy =>
    let b := wy.1.headD false
    let x := wy.1.tail
    let y := wy.2
    encQuantumCircuit (det2Circuit y (y == x) b)
  have hfn : ComputableInPolyTime fn (encPair encBits encBits) encBits := by
    let encWY := encPair encBits encBits
    have hw : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1) encWY encBits :=
      ComputableInPolyTime.fst encBits encBits
    have hy : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.2) encWY encBits :=
      ComputableInPolyTime.snd encBits encBits
    have hb : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1.headD false)
        encWY encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hw
    have hx : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1.tail)
        encWY encBits :=
      (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hw
    have heq : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.2 == wy.1.tail)
        encWY encBool := by
      have h1 := hy.decide_eq' hx
      have hlist_eq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
        by_cases h : a = b <;> simp [h]
      rw [show (fun wy : List Bool × List Bool => wy.2 == wy.1.tail) =
        fun wy => decide (wy.2 = wy.1.tail) from funext fun wy => hlist_eq _ _]
      exact h1
    have hcirc := computableInPolyTime_det2Circuit hy heq hb
    exact (ComputableInPolyTime.of_eq (f := encQuantumCircuit) (encOut := encBits)
      fun _ => rfl).comp hcirc
  obtain ⟨t_fn, s_fn, ht_fn, -, k_tm, State, _, tm, htm⟩ := hfn
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_fn
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := qCondHdr tm
  let D_min := max dt 1
  let C_min := ct * 4 ^ D_min + 1
  refine ⟨hdr.length + 1, C_min, D_min, fun L t x C' d' hC hd ht => ?_⟩
  let b := charBit L x
  let Q := hdr ++ (b :: x)
  have hrun (y : List Bool) :
      fn (b :: x, y) ∈ condUniversalTMRunFor Q y (C' * (t y.length + x.length + 1) ^ d') := by
    rw [condUniversalTMRunFor_qCondHdr]
    have hlen_in : (encPair encBits encBits (b :: x, y)).length + 1 ≤
        4 * (t y.length + x.length + 1) := by
      have hy_t := ht y.length
      simp only [encPair_apply, encBits_apply, List.length_append, length_frame, List.length_cons]
      omega
    have hpow : ((encPair encBits encBits (b :: x, y)).length + 1) ^ dt ≤
        (4 * (t y.length + x.length + 1)) ^ D_min :=
      (Nat.pow_le_pow_left hlen_in dt).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have htle : t_fn (encPair encBits encBits (b :: x, y)).length ≤
        C' * (t y.length + x.length + 1) ^ d' := by
      have h1 := (hct _).trans (Nat.mul_le_mul_left ct hpow)
      rw [Nat.mul_pow, ← Nat.mul_assoc] at h1
      have h2 : ct * 4 ^ D_min ≤ C' := (Nat.le_succ _).trans hC
      have h3 : (t y.length + x.length + 1) ^ D_min ≤ (t y.length + x.length + 1) ^ d' :=
        Nat.pow_le_pow_right (by omega) hd
      exact h1.trans (Nat.mul_le_mul h2 h3)
    have hc := htm (b :: x, y)
    have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (b :: x, y))
        (encBits (fn (b :: x, y))) (C' * (t y.length + x.length + 1) ^ d') _ :=
      ⟨hc.1, hc.2.1.mono htle, hc.2.2⟩
    simpa [encBits_apply] using
      (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
  have hcons : QuantumLConsistent L (fun n => C' * (t n + x.length + 1) ^ d') (1 / 3) Q := by
    intro y
    refine ⟨det2Circuit y (y == x) b, ⟨fn (b :: x, y), hrun y, decodeQuantumCircuit?_enc _,
      det2Circuit_wellFormed _ _ _⟩, ?_, ?_⟩
    · obtain ⟨hp0, _⟩ := det2Circuit_qubitProb y (y == x) b
      by_cases hyx : y = x
      · left
        have htrue : (y == x) = true := beq_iff_eq.mpr hyx
        rw [htrue] at hp0 ⊢
        linarith
      · right
        have hfalse : (y == x) = false := beq_false_of_ne hyx
        rw [hfalse] at hp0 ⊢
        linarith
    · intro hp0
      obtain ⟨hpr0, hpr1⟩ := det2Circuit_qubitProb y (y == x) b
      by_cases hyx : y = x
      · subst hyx
        simp only [b, beq_self_eq_true] at hpr1 ⊢
        linarith
      · exfalso
        have hfalse : (y == x) = false := beq_false_of_ne hyx
        rw [hfalse] at hpr0 hp0
        have hpart := (det2Circuit y false b).qubitProb_true_add_false y
          (show 0 < (det2Circuit y false b).1 by simp [det2Circuit])
        linarith
  have hdec : QuantumDecides (fun n => C' * (t n + x.length + 1) ^ d') (1 / 3) Q x := by
    refine ⟨det2Circuit x (x == x) b, ⟨fn (b :: x, x), hrun x, decodeQuantumCircuit?_enc _,
      det2Circuit_wellFormed _ _ _⟩, ?_⟩
    obtain ⟨hp0, _⟩ := det2Circuit_qubitProb x (x == x) b
    simp only [beq_self_eq_true] at hp0 ⊢
    linarith
  refine (QicTimeBounded_le_natCast_iff.mpr ⟨Q, 1 / 3, le_rfl, by norm_num, hcons, hdec⟩).trans ?_
  rw [show Q.length = hdr.length + 1 + x.length by simp [Q]; omega]
  exact_mod_cast show hdr.length + 1 + x.length ≤ x.length + (hdr.length + 1) by omega

/-- Linear-length upper bound on quantum instance complexity at polynomial simulation time. -/
theorem QicTimeBounded_le_length_add :
    ∃ c C d : ℕ, ∀ (L : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool),
      (∀ n, n + 1 ≤ t n) →
      QicTimeBounded L (fun n => C * (t n + x.length + 1) ^ d) x ≤ x.length + c := by
  obtain ⟨c, C, d, h⟩ := QicTimeBounded_le_length_add_of_ge
  exact ⟨c, C, d, fun L t x ht => h L t x C d le_rfl le_rfl ht⟩

/-! ### Remark 4: `Qic^{t'}(x : L) ≤ QCD^t(x) + O(1)` -/

private def copyPrep (y : List Bool) : List GateCode :=
  GateCode.flipCodes ((List.range (y.length + 2)).filter fun q =>
    y.getD q false != if q < 2 then false else y.getD (q - 2) false)

private def wrapQC (y : List Bool) (b : Bool) (U : QuantumCircuitDesc) : QuantumCircuitDesc :=
  (U.1 + 2, copyPrep y ++ U.2.map (GateCode.shift 2) ++ [(false, 0, [2])] ++
    if b then [(false, 1, [])] else [])

private theorem computableInPolyTime_wrapQC {α : Type} {encIn : α ↪ List Bool}
    {y : α → List Bool} {b : α → Bool} {U : α → QuantumCircuitDesc}
    (hy : ComputableInPolyTime y encIn encBits)
    (hb : ComputableInPolyTime b encIn encBool)
    (hU : ComputableInPolyTime U encIn encQuantumCircuit) :
    ComputableInPolyTime (fun a => wrapQC (y a) (b a) (U a)) encIn encQuantumCircuit := by
  have hlen : ComputableInPolyTime (fun a => (y a).length + 2) encIn encUnary := by
    have hly : ComputableInPolyTime (fun a => (y a).length) encIn encUnary :=
      (ComputableInPolyTime.length encBool).comp ((bits_encList_polyTime encBool).1.comp hy)
    fun_prop
  have hrange : ComputableInPolyTime (fun a => List.range ((y a).length + 2))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hpred : ComputableInPolyTime (fun p : α × ℕ =>
      (y p.1).getD p.2 false != if p.2 < 2 then false else (y p.1).getD (p.2 - 2) false)
      (encPair encIn encUnary) encBool := by
    have hp1 : ComputableInPolyTime (fun p : α × ℕ => p.1) (encPair encIn encUnary) encIn :=
      ComputableInPolyTime.fst encIn encUnary
    have hp2 : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.snd encIn encUnary
    have hyp1 : ComputableInPolyTime (fun p : α × ℕ => y p.1) (encPair encIn encUnary) encBits :=
      hy.comp hp1
    have hcur : ComputableInPolyTime (fun p : α × ℕ => (y p.1).getD p.2 false)
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hyp1 hp2 false
    have hlt2 : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 < 2))
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.unary_lt.comp (hp2.prod (.const 2))
    have hsub : ComputableInPolyTime (fun p : α × ℕ => (y p.1).getD (p.2 - 2) false)
        (encPair encIn encUnary) encBool := by
      have hp2m : ComputableInPolyTime (fun p : α × ℕ => p.2 - 2)
          (encPair encIn encUnary) encUnary := by fun_prop
      exact ComputableInPolyTime.bitsGetDWithInput hyp1 hp2m false
    have htgt : ComputableInPolyTime
        (fun p : α × ℕ => if p.2 < 2 then false else (y p.1).getD (p.2 - 2) false)
        (encPair encIn encUnary) encBool := by
      rw [show (fun p : α × ℕ => if p.2 < 2 then false else (y p.1).getD (p.2 - 2) false) =
          fun p => if decide (p.2 < 2) then false else (y p.1).getD (p.2 - 2) false from
        funext fun p => by by_cases h : p.2 < 2 <;> simp [h]]
      exact ComputableInPolyTime.ite' hlt2 (.const false) hsub
    exact ComputableInPolyTime.bne hcur htgt
  have hS : ComputableInPolyTime (fun a => (List.range ((y a).length + 2)).filter fun q =>
      (y a).getD q false != if q < 2 then false else (y a).getD (q - 2) false)
      encIn (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange hpred
  have hcopy : ComputableInPolyTime (fun a => copyPrep (y a)) encIn (encList encGateCode) := by
    have hf : ComputableInPolyTime (fun p : α × ℕ => ((false, p.2, ([] : List ℕ)) : GateCode))
        (encPair encIn encUnary) encGateCode :=
      (ComputableInPolyTime.const (encIn := encPair encIn encUnary) false).prod
        ((ComputableInPolyTime.snd encIn encUnary).prod (.const ([] : List ℕ)))
    have hm := ComputableInPolyTime.mapWithInput (f := fun _ q => (false, q, ([] : List ℕ))) hS hf
    simpa [copyPrep, GateCode.flipCodes, Function.comp_def] using hm
  have hshift : ComputableInPolyTime (fun a => (U a).2.map (GateCode.shift 2))
      encIn (encList encGateCode) := by
    have hUgs : ComputableInPolyTime (fun a => (U a).2) encIn (encList encGateCode) :=
      (ComputableInPolyTime.snd encUnary (encList encGateCode)).comp hU
    refine ComputableInPolyTime.mapWithInput hUgs ?_
    have hg : ComputableInPolyTime (fun p : α × GateCode => p.2)
        (encPair encIn encGateCode) encGateCode :=
      ComputableInPolyTime.snd encIn encGateCode
    have hg1 : ComputableInPolyTime (fun p : α × GateCode => p.2.1)
        (encPair encIn encGateCode) encBool :=
      (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp hg
    have hg2 : ComputableInPolyTime (fun p : α × GateCode => p.2.2)
        (encPair encIn encGateCode) (encPair encUnary (encList encUnary)) :=
      (ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg
    have hg21 : ComputableInPolyTime (fun p : α × GateCode => p.2.2.1 + 2)
        (encPair encIn encGateCode) encUnary := by
      have h0 := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hg2
      fun_prop
    have hg22 : ComputableInPolyTime (fun p : α × GateCode => p.2.2.2.map (· + 2))
        (encPair encIn encGateCode) (encList encUnary) := by
      have h0 := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hg2
      refine ComputableInPolyTime.mapWithInput h0 ?_
      have hc := ComputableInPolyTime.snd (encPair encIn encGateCode) encUnary
      fun_prop
    exact hg1.prod (hg21.prod hg22)
  have htail : ComputableInPolyTime
      (fun a => if b a then [(false, 1, [])] else ([] : List GateCode))
      encIn (encList encGateCode) :=
    ComputableInPolyTime.ite' hb (.const [(false, 1, [])]) (.const [])
  have hUw : ComputableInPolyTime (fun a => (U a).1 + 2) encIn encUnary := by
    have h0 := (ComputableInPolyTime.fst encUnary (encList encGateCode)).comp hU
    fun_prop
  have hgates : ComputableInPolyTime (fun a => copyPrep (y a) ++ (U a).2.map (GateCode.shift 2) ++
      [(false, 0, [2])] ++ if b a then [(false, 1, [])] else [])
      encIn (encList encGateCode) := by
    have h1 := (ComputableInPolyTime.listAppend encGateCode).comp (hcopy.prod hshift)
    have h2 := (ComputableInPolyTime.listAppend encGateCode).comp
      (h1.prod (.const [(false, 0, [2])]))
    exact (ComputableInPolyTime.listAppend encGateCode).comp (h2.prod htail)
  exact hUw.prod hgates

private theorem copyPrep_isClassical {m : ℕ} (y : List Bool) (hy : y.length ≤ m) :
    GateCode.IsClassical (m + 2) (copyPrep y) := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  have hqr : q < y.length + 2 := List.mem_range.mp (List.mem_filter.mp hq).1
  exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

private theorem classicalRun_copyPrep {m : ℕ} (y : List Bool) (hy : y.length ≤ m) :
    GateCode.classicalRun (copyPrep y) (inputState (m + 2) y) =
      glue (blockEmb 2 (by omega : 2 + m ≤ m + 2)) (inputState m y) (fun _ => false) := by
  let S := (List.range (y.length + 2)).filter fun q =>
    y.getD q false != if q < 2 then false else y.getD (q - 2) false
  have hS_nd : S.Nodup := List.nodup_range.sublist List.filter_sublist
  have hS_lt : ∀ q ∈ S, q < m + 2 := fun q hq => by
    have := List.mem_range.mp (List.mem_filter.mp hq).1
    omega
  refine funext_readBit fun q => ?_
  by_cases hqm : q < m + 2
  · rw [copyPrep, GateCode.readBit_classicalRun_flipCodes hS_nd hS_lt,
      readBit_inputState (by omega : y.length ≤ m + 2) q,
      readBit_of_lt _ hqm, glue_blockEmb_apply]
    by_cases hql : q < y.length + 2
    · have hmem : decide (q ∈ S) =
          (y.getD q false != if q < 2 then false else y.getD (q - 2) false) := by
        simp only [S, List.mem_filter, List.mem_range, hql, true_and]
        cases y.getD q false <;> cases (if q < 2 then false else y.getD (q - 2) false) <;> rfl
      rw [hmem]
      by_cases h2 : q < 2
      · have hq2 : ¬(2 ≤ (⟨q, hqm⟩ : Fin (m + 2)).val ∧
            ((⟨q, hqm⟩ : Fin (m + 2)) : ℕ) < 2 + m) := by dsimp; omega
        rw [ite_eq_left h2, dite_eq_right hq2]
        cases hyq : y.getD q false <;> rfl
      · have hq2 : 2 ≤ (⟨q, hqm⟩ : Fin (m + 2)).val ∧
            ((⟨q, hqm⟩ : Fin (m + 2)) : ℕ) < 2 + m := by dsimp; omega
        rw [ite_eq_right h2, dite_eq_left hq2]
        simp only [inputState]
        cases hyq : y.getD q false <;> cases hyq2 : y.getD (q - 2) false <;> rfl
    · have hnot : q ∉ S := fun hmem => hql (List.mem_range.mp (List.mem_filter.mp hmem).1)
      by_cases h2 : q < 2
      · omega
      · have hq2 : 2 ≤ (⟨q, hqm⟩ : Fin (m + 2)).val ∧
            ((⟨q, hqm⟩ : Fin (m + 2)) : ℕ) < 2 + m := by dsimp; omega
        rw [decide_eq_false hnot, Bool.xor_false, dite_eq_left hq2]
        simp only [inputState,
          List.getD_eq_default y false (by omega : y.length ≤ q),
          List.getD_eq_default y false (by omega : y.length ≤ q - 2)]
  · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]

private theorem wrapQC_wellFormed {y : List Bool} {b : Bool} {U : QuantumCircuitDesc}
    (hU : U.WellFormed (max 1 y.length)) :
    (wrapQC y b U).WellFormed (max 2 y.length) := by
  have hy : y.length ≤ U.1 := (le_max_right 1 y.length).trans hU.2.1
  have h1U : 1 ≤ U.1 := (le_max_left 1 y.length).trans hU.2.1
  have hw0 : 0 < (wrapQC y b U).1 := by simp [wrapQC]
  have hw1 : max 2 y.length ≤ (wrapQC y b U).1 := by simp [wrapQC]; omega
  refine ⟨hw0, hw1, fun g hg => ?_⟩
  simp only [wrapQC, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact (copyPrep_isClassical y hy g hg).2
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact GateCode.WellFormed.shift (by omega : 2 + U.1 ≤ U.1 + 2) (hU.2.2 g₀ hg₀)
  · obtain rfl := List.mem_singleton.mp hg
    simp [wrapQC, GateCode.WellFormed]
    omega
  · split_ifs at hg
    · obtain rfl := List.mem_singleton.mp hg
      simp [wrapQC, GateCode.WellFormed]
    · simp at hg

private theorem wrapQC_qubitProbs {y : List Bool} {b : Bool} {U : QuantumCircuitDesc}
    (hU : U.WellFormed (max 1 y.length)) :
    (wrapQC y b U).qubitProb y 0 true = U.acceptProb y ∧
      (wrapQC y b U).qubitProb y 0 false = 1 - U.acceptProb y ∧
      (wrapQC y b U).qubitProb y 1 b = 1 := by
  have hy : y.length ≤ U.1 := (le_max_right 1 y.length).trans hU.2.1
  have h1U : 1 ≤ U.1 := (le_max_left 1 y.length).trans hU.2.1
  let e : Fin U.1 ↪ Fin (U.1 + 2) := blockEmb 2 (by omega : 2 + U.1 ≤ U.1 + 2)
  let ψ : Qubits U.1 := Circuit.run (Circuit.ofCodes U.1 U.2) (inputState U.1 y)
  let post : List GateCode := [(false, 0, [2])] ++ if b then [(false, 1, [])] else []
  have hpost_cls : GateCode.IsClassical (U.1 + 2) post := by
    intro g hg
    simp only [post, List.mem_append, List.mem_singleton] at hg
    rcases hg with rfl | hg
    · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
    · split_ifs at hg
      · obtain rfl := List.mem_singleton.mp hg
        exact ⟨rfl, by simp [GateCode.WellFormed]⟩
      · simp at hg
  have hstate : Circuit.run (Circuit.ofCodes (U.1 + 2) (wrapQC y b U).2)
      (inputState (U.1 + 2) y) =
      Circuit.eval (Circuit.ofCodes (U.1 + 2) post) (embedState e (fun _ => false) ψ) := by
    have hsplit : (wrapQC y b U).2 =
        (copyPrep y ++ U.2.map (GateCode.shift 2)) ++ post := by
      simp [wrapQC, post, List.append_assoc]
    rw [hsplit, Circuit.run, Circuit.ofCodes_append, Circuit.eval_append]
    congr 1
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_ofCodes_ket (copyPrep_isClassical y hy), classicalRun_copyPrep y hy,
      ← embedState_ket, Circuit.ofCodes_map_shift (by omega : 2 + U.1 ≤ U.1 + 2) hU.2.2,
      Circuit.eval_mapWires_embedState]
    rfl
  have hprob_post (i : ℕ) (c : Bool) (rcond : (Fin U.1 → Bool) → Bool)
      (hcond : ∀ r : Fin U.1 → Bool,
        (GateCode.classicalRun post (glue e r (fun _ => false)) ∈
          patternAt (U.1 + 2) [(i, c)]) ↔ rcond r = true) :
      (wrapQC y b U).qubitProb y i c =
        ∑ r : Fin U.1 → Bool, if rcond r = true then ‖ψ.ofLp r‖ ^ 2 else 0 := by
    rw [QuantumCircuitDesc.qubitProb_eq]; unfold patternProb
    change measureProb (Circuit.run (Circuit.ofCodes (U.1 + 2) (wrapQC y b U).2)
        (inputState (U.1 + 2) y)) (patternAt (U.1 + 2) [(i, c)]) = _
    rw [hstate, Circuit.measureProb_eval_ofCodes hpost_cls]
    simp only [embedState_apply]
    have hsum : (∑ z : Fin (U.1 + 2) → Bool,
        if GateCode.classicalRun post z ∈ patternAt (U.1 + 2) [(i, c)] then
          ‖if AgreeOff e z fun _ => false then ψ.ofLp (z ∘ e) else 0‖ ^ 2
        else 0) =
        ∑ z : Fin (U.1 + 2) → Bool, if AgreeOff e z fun _ => false then
          (if GateCode.classicalRun post z ∈ patternAt (U.1 + 2) [(i, c)] then
            ‖ψ.ofLp (z ∘ e)‖ ^ 2 else 0) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    rw [hsum, sum_agreeOff]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [glue_comp]
    exact if_congr (hcond r) rfl rfl
  have hrun_post (r : Fin U.1 → Bool) :
      readBit (GateCode.classicalRun post (glue e r (fun _ => false))) 0 =
        readBit r 0 ∧
      readBit (GateCode.classicalRun post (glue e r (fun _ => false))) 1 = b := by
    have hg0 : readBit (glue e r (fun _ => false)) 0 = false := by
      rw [readBit_of_lt _ (by omega), glue_blockEmb_apply]; simp
    have hg1 : readBit (glue e r (fun _ => false)) 1 = false := by
      rw [readBit_of_lt _ (by omega), glue_blockEmb_apply]; simp
    have hg2 : readBit (glue e r (fun _ => false)) 2 = readBit r 0 := by
      rw [readBit_of_lt _ (by omega), glue_blockEmb_apply, readBit_of_lt _ h1U,
        dite_eq_left (show 2 ≤ 2 ∧ 2 < 2 + U.1 by omega)]
      simp
    dsimp only [post]
    rw [GateCode.classicalRun_append, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    have hs0 : readBit (GateCode.classicalStep (false, 0, [2]) (glue e r (fun _ => false))) 0 =
        readBit r 0 := by
      rw [GateCode.readBit_classicalStep]
      simp [show 0 < U.1 + 2 by omega, hg0, hg2]
    have hs1 : readBit (GateCode.classicalStep (false, 0, [2]) (glue e r (fun _ => false))) 1 =
        false := by
      rw [GateCode.readBit_classicalStep]
      simp [hg1]
    constructor
    · split_ifs with hb
      · simp [GateCode.readBit_classicalStep, hs0]
      · simpa using hs0
    · split_ifs with hb
      · subst hb
        simp [GateCode.readBit_classicalStep, show 1 < U.1 + 2 by omega, hs1]
      · rw [Bool.eq_false_iff.mpr hb]
        simpa using hs1
  have hp0t : (wrapQC y b U).qubitProb y 0 true = U.acceptProb y := by
    rw [hprob_post 0 true (fun r => readBit r 0) (fun r => by
      simp [mem_patternAt, show 0 < U.1 + 2 by omega, (hrun_post r).1])]
    rw [QuantumCircuitDesc.acceptProb_eq]
    unfold Cslib.Quantum.acceptProb measureProb
    rw [← Finset.filter_mem_eq_of_subset (Finset.subset_univ (accepting U.1)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h0U : 0 < U.1 := h1U
    dsimp only [ψ]
    simp [accepting, mem_onesAt_iff, h0U]
  have hpart := (wrapQC y b U).qubitProb_true_add_false y (i := 0) (by simp [wrapQC])
  have hp0f : (wrapQC y b U).qubitProb y 0 false = 1 - U.acceptProb y := by linarith
  have hp1 : (wrapQC y b U).qubitProb y 1 b = 1 := by
    rw [hprob_post 1 b (fun _ => true) (fun r => by
      simp [mem_patternAt, show 1 < U.1 + 2 by omega, (hrun_post r).2])]
    simp only [↓reduceIte]
    have hnorm := Circuit.norm_run (Circuit.ofCodes U.1 U.2) (inputState U.1 y)
    have hsq := congrArg (· ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [ψ] using hsq
  exact ⟨hp0t, hp0f, hp1⟩

private def qcdWrapInit : List Bool × List Bool → Option ((Bool × List Bool × List Bool) × ℕ) :=
  fun wy => some ((wy.1.headD false, wy.1.tail, wy.2), 1)

private def qcdWrapStep : Option ((Bool × List Bool × List Bool) × ℕ) →
    Option ((Bool × List Bool × List Bool) × ℕ)
  | some ((b, P, y), s) =>
    if (condUniversalTMRunFor P y s).isSome then none else some ((b, P, y), s + 1)
  | none => none

private def qcdWrapFin : Option ((Bool × List Bool × List Bool) × ℕ) → List Bool
  | some ((b, P, y), s) =>
    match condUniversalTMRunFor P y s with
    | some out =>
      match decodeQuantumCircuit? out with
      | some U => encQuantumCircuit (wrapQC y b U)
      | none => []
    | none => []
  | none => []

private abbrev encQCDWrapS :
    Option ((Bool × List Bool × List Bool) × ℕ) ↪ List Bool :=
  encOption (encPair (encPair encBool (encPair encBits encBits)) encUnary)

private theorem computableInPolyTime_qcdWrapInit :
    ComputableInPolyTime qcdWrapInit (encPair encBits encBits) encQCDWrapS := by
  unfold qcdWrapInit
  have hw : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1)
      (encPair encBits encBits) encBits := ComputableInPolyTime.fst encBits encBits
  have hy : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.2)
      (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
  have hh : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1.headD false)
      (encPair encBits encBits) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hw
  have htt : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1.tail)
      (encPair encBits encBits) encBits :=
    (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hw
  exact (ComputableInPolyTime.optionSome _).comp ((hh.prod (htt.prod hy)).prod (.const (1 : ℕ)))

private theorem computableInPolyTime_qcdWrapRun :
    ComputableInPolyTime
      (fun a : (Bool × List Bool × List Bool) × ℕ => condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2)
      (encPair (encPair encBool (encPair encBits encBits)) encUnary) (encOption encBits) := by
  let encPY := encPair encBits encBits
  let encBPY := encPair encBool encPY
  let encI := encPair encBPY encUnary
  have ha1 : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1)
      encI encBPY := ComputableInPolyTime.fst encBPY encUnary
  have hpy : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1.2)
      encI encPY := (ComputableInPolyTime.snd encBool encPY).comp ha1
  have hP : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1.2.1)
      encI encBits := (ComputableInPolyTime.fst encBits encBits).comp hpy
  have hy : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1.2.2)
      encI encBits := (ComputableInPolyTime.snd encBits encBits).comp hpy
  have hs : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.2)
      encI encUnary := ComputableInPolyTime.snd encBPY encUnary
  convert computableInPolyTime_condUniversalTMRunFor.comp (hP.prod (hy.prod hs)) using 1; rfl

private theorem computableInPolyTime_qcdWrapStep :
    ComputableInPolyTime qcdWrapStep encQCDWrapS encQCDWrapS := by
  let encPY := encPair encBits encBits
  let encBPY := encPair encBool encPY
  let encI := encPair encBPY encUnary
  have htest : ComputableInPolyTime
      (fun a : (Bool × List Bool × List Bool) × ℕ =>
        (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2).isSome) encI encBool :=
    ComputableInPolyTime.optionIsSome computableInPolyTime_qcdWrapRun
  have hnext : ComputableInPolyTime
      (fun a : (Bool × List Bool × List Bool) × ℕ => some (a.1, a.2 + 1)) encI encQCDWrapS := by
    have ha1 : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1)
        encI encBPY := ComputableInPolyTime.fst encBPY encUnary
    have hs1 : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.2 + 1)
        encI encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encBPY encUnary) (.const 1)
    exact (ComputableInPolyTime.optionSome encI).comp (ha1.prod hs1)
  have hsome : ComputableInPolyTime
      (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ) =>
        if (condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2).isSome then none
        else some (p.2.1, p.2.2 + 1))
      (encPair encQCDWrapS encI) encQCDWrapS :=
    ComputableInPolyTime.ite' (htest.comp (ComputableInPolyTime.snd encQCDWrapS encI))
      (.const none) (hnext.comp (ComputableInPolyTime.snd encQCDWrapS encI))
  have hfn : (fun s => Option.elim s none fun a =>
      if (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2).isSome then none
      else some ((a.1.1, a.1.2.1, a.1.2.2), a.2 + 1)) = qcdWrapStep := by
    funext s
    cases s with
    | none => rfl
    | some a => rcases a with ⟨⟨b, prog, y⟩, s⟩; rfl
  rw [← hfn]
  exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const none) hsome

private theorem computableInPolyTime_qcdWrapFin :
    ComputableInPolyTime qcdWrapFin encQCDWrapS encBits := by
  let encPY := encPair encBits encBits
  let encBPY := encPair encBool encPY
  let encI := encPair encBPY encUnary
  let encSI := encPair encQCDWrapS encI
  let encSIB := encPair encSI encBits
  have hdec : ComputableInPolyTime
      (fun q : (Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ)) × List Bool =>
        decodeQuantumCircuit? q.2)
      encSIB (encOption encQuantumCircuit) :=
    computableInPolyTime_decodeQuantumCircuit?.comp (ComputableInPolyTime.snd encSI encBits)
  let encSIBU := encPair encSIB encQuantumCircuit
  have hwrap : ComputableInPolyTime
      (fun r : (((Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ)) × List Bool) × QuantumCircuitDesc) =>
        encQuantumCircuit (wrapQC r.1.1.2.1.2.2 r.1.1.2.1.1 r.2))
      encSIBU encBits := by
    have hSI := (ComputableInPolyTime.snd encQCDWrapS encI).comp
      ((ComputableInPolyTime.fst encSI encBits).comp
        (ComputableInPolyTime.fst encSIB encQuantumCircuit))
    have ha1 := (ComputableInPolyTime.fst encBPY encUnary).comp hSI
    have hyU := (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encBool encPY).comp ha1)
    have hbU := (ComputableInPolyTime.fst encBool encPY).comp ha1
    have hU := ComputableInPolyTime.snd encSIB encQuantumCircuit
    exact (ComputableInPolyTime.of_eq (f := encQuantumCircuit) (encOut := encBits)
      fun _ => rfl).comp (computableInPolyTime_wrapQC hyU hbU hU)
  have hmid : ComputableInPolyTime
      (fun q : (Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ)) × List Bool =>
        Option.elim (decodeQuantumCircuit? q.2) ([] : List Bool)
          fun U => encQuantumCircuit (wrapQC q.1.2.1.2.2 q.1.2.1.1 U))
      encSIB encBits :=
    ComputableInPolyTime.optionElimWithInput hdec (.const []) hwrap
  have hsome : ComputableInPolyTime
      (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ) =>
        Option.elim (condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2) ([] : List Bool)
          fun out => Option.elim (decodeQuantumCircuit? out) []
            fun U => encQuantumCircuit (wrapQC p.2.1.2.2 p.2.1.1 U))
      encSI encBits :=
    ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_qcdWrapRun.comp (ComputableInPolyTime.snd encQCDWrapS encI))
      (.const []) hmid
  have hfn : (fun s => Option.elim s ([] : List Bool) fun a =>
      Option.elim (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2) [] fun out =>
        Option.elim (decodeQuantumCircuit? out) []
          fun U => encQuantumCircuit (wrapQC a.1.2.2 a.1.1 U)) = qcdWrapFin := by
    funext s
    cases s with
    | none => rfl
    | some a =>
      rcases a with ⟨⟨b, prog, y⟩, s⟩
      dsimp only [qcdWrapFin]
      cases hrun : condUniversalTMRunFor prog y s with
      | none => simp [hrun]
      | some out => cases hdec : decodeQuantumCircuit? out <;> simp [hrun, hdec]
  rw [← hfn]
  exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const []) hsome

/-- **Remark 4 (`rem:qicleqqcd`)**: For any time bound `t` satisfying `∀ n, n + 1 ≤ t n`,
quantum instance complexity is upper-bounded by quantum distinguishing complexity up to polynomial
simulation overhead (including `|x|`) and an additive constant:
`Qic^{t'}(x : L) ≤ QCD^t(x) + O(1)`. -/
theorem QicTimeBounded_le_QCDTimeBounded_add {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n) :
    ∃ c C d : ℕ, ∀ (L : Set (List Bool)) (x : List Bool),
      QicTimeBounded L (fun n => C * (t n + x.length + 1) ^ d) x ≤ QCDTimeBounded t x + c := by
  obtain ⟨c2, C2, d2, hlen⟩ := QicTimeBounded_le_length_add_of_ge
  let encS := encQCDWrapS
  let initFn := qcdWrapInit
  let stepFn := qcdWrapStep
  let finFn := qcdWrapFin
  obtain ⟨k_tm, State, _, tm, c0, d0, hiter, -⟩ :=
    exists_partial_iterateWhile computableInPolyTime_qcdWrapInit
      computableInPolyTime_qcdWrapStep computableInPolyTime_qcdWrapFin
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := qCondHdr tm
  let C1 := 2 * c2 + 8
  let C_sim := c0 * (3 * C1 + 10) ^ d0 + 1
  let c_max := max c2 (hdr.length + 1)
  let C_max := max C2 C_sim
  let d_max := max d2 (d0 + 1)
  refine ⟨c_max, C_max, d_max, fun L x => ?_⟩
  by_cases htop : QCDTimeBounded t x = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨k, hk_eq⟩ := Option.ne_none_iff_exists'.mp htop
  change QCDTimeBounded t x = ↑k at hk_eq
  by_cases hk_big : x.length + c2 ≤ k
  · calc QicTimeBounded L (fun n => C_max * (t n + x.length + 1) ^ d_max) x
        ≤ x.length + c2 := hlen L t x C_max d_max (le_max_left _ _) (le_max_left _ _) ht
      _ ≤ k := by exact_mod_cast hk_big
      _ ≤ k + c_max := by exact_mod_cast Nat.le_add_right k c_max
      _ = QCDTimeBounded t x + ↑c_max := by rw [hk_eq]
  · have hk_lt : k < x.length + c2 := Nat.lt_of_not_ge hk_big
    obtain ⟨P, ε, hPlen_le, hε, hPspec⟩ := QCDTimeBounded_le_natCast_iff.mp (le_of_eq hk_eq)
    have hPlen : P.length < x.length + c2 := lt_of_le_of_lt hPlen_le hk_lt
    have hε_half : 1 / 2 + ε < 1 := by
      obtain ⟨Ux, hgenx, haccx, _⟩ := hPspec x
      obtain ⟨_, _, _, hwfx⟩ := hgenx
      have h1 := haccx rfl
      rw [Ux.acceptProb_eq_qubitProb x hwfx.1] at h1
      have hsum := Ux.qubitProb_true_add_false x hwfx.1
      have hnn : 0 ≤ Ux.qubitProb x 0 false := patternProb_nonneg _ _ _ _
      linarith
    let b := charBit L x
    let Q := hdr ++ (b :: P)
    have hU_wrap (y : List Bool) : ∃ U : QuantumCircuitDesc,
        GeneratesCircuitWithinFor Q y (C_max * (t y.length + x.length + 1) ^ d_max)
          U (max 2 y.length) ∧
        U.qubitProb y 0 true = (Classical.choose (hPspec y)).acceptProb y ∧
        U.qubitProb y 0 false = 1 - (Classical.choose (hPspec y)).acceptProb y ∧
        U.qubitProb y 1 b = 1 := by
      obtain ⟨hgen, _, _⟩ := Classical.choose_spec (hPspec y)
      set Uy := Classical.choose (hPspec y)
      obtain ⟨out_y, hout_y, hdec_y, hwf_y⟩ := hgen
      have ht_y_pos : 1 ≤ t y.length := by have := ht y.length; omega
      have hRy : ∃ s ≥ 1, (condUniversalTMRunFor P y s).isSome :=
        ⟨t y.length, ht_y_pos, Option.isSome_iff_exists.mpr ⟨out_y, hout_y⟩⟩
      have hfind := Nat.find_spec hRy
      have hfind_le : Nat.find hRy ≤ t y.length :=
        Nat.find_le ⟨ht_y_pos, Option.isSome_iff_exists.mpr ⟨out_y, hout_y⟩⟩
      have hfind_eq : condUniversalTMRunFor P y (Nat.find hRy) = some out_y := by
        obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hfind.2
        have hout'_t : out' ∈ condUniversalTMRunFor P y (t y.length) :=
          condUniversalTMRunFor_mono P y hfind_le hout'
        have huniq := Option.some.inj (hout'_t.symm.trans hout_y)
        rw [hout', huniq]
      let r_y := Nat.find hRy - 1
      let w0 := b :: P
      have hw0_len : w0.length = P.length + 1 := rfl
      have hstep_n : ∀ m ≤ r_y, stepFn^[m] (initFn (w0, y)) = some ((b, P, y), m + 1) := by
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
          dsimp only [stepFn, qcdWrapStep]
          rw [hf]
          rfl
      have hne_nil : ∀ m < r_y, encS (stepFn^[m + 1] (initFn (w0, y))) ≠ [] := by
        intro m hm
        rw [Function.iterate_succ_apply', hstep_n m (by omega)]
        have hnot := Nat.find_min hRy (show m + 1 < Nat.find hRy by omega)
        have hf : (condUniversalTMRunFor P y (m + 1)).isSome = false := by
          cases hb' : (condUniversalTMRunFor P y (m + 1)).isSome
          · rfl
          · exact absurd ⟨by omega, hb'⟩ hnot
        dsimp only [stepFn, qcdWrapStep, encS]
        rw [hf]
        simp
      have hnil_r : encS (stepFn^[r_y + 1] (initFn (w0, y))) = [] := by
        rw [Function.iterate_succ_apply', hstep_n r_y le_rfl]
        dsimp only [stepFn, qcdWrapStep, r_y, encS]
        rw [Nat.sub_add_cancel hfind.1, hfind.2]
        rfl
      have hl : ∀ m ≤ r_y, (encS (stepFn^[m] (initFn (w0, y)))).length ≤
          2 * (2 * w0.length + y.length + 5) + 4 * t y.length + 20 := by
        intro m hm
        rw [hstep_n m hm]
        simp only [encS, encOption_some, encPair_apply, encBool_apply, encBits_apply,
          encUnary_apply, length_frame, List.length_cons, List.length_nil, List.length_append,
          List.length_replicate]
        omega
      have hc := hiter (w0, y) r_y _ hl hne_nil hnil_r
      rw [hstep_n r_y le_rfl, Nat.sub_add_cancel hfind.1] at hc
      dsimp only [qcdWrapFin] at hc
      simp only [hfind_eq, hdec_y] at hc
      have htm_le : c0 * Nat.find hRy *
          (2 * (2 * w0.length + y.length + 5) + 4 * t y.length + 20 +
            (encPair encBits encBits (w0, y)).length + 1) ^ d0 ≤
          C_max * (t y.length + x.length + 1) ^ d_max := by
        have hy_t := ht y.length
        have hin_len : (encPair encBits encBits (w0, y)).length ≤
            3 * (t y.length + x.length + 1) + C1 := by
          simp only [encPair_apply, encBits_apply, w0, C1]
          rw [List.length_append, length_frame, List.length_cons]
          omega
        have hl_bound : 2 * (2 * w0.length + y.length + 5) + 4 * t y.length + 20 +
            (encPair encBits encBits (w0, y)).length + 1 ≤
            (3 * C1 + 10) * (t y.length + x.length + 1) := by
          simp only [w0, List.length_cons, C1] at hin_len ⊢
          nlinarith
        have hpow_d : (t y.length + x.length + 1) ^ (d0 + 1) ≤
            (t y.length + x.length + 1) ^ d_max :=
          Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        calc c0 * Nat.find hRy *
              (2 * (2 * w0.length + y.length + 5) + 4 * t y.length + 20 +
                (encPair encBits encBits (w0, y)).length + 1) ^ d0 ≤
              c0 * (t y.length + x.length + 1) *
                ((3 * C1 + 10) ^ d0 * (t y.length + x.length + 1) ^ d0) := by
                rw [Nat.mul_assoc, Nat.mul_assoc]
                exact Nat.mul_le_mul_left c0 (Nat.mul_le_mul
                  (hfind_le.trans (by omega))
                  (Nat.pow_le_pow_left hl_bound d0 |>.trans_eq (Nat.mul_pow _ _ _)))
          _ = c0 * (3 * C1 + 10) ^ d0 * (t y.length + x.length + 1) ^ (d0 + 1) := by ring
          _ ≤ C_sim * (t y.length + x.length + 1) ^ (d0 + 1) :=
                Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
          _ ≤ C_max * (t y.length + x.length + 1) ^ d_max :=
                Nat.mul_le_mul (le_max_right _ _) hpow_d
      have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (w0, y))
          (encBits (encQuantumCircuit (wrapQC y b Uy)))
          (C_max * (t y.length + x.length + 1) ^ d_max) _ :=
        ⟨hc.1, hc.2.1.mono htm_le, hc.2.2⟩
      have hmem : encQuantumCircuit (wrapQC y b Uy) ∈
          condUniversalTMRunFor Q y (C_max * (t y.length + x.length + 1) ^ d_max) := by
        rw [condUniversalTMRunFor_qCondHdr]
        simpa [encBits_apply, w0, Q] using
          (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
      obtain ⟨hp0t, hp0f, hp1⟩ := wrapQC_qubitProbs (b := b) hwf_y
      exact ⟨wrapQC y b Uy, ⟨_, hmem, decodeQuantumCircuit?_enc _, wrapQC_wellFormed hwf_y⟩,
        hp0t, hp0f, hp1⟩
    have hcons : QuantumLConsistent L (fun n => C_max * (t n + x.length + 1) ^ d_max) ε Q := by
      intro y
      obtain ⟨Uw, hgen_w, hp0t, hp0f, hp1⟩ := hU_wrap y
      obtain ⟨_, hacc, hrej⟩ := Classical.choose_spec (hPspec y)
      refine ⟨Uw, hgen_w, ?_, ?_⟩
      · by_cases hyx : y = x
        · left; rw [hp0t]; exact hacc hyx
        · right; rw [hp0f]; linarith [hrej hyx]
      · intro hknow
        by_cases hyx : y = x
        · subst hyx
          simpa [b, hp1] using hε_half
        · exfalso
          have h1 := hrej hyx
          rw [hp0t] at hknow
          linarith
    have hdec : QuantumDecides (fun n => C_max * (t n + x.length + 1) ^ d_max) ε Q x := by
      obtain ⟨Uw, hgen_w, hp0t, _, _⟩ := hU_wrap x
      obtain ⟨_, hacc, _⟩ := Classical.choose_spec (hPspec x)
      exact ⟨Uw, hgen_w, hp0t ▸ hacc rfl⟩
    refine (QicTimeBounded_le_natCast_iff.mpr ⟨Q, ε, le_rfl, hε, hcons, hdec⟩).trans ?_
    rw [hk_eq]
    have hQlen : Q.length = hdr.length + 1 + P.length := by
      simp [Q]; omega
    exact_mod_cast show Q.length ≤ k + c_max by
      rw [hQlen]
      dsimp only [c_max]
      omega

/-! ### Remark 5: `Qic^{t'}(x : L) ≤ ic^t(x : L) + O(1)` -/

/-- **Remark 5**: For any time-constructible bound `t` satisfying `∀ n, n + 1 ≤ t n`, quantum
instance complexity is upper-bounded by classical instance complexity up to polynomial simulation
time (including `|x|` and `t log t`) and an additive constant:
`Qic^{t'}(x : L) ≤ ic^t(x : L) + O(1)`. -/
theorem QicTimeBounded_le_icTimeBounded_add {t : ℕ → ℕ} (htc : TimeConstructible t)
    (ht : ∀ n, n + 1 ≤ t n) :
    ∃ c C d : ℕ, ∀ (L : Set (List Bool)) (x : List Bool),
      QicTimeBounded L (fun n => C * (t n + x.length + 1) ^ d) x ≤ icTimeBounded L t x + c := by
  obtain ⟨c2, C2, d2, hlen⟩ := QicTimeBounded_le_length_add_of_ge
  obtain ⟨dd, ed, hdeg_d⟩ := Universal.exists_computableInDegree_decodeDesc
  let encPY := encPair encBits encBits
  have hreframe_poly : ComputableInPolyTime
      (fun py : List Bool × List Bool => condUniversalTMProgram py.1 py.2)
      encPY encBits := by
    have hp1 : ComputableInPolyTime (fun py : List Bool × List Bool => py.1) encPY encBits :=
      ComputableInPolyTime.fst encBits encBits
    have hp2 : ComputableInPolyTime (fun py : List Bool × List Bool => py.2) encPY encBits :=
      ComputableInPolyTime.snd encBits encBits
    have huf : ComputableInPolyTime (fun py : List Bool × List Bool => unframe py.1)
        encPY encBits := ComputableInPolyTime.unframe.comp hp1
    have hdf : ComputableInPolyTime (fun py : List Bool × List Bool => dropFrame py.1)
        encPY encBits := ComputableInPolyTime.dropFrame.comp hp1
    have hfr : ComputableInPolyTime (fun py : List Bool × List Bool => frame (unframe py.1))
        encPY encBits := ComputableInPolyTime.frame.comp huf
    have hpr : ComputableInPolyTime
        (fun py : List Bool × List Bool => encPair encBits encBits (dropFrame py.1, py.2))
        encPY encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
        fun _ => rfl).comp (hdf.prod hp2)
    simpa only [condUniversalTMProgram] using hfr.bitsAppend hpr
  have hdec_poly : ComputableInPolyTime
      (fun py : List Bool × List Bool =>
        Universal.decodeDesc (unframe (condUniversalTMProgram py.1 py.2)))
      encPY Universal.eDesc :=
    hdeg_d.computableInPolyTime.comp (ComputableInPolyTime.unframe.comp hreframe_poly)
  have hebit_poly : ComputableInPolyTime (⇑eBit) encBool encUnary := by
    rw [show ⇑eBit = fun b : Bool => if b then 1 else 0 from
      funext fun b => by cases b <;> rfl]
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.id' (encIn := encBool))
      (.const (1 : ℕ)) (.const (0 : ℕ))
  have hdrop_list : ComputableInPolyTime
      (fun py : List Bool × List Bool => dropFrame (condUniversalTMProgram py.1 py.2))
      encPY (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.dropFrame.comp hreframe_poly)
  have hinp_poly : ComputableInPolyTime
      (fun py : List Bool × List Bool => (dropFrame (condUniversalTMProgram py.1 py.2)).map eBit)
      encPY (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hdrop_list
      (hebit_poly.comp (ComputableInPolyTime.snd encPY encBool))
  obtain ⟨D1, h_pre⟩ := qComputableInO_of_polyTime (hdec_poly.prod hinp_poly)
  have h_d : ComputableInO
      (fun py : List Bool × List Bool =>
        Universal.decodeDesc (unframe (condUniversalTMProgram py.1 py.2)))
      encPY Universal.eDesc
      (fun py => ((encPY py).length + 1) ^ D1) (fun py => ((encPY py).length + 1) ^ D1) :=
    ComputableInO.fst' h_pre
  have h_inp : ComputableInO
      (fun py : List Bool × List Bool => (dropFrame (condUniversalTMProgram py.1 py.2)).map eBit)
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
        (Universal.decodeDesc (unframe (condUniversalTMProgram py.1 py.2)),
          (dropFrame (condUniversalTMProgram py.1 py.2)).map eBit, t py.2.length))
      encPY Universal.eIn T_arg T_arg :=
    h_d.prod (h_inp.prod h_t)
  have h_univ := Universal.computableInO_universal_nlogn.comp h_arg
  have h_both := (ComputableInO.snd encBits encBits).prod h_univ
  have hnz_poly : ComputableInPolyTime (fun n : ℕ => n != 0) encUnary encBool := by
    have hbeq := ComputableInPolyTime.unary_beq (α := ℕ) (input := encUnary)
      ComputableInPolyTime.id' (.const 0)
    rw [show (fun n : ℕ => n != 0) = fun n : ℕ => !decide (n = 0) from
      funext fun n => by cases n <;> rfl]
    exact ComputableInPolyTime.bool_not.comp hbeq
  have hmap_poly : ComputableInPolyTime (fun l : List ℕ => l.map (· != 0))
      (encList encUnary) encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.id' (encIn := encList encUnary))
        (hnz_poly.comp (ComputableInPolyTime.snd (encList encUnary) encUnary)))
  let postFn : List Bool × (List ℕ × Bool) → List Bool := fun q =>
    let bits := q.2.1.map (· != 0)
    if q.2.2 && ((bits == [true]) || (bits == [false])) then
      encQuantumCircuit (det2Circuit q.1 true (bits == [true]))
    else encQuantumCircuit (det2Circuit q.1 false false)
  have hpost_poly : ComputableInPolyTime postFn (encPair encBits Universal.eOut) encBits := by
    let encQ := encPair encBits Universal.eOut
    have hq1 : ComputableInPolyTime (fun q : List Bool × (List ℕ × Bool) => q.1) encQ encBits :=
      ComputableInPolyTime.fst encBits Universal.eOut
    have hq2 : ComputableInPolyTime (fun q : List Bool × (List ℕ × Bool) => q.2)
        encQ Universal.eOut :=
      ComputableInPolyTime.snd encBits Universal.eOut
    have hbits : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × Bool) => q.2.1.map (· != 0)) encQ encBits :=
      hmap_poly.comp ((ComputableInPolyTime.fst (encList encUnary) encBool).comp hq2)
    have hhalt : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × Bool) => q.2.2) encQ encBool :=
      (ComputableInPolyTime.snd (encList encUnary) encBool).comp hq2
    have hlist_eq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
      by_cases h : a = b <;> simp [h]
    have htrue : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × Bool) => q.2.1.map (· != 0) == [true]) encQ encBool := by
      rw [show (fun q : List Bool × (List ℕ × Bool) => q.2.1.map (· != 0) == [true]) =
        fun q => decide (q.2.1.map (· != 0) = [true]) from funext fun q => hlist_eq _ _]
      exact hbits.decide_eq' (.const [true])
    have hfalse : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × Bool) => q.2.1.map (· != 0) == [false]) encQ encBool := by
      rw [show (fun q : List Bool × (List ℕ × Bool) => q.2.1.map (· != 0) == [false]) =
        fun q => decide (q.2.1.map (· != 0) = [false]) from funext fun q => hlist_eq _ _]
      exact hbits.decide_eq' (.const [false])
    have hor : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × Bool) =>
          (q.2.1.map (· != 0) == [true]) || (q.2.1.map (· != 0) == [false])) encQ encBool :=
      ComputableInPolyTime.bool_or.comp (htrue.prod hfalse)
    have hand : ComputableInPolyTime
        (fun q : List Bool × (List ℕ × Bool) =>
          q.2.2 && ((q.2.1.map (· != 0) == [true]) || (q.2.1.map (· != 0) == [false])))
        encQ encBool :=
      ComputableInPolyTime.bool_and.comp (hhalt.prod hor)
    have hc1 := (ComputableInPolyTime.of_eq (f := encQuantumCircuit) (encOut := encBits)
      fun _ => rfl).comp (computableInPolyTime_det2Circuit hq1 (.const true) htrue)
    have hc0 := (ComputableInPolyTime.of_eq (f := encQuantumCircuit) (encOut := encBits)
      fun _ => rfl).comp (computableInPolyTime_det2Circuit hq1 (.const false) (.const false))
    exact ComputableInPolyTime.ite' hand hc1 hc0
  obtain ⟨D3, h_post⟩ := qComputableInO_of_polyTime hpost_poly
  have h_all := h_post.comp h_both
  obtain ⟨c_all, ⟨k_tm, State, _, tm, htm⟩, -⟩ := h_all
  obtain ⟨c_arg, -, harg_len⟩ := h_arg
  obtain ⟨c_both, -, hboth_len⟩ := h_both
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := qCondHdr tm
  let D12 := D1 + 1
  let B0 := 2 * c2 + 4
  let C_arg := 2 * B0 ^ D1 + B0 + 1
  let C_in := c_arg * (C_arg + 1)
  let C_univ := (C_in + 3) ^ 6 + C_in + 1
  let C_both := c_both * (B0 + C_arg + C_univ + 1)
  let D_sim := (D12 * 6 + 2) * (D3 + 1)
  let D_max := max d2 D_sim
  let C_sim := c_all * ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) + 1
  let C_max := max C2 C_sim
  let c_max := max c2 hdr.length
  refine ⟨c_max, C_max, D_max, fun L x => ?_⟩
  by_cases htop : icTimeBounded L t x = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨k, hk_eq⟩ := Option.ne_none_iff_exists'.mp htop
  change icTimeBounded L t x = ↑k at hk_eq
  by_cases hk_big : x.length + c2 ≤ k
  · calc QicTimeBounded L (fun n => C_max * (t n + x.length + 1) ^ D_max) x
        ≤ x.length + c2 := hlen L t x C_max D_max (le_max_left _ _) (le_max_left _ _) ht
      _ ≤ k := by exact_mod_cast hk_big
      _ ≤ k + c_max := by exact_mod_cast Nat.le_add_right k c_max
      _ = icTimeBounded L t x + ↑c_max := by rw [hk_eq]
  · have hk_lt : k < x.length + c2 := Nat.lt_of_not_ge hk_big
    obtain ⟨P, hPlen_le, hPcons, hPx⟩ := icTimeBounded_le_natCast_iff.mp (le_of_eq hk_eq)
    have hPlen : P.length ≤ x.length + c2 := hPlen_le.trans (le_of_lt hk_lt)
    let Q := hdr ++ P
    have htime_bound (y : List Bool) :
        c_all * (((encPY (P, y)).length + (T_arg (P, y) +
          ((Universal.eIn (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
            (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length +
            (Universal.descLen (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
              listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2) ^ 6 *
              ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1))))) +
          ((encPair encBits Universal.eOut
            (y, Universal.universal (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length))).length + 1) ^ D3 +
            1) ≤
          C_max * (t y.length + x.length + 1) ^ D_max := by
      let N := t y.length + x.length + 1
      have hN_pos : 1 ≤ N := by omega
      have hy_t : y.length + 1 ≤ t y.length := ht y.length
      have hpy_len : (encPY (P, y)).length + 1 ≤ B0 * N := by
        simp only [encPY, encPair_apply, encBits_apply, List.length_append, length_frame, B0, N]
        nlinarith [hy_t, hPlen]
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
      have hein_le : (Universal.eIn
          (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
            (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length ≤
          C_in * N ^ D12 := by
        have h1 := harg_len (P, y)
        have h2 : T_arg (P, y) + 1 ≤ (C_arg + 1) * N ^ D12 := by
          have h1N : 1 ≤ N ^ D12 := Nat.one_le_pow _ _ hN_pos
          nlinarith
        exact h1.trans ((Nat.mul_le_mul_left c_arg h2).trans_eq (by dsimp [C_in]; ring))
      have hdesc_le : Universal.descLen
          (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) ≤ C_in * N ^ D12 := by
        have h1 : Universal.descLen
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) ≤
            (Universal.eIn
              (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
                (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length := by
          simp only [Universal.descLen, Universal.eIn, length_encPair]
          omega
        exact h1.trans hein_le
      have hlmax : listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) ≤ 1 := by
        refine listMax_le fun n hn => ?_
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
        cases b <;> decide
      have hlog_le : (t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1) ≤ N ^ 2 := by
        have h1 : Nat.log 2 (t y.length + 1) < t y.length + 1 := Nat.log_lt_self 2 (by omega)
        have h2 : Nat.log 2 (t y.length + 1) + 1 ≤ N := by dsimp [N]; omega
        have h3 : t y.length + 1 ≤ N := by dsimp [N]; omega
        nlinarith
      have huniv_term :
          (Universal.eIn
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length +
          (Universal.descLen (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
            listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2) ^ 6 *
            ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)) ≤
            C_univ * N ^ (D12 * 6 + 2) := by
        have hbase : Universal.descLen
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
            listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2 ≤
            (C_in + 3) * N ^ D12 := by
          have h1N : 1 ≤ N ^ D12 := Nat.one_le_pow _ _ hN_pos
          nlinarith
        have hpow6 : (Universal.descLen
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
            listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2) ^ 6 ≤
            (C_in + 3) ^ 6 * N ^ (D12 * 6) := by
          refine (Nat.pow_le_pow_left hbase 6).trans ?_
          rw [Nat.mul_pow, ← Nat.pow_mul]
        have hmul := Nat.mul_le_mul hpow6 hlog_le
        have hpow_eq : N ^ (D12 * 6) * N ^ 2 = N ^ (D12 * 6 + 2) := by rw [← Nat.pow_add]
        have hein2 : (Universal.eIn
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length ≤
            C_in * N ^ (D12 * 6 + 2) :=
          hein_le.trans (Nat.mul_le_mul_left C_in (Nat.pow_le_pow_right hN_pos (by omega)))
        calc _ ≤ C_in * N ^ (D12 * 6 + 2) + ((C_in + 3) ^ 6 * N ^ (D12 * 6)) * N ^ 2 :=
                Nat.add_le_add hein2 hmul
          _ = (C_in + (C_in + 3) ^ 6) * N ^ (D12 * 6 + 2) := by
                rw [Nat.mul_assoc ((C_in + 3) ^ 6), hpow_eq, ← Nat.add_mul]
          _ ≤ C_univ * N ^ (D12 * 6 + 2) :=
                Nat.mul_le_mul_right _ (by dsimp [C_univ]; omega)
      have hpre_all : (encPY (P, y)).length + (T_arg (P, y) +
          ((Universal.eIn
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length +
            (Universal.descLen (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
              listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2) ^ 6 *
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
          (y, Universal.universal
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length))).length + 1 ≤
          (C_both + 1) * N ^ (D12 * 6 + 2) := by
        have h1 := hboth_len (P, y)
        dsimp only at h1
        have h1N : 1 ≤ N ^ (D12 * 6 + 2) := Nat.one_le_pow _ _ hN_pos
        have hsum : (encPY (P, y)).length + (T_arg (P, y) +
            ((Universal.eIn
              (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
                (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length +
              (Universal.descLen (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
                listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2) ^ 6 *
                ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)))) + 1 ≤
            (B0 + C_arg + C_univ + 1) * N ^ (D12 * 6 + 2) :=
          (Nat.add_le_add hpre_all h1N).trans_eq
            ((Nat.add_mul (B0 + C_arg + C_univ) 1 _).trans (congrArg _ (Nat.one_mul _))).symm
        have h2' : (encPair encBits Universal.eOut
            (y, Universal.universal
              (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
                (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length))).length ≤
            C_both * N ^ (D12 * 6 + 2) :=
          (h1.trans (Nat.mul_le_mul_left c_both hsum)).trans_eq (Nat.mul_assoc _ _ _).symm
        exact (Nat.add_le_add h2' h1N).trans_eq
          ((Nat.add_mul C_both 1 _).trans (congrArg _ (Nat.one_mul _))).symm
      have hpost_pow : ((encPair encBits Universal.eOut
          (y, Universal.universal
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length))).length + 1) ^ D3 ≤
          (C_both + 1) ^ D3 * N ^ D_sim := by
        refine (Nat.pow_le_pow_left hboth_le D3).trans ?_
        rw [Nat.mul_pow, ← Nat.pow_mul]
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos ?_)
        have hmul_d : (D12 * 6 + 2) * D3 ≤ (D12 * 6 + 2) * (D3 + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)
        exact hmul_d
      have hD_le : D12 * 6 + 2 ≤ D_sim := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hpre_Dsim : (encPY (P, y)).length + (T_arg (P, y) +
          ((Universal.eIn
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length +
            (Universal.descLen (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
              listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2) ^ 6 *
              ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)))) ≤
          (B0 + C_arg + C_univ) * N ^ D_sim :=
        hpre_all.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos hD_le))
      have h1N : 1 ≤ N ^ D_sim := Nat.one_le_pow _ _ hN_pos
      have hsum2 : (encPY (P, y)).length + (T_arg (P, y) +
          ((Universal.eIn
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length +
            (Universal.descLen (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
              listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2) ^ 6 *
              ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)))) +
          ((encPair encBits Universal.eOut
            (y, Universal.universal
              (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
                (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length))).length + 1) ^ D3 +
            1 ≤
          ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_sim := by
        have hcalc : (B0 + C_arg + C_univ) * N ^ D_sim + (C_both + 1) ^ D3 * N ^ D_sim + 1 ≤
            ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_sim := by
          calc (B0 + C_arg + C_univ) * N ^ D_sim + (C_both + 1) ^ D3 * N ^ D_sim + 1
              ≤ (B0 + C_arg + C_univ) * N ^ D_sim + (C_both + 1) ^ D3 * N ^ D_sim + N ^ D_sim :=
                Nat.add_le_add_left h1N _
            _ = ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3) * N ^ D_sim + N ^ D_sim := by
                rw [← Nat.add_mul]
            _ = ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_sim := by
                rw [Nat.add_mul _ 1, Nat.one_mul]
        exact (Nat.add_le_add (Nat.add_le_add hpre_Dsim hpost_pow) le_rfl).trans hcalc
      have hsim_le : c_all * ((encPY (P, y)).length + (T_arg (P, y) +
          ((Universal.eIn (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
            (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)).length +
            (Universal.descLen (Universal.decodeDesc (unframe (condUniversalTMProgram P y))) +
              listMax id ((dropFrame (condUniversalTMProgram P y)).map eBit) + 2) ^ 6 *
              ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1)))) +
          ((encPair encBits Universal.eOut
            (y, Universal.universal (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length))).length + 1) ^ D3 +
            1) ≤ C_sim * N ^ D_sim := by
        calc _ ≤ c_all * (((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_sim) :=
                Nat.mul_le_mul_left c_all hsum2
          _ = (c_all * ((B0 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1)) * N ^ D_sim :=
                (Nat.mul_assoc _ _ _).symm
          _ ≤ C_sim * N ^ D_sim := Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact hsim_le.trans (Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right hN_pos (le_max_right _ _)))
    let resCircuit (y : List Bool) : QuantumCircuitDesc :=
      match evalInTime P t y with
      | some b => det2Circuit y true b
      | none => det2Circuit y false false
    have htm_run (y : List Bool) :
        ∃ s, tm.ComputesInTimeAndSpace (encPair encBits encBits (P, y))
          (encBits (encQuantumCircuit (resCircuit y)))
          (C_max * (t y.length + x.length + 1) ^ D_max) s := by
      have hc := htm (P, y)
      have heq_out :
          postFn (y, Universal.universal
            (Universal.decodeDesc (unframe (condUniversalTMProgram P y)),
              (dropFrame (condUniversalTMProgram P y)).map eBit, t y.length)) =
            encQuantumCircuit (resCircuit y) := by
        have hpair (p : List ℕ × Bool) :
            postFn (y, p) = encQuantumCircuit
              (match (match Option.map (List.map (· != 0))
                (if p.2 = true then some p.1 else none) with
                | some [true] => some true
                | some [false] => some false
                | _ => none) with
              | some b => det2Circuit y true b
              | none => det2Circuit y false false) := by
          rcases p with ⟨out, halted⟩
          dsimp only [postFn]
          cases halted
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none]
          · simp only [Bool.true_and]
            rcases out with _ | ⟨a, _ | ⟨b, l⟩⟩
            · simp
            · by_cases ha : a = 0
              · subst ha; simp
              · simp [bne_iff_ne.mpr ha]
            · simp
        dsimp only [resCircuit]
        rw [evalInTime_eq]
        dsimp only [condUniversalTMRunFor, Universal.universal]
        unfold universalTMRunFor Universal.Desc.runFor
        exact hpair _
      dsimp only [Function.comp_def] at hc
      rw [heq_out] at hc
      exact ⟨_, hc.1, hc.2.1.mono (htime_bound y), hc.2.2⟩
    have hgen_y (y : List Bool) :
        GeneratesCircuitWithinFor Q y (C_max * (t y.length + x.length + 1) ^ D_max)
          (resCircuit y) (max 2 y.length) := by
      obtain ⟨_, hcy⟩ := htm_run y
      refine ⟨encQuantumCircuit (resCircuit y), ?_, decodeQuantumCircuit?_enc _, ?_⟩
      · rw [condUniversalTMRunFor_qCondHdr]
        simpa [encBits_apply] using
          (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hcy.runFrom_of_le le_rfl)
      · dsimp only [resCircuit]
        cases evalInTime P t y <;> exact det2Circuit_wellFormed _ _ _
    have hcons : QuantumLConsistent L (fun n => C_max * (t n + x.length + 1) ^ D_max)
        (1 / 3) Q := by
      intro y
      refine ⟨resCircuit y, hgen_y y, ?_, ?_⟩
      · dsimp only [resCircuit]
        cases h_ev : evalInTime P t y with
        | some b =>
          left
          obtain ⟨hp0, _⟩ := det2Circuit_qubitProb y true b
          linarith
        | none =>
          right
          obtain ⟨hp0, _⟩ := det2Circuit_qubitProb y false false
          linarith
      · intro hknow
        dsimp only [resCircuit] at hknow ⊢
        cases h_ev : evalInTime P t y with
        | some b =>
          rw [h_ev] at hknow
          dsimp only at hknow ⊢
          obtain ⟨_, hp1⟩ := det2Circuit_qubitProb y true b
          have hcb : b = charBit L y := by
            have hiff := hPcons y b h_ev
            by_cases hyL : y ∈ L
            · rw [charBit_of_mem hyL]
              cases b
              · exact absurd (hiff.mpr hyL) Bool.false_ne_true
              · rfl
            · rw [charBit_of_not_mem hyL]
              cases b
              · rfl
              · exact absurd (hiff.mp rfl) hyL
          rw [← hcb]
          linarith
        | none =>
          exfalso
          rw [h_ev] at hknow
          dsimp only at hknow
          obtain ⟨hp0f, _⟩ := det2Circuit_qubitProb y false false
          have hpart := (det2Circuit y false false).qubitProb_true_add_false y
            (show 0 < (det2Circuit y false false).1 by simp [det2Circuit])
          linarith
    have hdec : QuantumDecides (fun n => C_max * (t n + x.length + 1) ^ D_max) (1 / 3) Q x := by
      refine ⟨resCircuit x, hgen_y x, ?_⟩
      obtain ⟨bx, hbx⟩ := Option.isSome_iff_exists.mp hPx
      dsimp only [resCircuit]
      rw [hbx]
      obtain ⟨hp0, _⟩ := det2Circuit_qubitProb x true bx
      linarith
    refine (QicTimeBounded_le_natCast_iff.mpr ⟨Q, 1 / 3, le_rfl, by norm_num, hcons, hdec⟩).trans ?_
    rw [show Q.length = hdr.length + P.length by simp [Q], hk_eq]
    exact_mod_cast show hdr.length + P.length ≤ k + c_max by dsimp only [c_max]; omega

end Papers.arxiv_2510_01953

