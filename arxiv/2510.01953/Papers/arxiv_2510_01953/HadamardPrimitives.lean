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

public import Papers.arxiv_2510_01953.UniversalQSim

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TM Output-Length Bounds, Register Enlargement, and Controlled-Hadamard Primitives

This module establishes:
1. Exact linear output-length bounds (`out.length ≤ t`) for `condUniversalTMRunFor` and
   `GeneratesCircuitWithinFor` (`U.1 ≤ t` and `U.2.length ≤ t`).
2. Marginal preservation when embedding a smaller circuit into a larger register (`U.1 ≤ W`).
3. Hadamard commutation, flip-invariant measurement preservation, and correctness of the
   `cHadamardGates ctrl t a = cswap ++ H[a] ++ cswap` controlled-Hadamard gadget over
   `{H, NOT, CNOT, Toffoli}`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum
open Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: Output-Length Bounds for `condUniversalTMRunFor` & `encQuantumCircuit` -/

/-- A program halting in `t` steps on `universalTM` emits at most `t` bits. -/
theorem length_le_of_mem_universalTMRunFor {p out : List Bool} {t : ℕ}
    (h : out ∈ universalTMRunFor p t) : out.length ≤ t := by
  obtain ⟨u, hsim, rfl⟩ := mem_universalTMRunFor_iff.mp h
  have hinv := (Universal.inv_iterate (Universal.decodeDesc (unframe p))
    ((dropFrame p).map Universal.eBit) t).2.1
  have hu : (Universal.simulate (Universal.decodeDesc (unframe p))
      ((dropFrame p).map Universal.eBit) t).1 = u :=
    congrArg Prod.fst hsim
  rw [List.length_map, ← hu]
  exact hinv

/-- A program halting in `t` steps on `condUniversalTM` emits at most `t` bits. -/
theorem length_le_of_mem_condUniversalTMRunFor {P y out : List Bool} {t : ℕ}
    (h : out ∈ condUniversalTMRunFor P y t) : out.length ≤ t :=
  length_le_of_mem_universalTMRunFor h

/-- Any quantum circuit width `U.1` is at most `(encQuantumCircuit U).length`. -/
theorem width_le_length_encQuantumCircuit (U : QuantumCircuitDesc) :
    U.1 ≤ (encQuantumCircuit U).length := by
  have h1 := length_le_encPair_left encUnary (encList encGateCode) U
  simp only [encUnary_apply, List.length_replicate] at h1
  omega

/-- Any quantum circuit gate list length `U.2.length` is at most `(encQuantumCircuit U).length`.
-/
theorem gates_length_le_length_encQuantumCircuit (U : QuantumCircuitDesc) :
    U.2.length ≤ (encQuantumCircuit U).length :=
  (length_le_length_encList encGateCode U.2).trans
    (length_le_encPair_right encUnary (encList encGateCode) U)

/-- A circuit generated within `t` steps of `condUniversalTM` has `U.1 ≤ t` and `U.2.length ≤ t`.
-/
theorem circuit_bounds_of_generatesCircuitWithinFor {P y : List Bool} {t : ℕ}
    {U : QuantumCircuitDesc} {req : ℕ} (h : GeneratesCircuitWithinFor P y t U req) :
    U.1 ≤ t ∧ U.2.length ≤ t := by
  obtain ⟨out, hout, hdec, _⟩ := h
  have hlen := length_le_of_mem_condUniversalTMRunFor hout
  have henc := eq_encQuantumCircuit_of_decodeQuantumCircuit? hdec
  rw [henc] at hlen
  exact ⟨(width_le_length_encQuantumCircuit U).trans hlen,
    (gates_length_le_length_encQuantumCircuit U).trans hlen⟩

/-! ### Section 2: Register Enlargement & Hadamard / `cHadamard` Primitives -/

/-- Running a well-formed circuit `U` inside a larger register `W ≥ U.1` preserves all single-qubit
marginals `U.qubitProb y i b` whenever `y.length ≤ U.1` and `i < U.1`. -/
theorem qubitProb_eq_patternProb_of_le {U : QuantumCircuitDesc} {W req : ℕ} (hwf : U.WellFormed req)
    (hUW : U.1 ≤ W) (y : List Bool) {i : ℕ} (hi : i < U.1) (b : Bool) :
    patternProb W U.2 [(i, b)] y = U.qubitProb y i b := by
  have hwfU : ∀ g ∈ U.2, g.WellFormed U.1 := hwf.2.2
  have h0UW : 0 + U.1 ≤ W := by simpa using hUW
  have hshift : Circuit.ofCodes W U.2 =
      (Circuit.ofCodes U.1 U.2).mapWires (blockEmb 0 h0UW) := by
    have hz : U.2.map (GateCode.shift 0) = U.2 := List.map_id'' GateCode.shift_zero U.2
    conv_lhs => rw [← hz]
    exact Circuit.ofCodes_map_shift h0UW hwfU
  have hin : (inputState W y) ∘ blockEmb 0 h0UW = inputState U.1 y := by
    ext j
    simp [Quantum.inputState, blockEmb_apply_val]
  rw [QuantumCircuitDesc.qubitProb_eq]
  unfold patternProb
  rw [hshift, measureProb_patternAt_eq_sum, measureProb_patternAt_eq_sum]
  change ∑ z : Fin W → Bool, (if z ∈ patternAt W [(i, b)] then
      ‖(Circuit.eval ((Circuit.ofCodes U.1 U.2).mapWires (blockEmb 0 h0UW))
        (ket (inputState W y))).ofLp z‖ ^ 2 else 0) = _
  have hterm : ∀ z : Fin W → Bool,
      (if z ∈ patternAt W [(i, b)] then
        ‖(Circuit.eval ((Circuit.ofCodes U.1 U.2).mapWires (blockEmb 0 h0UW))
          (ket (inputState W y))).ofLp z‖ ^ 2 else 0) =
      if AgreeOff (blockEmb 0 h0UW) z (inputState W y) then
        if z ∘ blockEmb 0 h0UW ∈ patternAt U.1 [(i, b)] then
          ‖(Circuit.eval (Circuit.ofCodes U.1 U.2) (ket (inputState U.1 y))).ofLp
            (z ∘ blockEmb 0 h0UW)‖ ^ 2
        else 0
      else 0 := by
    intro z
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, hin]
    by_cases hagree : AgreeOff (blockEmb 0 h0UW) z (inputState W y)
    · have hiff : z ∈ patternAt W [(i, b)] ↔ z ∘ blockEmb 0 h0UW ∈ patternAt U.1 [(i, b)] := by
        have heq : blockEmb 0 h0UW ⟨i, hi⟩ = ⟨i, lt_of_lt_of_le hi hUW⟩ :=
          Fin.ext (by simp [blockEmb_apply_val])
        simp only [mem_patternAt, List.forall_mem_singleton,
          readBit_of_lt _ (lt_of_lt_of_le hi hUW), readBit_of_lt _ hi, hi,
          lt_of_lt_of_le hi hUW, true_and, Function.comp_apply, heq]
      by_cases hzpat : z ∘ blockEmb 0 h0UW ∈ patternAt U.1 [(i, b)]
      · have hzW : z ∈ patternAt W [(i, b)] := hiff.mpr hzpat
        simp [hagree, hzpat, hzW, ← Circuit.eval_ket_apply]
      · have hzW : z ∉ patternAt W [(i, b)] := fun h => hzpat (hiff.mp h)
        simp [hagree, hzpat, hzW]
    · simp [hagree]
  simp only [hterm]
  rw [sum_agreeOff_comp (blockEmb 0 h0UW) (inputState W y)
    (fun z => if z ∈ patternAt U.1 [(i, b)] then
      ‖(Circuit.eval (Circuit.ofCodes U.1 U.2) (ket (inputState U.1 y))).ofLp z‖ ^ 2 else 0)]
  rfl

/-- Explicit amplitude formula for applying a single Hadamard gate `H[a]` to state `ψ`. -/
theorem eval_ofCodes_hadamard_apply {m a : ℕ} (ha : a < m) (ψ : Qubits m) (y : Fin m → Bool) :
    (Circuit.eval (Circuit.ofCodes m [(true, a, [])]) ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y ⟨a, ha⟩ false) +
          (if y ⟨a, ha⟩ then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y ⟨a, ha⟩ true)) := by
  have hg : toPlacedGate? m (true, a, []) =
      some ⟨1, Gate.hadamard, ⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
    simp [toPlacedGate?, ha]
  simp only [Circuit.ofCodes, List.filterMap_cons, hg, List.filterMap_nil, Circuit.eval_cons,
    Circuit.eval_nil]
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec]
  simp only [dotProduct, PlacedGate.matrix_apply]
  have hcond : ∀ x : Fin m → Bool,
      (∀ j, (¬∃ i : Fin 1,
        (⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) i = j) → y j = x j) ↔
      ∃ c : Bool, x = Function.update y ⟨a, ha⟩ c := by
    intro x
    constructor
    · intro h
      refine ⟨x ⟨a, ha⟩, funext fun j => ?_⟩
      by_cases hj : j = ⟨a, ha⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        exact (h j (by rintro ⟨i, rfl⟩; exact hj (by rw [Subsingleton.elim i 0]; rfl))).symm
    · rintro ⟨c, rfl⟩ j hj
      have hjne : j ≠ ⟨a, ha⟩ := fun h => hj ⟨0, h.symm⟩
      rw [Function.update_of_ne hjne]
  have hsum : (∑ x : Fin m → Bool,
      (if ∀ j, (¬∃ i : Fin 1,
        (⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) i = j) → y j = x j
      then (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (y ∘ ⇑(⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m))
        (x ∘ ⇑(⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m))
      else 0) * ψ.ofLp x) =
      ∑ c : Bool,
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y ⟨a, ha⟩) (fun _ => c) * ψ.ofLp (Function.update y ⟨a, ha⟩ c) := by
    have hrhs : (∑ x : Fin m → Bool,
        (if ∀ j, (¬∃ i : Fin 1,
          (⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) i = j) → y j = x j
        then (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (y ∘ ⇑(⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m))
          (x ∘ ⇑(⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m))
        else 0) * ψ.ofLp x) =
        ∑ x ∈ Finset.univ.filter (fun x => ∃ c : Bool, x = Function.update y ⟨a, ha⟩ c),
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (y ∘ ⇑(⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m))
            (x ∘ ⇑(⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m)) *
              ψ.ofLp x := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcond x) fun _ _ => rfl
    rw [hrhs]
    refine Finset.sum_nbij' (fun x => x ⟨a, ha⟩) (fun c => Function.update y ⟨a, ha⟩ c)
      (fun _ _ => Finset.mem_univ _)
      (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, rfl⟩)
      (fun x hx => by
        obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hx).2
        simp)
      (fun c _ => by simp)
      (fun x hx => ?_)
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hx).2
    have hw0 : (⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) 0 =
        ⟨a, ha⟩ := rfl
    have h1 : y ∘ ⇑(⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) =
        fun _ => y ⟨a, ha⟩ := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have h2 : Function.update y ⟨a, ha⟩ c ∘
          ⇑(⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) =
        fun _ => c := funext fun i => by
      dsimp only [Function.comp_apply]
      rw [Subsingleton.elim i 0, hw0, Function.update_self]
    simp [h1, h2]
  rw [hsum, Fintype.sum_bool]
  simp only [Gate.hadamard_apply]
  cases y ⟨a, ha⟩ <;> simp <;> ring

private theorem readBit_update_eq {m a : ℕ} (ha : a < m) (y : Fin m → Bool) (c : Bool) (q : ℕ) :
    readBit (Function.update y ⟨a, ha⟩ c) q = if q = a then c else readBit y q := by
  by_cases hqa : q = a
  · subst hqa; simp [readBit_of_lt _ ha]
  · by_cases hqm : q < m
    · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm,
        Function.update_of_ne (fun h => hqa (congrArg Fin.val h)), ite_eq_right hqa]
    · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm), ite_eq_right hqa]

/-- A Hadamard gate on `a` commutes with any well-formed gate not touching `a`. -/
theorem Circuit.eval_hadamard_comm_gate {m a : ℕ} (ha : a < m) {g : GateCode}
    (hg : g.WellFormed m) (hneT : a ≠ g.target) (hneC : a ∉ g.controls) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m [g]) (Circuit.eval (Circuit.ofCodes m [(true, a, [])]) ψ) =
      Circuit.eval (Circuit.ofCodes m [(true, a, [])])
        (Circuit.eval (Circuit.ofCodes m [g]) ψ) := by
  ext y
  rcases g with ⟨_ | _, t, cs⟩
  · have hcl : IsClassical m [(false, t, cs)] := fun g' hg' => by
      rw [List.mem_singleton.mp hg']; exact ⟨rfl, hg⟩
    have ha_t : a ≠ t := by simpa [GateCode.target] using hneT
    have ha_cs : a ∉ cs := by simpa [GateCode.controls] using hneC
    rw [Circuit.eval_ofCodes_apply hcl, eval_ofCodes_hadamard_apply ha,
      eval_ofCodes_hadamard_apply ha, Circuit.eval_ofCodes_apply hcl,
      Circuit.eval_ofCodes_apply hcl]
    have hstep_eq : classicalUnrun [(false, t, cs)] y ⟨a, ha⟩ = y ⟨a, ha⟩ := by
      rw [← readBit_of_lt y ha, ← readBit_of_lt (classicalUnrun [(false, t, cs)] y) ha]
      exact readBit_classicalUnrun_of_forall_ne (m := m) (gs := [(false, t, cs)])
        (fun _ t' _ ht' => by
          simp only [List.mem_singleton, Prod.mk.injEq] at ht'
          rw [ht'.2.1]
          exact ha_t.symm) y
    have hstep_upd (c : Bool) :
        classicalUnrun [(false, t, cs)] (Function.update y ⟨a, ha⟩ c) =
          Function.update (classicalUnrun [(false, t, cs)] y) ⟨a, ha⟩ c := by
      simp only [classicalUnrun, List.foldr_cons, List.foldr_nil]
      refine funext_readBit fun q => ?_
      conv_lhs => rw [readBit_classicalStep]
      conv_rhs => rw [readBit_update_eq ha, readBit_classicalStep]
      rw [readBit_update_eq ha]
      by_cases hqt : q = t
      · subst hqt
        have hall : cs.all (readBit (Function.update y ⟨a, ha⟩ c)) = cs.all (readBit y) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine ⟨fun h r hr => ?_, fun h r hr => ?_⟩
          · have h1 := h r hr
            rwa [readBit_update_eq ha, ite_eq_right (fun hEq : r = a => ha_cs (hEq ▸ hr))] at h1
          · rw [readBit_update_eq ha, ite_eq_right (fun hEq : r = a => ha_cs (hEq ▸ hr))]
            exact h r hr
        simp [ha_t.symm, hall]
      · simp [hqt]
    rw [hstep_eq, hstep_upd false, hstep_upd true]
  · obtain ⟨ht, rfl⟩ := hg
    have hat : a ≠ t := by simpa [GateCode.target] using hneT
    have hf1 : Function.update (Function.update y ⟨t, ht⟩ false) ⟨a, ha⟩ false =
        Function.update (Function.update y ⟨a, ha⟩ false) ⟨t, ht⟩ false :=
      Function.update_comm (fun h => hat (congrArg Fin.val h).symm) _ _ _
    have hf2 : Function.update (Function.update y ⟨t, ht⟩ false) ⟨a, ha⟩ true =
        Function.update (Function.update y ⟨a, ha⟩ true) ⟨t, ht⟩ false :=
      Function.update_comm (fun h => hat (congrArg Fin.val h).symm) _ _ _
    have hf3 : Function.update (Function.update y ⟨t, ht⟩ true) ⟨a, ha⟩ false =
        Function.update (Function.update y ⟨a, ha⟩ false) ⟨t, ht⟩ true :=
      Function.update_comm (fun h => hat (congrArg Fin.val h).symm) _ _ _
    have hf4 : Function.update (Function.update y ⟨t, ht⟩ true) ⟨a, ha⟩ true =
        Function.update (Function.update y ⟨a, ha⟩ true) ⟨t, ht⟩ true :=
      Function.update_comm (fun h => hat (congrArg Fin.val h).symm) _ _ _
    rw [eval_ofCodes_hadamard_apply ht]
    conv_rhs => rw [eval_ofCodes_hadamard_apply ha]
    simp only [eval_ofCodes_hadamard_apply ha, eval_ofCodes_hadamard_apply ht]
    rw [Function.update_of_ne (fun h => hat (congrArg Fin.val h)),
      Function.update_of_ne (fun h => hat (congrArg Fin.val h)),
      Function.update_of_ne (fun h => hat (congrArg Fin.val h).symm),
      Function.update_of_ne (fun h => hat (congrArg Fin.val h).symm),
      hf1, hf2, hf3, hf4]
    cases y ⟨t, ht⟩ <;> cases y ⟨a, ha⟩ <;> simp <;> ring

/-- A Hadamard gate on `a` commutes with any well-formed gate list not touching `a`. -/
theorem Circuit.eval_hadamard_comm {m a : ℕ} (ha : a < m) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m ∧ a ≠ g.target ∧ a ∉ g.controls) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m gs) (Circuit.eval (Circuit.ofCodes m [(true, a, [])]) ψ) =
      Circuit.eval (Circuit.ofCodes m [(true, a, [])])
        (Circuit.eval (Circuit.ofCodes m gs) ψ) := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g gs ih =>
    have h1 := hgs g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.WellFormed m ∧ a ≠ g'.target ∧ a ∉ g'.controls :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    rw [show g :: gs = [g] ++ gs from rfl, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_append, Circuit.eval_hadamard_comm_gate ha h1.1 h1.2.1 h1.2.2 ψ, ih hrest]

private theorem norm_sq_add_sub_half (u v : ℂ) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u + v)‖ ^ 2 +
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u + -1 * v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hr : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ = ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_mul, hr, mul_pow, mul_pow, hs2,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
  ring

/-- Measuring any `a`-flip-invariant event after `H[a]` gives the same probability as measuring
before `H[a]`. -/
theorem measureProb_eval_hadamard_invariant {m a : ℕ} (ha : a < m) (ψ : Qubits m)
    (E : Finset (Fin m → Bool))
    (hE : ∀ y, Function.update y ⟨a, ha⟩ (!y ⟨a, ha⟩) ∈ E ↔ y ∈ E) :
    measureProb (Circuit.eval (Circuit.ofCodes m [(true, a, [])]) ψ) E = measureProb ψ E := by
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun y => Function.update y ⟨a, ha⟩ (!y ⟨a, ha⟩)
  have hflip_invol : ∀ y, flip (flip y) = y := by
    intro y
    ext j
    by_cases hj : j = ⟨a, ha⟩
    · subst hj; simp [flip]
    · simp [flip, hj]
  let φ := Circuit.eval (Circuit.ofCodes m [(true, a, [])]) ψ
  have hpair_lhs : 2 * measureProb φ E =
      ∑ y ∈ E, (‖φ.ofLp y‖ ^ 2 + ‖φ.ofLp (flip y)‖ ^ 2) := by
    rw [two_mul, measureProb]
    conv_rhs => rw [Finset.sum_add_distrib]
    congr 1
    exact (Finset.sum_nbij' flip flip (fun y hy => (hE y).mpr hy)
      (fun y hy => (hE y).mpr hy) (fun y _ => hflip_invol y)
      (fun y _ => hflip_invol y) (fun _ _ => rfl)).symm
  have hpair_rhs : 2 * measureProb ψ E =
      ∑ y ∈ E, (‖ψ.ofLp y‖ ^ 2 + ‖ψ.ofLp (flip y)‖ ^ 2) := by
    rw [two_mul, measureProb]
    conv_rhs => rw [Finset.sum_add_distrib]
    congr 1
    exact (Finset.sum_nbij' flip flip (fun y hy => (hE y).mpr hy)
      (fun y hy => (hE y).mpr hy) (fun y _ => hflip_invol y)
      (fun y _ => hflip_invol y) (fun _ _ => rfl)).symm
  have hpoint : ∀ y : Fin m → Bool,
      ‖φ.ofLp y‖ ^ 2 + ‖φ.ofLp (flip y)‖ ^ 2 = ‖ψ.ofLp y‖ ^ 2 + ‖ψ.ofLp (flip y)‖ ^ 2 := by
    intro y
    have hupd_f : Function.update (flip y) ⟨a, ha⟩ false = Function.update y ⟨a, ha⟩ false := by
      ext j; by_cases hj : j = ⟨a, ha⟩ <;> simp [flip, hj]
    have hupd_t : Function.update (flip y) ⟨a, ha⟩ true = Function.update y ⟨a, ha⟩ true := by
      ext j; by_cases hj : j = ⟨a, ha⟩ <;> simp [flip, hj]
    dsimp only [φ]
    rw [eval_ofCodes_hadamard_apply ha, eval_ofCodes_hadamard_apply ha, hupd_f, hupd_t]
    cases hy : y ⟨a, ha⟩
    · have hfl : flip y ⟨a, ha⟩ = true := by simp [flip, hy]
      have hfu : Function.update y ⟨a, ha⟩ false = y := by
        ext j; by_cases hj : j = ⟨a, ha⟩ <;> simp [hj, hy]
      have htu : Function.update y ⟨a, ha⟩ true = flip y := by
        ext j; by_cases hj : j = ⟨a, ha⟩ <;> simp [flip, hy, hj]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte, one_mul, hfu, htu]
      exact norm_sq_add_sub_half _ _
    · have hfl : flip y ⟨a, ha⟩ = false := by simp [flip, hy]
      have htu : Function.update y ⟨a, ha⟩ true = y := by
        ext j; by_cases hj : j = ⟨a, ha⟩ <;> simp [hj, hy]
      have hfu : Function.update y ⟨a, ha⟩ false = flip y := by
        ext j; by_cases hj : j = ⟨a, ha⟩ <;> simp [flip, hy, hj]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte, one_mul, hfu, htu]
      rw [add_comm (‖_‖ ^ 2) (‖_‖ ^ 2), add_comm (‖ψ.ofLp y‖ ^ 2) (‖ψ.ofLp (flip y)‖ ^ 2)]
      exact norm_sq_add_sub_half _ _
  have hsum_eq :
      ∑ y ∈ E, (‖φ.ofLp y‖ ^ 2 + ‖φ.ofLp (flip y)‖ ^ 2) =
        ∑ y ∈ E, (‖ψ.ofLp y‖ ^ 2 + ‖ψ.ofLp (flip y)‖ ^ 2) :=
    Finset.sum_congr rfl fun y _ => hpoint y
  linarith

/-- `patternAt m [(i, b)]` is invariant under flipping any qubit `a ≠ i`. -/
theorem patternAt_singleton_flip_invariant {m a i : ℕ} (ha : a < m) (hne : a ≠ i) (b : Bool)
    (y : Fin m → Bool) :
    Function.update y ⟨a, ha⟩ (!y ⟨a, ha⟩) ∈ patternAt m [(i, b)] ↔ y ∈ patternAt m [(i, b)] := by
  simp only [mem_patternAt, List.forall_mem_singleton, readBit_update_eq ha,
    ite_eq_right hne.symm]

/-- Controlled SWAP of qubits `t` and `a` controlled on `ctrl`, using 3 Toffoli gates. -/
@[expose] def cswapCodes (ctrl t a : ℕ) : List GateCode :=
  (swapWireCodes t a).map (addControl ctrl)

/-- Controlled Hadamard on `t` controlled by `ctrl`, using auxiliary qubit `a`
(`cswap ++ H[a] ++ cswap`). -/
@[expose] def cHadamardGates (ctrl t a : ℕ) : List GateCode :=
  cswapCodes ctrl t a ++ [(true, a, [])] ++ cswapCodes ctrl t a

@[simp] theorem length_cswapCodes (ctrl t a : ℕ) : (cswapCodes ctrl t a).length = 3 := rfl

@[simp] theorem length_cHadamardGates (ctrl t a : ℕ) : (cHadamardGates ctrl t a).length = 7 := rfl

theorem isClassical_cswapCodes {m ctrl t a : ℕ} (hc : ctrl < m) (ht : t < m) (ha : a < m)
    (hct : ctrl ≠ t) (hca : ctrl ≠ a) (hta : t ≠ a) :
    IsClassical m (cswapCodes ctrl t a) := by
  intro g hg
  simp only [cswapCodes, swapWireCodes, addControl, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    refine ⟨rfl, by simp, by simp [hct, hca, hta, hct.symm, hca.symm, hta.symm], ?_⟩ <;>
    intro i hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
    rcases hi with rfl | rfl | rfl <;> assumption

theorem wellFormed_cHadamardGates {m ctrl t a : ℕ} (hc : ctrl < m) (ht : t < m) (ha : a < m)
    (hct : ctrl ≠ t) (hca : ctrl ≠ a) (hta : t ≠ a) :
    ∀ g ∈ cHadamardGates ctrl t a, g.WellFormed m := by
  have hcl := isClassical_cswapCodes hc ht ha hct hca hta
  intro g hg
  simp only [cHadamardGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg | rfl) | hg
  · exact (hcl g hg).2
  · exact ⟨ha, rfl⟩
  · exact (hcl g hg).2

private theorem classicalUnrun_cswapCodes {m ctrl t a : ℕ} (hc : ctrl < m) (ht : t < m) (ha : a < m)
    (hct : ctrl ≠ t) (hca : ctrl ≠ a) (hta : t ≠ a) (y : Fin m → Bool) :
    classicalUnrun (cswapCodes ctrl t a) y =
      if y ⟨ctrl, hc⟩ then
        fun j => if j = ⟨t, ht⟩ then y ⟨a, ha⟩ else if j = ⟨a, ha⟩ then y ⟨t, ht⟩ else y j
      else y := by
  have hun := GateCode.classicalUnrun_addControl (gs := swapWireCodes t a) (c := ⟨ctrl, hc⟩)
    (fun b u cs hu => by
      simp only [swapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with h | h | h <;> cases h <;> simp [hct.symm, hca.symm]) y
  change classicalUnrun (cswapCodes ctrl t a) y = _ at hun
  rw [hun]
  split_ifs with hyc
  · refine funext_readBit fun q => ?_
    rw [classicalUnrun_eq_classicalRun_reverse,
      show (swapWireCodes t a).reverse = swapWireCodes t a from rfl]
    by_cases hqt : q = t
    · subst hqt
      rw [readBit_classicalRun_swapWireCodes hta ht ha, readBit_of_lt _ ht, readBit_of_lt _ ha]
      simp
    · by_cases hqa : q = a
      · subst hqa
        rw [swapWireCodes, classicalRun_cons, classicalRun_cons, classicalRun_cons,
          classicalRun_nil]
        simp only [readBit_classicalStep, GateCode.target, GateCode.controls, List.all_cons,
          List.all_nil, Bool.and_true, ht, ha, hta.symm, decide_true, decide_false,
          false_and, Bool.true_and, Bool.false_and, Bool.xor_false, and_self]
        have hne : (⟨q, ha⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hta (congrArg Fin.val h).symm
        simp only [readBit_of_lt _ ht, readBit_of_lt _ ha, hne, ite_eq_left]
        cases y ⟨t, ht⟩ <;> cases y ⟨q, ha⟩ <;> rfl
      · rw [readBit_classicalRun_swapWireCodes_of_ne hqt hqa]
        by_cases hqm : q < m
        · have hj1 : (⟨q, hqm⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hqt (congrArg Fin.val h)
          have hj2 : (⟨q, hqm⟩ : Fin m) ≠ ⟨a, ha⟩ := fun h => hqa (congrArg Fin.val h)
          rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm]
          simp [hj1, hj2]
        · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]
  · rfl

/-- When `ctrl = true` on the support of `ψ`, `cHadamardGates ctrl t a` acts as `H[t]`. -/
theorem eval_cHadamardGates_true {m ctrl t a : ℕ} (hc : ctrl < m) (ht : t < m) (ha : a < m)
    (hct : ctrl ≠ t) (hca : ctrl ≠ a) (hta : t ≠ a) (ψ : Qubits m)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y ⟨ctrl, hc⟩ = true) :
    Circuit.eval (Circuit.ofCodes m (cHadamardGates ctrl t a)) ψ =
      Circuit.eval (Circuit.ofCodes m [(true, t, [])]) ψ := by
  have hcl := isClassical_cswapCodes hc ht ha hct hca hta
  have hsw_true (y : Fin m → Bool) (hy : y ⟨ctrl, hc⟩ = true) :
      classicalUnrun (cswapCodes ctrl t a) y =
        fun j => if j = ⟨t, ht⟩ then y ⟨a, ha⟩ else if j = ⟨a, ha⟩ then y ⟨t, ht⟩ else y j := by
    rw [classicalUnrun_cswapCodes hc ht ha hct hca hta, hy, ite_eq_left rfl]
  have hsw_false (y : Fin m → Bool) (hy : y ⟨ctrl, hc⟩ = false) :
      classicalUnrun (cswapCodes ctrl t a) y = y := by
    rw [classicalUnrun_cswapCodes hc ht ha hct hca hta, hy]
    rfl
  ext y
  rw [cHadamardGates, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_ofCodes_apply hcl,
    eval_ofCodes_hadamard_apply ha, Circuit.eval_ofCodes_apply hcl,
    Circuit.eval_ofCodes_apply hcl, eval_ofCodes_hadamard_apply ht]
  by_cases hyc : y ⟨ctrl, hc⟩ = true
  · have hsw_c : classicalUnrun (cswapCodes ctrl t a) y ⟨ctrl, hc⟩ = true := by
      rw [hsw_true y hyc]
      simp [Fin.ext_iff, hct, hca, hyc]
    have hupd_f :
        classicalUnrun (cswapCodes ctrl t a)
          (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ false) =
        Function.update y ⟨t, ht⟩ false := by
      have hca' :
          (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ false) ⟨ctrl, hc⟩ =
            true := by
        rw [Function.update_of_ne (fun h => hca (congrArg Fin.val h))]; exact hsw_c
      rw [hsw_true _ hca', hsw_true y hyc]
      ext j
      by_cases hj1 : j = ⟨t, ht⟩
      · subst hj1
        simp [Function.update_self]
      · by_cases hj2 : j = ⟨a, ha⟩
        · subst hj2
          have hta' : (⟨t, ht⟩ : Fin m) ≠ ⟨a, ha⟩ := fun h => hta (congrArg Fin.val h)
          simp [hj1, hta', Function.update_of_ne]
        · simp [hj1, hj2]
    have hupd_t :
        classicalUnrun (cswapCodes ctrl t a)
          (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ true) =
        Function.update y ⟨t, ht⟩ true := by
      have hca' :
          (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ true) ⟨ctrl, hc⟩ =
            true := by
        rw [Function.update_of_ne (fun h => hca (congrArg Fin.val h))]; exact hsw_c
      rw [hsw_true _ hca', hsw_true y hyc]
      ext j
      by_cases hj1 : j = ⟨t, ht⟩
      · subst hj1
        simp [Function.update_self]
      · by_cases hj2 : j = ⟨a, ha⟩
        · subst hj2
          have hta' : (⟨t, ht⟩ : Fin m) ≠ ⟨a, ha⟩ := fun h => hta (congrArg Fin.val h)
          simp [hj1, hta', Function.update_of_ne]
        · simp [hj1, hj2]
    have hsw_a : classicalUnrun (cswapCodes ctrl t a) y ⟨a, ha⟩ = y ⟨t, ht⟩ := by
      rw [hsw_true y hyc]
      simp [Fin.ext_iff, hta.symm]
    rw [hsw_a, hupd_f, hupd_t]
  · have hycf : y ⟨ctrl, hc⟩ = false := Bool.eq_false_iff.mpr hyc
    have hsw_y := hsw_false y hycf
    have hupd_c (b : Bool) :
        (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ b) ⟨ctrl, hc⟩ =
          false := by
      rw [hsw_y, Function.update_of_ne (fun h => hca (congrArg Fin.val h)), hycf]
    have hsw_ub (b : Bool) :
        classicalUnrun (cswapCodes ctrl t a)
          (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ b) =
        Function.update y ⟨a, ha⟩ b := by
      rw [hsw_false _ (hupd_c b), hsw_y]
    have hz1 : ψ.ofLp (classicalUnrun (cswapCodes ctrl t a)
        (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ false)) = 0 := by
      rw [hsw_ub]
      by_contra hn
      have := hψ _ hn
      rw [Function.update_of_ne (fun h => hca (congrArg Fin.val h)), hycf] at this
      cases this
    have hz2 : ψ.ofLp (classicalUnrun (cswapCodes ctrl t a)
        (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ true)) = 0 := by
      rw [hsw_ub]
      by_contra hn
      have := hψ _ hn
      rw [Function.update_of_ne (fun h => hca (congrArg Fin.val h)), hycf] at this
      cases this
    have hz3 : ψ.ofLp (Function.update y ⟨t, ht⟩ false) = 0 := by
      by_contra hn
      have := hψ _ hn
      rw [Function.update_of_ne (fun h => hct (congrArg Fin.val h)), hycf] at this
      cases this
    have hz4 : ψ.ofLp (Function.update y ⟨t, ht⟩ true) = 0 := by
      by_contra hn
      have := hψ _ hn
      rw [Function.update_of_ne (fun h => hct (congrArg Fin.val h)), hycf] at this
      cases this
    rw [hz1, hz2, hz3, hz4]
    simp

/-- When `ctrl = false` on the support of `ψ`, `cHadamardGates ctrl t a` acts as `H[a]`. -/
theorem eval_cHadamardGates_false {m ctrl t a : ℕ} (hc : ctrl < m) (ht : t < m) (ha : a < m)
    (hct : ctrl ≠ t) (hca : ctrl ≠ a) (hta : t ≠ a) (ψ : Qubits m)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y ⟨ctrl, hc⟩ = false) :
    Circuit.eval (Circuit.ofCodes m (cHadamardGates ctrl t a)) ψ =
      Circuit.eval (Circuit.ofCodes m [(true, a, [])]) ψ := by
  have hcl := isClassical_cswapCodes hc ht ha hct hca hta
  have hsw_true (y : Fin m → Bool) (hy : y ⟨ctrl, hc⟩ = true) :
      classicalUnrun (cswapCodes ctrl t a) y =
        fun j => if j = ⟨t, ht⟩ then y ⟨a, ha⟩ else if j = ⟨a, ha⟩ then y ⟨t, ht⟩ else y j := by
    rw [classicalUnrun_cswapCodes hc ht ha hct hca hta, hy, ite_eq_left rfl]
  have hsw_false (y : Fin m → Bool) (hy : y ⟨ctrl, hc⟩ = false) :
      classicalUnrun (cswapCodes ctrl t a) y = y := by
    rw [classicalUnrun_cswapCodes hc ht ha hct hca hta, hy]
    rfl
  ext y
  rw [cHadamardGates, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_ofCodes_apply hcl,
    eval_ofCodes_hadamard_apply ha, Circuit.eval_ofCodes_apply hcl,
    Circuit.eval_ofCodes_apply hcl, eval_ofCodes_hadamard_apply ha]
  by_cases hyc : y ⟨ctrl, hc⟩ = false
  · have hsw_y := hsw_false y hyc
    have hupd_c (b : Bool) :
        (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ b) ⟨ctrl, hc⟩ =
          false := by
      rw [hsw_y, Function.update_of_ne (fun h => hca (congrArg Fin.val h)), hyc]
    have hsw_ub (b : Bool) :
        classicalUnrun (cswapCodes ctrl t a)
          (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ b) =
        Function.update y ⟨a, ha⟩ b := by
      rw [hsw_false _ (hupd_c b), hsw_y]
    rw [hsw_ub false, hsw_ub true, hsw_y]
  · have hyct : y ⟨ctrl, hc⟩ = true := Bool.eq_true_of_not_eq_false hyc
    have hsw_c : classicalUnrun (cswapCodes ctrl t a) y ⟨ctrl, hc⟩ = true := by
      rw [hsw_true y hyct]
      simp [Fin.ext_iff, hct, hca, hyct]
    have hsw_ub_c (b : Bool) :
        (classicalUnrun (cswapCodes ctrl t a)
          (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ b)) ⟨ctrl, hc⟩ =
          true := by
      have hc' : (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ b) ⟨ctrl, hc⟩ =
          true := by
        rw [Function.update_of_ne (fun h => hca (congrArg Fin.val h))]; exact hsw_c
      rw [hsw_true _ hc']
      simp [Fin.ext_iff, hct, hca, hsw_c]
    have hz1 : ψ.ofLp (classicalUnrun (cswapCodes ctrl t a)
        (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ false)) = 0 := by
      by_contra hn; have := hψ _ hn; rw [hsw_ub_c] at this; cases this
    have hz2 : ψ.ofLp (classicalUnrun (cswapCodes ctrl t a)
        (Function.update (classicalUnrun (cswapCodes ctrl t a) y) ⟨a, ha⟩ true)) = 0 := by
      by_contra hn; have := hψ _ hn; rw [hsw_ub_c] at this; cases this
    have hz3 : ψ.ofLp (Function.update y ⟨a, ha⟩ false) = 0 := by
      by_contra hn; have := hψ _ hn
      rw [Function.update_of_ne (fun h => hca (congrArg Fin.val h)), hyct] at this
      cases this
    have hz4 : ψ.ofLp (Function.update y ⟨a, ha⟩ true) = 0 := by
      by_contra hn; have := hψ _ hn
      rw [Function.update_of_ne (fun h => hca (congrArg Fin.val h)), hyct] at this
      cases this
    rw [hz1, hz2, hz3, hz4]
    simp

/-- Equation lemma for `cswapCodes`. -/
theorem cswapCodes_eq (ctrl t a : ℕ) :
    cswapCodes ctrl t a = (swapWireCodes t a).map (addControl ctrl) := rfl

/-- Equation lemma for `cHadamardGates`. -/
theorem cHadamardGates_eq (ctrl t a : ℕ) :
    cHadamardGates ctrl t a = cswapCodes ctrl t a ++ [(true, a, [])] ++ cswapCodes ctrl t a := rfl

end Papers.arxiv_2510_01953
