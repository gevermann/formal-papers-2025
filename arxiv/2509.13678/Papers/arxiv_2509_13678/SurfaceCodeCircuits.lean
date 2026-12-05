module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13678.SurfaceCodeParameters

import Mathlib.Tactic.FinCases

/-!
# Syndrome-Extraction Circuits and Hook-Error Safety

Formalizes the circuit-level syndrome-extraction portion of Section 4 (`simulation.tex:19-40`)
and Figures 5–6 (`xstab_ckt.tex`, `zstab_ckt.tex`) of Mayer et al., *Rare Event Simulation of
Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`), building on
`Papers.arxiv_2509_13678.SurfaceCodeParameters`:

- Elementary gate kinds (`CircuitGateKind`) and Pauli fault spaces (`CircuitGateFault`).
- Standard 40-gate syndrome-extraction circuit (`RotatedSC3Gate`, Figures 5–6 `\label{fig:xstab}`).
- Exact Clifford Pauli error propagation (`propagateRotatedSC3Fault`,
  `propagateRotatedSC3FaultPauli`, `propagateRotatedSC3Event`).
- Minimum-weight logical failure predicate (`CausesLogicalFailure`), full single-fault tolerance
  `rotatedSurfaceCode3_single_fault_correctable` across all 408 single-gate fault instances, and
  the hook-error counterexample `badXStabCircuit_hook_logical_failure`.
-/

public section

open scoped BigOperators Matrix
open Finset QuantumCoding QuantumInformation PaperLib.QuantumInformation

namespace Papers.arxiv_2509_13678

private lemma notMem_generatedBy_of_dot_one {H : Matrix (Fin 4) (Fin 9) (ZMod 2)}
    {v w : Fin 9 → ZMod 2} (hw : H *ᵥ w = 0) (hvw : v ⬝ᵥ w = 1) : v ∉ H.generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  rintro ⟨a, ha⟩
  have hdot : (a ᵥ* H) ⬝ᵥ w = v ⬝ᵥ w := congrArg (· ⬝ᵥ w) ha
  rw [← Matrix.dotProduct_mulVec, hw, dotProduct_zero, hvw] at hdot
  revert hdot; decide

private def vecOfNat (n m : ℕ) : Fin n → ZMod 2 := fun i ↦ if Nat.testBit m i.1 then 1 else 0
private def all512 (f : ℕ → Bool) : Bool :=
  (List.range 16).all fun q ↦ (List.range 32).all fun r ↦ f (32 * q + r)
private def any512 (f : ℕ → Bool) : Bool :=
  (List.range 16).any fun q ↦ (List.range 32).any fun r ↦ f (32 * q + r)

private lemma all512_spec {f : ℕ → Bool} (h : all512 f = true) {m : ℕ} (hm : m < 512) :
    f m = true := by
  have h1 := List.all_eq_true.mp h (m / 32) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 32) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod] at h2

private lemma any512_spec {f : ℕ → Bool} (h : any512 f = true) :
    ∃ m : ℕ, m < 512 ∧ f m = true := by
  simp only [any512, List.any_eq_true, List.mem_range] at h
  obtain ⟨q, _, r, _, hfr⟩ := h; exact ⟨32 * q + r, by omega, hfr⟩

private lemma exists_vecOfNat9 (v : Fin 9 → ZMod 2) : ∃ m : ℕ, m < 512 ∧ vecOfNat 9 m = v := by
  have hall : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ZMod 2),
      let w : Fin 9 → ZMod 2 := ![x0, x1, x2, x3, x4, x5, x6, x7, x8]
      let m : ℕ := ∑ j : Fin 9, if w j = 1 then 2 ^ j.1 else 0
      m < 512 ∧ vecOfNat 9 m = w := by decide
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] := by ext j; fin_cases j <;> rfl
  have h := hall (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
  exact ⟨_, h.1, hv ▸ h.2⟩

/-! ### 3. Syndrome-extraction circuits & hook-error safety (`simulation.tex:19-40`, Figs. 5–6) -/

section SyndromeExtractionCircuits

/-- Elementary gate kinds in CSS syndrome-extraction circuits (`simulation.tex`, Figures 5–6). -/
inductive CircuitGateKind : Type
  | prepPlus | prepZero | measX | measZ | cnot
  deriving DecidableEq, Repr

instance : Fintype CircuitGateKind where
  elems := {.prepPlus, .prepZero, .measX, .measZ, .cnot}
  complete k := by cases k <;> simp

instance : Nonempty CircuitGateKind := ⟨.prepPlus⟩

/-- Non-identity Pauli fault space for each gate kind: 3 single-qubit Pauli errors on 1-qubit
gates and 15 two-qubit Pauli errors `(control, target)` on `cnot`. -/
@[expose] def CircuitGateFault : CircuitGateKind → Type
  | .prepPlus | .prepZero | .measX | .measZ => {p : SinglePauli // p ≠ .I}
  | .cnot => {p : SinglePauli × SinglePauli // p ≠ (.I, .I)}

instance (k : CircuitGateKind) : DecidableEq (CircuitGateFault k) := match k with
  | .prepPlus | .prepZero | .measX | .measZ => inferInstanceAs (DecidableEq {p : SinglePauli // p ≠
    .I})
  | .cnot => inferInstanceAs (DecidableEq {p : SinglePauli × SinglePauli // p ≠ (.I, .I)})

instance (k : CircuitGateKind) : Fintype (CircuitGateFault k) := match k with
  | .prepPlus | .prepZero | .measX | .measZ => inferInstanceAs (Fintype {p : SinglePauli // p ≠ .I})
  | .cnot => inferInstanceAs (Fintype {p : SinglePauli × SinglePauli // p ≠ (.I, .I)})

instance (k : CircuitGateKind) : Nonempty (CircuitGateFault k) := match k with
  | .prepPlus | .prepZero | .measX | .measZ => ⟨⟨.X, by decide⟩⟩
  | .cnot => ⟨⟨(.X, .I), by decide⟩⟩

theorem card_circuitGateFault_prepPlus : Fintype.card (CircuitGateFault .prepPlus) = 3 := by decide
theorem card_circuitGateFault_prepZero : Fintype.card (CircuitGateFault .prepZero) = 3 := by decide
theorem card_circuitGateFault_measX : Fintype.card (CircuitGateFault .measX) = 3 := by decide
theorem card_circuitGateFault_measZ : Fintype.card (CircuitGateFault .measZ) = 3 := by decide
theorem card_circuitGateFault_cnot : Fintype.card (CircuitGateFault .cnot) = 15 := by decide

/-- The 40 gates in one round of syndrome extraction on `rotatedSurfaceCode3`
(`simulation.tex:19-27`, Figures 5–6): two weight-4 `X`-plaquettes (6 gates each), two weight-2
`X`-checks (4 gates each), two weight-4 `Z`-plaquettes (6 gates each), and two weight-2 `Z`-checks
(4 gates each). -/
inductive RotatedSC3Gate : Type
  | xPlaqPrep (idx : Fin 2) | xPlaqCnot (idx : Fin 2) (step : Fin 4) | xPlaqMeas (idx : Fin 2)
  | xBdyPrep (idx : Fin 2) | xBdyCnot (idx : Fin 2) (step : Fin 2) | xBdyMeas (idx : Fin 2)
  | zPlaqPrep (idx : Fin 2) | zPlaqCnot (idx : Fin 2) (step : Fin 4) | zPlaqMeas (idx : Fin 2)
  | zBdyPrep (idx : Fin 2) | zBdyCnot (idx : Fin 2) (step : Fin 2) | zBdyMeas (idx : Fin 2)
  deriving DecidableEq, Repr

/-- Gate operation kind of each gate in `RotatedSC3Gate`. -/
@[expose] def RotatedSC3Gate.kind : RotatedSC3Gate → CircuitGateKind
  | .xPlaqPrep _ | .xBdyPrep _ => .prepPlus
  | .zPlaqPrep _ | .zBdyPrep _ => .prepZero
  | .xPlaqMeas _ | .xBdyMeas _ => .measX
  | .zPlaqMeas _ | .zBdyMeas _ => .measZ
  | .xPlaqCnot _ _ | .xBdyCnot _ _ | .zPlaqCnot _ _ | .zBdyCnot _ _ => .cnot

/-- Explicit list of all 40 gates in one syndrome-extraction round on `rotatedSurfaceCode3`. -/
@[expose] def rotatedSC3GateList : List RotatedSC3Gate :=
  [.xPlaqPrep 0, .xPlaqCnot 0 0, .xPlaqCnot 0 1, .xPlaqCnot 0 2, .xPlaqCnot 0 3, .xPlaqMeas 0,
   .xPlaqPrep 1, .xPlaqCnot 1 0, .xPlaqCnot 1 1, .xPlaqCnot 1 2, .xPlaqCnot 1 3, .xPlaqMeas 1,
   .xBdyPrep 0, .xBdyCnot 0 0, .xBdyCnot 0 1, .xBdyMeas 0,
   .xBdyPrep 1, .xBdyCnot 1 0, .xBdyCnot 1 1, .xBdyMeas 1,
   .zPlaqPrep 0, .zPlaqCnot 0 0, .zPlaqCnot 0 1, .zPlaqCnot 0 2, .zPlaqCnot 0 3, .zPlaqMeas 0,
   .zPlaqPrep 1, .zPlaqCnot 1 0, .zPlaqCnot 1 1, .zPlaqCnot 1 2, .zPlaqCnot 1 3, .zPlaqMeas 1,
   .zBdyPrep 0, .zBdyCnot 0 0, .zBdyCnot 0 1, .zBdyMeas 0,
   .zBdyPrep 1, .zBdyCnot 1 0, .zBdyCnot 1 1, .zBdyMeas 1]

instance : Fintype RotatedSC3Gate where
  elems := ⟨rotatedSC3GateList, by decide⟩
  complete g := by
    rcases g with i | ⟨i, s⟩ | i | i | ⟨i, s⟩ | i | i | ⟨i, s⟩ | i | i | ⟨i, s⟩ | i <;>
      fin_cases i <;> first | decide | (fin_cases s <;> decide)

instance : Nonempty RotatedSC3Gate := ⟨.xPlaqPrep 0⟩

theorem card_rotatedSC3Gate : Fintype.card RotatedSC3Gate = 40 := rfl
theorem total_single_faults_rotatedSC3 :
    (∑ g : RotatedSC3Gate, Fintype.card (CircuitGateFault g.kind)) = 408 := by decide

/-- Data-qubit CNOT schedule `NW → NE → SW → SE` for weight-4 `X`-plaquettes (`Fig. 5`). -/
@[expose] def xPlaqSchedule : Fin 2 → List (Fin 9) | 0 => [1, 2, 4, 5] | 1 => [3, 4, 6, 7]
/-- Data-qubit CNOT schedule for weight-2 boundary `X`-checks. -/
@[expose] def xBdySchedule : Fin 2 → List (Fin 9) | 0 => [0, 1] | 1 => [7, 8]
/-- Data-qubit CNOT schedule `NW → SW → NE → SE` for weight-4 `Z`-plaquettes (`Fig. 6`). -/
@[expose] def zPlaqSchedule : Fin 2 → List (Fin 9) | 0 => [0, 3, 1, 4] | 1 => [4, 7, 5, 8]
/-- Data-qubit CNOT schedule for weight-2 boundary `Z`-checks. -/
@[expose] def zBdySchedule : Fin 2 → List (Fin 9) | 0 => [2, 5] | 1 => [3, 6]

/-- Propagate a `prepPlus` ancilla Pauli fault through an `X`-check CNOT schedule `qs`. -/
@[expose] def propagateXCheckPrep (qs : List (Fin 9)) (p : SinglePauli) :
    (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) := (fun q ↦ if q ∈ qs then p.xBit else 0, 0)

/-- Propagate a `cnot` fault `(ancilla, data)` at step `s` through an `X`-check CNOT schedule
`qs`. -/
@[expose] def propagateXCheckCnot (qs : List (Fin 9)) (s : ℕ)
    (pq : SinglePauli × SinglePauli) : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  match qs[s]? with
  | none => (0, 0)
  | some q₀ =>
    (fun q ↦ (if q = q₀ then pq.2.xBit else 0) +
        (if q ∈ qs.drop (s + 1) then pq.1.xBit else 0),
     fun q ↦ if q = q₀ then pq.2.zBit else 0)

/-- Out-of-bounds steps produce zero error in `propagateXCheckCnot`. -/
@[simp] theorem propagateXCheckCnot_of_length_le {qs : List (Fin 9)} {s : ℕ}
    {pq : SinglePauli × SinglePauli} (hs : qs.length ≤ s) :
    propagateXCheckCnot qs s pq = (0, 0) := by
  rw [propagateXCheckCnot, List.getElem?_eq_none hs]

/-- Propagate a `prepZero` ancilla Pauli fault through a `Z`-check CNOT schedule `qs`. -/
@[expose] def propagateZCheckPrep (qs : List (Fin 9)) (p : SinglePauli) :
    (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) := (0, fun q ↦ if q ∈ qs then p.zBit else 0)

/-- Propagate a `cnot` fault `(data, ancilla)` at step `s` through a `Z`-check CNOT schedule
`qs`. -/
@[expose] def propagateZCheckCnot (qs : List (Fin 9)) (s : ℕ)
    (pq : SinglePauli × SinglePauli) : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  match qs[s]? with
  | none => (0, 0)
  | some q₀ =>
    (fun q ↦ if q = q₀ then pq.1.xBit else 0,
     fun q ↦ (if q = q₀ then pq.1.zBit else 0) +
        (if q ∈ qs.drop (s + 1) then pq.2.zBit else 0))

/-- Out-of-bounds steps produce zero error in `propagateZCheckCnot`. -/
@[simp] theorem propagateZCheckCnot_of_length_le {qs : List (Fin 9)} {s : ℕ}
    {pq : SinglePauli × SinglePauli} (hs : qs.length ≤ s) :
    propagateZCheckCnot qs s pq = (0, 0) := by
  rw [propagateZCheckCnot, List.getElem?_eq_none hs]

/-- Exact data-qubit `(eX, eZ)` Pauli error produced at the end of a syndrome-extraction round
by a single fault `f` on gate `g : RotatedSC3Gate`. -/
@[expose] def propagateRotatedSC3Fault (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  match g, f with
  | .xPlaqPrep idx, ⟨p, _⟩ => propagateXCheckPrep (xPlaqSchedule idx) p
  | .xPlaqCnot idx step, ⟨pq, _⟩ => propagateXCheckCnot (xPlaqSchedule idx) step.1 pq
  | .xPlaqMeas _, _ => (0, 0)
  | .xBdyPrep idx, ⟨p, _⟩ => propagateXCheckPrep (xBdySchedule idx) p
  | .xBdyCnot idx step, ⟨pq, _⟩ => propagateXCheckCnot (xBdySchedule idx) step.1 pq
  | .xBdyMeas _, _ => (0, 0)
  | .zPlaqPrep idx, ⟨p, _⟩ => propagateZCheckPrep (zPlaqSchedule idx) p
  | .zPlaqCnot idx step, ⟨pq, _⟩ => propagateZCheckCnot (zPlaqSchedule idx) step.1 pq
  | .zPlaqMeas _, _ => (0, 0)
  | .zBdyPrep idx, ⟨p, _⟩ => propagateZCheckPrep (zBdySchedule idx) p
  | .zBdyCnot idx step, ⟨pq, _⟩ => propagateZCheckCnot (zBdySchedule idx) step.1 pq
  | .zBdyMeas _, _ => (0, 0)

/-- Canonical `QuantumInformation.PauliString` representation of the data-qubit error produced by
a single fault `f` on gate `g : RotatedSC3Gate`. -/
@[expose] def propagateRotatedSC3FaultPauli (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) : PauliString (Fin 9) :=
  pauliOfXZ (propagateRotatedSC3Fault g f).1 (propagateRotatedSC3Fault g f).2

theorem propagateRotatedSC3FaultPauli_def (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    propagateRotatedSC3FaultPauli g f =
      pauliOfXZ (propagateRotatedSC3Fault g f).1 (propagateRotatedSC3Fault g f).2 := rfl

@[simp]
theorem pauliXPart_propagateRotatedSC3FaultPauli (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    pauliXPart (propagateRotatedSC3FaultPauli g f) = (propagateRotatedSC3Fault g f).1 :=
  pauliXPart_pauliOfXZ _ _

@[simp]
theorem pauliZPart_propagateRotatedSC3FaultPauli (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    pauliZPart (propagateRotatedSC3FaultPauli g f) = (propagateRotatedSC3Fault g f).2 :=
  pauliZPart_pauliOfXZ _ _

/-- Accumulated GF(2) data-qubit Pauli error `(eX, eZ)` over a circuit fault configuration
`E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)`. -/
@[expose] def propagateRotatedSC3Event
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)) :
    (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  (∑ x ∈ E.pairs, (propagateRotatedSC3Fault x.1 x.2).1,
   ∑ x ∈ E.pairs, (propagateRotatedSC3Fault x.1 x.2).2)

theorem propagateRotatedSC3Event_def
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)) :
    propagateRotatedSC3Event E =
      (∑ x ∈ E.pairs, (propagateRotatedSC3Fault x.1 x.2).1,
       ∑ x ∈ E.pairs, (propagateRotatedSC3Fault x.1 x.2).2) := rfl

@[simp] theorem propagateRotatedSC3Event_singleton (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    propagateRotatedSC3Event ⟨{⟨g, f⟩}, fun _ _ _ h1 h2 ↦ by
      simp only [Finset.mem_singleton, Sigma.mk.inj_iff] at h1 h2
      exact eq_of_heq (h1.2.trans h2.2.symm)⟩ = propagateRotatedSC3Fault g f := by
  simp [propagateRotatedSC3Event]

/-- Minimum-weight syndrome-compatible `X`-correction predicate on `C`. -/
@[expose] def IsMinWeightXCorrection {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (eX cX : Q → ZMod 2) : Prop :=
  C.xSyndrome cX = C.xSyndrome eX ∧
    ∀ c' : Q → ZMod 2, C.xSyndrome c' = C.xSyndrome eX → hammingNorm cX ≤ hammingNorm c'

/-- Minimum-weight syndrome-compatible `Z`-correction predicate on `C`. -/
@[expose] def IsMinWeightZCorrection {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (eZ cZ : Q → ZMod 2) : Prop :=
  C.zSyndrome cZ = C.zSyndrome eZ ∧
    ∀ c' : Q → ZMod 2, C.zSyndrome c' = C.zSyndrome eZ → hammingNorm cZ ≤ hammingNorm c'

/-- Error pair `(eX, eZ)` causes a logical failure under minimum-weight decoding of `C` when some
minimum-weight syndrome-compatible correction leaves a non-trivial logical `X` or `Z` residual
error. -/
@[expose] def CausesLogicalFailure {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (eX eZ : Q → ZMod 2) : Prop :=
  (∃ cX, IsMinWeightXCorrection C eX cX ∧ eX + cX ∉ C.xStabilizerCode) ∨
  (∃ cZ, IsMinWeightZCorrection C eZ cZ ∧ eZ + cZ ∉ C.zStabilizerCode)

/-- Adding `X`- and `Z`-stabilizers does not change whether `(eX, eZ)` causes a logical failure. -/
theorem causesLogicalFailure_add_stabilizer {Q C_X C_Z : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {eX eZ sX sZ : Q → ZMod 2} (hsX : sX ∈ C.xStabilizerCode) (hsZ : sZ ∈ C.zStabilizerCode) :
    CausesLogicalFailure C (eX + sX) (eZ + sZ) ↔ CausesLogicalFailure C eX eZ := by
  have hsynX : C.xSyndrome (eX + sX) = C.xSyndrome eX := by
    rw [CSSCode.xSyndrome_add, (CSSCode.mem_xNormalizerCode_iff_xSyndrome C sX).mp
      (hC.xStabilizerCode_le_xNormalizerCode hsX), add_zero]
  have hsynZ : C.zSyndrome (eZ + sZ) = C.zSyndrome eZ := by
    rw [CSSCode.zSyndrome_add, (CSSCode.mem_zNormalizerCode_iff_zSyndrome C sZ).mp
      (hC.zStabilizerCode_le_zNormalizerCode hsZ), add_zero]
  have hx_mem : ∀ cX, (eX + sX) + cX ∈ C.xStabilizerCode ↔ eX + cX ∈ C.xStabilizerCode := by
    intro cX; rw [add_right_comm eX sX cX]
    exact ⟨fun h ↦ by simpa using C.xStabilizerCode.sub_mem h hsX,
      fun h ↦ C.xStabilizerCode.add_mem h hsX⟩
  have hz_mem : ∀ cZ, (eZ + sZ) + cZ ∈ C.zStabilizerCode ↔ eZ + cZ ∈ C.zStabilizerCode := by
    intro cZ; rw [add_right_comm eZ sZ cZ]
    exact ⟨fun h ↦ by simpa using C.zStabilizerCode.sub_mem h hsZ,
      fun h ↦ C.zStabilizerCode.add_mem h hsZ⟩
  simp only [CausesLogicalFailure, IsMinWeightXCorrection, IsMinWeightZCorrection,
    hsynX, hsynZ, hx_mem, hz_mem]

private lemma zmod2_add_eq_sub {Q : Type*} (u v : Q → ZMod 2) : u + v = u - v := by
  ext i; simp only [Pi.add_apply, Pi.sub_apply]
  generalize u i = a; generalize v i = b; fin_cases a <;> fin_cases b <;> decide

/-- Any error pair `(eX, eZ)` of weight strictly below half the CSS distance is correctable. -/
theorem not_causesLogicalFailure_of_two_mul_lt_dist {Q C_X C_Z : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z} {eX eZ : Q → ZMod 2}
    (hX : 2 * (hammingNorm eX : ℕ∞) < C.xDistENat)
    (hZ : 2 * (hammingNorm eZ : ℕ∞) < C.zDistENat) :
    ¬ CausesLogicalFailure C eX eZ := by
  rintro (⟨cX, ⟨hsynX, hminX⟩, hnotX⟩ | ⟨cZ, ⟨hsynZ, hminZ⟩, hnotZ⟩)
  · have hcX_le : 2 * (hammingNorm cX : ℕ∞) < C.xDistENat :=
      lt_of_le_of_lt (by gcongr; exact hminX eX rfl) hX
    exact hnotX (zmod2_add_eq_sub eX cX ▸
      CSSCode.two_mul_hammingNorm_lt_zDistENat_implies_mem_zStabilizerCode
        (C := ⟨C.hZ, C.hX⟩) hsynX.symm hX hcX_le)
  · have hcZ_le : 2 * (hammingNorm cZ : ℕ∞) < C.zDistENat :=
      lt_of_le_of_lt (by gcongr; exact hminZ eZ rfl) hZ
    exact hnotZ (zmod2_add_eq_sub eZ cZ ▸
      CSSCode.two_mul_hammingNorm_lt_zDistENat_implies_mem_zStabilizerCode hsynZ.symm hZ hcZ_le)

/-- Every single-qubit error pair `(eX, eZ)` (`hammingNorm ≤ 1`) is correctable on
`rotatedSurfaceCode3` (`d = 3`). -/
theorem not_causesLogicalFailure_of_weight_le_one {eX eZ : Fin 9 → ZMod 2}
    (hX : hammingNorm eX ≤ 1) (hZ : hammingNorm eZ ≤ 1) :
    ¬ CausesLogicalFailure rotatedSurfaceCode3 eX eZ := by
  have hk : 0 < rotatedSurfaceCode3.logicalDim := by
    rw [rotatedSurfaceCode3_logicalDim]; exact Nat.one_pos
  have hdist : min rotatedSurfaceCode3.xDist rotatedSurfaceCode3.zDist = 3 :=
    rotatedSurfaceCode3_dist
  have hx_ge : (3 : ℕ∞) ≤ rotatedSurfaceCode3.xDistENat := by
    rw [CSSCode.xDistENat_eq_coe_xDist (CSSCode.xDistENat_ne_top_of_logicalDim_pos hk)]
    exact Nat.cast_le.mpr (le_trans (le_of_eq hdist.symm) (min_le_left _ _))
  have hz_ge : (3 : ℕ∞) ≤ rotatedSurfaceCode3.zDistENat := by
    rw [CSSCode.zDistENat_eq_coe_zDist (CSSCode.zDistENat_ne_top_of_logicalDim_pos hk)]
    exact Nat.cast_le.mpr (le_trans (le_of_eq hdist.symm) (min_le_right _ _))
  have hlt23 : ∀ w : ℕ, w ≤ 1 → (2 : ℕ∞) * (w : ℕ∞) < 3 := fun w hw ↦ by
    have hw' : (w : ℕ∞) ≤ 1 := Nat.cast_le.mpr hw
    calc (2 : ℕ∞) * (w : ℕ∞) ≤ 2 * 1 := by gcongr
      _ < 3 := by decide
  exact not_causesLogicalFailure_of_two_mul_lt_dist
    (lt_of_lt_of_le (hlt23 _ hX) hx_ge) (lt_of_lt_of_le (hlt23 _ hZ) hz_ge)

private def noLogicalFailure (Hcheck Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2))
    (e : Fin 9 → ZMod 2) : Bool :=
  all512 fun mc ↦
    let c := vecOfNat 9 mc
    !(decide (Hcheck *ᵥ c = Hcheck *ᵥ e)) ||
      (any512 fun mc' ↦
        let c' := vecOfNat 9 mc'
        decide (Hcheck *ᵥ c' = Hcheck *ᵥ e) && decide (hammingNorm c' < hammingNorm c)) ||
      ((List.range 16).any fun a ↦ decide (vecOfNat 4 a ᵥ* Hstab = e + c))

private lemma not_exists_minWeight_of_noLogicalFailure
    {Hcheck Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2)} {e : Fin 9 → ZMod 2}
    (h : noLogicalFailure Hcheck Hstab e = true) :
    ¬ ∃ c, (Hcheck *ᵥ c = Hcheck *ᵥ e ∧
        ∀ c', Hcheck *ᵥ c' = Hcheck *ᵥ e → hammingNorm c ≤ hammingNorm c') ∧
      e + c ∉ Hstab.generatedBy := by
  rintro ⟨c, ⟨hsyn, hmin⟩, hnot⟩
  obtain ⟨mc, hmc, rfl⟩ := exists_vecOfNat9 c
  have hrow := all512_spec h hmc
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    List.mem_range, decide_eq_true_eq] at hrow
  rcases hrow with (hsyn_ne | hany) | ⟨a, _, ha⟩
  · exact absurd hsyn hsyn_ne
  · obtain ⟨mc', _, hband⟩ := any512_spec hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
    exact absurd (hmin (vecOfNat 9 mc') hband.1) (not_le_of_gt hband.2)
  · exact hnot ((Matrix.mem_generatedBy_iff (G := Hstab)).mpr ⟨vecOfNat 4 a, ha⟩)

private def isGoodError (Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2))
    (h1 h2 e : Fin 9 → ZMod 2) : Bool :=
  decide (hammingNorm e ≤ 1) || decide (e = h1) || decide (e = h2) ||
    (List.finRange 4).any fun j ↦ decide (hammingNorm (e + Hstab.row j) ≤ 1)

private lemma not_causes_of_isGood {Hcheck Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2)}
    (h1 h2 : Fin 9 → ZMod 2) (hf1 : noLogicalFailure Hcheck Hstab h1 = true)
    (hf2 : noLogicalFailure Hcheck Hstab h2 = true)
    (hsafe : ∀ e : Fin 9 → ZMod 2, hammingNorm e ≤ 1 →
      ¬ ∃ c, (Hcheck *ᵥ c = Hcheck *ᵥ e ∧
          ∀ c', Hcheck *ᵥ c' = Hcheck *ᵥ e → hammingNorm c ≤ hammingNorm c') ∧
        e + c ∉ Hstab.generatedBy)
    (hcomm : ∀ j : Fin 4, Hcheck *ᵥ Hstab.row j = 0)
    {e : Fin 9 → ZMod 2} (h : isGoodError Hstab h1 h2 e = true) :
    ¬ ∃ c, (Hcheck *ᵥ c = Hcheck *ᵥ e ∧
        ∀ c', Hcheck *ᵥ c' = Hcheck *ᵥ e → hammingNorm c ≤ hammingNorm c') ∧
      e + c ∉ Hstab.generatedBy := by
  simp only [isGoodError, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and] at h
  rcases h with ((hw | rfl) | rfl) | ⟨j, hj⟩
  · exact hsafe e hw
  · exact not_exists_minWeight_of_noLogicalFailure hf1
  · exact not_exists_minWeight_of_noLogicalFailure hf2
  · have hsyn : Hcheck *ᵥ (e + Hstab.row j) = Hcheck *ᵥ e := by
      rw [Matrix.mulVec_add, hcomm j, add_zero]
    rintro ⟨c, hc, hnot⟩
    refine hsafe (e + Hstab.row j) hj ⟨c, hsyn ▸ hc, fun hmem ↦ hnot ?_⟩
    rw [add_right_comm e (Hstab.row j) c] at hmem
    simpa using Hstab.generatedBy.sub_mem hmem (Hstab.row_mem_generatedBy j)

private def faultRes (g : RotatedSC3Gate) (p : SinglePauli) (pq : SinglePauli × SinglePauli) :
    (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  match g with
  | .xPlaqPrep idx => propagateXCheckPrep (xPlaqSchedule idx) p
  | .xPlaqCnot idx step => propagateXCheckCnot (xPlaqSchedule idx) step.1 pq
  | .xPlaqMeas _ => (0, 0)
  | .xBdyPrep idx => propagateXCheckPrep (xBdySchedule idx) p
  | .xBdyCnot idx step => propagateXCheckCnot (xBdySchedule idx) step.1 pq
  | .xBdyMeas _ => (0, 0)
  | .zPlaqPrep idx => propagateZCheckPrep (zPlaqSchedule idx) p
  | .zPlaqCnot idx step => propagateZCheckCnot (zPlaqSchedule idx) step.1 pq
  | .zPlaqMeas _ => (0, 0)
  | .zBdyPrep idx => propagateZCheckPrep (zBdySchedule idx) p
  | .zBdyCnot idx step => propagateZCheckCnot (zBdySchedule idx) step.1 pq
  | .zBdyMeas _ => (0, 0)

/-- **Single-fault tolerance of the 40-gate rotated surface code syndrome-extraction circuit**:
every single-gate fault `(g, f)` across all 40 gates (`408` total fault instances) produces a
data-qubit error pair `(eX, eZ)` that causes no logical failure under minimum-weight decoding. -/
theorem rotatedSurfaceCode3_single_fault_correctable (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    let (eX, eZ) := propagateRotatedSC3Fault g f
    ¬ CausesLogicalFailure rotatedSurfaceCode3 eX eZ := by
  let hx0 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 1, 1, 0, 0, 0]
  let hx1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 0]
  let hz0 : Fin 9 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 0, 0, 0]
  let hz1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 1, 0, 0, 1]
  let singlePaulis : List SinglePauli := [.I, .X, .Z, .Y]
  let ok (res : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)) : Bool :=
    isGoodError rotatedSurfaceCode3HX hx0 hx1 res.1 &&
      isGoodError rotatedSurfaceCode3HZ hz0 hz1 res.2
  have hall : rotatedSC3GateList.all (fun g' ↦
      match g' with
      | .xPlaqPrep _ | .xBdyPrep _ | .zPlaqPrep _ | .zBdyPrep _
      | .xPlaqMeas _ | .xBdyMeas _ | .zPlaqMeas _ | .zBdyMeas _ =>
        singlePaulis.all fun p ↦ ok (faultRes g' p (.I, .I))
      | .xPlaqCnot _ _ | .xBdyCnot _ _ | .zPlaqCnot _ _ | .zBdyCnot _ _ =>
        singlePaulis.all fun a ↦ singlePaulis.all fun b ↦ ok (faultRes g' .I (a, b))) =
      true := by decide
  have hok : ok (propagateRotatedSC3Fault g f) = true := by
    have hgate := List.all_eq_true.mp hall g (Fintype.complete g)
    have hmem : ∀ p : SinglePauli, p ∈ singlePaulis := fun p ↦ by cases p <;> decide
    cases g with
    | xPlaqPrep _ | xBdyPrep _ | zPlaqPrep _ | zBdyPrep _
    | xPlaqMeas _ | xBdyMeas _ | zPlaqMeas _ | zBdyMeas _ =>
      exact List.all_eq_true.mp hgate f.1 (hmem f.1)
    | xPlaqCnot _ _ | xBdyCnot _ _ | zPlaqCnot _ _ | zBdyCnot _ _ =>
      exact List.all_eq_true.mp
        (List.all_eq_true.mp hgate f.1.1 (hmem f.1.1)) f.1.2 (hmem f.1.2)
  obtain ⟨hgoodX, hgoodZ⟩ := (Bool.and_eq_true _ _).mp hok
  have h0 : hammingNorm (0 : Fin 9 → ZMod 2) ≤ 1 := by decide
  rintro (hx | hz)
  · exact not_causes_of_isGood hx0 hx1 (by decide) (by decide)
      (fun e he h ↦ not_causesLogicalFailure_of_weight_le_one he h0 (Or.inl h))
      (fun j ↦ (CSSCode.mem_xNormalizerCode_iff _ _).mp
        (rotatedSurfaceCode3_commutes.xStabilizerCode_le_xNormalizerCode
          (rotatedSurfaceCode3.hX.row_mem_generatedBy j)))
      hgoodX hx
  · exact not_causes_of_isGood hz0 hz1 (by decide) (by decide)
      (fun e he h ↦ not_causesLogicalFailure_of_weight_le_one h0 he (Or.inr h))
      (fun k ↦ (CSSCode.mem_zNormalizerCode_iff _ _).mp
        (rotatedSurfaceCode3_commutes.zStabilizerCode_le_zNormalizerCode
          (rotatedSurfaceCode3.hZ.row_mem_generatedBy k)))
      hgoodZ hz

/-- Reversed CNOT schedule `NW → SW → NE → SE` on plaquette `X₀ = (1, 2, 4, 5)` (`[1, 4, 2, 5]`),
which violates hook-error safety. -/
@[expose] def badX0Schedule : List (Fin 9) := [1, 4, 2, 5]

/-- Single CNOT fault `(X, I)` on the second CNOT (`SW = 4`) of `badX0Schedule`. -/
@[expose] def badX0CnotFault : CircuitGateFault .cnot := ⟨(.X, .I), by decide⟩

/-- **Hook-error counterexample (`simulation.tex:19-21`, Fig. 5)**: reversing the CNOT schedule on
plaquette `X₀ = (1, 2, 4, 5)` to `NW → SW → NE → SE` (`[1, 4, 2, 5]`) causes a single CNOT fault
`(X, I)` on the second CNOT to propagate to the vertical hook error `X_{\{2, 5\}}`, which decodes
under minimum-weight decoding to the weight-1 error `X_8` and induces the nontrivial logical `X`
failure `X_{\{2, 5, 8\}}`. -/
theorem badXStabCircuit_hook_logical_failure :
    let (eX, eZ) := propagateXCheckCnot badX0Schedule 1 badX0CnotFault.1
    eX = CSSCode.ofSupport {2, 5} ∧ eZ = 0 ∧
    IsMinWeightXCorrection rotatedSurfaceCode3 eX (CSSCode.ofSupport {8}) ∧
    eX + CSSCode.ofSupport {8} = CSSCode.ofSupport {2, 5, 8} ∧
    CSSCode.ofSupport ({2, 5, 8} : Finset (Fin 9)) ∈
      (rotatedSurfaceCode3.xNormalizerCode : Set (Fin 9 → ZMod 2)) \
        rotatedSurfaceCode3.xStabilizerCode ∧
    CausesLogicalFailure rotatedSurfaceCode3 eX eZ := by
  dsimp only
  set e := propagateXCheckCnot badX0Schedule 1 badX0CnotFault.1
  have heX : e.1 = CSSCode.ofSupport {2, 5} := by ext q; fin_cases q <;> decide
  have heZ : e.2 = 0 := by ext q; fin_cases q <;> decide
  have hsyn : rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {8}) =
      rotatedSurfaceCode3.xSyndrome e.1 := by rw [heX]; ext k; fin_cases k <;> decide
  have hmin : ∀ c' : Fin 9 → ZMod 2,
      rotatedSurfaceCode3.xSyndrome c' = rotatedSurfaceCode3.xSyndrome e.1 →
      hammingNorm (CSSCode.ofSupport ({8} : Finset (Fin 9))) ≤ hammingNorm c' := by
    intro c' hc'
    rw [show hammingNorm (CSSCode.ofSupport ({8} : Finset (Fin 9))) = 1 by decide]
    by_contra hlt
    have hc0 : c' = 0 := by by_contra hnz; have := hammingNorm_pos_iff.mpr hnz; omega
    rw [hc0, heX] at hc'
    exact (by decide : rotatedSurfaceCode3.xSyndrome (0 : Fin 9 → ZMod 2) ≠
      rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {2, 5})) hc'
  have hisMin : IsMinWeightXCorrection rotatedSurfaceCode3 e.1 (CSSCode.ofSupport {8}) :=
    ⟨hsyn, hmin⟩
  have hsum : e.1 + CSSCode.ofSupport {8} = CSSCode.ofSupport {2, 5, 8} := by
    rw [heX]; ext q; fin_cases q <;> decide
  have hnorm : CSSCode.ofSupport ({2, 5, 8} : Finset (Fin 9)) ∈
      rotatedSurfaceCode3.xNormalizerCode := by
    rw [CSSCode.mem_xNormalizerCode_iff]; ext k; fin_cases k <;> decide
  have hnotStab : CSSCode.ofSupport ({2, 5, 8} : Finset (Fin 9)) ∉
      rotatedSurfaceCode3.xStabilizerCode :=
    notMem_generatedBy_of_dot_one
      ((CSSCode.mem_zNormalizerCode_iff _ _).mp rotatedSurfaceCode3LogicalZ_mem_zNormalizerCode)
      (by decide)
  exact ⟨heX, heZ, hisMin, hsum, ⟨hnorm, hnotStab⟩,
    Or.inl ⟨CSSCode.ofSupport {8}, hisMin, hsum ▸ hnotStab⟩⟩

end SyndromeExtractionCircuits
end Papers.arxiv_2509_13678
