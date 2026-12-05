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

public import CslibFrontier.Computability.Circuit.Quantum.Output
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.BQP.Time
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Mathlib.Data.Nat.Factorization.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for "Formal Framework for Quantum Advantage"

This module defines the classical and quantum time-bounded Kolmogorov, distinguishing, and
instance complexity measures, together with `FAC`, queasiness (`Queasy`, `Δic`, `Ric`),
polynomial-time invertible reductions, `QSETH`, and `QCMA/poly`, built directly on
`CslibFrontier`'s universal multi-tape Turing machine (`universalTM` / `condUniversalTM`),
quantum circuit descriptions (`GateCode` / `Circuit.ofCodes`), and complexity classes
(`P`, `NP`, `coNP`, `BQP`, `BQTIME`, `SAT`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Quantum Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM
open DescriptionMethod

/-! ### Definition 1: Classical Kolmogorov complexity (`C` and `C^t`) -/

/-- Plain Kolmogorov complexity $C(x)$ of a binary string $x$ under `universalTM`. -/
noncomputable abbrev plainC (x : List Bool) : ℕ∞ :=
  Cslib.Kolmogorov.plain x

/-- Step-indexed time-bounded Kolmogorov complexity $C^t(x)$ for step budget `t : ℕ`. -/
noncomputable abbrev timeBoundedCAt (t : ℕ) (x : List Bool) : ℕ∞ :=
  Cslib.Kolmogorov.timeBoundedAt t x

/-- Time-bounded Kolmogorov complexity $C^t(x)$ for time bound `t : ℕ → ℕ` (Definition 1). -/
noncomputable abbrev timeBoundedC (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  Cslib.Kolmogorov.timeBounded t x

/-! ### Quantum circuit descriptions and probabilities -/

/-- A classical description `(w, gs)` of a quantum circuit on `w` qubits with gate list `gs`
over `{H, NOT, CNOT, Toffoli}`. -/
abbrev QuantumCircuitDesc := ℕ × List GateCode

/-- Well-formedness of a circuit description `U = (w, gs)` for an `n`-bit input/output register:
`w > 0`, `n ≤ w`, and every gate code is well-formed on `w` qubits. -/
@[expose] def QuantumCircuitDesc.WellFormed (n : ℕ) (U : QuantumCircuitDesc) : Prop :=
  0 < U.1 ∧ n ≤ U.1 ∧ ∀ g ∈ U.2, g.WellFormed U.1

instance (n : ℕ) (U : QuantumCircuitDesc) : Decidable (U.WellFormed n) := by
  unfold QuantumCircuitDesc.WellFormed
  infer_instance

/-- Canonical injective polynomial-time encoding of quantum circuit descriptions. -/
abbrev encQuantumCircuit : QuantumCircuitDesc ↪ List Bool :=
  encPair encUnary (encList encGateCode)

/-- Total polynomial-time decoder for `encQuantumCircuit`. -/
@[expose] def quantumCircuitDecoder : Decoder encQuantumCircuit :=
  Decoder.pair Decoder.unary
    (Decoder.list
      (Decoder.pair Decoder.bool (Decoder.pair Decoder.unary (Decoder.list Decoder.unary))))

/-- Exact parser for `encQuantumCircuit` returning `some U` iff `w = encQuantumCircuit U`. -/
@[expose] def decodeQuantumCircuit? (w : List Bool) : Option QuantumCircuitDesc :=
  if encQuantumCircuit (quantumCircuitDecoder.decode w) = w then
    some (quantumCircuitDecoder.decode w)
  else none

theorem decodeQuantumCircuit?_enc (U : QuantumCircuitDesc) :
    decodeQuantumCircuit? (encQuantumCircuit U) = some U := by
  unfold decodeQuantumCircuit?
  rw [quantumCircuitDecoder.decode_enc]
  simp

theorem eq_encQuantumCircuit_of_decodeQuantumCircuit? {w : List Bool} {U : QuantumCircuitDesc}
    (h : decodeQuantumCircuit? w = some U) :
    w = encQuantumCircuit U := by
  unfold decodeQuantumCircuit? at h
  split_ifs at h with heq
  · obtain rfl := Option.some.inj h
    exact heq.symm

@[fun_prop]
theorem computableInPolyTime_decodeQuantumCircuit? :
    ComputableInPolyTime decodeQuantumCircuit? encBits (encOption encQuantumCircuit) := by
  have hdec := quantumCircuitDecoder.computableInPolyTime
  have henc : ComputableInPolyTime
      (fun U : QuantumCircuitDesc => (encQuantumCircuit U : List Bool))
      encQuantumCircuit encBits :=
    ComputableInPolyTime.of_eq
      (f := fun U : QuantumCircuitDesc => encQuantumCircuit U) fun _ => rfl
  have heq : ComputableInPolyTime (fun w : List Bool =>
      decide (encQuantumCircuit (quantumCircuitDecoder.decode w) = w)) encBits encBool :=
    (henc.comp hdec).decide_eq' .id'
  have hfn : (fun w : List Bool =>
      if decide (encQuantumCircuit (quantumCircuitDecoder.decode w) = w) = true then
        some (quantumCircuitDecoder.decode w)
      else none) = decodeQuantumCircuit? := by
    funext w
    simp only [decodeQuantumCircuit?]
    split_ifs with h₁ h₂ h₂ <;> simp_all
  rw [← hfn]
  exact ComputableInPolyTime.ite' heq ((ComputableInPolyTime.optionSome _).comp hdec) (.const none)

/-- A quantum generator description `(outLen, (w, gs))` specifying a circuit on `w` qubits whose
first `outLen` qubits are measured to produce an output string. -/
abbrev QCOutputDesc := ℕ × QuantumCircuitDesc

/-- Canonical encoding of `QCOutputDesc`. -/
abbrev encQCOutputDesc : QCOutputDesc ↪ List Bool :=
  encPair encUnary encQuantumCircuit

/-- Exact parser for `encQCOutputDesc`. -/
@[expose] def decodeQCOutputDesc? (w : List Bool) : Option QCOutputDesc :=
  let d := Decoder.pair Decoder.unary quantumCircuitDecoder
  if encQCOutputDesc (d.decode w) = w then some (d.decode w) else none

theorem decodeQCOutputDesc?_enc (U : QCOutputDesc) :
    decodeQCOutputDesc? (encQCOutputDesc U) = some U := by
  have hdec := (Decoder.pair Decoder.unary quantumCircuitDecoder).decode_enc U
  change (if encQCOutputDesc ((Decoder.pair Decoder.unary quantumCircuitDecoder).decode
    (encQCOutputDesc U)) = encQCOutputDesc U then _ else none) = some U
  rw [hdec]
  simp

theorem eq_encQCOutputDesc_of_decodeQCOutputDesc? {w : List Bool} {U : QCOutputDesc}
    (h : decodeQCOutputDesc? w = some U) :
    w = encQCOutputDesc U := by
  unfold decodeQCOutputDesc? at h
  dsimp only at h
  split_ifs at h with heq
  · obtain rfl := Option.some.inj h
    exact heq.symm

@[fun_prop]
theorem computableInPolyTime_decodeQCOutputDesc? :
    ComputableInPolyTime decodeQCOutputDesc? encBits (encOption encQCOutputDesc) := by
  let d := Decoder.pair Decoder.unary quantumCircuitDecoder
  have hdec : ComputableInPolyTime d.decode encBits encQCOutputDesc := d.computableInPolyTime
  have henc : ComputableInPolyTime
      (fun U : QCOutputDesc => (encQCOutputDesc U : List Bool)) encQCOutputDesc encBits :=
    ComputableInPolyTime.of_eq (f := fun U : QCOutputDesc => encQCOutputDesc U) fun _ => rfl
  have heq : ComputableInPolyTime (fun w : List Bool =>
      decide (encQCOutputDesc (d.decode w) = w)) encBits encBool :=
    (henc.comp hdec).decide_eq' .id'
  have hfn : (fun w : List Bool =>
      if decide (encQCOutputDesc (d.decode w) = w) = true then some (d.decode w)
      else none) = decodeQCOutputDesc? := by
    funext w
    simp only [decodeQCOutputDesc?, d]
    split_ifs with h₁ h₂ h₂ <;> simp_all
  rw [← hfn]
  exact ComputableInPolyTime.ite' heq ((ComputableInPolyTime.optionSome _).comp hdec) (.const none)

/-- Probability that circuit `U = (w, gs)` started in `|0^w⟩` yields `x` upon measuring
its first `|x|` qubits. -/
@[expose] noncomputable def QuantumCircuitDesc.outputProb
    (U : QuantumCircuitDesc) (x : List Bool) : ℝ :=
  patternProb U.1 U.2 ((List.range x.length).zip x) []

/-- Probability that circuit `U = (w, gs)` started in `|y 0^{w - |y|}⟩` has qubit `0` in `1`. -/
@[expose] noncomputable def QuantumCircuitDesc.acceptProb
    (U : QuantumCircuitDesc) (y : List Bool) : ℝ :=
  Cslib.Quantum.acceptProb U.1 U.2 y

/-- Probability that circuit `U = (w, gs)` started in `|y 0^{w - |y|}⟩` has qubit `i` in bit `b`. -/
@[expose] noncomputable def QuantumCircuitDesc.qubitProb
    (U : QuantumCircuitDesc) (y : List Bool) (i : ℕ) (b : Bool) : ℝ :=
  patternProb U.1 U.2 [(i, b)] y

theorem QuantumCircuitDesc.outputProb_nonneg (U : QuantumCircuitDesc) (x : List Bool) :
    0 ≤ U.outputProb x :=
  patternProb_nonneg _ _ _ _

theorem QuantumCircuitDesc.qubitProb_true_add_false (U : QuantumCircuitDesc)
    (y : List Bool) {i : ℕ} (hi : i < U.1) :
    U.qubitProb y i false + U.qubitProb y i true = 1 := by
  unfold QuantumCircuitDesc.qubitProb
  simpa using (patternProb_partition U.2 [] hi y).symm

theorem QuantumCircuitDesc.acceptProb_eq_qubitProb (U : QuantumCircuitDesc) (y : List Bool)
    (h0 : 0 < U.1) : U.acceptProb y = U.qubitProb y 0 true := by
  unfold QuantumCircuitDesc.acceptProb QuantumCircuitDesc.qubitProb
  unfold Cslib.Quantum.acceptProb accepting Cslib.Quantum.patternProb
  congr 1
  ext z
  simp [mem_onesAt_iff, h0]

/-! ### Definition 2: Time-bounded quantum Kolmogorov complexity (`QC^{t,ε}`) -/

/-- `P` halts on `universalTM` within `t` steps and outputs an encoding of well-formed `U`
measuring `n` output qubits. -/
@[expose] def GeneratesCircuitWithin (P : List Bool) (t : ℕ)
    (U : QuantumCircuitDesc) (n : ℕ) : Prop :=
  ∃ out ∈ universalTMRunFor P t,
    decodeQCOutputDesc? out = some (n, U) ∧ U.WellFormed n

/-- Time-bounded Quantum Kolmogorov Complexity $QC^{t,\varepsilon}(x)$ (Definition 2). -/
noncomputable def QCTimeBounded (t : ℕ → ℕ) (ε : ℝ) (x : List Bool) : ℕ∞ :=
  ⨅ (P : List Bool) (_ : ∃ U, GeneratesCircuitWithin P (t x.length) U x.length ∧
    ε ≤ U.outputProb x), (P.length : ℕ∞)

theorem QCTimeBounded_le_natCast_iff {t : ℕ → ℕ} {ε : ℝ} {x : List Bool} {k : ℕ} :
    QCTimeBounded t ε x ≤ k ↔
      ∃ (P : List Bool) (U : QuantumCircuitDesc),
        P.length ≤ k ∧ GeneratesCircuitWithin P (t x.length) U x.length ∧ ε ≤ U.outputProb x := by
  unfold QCTimeBounded
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  constructor
  · rintro ⟨P, hP⟩
    rw [iInf_lt_iff] at hP
    obtain ⟨⟨U, hgen, hprob⟩, hlen⟩ := hP
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hlen
    exact ⟨P, U, hlen, hgen, hprob⟩
  · rintro ⟨P, U, hlen, hgen, hprob⟩
    refine ⟨P, iInf_lt_iff.mpr ⟨⟨U, hgen, hprob⟩, ?_⟩⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]
    exact hlen

theorem QCTimeBounded_anti_time {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) (ε : ℝ)
    (x : List Bool) : QCTimeBounded t₂ ε x ≤ QCTimeBounded t₁ ε x := by
  refine le_iInf fun P => le_iInf fun ⟨U, ⟨out, hout, hdec, hwf⟩, hprob⟩ => ?_
  refine iInf₂_le P ⟨U, ⟨out, universalTMRunFor_mono P (h _) hout, hdec, hwf⟩, hprob⟩

theorem QCTimeBounded_mono_eps {t : ℕ → ℕ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (x : List Bool) :
    QCTimeBounded t ε₁ x ≤ QCTimeBounded t ε₂ x :=
  le_iInf fun P => le_iInf fun ⟨U, hgen, hprob⟩ => iInf₂_le P ⟨U, hgen, h.trans hprob⟩

/-! ### Classical 3-valued execution and Distinguishing / Instance Complexity (Defs 3–6) -/

/-- Execute program `P` on input `y` for `t |y|` steps under `condUniversalTM`, interpreting
`[true]` as `some true`, `[false]` as `some false`, and timeout or any other output as `none` (`⊥`).
-/
@[expose] def evalInTime (P : List Bool) (t : ℕ → ℕ) (y : List Bool) : Option Bool :=
  match condUniversalTMRunFor P y (t y.length) with
  | some [true] => some true
  | some [false] => some false
  | _ => none

/-- Step-indexed variant of `evalInTime` with explicit step count `s`. -/
@[expose] def evalInSteps (P : List Bool) (s : ℕ) (y : List Bool) : Option Bool :=
  match condUniversalTMRunFor P y s with
  | some [true] => some true
  | some [false] => some false
  | _ => none

theorem evalInTime_eq_evalInSteps (P : List Bool) (t : ℕ → ℕ) (y : List Bool) :
    evalInTime P t y = evalInSteps P (t y.length) y :=
  rfl

/-- Time-bounded Distinguishing Complexity $CD^t(x)$ (Definition 3). -/
noncomputable def CDTimeBounded (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  ⨅ (P : List Bool) (_ : evalInTime P t x = some true ∧
    ∀ y, y ≠ x → evalInTime P t y = some false), (P.length : ℕ∞)

/-- Program `P` is `L`-consistent within time `t` (Definition 5). -/
@[expose] def LConsistent (L : Set (List Bool)) (t : ℕ → ℕ) (P : List Bool) : Prop :=
  ∀ y b, evalInTime P t y = some b → (b = true ↔ y ∈ L)

/-- Time-bounded Instance Complexity $ic^t(x : L)$ (Definition 6). -/
noncomputable def icTimeBounded (L : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  ⨅ (P : List Bool) (_ : LConsistent L t P ∧ (evalInTime P t x).isSome), (P.length : ℕ∞)

theorem CDTimeBounded_le_natCast_iff {t : ℕ → ℕ} {x : List Bool} {k : ℕ} :
    CDTimeBounded t x ≤ k ↔
      ∃ P : List Bool, P.length ≤ k ∧ evalInTime P t x = some true ∧
        ∀ y, y ≠ x → evalInTime P t y = some false := by
  unfold CDTimeBounded
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  constructor
  · rintro ⟨P, hP⟩
    rw [iInf_lt_iff] at hP
    obtain ⟨hacc, hlen⟩ := hP
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hlen
    exact ⟨P, hlen, hacc.1, hacc.2⟩
  · rintro ⟨P, hlen, hx, hy⟩
    refine ⟨P, iInf_lt_iff.mpr ⟨⟨hx, hy⟩, ?_⟩⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]
    exact hlen

theorem icTimeBounded_le_natCast_iff {L : Set (List Bool)} {t : ℕ → ℕ} {x : List Bool} {k : ℕ} :
    icTimeBounded L t x ≤ k ↔
      ∃ P : List Bool, P.length ≤ k ∧ LConsistent L t P ∧ (evalInTime P t x).isSome := by
  unfold icTimeBounded
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  constructor
  · rintro ⟨P, hP⟩
    rw [iInf_lt_iff] at hP
    obtain ⟨hacc, hlen⟩ := hP
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hlen
    exact ⟨P, hlen, hacc.1, hacc.2⟩
  · rintro ⟨P, hlen, hcons, hdec⟩
    refine ⟨P, iInf_lt_iff.mpr ⟨⟨hcons, hdec⟩, ?_⟩⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]
    exact hlen

/-! ### Quantum Distinguishing and Instance Complexity (Defs 4, 7, 8) -/

/-- Program `P` on input `y` halts within `m` steps under `condUniversalTM` and outputs an encoding
of well-formed circuit `U` on at least `req` qubits. -/
@[expose] def GeneratesCircuitWithinFor (P y : List Bool) (m : ℕ)
    (U : QuantumCircuitDesc) (req : ℕ) : Prop :=
  ∃ out ∈ condUniversalTMRunFor P y m, decodeQuantumCircuit? out = some U ∧ U.WellFormed req

/-- Time-bounded Quantum Distinguishing Complexity $QCD^t(x)$ (Definition 4). -/
noncomputable def QCDTimeBounded (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  ⨅ (P : List Bool) (_ : ∃ ε : ℝ, 0 < ε ∧ ∀ y : List Bool,
    ∃ U : QuantumCircuitDesc,
      GeneratesCircuitWithinFor P y (t y.length) U (max 1 y.length) ∧
      (y = x → 1 / 2 + ε < U.acceptProb y) ∧
      (y ≠ x → U.acceptProb y < 1 / 2 - ε)), (P.length : ℕ∞)

theorem QCDTimeBounded_le_natCast_iff {t : ℕ → ℕ} {x : List Bool} {k : ℕ} :
    QCDTimeBounded t x ≤ k ↔
      ∃ (P : List Bool) (ε : ℝ),
        P.length ≤ k ∧ 0 < ε ∧ ∀ y : List Bool,
          ∃ U : QuantumCircuitDesc,
            GeneratesCircuitWithinFor P y (t y.length) U (max 1 y.length) ∧
            (y = x → 1 / 2 + ε < U.acceptProb y) ∧
            (y ≠ x → U.acceptProb y < 1 / 2 - ε) := by
  unfold QCDTimeBounded
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  constructor
  · rintro ⟨P, hP⟩
    rw [iInf_lt_iff] at hP
    obtain ⟨⟨ε, hε, hspec⟩, hlen⟩ := hP
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hlen
    exact ⟨P, ε, hlen, hε, hspec⟩
  · rintro ⟨P, ε, hlen, hε, hspec⟩
    refine ⟨P, iInf_lt_iff.mpr ⟨⟨ε, hε, hspec⟩, ?_⟩⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]
    exact hlen

/-- Classical boolean indicator of `y ∈ L`. -/
@[expose] noncomputable def charBit (L : Set (List Bool)) (y : List Bool) : Bool :=
  by classical exact decide (y ∈ L)

/-- Program `P` is quantum `ε`-`L`-consistent within time `t` (Definition 7), using qubits
`0` (`q₀`, confidence) and `1` (`q₁`, answer). -/
@[expose] def QuantumLConsistent (L : Set (List Bool)) (t : ℕ → ℕ) (ε : ℝ)
    (P : List Bool) : Prop :=
  ∀ y : List Bool, ∃ U : QuantumCircuitDesc,
    GeneratesCircuitWithinFor P y (t y.length) U (max 2 y.length) ∧
    (1 / 2 + ε < U.qubitProb y 0 true ∨ 1 / 2 + ε < U.qubitProb y 0 false) ∧
    (1 / 2 + ε < U.qubitProb y 0 true → 1 / 2 + ε < U.qubitProb y 1 (charBit L y))

/-- `P` decides `x` with confidence `1/2 + ε` on qubit `0` (used in Definition 8). -/
@[expose] def QuantumDecides (t : ℕ → ℕ) (ε : ℝ) (P x : List Bool) : Prop :=
  ∃ U : QuantumCircuitDesc,
    GeneratesCircuitWithinFor P x (t x.length) U (max 2 x.length) ∧
    1 / 2 + ε < U.qubitProb x 0 true

/-- Time-bounded Quantum Instance Complexity $Qic^t(x : L)$ (Definition 8). -/
noncomputable def QicTimeBounded (L : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  ⨅ (P : List Bool) (_ : ∃ ε : ℝ, 0 < ε ∧ QuantumLConsistent L t ε P ∧
    QuantumDecides t ε P x), (P.length : ℕ∞)

/-- Fixed-gap variant of `QicTimeBounded` with confidence bias `ε₀` (e.g. `ε₀ = 1/6`). -/
noncomputable def QicTimeBoundedWithGap (L : Set (List Bool)) (t : ℕ → ℕ) (ε₀ : ℝ)
    (x : List Bool) : ℕ∞ :=
  ⨅ (P : List Bool) (_ : QuantumLConsistent L t ε₀ P ∧ QuantumDecides t ε₀ P x),
    (P.length : ℕ∞)

theorem QicTimeBounded_le_QicTimeBoundedWithGap {L : Set (List Bool)} {t : ℕ → ℕ}
    {ε₀ : ℝ} (hε : 0 < ε₀) (x : List Bool) :
    QicTimeBounded L t x ≤ QicTimeBoundedWithGap L t ε₀ x :=
  le_iInf fun P => le_iInf fun ⟨hcons, hdec⟩ => iInf₂_le P ⟨ε₀, hε, hcons, hdec⟩

theorem QicTimeBounded_le_natCast_iff {L : Set (List Bool)} {t : ℕ → ℕ} {x : List Bool} {k : ℕ} :
    QicTimeBounded L t x ≤ k ↔
      ∃ (P : List Bool) (ε : ℝ),
        P.length ≤ k ∧ 0 < ε ∧ QuantumLConsistent L t ε P ∧ QuantumDecides t ε P x := by
  unfold QicTimeBounded
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  constructor
  · rintro ⟨P, hP⟩
    rw [iInf_lt_iff] at hP
    obtain ⟨⟨ε, hε, hcons, hdec⟩, hlen⟩ := hP
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hlen
    exact ⟨P, ε, hlen, hε, hcons, hdec⟩
  · rintro ⟨P, ε, hlen, hε, hcons, hdec⟩
    refine ⟨P, iInf_lt_iff.mpr ⟨⟨ε, hε, hcons, hdec⟩, ?_⟩⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]
    exact hlen

theorem QicTimeBoundedWithGap_le_natCast_iff {L : Set (List Bool)} {t : ℕ → ℕ} {ε₀ : ℝ}
    {x : List Bool} {k : ℕ} :
    QicTimeBoundedWithGap L t ε₀ x ≤ k ↔
      ∃ P : List Bool,
        P.length ≤ k ∧ QuantumLConsistent L t ε₀ P ∧ QuantumDecides t ε₀ P x := by
  unfold QicTimeBoundedWithGap
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  constructor
  · rintro ⟨P, hP⟩
    rw [iInf_lt_iff] at hP
    obtain ⟨⟨hcons, hdec⟩, hlen⟩ := hP
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hlen
    exact ⟨P, hlen, hcons, hdec⟩
  · rintro ⟨P, hlen, hcons, hdec⟩
    refine ⟨P, iInf_lt_iff.mpr ⟨⟨hcons, hdec⟩, ?_⟩⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]
    exact hlen

theorem QicTimeBoundedWithGap_anti_time {L : Set (List Bool)} {t₁ t₂ : ℕ → ℕ}
    (h : ∀ n, t₁ n ≤ t₂ n) (ε₀ : ℝ) (x : List Bool) :
    QicTimeBoundedWithGap L t₂ ε₀ x ≤ QicTimeBoundedWithGap L t₁ ε₀ x := by
  refine le_iInf fun P => le_iInf fun ⟨hcons, hdec⟩ => ?_
  refine iInf₂_le P ⟨fun y => ?_, ?_⟩
  · obtain ⟨U, ⟨out, hout, hdecU, hwf⟩, h1, h2⟩ := hcons y
    exact ⟨U, ⟨out, condUniversalTMRunFor_mono P y (h _) hout, hdecU, hwf⟩, h1, h2⟩
  · obtain ⟨U, ⟨out, hout, hdecU, hwf⟩, h1⟩ := hdec
    exact ⟨U, ⟨out, condUniversalTMRunFor_mono P x (h _) hout, hdecU, hwf⟩, h1⟩

theorem QicTimeBounded_anti_time {L : Set (List Bool)} {t₁ t₂ : ℕ → ℕ}
    (h : ∀ n, t₁ n ≤ t₂ n) (x : List Bool) :
    QicTimeBounded L t₂ x ≤ QicTimeBounded L t₁ x := by
  refine le_iInf fun P => le_iInf fun ⟨ε, hε, hcons, hdec⟩ => ?_
  refine iInf₂_le P ⟨ε, hε, fun y => ?_, ?_⟩
  · obtain ⟨U, ⟨out, hout, hdecU, hwf⟩, h1, h2⟩ := hcons y
    exact ⟨U, ⟨out, condUniversalTMRunFor_mono P y (h _) hout, hdecU, hwf⟩, h1, h2⟩
  · obtain ⟨U, ⟨out, hout, hdecU, hwf⟩, h1⟩ := hdec
    exact ⟨U, ⟨out, condUniversalTMRunFor_mono P x (h _) hout, hdecU, hwf⟩, h1⟩

theorem QicTimeBoundedWithGap_mono_eps {L : Set (List Bool)} {t : ℕ → ℕ}
    {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (h : ε₁ ≤ ε₂) (x : List Bool) :
    QicTimeBoundedWithGap L t ε₁ x ≤ QicTimeBoundedWithGap L t ε₂ x := by
  refine le_iInf fun P => le_iInf fun ⟨hcons, hdec⟩ => ?_
  refine iInf₂_le P ⟨fun y => ?_, ?_⟩
  · obtain ⟨U, hgen, h1, h2⟩ := hcons y
    refine ⟨U, hgen, h1.imp (fun ht => by linarith) (fun hf => by linarith), fun ht => ?_⟩
    rcases h1 with h1t | h1f
    · exact lt_of_le_of_lt (by linarith) (h2 h1t)
    · obtain ⟨_, _, _, hwf⟩ := hgen
      have hsum := U.qubitProb_true_add_false y hwf.1
      linarith
  · obtain ⟨U, hgen, h1⟩ := hdec
    exact ⟨U, hgen, by linarith⟩

/-! ### Hard, Easy, Queasy, `Δic`, and `Ric` (Defs 9, 10, 11, 12, 14) -/

/-- Instance `x` is `d`-hard for `L` in time `t` if `CD^t(x) ≤ ic^t(x:L) + d` (Definition 9). -/
@[expose] def IsHardInstance (L : Set (List Bool)) (t : ℕ → ℕ) (d : ℕ) (x : List Bool) : Prop :=
  CDTimeBounded t x ≤ icTimeBounded L t x + d

/-- Instance `x` is `g`-easy for `L` in time `t` if `ic^t(x:L) + g ≤ CD^t(x)` (Definition 10). -/
@[expose] def IsEasyInstance (L : Set (List Bool)) (t : ℕ → ℕ) (g : ℕ) (x : List Bool) : Prop :=
  icTimeBounded L t x + g ≤ CDTimeBounded t x

/-- Instance `x` is `c`-queasy for `L` under quantum time `t'` and classical time `t`
(Definition 11). -/
@[expose] def IsQueasyInstance (L : Set (List Bool)) (t t' : ℕ → ℕ) (c : ℕ)
    (x : List Bool) : Prop :=
  QicTimeBounded L t' x + c ≤ icTimeBounded L t x

/-- Queasiness gap $\Delta ic^{t,t'}(x : L) = ic^t(x : L) - Qic^{t'}(x : L)$ as a natural
difference of finite complexities (Definition 12). -/
@[expose] noncomputable def deltaIc (L : Set (List Bool)) (t t' : ℕ → ℕ) (x : List Bool) : ℕ :=
  (icTimeBounded L t x).toNat - (QicTimeBounded L t' x).toNat

/-- Extended integer queasiness gap `ic^t(x : L) - Qic^{t'}(x : L)` in `ℤ` when finite. -/
@[expose] noncomputable def deltaIcInt (L : Set (List Bool)) (t t' : ℕ → ℕ) (x : List Bool) : ℤ :=
  ((icTimeBounded L t x).toNat : ℤ) - ((QicTimeBounded L t' x).toNat : ℤ)

/-- Relative queasiness factor $Ric^{t,t'}(x : L) = 1 - Qic^{t'}(x:L)/ic^t(x:L)$
(Definition 14). -/
@[expose] noncomputable def relQueasy (L : Set (List Bool)) (t t' : ℕ → ℕ) (x : List Bool) : ℝ :=
  1 - ((QicTimeBounded L t' x).toNat : ℝ) / ((icTimeBounded L t x).toNat : ℝ)

/-! ### `FAC`, `FACTORING`, `QSETH`, and `QCMA/poly` -/

/-- The largest prime factor of `n : ℕ` (for `2 ≤ n`), and `0` for `n < 2`. -/
@[expose] noncomputable def largestPrimeFactor (n : ℕ) : ℕ :=
  if h : 2 ≤ n then n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) else 0

theorem largestPrimeFactor_prime {n : ℕ} (hn : 2 ≤ n) : (largestPrimeFactor n).Prime := by
  unfold largestPrimeFactor
  rw [dite_eq_left hn]
  exact Nat.prime_of_mem_primeFactors (Finset.max'_mem _ _)

theorem largestPrimeFactor_dvd {n : ℕ} (hn : 2 ≤ n) : largestPrimeFactor n ∣ n := by
  unfold largestPrimeFactor
  rw [dite_eq_left hn]
  exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)

theorem le_largestPrimeFactor_of_prime_dvd {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ∣ n) :
    p ≤ largestPrimeFactor n := by
  unfold largestPrimeFactor
  rw [dite_eq_left hn]
  exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)

/-- The language `FAC` of pairs `(x, a)` such that `2 ≤ x` and `a` is a MSB-first binary prefix
of the largest prime factor of `x` (Definition 13). -/
@[expose] def FAC : Set (ℕ × List Bool) :=
  {z | 2 ≤ z.1 ∧ z.2 <+: (largestPrimeFactor z.1).bits.reverse}

/-- Canonical binary encoding of `FAC` instances. -/
abbrev encFAC : ℕ × List Bool ↪ List Bool :=
  encPair encNat encBits

/-- Deterministic `FACTORING` in time `T`: some multi-tape TM computes `largestPrimeFactor`
within time `O(T |encNat x|)` and arbitrary space. -/
@[expose] def FactoringComputableInTime (T : ℕ → ℕ) : Prop :=
  ∃ s : ℕ → ℕ, ComputableInO largestPrimeFactor encNat encNat
    (fun x => T (encNat x).length) (fun x => s (encNat x).length)

/-- Deterministic factoring requires $\Omega(2^{n^\varepsilon})$ time if no machine computes
`largestPrimeFactor` within time $2^{n^\varepsilon}$. -/
@[expose] def FactoringHard (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ T : ℕ → ℕ, (∀ᶠ n in Filter.atTop, (T n : ℝ) ≤ 2 ^ ((n : ℝ) ^ ε)) →
    ¬FactoringComputableInTime T

/-- Bounded-error quantum algorithms on CNF formulas with quantum gate count bounded by `G`. -/
@[expose] def QDecidableInGateCount (A : Set (CNF ℕ)) (G : CNF ℕ → ℝ) : Prop :=
  ∃ F : UniformCircuitFamily, ∃ C e : ℕ,
    (∀ φ, ((F.gates (encCNF φ).length).length : ℝ) ≤
      C * (G φ + 1) * ((encCNF φ).length + 1) ^ e) ∧
    (∀ φ, (φ ∈ A → 2 / 3 ≤ F.acceptProb (encCNF φ)) ∧
      (φ ∉ A → F.acceptProb (encCNF φ) ≤ 1 / 3))

/-- Quantum Strong Exponential Time Hypothesis (`QSETH`): for every `ε > 0`, no uniform
quantum circuit family decides `SAT` within gate count
$2^{(1/2 - \varepsilon) v} \cdot \poly(|\varphi|)$ where $v$ is `φ.numVars`. -/
@[expose] def QSETH : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬QDecidableInGateCount SAT (fun φ => (2 : ℝ) ^ ((1 / 2 - ε) * (φ.numVars : ℝ)))

/-- Class `QCMA/poly`: classical polynomial-length witnesses verified by a `UniformCircuitFamily`
with polynomial-length advice depending only on input length. -/
@[expose] def QCMAPoly {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p q : Polynomial ℕ) (adv : ℕ → List Bool) (V : UniformCircuitFamily),
    (∀ n, (adv n).length = q.eval n) ∧
    ∀ a : α,
      (a ∈ A → ∃ w : List Bool, w.length = p.eval (enc a).length ∧
        2 / 3 ≤ V.acceptProb (enc a ++ adv (enc a).length ++ w)) ∧
      (a ∉ A → ∀ w : List Bool, w.length = p.eval (enc a).length →
        V.acceptProb (enc a ++ adv (enc a).length ++ w) ≤ 1 / 3)}

/-! ### Equation and characterization API lemmas -/

/-- Characterization of `QuantumCircuitDesc.WellFormed`. -/
theorem QuantumCircuitDesc.WellFormed_iff (n : ℕ) (U : QuantumCircuitDesc) :
    U.WellFormed n ↔ 0 < U.1 ∧ n ≤ U.1 ∧ ∀ g ∈ U.2, g.WellFormed U.1 := Iff.rfl

/-- Equation lemma for `encQuantumCircuit`. -/
theorem encQuantumCircuit_eq :
    encQuantumCircuit = encPair encUnary (encList encGateCode) := rfl

/-- Evaluation equation for `encQuantumCircuit`. -/
theorem encQuantumCircuit_apply (U : QuantumCircuitDesc) :
    encQuantumCircuit U = encPair encUnary (encList encGateCode) U := rfl

/-- Equation lemma for `QuantumCircuitDesc.outputProb`. -/
theorem QuantumCircuitDesc.outputProb_eq (U : QuantumCircuitDesc) (x : List Bool) :
    U.outputProb x = patternProb U.1 U.2 ((List.range x.length).zip x) [] := rfl

/-- Equation lemma for `QuantumCircuitDesc.acceptProb`. -/
theorem QuantumCircuitDesc.acceptProb_eq (U : QuantumCircuitDesc) (y : List Bool) :
    U.acceptProb y = Cslib.Quantum.acceptProb U.1 U.2 y := rfl

/-- Equation lemma for `QuantumCircuitDesc.qubitProb`. -/
theorem QuantumCircuitDesc.qubitProb_eq (U : QuantumCircuitDesc) (y : List Bool) (i : ℕ)
    (b : Bool) : U.qubitProb y i b = patternProb U.1 U.2 [(i, b)] y := rfl

/-- Equation lemma for `timeBoundedC`. -/
theorem timeBoundedC_eq (t : ℕ → ℕ) (x : List Bool) :
    timeBoundedC t x = Cslib.Kolmogorov.timeBounded t x := rfl

/-- Equation lemma for `evalInTime`. -/
theorem evalInTime_eq (P : List Bool) (t : ℕ → ℕ) (y : List Bool) :
    evalInTime P t y = match condUniversalTMRunFor P y (t y.length) with
      | some [true] => some true
      | some [false] => some false
      | _ => none := rfl

/-- Equation lemma for `evalInSteps`. -/
theorem evalInSteps_eq (P : List Bool) (s : ℕ) (y : List Bool) :
    evalInSteps P s y = match condUniversalTMRunFor P y s with
      | some [true] => some true
      | some [false] => some false
      | _ => none := rfl

/-- Equation lemma for `charBit`. -/
theorem charBit_eq (L : Set (List Bool)) (y : List Bool) :
    charBit L y = @decide (y ∈ L) (Classical.propDecidable (y ∈ L)) := rfl

/-- `charBit L y = true` when `y ∈ L`. -/
theorem charBit_of_mem {L : Set (List Bool)} {y : List Bool} (hy : y ∈ L) :
    charBit L y = true := by simp [charBit, hy]

/-- `charBit L y = false` when `y ∉ L`. -/
theorem charBit_of_not_mem {L : Set (List Bool)} {y : List Bool} (hy : y ∉ L) :
    charBit L y = false := by simp [charBit, hy]

/-- Equation lemma for `deltaIc`. -/
theorem deltaIc_eq (L : Set (List Bool)) (t t' : ℕ → ℕ) (x : List Bool) :
    deltaIc L t t' x = (icTimeBounded L t x).toNat - (QicTimeBounded L t' x).toNat := rfl

/-- Equation lemma for `relQueasy`. -/
theorem relQueasy_eq (L : Set (List Bool)) (t t' : ℕ → ℕ) (x : List Bool) :
    relQueasy L t t' x =
      1 - ((QicTimeBounded L t' x).toNat : ℝ) / ((icTimeBounded L t x).toNat : ℝ) :=
  rfl

/-- `largestPrimeFactor n = 0` when `n < 2`. -/
theorem largestPrimeFactor_of_lt_two {n : ℕ} (hn : n < 2) : largestPrimeFactor n = 0 := by
  unfold largestPrimeFactor
  rw [dite_eq_right (fun h => absurd h (by omega))]

/-- Equation lemma for `largestPrimeFactor`. -/
theorem largestPrimeFactor_eq (n : ℕ) :
    largestPrimeFactor n =
      if h : 2 ≤ n then n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))
      else 0 := rfl

/-- Equation lemma for `encFAC`. -/
theorem encFAC_eq : encFAC = encPair encNat encBits := rfl

/-- Evaluation equation for `encFAC`. -/
theorem encFAC_apply (z : ℕ × List Bool) : encFAC z = encPair encNat encBits z := rfl

end Papers.arxiv_2510_01953
