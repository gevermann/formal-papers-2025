module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import Papers.arxiv_2504_19470.DistDefs

import CslibFrontier.Computability.Circuit.Quantum.RealEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Feynman Path Sums for Quantum Circuits with Classical Phase Oracles

This module extends `Cslib.Quantum.PathSum` and `Cslib.Quantum.RealEncoding` to quantum oracle
circuits accessing a classical oracle via `classicalPhaseOracle O`. Because `classicalPhaseOracle O`
and its controlled version are real diagonal `±1` matrices, every circuit over
`UnitaryOracleGateCode` translates via `realifyOracleCodes` into an equivalent real circuit on one
extra qubit whose amplitudes and acceptance probability are exact signed path sums divided by
`2 ^ h` (`oracleAcceptProb_eq_realOracleAcceptGap`).

## Main definitions

* `Papers.arxiv_2504_19470.RealOracleGateCode`: real elementary gate codes (`GateCode`) plus
  optionally controlled classical phase-oracle calls.
* `Papers.arxiv_2504_19470.realifyOracleCodes`: real translation eliminating complex phase gates.
* `Papers.arxiv_2504_19470.realOraclePathStep`, `realOraclePathRun`, `realOraclePathGap`,
  `realOracleAcceptGap`: classical Feynman path simulation with classical oracle queries.

## Main results

* `Papers.arxiv_2504_19470.realSimulates_realifyOracleCodes`: the real translation simulates
  any well-formed oracle circuit over `classicalPhaseOracle O`.
* `Papers.arxiv_2504_19470.oracleAcceptProb_eq_realOracleAcceptGap`: exact path-sum formula
  `oracleAcceptProb m (classicalPhaseOracle O) gs x = realOracleAcceptGap / 2 ^ h`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Matrix Finset Turing.MultiTapeTM

/-! ### Real Oracle Gate Codes and Real Translation -/

/-- A real quantum oracle instruction: either a real elementary gate (`H, NOT, CNOT, Toffoli`) or
an optionally controlled classical phase-oracle call. -/
inductive RealOracleGateCode where
  | gate (code : GateCode)
  | oracle (ctrl : Option ℕ) (targets : List ℕ)
  deriving DecidableEq

namespace RealOracleGateCode

/-- Encoding of `RealOracleGateCode` with all wire indices in unary. -/
@[expose] def enc : RealOracleGateCode ↪ List Bool :=
  encOfEquiv
    { toFun := fun
        | .gate g => Sum.inl g
        | .oracle c ts => Sum.inr (c, ts)
      invFun := fun
        | Sum.inl g => .gate g
        | Sum.inr (c, ts) => .oracle c ts
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun s => by cases s <;> rfl }
    (encSum encGateCode (encPair (encOption encUnary) (encList encUnary)))

theorem enc_gate (g : GateCode) :
    enc (.gate g) = encSum encGateCode (encPair (encOption encUnary) (encList encUnary))
      (Sum.inl g) := rfl

theorem enc_oracle (c : Option ℕ) (ts : List ℕ) :
    enc (.oracle c ts) = encSum encGateCode (encPair (encOption encUnary) (encList encUnary))
      (Sum.inr (c, ts)) := rfl

/-- Validity on an `m`-qubit register. -/
@[expose] def WellFormed (m : ℕ) : RealOracleGateCode → Prop
  | .gate g => g.WellFormed m
  | .oracle none targets => targets.Nodup ∧ ∀ i ∈ targets, i < m
  | .oracle (some c) targets => (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m

/-- Interpret a real oracle instruction as a placed gate under `classicalPhaseOracle O`. -/
@[expose] noncomputable def toPlacedGate? (m : ℕ) (O : ClassicalOracle) :
    RealOracleGateCode → Option (PlacedGate m)
  | .gate g => g.toPlacedGate? m
  | .oracle ctrl targets =>
    (UnitaryOracleGateCode.oracle .fwd ctrl targets).toPlacedGate? m (classicalPhaseOracle O)

theorem isSome_toPlacedGate?_iff (m : ℕ) (O : ClassicalOracle) (g : RealOracleGateCode) :
    (g.toPlacedGate? m O).isSome ↔ g.WellFormed m := by
  cases g with
  | gate g => exact GateCode.isSome_toPlacedGate?_iff
  | oracle ctrl targets =>
    cases ctrl with
    | none =>
      exact UnitaryOracleGateCode.isSome_toPlacedGate?_iff m (classicalPhaseOracle O)
        (.oracle .fwd none targets)
    | some c =>
      exact UnitaryOracleGateCode.isSome_toPlacedGate?_iff m (classicalPhaseOracle O)
        (.oracle .fwd (some c) targets)

end RealOracleGateCode

/-- Interpret a list of real oracle instructions as a circuit on `m` qubits. -/
@[expose] noncomputable def ofRealOracleCodes (m : ℕ) (O : ClassicalOracle)
    (gs : List RealOracleGateCode) : Circuit m :=
  gs.filterMap (RealOracleGateCode.toPlacedGate? m O)

theorem ofRealOracleCodes_nil (m : ℕ) (O : ClassicalOracle) :
    ofRealOracleCodes m O [] = [] := rfl

theorem ofRealOracleCodes_append (m : ℕ) (O : ClassicalOracle)
    (gs hs : List RealOracleGateCode) :
    ofRealOracleCodes m O (gs ++ hs) = ofRealOracleCodes m O gs ++ ofRealOracleCodes m O hs :=
  List.filterMap_append

theorem ofRealOracleCodes_map_gate (m : ℕ) (O : ClassicalOracle) (gs : List GateCode) :
    ofRealOracleCodes m O (gs.map RealOracleGateCode.gate) = Circuit.ofCodes m gs := by
  rw [ofRealOracleCodes, List.filterMap_map, Circuit.ofCodes]
  rfl

/-- Real translation of a single `UnitaryOracleGateCode` using encoding qubit `r`. -/
@[expose] def realifyOracleCode (r : ℕ) : UnitaryOracleGateCode → List RealOracleGateCode
  | .gate c => (PhaseGateCode.realCodes r c).map RealOracleGateCode.gate
  | .oracle _ ctrl targets => [.oracle ctrl targets]

theorem realifyOracleCode_gate (r : ℕ) (c : PhaseGateCode) :
    realifyOracleCode r (.gate c) = (PhaseGateCode.realCodes r c).map RealOracleGateCode.gate :=
  rfl

theorem realifyOracleCode_oracle (r : ℕ) (kind : OracleOpKind) (ctrl : Option ℕ)
    (targets : List ℕ) :
    realifyOracleCode r (.oracle kind ctrl targets) = [.oracle ctrl targets] := rfl

/-- Real translation of a list of `UnitaryOracleGateCode` using encoding qubit `r`. -/
@[expose] def realifyOracleCodes (r : ℕ) (gs : List UnitaryOracleGateCode) :
    List RealOracleGateCode :=
  gs.flatMap (realifyOracleCode r)

theorem length_realifyOracleCodes_le (r : ℕ) (gs : List UnitaryOracleGateCode) :
    (realifyOracleCodes r gs).length ≤ 4 * gs.length := by
  induction gs with
  | nil => simp [realifyOracleCodes]
  | cons g gs ih =>
    simp only [realifyOracleCodes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hg : (realifyOracleCode r g).length ≤ 4 := by
      cases g with
      | gate c =>
        simp only [realifyOracleCode, List.length_map]
        have := PhaseGateCode.length_toRealCodes_le r [c]
        simpa [PhaseGateCode.toRealCodes] using this
      | oracle _ _ _ => simp [realifyOracleCode]
    omega

theorem wellFormed_realifyOracleCodes {m : ℕ} {gs : List UnitaryOracleGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    ∀ g ∈ realifyOracleCodes m gs, g.WellFormed (m + 1) := by
  intro g hg
  obtain ⟨u, hu, hg⟩ := List.mem_flatMap.mp hg
  have hwf := hgs u hu
  cases u with
  | gate c =>
    simp only [realifyOracleCode, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    change PhaseGateCode.WellFormed m c at hwf
    exact PhaseGateCode.wellFormed_toRealCodes (m := m) (gs := [c])
      (by simpa using hwf) g' (by simpa [PhaseGateCode.toRealCodes] using hg')
  | oracle kind ctrl targets =>
    simp only [realifyOracleCode, List.mem_singleton] at hg
    subst hg
    cases ctrl with
    | none => exact ⟨hwf.1, fun i hi => Nat.lt_succ_of_lt (hwf.2 i hi)⟩
    | some c => exact ⟨hwf.1, fun i hi => Nat.lt_succ_of_lt (hwf.2 i hi)⟩

private theorem classicalPhaseOracle_im_eq_zero (O : ClassicalOracle) (k : ℕ)
    (y x : Fin k → Bool) : ((classicalPhaseOracle O k : Matrix _ _ ℂ) y x).im = 0 := by
  change ((classicalPhaseOracle O k).1 y x).im = 0
  rw [classicalPhaseOracle_apply]
  split_ifs <;> simp

private theorem controlled_classicalPhaseOracle_im_eq_zero (O : ClassicalOracle) (k : ℕ)
    (y x : Fin (k + 1) → Bool) :
    ((controlledGate (classicalPhaseOracle O k) : Matrix _ _ ℂ) y x).im = 0 := by
  rw [controlledGate_classicalPhaseOracle]
  split_ifs <;> simp

private theorem toPlacedGate?_oracle_succ (m : ℕ) (O : ClassicalOracle)
    (ctrl : Option ℕ) (targets : List ℕ)
    (hwf : (UnitaryOracleGateCode.oracle .fwd ctrl targets).WellFormed m) :
    ∃ p : PlacedGate m,
      (UnitaryOracleGateCode.oracle .fwd ctrl targets).toPlacedGate? m (classicalPhaseOracle O) =
        some p ∧
      (UnitaryOracleGateCode.oracle .fwd ctrl targets).toPlacedGate? (m + 1)
          (classicalPhaseOracle O) = some (p.mapWires Fin.castSuccEmb) ∧
      ∀ y x, ((p.gate : Matrix (Fin p.arity → Bool) (Fin p.arity → Bool) ℂ) y x).im = 0 := by
  cases ctrl with
  | none =>
    have hwf0 : targets.Nodup ∧ ∀ i ∈ targets, i < m := hwf
    have hwf' : targets.Nodup ∧ ∀ i ∈ targets, i < m + 1 :=
      ⟨hwf0.1, fun i hi => Nat.lt_succ_of_lt (hwf0.2 i hi)⟩
    refine ⟨⟨targets.length, OracleOpKind.apply .fwd (classicalPhaseOracle O targets.length),
      UnitaryOracleGateCode.wireEmb targets hwf0.1 hwf0.2⟩, ?_, ?_, ?_⟩
    · rw [UnitaryOracleGateCode.toPlacedGate?_oracle_none, dite_eq_left_of_eq_true (eq_true hwf0)]
    · rw [UnitaryOracleGateCode.toPlacedGate?_oracle_none, dite_eq_left_of_eq_true (eq_true hwf'),
        PlacedGate.mapWires]
      congr 1
    · intro y x
      rw [OracleOpKind.apply_fwd]
      exact classicalPhaseOracle_im_eq_zero O targets.length y x
  | some c =>
    have hwf0 : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m := hwf
    have hwf' : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < m + 1 :=
      ⟨hwf0.1, fun i hi => Nat.lt_succ_of_lt (hwf0.2 i hi)⟩
    refine ⟨⟨targets.length + 1,
      controlledGate (OracleOpKind.apply .fwd (classicalPhaseOracle O targets.length)),
      UnitaryOracleGateCode.wireEmb (c :: targets) hwf0.1 hwf0.2⟩, ?_, ?_, ?_⟩
    · rw [UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_left_of_eq_true (eq_true hwf0)]
    · rw [UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_left_of_eq_true (eq_true hwf'),
        PlacedGate.mapWires]
      congr 1
    · intro y x
      rw [OracleOpKind.apply_fwd]
      exact controlled_classicalPhaseOracle_im_eq_zero O targets.length y x

/-- **The real translation simulates any well-formed oracle circuit over
`classicalPhaseOracle O`.** -/
theorem realSimulates_realifyOracleCodes {m : ℕ} (O : ClassicalOracle)
    {gs : List UnitaryOracleGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m) :
    (ofRealOracleCodes (m + 1) O (realifyOracleCodes m gs)).RealSimulates
      (ofOracleCodes m (classicalPhaseOracle O) gs) := by
  induction gs with
  | nil => exact Circuit.RealSimulates.nil
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have hgs' : ∀ g' ∈ gs, g'.WellFormed m := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    have hcons : ofOracleCodes m (classicalPhaseOracle O) (g :: gs) =
        ofOracleCodes m (classicalPhaseOracle O) [g] ++
          ofOracleCodes m (classicalPhaseOracle O) gs := List.filterMap_append (l := [g])
    rw [realifyOracleCodes, List.flatMap_cons, ofRealOracleCodes_append, hcons]
    refine Circuit.RealSimulates.append ?_ (ih hgs')
    cases g with
    | gate c =>
      simp only [realifyOracleCode, ofRealOracleCodes_map_gate]
      have h1 : ofOracleCodes m (classicalPhaseOracle O) [.gate c] = Circuit.ofPhaseCodes m [c] :=
        rfl
      rw [h1]
      change PhaseGateCode.WellFormed m c at hg
      have hsim := PhaseGateCode.realSimulates_toRealCodes (m := m) (gs := [c])
        (by simpa using hg)
      simpa [PhaseGateCode.toRealCodes] using hsim
    | oracle kind ctrl targets =>
      have hkind : (UnitaryOracleGateCode.oracle kind ctrl targets).toPlacedGate? m
          (classicalPhaseOracle O) =
          (UnitaryOracleGateCode.oracle .fwd ctrl targets).toPlacedGate? m
            (classicalPhaseOracle O) := by
        cases ctrl <;>
          simp only [
            UnitaryOracleGateCode.toPlacedGate?_oracle_none,
              UnitaryOracleGateCode.toPlacedGate?_oracle_some,
            OracleOpKind.apply_classicalPhaseOracle]
      have hwf_fwd : (UnitaryOracleGateCode.oracle .fwd ctrl targets).WellFormed m := by
        cases ctrl <;> exact hg
      obtain ⟨p, hp, hp', hreal⟩ := toPlacedGate?_oracle_succ m O ctrl targets hwf_fwd
      simp only [realifyOracleCode, ofRealOracleCodes, ofOracleCodes_eq_filterMap,
        List.filterMap_cons,
        List.filterMap_nil, RealOracleGateCode.toPlacedGate?, hkind, hp, hp']
      exact p.realSimulates_mapWires_castSuccEmb hreal

theorem oracleAcceptProb_eq_realify {m : ℕ} (hm : 0 < m) (O : ClassicalOracle)
    {gs : List UnitaryOracleGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    {x : List Bool} (hx : x.length ≤ m) :
    oracleAcceptProb m (classicalPhaseOracle O) gs x =
      measureProb (Circuit.run (ofRealOracleCodes (m + 1) O (realifyOracleCodes m gs))
        (inputState (m + 1) x)) (accepting (m + 1)) := by
  have hsim := realSimulates_realifyOracleCodes O hgs
  rw [oracleAcceptProb_eq, inputState_succ hx, hsim.run_snoc_false, accepting, accepting,
    onesAt_succ (by simpa using hm), measureProb_realEncode]

/-! ### Classical Path-Sum Semantics for Real Oracle Circuits -/

/-- Number of Hadamard gates in a real oracle circuit. -/
@[expose] def realOracleHadamardCount : List RealOracleGateCode → ℕ
  | [] => 0
  | .gate (true, _, _) :: gs => realOracleHadamardCount gs + 1
  | .gate (false, _, _) :: gs => realOracleHadamardCount gs
  | .oracle _ _ :: gs => realOracleHadamardCount gs

theorem realOracleHadamardCount_eq_countP (gs : List RealOracleGateCode) :
    realOracleHadamardCount gs =
      gs.countP (fun g => match g with | .gate (true, _, _) => true | _ => false) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | gate c => rcases c with ⟨_ | _, _, _⟩ <;> simp [realOracleHadamardCount, ih]
    | oracle _ _ => simp [realOracleHadamardCount, ih]

/-- One step of the classical Feynman path simulation with classical oracle `O`. -/
@[expose] def realOraclePathStep (O : ClassicalOracle) :
    List Bool × List Bool × Bool → RealOracleGateCode → List Bool × List Bool × Bool
  | st, .gate g => pathStep st g
  | (s, π, σ), .oracle ctrl targets =>
    let active := ctrl.elim true fun c => s.getD c false
    let ans := if active then O (targets.map fun i => s.getD i false) else false
    (s, π, σ ^^ ans)

theorem realOraclePathStep_gate (O : ClassicalOracle) (st : List Bool × List Bool × Bool)
    (g : GateCode) :
    realOraclePathStep O st (.gate g) = pathStep st g := rfl

theorem realOraclePathStep_oracle (O : ClassicalOracle) (s π : List Bool) (σ : Bool)
    (ctrl : Option ℕ) (targets : List ℕ) :
    realOraclePathStep O (s, π, σ) (.oracle ctrl targets) =
      (s, π, σ ^^ if ctrl.elim true fun c => s.getD c false then
        O (targets.map fun i => s.getD i false) else false) := rfl

/-- Final register and sign along path `π` from register `x` under oracle `O`. -/
@[expose] def realOraclePathRun (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x π : List Bool) : List Bool × Bool :=
  match gs.foldl (realOraclePathStep O) (x, π, false) with
  | (s, _, σ) => (s, σ)

theorem realOraclePathRun_eq (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x π : List Bool) :
    realOraclePathRun O gs x π =
      match gs.foldl (realOraclePathStep O) (x, π, false) with | (s, _, σ) => (s, σ) := rfl

/-- Signed contribution of path `π` to amplitude `⟨y | C^O | x⟩`. -/
@[expose] def realOraclePathTerm (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x y π : List Bool) : ℤ :=
  match realOraclePathRun O gs x π with
  | (s, σ) => if s = y then (if σ then -1 else 1) else 0

/-- Signed integer path sum for amplitude `⟨y | C^O | x⟩`. -/
@[expose] def realOraclePathGap (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x y : List Bool) : ℤ :=
  ∑ π : Fin (realOracleHadamardCount gs) → Bool, realOraclePathTerm O gs x y (List.ofFn π)

/-- Signed contribution of a pair of paths `(π, π')` to the acceptance probability. -/
@[expose] def realOracleAcceptTerm (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x π π' : List Bool) : ℤ :=
  match realOraclePathRun O gs x π, realOraclePathRun O gs x π' with
  | (s, σ), (s', σ') =>
    if s = s' ∧ s.headD false = true then (if σ ^^ σ' then -1 else 1) else 0

theorem realOracleAcceptTerm_eq (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x π π' : List Bool) :
    realOracleAcceptTerm O gs x π π' =
      match realOraclePathRun O gs x π, realOraclePathRun O gs x π' with
      | (s, σ), (s', σ') =>
        if s = s' ∧ s.headD false = true then (if σ ^^ σ' then -1 else 1) else 0 := rfl

/-- Signed integer acceptance gap: `2^h` times the acceptance probability. -/
@[expose] def realOracleAcceptGap (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x : List Bool) : ℤ :=
  ∑ π : Fin (realOracleHadamardCount gs) → Bool,
    ∑ π' : Fin (realOracleHadamardCount gs) → Bool,
      realOracleAcceptTerm O gs x (List.ofFn π) (List.ofFn π')

theorem realOracleAcceptGap_eq (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x : List Bool) :
    realOracleAcceptGap O gs x =
      ∑ π : Fin (realOracleHadamardCount gs) → Bool,
        ∑ π' : Fin (realOracleHadamardCount gs) → Bool,
          realOracleAcceptTerm O gs x (List.ofFn π) (List.ofFn π') := rfl

private abbrev sgnC (σ : Bool) : ℂ := if σ then -1 else 1

private theorem sgnC_xor (σ τ : Bool) : sgnC (σ ^^ τ) = sgnC σ * sgnC τ := by
  cases σ <;> cases τ <;> simp [sgnC]

private theorem eval_oracle_ket {m : ℕ} (O : ClassicalOracle) (ctrl : Option ℕ)
    (targets : List ℕ) {p : PlacedGate m}
    (hp : (RealOracleGateCode.oracle ctrl targets).toPlacedGate? m O = some p)
    (x : Fin m → Bool) :
    p.eval (ket x) =
      (if (ctrl.elim true fun c => (List.ofFn x).getD c false) &&
            O (targets.map fun i => (List.ofFn x).getD i false)
       then (-1 : ℂ) else 1) • ket x := by
  have hread (i : Fin m) : (List.ofFn x).getD i.1 false = x i := by
    simp [List.getD_eq_getElem?_getD]
  have hmap_eq (hlt : ∀ i ∈ targets, i < m) :
      List.ofFn (fun j : Fin targets.length => x ⟨targets[j.1], hlt _ (List.getElem_mem j.2)⟩) =
        targets.map (fun i => (List.ofFn x).getD i false) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi : i < targets.length := by simpa using hi2
    simp only [List.getElem_ofFn, List.getElem_map]
    exact (hread ⟨targets[i]'hi, hlt _ (List.getElem_mem hi)⟩).symm
  cases ctrl with
  | none =>
    simp only [RealOracleGateCode.toPlacedGate?,
      UnitaryOracleGateCode.toPlacedGate?_oracle_none] at hp
    split_ifs at hp with hwf
    obtain rfl := Option.some.inj hp
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
      ket_apply, smul_eq_mul, OracleOpKind.apply_fwd, classicalPhaseOracle_apply]
    simp only [Option.elim_none, Bool.true_and]
    by_cases hyx : y = x
    · subst hyx
      simp only [implies_true, ↓reduceIte, mul_one]
      rw [show List.ofFn (y ∘ UnitaryOracleGateCode.wireEmb targets hwf.1 hwf.2) =
          targets.map (fun i => (List.ofFn y).getD i false) from hmap_eq hwf.2]
    · rw [ite_eq_right hyx, mul_zero]
      by_cases h1 : ∀ j : Fin m,
          (∀ i, UnitaryOracleGateCode.wireEmb targets hwf.1 hwf.2 i ≠ j) → y j = x j
      · by_cases h2 : y ∘ UnitaryOracleGateCode.wireEmb targets hwf.1 hwf.2 =
            x ∘ UnitaryOracleGateCode.wireEmb targets hwf.1 hwf.2
        · exfalso; apply hyx
          funext j
          by_cases hj : ∃ i, UnitaryOracleGateCode.wireEmb targets hwf.1 hwf.2 i = j
          · obtain ⟨i, rfl⟩ := hj; exact congrFun h2 i
          · exact h1 j (fun i hi => hj ⟨i, hi⟩)
        · simp [h2]
      · simp [h1]
  | some c =>
    simp only [RealOracleGateCode.toPlacedGate?,
        UnitaryOracleGateCode.toPlacedGate?_oracle_some] at hp
    split_ifs at hp with hwf
    obtain rfl := Option.some.inj hp
    have hc : c < m := hwf.2 c List.mem_cons_self
    have ht : ∀ i ∈ targets, i < m := fun i hi => hwf.2 i (List.mem_cons_of_mem _ hi)
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
      ket_apply, smul_eq_mul, OracleOpKind.apply_fwd, controlledGate_classicalPhaseOracle]
    simp only [Option.elim_some]
    by_cases hyx : y = x
    · subst hyx
      simp only [implies_true, ↓reduceIte, mul_one]
      have h0 : (y ∘ UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2) 0 = y ⟨c, hc⟩ := rfl
      have htail : List.ofFn (Fin.tail (y ∘ UnitaryOracleGateCode.wireEmb (c :: targets)
          hwf.1 hwf.2)) = targets.map (fun i => (List.ofFn y).getD i false) := by
        rw [← hmap_eq ht]
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp [Fin.tail]
        rfl
      have hc_read : (List.ofFn y).getD c false = y ⟨c, hc⟩ := hread ⟨c, hc⟩
      simp only [h0, htail, hc_read]
    · rw [ite_eq_right hyx, mul_zero]
      by_cases h1 : ∀ j : Fin m,
          (∀ i : Fin (targets.length + 1),
            UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2 i ≠ j) → y j = x j
      · by_cases h2 : y ∘ UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2 =
            x ∘ UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2
        · exfalso; apply hyx
          funext j
          by_cases hj : ∃ i : Fin (targets.length + 1),
              UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2 i = j
          · obtain ⟨i, rfl⟩ := hj; exact congrFun h2 i
          · exact h1 j (fun i hi => hj ⟨i, hi⟩)
        · simp [h2]
      · simp [h1]

private def realTerm (O : ClassicalOracle) (gs : List RealOracleGateCode)
    (x y : List Bool) (σ : Bool) (π : List Bool) : ℤ :=
  if (gs.foldl (realOraclePathStep O) (x, π, σ)).1 = y then
    (if (gs.foldl (realOraclePathStep O) (x, π, σ)).2.2 then -1 else 1) else 0

private theorem sgn_mul_run_ofRealOracleCodes_apply {m : ℕ} (O : ClassicalOracle)
    (gs : List RealOracleGateCode) (hgs : ∀ g ∈ gs, g.WellFormed m)
    (x y : Fin m → Bool) (σ : Bool) :
    sgnC σ * (Circuit.run (ofRealOracleCodes m O gs) x).ofLp y =
      (∑ π : Fin (realOracleHadamardCount gs) → Bool,
        (realTerm O gs (List.ofFn x) (List.ofFn y) σ (List.ofFn π) : ℂ)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ realOracleHadamardCount gs := by
  induction gs generalizing x σ with
  | nil =>
    have hterm (π) : realTerm O [] (List.ofFn x) (List.ofFn y) σ π =
        if x = y then (if σ then -1 else 1) else 0 := by
      by_cases h : x = y <;> simp [realTerm, h]
    rw [ofRealOracleCodes, List.filterMap_nil, Circuit.run, Circuit.eval_nil]
    change sgnC σ * (ket x).ofLp y =
      (∑ π : Fin 0 → Bool, (realTerm O [] (List.ofFn x) (List.ofFn y) σ (List.ofFn π) : ℂ)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 0
    simp only [ket_apply, hterm, pow_zero, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, one_smul]
    rcases eq_or_ne x y with rfl | h
    · cases σ <;> simp [sgnC]
    · simp [h, Ne.symm h]
  | cons g gs ih =>
    have hgs' : ∀ g' ∈ gs, g'.WellFormed m := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
      ((RealOracleGateCode.isSome_toPlacedGate?_iff m O g).mpr (hgs g List.mem_cons_self))
    have hrun (z : Fin m → Bool) : Circuit.run (ofRealOracleCodes m O (g :: gs)) z =
        Circuit.eval (ofRealOracleCodes m O gs) (pg.eval (ket z)) := by
      simp [ofRealOracleCodes, hpg, Circuit.run, Circuit.eval_cons]
    cases g with
    | gate gc =>
      obtain ⟨h, t, cs⟩ := gc
      cases h
      · have ht : t < m := (hgs _ List.mem_cons_self).2.2 t List.mem_cons_self
        rw [hrun, GateCode.eval_toPlacedGate_ket hpg ht, ← Circuit.run, ih hgs']
        simp only [realTerm, List.foldl_cons, realOraclePathStep, pathStep,
          List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨t, ht⟩]
        rfl
      · have ht : t < m := (hgs _ List.mem_cons_self).1
        cases (hgs _ List.mem_cons_self).2
        have hterm (c : Bool) (π' : Fin (realOracleHadamardCount gs) → Bool) :
            realTerm O (.gate (true, t, []) :: gs) (List.ofFn x) (List.ofFn y) σ
              (List.ofFn (Fin.cons c π' : Fin (realOracleHadamardCount gs + 1) → Bool)) =
            realTerm O gs (List.ofFn (Function.update x ⟨t, ht⟩ c)) (List.ofFn y)
              (σ ^^ (x ⟨t, ht⟩ && c)) (List.ofFn π') := by
          simp only [realTerm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons,
            realOraclePathStep, pathStep, List.headD_cons, List.tail_cons,
            List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨t, ht⟩]
        rw [hrun, GateCode.eval_toPlacedGate_hadamard_ket hpg ht, map_sum,
          realOracleHadamardCount, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
          Finset.sum_mul, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Fin.consEquiv_apply, hterm, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
        have hih := ih hgs' (Function.update x ⟨t, ht⟩ c) (σ ^^ (x ⟨t, ht⟩ && c))
        rw [Circuit.run, sgnC_xor] at hih
        rw [pow_succ]
        simp only [sgnC] at hih ⊢
        linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * hih
    | oracle ctrl targets =>
      set b : Bool := (ctrl.elim true fun c => (List.ofFn x).getD c false) &&
        O (targets.map fun i => (List.ofFn x).getD i false)
      have hphase : (if b then (-1 : ℂ) else 1) = sgnC b := rfl
      rw [hrun, eval_oracle_ket O ctrl targets hpg x, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ← mul_assoc, hphase, ← sgnC_xor, ← Circuit.run, ih hgs' x (σ ^^ b)]
      have hstep (π : List Bool) :
          realOraclePathStep O (List.ofFn x, π, σ) (.oracle ctrl targets) =
            (List.ofFn x, π, σ ^^ b) := by
        simp only [realOraclePathStep, b]
        cases ctrl.elim true fun c => (List.ofFn x).getD c false <;> simp
      simp only [realTerm, List.foldl_cons, hstep, realOracleHadamardCount]
      rfl

/-- **Amplitudes of real oracle circuits are signed path sums over `√2^h`.** -/
theorem run_ofRealOracleCodes_apply {m : ℕ} (O : ClassicalOracle)
    (gs : List RealOracleGateCode) (hgs : ∀ g ∈ gs, g.WellFormed m)
    (x y : Fin m → Bool) :
    (Circuit.run (ofRealOracleCodes m O gs) x).ofLp y =
      (realOraclePathGap O gs (List.ofFn x) (List.ofFn y) : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ realOracleHadamardCount gs := by
  have h := sgn_mul_run_ofRealOracleCodes_apply O gs hgs x y false
  simp only [sgnC, Bool.false_eq_true, ite_false, one_mul] at h
  rw [h, realOraclePathGap, Int.cast_sum]
  rfl

private theorem length_foldl_realOraclePathStep (O : ClassicalOracle)
    (gs : List RealOracleGateCode) (s π : List Bool) (σ : Bool) :
    (gs.foldl (realOraclePathStep O) (s, π, σ)).1.length = s.length := by
  induction gs generalizing s π σ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | gate gc =>
      obtain ⟨_ | _, t, cs⟩ := gc <;>
        simp only [List.foldl_cons, realOraclePathStep, pathStep, ih, List.length_set]
    | oracle ctrl targets =>
      simp only [List.foldl_cons, realOraclePathStep, ih]

private theorem sum_accepting_realOraclePathTerm_mul {m : ℕ} (hm : 0 < m)
    (O : ClassicalOracle) (gs : List RealOracleGateCode) (x π π' : List Bool)
    (hx : x.length = m) :
    ∑ y ∈ accepting m,
        realOraclePathTerm O gs x (List.ofFn y) π * realOraclePathTerm O gs x (List.ofFn y) π' =
      realOracleAcceptTerm O gs x π π' := by
  have hs : (realOraclePathRun O gs x π).1.length = m :=
    (length_foldl_realOraclePathStep O gs x π false).trans hx
  unfold realOraclePathTerm realOracleAcceptTerm
  generalize realOraclePathRun O gs x π = r at hs ⊢
  rcases r with ⟨s, σ⟩
  rcases realOraclePathRun O gs x π' with ⟨s', σ'⟩
  dsimp only at hs ⊢
  let y₀ : Fin m → Bool := fun i => s.getD i.1 false
  have hs₀ : s = List.ofFn y₀ := by
    apply List.ext_getElem (by simp [hs])
    intro i h1 _
    simp [y₀, List.getD_eq_getElem?_getD, h1]
  have hiff (y : Fin m → Bool) : s = List.ofFn y ↔ y = y₀ := by
    rw [hs₀, List.ofFn_inj, eq_comm]
  simp only [hiff, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (accepting m) y₀]
  have hacc : y₀ ∈ accepting m ↔ s.headD false = true := by
    rw [mem_accepting hm]
    cases s with
    | nil => simp at hs; omega
    | cons b bs => simp [y₀]
  by_cases h₀ : y₀ ∈ accepting m
  · simp only [h₀, ↓reduceIte, ← hs₀, hacc.mp h₀, and_true]
    rcases eq_or_ne s s' with rfl | hss
    · cases σ <;> cases σ' <;> simp
    · simp [hss, Ne.symm hss]
  · simp only [h₀, ↓reduceIte, mt hacc.mpr h₀, Bool.false_eq_true, and_false]

/-- **Exact Feynman path-sum formula for real oracle circuits**: acceptance probability equals
`realOracleAcceptGap / 2 ^ h`. -/
theorem measureProb_ofRealOracleCodes_eq_acceptGap {m : ℕ} (hm : 0 < m)
    (O : ClassicalOracle) (gs : List RealOracleGateCode) (hgs : ∀ g ∈ gs, g.WellFormed m)
    (x : List Bool) :
    measureProb (Circuit.run (ofRealOracleCodes m O gs) (inputState m x)) (accepting m) =
      (realOracleAcceptGap O gs (List.ofFn (inputState m x)) : ℝ) /
        2 ^ realOracleHadamardCount gs := by
  have hnorm (g : ℤ) :
      ‖(g : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ realOracleHadamardCount gs‖ ^ 2 =
        (g : ℝ) ^ 2 / 2 ^ realOracleHadamardCount gs := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_intCast, mul_pow, sq_abs, ← pow_mul,
      mul_comm (realOracleHadamardCount gs) 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num),
      inv_pow, div_eq_mul_inv]
  rw [measureProb]
  simp only [run_ofRealOracleCodes_apply O gs hgs, hnorm, ← Finset.sum_div]
  congr 1
  have hsq : ∑ y ∈ accepting m,
      realOraclePathGap O gs (List.ofFn (inputState m x)) (List.ofFn y) ^ 2 =
      realOracleAcceptGap O gs (List.ofFn (inputState m x)) := by
    simp only [sq, realOraclePathGap, Finset.sum_mul_sum, realOracleAcceptGap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun π' _ =>
      sum_accepting_realOraclePathTerm_mul hm O gs _ _ _ (by simp)
  exact_mod_cast hsq

/-- **Exact Feynman path-sum formula for arbitrary unitary oracle circuits over
`classicalPhaseOracle O`.** -/
theorem oracleAcceptProb_eq_realOracleAcceptGap {m : ℕ} (hm : 0 < m) (O : ClassicalOracle)
    {gs : List UnitaryOracleGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    {x : List Bool} (hx : x.length ≤ m) :
    oracleAcceptProb m (classicalPhaseOracle O) gs x =
      (realOracleAcceptGap O (realifyOracleCodes m gs) (List.ofFn (inputState (m + 1) x)) : ℝ) /
        2 ^ realOracleHadamardCount (realifyOracleCodes m gs) := by
  rw [oracleAcceptProb_eq_realify hm O hgs hx]
  exact measureProb_ofRealOracleCodes_eq_acceptGap (Nat.succ_pos m) O
    (realifyOracleCodes m gs) (wellFormed_realifyOracleCodes hgs) x

/-- Polynomial-time computability of `realifyOracleCodes`. -/
theorem computableInPolyTime_realifyOracleCodes {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {gs : γ → List UnitaryOracleGateCode}
    (hr : ComputableInPolyTime r enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encUnitaryOracleGateCode)) :
    ComputableInPolyTime (fun c => realifyOracleCodes (r c) (gs c))
      enc (encList RealOracleGateCode.enc) := by
  have hgate : ComputableInPolyTime
      (fun p : ℕ × PhaseGateCode =>
        (PhaseGateCode.realCodes p.1 p.2).map RealOracleGateCode.gate)
      (encPair encUnary encPhaseGateCode) (encList RealOracleGateCode.enc) := by
    have hrc : ComputableInPolyTime
        (fun p : ℕ × PhaseGateCode => PhaseGateCode.realCodes p.1 p.2)
        (encPair encUnary encPhaseGateCode) (encList encGateCode) := by
      simp only [PhaseGateCode.realCodes, PhaseGateCode.phaseCodes]; fun_prop
    have hmap : ComputableInPolyTime
        (fun l : List GateCode => l.map RealOracleGateCode.gate)
        (encList encGateCode) (encList RealOracleGateCode.enc) := by
      have h1 : ComputableInPolyTime RealOracleGateCode.gate encGateCode RealOracleGateCode.enc :=
        (ComputableInPolyTime.sumInl encGateCode
          (encPair (encOption encUnary) (encList encUnary))).of_enc_eq fun _ => rfl
      fun_prop
    exact hmap.comp hrc
  have horacle : ComputableInPolyTime
      (fun p : ℕ × (OracleOpKind × Option ℕ × List ℕ) =>
        ([RealOracleGateCode.oracle p.2.2.1 p.2.2.2] : List RealOracleGateCode))
      (encPair encUnary encOracleCallPayload) (encList RealOracleGateCode.enc) := by
    have h1 : ComputableInPolyTime
        (fun p : ℕ × (OracleOpKind × Option ℕ × List ℕ) =>
          RealOracleGateCode.oracle p.2.2.1 p.2.2.2)
        (encPair encUnary encOracleCallPayload) RealOracleGateCode.enc :=
      ((ComputableInPolyTime.sumInr encGateCode
        (encPair (encOption encUnary) (encList encUnary))).comp (by fun_prop)).of_enc_eq
          fun _ => rfl
    fun_prop
  have hstep : ComputableInPolyTime
      (fun p : ℕ × UnitaryOracleGateCode => realifyOracleCode p.1 p.2)
      (encPair encUnary encUnitaryOracleGateCode) (encList RealOracleGateCode.enc) := by
    have hsum := ComputableInPolyTime.sumElimSnd
      (ea := encPhaseGateCode) (eb := encOracleCallPayload) (eg := encUnary)
      (ed := encList RealOracleGateCode.enc)
      (left := fun r c => (PhaseGateCode.realCodes r c).map RealOracleGateCode.gate)
      (right := fun _ payload => [RealOracleGateCode.oracle payload.2.1 payload.2.2])
      hgate horacle
    have hconv : ComputableInPolyTime
        (fun p : ℕ × UnitaryOracleGateCode =>
          (p.1, match p.2 with
            | .gate c => Sum.inl c
            | .oracle k c t => Sum.inr (k, c, t)))
        (encPair encUnary encUnitaryOracleGateCode)
        (encPair encUnary (encSum encPhaseGateCode encOracleCallPayload)) :=
      (ComputableInPolyTime.id' (encIn := encPair encUnary encUnitaryOracleGateCode)).of_enc_eq
        fun ⟨o, g⟩ => by
          cases g <;> simp [encPair_apply, encUnitaryOracleGateCode_gate,
            encUnitaryOracleGateCode_oracle]
    refine (hsum.comp hconv).of_enc_eq fun p => ?_
    rcases p with ⟨o, g⟩
    cases g <;> rfl
  unfold realifyOracleCodes
  exact ComputableInPolyTime.flatMapWith hstep hr hgs

end Papers.arxiv_2504_19470
