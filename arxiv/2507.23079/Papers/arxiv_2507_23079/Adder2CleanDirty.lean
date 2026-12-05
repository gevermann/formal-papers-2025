module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "A Classical-Quantum Adder
   with Constant Workspace and Linear Gates", arXiv:2507.23079,
   https://arxiv.org/abs/2507.23079. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_23079.StreamingAdder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Section 2.3 Adder with 2 Clean Ancillae, `n - 2` Dirty Ancillae, and `3n - 6` Toffolis

This module formalizes Figure 1 (right, `main.tex`, lines 190–191) and Section 2.3 / Figure 4
(`fig:add-2-clean-n-dirty`, `main.tex`, lines 278–299) of Craig Gidney,
*"A Classical-Quantum Adder with Constant Workspace and Linear Gates"* (`arXiv:2507.23079`).

## Main definitions

* `Papers.arxiv_2507_23079.targetAddMap`: exact reversible classical addition map on a target
  register.
* `Papers.arxiv_2507_23079.Adder2CleanDirtyWires`: pairwise-disjoint wire layout using 2 clean
  ancillae and `n - 2` dirty ancillae.
* `Papers.arxiv_2507_23079.Adder2CleanDirtyWires.adder2CleanDirty`: Section 2.3 adder
  (`fig:add-2-clean-n-dirty`) with optional control qubit and optional `carryIn` gating.

## Main results

* `Papers.arxiv_2507_23079.evalGates_doubleParityControlToffoli_ket`: double parity-control
  (`ZZ ∩ ZZ`) Toffoli equivalence (Figure 1, right).
* `Papers.arxiv_2507_23079.Adder2CleanDirtyWires.toffoliCountAlong_adder2CleanDirty`: exact
  Toffoli count (`3 * n - 6` for `n ≥ 3`, ungated; `≤ 3 * n` for all `n`).
* `Papers.arxiv_2507_23079.Adder2CleanDirtyWires.adder2CleanDirty_correct`: full quantum
  superposition correctness and uniform outcome distribution.
-/

public section

namespace Papers.arxiv_2507_23079

open Cslib.Quantum Finset

/-! ### Figure 1 (right): Double parity-control (`ZZ ∩ ZZ`) Toffoli equivalence -/

/-- **Double parity-control (`ZZ ∩ ZZ`) equivalence** (Figure 1, right; `main.tex`, lines 190–191):
conjugating control wire `c₁` by `CNOT(a → c₁)` and control wire `c₂` by `CNOT(b → c₂)` controls
the Toffoli on the intersection `(x c₁ ⊕ x a) ∧ (x c₂ ⊕ x b)` while restoring `c₁`, `c₂`, `a`, `b`.
-/
theorem evalGates_doubleParityControlToffoli_ket {N : ℕ} (a b c₁ c₂ t : Fin N)
    (ha₁ : a ≠ c₁) (hb₂ : b ≠ c₂) (ha₂ : a ≠ c₂) (hb₁ : b ≠ c₁)
    (hat : a ≠ t) (hbt : b ≠ t) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (x : Fin N → Bool) :
    evalGates [BasicGate.cnot a c₁ ha₁, BasicGate.cnot b c₂ hb₂,
      BasicGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t,
      BasicGate.cnot b c₂ hb₂, BasicGate.cnot a c₁ ha₁] (ket x) =
      ket (Function.update x t (x t ^^ ((x c₁ ^^ x a) && (x c₂ ^^ x b)))) := by
  simp only [evalGates_cons, evalGates_nil, BasicGate.eval_cnot_ket, BasicGate.eval_toffoli_ket]
  congr 1
  funext i
  by_cases hit : i = t
  · subst hit
    simp [h₁t, h₁t.symm, h₂t, h₂t.symm, h₁₂, h₁₂.symm, ha₂, hb₁]
  · by_cases hic1 : i = c₁
    · subst hic1
      simp [hit, ha₁, ha₂, hat, h₁₂]
    · by_cases hic2 : i = c₂
      · subst hic2
        simp [hit, hic1, hb₂, hbt, ha₂]
      · simp [hit, hic1, hic2]

/-! ### Shared classical addition map and bit-splitting helpers -/

private theorem bitsToNat_effOffset {m : ℕ} (b : Bool) (d : Fin m → Bool) :
    bitsToNat (effOffset b d) = b.toNat * bitsToNat d := by
  cases b
  · have h0 : effOffset false d = fun _ => false := funext fun i => by simp [effOffset_apply]
    rw [h0, bitsToNat_false]; simp
  · have h1 : effOffset true d = d := funext fun i => by simp [effOffset_apply]
    rw [h1]; simp

/-- Lower `m` bits of an `n`-bit modular addition agree with `m`-bit modular addition. -/
theorem addBits_take {n m : ℕ} (hmn : m ≤ n) (x d : Fin n → Bool) (c₀ : Bool) (i : Fin m) :
    addBits (fun j : Fin m => x ⟨j.val, by omega⟩) (fun j : Fin m => d ⟨j.val, by omega⟩) c₀ i =
      addBits x d c₀ ⟨i.val, by omega⟩ := by
  simp only [addBits_apply]
  congr 1
  refine carryBit_congr (fun j hj => ?_) (fun j hj => ?_)
  · rw [padBits_of_lt _ (by omega), padBits_of_lt _ (by omega)]
  · rw [padBits_of_lt _ (by omega), padBits_of_lt _ (by omega)]

private theorem carryBit_split {n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n)
    (x d : Fin n → Bool) (c₀ : Bool) (j : ℕ) :
    carryBit (padBits x) (padBits d) c₀ (n₁ + j) =
      carryBit
        (padBits (fun i : Fin n₂ => x ⟨n₁ + i.val, by omega⟩))
        (padBits (fun i : Fin n₂ => d ⟨n₁ + i.val, by omega⟩))
        (carryBit
          (padBits (fun i : Fin n₁ => x ⟨i.val, by omega⟩))
          (padBits (fun i : Fin n₁ => d ⟨i.val, by omega⟩))
          c₀ n₁) j := by
  subst hn
  exact carryBit_add x d c₀ j

/-- Upper `n₂` bits of an `(n₁ + n₂)`-bit addition equal the `n₂`-bit addition fed by `c_{n₁}`. -/
theorem addBits_split_top {n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n)
    (x d : Fin n → Bool) (c₀ : Bool) (i : Fin n₂) :
    addBits
      (fun j : Fin n₂ => x ⟨n₁ + j.val, by omega⟩)
      (fun j : Fin n₂ => d ⟨n₁ + j.val, by omega⟩)
      (carryBit
        (padBits (fun j : Fin n₁ => x ⟨j.val, by omega⟩))
        (padBits (fun j : Fin n₁ => d ⟨j.val, by omega⟩))
        c₀ n₁) i =
      addBits x d c₀ ⟨n₁ + i.val, by omega⟩ := by
  simp only [addBits_apply]
  rw [← carryBit_split hn x d c₀ i.val]

/-- Effective carry-in bit: `x carryIn` when ungated (`none`), or `x c && x carryIn` when gated
by `some ⟨c, _⟩`. -/
def gatedCarryIn {N : ℕ} (carryIn : Fin N) (ctrl : Option (Fin N))
    (gateCtrl : Option { c : Fin N // ctrl = some c }) (x : Fin N → Bool) : Bool :=
  match gateCtrl with
  | none => x carryIn
  | some ⟨c, _⟩ => x c && x carryIn

@[simp]
theorem gatedCarryIn_none {N : ℕ} (carryIn : Fin N) (ctrl : Option (Fin N)) (x : Fin N → Bool) :
    gatedCarryIn carryIn ctrl none x = x carryIn := by rfl

@[simp]
theorem gatedCarryIn_some {N : ℕ} (carryIn : Fin N) (ctrl : Option (Fin N)) (c : Fin N)
    (hc : ctrl = some c) (x : Fin N → Bool) :
    gatedCarryIn carryIn ctrl (some ⟨c, hc⟩) x = (x c && x carryIn) := by rfl

/-- Exact reversible classical transformation computed by our adders on an `N`-qubit computational
basis string `x`: updates `target` to `(target + ctrl · d + gatedCarryIn) mod 2^n` and leaves all
other qubits (`clean`, `dirty`, `carryIn`, `ctrl`, and spectators) invariant. -/
noncomputable def targetAddMap {N n : ℕ} (target : Fin n → Fin N) (carryIn : Fin N)
    (ctrl : Option (Fin N)) (gateCtrl : Option { c : Fin N // ctrl = some c })
    (d : Fin n → Bool) (x : Fin N → Bool) : Fin N → Bool :=
  let xb : Fin n → Bool := fun i => x (target i)
  let db : Fin n → Bool := effOffset (ctrlBit ctrl x) d
  let c0 : Bool := gatedCarryIn carryIn ctrl gateCtrl x
  fun q =>
    if hqt : ∃ i : Fin n, target i = q then
      addBits xb db c0 hqt.choose
    else x q

theorem targetAddMap_target {N n : ℕ} (target : Fin n → Fin N) (ht : Function.Injective target)
    (carryIn : Fin N) (ctrl : Option (Fin N)) (gateCtrl : Option { c : Fin N // ctrl = some c })
    (d : Fin n → Bool) (x : Fin N → Bool) (i : Fin n) :
    targetAddMap target carryIn ctrl gateCtrl d x (target i) =
      addBits (fun j => x (target j)) (effOffset (ctrlBit ctrl x) d)
        (gatedCarryIn carryIn ctrl gateCtrl x) i := by
  have hex : ∃ j : Fin n, target j = target i := ⟨i, rfl⟩
  have hch : hex.choose = i := ht hex.choose_spec
  simp only [targetAddMap, hex, ↓reduceDIte, hch]

theorem targetAddMap_of_not_target {N n : ℕ} (target : Fin n → Fin N) (carryIn : Fin N)
    (ctrl : Option (Fin N)) (gateCtrl : Option { c : Fin N // ctrl = some c })
    (d : Fin n → Bool) (x : Fin N → Bool) (q : Fin N) (hq : ∀ i : Fin n, target i ≠ q) :
    targetAddMap target carryIn ctrl gateCtrl d x q = x q := by
  have hno : ¬∃ i : Fin n, target i = q := fun ⟨i, hi⟩ => hq i hi
  simp only [targetAddMap, hno, ↓reduceDIte]

/-- Arithmetic specification of `targetAddMap` on the `n`-bit target register:
`(bitsToNat target + ctrl · bitsToNat d + gatedCarryIn) mod 2^n`. -/
theorem bitsToNat_targetAddMap {N n : ℕ} (target : Fin n → Fin N) (ht : Function.Injective target)
    (carryIn : Fin N) (ctrl : Option (Fin N)) (gateCtrl : Option { c : Fin N // ctrl = some c })
    (d : Fin n → Bool) (x : Fin N → Bool) :
    bitsToNat (fun i => targetAddMap target carryIn ctrl gateCtrl d x (target i)) =
      (bitsToNat (fun i => x (target i)) + (ctrlBit ctrl x).toNat * bitsToNat d +
        (gatedCarryIn carryIn ctrl gateCtrl x).toNat) % 2 ^ n := by
  have hfun :
      (fun i => targetAddMap target carryIn ctrl gateCtrl d x (target i)) =
        addBits (fun j => x (target j)) (effOffset (ctrlBit ctrl x) d)
          (gatedCarryIn carryIn ctrl gateCtrl x) :=
    funext fun i => targetAddMap_target target ht carryIn ctrl gateCtrl d x i
  rw [hfun, bitsToNat_addBits, bitsToNat_effOffset]

/-- Arithmetic specification of `targetAddMap` with gated `carryIn`:
`target ↦ (target + ctrl · (d + carryIn)) mod 2^n`. -/
theorem bitsToNat_targetAddMap_gated {N n : ℕ} (target : Fin n → Fin N)
    (ht : Function.Injective target) (carryIn c : Fin N) (d : Fin n → Bool) (x : Fin N → Bool) :
    bitsToNat (fun i => targetAddMap target carryIn (some c) (some ⟨c, rfl⟩) d x (target i)) =
      (bitsToNat (fun i => x (target i)) +
        (x c).toNat * (bitsToNat d + (x carryIn).toNat)) % 2 ^ n := by
  rw [bitsToNat_targetAddMap target ht]
  simp only [ctrlBit_some, gatedCarryIn_some]
  cases x c <;> simp [Nat.add_assoc]

/-- `targetAddMap` is injective (hence a reversible permutation on `Fin N → Bool`) whenever
`carryIn` and `ctrl` are disjoint from `target`. -/
theorem targetAddMap_injective {N n : ℕ} (target : Fin n → Fin N) (ht : Function.Injective target)
    (carryIn : Fin N) (hci : ∀ i, carryIn ≠ target i)
    (ctrl : Option (Fin N)) (hctrl : ∀ c, ctrl = some c → ∀ i, c ≠ target i)
    (gateCtrl : Option { c : Fin N // ctrl = some c }) (d : Fin n → Bool) :
    Function.Injective (targetAddMap target carryIn ctrl gateCtrl d) := by
  intro x₁ x₂ h
  have hout (q : Fin N) (hq : ∀ i : Fin n, target i ≠ q) : x₁ q = x₂ q := by
    have hqeq := congrFun h q
    rw [targetAddMap_of_not_target target carryIn ctrl gateCtrl d x₁ q hq,
      targetAddMap_of_not_target target carryIn ctrl gateCtrl d x₂ q hq] at hqeq
    exact hqeq
  have hci_eq : x₁ carryIn = x₂ carryIn := hout carryIn (fun i => (hci i).symm)
  have hctrl_eq : ctrlBit ctrl x₁ = ctrlBit ctrl x₂ := by
    cases hc : ctrl with
    | none => simp only [ctrlBit_none]
    | some c =>
      simp only [ctrlBit_some]
      exact hout c (fun i => (hctrl c hc i).symm)
  have hc0_eq :
      gatedCarryIn carryIn ctrl gateCtrl x₁ = gatedCarryIn carryIn ctrl gateCtrl x₂ := by
    cases gateCtrl with
    | none => simp only [gatedCarryIn_none, hci_eq]
    | some p =>
      rcases p with ⟨c, hc⟩
      simp only [gatedCarryIn_some, hout c (fun i => (hctrl c hc i).symm), hci_eq]
  have htgt_eq : (fun i => x₁ (target i)) = fun i => x₂ (target i) := by
    apply addBits_injective (effOffset (ctrlBit ctrl x₁) d)
      (gatedCarryIn carryIn ctrl gateCtrl x₁)
    funext i
    have hi := congrFun h (target i)
    rw [targetAddMap_target target ht, targetAddMap_target target ht, ← hctrl_eq, ← hc0_eq] at hi
    exact hi
  funext q
  by_cases hqt : ∃ i : Fin n, target i = q
  · obtain ⟨i, rfl⟩ := hqt
    exact congrFun htgt_eq i
  · exact hout q (fun i hi => hqt ⟨i, hi⟩)

/-! ### Section 2.3: Adder with 2 Clean Ancillae, `n - 2` Dirty Ancillae, and `3n - 6` Toffolis -/

/-- Pairwise-disjoint wire layout for the Section 2.3 adder (`fig:add-2-clean-n-dirty`) using
**2 clean ancillae** (`clean0`, `clean1`), `n - 2` **dirty ancillae**, `carryIn`, `n` target
qubits, and an optional control qubit `ctrl`. -/
structure Adder2CleanDirtyWires (N n : ℕ) where
  /-- First clean ancilla qubit (initialized and restored to `|0⟩`). -/
  clean0 : Fin N
  /-- Second clean ancilla qubit (initialized and restored to `|0⟩`). -/
  clean1 : Fin N
  /-- Carry-in qubit (read-only). -/
  carryIn : Fin N
  /-- Target register (`n` qubits). -/
  target : Fin n → Fin N
  /-- Dirty ancilla register (`n - 2` qubits, arbitrary initial state, restored identically). -/
  dirty : Fin (n - 2) → Fin N
  /-- Optional control qubit (`none` for uncontrolled, `some c` for controlled). -/
  ctrl : Option (Fin N)
  /-- `clean0` and `clean1` are distinct. -/
  clean0_ne_clean1 : clean0 ≠ clean1
  /-- `clean0` and `carryIn` are distinct. -/
  clean0_ne_carryIn : clean0 ≠ carryIn
  /-- `clean1` and `carryIn` are distinct. -/
  clean1_ne_carryIn : clean1 ≠ carryIn
  /-- Target wires are pairwise distinct. -/
  target_inj : Function.Injective target
  /-- Dirty wires are pairwise distinct. -/
  dirty_inj : Function.Injective dirty
  /-- `clean0` is disjoint from `target`. -/
  clean0_ne_target : ∀ i, clean0 ≠ target i
  /-- `clean1` is disjoint from `target`. -/
  clean1_ne_target : ∀ i, clean1 ≠ target i
  /-- `carryIn` is disjoint from `target`. -/
  carryIn_ne_target : ∀ i, carryIn ≠ target i
  /-- `dirty` is disjoint from `clean0`. -/
  dirty_ne_clean0 : ∀ i, dirty i ≠ clean0
  /-- `dirty` is disjoint from `clean1`. -/
  dirty_ne_clean1 : ∀ i, dirty i ≠ clean1
  /-- `dirty` is disjoint from `carryIn`. -/
  dirty_ne_carryIn : ∀ i, dirty i ≠ carryIn
  /-- `dirty` is disjoint from `target`. -/
  dirty_ne_target : ∀ i j, dirty i ≠ target j
  /-- `ctrl` (if present) is distinct from `clean0`. -/
  ctrl_ne_clean0 : ∀ c, ctrl = some c → c ≠ clean0
  /-- `ctrl` (if present) is distinct from `clean1`. -/
  ctrl_ne_clean1 : ∀ c, ctrl = some c → c ≠ clean1
  /-- `ctrl` (if present) is distinct from `carryIn`. -/
  ctrl_ne_carryIn : ∀ c, ctrl = some c → c ≠ carryIn
  /-- `ctrl` (if present) is disjoint from `target`. -/
  ctrl_ne_target : ∀ c, ctrl = some c → ∀ i, c ≠ target i
  /-- `ctrl` (if present) is disjoint from `dirty`. -/
  ctrl_ne_dirty : ∀ c, ctrl = some c → ∀ i, c ≠ dirty i

namespace Adder2CleanDirtyWires

/-- Clean ancilla set `{clean0, clean1}` (cardinality `2`). -/
def cleanFinset {N n : ℕ} (W : Adder2CleanDirtyWires N n) : Finset (Fin N) :=
  {W.clean0, W.clean1}

/-- Explicit characterization of `cleanFinset`. -/
theorem cleanFinset_eq {N n : ℕ} (W : Adder2CleanDirtyWires N n) :
    W.cleanFinset = {W.clean0, W.clean1} := by
  rfl

/-- The clean workspace of `Adder2CleanDirtyWires` consists of exactly `2` qubits. -/
theorem card_cleanFinset {N n : ℕ} (W : Adder2CleanDirtyWires N n) :
    W.cleanFinset.card = 2 := by
  simp [cleanFinset, W.clean0_ne_clean1]

/-- Projection to `StreamingWires N n`. -/
private abbrev toStreamingWires {N n : ℕ} (W : Adder2CleanDirtyWires N n) : StreamingWires N n where
  clean0 := W.clean0
  clean1 := W.clean1
  carryIn := W.carryIn
  target := W.target
  ctrl := W.ctrl
  clean0_ne_clean1 := W.clean0_ne_clean1
  clean0_ne_carryIn := W.clean0_ne_carryIn
  clean1_ne_carryIn := W.clean1_ne_carryIn
  target_inj := W.target_inj
  clean0_ne_target := W.clean0_ne_target
  clean1_ne_target := W.clean1_ne_target
  carryIn_ne_target := W.carryIn_ne_target
  ctrl_ne_clean0 := W.ctrl_ne_clean0
  ctrl_ne_clean1 := W.ctrl_ne_clean1
  ctrl_ne_carryIn := W.ctrl_ne_carryIn
  ctrl_ne_target := W.ctrl_ne_target

/-- Projection to `MergeDirtyWires W.toStreamingWires`. -/
private abbrev toMergeDirtyWires {N n : ℕ} (W : Adder2CleanDirtyWires N n) :
    MergeDirtyWires W.toStreamingWires where
  dirty := W.dirty
  dirty_inj := W.dirty_inj
  dirty_ne_clean0 := W.dirty_ne_clean0
  dirty_ne_clean1 := W.dirty_ne_clean1
  dirty_ne_carryIn := W.dirty_ne_carryIn
  dirty_ne_target := W.dirty_ne_target
  dirty_ne_ctrl := W.ctrl_ne_dirty

/-- Projection to `CarryXorWires N (n - 2)` on the lower `n - 2` target bits and `dirty`. -/
private abbrev toCarryXorWires {N n : ℕ} (W : Adder2CleanDirtyWires N n) :
    CarryXorWires N (n - 2) where
  dirty := W.dirty
  target := fun i => W.target ⟨i.val, by omega⟩
  carryIn := W.carryIn
  ctrl := W.ctrl
  dirty_inj := W.dirty_inj
  target_inj := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) (W.target_inj h))
  dirty_ne_target := fun i j => W.dirty_ne_target i ⟨j.val, by omega⟩
  carryIn_ne_dirty := fun i => (W.dirty_ne_carryIn i).symm
  carryIn_ne_target := fun i => W.carryIn_ne_target ⟨i.val, by omega⟩
  ctrl_ne_dirty := W.ctrl_ne_dirty
  ctrl_ne_target := fun c hc i => W.ctrl_ne_target c hc ⟨i.val, by omega⟩
  ctrl_ne_carryIn := W.ctrl_ne_carryIn

/-- **Section 2.3 Adder** (`fig:add-2-clean-n-dirty`, `main.tex`, lines 278–299):
runs the streaming vented adder with merged carry-XOR into `dirty`, followed by a classically
controlled single complemented carry-XOR phase correction targeting `dirty`.
* Workspace: `2` clean ancillae (`clean0`, `clean1`) + `n - 2` dirty ancillae.
* Toffoli gates (ungated): `3 * n - 6` for `n ≥ 3` (`0` for `n ≤ 1`, `1` for `n = 2`), independent
  of whether `ctrl` is `none` or `some c`.
* Toffoli gates (gated `carryIn`): `3 * n - 2` for `n ≥ 3` (`≤ 3 * n` for all `n`). -/
def adder2CleanDirty {N n : ℕ} (W : Adder2CleanDirtyWires N n) (d : Fin n → Bool)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) : AdaptiveCircuit N (n - 2) :=
  AdaptiveCircuit.bind
    (W.toStreamingWires.streamingAdder d (some W.toMergeDirtyWires) gateCtrl)
    (fun out =>
      let dLo : Fin (n - 2) → Bool := fun i => d ⟨i.val, by omega⟩
      match gateCtrl with
      | none =>
          AdaptiveCircuit.unitary (W.toCarryXorWires.singleCarryPhaseFixGates dLo out)
      | some ⟨c, hc⟩ =>
          AdaptiveCircuit.unitary
            (W.toCarryXorWires.singleCarryPhaseFixGatedGates c W.clean0 hc
              (fun i => (W.dirty_ne_clean0 i).symm)
              (fun i => W.clean0_ne_target ⟨i.val, by omega⟩)
              W.clean0_ne_carryIn (W.ctrl_ne_clean0 c hc).symm dLo out))

/-- Exact branch-independent Toffoli count of `adder2CleanDirty`. -/
theorem toffoliCountAlong_adder2CleanDirty {N n : ℕ} (W : Adder2CleanDirtyWires N n)
    (d : Fin n → Bool) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (out : Fin (n - 2) → Bool) :
    (W.adder2CleanDirty d gateCtrl).toffoliCountAlong out =
      match n with
      | 0 => 0
      | 1 => if gateCtrl.isSome then 1 else 0
      | 2 => if gateCtrl.isSome then 3 else 1
      | k + 3 => 3 * (k + 3) - 6 + if gateCtrl.isSome then 4 else 0 := by
  unfold adder2CleanDirty
  rw [AdaptiveCircuit.toffoliCountAlong_bind, StreamingWires.toffoliCountAlong_streamingAdder]
  cases gateCtrl with
  | none =>
    simp only [AdaptiveCircuit.toffoliCountAlong_unitary,
      CarryXorWires.gateListToffoliCount_singleCarryPhaseFixGates]
    match n with
    | 0 | 1 | 2 => simp
    | k + 3 =>
      have hne : k + 3 - 2 ≠ 0 := by omega
      simp only [hne, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      omega
  | some p =>
    rcases p with ⟨c, hc⟩
    simp only [AdaptiveCircuit.toffoliCountAlong_unitary,
      CarryXorWires.gateListToffoliCount_singleCarryPhaseFixGatedGates]
    match n with
    | 0 | 1 | 2 => simp
    | k + 3 =>
      have hne : k + 3 - 2 ≠ 0 := by omega
      simp only [hne, Option.isSome_some, ↓reduceIte]
      omega

/-- Exact `3 * n - 6` Toffoli count for `n ≥ 3` (ungated; identical for uncontrolled and
controlled variants with `gateCtrl = none`). -/
theorem toffoliCountAlong_adder2CleanDirty_ungated {N n : ℕ} (W : Adder2CleanDirtyWires N n)
    (d : Fin n → Bool) (hn : 3 ≤ n) (out : Fin (n - 2) → Bool) :
    (W.adder2CleanDirty d none).toffoliCountAlong out = 3 * n - 6 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [W.toffoliCountAlong_adder2CleanDirty d none out]
  simp

/-- Linear upper bound `≤ 3 * n` Toffolis for all `n : ℕ` (both ungated and gated `carryIn`). -/
theorem toffoliCountAlong_adder2CleanDirty_le {N n : ℕ} (W : Adder2CleanDirtyWires N n)
    (d : Fin n → Bool) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (out : Fin (n - 2) → Bool) :
    (W.adder2CleanDirty d gateCtrl).toffoliCountAlong out ≤ 3 * n := by
  rw [W.toffoliCountAlong_adder2CleanDirty]
  match n with
  | 0 => simp
  | 1 | 2 => dsimp only; split_ifs <;> omega
  | k + 3 => dsimp only; split_ifs <;> omega

/-- Exact Kraus-branch action of `adder2CleanDirty` on any computational basis state `|x⟩` with
clean ancillae initialized to `|0⟩`: cancels all vented phases and restores `clean0`, `clean1`,
and all `n - 2` dirty ancillae identically. -/
theorem evalBranch_adder2CleanDirty_ket {N n : ℕ} (W : Adder2CleanDirtyWires N n)
    (d : Fin n → Bool) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (out : Fin (n - 2) → Bool) (x : Fin N → Bool)
    (hclean : AdaptiveCircuit.CleanZero W.cleanFinset x) :
    (W.adder2CleanDirty d gateCtrl).evalBranch out (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - 2) •
        ket (targetAddMap W.target W.carryIn W.ctrl gateCtrl d x) := by
  have hc0 : x W.clean0 = false :=
    (AdaptiveCircuit.cleanZero_iff.mp hclean) W.clean0 (by simp [cleanFinset])
  have hc1 : x W.clean1 = false :=
    (AdaptiveCircuit.cleanZero_iff.mp hclean) W.clean1 (by simp [cleanFinset])
  have hout : out ∘ Fin.castAdd 0 = out := funext fun j => congrArg out (Fin.ext rfl)
  unfold adder2CleanDirty
  rw [AdaptiveCircuit.evalBranch_bind, hout,
    StreamingWires.evalBranch_streamingAdder_ket W.toStreamingWires d (some W.toMergeDirtyWires)
      gateCtrl out x hc0 hc1,
    map_smul]
  set x1 := W.toStreamingWires.streamingAdderMap d (some W.toMergeDirtyWires) gateCtrl x
  let xb : Fin n → Bool := fun i => x (W.target i)
  let db : Fin n → Bool := effOffset (ctrlBit W.ctrl x) d
  let c0 : Bool := W.toStreamingWires.effCarryIn gateCtrl x
  let xbLo : Fin (n - 2) → Bool := fun i => xb ⟨i.val, by omega⟩
  let dLo : Fin (n - 2) → Bool := fun i => d ⟨i.val, by omega⟩
  let dbLo : Fin (n - 2) → Bool := effOffset (ctrlBit W.ctrl x) dLo
  have hc0_eq : c0 = gatedCarryIn W.carryIn W.ctrl gateCtrl x := by
    cases gateCtrl with
    | none => simp only [c0, StreamingWires.effCarryIn_none, gatedCarryIn_none]
    | some p =>
      rcases p with ⟨c, hc⟩
      simp only [c0, StreamingWires.effCarryIn_some, gatedCarryIn_some]
  have hdbLo : (fun j : Fin (n - 2) => db ⟨j.val, by omega⟩) = dbLo :=
    funext fun j => by simp only [db, dbLo, dLo, effOffset_apply]
  have hx1_targetLo :
      (fun i : Fin (n - 2) => x1 (W.toCarryXorWires.target i)) = addBits xbLo dbLo c0 := by
    funext i
    simp only [x1, W.toStreamingWires.streamingAdderMap_target]
    rw [← hdbLo]
    exact (addBits_take (by omega) xb db c0 i).symm
  have hx1_ctrl : ctrlBit W.ctrl x1 = ctrlBit W.ctrl x := by
    cases hc : W.ctrl with
    | none => simp only [ctrlBit_none]
    | some c =>
      simp only [ctrlBit_some]
      exact W.toStreamingWires.streamingAdderMap_other d (some W.toMergeDirtyWires) gateCtrl x c
        (fun i => (W.ctrl_ne_target c hc i).symm)
        (fun M hM j => by injection hM with h1; subst h1; exact (W.ctrl_ne_dirty c hc j).symm)
  have hx1_ci : x1 W.carryIn = x W.carryIn :=
    W.toStreamingWires.streamingAdderMap_other d (some W.toMergeDirtyWires) gateCtrl x W.carryIn
      (fun i => (W.carryIn_ne_target i).symm)
      (fun M hM j => by injection hM with h1; subst h1; exact W.dirty_ne_carryIn j)
  have hx1_c0 : x1 W.clean0 = false := by
    simp only [x1, W.toStreamingWires.streamingAdderMap_other d (some W.toMergeDirtyWires) gateCtrl
        x W.clean0 (fun i => (W.clean0_ne_target i).symm)
        (fun M hM j => by injection hM with h1; subst h1; exact W.dirty_ne_clean0 j), hc0]
  have hcarry_eq (j : Fin (n - 2)) :
      carryBit (padBits (complBits (addBits xbLo dbLo c0))) (padBits dbLo) c0 (j.val + 1) =
        carryBit (padBits xb) (padBits db) c0 (j.val + 1) := by
    rw [carryBit_compl_addBits xbLo dbLo c0 (by omega)]
    refine carryBit_congr (fun i hi => ?_) (fun i hi => ?_)
    · rw [padBits_of_lt _ (by omega), padBits_of_lt _ (by omega)]
    · rw [padBits_of_lt _ (by omega), padBits_of_lt _ (by omega)]
      simp only [dbLo, db, dLo, effOffset_apply]
  have hstep2 :
      (match gateCtrl with
        | none => AdaptiveCircuit.unitary (W.toCarryXorWires.singleCarryPhaseFixGates dLo out)
        | some ⟨c, hc⟩ =>
            AdaptiveCircuit.unitary
              (W.toCarryXorWires.singleCarryPhaseFixGatedGates c W.clean0 hc
                (fun i => (W.dirty_ne_clean0 i).symm)
                (fun i => W.clean0_ne_target ⟨i.val, by omega⟩)
                W.clean0_ne_carryIn (W.ctrl_ne_clean0 c hc).symm dLo out)
        ).evalBranch (out ∘ Fin.natAdd (n - 2)) (ket x1) =
        (∏ j : Fin (n - 2), phaseSign (out j) (carryBit (padBits xb) (padBits db) c0 (j.val + 1))) •
          ket (targetAddMap W.target W.carryIn W.ctrl gateCtrl d x) := by
    have hket_eq :
        (fun q =>
          if hq : ∃ j : Fin (n - 2), W.dirty j = q then
            x1 q ^^ carryBit (padBits xb) (padBits db) c0 (hq.choose.val + 1)
          else x1 q) = targetAddMap W.target W.carryIn W.ctrl gateCtrl d x := by
      funext q
      by_cases hqd : ∃ j : Fin (n - 2), W.dirty j = q
      · obtain ⟨j, rfl⟩ := hqd
        have hex : ∃ k : Fin (n - 2), W.dirty k = W.dirty j := ⟨j, rfl⟩
        have hch : hex.choose = j := W.dirty_inj hex.choose_spec
        simp only [hex, ↓reduceDIte, hch, x1,
          W.toStreamingWires.streamingAdderMap_dirty,
          targetAddMap_of_not_target _ _ _ _ _ _ _ (fun i => (W.dirty_ne_target j i).symm),
          xb, db, c0, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · simp only [hqd, ↓reduceDIte]
        by_cases hqt : ∃ i : Fin n, W.target i = q
        · obtain ⟨i, rfl⟩ := hqt
          simp only [x1, W.toStreamingWires.streamingAdderMap_target,
            targetAddMap_target W.target W.target_inj, ← hc0_eq, c0]
        · simp only [x1,
            W.toStreamingWires.streamingAdderMap_other d (some W.toMergeDirtyWires) gateCtrl x q
              (fun i hi => hqt ⟨i, hi⟩)
              (fun M hM j hj => by injection hM with h1; subst h1; exact hqd ⟨j, hj⟩),
            targetAddMap_of_not_target _ _ _ _ _ _ _ (fun i hi => hqt ⟨i, hi⟩)]
    cases gateCtrl with
    | none =>
      rw [AdaptiveCircuit.evalBranch_unitary, CarryXorWires.evalGates_singleCarryPhaseFixGates_ket]
      have h1 : (fun i : Fin (n - 2) => x1 (W.toCarryXorWires.target i)) = addBits xbLo dbLo c0 :=
        hx1_targetLo
      have h2 : ctrlBit W.toCarryXorWires.ctrl x1 = ctrlBit W.ctrl x := hx1_ctrl
      have h3 : x1 W.toCarryXorWires.carryIn = c0 := by
        simp only [c0, StreamingWires.effCarryIn_none, hx1_ci]
      simp only [h1, h2, h3]
      simp_rw [show effOffset (ctrlBit W.ctrl x) dLo = dbLo from rfl, hcarry_eq]
      exact congrArg _ (congrArg ket hket_eq)
    | some p =>
      rcases p with ⟨c, hc⟩
      rw [AdaptiveCircuit.evalBranch_unitary,
        CarryXorWires.evalGates_singleCarryPhaseFixGatedGates_ket W.toCarryXorWires c W.clean0 hc
          _ _ _ _ dLo out x1 hx1_c0]
      have hx1_c : x1 c = x c := by simpa [hc] using hx1_ctrl
      have h1 : (fun i : Fin (n - 2) => x1 (W.toCarryXorWires.target i)) = addBits xbLo dbLo c0 :=
        hx1_targetLo
      have h2 : x1 c = ctrlBit W.ctrl x := by simp [hx1_c, hc]
      have h3 : (x1 c && x1 W.toCarryXorWires.carryIn) = c0 := by
        simp only [hx1_c, hx1_ci, c0, StreamingWires.effCarryIn_some]
      simp_rw [h1, h3, h2, show effOffset (ctrlBit W.ctrl x) dLo = dbLo from rfl, hcarry_eq]
      exact congrArg _ (congrArg ket hket_eq)
  rw [hstep2, smul_smul]
  congr 1
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hprod1 :
      ∏ j : Fin (n - 2),
        phaseSign (out j) (carryBit (padBits xb) (padBits db) c0 (j.val + 1)) *
          phaseSign (out j) (carryBit (padBits xb) (padBits db) c0 (j.val + 1)) = 1 := by
    refine Finset.prod_eq_one fun j _ => phaseSign_mul_self _ _
  simp only [hprod1, mul_one, xb, db, c0]

/-- **Full Quantum Superposition Correctness of `adder2CleanDirty`** (`fig:add-2-clean-n-dirty`,
`main.tex`, lines 278–299): for **every** unit quantum state `ψ : Qubits N` whose 2 clean ancillae
`{clean0, clean1}` are initialized to `|0⟩` (with arbitrary entangled/superposed values on `target`,
`dirty`, `carryIn`, `ctrl`, and any spectator qubits):
1. the `n - 2` vented measurement outcomes are **uniformly distributed** on `Fin (n - 2) → Bool`;
2. for **every** measurement outcome `out`, the normalized post-measurement state equals the exact
   coherent unitary addition `permLinearMap (targetAddMap W.target W.carryIn W.ctrl gateCtrl d) ψ`,
   restoring both clean ancillae to `|0⟩` and all `n - 2` dirty ancillae to their exact input state.
-/
theorem adder2CleanDirty_correct {N n : ℕ} (W : Adder2CleanDirtyWires N n) (d : Fin n → Bool)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (ψ : Qubits N) (hψ : ‖ψ‖ = 1) (hclean : AdaptiveCircuit.SupportedOnClean W.cleanFinset ψ) :
    (W.adder2CleanDirty d gateCtrl).outcomePMF ψ hψ =
        Cslib.Probability.PMF.uniformOfFintype (Fin (n - 2) → Bool) ∧
      ∀ out : Fin (n - 2) → Bool,
        (W.adder2CleanDirty d gateCtrl).postState out ψ =
          AdaptiveCircuit.permLinearMap (targetAddMap W.target W.carryIn W.ctrl gateCtrl d) ψ :=
  AdaptiveCircuit.correct_of_basis_action (W.adder2CleanDirty d gateCtrl) W.cleanFinset
    (targetAddMap W.target W.carryIn W.ctrl gateCtrl d)
    (targetAddMap_injective W.target W.target_inj W.carryIn W.carryIn_ne_target W.ctrl
      W.ctrl_ne_target gateCtrl d)
    (fun out x hx => W.evalBranch_adder2CleanDirty_ket d gateCtrl out x hx) ψ hψ hclean

/-- Canonical minimal-width uncontrolled layout for `adder2CleanDirty` on `n + (n - 2) + 3` qubits
(`2` clean + `1` carryIn + `n` target + `n - 2` dirty). -/
def canonical (n : ℕ) : Adder2CleanDirtyWires (n + (n - 2) + 3) n where
  clean0 := ⟨0, by omega⟩
  clean1 := ⟨1, by omega⟩
  carryIn := ⟨2, by omega⟩
  target := fun i => ⟨3 + i.val, by omega⟩
  dirty := fun j => ⟨3 + n + j.val, by omega⟩
  ctrl := none
  clean0_ne_clean1 := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean0_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean1_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  target_inj := fun _ _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  dirty_inj := fun _ _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  clean0_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  clean1_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  carryIn_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  dirty_ne_clean0 := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  dirty_ne_clean1 := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  dirty_ne_carryIn := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  dirty_ne_target := fun _ _ h => by simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_clean0 := fun _ hc => nomatch hc
  ctrl_ne_clean1 := fun _ hc => nomatch hc
  ctrl_ne_carryIn := fun _ hc => nomatch hc
  ctrl_ne_target := fun _ hc => nomatch hc
  ctrl_ne_dirty := fun _ hc => nomatch hc

/-- Wire accessors for `Adder2CleanDirtyWires.canonical`. -/
theorem canonical_clean0 (n : ℕ) : (canonical n).clean0 = ⟨0, by omega⟩ := by rfl
/-- Second clean wire of `Adder2CleanDirtyWires.canonical`. -/
theorem canonical_clean1 (n : ℕ) : (canonical n).clean1 = ⟨1, by omega⟩ := by rfl
/-- Carry-in wire of `Adder2CleanDirtyWires.canonical`. -/
theorem canonical_carryIn (n : ℕ) : (canonical n).carryIn = ⟨2, by omega⟩ := by rfl
/-- Target wire `i` of `Adder2CleanDirtyWires.canonical`. -/
theorem canonical_target (n : ℕ) (i : Fin n) :
    (canonical n).target i = ⟨3 + i.val, by omega⟩ := by rfl
/-- Control option of `Adder2CleanDirtyWires.canonical` is `none`. -/
theorem canonical_ctrl (n : ℕ) : (canonical n).ctrl = none := by rfl

/-- Canonical minimal-width controlled layout for `adder2CleanDirty` on `n + (n - 2) + 4` qubits
(`2` clean + `1` carryIn + `n` target + `n - 2` dirty + `1` ctrl; `0` additional workspace). -/
def canonicalControlled (n : ℕ) : Adder2CleanDirtyWires (n + (n - 2) + 4) n where
  clean0 := ⟨0, by omega⟩
  clean1 := ⟨1, by omega⟩
  carryIn := ⟨2, by omega⟩
  target := fun i => ⟨3 + i.val, by omega⟩
  dirty := fun j => ⟨3 + n + j.val, by omega⟩
  ctrl := some ⟨n + (n - 2) + 3, by omega⟩
  clean0_ne_clean1 := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean0_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean1_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  target_inj := fun _ _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  dirty_inj := fun _ _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  clean0_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  clean1_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  carryIn_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  dirty_ne_clean0 := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  dirty_ne_clean1 := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  dirty_ne_carryIn := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  dirty_ne_target := fun _ _ h => by simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_clean0 := fun _ hc h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_clean1 := fun _ hc h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_carryIn := fun _ hc h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_target := fun _ hc _ h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_dirty := fun _ hc _ h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega

end Adder2CleanDirtyWires

end Papers.arxiv_2507_23079
