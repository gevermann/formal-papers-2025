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


public import Papers.arxiv_2507_23079.Adder2CleanDirty
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.4 Constant-Workspace Adder (`3` Clean Ancillae, `4n` Toffolis) & Controlled Variants

This module formalizes Section 2.4 (`fig:add-3-clean`, `fig:add-3-clean-controlled`,
`main.tex`, lines 300–360) of Craig Gidney, *"A Classical-Quantum Adder with Constant Workspace
and Linear Gates"* (`arXiv:2507.23079`), together with the Figure 6 `d = 279` counterexample and
gated-`carry_in` repair, canonical minimal-width layouts, and joint non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2507_23079.Adder3CleanWires`: pairwise-disjoint wire layout using **3 clean
  ancillae** (`clean0`, `clean1`, `carryMid`) and **0 dirty ancillae**.
* `Papers.arxiv_2507_23079.Adder3CleanWires.adder3Clean`: 5-step borrowing-back-and-forth
  constant-workspace adder (`fig:add-3-clean`, `fig:add-3-clean-controlled`).

## Main results

* `Papers.arxiv_2507_23079.Adder3CleanWires.card_cleanFinset`: constant workspace of `3` clean
  ancillae.
* `Papers.arxiv_2507_23079.Adder3CleanWires.toffoliCountAlong_adder3Clean_ungated`,
  `Papers.arxiv_2507_23079.Adder3CleanWires.toffoliCountAlong_adder3Clean_le`: exact Toffoli
  count `4 * n - 8 - n % 2` (`n ≥ 5`) and `≤ 4 * n` for all `n`.
* `Papers.arxiv_2507_23079.Adder3CleanWires.adder3Clean_correct`: full quantum superposition
  correctness and uniform outcome distribution.
* `Papers.arxiv_2507_23079.controlled_adder3Clean_zero_overhead`,
  `Papers.arxiv_2507_23079.fig6_ungated_carryIn_counterexample`,
  `Papers.arxiv_2507_23079.fig6_gated_controlled_adder3Clean_correct`: zero-overhead control,
  Figure 6 `carry_in` counterexample, and repaired gated-`carry_in` controlled adder.
* `Papers.arxiv_2507_23079.adder2CleanDirty_nonvacuous_n6_d43`,
  `Papers.arxiv_2507_23079.adder3Clean_nonvacuous_n9_d279`: joint non-vacuity witnesses on
  intended-domain superposed states.
-/

public section

namespace Papers.arxiv_2507_23079

open Cslib.Quantum Finset

/-! ### Section 2.4: Constant-Workspace Adder with 3 Clean Ancillae, 0 Dirty, and `4n` Toffolis -/

/-- Pairwise-disjoint wire layout for the Section 2.4 constant-workspace adder (`fig:add-3-clean`,
`fig:add-3-clean-controlled`) using **3 clean ancillae** (`clean0`, `clean1`, `carryMid`),
**0 dirty ancillae**, `carryIn`, `n` target qubits, and an optional control qubit `ctrl`. -/
structure Adder3CleanWires (N n : ℕ) where
  /-- First streaming clean ancilla qubit (`|0⟩ ↦ |0⟩`). -/
  clean0 : Fin N
  /-- Second streaming clean ancilla qubit (`|0⟩ ↦ |0⟩`). -/
  clean1 : Fin N
  /-- Third clean ancilla holding the bottom-to-top carry qubit `c_{⌊n/2⌋}` (`|0⟩ ↦ |0⟩`). -/
  carryMid : Fin N
  /-- Carry-in qubit (read-only). -/
  carryIn : Fin N
  /-- Target register (`n` qubits). -/
  target : Fin n → Fin N
  /-- Optional control qubit (`none` for uncontrolled, `some c` for controlled). -/
  ctrl : Option (Fin N)
  /-- `clean0` and `clean1` are distinct. -/
  clean0_ne_clean1 : clean0 ≠ clean1
  /-- `clean0` and `carryMid` are distinct. -/
  clean0_ne_carryMid : clean0 ≠ carryMid
  /-- `clean1` and `carryMid` are distinct. -/
  clean1_ne_carryMid : clean1 ≠ carryMid
  /-- `clean0` and `carryIn` are distinct. -/
  clean0_ne_carryIn : clean0 ≠ carryIn
  /-- `clean1` and `carryIn` are distinct. -/
  clean1_ne_carryIn : clean1 ≠ carryIn
  /-- `carryMid` and `carryIn` are distinct. -/
  carryMid_ne_carryIn : carryMid ≠ carryIn
  /-- Target wires are pairwise distinct. -/
  target_inj : Function.Injective target
  /-- `clean0` is disjoint from `target`. -/
  clean0_ne_target : ∀ i, clean0 ≠ target i
  /-- `clean1` is disjoint from `target`. -/
  clean1_ne_target : ∀ i, clean1 ≠ target i
  /-- `carryMid` is disjoint from `target`. -/
  carryMid_ne_target : ∀ i, carryMid ≠ target i
  /-- `carryIn` is disjoint from `target`. -/
  carryIn_ne_target : ∀ i, carryIn ≠ target i
  /-- `ctrl` (if present) is distinct from `clean0`. -/
  ctrl_ne_clean0 : ∀ c, ctrl = some c → c ≠ clean0
  /-- `ctrl` (if present) is distinct from `clean1`. -/
  ctrl_ne_clean1 : ∀ c, ctrl = some c → c ≠ clean1
  /-- `ctrl` (if present) is distinct from `carryMid`. -/
  ctrl_ne_carryMid : ∀ c, ctrl = some c → c ≠ carryMid
  /-- `ctrl` (if present) is distinct from `carryIn`. -/
  ctrl_ne_carryIn : ∀ c, ctrl = some c → c ≠ carryIn
  /-- `ctrl` (if present) is disjoint from `target`. -/
  ctrl_ne_target : ∀ c, ctrl = some c → ∀ i, c ≠ target i

/-- Exact number of vented measurement bits produced by `adder3Clean`, structured to match the
five-step composition without dependent casts (`adder3CleanVents n = n - 2`). -/
abbrev adder3CleanVents (n : ℕ) : ℕ :=
  match n with
  | 0 | 1 | 2 => 0
  | n' + 3 => ((n' + 3) / 2 - 1) + (((n' + 3) - (n' + 3) / 2 - 2) + (1 + 0))

@[simp]
theorem adder3CleanVents_eq (n : ℕ) : adder3CleanVents n = n - 2 := by
  match n with
  | 0 | 1 | 2 => rfl
  | n' + 3 => dsimp only [adder3CleanVents]; omega

namespace Adder3CleanWires

/-- Clean ancilla set `{clean0, clean1, carryMid}` (cardinality `3`, zero dirty ancillae). -/
def cleanFinset {N n : ℕ} (W : Adder3CleanWires N n) : Finset (Fin N) :=
  {W.clean0, W.clean1, W.carryMid}

/-- The constant workspace of `Adder3CleanWires` consists of exactly `3` clean ancilla qubits. -/
theorem card_cleanFinset {N n : ℕ} (W : Adder3CleanWires N n) :
    W.cleanFinset.card = 3 := by
  simp [cleanFinset, W.clean0_ne_clean1, W.clean0_ne_carryMid, W.clean1_ne_carryMid]

/-- Full `n`-bit streaming wires (used for the trivial base cases `n ≤ 2`). -/
private abbrev toFullStreamingWires {N n : ℕ} (W : Adder3CleanWires N n) : StreamingWires N n where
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

/-- Step 1 streaming wires on the bottom half `target[0 .. ⌊n/2⌋ - 1]`. -/
private abbrev botStreamingWires {N n : ℕ} (W : Adder3CleanWires N n) :
    StreamingWires N (n / 2) where
  clean0 := W.clean0
  clean1 := W.clean1
  carryIn := W.carryIn
  target := fun i => W.target ⟨i.val, by omega⟩
  ctrl := W.ctrl
  clean0_ne_clean1 := W.clean0_ne_clean1
  clean0_ne_carryIn := W.clean0_ne_carryIn
  clean1_ne_carryIn := W.clean1_ne_carryIn
  target_inj := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) (W.target_inj h))
  clean0_ne_target := fun i => W.clean0_ne_target ⟨i.val, by omega⟩
  clean1_ne_target := fun i => W.clean1_ne_target ⟨i.val, by omega⟩
  carryIn_ne_target := fun i => W.carryIn_ne_target ⟨i.val, by omega⟩
  ctrl_ne_clean0 := W.ctrl_ne_clean0
  ctrl_ne_clean1 := W.ctrl_ne_clean1
  ctrl_ne_carryIn := W.ctrl_ne_carryIn
  ctrl_ne_target := fun c hc i => W.ctrl_ne_target c hc ⟨i.val, by omega⟩

/-- Steps 2–3 `Adder2CleanDirtyWires` on the top half `target[⌊n/2⌋ .. n - 1]`, with
`carryIn := carryMid` and borrowing the bottom half `target[0 .. n₂ - 3]` as dirty workspace. -/
private abbrev topAdder2Wires {N n : ℕ} (W : Adder3CleanWires N n) :
    Adder2CleanDirtyWires N (n - n / 2) where
  clean0 := W.clean0
  clean1 := W.clean1
  carryIn := W.carryMid
  target := fun i => W.target ⟨n / 2 + i.val, by omega⟩
  dirty := fun j => W.target ⟨j.val, by omega⟩
  ctrl := W.ctrl
  clean0_ne_clean1 := W.clean0_ne_clean1
  clean0_ne_carryIn := W.clean0_ne_carryMid
  clean1_ne_carryIn := W.clean1_ne_carryMid
  target_inj := fun _ _ h =>
    Fin.ext (by have := congrArg (Fin.val : Fin n → ℕ) (W.target_inj h); dsimp at this; omega)
  dirty_inj := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) (W.target_inj h))
  clean0_ne_target := fun i => W.clean0_ne_target ⟨n / 2 + i.val, by omega⟩
  clean1_ne_target := fun i => W.clean1_ne_target ⟨n / 2 + i.val, by omega⟩
  carryIn_ne_target := fun i => W.carryMid_ne_target ⟨n / 2 + i.val, by omega⟩
  dirty_ne_clean0 := fun j => (W.clean0_ne_target ⟨j.val, by omega⟩).symm
  dirty_ne_clean1 := fun j => (W.clean1_ne_target ⟨j.val, by omega⟩).symm
  dirty_ne_carryIn := fun j => (W.carryMid_ne_target ⟨j.val, by omega⟩).symm
  dirty_ne_target := fun _ _ h => by
    have := congrArg (Fin.val : Fin n → ℕ) (W.target_inj h)
    dsimp at this
    omega
  ctrl_ne_clean0 := W.ctrl_ne_clean0
  ctrl_ne_clean1 := W.ctrl_ne_clean1
  ctrl_ne_carryIn := W.ctrl_ne_carryMid
  ctrl_ne_target := fun c hc i => W.ctrl_ne_target c hc ⟨n / 2 + i.val, by omega⟩
  ctrl_ne_dirty := fun c hc j => W.ctrl_ne_target c hc ⟨j.val, by omega⟩

/-- Step 5 `CarryXorWires` on the bottom half `target[0 .. ⌊n/2⌋ - 1]`, borrowing the top half
`target[⌊n/2⌋ .. 2⌊n/2⌋ - 1]` as dirty workspace. -/
private abbrev botCarryXorWires {N n : ℕ} (W : Adder3CleanWires N n) : CarryXorWires N (n / 2) where
  dirty := fun j => W.target ⟨n / 2 + j.val, by omega⟩
  target := fun i => W.target ⟨i.val, by omega⟩
  carryIn := W.carryIn
  ctrl := W.ctrl
  dirty_inj := fun _ _ h =>
    Fin.ext (by have := congrArg (Fin.val : Fin n → ℕ) (W.target_inj h); dsimp at this; omega)
  target_inj := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) (W.target_inj h))
  dirty_ne_target := fun _ _ h => by
    have := congrArg (Fin.val : Fin n → ℕ) (W.target_inj h)
    dsimp at this
    omega
  carryIn_ne_dirty := fun j => W.carryIn_ne_target ⟨n / 2 + j.val, by omega⟩
  carryIn_ne_target := fun i => W.carryIn_ne_target ⟨i.val, by omega⟩
  ctrl_ne_dirty := fun c hc j => W.ctrl_ne_target c hc ⟨n / 2 + j.val, by omega⟩
  ctrl_ne_target := fun c hc i => W.ctrl_ne_target c hc ⟨i.val, by omega⟩
  ctrl_ne_carryIn := W.ctrl_ne_carryIn

/-- **Section 2.4 Constant-Workspace Adder** (`fig:add-3-clean`, `fig:add-3-clean-controlled`,
`main.tex`, lines 328–360):
splits `n` into `n₁ = ⌊n/2⌋` and `n₂ = ⌈n/2⌉` and executes the exact 5 borrowing steps:
1. Bottom `streamingAdderWithCarryOut` writing `c_{n₁}` into `carryMid` (`n₁` Toffolis ungated).
2. Top `streamingAdder` with `carryIn := carryMid` and merged carry-XOR into `bot[0..n₂-3]`
   (`n₂ - 1` Toffolis).
3. Top single carry-XOR phase correction targeting `bot[0..n₂-3]` (`2n₂ - 5` Toffolis for `n₂ ≥ 3`),
   composed with Step 2 as `W.topAdder2Wires.adder2CleanDirty dTop none`.
4. Vent `carryMid` in the `X` basis (`0` Toffolis, `1` vent bit), resetting `carryMid` to `|0⟩`.
5. Bottom double carry-XOR phase correction targeting `top[0..n₁-1]` (`4n₁ - 2` Toffolis ungated),
   resolving all `n₁ - 1` bottom vents plus the vented `carryMid` bit simultaneously.

Uses **3 clean ancillae**, **0 dirty ancillae**, and `4 * n - 8 - n % 2` Toffoli gates (for `n ≥ 5`,
ungated; `4 * n - 2 - n % 2` when `carryIn` is gated; always `≤ 4 * n`). -/
def adder3Clean {N n : ℕ} (W : Adder3CleanWires N n) (d : Fin n → Bool)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) :
    AdaptiveCircuit N (adder3CleanVents n) :=
  match n with
  | 0 => W.toFullStreamingWires.streamingAdder d none gateCtrl
  | 1 => W.toFullStreamingWires.streamingAdder d none gateCtrl
  | 2 => W.toFullStreamingWires.streamingAdder d none gateCtrl
  | n' + 3 =>
      let n₁ := (n' + 3) / 2
      let n₂ := (n' + 3) - (n' + 3) / 2
      let dBot : Fin n₁ → Bool := fun i => d ⟨i.val, by omega⟩
      let dTop : Fin n₂ → Bool := fun i => d ⟨n₁ + i.val, by omega⟩
      AdaptiveCircuit.bind
        (W.botStreamingWires.streamingAdderWithCarryOut dBot W.carryMid
          W.clean0_ne_carryMid W.clean1_ne_carryMid W.carryMid_ne_carryIn.symm
          (fun i => (W.carryMid_ne_target ⟨i.val, by omega⟩).symm) W.ctrl_ne_carryMid gateCtrl)
        (fun out₁ =>
          AdaptiveCircuit.bind
            (W.topAdder2Wires.adder2CleanDirty dTop none)
            (fun _ =>
              AdaptiveCircuit.bind (AdaptiveCircuit.ventX W.carryMid)
                (fun outMid =>
                  let maskBot : Fin n₁ → Bool := fun j =>
                    if hj : j.val < n₁ - 1 then out₁ ⟨j.val, hj⟩ else outMid 0
                  match gateCtrl with
                  | none =>
                      AdaptiveCircuit.unitary
                        (W.botCarryXorWires.doubleCarryPhaseFixGates dBot maskBot)
                  | some ⟨c, hc⟩ =>
                      AdaptiveCircuit.unitary
                        (W.botCarryXorWires.doubleCarryPhaseFixGatedGates c W.clean0 hc
                          (fun j => W.clean0_ne_target ⟨n₁ + j.val, by omega⟩)
                          (fun i => W.clean0_ne_target ⟨i.val, by omega⟩)
                          W.clean0_ne_carryIn (W.ctrl_ne_clean0 c hc).symm dBot maskBot))))

/-- Exact branch-independent Toffoli count of `adder3Clean` for all `n : ℕ`. -/
theorem toffoliCountAlong_adder3Clean {N n : ℕ} (W : Adder3CleanWires N n) (d : Fin n → Bool)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (out : Fin (adder3CleanVents n) → Bool) :
    (W.adder3Clean d gateCtrl).toffoliCountAlong out =
      match n with
      | 0 => 0
      | 1 => if gateCtrl.isSome then 1 else 0
      | 2 => if gateCtrl.isSome then 3 else 1
      | 3 => if gateCtrl.isSome then 10 else 4
      | 4 => if gateCtrl.isSome then 15 else 9
      | k + 5 => 4 * (k + 5) - 8 - (k + 5) % 2 + if gateCtrl.isSome then 6 else 0 := by
  match n with
  | 0 =>
    simp [adder3Clean, StreamingWires.toffoliCountAlong_streamingAdder]
  | 1 =>
    simp [adder3Clean, StreamingWires.toffoliCountAlong_streamingAdder]
  | 2 =>
    simp only [adder3Clean, StreamingWires.toffoliCountAlong_streamingAdder]
    split_ifs <;> omega
  | n' + 3 =>
    dsimp only [adder3Clean]
    simp only [AdaptiveCircuit.toffoliCountAlong_bind,
      StreamingWires.toffoliCountAlong_streamingAdderWithCarryOut,
      AdaptiveCircuit.toffoliCountAlong_ventX, zero_add]
    have hbot_ne : (n' + 3) / 2 ≠ 0 := by omega
    cases n' with
    | zero =>
      rw [Adder2CleanDirtyWires.toffoliCountAlong_adder2CleanDirty]
      cases gateCtrl with
      | none =>
        simp only [AdaptiveCircuit.toffoliCountAlong_unitary,
          CarryXorWires.gateListToffoliCount_doubleCarryPhaseFixGates, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, hbot_ne]
        rfl
      | some p =>
        rcases p with ⟨c, hc⟩
        simp only [AdaptiveCircuit.toffoliCountAlong_unitary,
          CarryXorWires.gateListToffoliCount_doubleCarryPhaseFixGatedGates, Option.isSome_some,
          ↓reduceIte, hbot_ne]
        rfl
    | succ n'' =>
      cases n'' with
      | zero =>
        rw [Adder2CleanDirtyWires.toffoliCountAlong_adder2CleanDirty]
        cases gateCtrl with
        | none =>
          simp only [AdaptiveCircuit.toffoliCountAlong_unitary,
            CarryXorWires.gateListToffoliCount_doubleCarryPhaseFixGates, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, hbot_ne]
          rfl
        | some p =>
          rcases p with ⟨c, hc⟩
          simp only [AdaptiveCircuit.toffoliCountAlong_unitary,
            CarryXorWires.gateListToffoliCount_doubleCarryPhaseFixGatedGates, Option.isSome_some,
            ↓reduceIte, hbot_ne]
          rfl
      | succ k =>
        rw [Adder2CleanDirtyWires.toffoliCountAlong_adder2CleanDirty_ungated _ _ (by omega)]
        cases gateCtrl with
        | none =>
          simp only [AdaptiveCircuit.toffoliCountAlong_unitary,
            CarryXorWires.gateListToffoliCount_doubleCarryPhaseFixGates, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, hbot_ne]
          omega
        | some p =>
          rcases p with ⟨c, hc⟩
          simp only [AdaptiveCircuit.toffoliCountAlong_unitary,
            CarryXorWires.gateListToffoliCount_doubleCarryPhaseFixGatedGates, Option.isSome_some,
            ↓reduceIte, hbot_ne]
          omega

/-- Exact `4 * n - 8 - n % 2` Toffoli count for `n ≥ 5` (ungated; identical for uncontrolled and
controlled variants with `gateCtrl = none`), matching `main.tex`, line 353 (`n - 1` streaming
Toffolis plus `3 * n - 7 - n % 2` carry-XOR Toffolis = `4 * n - 8 - n % 2`). -/
theorem toffoliCountAlong_adder3Clean_ungated {N n : ℕ} (W : Adder3CleanWires N n)
    (d : Fin n → Bool) (hn : 5 ≤ n) (out : Fin (adder3CleanVents n) → Bool) :
    (W.adder3Clean d none).toffoliCountAlong out = 4 * n - 8 - n % 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [W.toffoliCountAlong_adder3Clean d none out]
  simp

/-- Linear upper bound `≤ 4 * n` Toffolis for every `n : ℕ` (both ungated and gated `carryIn`). -/
theorem toffoliCountAlong_adder3Clean_le {N n : ℕ} (W : Adder3CleanWires N n) (d : Fin n → Bool)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (out : Fin (adder3CleanVents n) → Bool) :
    (W.adder3Clean d gateCtrl).toffoliCountAlong out ≤ 4 * n := by
  rw [W.toffoliCountAlong_adder3Clean]
  match n with
  | 0 => simp
  | 1 | 2 | 3 | 4 => dsimp only; split_ifs <;> omega
  | k + 5 => dsimp only; split_ifs <;> omega

/-- Exact Kraus-branch action of `adder3Clean` on any computational basis state `|x⟩` with all 3
clean ancillae `{clean0, clean1, carryMid}` initialized to `|0⟩`. -/
theorem evalBranch_adder3Clean_ket {N n : ℕ} (W : Adder3CleanWires N n) (d : Fin n → Bool)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (out : Fin (adder3CleanVents n) → Bool) (x : Fin N → Bool)
    (hclean : AdaptiveCircuit.CleanZero W.cleanFinset x) :
    (W.adder3Clean d gateCtrl).evalBranch out (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (adder3CleanVents n) •
        ket (targetAddMap W.target W.carryIn W.ctrl gateCtrl d x) := by
  have hc0 : x W.clean0 = false :=
    (AdaptiveCircuit.cleanZero_iff.mp hclean) W.clean0 (by simp [cleanFinset])
  have hc1 : x W.clean1 = false :=
    (AdaptiveCircuit.cleanZero_iff.mp hclean) W.clean1 (by simp [cleanFinset])
  have hcm : x W.carryMid = false :=
    (AdaptiveCircuit.cleanZero_iff.mp hclean) W.carryMid (by simp [cleanFinset])
  match n with
  | 0 | 1 | 2 =>
    have hc0_eq : W.toFullStreamingWires.effCarryIn gateCtrl x =
        gatedCarryIn W.carryIn W.ctrl gateCtrl x := by
      cases gateCtrl with
      | none => simp only [StreamingWires.effCarryIn_none, gatedCarryIn_none]
      | some p =>
        rcases p with ⟨c, hc⟩
        simp only [StreamingWires.effCarryIn_some, gatedCarryIn_some]
    dsimp only [adder3Clean]
    rw [StreamingWires.evalBranch_streamingAdder_ket W.toFullStreamingWires d none gateCtrl out x
      hc0 hc1]
    have hprod : (∏ j : Fin 0, phaseSign (out j)
        (carryBit (padBits (fun i => x (W.toFullStreamingWires.target i)))
          (padBits (effOffset (ctrlBit W.toFullStreamingWires.ctrl x) d))
          (W.toFullStreamingWires.effCarryIn gateCtrl x) (j.val + 1))) = 1 :=
      Finset.prod_eq_one fun j _ => j.elim0
    simp only [adder3CleanVents, Nat.sub_self, Nat.zero_sub, Nat.reduceSub, hprod, pow_zero,
      mul_one, one_smul]
    congr 1
    funext q
    by_cases hqt : ∃ i, W.target i = q
    · obtain ⟨i, rfl⟩ := hqt
      rw [W.toFullStreamingWires.streamingAdderMap_target,
        targetAddMap_target W.target W.target_inj, hc0_eq]
    · rw [W.toFullStreamingWires.streamingAdderMap_other d none gateCtrl x q
          (fun i hi => hqt ⟨i, hi⟩) (fun _ h => nomatch h),
        targetAddMap_of_not_target _ _ _ _ _ _ _ (fun i hi => hqt ⟨i, hi⟩)]
  | n' + 3 =>
    let n₁ := (n' + 3) / 2
    let n₂ := (n' + 3) - (n' + 3) / 2
    have hn_split : n₁ + n₂ = n' + 3 := by omega
    let xb : Fin (n' + 3) → Bool := fun i => x (W.target i)
    let db : Fin (n' + 3) → Bool := effOffset (ctrlBit W.ctrl x) d
    let c0 : Bool := W.toFullStreamingWires.effCarryIn gateCtrl x
    have hc0_eq : c0 = gatedCarryIn W.carryIn W.ctrl gateCtrl x := by
      cases gateCtrl with
      | none => simp only [c0, StreamingWires.effCarryIn_none, gatedCarryIn_none]
      | some p =>
        rcases p with ⟨c, hc⟩
        simp only [c0, StreamingWires.effCarryIn_some, gatedCarryIn_some]
    let dBot : Fin n₁ → Bool := fun i => d ⟨i.val, by omega⟩
    let dTop : Fin n₂ → Bool := fun i => d ⟨n₁ + i.val, by omega⟩
    let xBot : Fin n₁ → Bool := fun i => xb ⟨i.val, by omega⟩
    let dbBot : Fin n₁ → Bool := effOffset (ctrlBit W.ctrl x) dBot
    let xTop : Fin n₂ → Bool := fun i => xb ⟨n₁ + i.val, by omega⟩
    let dbTop : Fin n₂ → Bool := effOffset (ctrlBit W.ctrl x) dTop
    have hdbBot : (fun j : Fin n₁ => db ⟨j.val, by omega⟩) = dbBot :=
      funext fun j => by simp only [db, dbBot, dBot, effOffset_apply]
    have hdbTop : (fun j : Fin n₂ => db ⟨n₁ + j.val, by omega⟩) = dbTop :=
      funext fun j => by simp only [db, dbTop, dTop, effOffset_apply]
    let cMid : Bool := carryBit (padBits xBot) (padBits dbBot) c0 n₁
    let out₁ : Fin (n₁ - 1) → Bool := out ∘ Fin.castAdd ((n₂ - 2) + (1 + 0))
    let outRest := out ∘ Fin.natAdd (n₁ - 1)
    let outMid : Fin 1 → Bool :=
      (outRest ∘ Fin.natAdd (n₂ - 2)) ∘ Fin.castAdd 0
    dsimp only [adder3Clean]
    simp only [AdaptiveCircuit.evalBranch_bind]
    -- Stage 1: bottom streaming adder with carry-out into `carryMid`
    rw [StreamingWires.evalBranch_streamingAdderWithCarryOut_ket W.botStreamingWires dBot
        W.carryMid W.clean0_ne_carryMid W.clean1_ne_carryMid W.carryMid_ne_carryIn.symm
        (fun i => (W.carryMid_ne_target ⟨i.val, by omega⟩).symm) W.ctrl_ne_carryMid gateCtrl
        out₁ x hc0 hc1 hcm,
      map_smul, map_smul, map_smul]
    set x1 := W.botStreamingWires.streamingAdderWithCarryOutMap dBot W.carryMid gateCtrl x
    have hx1_clean : AdaptiveCircuit.CleanZero W.topAdder2Wires.cleanFinset x1 := by
      rw [AdaptiveCircuit.cleanZero_iff]
      intro q hq
      rw [Adder2CleanDirtyWires.cleanFinset_eq] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · simp only [x1, W.botStreamingWires.streamingAdderWithCarryOutMap_other dBot W.carryMid
            gateCtrl x W.clean0 W.clean0_ne_carryMid
            (fun i => (W.clean0_ne_target ⟨i.val, by omega⟩).symm), hc0]
      · simp only [x1, W.botStreamingWires.streamingAdderWithCarryOutMap_other dBot W.carryMid
            gateCtrl x W.clean1 W.clean1_ne_carryMid
            (fun i => (W.clean1_ne_target ⟨i.val, by omega⟩).symm), hc1]
    -- Stages 2–3: top `adder2CleanDirty` borrowing bottom half as dirty ancillae
    rw [Adder2CleanDirtyWires.evalBranch_adder2CleanDirty_ket W.topAdder2Wires dTop none _ x1
        hx1_clean,
      map_smul, map_smul]
    set x2 := targetAddMap W.topAdder2Wires.target W.carryMid W.ctrl none dTop x1
    have hx1_cm : x1 W.carryMid = cMid := by
      simp only [x1, W.botStreamingWires.streamingAdderWithCarryOutMap_carryOut dBot W.carryMid
          gateCtrl x (by omega), cMid, xBot, dbBot, xb, dBot, c0]
      cases gateCtrl with
      | none => simp only [StreamingWires.effCarryIn_none]; rfl
      | some p => rcases p with ⟨c, hc⟩; simp only [StreamingWires.effCarryIn_some]; rfl
    have hx1_ctrl : ctrlBit W.ctrl x1 = ctrlBit W.ctrl x := by
      cases hc : W.ctrl with
      | none => simp only [ctrlBit_none]
      | some c =>
        simp only [ctrlBit_some]
        exact W.botStreamingWires.streamingAdderWithCarryOutMap_other dBot W.carryMid gateCtrl x c
          (W.ctrl_ne_carryMid c hc) (fun i => (W.ctrl_ne_target c hc ⟨i.val, by omega⟩).symm)
    have hx1_top (i : Fin n₂) : x1 (W.target ⟨n₁ + i.val, by omega⟩) = xTop i :=
      W.botStreamingWires.streamingAdderWithCarryOutMap_other dBot W.carryMid gateCtrl x _
        (W.carryMid_ne_target ⟨n₁ + i.val, by omega⟩).symm
        (fun j hj => by
          have := congrArg (Fin.val : Fin (n' + 3) → ℕ) (W.target_inj hj); dsimp at this; omega)
    have hx2_cm : x2 W.carryMid = cMid := by
      simp only [x2,
        targetAddMap_of_not_target _ _ _ _ _ _ _ (fun _ => (W.carryMid_ne_target _).symm), hx1_cm]
    -- Stage 4: vent `carryMid`
    rw [AdaptiveCircuit.evalBranch_ventX, ventStep_ket, hx2_cm, map_smul]
    set x3 := Function.update x2 W.carryMid false
    have hx3_eq : x3 = targetAddMap W.target W.carryIn W.ctrl gateCtrl d x := by
      funext q
      by_cases hqm : q = W.carryMid
      · subst hqm
        simp only [x3, Function.update_self,
          targetAddMap_of_not_target _ _ _ _ _ _ _ (fun i => (W.carryMid_ne_target i).symm), hcm]
      · simp only [x3, Function.update_of_ne hqm]
        by_cases hqt : ∃ i : Fin (n' + 3), W.target i = q
        · obtain ⟨i, rfl⟩ := hqt
          rw [targetAddMap_target W.target W.target_inj, ← hc0_eq]
          by_cases hi : i.val < n₁
          · have hnt : ∀ j : Fin n₂, W.topAdder2Wires.target j ≠ W.target i := fun j h => by
              have := congrArg (Fin.val : Fin (n' + 3) → ℕ) (W.target_inj h); dsimp at this; omega
            have hbot_ci : W.botStreamingWires.effCarryIn gateCtrl x = c0 := by
              cases gateCtrl with
              | none => simp only [c0, StreamingWires.effCarryIn_none]
              | some p => rcases p with ⟨c, hc⟩; simp only [c0, StreamingWires.effCarryIn_some]
            simp only [x2, targetAddMap_of_not_target _ _ _ _ _ _ _ hnt, x1]
            rw [show W.target i = W.botStreamingWires.target ⟨i.val, hi⟩ from rfl,
              W.botStreamingWires.streamingAdderWithCarryOutMap_target dBot W.carryMid gateCtrl x
                ⟨i.val, hi⟩ (W.carryMid_ne_target i).symm, hbot_ci]
            rw [show effOffset (ctrlBit W.ctrl x) dBot = dbBot from rfl, ← hdbBot]
            exact addBits_take (by omega) xb db c0 ⟨i.val, hi⟩
          · let jTop : Fin n₂ := ⟨i.val - n₁, by omega⟩
            have hteq : W.target i = W.topAdder2Wires.target jTop :=
              congrArg W.target (Fin.ext (by simp [jTop]; omega))
            simp only [x2, hteq,
              targetAddMap_target W.topAdder2Wires.target W.topAdder2Wires.target_inj,
              gatedCarryIn_none]
            have hfun : (fun j : Fin n₂ => x1 (W.topAdder2Wires.target j)) = xTop :=
              funext fun j => hx1_top j
            rw [hfun, hx1_ctrl, hx1_cm]
            have hsplit := addBits_split_top hn_split xb db c0 jTop
            have hind : (⟨n₁ + jTop.val, by omega⟩ : Fin (n' + 3)) = i :=
              Fin.ext (by simp [jTop]; omega)
            rw [hind, hdbBot, hdbTop] at hsplit
            exact hsplit
        · have hnt2 : ∀ j : Fin n₂, W.topAdder2Wires.target j ≠ q :=
            fun j h => hqt ⟨⟨n₁ + j.val, by omega⟩, h⟩
          simp only [x2, targetAddMap_of_not_target _ _ _ _ _ _ _ (fun i hi => hqt ⟨i, hi⟩),
            targetAddMap_of_not_target _ _ _ _ _ _ _ hnt2, x1,
            W.botStreamingWires.streamingAdderWithCarryOutMap_other dBot W.carryMid gateCtrl x q
              hqm (fun j hj => hqt ⟨⟨j.val, by omega⟩, hj⟩)]
    -- Stage 5: bottom double carry-XOR phase correction targeting top half
    rw [hx3_eq]
    set xF := targetAddMap W.target W.carryIn W.ctrl gateCtrl d x
    have hxF_bot :
        (fun i : Fin n₁ => xF (W.botCarryXorWires.target i)) = addBits xBot dbBot c0 := by
      funext i
      simp only [xF, targetAddMap_target W.target W.target_inj, ← hc0_eq]
      rw [← hdbBot]
      exact (addBits_take (by omega) xb db c0 i).symm
    have hxF_ctrl : ctrlBit W.ctrl xF = ctrlBit W.ctrl x := by
      cases hc : W.ctrl with
      | none => simp only [ctrlBit_none]
      | some c =>
        simp only [ctrlBit_some]
        exact targetAddMap_of_not_target _ _ _ _ _ _ _ (fun i => (W.ctrl_ne_target c hc i).symm)
    have hxF_ci : xF W.carryIn = x W.carryIn :=
      targetAddMap_of_not_target _ _ _ _ _ _ _ (fun i => (W.carryIn_ne_target i).symm)
    have hxF_c0 : xF W.clean0 = false := by
      simp only [xF,
        targetAddMap_of_not_target _ _ _ _ _ _ _ (fun i => (W.clean0_ne_target i).symm), hc0]
    let maskBot : Fin n₁ → Bool := fun j =>
      if hj : j.val < n₁ - 1 then out₁ ⟨j.val, hj⟩ else outMid 0
    have hcarryBot (j : Fin n₁) :
        carryBit (padBits (complBits (addBits xBot dbBot c0))) (padBits dbBot) c0 (j.val + 1) =
          carryBit (padBits xBot) (padBits dbBot) c0 (j.val + 1) :=
      carryBit_compl_addBits xBot dbBot c0 (by omega)
    have hstep5 :
        (match gateCtrl with
          | none =>
              AdaptiveCircuit.unitary (W.botCarryXorWires.doubleCarryPhaseFixGates dBot maskBot)
          | some ⟨c, hc⟩ =>
              AdaptiveCircuit.unitary
                (W.botCarryXorWires.doubleCarryPhaseFixGatedGates c W.clean0 hc
                  (fun j => W.clean0_ne_target ⟨n₁ + j.val, by omega⟩)
                  (fun i => W.clean0_ne_target ⟨i.val, by omega⟩)
                  W.clean0_ne_carryIn (W.ctrl_ne_clean0 c hc).symm dBot maskBot)
          ).evalBranch ((outRest ∘ Fin.natAdd (n₂ - 2)) ∘ Fin.natAdd 1) (ket xF) =
          (∏ j : Fin n₁,
            phaseSign (maskBot j) (carryBit (padBits xBot) (padBits dbBot) c0 (j.val + 1))) •
            ket xF := by
      cases gateCtrl with
      | none =>
        rw [AdaptiveCircuit.evalBranch_unitary,
          CarryXorWires.evalGates_doubleCarryPhaseFixGates_ket]
        have h1 : (fun i : Fin ((n' + 3) / 2) => xF (W.botCarryXorWires.target i)) =
            addBits xBot dbBot c0 := hxF_bot
        have h2 : ctrlBit W.botCarryXorWires.ctrl xF = ctrlBit W.ctrl x := hxF_ctrl
        have h3 : xF W.botCarryXorWires.carryIn = c0 := by
          simp only [c0, StreamingWires.effCarryIn_none, hxF_ci]
        rw [h1, h2, h3]
        simp_rw [show effOffset (ctrlBit W.ctrl x) dBot = dbBot from rfl, hcarryBot]
        rfl
      | some p =>
        rcases p with ⟨c, hc⟩
        rw [AdaptiveCircuit.evalBranch_unitary,
          CarryXorWires.evalGates_doubleCarryPhaseFixGatedGates_ket W.botCarryXorWires c W.clean0
            hc _ _ _ _ dBot maskBot xF hxF_c0]
        have hxF_c : xF c = x c := by simpa [hc] using hxF_ctrl
        have h1 : (fun i : Fin ((n' + 3) / 2) => xF (W.botCarryXorWires.target i)) =
            addBits xBot dbBot c0 := hxF_bot
        have h2 : xF c = ctrlBit W.ctrl x := by simp [hxF_c, hc]
        have h3 : (xF c && xF W.botCarryXorWires.carryIn) = c0 := by
          simp only [hxF_c, hxF_ci, c0, StreamingWires.effCarryIn_some]
        rw [h1, h3, h2]
        simp_rw [show effOffset (ctrlBit W.ctrl x) dBot = dbBot from rfl, hcarryBot]
        rfl
    rw [hstep5, smul_smul, smul_smul, smul_smul]
    congr 1
    -- Split `∏ j : Fin n₁` into `∏ j : Fin (n₁ - 1)` and the final `carryMid` factor
    have hprod_split :
        (∏ j : Fin n₁,
          phaseSign (maskBot j) (carryBit (padBits xBot) (padBits dbBot) c0 (j.val + 1))) =
          (∏ j : Fin (n₁ - 1),
            phaseSign (out₁ j) (carryBit (padBits xBot) (padBits dbBot) c0 (j.val + 1))) *
            phaseSign (outMid 0) cMid := by
      have heq_n1 : (n₁ - 1) + 1 = n₁ := by omega
      let e : Fin ((n₁ - 1) + 1) ≃ Fin n₁ := finCongr heq_n1
      rw [← Fintype.prod_equiv e _ (fun j : Fin n₁ =>
        phaseSign (maskBot j) (carryBit (padBits xBot) (padBits dbBot) c0 (j.val + 1)))
        (fun _ => rfl), Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp only [maskBot, e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, j.isLt, ↓reduceDIte,
          Fin.eta]
      · have hnotlt : ¬(e (Fin.last (n₁ - 1))).val < n₁ - 1 := by simp [e]
        have hval : (e (Fin.last (n₁ - 1))).val + 1 = n₁ := by simp [e]; omega
        simp only [maskBot, hnotlt, ↓reduceDIte, hval, cMid]
    have hphase_mid :
        (if outMid 0 && cMid then (-1 : ℂ) else 1) = phaseSign (outMid 0) cMid :=
      (phaseSign_eq _ _).symm
    rw [hprod_split, hphase_mid]
    set Pbot : ℂ :=
      ∏ j : Fin (n₁ - 1),
        phaseSign (out₁ j) (carryBit (padBits xBot) (padBits dbBot) c0 (j.val + 1))
    have hPbot_sq : Pbot * Pbot = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => phaseSign_mul_self _ _
    have hpow :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (adder3CleanVents (n' + 3)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n₁ - 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n₂ - 2) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [adder3CleanVents, ← pow_add, ← pow_succ]
      congr 1
    have hPbot_lhs :
        (∏ j : Fin (n₁ - 1), phaseSign (out₁ j)
          (carryBit (padBits (fun i : Fin n₁ => x (W.botStreamingWires.target i)))
            (padBits (effOffset (ctrlBit W.botStreamingWires.ctrl x) dBot))
            (W.botStreamingWires.effCarryIn gateCtrl x) (j.val + 1))) = Pbot := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hbot_ci : W.botStreamingWires.effCarryIn gateCtrl x = c0 := by
        cases gateCtrl with
        | none => simp only [c0, StreamingWires.effCarryIn_none]
        | some p => rcases p with ⟨c, hc⟩; simp only [c0, StreamingWires.effCarryIn_some]
      simp only [hbot_ci, xBot, xb, dbBot, c0]
    rw [hPbot_lhs, hpow]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n₁ - 1) * Pbot *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n₂ - 2) *
            (phaseSign (outMid 0) cMid * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (Pbot * phaseSign (outMid 0) cMid)
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n₁ - 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n₂ - 2) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Pbot * Pbot) *
            (phaseSign (outMid 0) cMid * phaseSign (outMid 0) cMid) := by ring
      _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n₁ - 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n₂ - 2) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          rw [hPbot_sq, phaseSign_mul_self, mul_one, mul_one]

/-- **Main Theorem: Full Quantum Superposition Correctness of the Constant-Workspace Linear-Gate
Adder (`adder3Clean`)** (Abstract, Sections 1, 2.4, 3; `fig:add-3-clean`, `main.tex`, lines 91–93,
300–360):
for **every** register width `n : ℕ`, classical offset `d : Fin n → Bool`, and unit quantum state
`ψ : Qubits N` whose **3 clean ancillae** `{clean0, clean1, carryMid}` are initialized to `|0⟩`
(with **0 dirty ancillae** and arbitrary entangled/superposed inputs on `target`, `carryIn`, `ctrl`,
and spectators):
1. the measurement outcome distribution is **uniform** on `Fin (adder3CleanVents n) → Bool`
   (`adder3CleanVents n = n - 2`);
2. for **every** measurement record `out`, the normalized post-measurement state equals the exact
   coherent unitary addition `permLinearMap (targetAddMap W.target W.carryIn W.ctrl gateCtrl d) ψ`,
   restoring all 3 clean ancillae to `|0⟩`. -/
theorem adder3Clean_correct {N n : ℕ} (W : Adder3CleanWires N n) (d : Fin n → Bool)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (ψ : Qubits N) (hψ : ‖ψ‖ = 1) (hclean : AdaptiveCircuit.SupportedOnClean W.cleanFinset ψ) :
    (W.adder3Clean d gateCtrl).outcomePMF ψ hψ =
        Cslib.Probability.PMF.uniformOfFintype (Fin (adder3CleanVents n) → Bool) ∧
      ∀ out : Fin (adder3CleanVents n) → Bool,
        (W.adder3Clean d gateCtrl).postState out ψ =
          AdaptiveCircuit.permLinearMap (targetAddMap W.target W.carryIn W.ctrl gateCtrl d) ψ :=
  AdaptiveCircuit.correct_of_basis_action (W.adder3Clean d gateCtrl) W.cleanFinset
    (targetAddMap W.target W.carryIn W.ctrl gateCtrl d)
    (targetAddMap_injective W.target W.target_inj W.carryIn W.carryIn_ne_target W.ctrl
      W.ctrl_ne_target gateCtrl d)
    (fun out x hx => W.evalBranch_adder3Clean_ket d gateCtrl out x hx) ψ hψ hclean

/-- Canonical minimal-width uncontrolled layout for `adder3Clean` on `n + 4` qubits
(`3` clean ancillae + `1` carryIn + `n` target; `0` dirty ancillae). -/
def canonical (n : ℕ) : Adder3CleanWires (n + 4) n where
  clean0 := ⟨0, by omega⟩
  clean1 := ⟨1, by omega⟩
  carryMid := ⟨2, by omega⟩
  carryIn := ⟨3, by omega⟩
  target := fun i => ⟨4 + i.val, by omega⟩
  ctrl := none
  clean0_ne_clean1 := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean0_ne_carryMid := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean1_ne_carryMid := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean0_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean1_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  carryMid_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  target_inj := fun _ _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  clean0_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  clean1_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  carryMid_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  carryIn_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_clean0 := fun _ hc => nomatch hc
  ctrl_ne_clean1 := fun _ hc => nomatch hc
  ctrl_ne_carryMid := fun _ hc => nomatch hc
  ctrl_ne_carryIn := fun _ hc => nomatch hc
  ctrl_ne_target := fun _ hc => nomatch hc

/-- Canonical minimal-width controlled layout for `adder3Clean` on `n + 5` qubits
(`3` clean ancillae + `1` carryIn + `n` target + `1` ctrl; `0` additional workspace). -/
def canonicalControlled (n : ℕ) : Adder3CleanWires (n + 5) n where
  clean0 := ⟨0, by omega⟩
  clean1 := ⟨1, by omega⟩
  carryMid := ⟨2, by omega⟩
  carryIn := ⟨3, by omega⟩
  target := fun i => ⟨4 + i.val, by omega⟩
  ctrl := some ⟨n + 4, by omega⟩
  clean0_ne_clean1 := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean0_ne_carryMid := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean1_ne_carryMid := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean0_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  clean1_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  carryMid_ne_carryIn := by intro h; simp only [Fin.mk.injEq] at h; omega
  target_inj := fun _ _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  clean0_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  clean1_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  carryMid_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  carryIn_ne_target := fun _ h => by simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_clean0 := fun _ hc h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_clean1 := fun _ hc h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_carryMid := fun _ hc h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_carryIn := fun _ hc h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega
  ctrl_ne_target := fun _ hc _ h => by
    injection hc with h1; subst h1; simp only [Fin.mk.injEq] at h; omega

/-- Control wire of `Adder3CleanWires.canonicalControlled`. -/
theorem canonicalControlled_ctrl (n : ℕ) :
    (canonicalControlled n).ctrl = some ⟨n + 4, by omega⟩ := by rfl

end Adder3CleanWires

/-! ### Zero-overhead controlled addition (`carry_in = 0`) and Figure 6 (`d = 279`) analysis -/

/-- **Zero-overhead controlled addition** (`main.tex`, lines 93, 356–360):
for any `n : ℕ`, controlling the 3-clean adder (`Adder3CleanWires.canonicalControlled n` with
`gateCtrl = none`) uses **identically the same Toffoli count** as the uncontrolled adder
(`Adder3CleanWires.canonical n`), and on any state with `carry_in = |0⟩` performs exact controlled
addition `target ↦ (target + ctrl · d) mod 2^n`. -/
theorem controlled_adder3Clean_zero_overhead (n : ℕ) (d : Fin n → Bool)
    (out : Fin (adder3CleanVents n) → Bool) :
    ((Adder3CleanWires.canonicalControlled n).adder3Clean d none).toffoliCountAlong out =
      ((Adder3CleanWires.canonical n).adder3Clean d none).toffoliCountAlong out := by
  rw [Adder3CleanWires.toffoliCountAlong_adder3Clean,
    Adder3CleanWires.toffoliCountAlong_adder3Clean]
  match n with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

/-- Arithmetic action of the zero-overhead controlled adder when `carryIn = false` (`main.tex`,
lines 356–360): `target ↦ (target + ctrl · d) mod 2^n` while keeping `carryIn` and `ctrl`
unchanged. -/
theorem bitsToNat_targetAddMap_zero_carryIn {N n : ℕ} (target : Fin n → Fin N)
    (ht : Function.Injective target) (carryIn c : Fin N) (d : Fin n → Bool) (x : Fin N → Bool)
    (hci0 : x carryIn = false) :
    bitsToNat (fun i => targetAddMap target carryIn (some c) none d x (target i)) =
      (bitsToNat (fun i => x (target i)) + (x c).toNat * bitsToNat d) % 2 ^ n := by
  rw [bitsToNat_targetAddMap target ht, ctrlBit_some, gatedCarryIn_none, hci0]
  simp

/-- Binary expansion of `279` on `9` bits (`main.tex`, line 322): `279 = 0b100010111`, so
`d_0, d_1, d_2, d_4, d_8 = true` and `d_3, d_5, d_6, d_7 = false`. -/
theorem offset279_bits :
    natToBits 9 279 = ![true, true, true, false, true, false, false, false, true] := by
  funext i
  rw [natToBits_apply]
  rcases i with ⟨v, hv⟩
  interval_cases v <;> decide +revert

/-- **Counterexample for literal `d_k ↦ ctrl · d_k` with active `carry_in`**
(`fig:add-3-clean-controlled`, `main.tex`, lines 321–322, 357–358):
when `n = 9`, `d = 279`, `ctrl = false`, `carry_in = true`, and `target = 0`, applying only the
substitution `d_k ↦ ctrl · d_k` (`gateCtrl = none`) outputs `(0 + 0 · 279 + 1) mod 2^9 = 1`,
which differs from `(0 + 0 · (279 + 1)) mod 2^9 = 0`. -/
theorem fig6_ungated_carryIn_counterexample :
    let W := Adder3CleanWires.canonicalControlled 9
    let d := natToBits 9 279
    let x : Fin 14 → Bool := fun q => decide (q = W.carryIn)
    AdaptiveCircuit.CleanZero W.cleanFinset x ∧
      x ⟨13, by omega⟩ = false ∧
      x W.carryIn = true ∧
      bitsToNat (fun i => x (W.target i)) = 0 ∧
      bitsToNat (fun i => targetAddMap W.target W.carryIn W.ctrl none d x (W.target i)) = 1 ∧
      (bitsToNat (fun i => x (W.target i)) +
        (x ⟨13, by omega⟩).toNat * (bitsToNat d + (x W.carryIn).toNat)) % 2 ^ 9 = 0 := by
  intro W d x
  have hclean : AdaptiveCircuit.CleanZero W.cleanFinset x := by
    rw [AdaptiveCircuit.cleanZero_iff]
    intro q hq
    simp only [Adder3CleanWires.cleanFinset, Adder3CleanWires.canonicalControlled, W,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have hctrl : x ⟨13, by omega⟩ = false := by decide
  have hci : x W.carryIn = true := by decide
  have hx0 : bitsToNat (fun i => x (W.target i)) = 0 := by
    have hfun : (fun i : Fin 9 => x (W.target i)) = fun _ => false := by
      funext i
      simp only [x, W, Adder3CleanWires.canonicalControlled, decide_eq_false_iff_not]
      intro h; simp only [Fin.mk.injEq] at h; omega
    rw [hfun, bitsToNat_false]
  refine ⟨hclean, hctrl, hci, hx0, ?_, ?_⟩
  · rw [bitsToNat_targetAddMap W.target W.target_inj, gatedCarryIn_none, hx0]
    have hcb : ctrlBit W.ctrl x = false := by
      simpa [W, Adder3CleanWires.canonicalControlled, ctrlBit_some] using hctrl
    rw [hcb, hci]
    norm_num
  · rw [hx0, hctrl]
    norm_num

/-- **Repaired Figure 6 controlled adder (`n = 9, d = 279`) with gated `carry_in`**:
gating `carryIn` by `ctrl` (`gateCtrl = some ⟨⟨13, _⟩, _⟩`) achieves the exact transformation
`target ↦ (target + ctrl · (279 + carry_in)) mod 2^9` on arbitrary superpositions using **3 clean
ancillae**, **0 dirty ancillae**, and **33 Toffolis** (`≤ 4 · 9 = 36`). -/
theorem fig6_gated_controlled_adder3Clean_correct (ψ : Qubits 14) (hψ : ‖ψ‖ = 1)
    (hclean : AdaptiveCircuit.SupportedOnClean
      (Adder3CleanWires.canonicalControlled 9).cleanFinset ψ) :
    let W := Adder3CleanWires.canonicalControlled 9
    let gate : Option { c : Fin 14 // W.ctrl = some c } :=
      some ⟨⟨13, by omega⟩, Adder3CleanWires.canonicalControlled_ctrl 9⟩
    let C := W.adder3Clean (natToBits 9 279) gate
    (∀ out, C.toffoliCountAlong out = 33) ∧
      C.outcomePMF ψ hψ =
        Cslib.Probability.PMF.uniformOfFintype (Fin (adder3CleanVents 9) → Bool) ∧
      (∀ out, C.postState out ψ =
        AdaptiveCircuit.permLinearMap
          (targetAddMap W.target W.carryIn W.ctrl gate (natToBits 9 279))
          ψ) ∧
      (∀ x : Fin 14 → Bool,
        bitsToNat (fun i => targetAddMap W.target W.carryIn W.ctrl gate (natToBits 9 279) x
          (W.target i)) =
          (bitsToNat (fun i => x (W.target i)) +
            (x ⟨13, by omega⟩).toNat * (279 + (x W.carryIn).toNat)) % 512) := by
  intro W gate C
  have hcorr := W.adder3Clean_correct (natToBits 9 279) gate ψ hψ hclean
  refine ⟨fun out => ?_, hcorr.1, hcorr.2, fun x => ?_⟩
  · rw [Adder3CleanWires.toffoliCountAlong_adder3Clean]
    simp [gate]
  · have h279 : bitsToNat (natToBits 9 279) = 279 := by
      rw [bitsToNat_natToBits]
      norm_num
    have hgate := bitsToNat_targetAddMap_gated W.target W.target_inj W.carryIn ⟨13, by omega⟩
      (natToBits 9 279) x
    rw [h279] at hgate
    simpa [W, gate, Adder3CleanWires.canonicalControlled] using hgate

/-! ### Joint non-vacuity witnesses on intended-domain superposed states -/

private theorem norm_superposition_two {N : ℕ} {x₀ x₁ : Fin N → Bool} (hne : x₀ ≠ x₁) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x₀ + ket x₁)‖ = 1 := by
  have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x₀ + ket x₁)‖ ^ 2 = 1 := by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ y : Fin N → Bool, ‖(ket x₀ + ket x₁).ofLp y‖ ^ 2) = 2 := by
      have hterm (y : Fin N → Bool) :
          ‖(ket x₀ + ket x₁).ofLp y‖ ^ 2 = (if y = x₀ then (1 : ℝ) else 0) +
            (if y = x₁ then (1 : ℝ) else 0) := by
        simp only [WithLp.ofLp_add, Pi.add_apply, ket_apply]
        by_cases hy0 : y = x₀
        · subst hy0; simp [hne]
        · by_cases hy1 : y = x₁
          · subst hy1; simp [hy0]
          · simp [hy0, hy1]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    rw [hsum]
    norm_num
  have hnn : 0 ≤ ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x₀ + ket x₁)‖ := norm_nonneg _
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

/-- Joint non-vacuity witness for `adder2CleanDirty_correct` at `n = 6, d = 43` (Figures 2–4):
exhibits an explicit unit superposition `(|x₀⟩ + |x₁⟩) / √2` on `13` qubits with non-zero target
values (`21` and `50`), non-zero dirty ancillae (`11` and `5`), active `carryIn = true`, and
`clean0 = clean1 = false`, verifying `12 = 3 · 6 - 6` Toffolis, uniform outcomes, and exact
coherent outputs (`(21 + 43 + 1) mod 64 = 1`, `(50 + 43 + 1) mod 64 = 30`, dirty restored). -/
theorem adder2CleanDirty_nonvacuous_n6_d43 :
    let W := Adder2CleanDirtyWires.canonical 6
    let d := natToBits 6 43
    let C := W.adder2CleanDirty d none
    let F := targetAddMap W.target W.carryIn W.ctrl none d
    ∃ (ψ : Qubits 13) (hψ : ‖ψ‖ = 1) (x₀ x₁ : Fin 13 → Bool),
      x₀ ≠ x₁ ∧
      ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x₀ + ket x₁) ∧
      AdaptiveCircuit.SupportedOnClean W.cleanFinset ψ ∧
      bitsToNat (fun i => x₀ (W.target i)) = 21 ∧
      bitsToNat (fun i => x₁ (W.target i)) = 50 ∧
      bitsToNat (fun i => F x₀ (W.target i)) = 1 ∧
      bitsToNat (fun i => F x₁ (W.target i)) = 30 ∧
      (∀ out, C.toffoliCountAlong out = 12) ∧
      C.outcomePMF ψ hψ = Cslib.Probability.PMF.uniformOfFintype (Fin 4 → Bool) ∧
      ∀ out, C.postState out ψ = AdaptiveCircuit.permLinearMap F ψ := by
  let W := Adder2CleanDirtyWires.canonical 6
  let d := natToBits 6 43
  let F := targetAddMap W.target W.carryIn W.ctrl none d
  let x₀ : Fin 13 → Bool := fun q =>
    if q.val = 2 then true
    else if 3 ≤ q.val ∧ q.val < 9 then (21 : ℕ).testBit (q.val - 3)
    else if 9 ≤ q.val then (11 : ℕ).testBit (q.val - 9)
    else false
  let x₁ : Fin 13 → Bool := fun q =>
    if q.val = 2 then true
    else if 3 ≤ q.val ∧ q.val < 9 then (50 : ℕ).testBit (q.val - 3)
    else if 9 ≤ q.val then (5 : ℕ).testBit (q.val - 9)
    else false
  have hne : x₀ ≠ x₁ := by
    intro h
    have h3 := congrFun h ⟨3, by omega⟩
    simp [x₀, x₁] at h3
  let ψ : Qubits 13 := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x₀ + ket x₁)
  have hψ : ‖ψ‖ = 1 := norm_superposition_two hne
  have hclean0 : AdaptiveCircuit.CleanZero W.cleanFinset x₀ := by
    rw [AdaptiveCircuit.cleanZero_iff, Adder2CleanDirtyWires.cleanFinset_eq]
    intro q hq
    simp only [W, Adder2CleanDirtyWires.canonical_clean0, Adder2CleanDirtyWires.canonical_clean1,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  have hclean1 : AdaptiveCircuit.CleanZero W.cleanFinset x₁ := by
    rw [AdaptiveCircuit.cleanZero_iff, Adder2CleanDirtyWires.cleanFinset_eq]
    intro q hq
    simp only [W, Adder2CleanDirtyWires.canonical_clean0, Adder2CleanDirtyWires.canonical_clean1,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  have hsupp : AdaptiveCircuit.SupportedOnClean W.cleanFinset ψ := by
    rw [AdaptiveCircuit.supportedOnClean_iff]
    intro y hy
    have hcoeff : ψ.ofLp y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((ket x₀).ofLp y + (ket x₁).ofLp y) := by
      simp only [ψ, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    by_cases hy0 : y = x₀
    · subst hy0; exact hclean0
    · by_cases hy1 : y = x₁
      · subst hy1; exact hclean1
      · exfalso; apply hy; simp [hcoeff, ket_apply, hy0, hy1]
  have ht0 : bitsToNat (fun i => x₀ (W.target i)) = 21 := by
    have hf : (fun i : Fin 6 => x₀ (W.target i)) = natToBits 6 21 := by
      funext i
      rw [show W.target i = ⟨3 + i.val, by omega⟩ from Adder2CleanDirtyWires.canonical_target 6 i,
        natToBits_apply]
      rcases i with ⟨v, hv⟩; interval_cases v <;> rfl
    rw [hf, bitsToNat_natToBits]; norm_num
  have ht1 : bitsToNat (fun i => x₁ (W.target i)) = 50 := by
    have hf : (fun i : Fin 6 => x₁ (W.target i)) = natToBits 6 50 := by
      funext i
      rw [show W.target i = ⟨3 + i.val, by omega⟩ from Adder2CleanDirtyWires.canonical_target 6 i,
        natToBits_apply]
      rcases i with ⟨v, hv⟩; interval_cases v <;> rfl
    rw [hf, bitsToNat_natToBits]; norm_num
  have hd43 : bitsToNat d = 43 := by rw [bitsToNat_natToBits]; norm_num
  have hcorr := W.adder2CleanDirty_correct d none ψ hψ hsupp
  refine ⟨ψ, hψ, x₀, x₁, hne, rfl, hsupp, ht0, ht1, ?_, ?_, fun out => ?_, hcorr.1, hcorr.2⟩
  · rw [bitsToNat_targetAddMap W.target W.target_inj, gatedCarryIn_none, ht0, hd43,
      Adder2CleanDirtyWires.canonical_ctrl 6, Adder2CleanDirtyWires.canonical_carryIn 6,
      ctrlBit_none]
    decide
  · rw [bitsToNat_targetAddMap W.target W.target_inj, gatedCarryIn_none, ht1, hd43,
      Adder2CleanDirtyWires.canonical_ctrl 6, Adder2CleanDirtyWires.canonical_carryIn 6,
      ctrlBit_none]
    decide
  · rw [W.toffoliCountAlong_adder2CleanDirty_ungated d (by omega) out]

/-- Joint non-vacuity witness for `adder3Clean_correct` and
`fig6_gated_controlled_adder3Clean_correct`
at `n = 9, d = 279` (Figures 5–6): exhibits an explicit `14`-qubit unit superposition spanning BOTH
`ctrl = false` (`target = 100`) and `ctrl = true` (`target = 300`) with active `carryIn = true` and
`3` clean ancillae in `|0⟩`, verifying `33` Toffolis, uniform outcomes, and exact coherent gated
outputs (`100 ↦ 100` on `ctrl = false`, `300 ↦ (300 + 279 + 1) mod 512 = 68` on `ctrl = true`). -/
theorem adder3Clean_nonvacuous_n9_d279 :
    let W := Adder3CleanWires.canonicalControlled 9
    let gate : Option { c : Fin 14 // W.ctrl = some c } :=
      some ⟨⟨13, by omega⟩, Adder3CleanWires.canonicalControlled_ctrl 9⟩
    let d := natToBits 9 279
    let C := W.adder3Clean d gate
    let F := targetAddMap W.target W.carryIn W.ctrl gate d
    ∃ (ψ : Qubits 14) (hψ : ‖ψ‖ = 1) (x₀ x₁ : Fin 14 → Bool),
      x₀ ≠ x₁ ∧
      ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x₀ + ket x₁) ∧
      AdaptiveCircuit.SupportedOnClean W.cleanFinset ψ ∧
      x₀ ⟨13, by omega⟩ = false ∧
      x₁ ⟨13, by omega⟩ = true ∧
      bitsToNat (fun i => x₀ (W.target i)) = 100 ∧
      bitsToNat (fun i => x₁ (W.target i)) = 300 ∧
      bitsToNat (fun i => F x₀ (W.target i)) = 100 ∧
      bitsToNat (fun i => F x₁ (W.target i)) = 68 ∧
      (∀ out, C.toffoliCountAlong out = 33) ∧
      C.outcomePMF ψ hψ =
        Cslib.Probability.PMF.uniformOfFintype (Fin (adder3CleanVents 9) → Bool) ∧
      ∀ out, C.postState out ψ = AdaptiveCircuit.permLinearMap F ψ := by
  let W := Adder3CleanWires.canonicalControlled 9
  let gate : Option { c : Fin 14 // W.ctrl = some c } :=
    some ⟨⟨13, by omega⟩, Adder3CleanWires.canonicalControlled_ctrl 9⟩
  let d := natToBits 9 279
  let F := targetAddMap W.target W.carryIn W.ctrl gate d
  let x₀ : Fin 14 → Bool := fun q =>
    if q.val = 3 then true
    else if 4 ≤ q.val ∧ q.val < 13 then (100 : ℕ).testBit (q.val - 4)
    else false
  let x₁ : Fin 14 → Bool := fun q =>
    if q.val = 3 then true
    else if 4 ≤ q.val ∧ q.val < 13 then (300 : ℕ).testBit (q.val - 4)
    else if q.val = 13 then true
    else false
  have hne : x₀ ≠ x₁ := by
    intro h
    have h13 := congrFun h ⟨13, by omega⟩
    simp [x₀, x₁] at h13
  let ψ : Qubits 14 := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x₀ + ket x₁)
  have hψ : ‖ψ‖ = 1 := norm_superposition_two hne
  have hclean0 : AdaptiveCircuit.CleanZero W.cleanFinset x₀ := by
    rw [AdaptiveCircuit.cleanZero_iff]
    intro q hq
    simp only [Adder3CleanWires.cleanFinset, Adder3CleanWires.canonicalControlled, W,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have hclean1 : AdaptiveCircuit.CleanZero W.cleanFinset x₁ := by
    rw [AdaptiveCircuit.cleanZero_iff]
    intro q hq
    simp only [Adder3CleanWires.cleanFinset, Adder3CleanWires.canonicalControlled, W,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have hsupp : AdaptiveCircuit.SupportedOnClean W.cleanFinset ψ := by
    rw [AdaptiveCircuit.supportedOnClean_iff]
    intro y hy
    have hcoeff : ψ.ofLp y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((ket x₀).ofLp y + (ket x₁).ofLp y) := by
      simp only [ψ, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    by_cases hy0 : y = x₀
    · subst hy0; exact hclean0
    · by_cases hy1 : y = x₁
      · subst hy1; exact hclean1
      · exfalso; apply hy; simp [hcoeff, ket_apply, hy0, hy1]
  have ht0 : bitsToNat (fun i => x₀ (W.target i)) = 100 := by
    have hf : (fun i : Fin 9 => x₀ (W.target i)) = natToBits 9 100 := by
      funext i; rw [natToBits_apply]; rcases i with ⟨v, hv⟩; interval_cases v <;> rfl
    rw [hf, bitsToNat_natToBits]; norm_num
  have ht1 : bitsToNat (fun i => x₁ (W.target i)) = 300 := by
    have hf : (fun i : Fin 9 => x₁ (W.target i)) = natToBits 9 300 := by
      funext i; rw [natToBits_apply]; rcases i with ⟨v, hv⟩; interval_cases v <;> rfl
    rw [hf, bitsToNat_natToBits]; norm_num
  have hfig := fig6_gated_controlled_adder3Clean_correct ψ hψ hsupp
  refine ⟨ψ, hψ, x₀, x₁, hne, rfl, hsupp, by decide, by decide, ht0, ht1, ?_, ?_,
    hfig.1, hfig.2.1, hfig.2.2.1⟩
  · have h := hfig.2.2.2 x₀
    have hc : x₀ ⟨13, by omega⟩ = false := by decide
    have hci : x₀ W.carryIn = true := by decide
    rw [ht0, hc, hci] at h
    simpa [F, W, gate, d] using h
  · have h := hfig.2.2.2 x₁
    have hc : x₁ ⟨13, by omega⟩ = true := by decide
    have hci : x₁ W.carryIn = true := by decide
    rw [ht1, hc, hci] at h
    simpa [F, W, gate, d] using h

end Papers.arxiv_2507_23079
