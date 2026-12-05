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

public import Papers.arxiv_2507_23079.CarryXor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Streaming Addition by Venting Carries

This module formalizes Section 2.2 (Figure 2, `fig:streaming-adder`) and the merged carry-XOR
and carry-out streaming variants used in Sections 2.3 and 2.4 of Craig Gidney,
*"A Classical-Quantum Adder with Constant Workspace and Linear Gates"* (`arXiv:2507.23079`,
`main.tex`, lines 198–253, 279, 296, 335–342).

Using only **2 clean ancilla qubits** (`clean0`, `clean1`) that alternate roles at odd and even
bit positions:
* `StreamingWires.streamingAdder` performs `target ↦ (target + ctrl · d + carryIn) mod 2^n`
  using `n - 1` Toffoli gates (for `n ≥ 1`, `0` for `n = 0`), venting `n - 2` carries
  `c₁, …, c_{n-2}` in the `X` basis, optionally XORing those `n - 2` carries into a dirty
  register (`mergeDirty`) at `0` additional Toffoli cost.
* `StreamingWires.streamingAdderWithCarryOut` additionally writes the top carry-out `c_n` into
  a third clean ancilla `carryOut`, using `n` Toffoli gates and venting `n - 1` carries
  `c₁, …, c_{n-1}` (Step 1 of Section 2.4).
* Both support an optional `gateCarryIn` flag (when `ctrl = some c`) that computes
  `c ∧ carryIn` in-place inside `clean0` at bit `0` and immediately uncomputes it (`+2` Toffolis
  for `n ≥ 2`, `0` additional ancillae) to perform `target + ctrl · (d + carryIn)`.

## Main definitions

* `Papers.arxiv_2507_23079.StreamingWires`: pairwise-disjoint wire layout for streaming
  vented addition.
* `Papers.arxiv_2507_23079.MergeDirtyWires`: optional `n - 2` dirty wires for merged carry-XOR.
* `Papers.arxiv_2507_23079.StreamingWires.streamingAdder`: streaming vented adder
  (`fig:streaming-adder`, optionally with merged carry-XOR).
* `Papers.arxiv_2507_23079.StreamingWires.streamingAdderWithCarryOut`: streaming vented adder
  producing the carry-out qubit `c_n`.

## Main results

* `Papers.arxiv_2507_23079.StreamingWires.toffoliCount_streamingAdder`,
  `Papers.arxiv_2507_23079.StreamingWires.toffoliCount_streamingAdderWithCarryOut`: exact
  branch-independent Toffoli counts (`n - 1` and `n`, plus `2` when `carryIn` is gated).
* `Papers.arxiv_2507_23079.StreamingWires.evalBranch_streamingAdder_ket`,
  `Papers.arxiv_2507_23079.StreamingWires.evalBranch_streamingAdderWithCarryOut_ket`: exact
  Kraus-branch basis-state action, leaving clean ancillae in `|0⟩` and acquiring the exact carry
  phase `((√2)⁻¹)^M · ∏_k (-1)^(m_k · c_{k+1})`.
-/

public section

namespace Papers.arxiv_2507_23079

open Cslib.Quantum Finset

/-! ### Wire layouts for streaming vented addition -/

/-- Pairwise-disjoint wire layout for an `n`-bit streaming vented adder on `N` qubits using
2 clean ancillae (`clean0`, `clean1`), a `carryIn` qubit, and an optional `ctrl` qubit. -/
structure StreamingWires (N n : ℕ) where
  /-- First clean ancilla qubit (holds even carries `c₂, c₄, …`, initialized and restored to `0`).
  -/
  clean0 : Fin N
  /-- Second clean ancilla qubit (holds odd carries `c₁, c₃, …`, initialized and restored to `0`).
  -/
  clean1 : Fin N
  /-- Carry-in qubit. -/
  carryIn : Fin N
  /-- The `n` target register qubits. -/
  target : Fin n → Fin N
  /-- Optional control qubit (`none` for uncontrolled, `some c` for controlled). -/
  ctrl : Option (Fin N)
  /-- Clean ancillae are distinct. -/
  clean0_ne_clean1 : clean0 ≠ clean1
  /-- `clean0` is distinct from `carryIn`. -/
  clean0_ne_carryIn : clean0 ≠ carryIn
  /-- `clean1` is distinct from `carryIn`. -/
  clean1_ne_carryIn : clean1 ≠ carryIn
  /-- Target wires are pairwise distinct. -/
  target_inj : Function.Injective target
  /-- `clean0` is disjoint from `target`. -/
  clean0_ne_target : ∀ i, clean0 ≠ target i
  /-- `clean1` is disjoint from `target`. -/
  clean1_ne_target : ∀ i, clean1 ≠ target i
  /-- `carryIn` is disjoint from `target`. -/
  carryIn_ne_target : ∀ i, carryIn ≠ target i
  /-- Control qubit (if present) is distinct from `clean0`. -/
  ctrl_ne_clean0 : ∀ c, ctrl = some c → c ≠ clean0
  /-- Control qubit (if present) is distinct from `clean1`. -/
  ctrl_ne_clean1 : ∀ c, ctrl = some c → c ≠ clean1
  /-- Control qubit (if present) is distinct from `carryIn`. -/
  ctrl_ne_carryIn : ∀ c, ctrl = some c → c ≠ carryIn
  /-- Control qubit (if present) is disjoint from `target`. -/
  ctrl_ne_target : ∀ c, ctrl = some c → ∀ i, c ≠ target i

/-- Optional `n - 2` dirty wires into which the streaming adder merges the first carry-XOR
(`fig:add-2-clean-n-dirty` and Step 2 of `fig:add-3-clean`), disjoint from all `StreamingWires`. -/
structure MergeDirtyWires {N n : ℕ} (W : StreamingWires N n) where
  /-- The `n - 2` dirty wires receiving `c₁, …, c_{n-2}`. -/
  dirty : Fin (n - 2) → Fin N
  /-- Dirty wires are pairwise distinct. -/
  dirty_inj : Function.Injective dirty
  /-- Dirty wires are disjoint from `clean0`. -/
  dirty_ne_clean0 : ∀ i, dirty i ≠ W.clean0
  /-- Dirty wires are disjoint from `clean1`. -/
  dirty_ne_clean1 : ∀ i, dirty i ≠ W.clean1
  /-- Dirty wires are disjoint from `carryIn`. -/
  dirty_ne_carryIn : ∀ i, dirty i ≠ W.carryIn
  /-- Dirty wires are disjoint from `target`. -/
  dirty_ne_target : ∀ i j, dirty i ≠ W.target j
  /-- Dirty wires are disjoint from `ctrl` (if present). -/
  dirty_ne_ctrl : ∀ c, W.ctrl = some c → ∀ i, c ≠ dirty i

namespace StreamingWires

/-- Active clean ancilla holding carry `c_k` for `k ≥ 1`: `clean1` for odd `k`, `clean0` for
even `k`. -/
def activeClean {N n : ℕ} (W : StreamingWires N n) (k : ℕ) : Fin N :=
  if k % 2 = 1 then W.clean1 else W.clean0

/-- The other (idle) clean ancilla at step `k ≥ 1`. -/
def idleClean {N n : ℕ} (W : StreamingWires N n) (k : ℕ) : Fin N :=
  if k % 2 = 1 then W.clean0 else W.clean1

theorem activeClean_succ_eq_idleClean {N n : ℕ} (W : StreamingWires N n) (k : ℕ) :
    W.activeClean (k + 1) = W.idleClean k := by
  unfold activeClean idleClean; split_ifs <;> first | rfl | omega

theorem idleClean_succ_eq_activeClean {N n : ℕ} (W : StreamingWires N n) (k : ℕ) :
    W.idleClean (k + 1) = W.activeClean k := by
  unfold activeClean idleClean; split_ifs <;> first | rfl | omega

theorem activeClean_ne_idleClean {N n : ℕ} (W : StreamingWires N n) (k : ℕ) :
    W.activeClean k ≠ W.idleClean k := by
  unfold activeClean idleClean; split_ifs; exacts [W.clean0_ne_clean1.symm, W.clean0_ne_clean1]

theorem activeClean_ne_target {N n : ℕ} (W : StreamingWires N n) (k : ℕ) (i : Fin n) :
    W.activeClean k ≠ W.target i := by
  unfold activeClean; split_ifs; exacts [W.clean1_ne_target i, W.clean0_ne_target i]

theorem idleClean_ne_target {N n : ℕ} (W : StreamingWires N n) (k : ℕ) (i : Fin n) :
    W.idleClean k ≠ W.target i := by
  unfold idleClean; split_ifs; exacts [W.clean0_ne_target i, W.clean1_ne_target i]

theorem ctrl_ne_activeClean {N n : ℕ} (W : StreamingWires N n) (k : ℕ) (c : Fin N)
    (hc : W.ctrl = some c) : c ≠ W.activeClean k := by
  unfold activeClean; split_ifs; exacts [W.ctrl_ne_clean1 c hc, W.ctrl_ne_clean0 c hc]

theorem ctrl_ne_idleClean {N n : ℕ} (W : StreamingWires N n) (k : ℕ) (c : Fin N)
    (hc : W.ctrl = some c) : c ≠ W.idleClean k := by
  unfold idleClean; split_ifs; exacts [W.ctrl_ne_clean0 c hc, W.ctrl_ne_clean1 c hc]

theorem activeClean_ne_carryIn {N n : ℕ} (W : StreamingWires N n) (k : ℕ) :
    W.activeClean k ≠ W.carryIn := by
  unfold activeClean; split_ifs; exacts [W.clean1_ne_carryIn, W.clean0_ne_carryIn]

theorem idleClean_ne_carryIn {N n : ℕ} (W : StreamingWires N n) (k : ℕ) :
    W.idleClean k ≠ W.carryIn := by
  unfold idleClean; split_ifs; exacts [W.clean0_ne_carryIn, W.clean1_ne_carryIn]

theorem dirty_ne_activeClean {N n : ℕ} {W : StreamingWires N n} (M : MergeDirtyWires W) (k : ℕ)
    (i : Fin (n - 2)) : M.dirty i ≠ W.activeClean k := by
  unfold activeClean; split_ifs; exacts [M.dirty_ne_clean1 i, M.dirty_ne_clean0 i]

theorem dirty_ne_idleClean {N n : ℕ} {W : StreamingWires N n} (M : MergeDirtyWires W) (k : ℕ)
    (i : Fin (n - 2)) : M.dirty i ≠ W.idleClean k := by
  unfold idleClean; split_ifs; exacts [M.dirty_ne_clean0 i, M.dirty_ne_clean1 i]

/-- Effective carry-in bit on basis string `x`: either `x W.carryIn` (`gateCtrl = none`) or
`x c && x W.carryIn` (`gateCtrl = some ⟨c, hc⟩`). -/
def effCarryIn {N n : ℕ} (W : StreamingWires N n)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (x : Fin N → Bool) : Bool :=
  match gateCtrl with
  | none => x W.carryIn
  | some ⟨c, _⟩ => x c && x W.carryIn

@[simp]
theorem effCarryIn_none {N n : ℕ} (W : StreamingWires N n) (x : Fin N → Bool) :
    W.effCarryIn none x = x W.carryIn := by rfl

@[simp]
theorem effCarryIn_some {N n : ℕ} (W : StreamingWires N n) (c : Fin N) (hc : W.ctrl = some c)
    (x : Fin N → Bool) : W.effCarryIn (some ⟨c, hc⟩) x = (x c && x W.carryIn) := by rfl

/-- Explicit match formula for `effCarryIn`. -/
theorem effCarryIn_eq {N n : ℕ} (W : StreamingWires N n)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (x : Fin N → Bool) :
    W.effCarryIn gateCtrl x =
      match gateCtrl with | none => x W.carryIn | some ⟨c, _⟩ => x c && x W.carryIn := by rfl

/-! ### Elementary single-bit streaming step (1 Toffoli) -/

/-- Unitary pre-vent block for one bit step:
given `prev` holding `c_k`, `tgt` holding `x_k ⊕ d'_k`, and `nxt`, performs:
1. `ctrlFlip(d_k, prev)`, `Toffoli(prev, tgt → nxt)`, `ctrlFlip(d_k, prev)`,
2. `CNOT(prev → tgt)` (completing `tgt := x'_k = x_k ⊕ d'_k ⊕ c_k`),
3. optionally `CNOT(prev → g)` (merging carry-XOR into dirty wire `g`). -/
def stepPreGates {N : ℕ} (ctrl : Option (Fin N)) (b : Bool) (prev tgt nxt : Fin N)
    (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev)
    (mergeW : Option { g : Fin N // prev ≠ g }) : List (BasicGate N) :=
  ctrlFlipGate ctrl b prev hcprev ++
    [BasicGate.toffoli prev tgt nxt hpt hpn htn] ++
    ctrlFlipGate ctrl b prev hcprev ++
    [BasicGate.cnot prev tgt hpt] ++
    match mergeW with
    | none => []
    | some ⟨g, hpg⟩ => [BasicGate.cnot prev g hpg]

@[simp]
theorem gateListToffoliCount_stepPreGates {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (prev tgt nxt : Fin N) (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev)
    (mergeW : Option { g : Fin N // prev ≠ g }) :
    gateListToffoliCount (stepPreGates ctrl b prev tgt nxt hpt hpn htn hcprev mergeW) = 1 := by
  cases mergeW <;> simp [stepPreGates]

/-- Complete single-bit step WITHOUT venting (used at `k = 0`): runs `stepPreGates` with
`mergeW = none` and then `ctrlFlipGate ctrl b nxt`. Uses `1` Toffoli. -/
def stepBit0Gates {N : ℕ} (ctrl : Option (Fin N)) (b : Bool) (prev tgt nxt : Fin N)
    (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev) (hcnxt : ∀ c, ctrl = some c → c ≠ nxt) :
    List (BasicGate N) :=
  stepPreGates ctrl b prev tgt nxt hpt hpn htn hcprev none ++ ctrlFlipGate ctrl b nxt hcnxt

@[simp]
theorem gateListToffoliCount_stepBit0Gates {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (prev tgt nxt : Fin N) (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev) (hcnxt : ∀ c, ctrl = some c → c ≠ nxt) :
    gateListToffoliCount (stepBit0Gates ctrl b prev tgt nxt hpt hpn htn hcprev hcnxt) = 1 := by
  simp [stepBit0Gates]

private theorem evalGates_stepPreGates_ket {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (prev tgt nxt : Fin N) (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev) (hcnxt : ∀ c, ctrl = some c → c ≠ nxt)
    (mergeW : Option { g : Fin N // prev ≠ g })
    (hm_tgt : ∀ g hpg, mergeW = some ⟨g, hpg⟩ → g ≠ tgt)
    (hm_nxt : ∀ g hpg, mergeW = some ⟨g, hpg⟩ → g ≠ nxt)
    (x : Fin N → Bool) :
    evalGates (stepPreGates ctrl b prev tgt nxt hpt hpn htn hcprev mergeW) (ket x) =
      ket (fun q =>
        if q = tgt then x tgt ^^ x prev
        else if q = nxt then x nxt ^^ ((x prev ^^ (ctrlBit ctrl x && b)) && x tgt)
        else mergeW.elim (x q) (fun m => if q = m.1 then x m.1 ^^ x prev else x q)) := by
  rw [stepPreGates.eq_def, evalGates_append, evalGates_append, evalGates_append, evalGates_append,
    evalGates_ctrlFlipGate_ket]
  set x1 := Function.update x prev (x prev ^^ (ctrlBit ctrl x && b))
  have hx1_prev : x1 prev = (x prev ^^ (ctrlBit ctrl x && b)) := Function.update_self _ _ _
  have hx1_tgt : x1 tgt = x tgt := Function.update_of_ne hpt.symm _ _
  have hx1_nxt : x1 nxt = x nxt := Function.update_of_ne hpn.symm _ _
  have hctrl1 : ctrlBit ctrl x1 = ctrlBit ctrl x := ctrlBit_update_of_ne _ _ _ _ hcprev
  rw [evalGates_cons (BasicGate.toffoli prev tgt nxt hpt hpn htn) [] (ket x1), evalGates_nil,
    BasicGate.eval_toffoli_ket]
  set x2 := Function.update x1 nxt (x1 nxt ^^ (x1 prev && x1 tgt))
  have hx2_prev : x2 prev = x1 prev := Function.update_of_ne hpn _ _
  have hx2_tgt : x2 tgt = x tgt := by simp only [x2, Function.update_of_ne htn, hx1_tgt]
  have hx2_nxt : x2 nxt = (x nxt ^^ ((x prev ^^ (ctrlBit ctrl x && b)) && x tgt)) := by
    simp only [x2, Function.update_self, hx1_nxt, hx1_prev, hx1_tgt]
  have hctrl2 : ctrlBit ctrl x2 = ctrlBit ctrl x := by
    rw [ctrlBit_update_of_ne _ _ _ _ hcnxt, hctrl1]
  rw [evalGates_ctrlFlipGate_ket, hctrl2]
  set x3 := Function.update x2 prev (x2 prev ^^ (ctrlBit ctrl x && b))
  have hx3_prev : x3 prev = x prev := by
    simp only [x3, Function.update_self, hx2_prev, hx1_prev, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  have hx3_tgt : x3 tgt = x tgt := by simp only [x3, Function.update_of_ne hpt.symm, hx2_tgt]
  have hx3_nxt : x3 nxt = (x nxt ^^ ((x prev ^^ (ctrlBit ctrl x && b)) && x tgt)) := by
    simp only [x3, Function.update_of_ne hpn.symm, hx2_nxt]
  rw [evalGates_cons (BasicGate.cnot prev tgt hpt) [] (ket x3), evalGates_nil,
    BasicGate.eval_cnot_ket]
  set x4 := Function.update x3 tgt (x3 tgt ^^ x3 prev)
  have hx4_prev : x4 prev = x prev := by simp only [x4, Function.update_of_ne hpt, hx3_prev]
  have hx4_tgt : x4 tgt = (x tgt ^^ x prev) := by
    simp only [x4, Function.update_self, hx3_tgt, hx3_prev]
  have hx4_nxt : x4 nxt = (x nxt ^^ ((x prev ^^ (ctrlBit ctrl x && b)) && x tgt)) := by
    simp only [x4, Function.update_of_ne htn.symm, hx3_nxt]
  have hx4_other (q : Fin N) (hqp : q ≠ prev) (hqt : q ≠ tgt) (hqn : q ≠ nxt) : x4 q = x q := by
    simp only [x4, x3, x2, x1, Function.update_of_ne hqt, Function.update_of_ne hqp,
      Function.update_of_ne hqn]
  cases mergeW with
  | none =>
    rw [evalGates_nil]; congr 1; funext q
    by_cases hqt : q = tgt
    · subst hqt; simp only [↓reduceIte, hx4_tgt]
    · by_cases hqn : q = nxt
      · subst hqn; simp only [hqt, ↓reduceIte, hx4_nxt]
      · by_cases hqp : q = prev
        · subst hqp; simp only [hqt, hqn, ↓reduceIte, Option.elim, hx4_prev]
        · simp only [hqt, hqn, ↓reduceIte, Option.elim, hx4_other q hqp hqt hqn]
  | some mpair =>
    rcases mpair with ⟨g, hpg⟩
    have hgt : g ≠ tgt := hm_tgt g hpg rfl
    have hgn : g ≠ nxt := hm_nxt g hpg rfl
    rw [evalGates_cons, evalGates_nil, BasicGate.eval_cnot_ket]; congr 1; funext q
    by_cases hqt : q = tgt
    · subst hqt; simp only [↓reduceIte, Function.update_of_ne hgt.symm, hx4_tgt]
    · by_cases hqn : q = nxt
      · subst hqn; simp only [hqt, ↓reduceIte, Function.update_of_ne hgn.symm, hx4_nxt]
      · by_cases hqg : q = g
        · subst q
          simp only [hqt, hqn, ↓reduceIte, Option.elim, Function.update_self,
            hx4_other g hpg.symm hqt hqn, hx4_prev]
        · by_cases hqp : q = prev
          · subst hqp
            simp only [hqt, hqn, hqg, ↓reduceIte, Option.elim, Function.update_of_ne hqg, hx4_prev]
          · simp only [hqt, hqn, hqg, ↓reduceIte, Option.elim, Function.update_of_ne hqg,
              hx4_other q hqp hqt hqn]

theorem evalGates_stepBit0Gates_ket {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (prev tgt nxt : Fin N) (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev) (hctgt : ∀ c, ctrl = some c → c ≠ tgt)
    (hcnxt : ∀ c, ctrl = some c → c ≠ nxt) (x : Fin N → Bool) :
    evalGates (stepBit0Gates ctrl b prev tgt nxt hpt hpn htn hcprev hcnxt) (ket x) =
      ket (Function.update (Function.update x tgt (x tgt ^^ x prev)) nxt
        (x nxt ^^ (((x prev ^^ (ctrlBit ctrl x && b)) && x tgt) ^^ (ctrlBit ctrl x && b)))) := by
  rw [stepBit0Gates, evalGates_append,
    evalGates_stepPreGates_ket ctrl b prev tgt nxt hpt hpn htn hcprev hcnxt none
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
    evalGates_ctrlFlipGate_ket]
  simp only [Option.elim]
  set xPre : Fin N → Bool := fun q =>
    if q = tgt then x tgt ^^ x prev
    else if q = nxt then x nxt ^^ ((x prev ^^ (ctrlBit ctrl x && b)) && x tgt)
    else x q
  have hctrlP : ctrlBit ctrl xPre = ctrlBit ctrl x := by
    cases hc : ctrl with
    | none => simp only [ctrlBit_none]
    | some c => simp only [ctrlBit_some, xPre, hctgt c hc, hcnxt c hc, ↓reduceIte]
  rw [hctrlP]
  congr 1
  funext q
  by_cases hqn : q = nxt
  · subst hqn
    simp only [Function.update_self, xPre, htn.symm, ↓reduceIte, Bool.xor_assoc]
  · rw [Function.update_of_ne hqn, Function.update_of_ne hqn]
    by_cases hqt : q = tgt
    · subst hqt; simp only [Function.update_self, xPre, ↓reduceIte]
    · simp only [Function.update_of_ne hqt, xPre, hqt, hqn, ↓reduceIte]

/-- Complete single-bit step WITH venting of `prev` (used at `k ≥ 1`):
runs `stepPreGates` (with optional `mergeW`), vents `prev` (`ventX prev`, `1` measurement bit),
and finishes with `ctrlFlipGate ctrl b nxt`. Uses `1` Toffoli and `1` measurement bit. -/
def stepBitVent {N : ℕ} (ctrl : Option (Fin N)) (b : Bool) (prev tgt nxt : Fin N)
    (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev) (hcnxt : ∀ c, ctrl = some c → c ≠ nxt)
    (mergeW : Option { g : Fin N // prev ≠ g }) : AdaptiveCircuit N 1 :=
  AdaptiveCircuit.bind
    (AdaptiveCircuit.unitary (stepPreGates ctrl b prev tgt nxt hpt hpn htn hcprev mergeW))
    (fun _ =>
      AdaptiveCircuit.bind (AdaptiveCircuit.ventX prev)
        (fun _ => AdaptiveCircuit.unitary (ctrlFlipGate ctrl b nxt hcnxt)))
  |> fun C => C  -- type is `AdaptiveCircuit N (0 + (1 + 0))`, defeq to `AdaptiveCircuit N 1`!

theorem toffoliCountAlong_stepBitVent {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (prev tgt nxt : Fin N) (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev) (hcnxt : ∀ c, ctrl = some c → c ≠ nxt)
    (mergeW : Option { g : Fin N // prev ≠ g }) (out : Fin 1 → Bool) :
    (stepBitVent ctrl b prev tgt nxt hpt hpn htn hcprev hcnxt mergeW).toffoliCountAlong out
      = 1 := by
  simp [stepBitVent]

theorem evalBranch_stepBitVent_ket {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (prev tgt nxt : Fin N) (hpt : prev ≠ tgt) (hpn : prev ≠ nxt) (htn : tgt ≠ nxt)
    (hcprev : ∀ c, ctrl = some c → c ≠ prev) (hctgt : ∀ c, ctrl = some c → c ≠ tgt)
    (hcnxt : ∀ c, ctrl = some c → c ≠ nxt)
    (mergeW : Option { g : Fin N // prev ≠ g })
    (hm_tgt : ∀ g hpg, mergeW = some ⟨g, hpg⟩ → g ≠ tgt)
    (hm_nxt : ∀ g hpg, mergeW = some ⟨g, hpg⟩ → g ≠ nxt)
    (hm_ctrl : ∀ g hpg, mergeW = some ⟨g, hpg⟩ → ∀ c, ctrl = some c → c ≠ g)
    (out : Fin 1 → Bool) (x : Fin N → Bool) :
    (stepBitVent ctrl b prev tgt nxt hpt hpn htn hcprev hcnxt mergeW).evalBranch out (ket x) =
      (phaseSign (out 0) (x prev) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (fun q =>
          if q = prev then false
          else if q = tgt then x tgt ^^ x prev
          else if q = nxt then
            x nxt ^^ (((x prev ^^ (ctrlBit ctrl x && b)) && x tgt) ^^ (ctrlBit ctrl x && b))
          else mergeW.elim (x q) (fun m => if q = m.1 then x m.1 ^^ x prev else x q)) := by
  simp only [stepBitVent, AdaptiveCircuit.evalBranch_bind, AdaptiveCircuit.evalBranch_unitary,
    AdaptiveCircuit.evalBranch_ventX, Function.comp_apply]
  rw [evalGates_stepPreGates_ket ctrl b prev tgt nxt hpt hpn htn hcprev hcnxt mergeW hm_tgt hm_nxt]
  set xPre : Fin N → Bool := fun q =>
    if q = tgt then x tgt ^^ x prev
    else if q = nxt then x nxt ^^ ((x prev ^^ (ctrlBit ctrl x && b)) && x tgt)
    else mergeW.elim (x q) (fun m => if q = m.1 then x m.1 ^^ x prev else x q)
  rw [ventStep_ket, map_smul, evalGates_ctrlFlipGate_ket]
  have hxPre_prev : xPre prev = x prev := by
    simp only [xPre, hpt, hpn, ↓reduceIte]
    cases mergeW with
    | none => rfl
    | some m => simp [Option.elim, m.property]
  have hctrlP : ctrlBit ctrl (Function.update xPre prev false) = ctrlBit ctrl x := by
    rw [ctrlBit_update_of_ne _ _ _ _ hcprev]
    cases hc : ctrl with
    | none => simp only [ctrlBit_none]
    | some c =>
      simp only [ctrlBit_some, xPre, hctgt c hc, hcnxt c hc, ↓reduceIte]
      rcases mergeW with _ | ⟨g, hpg⟩
      · rfl
      · simp [Option.elim, hm_ctrl g hpg rfl c hc]
  rw [hxPre_prev, hctrlP]
  have hidx : (Fin.natAdd 0 (Fin.castAdd 0 (0 : Fin 1)) : Fin 1) = (0 : Fin 1) := rfl
  have hphase :
      (if out (Fin.natAdd 0 (Fin.castAdd 0 (0 : Fin 1))) && x prev then (-1 : ℂ) else 1) =
      phaseSign (out 0) (x prev) := by rw [hidx, phaseSign_eq]
  rw [hphase]; congr 2; funext q
  by_cases hqn : q = nxt
  · subst hqn
    simp only [Function.update_self, Function.update_of_ne hpn.symm, hpn.symm, htn.symm, ↓reduceIte,
      xPre, Bool.xor_assoc]
  · rw [Function.update_of_ne hqn]
    by_cases hqp : q = prev
    · subst hqp; simp only [Function.update_self, ↓reduceIte]
    · simp only [Function.update_of_ne hqp, hqp, hqn, ↓reduceIte, xPre]

/-! ### Bit-0 step with optional `carryIn` gating (`+2` Toffolis in `clean0`) -/

/-- Bit-0 step into destination `nxt` (distinct from `clean0`, `carryIn`, `target 0`, and `ctrl`),
with optional gating of `carryIn` by `ctrl` using `clean0` as temporary scratch (`+2` Toffolis). -/
def bit0StepGates {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool) (hn : 0 < n)
    (nxt : Fin N) (hnxt_c0 : W.clean0 ≠ nxt) (hnxt_ci : W.carryIn ≠ nxt)
    (hnxt_t0 : W.target ⟨0, hn⟩ ≠ nxt) (hcnxt : ∀ c, W.ctrl = some c → c ≠ nxt)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) : List (BasicGate N) :=
  match gateCtrl with
  | none =>
      stepBit0Gates W.ctrl (d ⟨0, hn⟩) W.carryIn (W.target ⟨0, hn⟩) nxt
        (W.carryIn_ne_target ⟨0, hn⟩) hnxt_ci hnxt_t0 W.ctrl_ne_carryIn hcnxt
  | some ⟨c, hc⟩ =>
      let gAnd := BasicGate.toffoli c W.carryIn W.clean0 (W.ctrl_ne_carryIn c hc)
        (W.ctrl_ne_clean0 c hc) W.clean0_ne_carryIn.symm
      [gAnd] ++
        stepBit0Gates W.ctrl (d ⟨0, hn⟩) W.clean0 (W.target ⟨0, hn⟩) nxt
          (W.clean0_ne_target ⟨0, hn⟩) hnxt_c0 hnxt_t0 W.ctrl_ne_clean0 hcnxt ++
        [gAnd]

@[simp]
theorem gateListToffoliCount_bit0StepGates {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (hn : 0 < n) (nxt : Fin N) (hnxt_c0 : W.clean0 ≠ nxt) (hnxt_ci : W.carryIn ≠ nxt)
    (hnxt_t0 : W.target ⟨0, hn⟩ ≠ nxt) (hcnxt : ∀ c, W.ctrl = some c → c ≠ nxt)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) :
    gateListToffoliCount
      (W.bit0StepGates d hn nxt hnxt_c0 hnxt_ci hnxt_t0 hcnxt gateCtrl) =
      if gateCtrl.isSome then 3 else 1 := by
  cases gateCtrl with
  | none => simp [bit0StepGates]
  | some p => simp [bit0StepGates]

theorem evalGates_bit0StepGates_ket {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (hn : 0 < n) (nxt : Fin N) (hnxt_c0 : W.clean0 ≠ nxt) (hnxt_ci : W.carryIn ≠ nxt)
    (hnxt_t0 : W.target ⟨0, hn⟩ ≠ nxt) (hcnxt : ∀ c, W.ctrl = some c → c ≠ nxt)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (x : Fin N → Bool)
    (hc0 : x W.clean0 = false) :
    evalGates (W.bit0StepGates d hn nxt hnxt_c0 hnxt_ci hnxt_t0 hcnxt gateCtrl) (ket x) =
      ket (Function.update (Function.update x (W.target ⟨0, hn⟩)
          (x (W.target ⟨0, hn⟩) ^^ W.effCarryIn gateCtrl x)) nxt
        (x nxt ^^ (((W.effCarryIn gateCtrl x ^^ (ctrlBit W.ctrl x && d ⟨0, hn⟩)) &&
          x (W.target ⟨0, hn⟩)) ^^ (ctrlBit W.ctrl x && d ⟨0, hn⟩)))) := by
  cases gateCtrl with
  | none =>
    exact evalGates_stepBit0Gates_ket W.ctrl (d ⟨0, hn⟩) W.carryIn (W.target ⟨0, hn⟩) nxt
      (W.carryIn_ne_target ⟨0, hn⟩) hnxt_ci hnxt_t0 W.ctrl_ne_carryIn
      (fun c hc => W.ctrl_ne_target c hc ⟨0, hn⟩) hcnxt x
  | some p =>
    rcases p with ⟨c, hc⟩
    rw [bit0StepGates, evalGates_append, evalGates_append, evalGates_cons _ [] (ket x),
      evalGates_nil, BasicGate.eval_toffoli_ket]
    set x1 := Function.update x W.clean0 (x W.clean0 ^^ (x c && x W.carryIn))
    have hx1_c0 : x1 W.clean0 = (x c && x W.carryIn) := by
      simp only [x1, Function.update_self, hc0, Bool.false_xor]
    have hx1_ctrl : ctrlBit W.ctrl x1 = ctrlBit W.ctrl x :=
      ctrlBit_update_of_ne _ _ _ _ W.ctrl_ne_clean0
    have hx1_t0 : x1 (W.target ⟨0, hn⟩) = x (W.target ⟨0, hn⟩) :=
      Function.update_of_ne (W.clean0_ne_target ⟨0, hn⟩).symm _ _
    have hx1_nxt : x1 nxt = x nxt := Function.update_of_ne hnxt_c0.symm _ _
    have hx1_c : x1 c = x c := Function.update_of_ne (W.ctrl_ne_clean0 c hc) _ _
    have hx1_ci : x1 W.carryIn = x W.carryIn := Function.update_of_ne W.clean0_ne_carryIn.symm _ _
    rw [evalGates_stepBit0Gates_ket W.ctrl (d ⟨0, hn⟩) W.clean0 (W.target ⟨0, hn⟩) nxt
        (W.clean0_ne_target ⟨0, hn⟩) hnxt_c0 hnxt_t0 W.ctrl_ne_clean0
        (fun c' hc' => W.ctrl_ne_target c' hc' ⟨0, hn⟩) hcnxt x1]
    set x2 := Function.update (Function.update x1 (W.target ⟨0, hn⟩)
        (x1 (W.target ⟨0, hn⟩) ^^ x1 W.clean0)) nxt
      (x1 nxt ^^ (((x1 W.clean0 ^^ (ctrlBit W.ctrl x1 && d ⟨0, hn⟩)) &&
        x1 (W.target ⟨0, hn⟩)) ^^ (ctrlBit W.ctrl x1 && d ⟨0, hn⟩)))
    have hx2_c0 : x2 W.clean0 = (x c && x W.carryIn) := by
      simp only [x2, Function.update_of_ne hnxt_c0,
        Function.update_of_ne (W.clean0_ne_target ⟨0, hn⟩), hx1_c0]
    have hx2_c : x2 c = x c := by
      simp only [x2, Function.update_of_ne (hcnxt c hc),
        Function.update_of_ne (W.ctrl_ne_target c hc ⟨0, hn⟩), hx1_c]
    have hx2_ci : x2 W.carryIn = x W.carryIn := by
      simp only [x2, Function.update_of_ne hnxt_ci,
        Function.update_of_ne (W.carryIn_ne_target ⟨0, hn⟩), hx1_ci]
    rw [evalGates_cons, evalGates_nil, BasicGate.eval_toffoli_ket]
    congr 1
    funext q
    by_cases hqc0 : q = W.clean0
    · subst hqc0
      rw [Function.update_self, hx2_c0, hx2_c, hx2_ci, Bool.xor_self,
        Function.update_of_ne hnxt_c0, Function.update_of_ne (W.clean0_ne_target ⟨0, hn⟩), hc0]
    · rw [Function.update_of_ne hqc0]
      by_cases hqn : q = nxt
      · subst hqn
        simp only [x2, Function.update_self, hx1_nxt, hx1_c0, hx1_ctrl, hx1_t0, effCarryIn_some]
      · simp only [x2, Function.update_of_ne hqn]
        by_cases hqt : q = W.target ⟨0, hn⟩
        · subst hqt
          simp only [Function.update_self, hx1_t0, hx1_c0, effCarryIn_some]
        · simp only [Function.update_of_ne hqt, x1, Function.update_of_ne hqc0]

/-! ### Streaming prefix loop (`k = 0, …, r`, producing `r` vented bits and `r + 1` Toffolis) -/

private def prefixMergeW {N n : ℕ} (W : StreamingWires N n)
    (mergeDirty : Option (MergeDirtyWires W)) (r : ℕ) (hm : mergeDirty.isSome → r + 1 ≤ n - 2) :
    Option { g : Fin N // W.activeClean (r + 1) ≠ g } :=
  match mergeDirty, hm with
  | none, _ => none
  | some M, hM =>
      have hlt : r < n - 2 := by have := hM rfl; omega
      some ⟨M.dirty ⟨r, hlt⟩, (W.dirty_ne_activeClean M (r + 1) ⟨r, hlt⟩).symm⟩

/-- Runs initial `X^{d_k}` flips on all `n` target bits followed by bit steps `k = 0, …, r`
(writing carry `c_{k+1}` into `activeClean (k + 1)` and venting `activeClean k` for `1 ≤ k ≤ r`),
optionally merging `c₁, …, c_r` into `mergeDirty`. Produces `r` measurement bits and uses `r + 1`
Toffolis (or `r + 3` when `gateCtrl.isSome`). -/
def streamingPrefix {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) :
    (r : ℕ) → (hr : r < n) → (hm : mergeDirty.isSome → r ≤ n - 2) → AdaptiveCircuit N r
  | 0, hr, _ =>
      AdaptiveCircuit.unitary
        (ctrlFlipPrefix W.ctrl W.target d W.ctrl_ne_target n le_rfl ++
          W.bit0StepGates d hr W.clean1 W.clean0_ne_clean1 W.clean1_ne_carryIn.symm
            (W.clean1_ne_target ⟨0, hr⟩).symm W.ctrl_ne_clean1 gateCtrl)
  | r + 1, hr, hm =>
      AdaptiveCircuit.seq
        (W.streamingPrefix d mergeDirty gateCtrl r (Nat.lt_of_succ_lt hr)
          (fun h => Nat.le_of_succ_le (hm h)))
        (stepBitVent W.ctrl (d ⟨r + 1, hr⟩) (W.activeClean (r + 1)) (W.target ⟨r + 1, hr⟩)
          (W.idleClean (r + 1)) (W.activeClean_ne_target (r + 1) ⟨r + 1, hr⟩)
          (W.activeClean_ne_idleClean (r + 1)) (W.idleClean_ne_target (r + 1) ⟨r + 1, hr⟩).symm
          (W.ctrl_ne_activeClean (r + 1)) (W.ctrl_ne_idleClean (r + 1))
          (W.prefixMergeW mergeDirty r hm))

theorem toffoliCountAlong_streamingPrefix {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (r : ℕ) (hr : r < n) (hm : mergeDirty.isSome → r ≤ n - 2) (out : Fin r → Bool) :
    (W.streamingPrefix d mergeDirty gateCtrl r hr hm).toffoliCountAlong out =
      r + 1 + if gateCtrl.isSome then 2 else 0 := by
  induction r with
  | zero =>
    simp only [streamingPrefix, AdaptiveCircuit.toffoliCountAlong_unitary,
      gateListToffoliCount_append, gateListToffoliCount_ctrlFlipPrefix,
      gateListToffoliCount_bit0StepGates, zero_add]
    split_ifs <;> omega
  | succ r ih =>
    simp only [streamingPrefix, AdaptiveCircuit.toffoliCountAlong_seq,
      ih (Nat.lt_of_succ_lt hr) (fun h => Nat.le_of_succ_le (hm h)), toffoliCountAlong_stepBitVent]
    omega

/-- Intermediate computational basis state after `streamingPrefix` has processed bits `0, …, r`. -/
noncomputable def prefixState {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (r : ℕ) (x : Fin N → Bool) :
    Fin N → Bool :=
  let xb : Fin n → Bool := fun i => x (W.target i)
  let db : Fin n → Bool := effOffset (ctrlBit W.ctrl x) d
  let c0 : Bool := W.effCarryIn gateCtrl x
  fun q =>
    if q = W.activeClean (r + 1) then
      carryBit (padBits xb) (padBits db) c0 (r + 1)
    else if q = W.idleClean (r + 1) then
      false
    else if hqt : ∃ i : Fin n, W.target i = q then
      if hqt.choose.val ≤ r then
        addBits xb db c0 hqt.choose
      else
        x q ^^ (ctrlBit W.ctrl x && d hqt.choose)
    else
      match mergeDirty with
      | none => x q
      | some M =>
          if hqm : ∃ j : Fin (n - 2), j.val < r ∧ M.dirty j = q then
            x q ^^ carryBit (padBits xb) (padBits db) c0 (hqm.choose.val + 1)
          else x q

private theorem ctrlBit_prefixState {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (r : ℕ) (x : Fin N → Bool) :
    ctrlBit W.ctrl (W.prefixState d mergeDirty gateCtrl r x) = ctrlBit W.ctrl x := by
  cases h : W.ctrl with
  | none => simp only [ctrlBit_none]
  | some c =>
    have h1 : c ≠ W.activeClean (r + 1) := W.ctrl_ne_activeClean (r + 1) c h
    have h2 : c ≠ W.idleClean (r + 1) := W.ctrl_ne_idleClean (r + 1) c h
    have h3 : ¬∃ i : Fin n, W.target i = c := fun ⟨i, hi⟩ => W.ctrl_ne_target c h i hi.symm
    simp only [ctrlBit_some, prefixState, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
    cases mergeDirty with
    | none => rfl
    | some M =>
      have h4 : ¬∃ j : Fin (n - 2), j.val < r ∧ M.dirty j = c :=
        fun ⟨j, _, hj⟩ => M.dirty_ne_ctrl c h j hj.symm
      simp only [h4, ↓reduceDIte]

private theorem prefixState_target_gt {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (r : ℕ) (x : Fin N → Bool)
    (i : Fin n) (hi : r < i.val) :
    W.prefixState d mergeDirty gateCtrl r x (W.target i) =
      (x (W.target i) ^^ (ctrlBit W.ctrl x && d i)) := by
  have h1 : W.target i ≠ W.activeClean (r + 1) := (W.activeClean_ne_target (r + 1) i).symm
  have h2 : W.target i ≠ W.idleClean (r + 1) := (W.idleClean_ne_target (r + 1) i).symm
  have hex : ∃ j : Fin n, W.target j = W.target i := ⟨i, rfl⟩
  have hch : hex.choose = i := W.target_inj hex.choose_spec
  have hnotle : ¬i.val ≤ r := by omega
  simp only [prefixState, h1, h2, hex, ↓reduceIte, ↓reduceDIte, hch, hnotle]

private noncomputable def flipTargetState {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (x : Fin N → Bool) : Fin N → Bool :=
  fun q =>
    if hq : ∃ i : Fin n, i.val < n ∧ W.target i = q then
      x q ^^ (ctrlBit W.ctrl x && d hq.choose)
    else x q

private theorem flipTargetState_of_not_target {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (x : Fin N → Bool) (q : Fin N) (hq : ∀ i : Fin n, W.target i ≠ q) :
    W.flipTargetState d x q = x q := by
  have hno : ¬∃ i : Fin n, i.val < n ∧ W.target i = q := fun ⟨i, _, hi⟩ => hq i hi
  simp only [flipTargetState, hno, ↓reduceDIte]

private theorem flipTargetState_target {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (x : Fin N → Bool) (i : Fin n) :
    W.flipTargetState d x (W.target i) = (x (W.target i) ^^ (ctrlBit W.ctrl x && d i)) := by
  have hex : ∃ j : Fin n, j.val < n ∧ W.target j = W.target i := ⟨i, i.isLt, rfl⟩
  have hch : hex.choose = i := W.target_inj hex.choose_spec.2
  simp only [flipTargetState, hex, ↓reduceDIte, hch]

private theorem ctrlBit_flipTargetState {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (x : Fin N → Bool) : ctrlBit W.ctrl (W.flipTargetState d x) = ctrlBit W.ctrl x := by
  cases h : W.ctrl with
  | none => simp only [ctrlBit_none]
  | some c =>
    simp only [ctrlBit_some]
    exact W.flipTargetState_of_not_target d x c (fun i => (W.ctrl_ne_target c h i).symm)

private theorem effCarryIn_flipTargetState {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (x : Fin N → Bool) :
    W.effCarryIn gateCtrl (W.flipTargetState d x) = W.effCarryIn gateCtrl x := by
  cases gateCtrl with
  | none =>
    exact W.flipTargetState_of_not_target d x W.carryIn (fun i => (W.carryIn_ne_target i).symm)
  | some p =>
    rcases p with ⟨c, hc⟩
    simp only [effCarryIn_some,
      W.flipTargetState_of_not_target d x c (fun i => (W.ctrl_ne_target c hc i).symm),
      W.flipTargetState_of_not_target d x W.carryIn (fun i => (W.carryIn_ne_target i).symm)]

private theorem evalGates_flipAndBit0_ket {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (hn : 0 < n) (nxt : Fin N) (hnxt_c0 : W.clean0 ≠ nxt) (hnxt_ci : W.carryIn ≠ nxt)
    (hnxt_t0 : W.target ⟨0, hn⟩ ≠ nxt) (hcnxt : ∀ c, W.ctrl = some c → c ≠ nxt)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (x : Fin N → Bool)
    (hc0 : x W.clean0 = false) :
    evalGates
      (ctrlFlipPrefix W.ctrl W.target d W.ctrl_ne_target n le_rfl ++
        W.bit0StepGates d hn nxt hnxt_c0 hnxt_ci hnxt_t0 hcnxt gateCtrl)
      (ket x) =
      ket (Function.update
        (Function.update (W.flipTargetState d x) (W.target ⟨0, hn⟩)
          (addBits (fun i => x (W.target i)) (effOffset (ctrlBit W.ctrl x) d)
            (W.effCarryIn gateCtrl x) ⟨0, hn⟩))
        nxt
        (W.flipTargetState d x nxt ^^
          carryBit (padBits (fun i => x (W.target i)))
            (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) 1)) := by
  rw [evalGates_append, evalGates_ctrlFlipPrefix_ket _ _ W.target_inj]
  change evalGates _ (ket (W.flipTargetState d x)) = _
  set xF := W.flipTargetState d x
  have hxF_c0 : xF W.clean0 = false := by
    rw [show xF W.clean0 = x W.clean0 from
      W.flipTargetState_of_not_target d x W.clean0 (fun i => (W.clean0_ne_target i).symm), hc0]
  have hxF_ctrl : ctrlBit W.ctrl xF = ctrlBit W.ctrl x := W.ctrlBit_flipTargetState d x
  have hxF_ci : W.effCarryIn gateCtrl xF = W.effCarryIn gateCtrl x :=
    W.effCarryIn_flipTargetState d gateCtrl x
  have hxF_t0 :
      xF (W.target ⟨0, hn⟩) = (x (W.target ⟨0, hn⟩) ^^ (ctrlBit W.ctrl x && d ⟨0, hn⟩)) :=
    W.flipTargetState_target d x ⟨0, hn⟩
  rw [evalGates_bit0StepGates_ket W d hn nxt hnxt_c0 hnxt_ci hnxt_t0 hcnxt gateCtrl xF hxF_c0]
  congr 1
  simp only [hxF_t0, hxF_ci, hxF_ctrl, addBits_apply, carryBit_succ, carryBit_zero,
    padBits_of_lt _ hn, effOffset_apply, maj_eq_pivot]

theorem evalBranch_streamingPrefix_ket {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (r : ℕ) (hr : r < n) (hm : mergeDirty.isSome → r ≤ n - 2)
    (out : Fin r → Bool) (x : Fin N → Bool)
    (hc0 : x W.clean0 = false) (hc1 : x W.clean1 = false) :
    (W.streamingPrefix d mergeDirty gateCtrl r hr hm).evalBranch out (ket x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ r *
        ∏ j : Fin r, phaseSign (out j)
          (carryBit (padBits (fun i => x (W.target i)))
            (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1))) •
      ket (W.prefixState d mergeDirty gateCtrl r x) := by
  let xb : Fin n → Bool := fun i => x (W.target i)
  let db : Fin n → Bool := effOffset (ctrlBit W.ctrl x) d
  let c0 : Bool := W.effCarryIn gateCtrl x
  induction r with
  | zero =>
    simp only [streamingPrefix, AdaptiveCircuit.evalBranch_unitary, pow_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, one_smul]
    rw [W.evalGates_flipAndBit0_ket d hr W.clean1 W.clean0_ne_clean1 W.clean1_ne_carryIn.symm
        (W.clean1_ne_target ⟨0, hr⟩).symm W.ctrl_ne_clean1 gateCtrl x hc0]
    congr 1
    funext q
    rw [prefixState]
    have hact1 : W.activeClean 1 = W.clean1 := rfl
    have hidle1 : W.idleClean 1 = W.clean0 := rfl
    simp only [Nat.zero_add, hact1, hidle1]
    by_cases hqc1 : q = W.clean1
    · subst hqc1
      simp only [↓reduceIte, Function.update_self,
        W.flipTargetState_of_not_target d x W.clean1 (fun i => (W.clean1_ne_target i).symm),
        hc1, Bool.false_xor]
    · by_cases hqc0 : q = W.clean0
      · subst hqc0
        simp only [hqc1, ↓reduceIte, Function.update_of_ne hqc1,
          Function.update_of_ne (W.clean0_ne_target ⟨0, hr⟩),
          W.flipTargetState_of_not_target d x W.clean0 (fun i => (W.clean0_ne_target i).symm), hc0]
      · simp only [hqc1, hqc0, ↓reduceIte, Function.update_of_ne hqc1]
        by_cases hqt : ∃ i : Fin n, W.target i = q
        · simp only [hqt, ↓reduceDIte]
          by_cases hq0 : q = W.target ⟨0, hr⟩
          · subst hq0
            have hch : hqt.choose = ⟨0, hr⟩ := W.target_inj hqt.choose_spec
            simp only [Function.update_self, hch, Nat.le_refl, ↓reduceIte]
          · rw [Function.update_of_ne hq0]
            have hnotle : ¬hqt.choose.val ≤ 0 := by
              intro hle
              apply hq0
              rw [← hqt.choose_spec]
              exact congrArg W.target (Fin.ext (by dsimp; omega))
            have hq_eq :
                W.flipTargetState d x q = (x q ^^ (ctrlBit W.ctrl x && d hqt.choose)) := by
              have h := W.flipTargetState_target d x hqt.choose
              rw [hqt.choose_spec] at h
              exact h
            simp only [hnotle, ↓reduceIte, hq_eq]
        · have hnot0 : q ≠ W.target ⟨0, hr⟩ := fun h => hqt ⟨⟨0, hr⟩, h.symm⟩
          simp only [hqt, ↓reduceDIte, Function.update_of_ne hnot0,
            W.flipTargetState_of_not_target d x q (fun i hi => hqt ⟨i, hi⟩)]
          cases mergeDirty with
          | none => rfl
          | some M =>
            have hnom : ¬∃ j : Fin (n - 2), j.val < 0 ∧ M.dirty j = q := by
              rintro ⟨_, hj, _⟩; omega
            simp only [hnom, ↓reduceDIte]
  | succ r ih =>
    simp only [streamingPrefix, AdaptiveCircuit.evalBranch_seq]
    rw [ih (Nat.lt_of_succ_lt hr) (fun h => Nat.le_of_succ_le (hm h)), map_smul]
    set xP := W.prefixState d mergeDirty gateCtrl r x
    have hxP_prev : xP (W.activeClean (r + 1)) = carryBit (padBits xb) (padBits db) c0 (r + 1) := by
      simp [xP, prefixState, xb, db, c0]
    have hxP_nxt : xP (W.idleClean (r + 1)) = false := by
      simp [xP, prefixState, (W.activeClean_ne_idleClean (r + 1)).symm]
    have hxP_ctrl : ctrlBit W.ctrl xP = ctrlBit W.ctrl x :=
      W.ctrlBit_prefixState d mergeDirty gateCtrl r x
    have hxP_tgt :
        xP (W.target ⟨r + 1, hr⟩) =
          (x (W.target ⟨r + 1, hr⟩) ^^ (ctrlBit W.ctrl x && d ⟨r + 1, hr⟩)) :=
      W.prefixState_target_gt d mergeDirty gateCtrl r x ⟨r + 1, hr⟩ (Nat.lt_succ_self r)
    have hm_tgt : ∀ g hpg, W.prefixMergeW mergeDirty r hm = some ⟨g, hpg⟩ →
        g ≠ W.target ⟨r + 1, hr⟩ := by
      cases mergeDirty with | none => simp [prefixMergeW] | some M =>
        intro g hpg h; simp only [prefixMergeW, Option.some.injEq, Subtype.mk.injEq] at h; subst h
        exact M.dirty_ne_target _ _
    have hm_nxt : ∀ g hpg, W.prefixMergeW mergeDirty r hm = some ⟨g, hpg⟩ →
        g ≠ W.idleClean (r + 1) := by
      cases mergeDirty with | none => simp [prefixMergeW] | some M =>
        intro g hpg h; simp only [prefixMergeW, Option.some.injEq, Subtype.mk.injEq] at h; subst h
        exact W.dirty_ne_idleClean M (r + 1) _
    have hm_ctrl : ∀ g hpg, W.prefixMergeW mergeDirty r hm = some ⟨g, hpg⟩ →
        ∀ c, W.ctrl = some c → c ≠ g := by
      cases mergeDirty with | none => simp [prefixMergeW] | some M =>
        intro g hpg h c hc; simp only [prefixMergeW, Option.some.injEq, Subtype.mk.injEq] at h
        subst h; exact M.dirty_ne_ctrl c hc _
    rw [evalBranch_stepBitVent_ket W.ctrl (d ⟨r + 1, hr⟩) (W.activeClean (r + 1))
        (W.target ⟨r + 1, hr⟩) (W.idleClean (r + 1))
        (W.activeClean_ne_target (r + 1) ⟨r + 1, hr⟩) (W.activeClean_ne_idleClean (r + 1))
        (W.idleClean_ne_target (r + 1) ⟨r + 1, hr⟩).symm
        (W.ctrl_ne_activeClean (r + 1)) (fun c hc => W.ctrl_ne_target c hc ⟨r + 1, hr⟩)
        (W.ctrl_ne_idleClean (r + 1)) (W.prefixMergeW mergeDirty r hm) hm_tgt hm_nxt hm_ctrl,
      smul_smul, hxP_prev]
    congr 1
    · rw [Fin.prod_univ_castSucc, pow_succ]
      have hcast (j : Fin r) : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl
      have hlast : Fin.natAdd r (0 : Fin 1) = Fin.last r := Fin.ext (by simp)
      simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last, hcast, hlast]
      ring
    · congr 1; funext q; rw [prefixState]
      rw [W.activeClean_succ_eq_idleClean (r + 1), W.idleClean_succ_eq_activeClean (r + 1)]
      by_cases hqp : q = W.activeClean (r + 1)
      · subst hqp; simp only [↓reduceIte, W.activeClean_ne_idleClean (r + 1)]
      · by_cases hqn : q = W.idleClean (r + 1)
        · subst hqn
          simp only [hqp, (W.idleClean_ne_target (r + 1) ⟨r + 1, hr⟩), ↓reduceIte, hxP_nxt,
            hxP_ctrl, hxP_tgt, Bool.false_xor, carryBit_succ, padBits_of_lt _ hr,
            effOffset_apply, maj_eq_pivot]
          rfl
        · by_cases hqt1 : q = W.target ⟨r + 1, hr⟩
          · subst hqt1
            have hex : ∃ i : Fin n, W.target i = W.target ⟨r + 1, hr⟩ := ⟨⟨r + 1, hr⟩, rfl⟩
            have hch : hex.choose = ⟨r + 1, hr⟩ := W.target_inj hex.choose_spec
            simp only [hqp, hqn, hex, hch, Nat.le_refl, ↓reduceIte, ↓reduceDIte, hxP_tgt,
              addBits_apply, effOffset_apply, xb, db, c0]
          · simp only [hqp, hqt1, hqn, ↓reduceIte]
            by_cases hqt : ∃ i : Fin n, W.target i = q
            · have hne_val : hqt.choose.val ≠ r + 1 := by
                intro heq; apply hqt1; rw [← hqt.choose_spec]
                exact congrArg W.target (Fin.ext heq)
              have hiff : hqt.choose.val ≤ r ↔ hqt.choose.val ≤ r + 1 := by omega
              cases mergeDirty with
              | none =>
                simp only [prefixMergeW, Option.elim, xP, prefixState, hqp, hqn, hqt, ↓reduceIte,
                  ↓reduceDIte]
                by_cases hle : hqt.choose.val ≤ r
                · simp only [hle, hiff.mp hle, ↓reduceIte]
                · simp only [hle, mt hiff.mpr hle, ↓reduceIte]
              | some M =>
                have hlt : r < n - 2 := by have := hm rfl; omega
                have hqne : q ≠ M.dirty ⟨r, hlt⟩ := by
                  obtain ⟨i, rfl⟩ := hqt; exact (M.dirty_ne_target ⟨r, hlt⟩ i).symm
                simp only [prefixMergeW, Option.elim, hqne, xP, prefixState, hqp, hqn, hqt,
                  ↓reduceIte, ↓reduceDIte]
                by_cases hle : hqt.choose.val ≤ r
                · simp only [hle, hiff.mp hle, ↓reduceIte]
                · simp only [hle, mt hiff.mpr hle, ↓reduceIte]
            · cases mergeDirty with
              | none =>
                simp only [prefixMergeW, Option.elim, xP, prefixState, hqp, hqn, hqt, ↓reduceIte,
                  ↓reduceDIte]
              | some M =>
                have hlt : r < n - 2 := by have := hm rfl; omega
                by_cases hqm : q = M.dirty ⟨r, hlt⟩
                · subst hqm
                  have hno : ¬∃ j : Fin (n - 2), j.val < r ∧ M.dirty j = M.dirty ⟨r, hlt⟩ := by
                    rintro ⟨j, hj, heq⟩
                    have := congrArg Fin.val (M.dirty_inj heq); dsimp at this; omega
                  have hex : ∃ j : Fin (n - 2), j.val < r + 1 ∧ M.dirty j = M.dirty ⟨r, hlt⟩ :=
                    ⟨⟨r, hlt⟩, Nat.lt_succ_self r, rfl⟩
                  have hch : hex.choose = ⟨r, hlt⟩ := M.dirty_inj hex.choose_spec.2
                  simp only [prefixMergeW, Option.elim, ↓reduceIte, xP, prefixState, hqp, hqn, hqt,
                    hno, hex, ↓reduceDIte, hch, xb, db, c0]
                · simp only [prefixMergeW, Option.elim, hqm, ↓reduceIte, xP, prefixState, hqp, hqn,
                    hqt, ↓reduceDIte]
                  by_cases hexr : ∃ j : Fin (n - 2), j.val < r ∧ M.dirty j = q
                  · have hex' : ∃ j : Fin (n - 2), j.val < r + 1 ∧ M.dirty j = q := by
                      obtain ⟨j, hj, heq⟩ := hexr
                      exact ⟨j, Nat.lt_succ_of_lt hj, heq⟩
                    have hch : hexr.choose = hex'.choose :=
                      M.dirty_inj (hexr.choose_spec.2.trans hex'.choose_spec.2.symm)
                    simp only [hexr, hex', ↓reduceDIte, hch]
                  · have hno' : ¬∃ j : Fin (n - 2), j.val < r + 1 ∧ M.dirty j = q := by
                      rintro ⟨j, hj, heq⟩
                      by_cases hjr : j.val = r
                      · apply hqm
                        rw [← heq]
                        exact congrArg M.dirty (Fin.ext hjr)
                      · exact hexr ⟨j, by omega, heq⟩
                    simp only [hexr, hno', ↓reduceDIte]

/-! ### Full Streaming Vented Adder (`fig:streaming-adder`, optionally with merged carry-XOR) -/

/-- **Streaming vented adder** (`fig:streaming-adder`, `main.tex`, lines 238–253) with optional
merged carry-XOR (`mergeDirty`, `main.tex`, lines 279, 296) and optional `carryIn` gating.
* Uses `2` clean ancillae (`clean0`, `clean1`), restoring both to `|0⟩`.
* Produces `n - 2` vented measurement bits.
* Uses `n - 1` Toffolis (for `n ≥ 1`, `0` for `n = 0`) when `gateCtrl = none` (plus `+2` for
  `n ≥ 2` or `+1` for `n = 1` when `gateCtrl.isSome`). -/
def streamingAdder {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) : AdaptiveCircuit N (n - 2) :=
  match n with
  | 0 => AdaptiveCircuit.unitary []
  | 1 =>
      let i0 : Fin 1 := ⟨0, by omega⟩
      AdaptiveCircuit.unitary
        (ctrlFlipGate W.ctrl (d i0) (W.target i0) (fun c hc => W.ctrl_ne_target c hc i0) ++
          match gateCtrl with
          | none => [BasicGate.cnot W.carryIn (W.target i0) (W.carryIn_ne_target i0)]
          | some ⟨c, hc⟩ =>
              [BasicGate.toffoli c W.carryIn (W.target i0) (W.ctrl_ne_carryIn c hc)
                (W.ctrl_ne_target c hc i0) (W.carryIn_ne_target i0)])
  | 2 =>
      let i0 : Fin 2 := ⟨0, by omega⟩
      let i1 : Fin 2 := ⟨1, by omega⟩
      have h01 : W.target i0 ≠ W.target i1 := fun h => by
        have := congrArg Fin.val (W.target_inj h); simp [i0, i1] at this
      AdaptiveCircuit.unitary
        (ctrlFlipPrefix W.ctrl W.target d W.ctrl_ne_target 2 le_rfl ++
          W.bit0StepGates d (by omega) (W.target i1) (W.clean0_ne_target i1)
            (W.carryIn_ne_target i1) h01 (fun c hc => W.ctrl_ne_target c hc i1) gateCtrl)
  | n' + 3 =>
      let kLast : Fin (n' + 3) := ⟨n' + 1, by omega⟩
      let iTop : Fin (n' + 3) := ⟨n' + 2, by omega⟩
      have hlt_top : W.target kLast ≠ W.target iTop := fun h => by
        have := congrArg Fin.val (W.target_inj h); simp [kLast, iTop] at this
      let prev := W.activeClean (n' + 1)
      let mergeW : Option { g : Fin N // prev ≠ g } :=
        match mergeDirty with
        | none => none
        | some M =>
            some ⟨M.dirty ⟨n', by omega⟩, (W.dirty_ne_activeClean M (n' + 1) ⟨n', by omega⟩).symm⟩
      AdaptiveCircuit.seq
        (W.streamingPrefix d mergeDirty gateCtrl n' (by omega) (fun _ => by omega))
        (stepBitVent W.ctrl (d kLast) prev (W.target kLast) (W.target iTop)
          (W.activeClean_ne_target (n' + 1) kLast)
          (W.activeClean_ne_target (n' + 1) iTop)
          hlt_top
          (W.ctrl_ne_activeClean (n' + 1))
          (fun c hc => W.ctrl_ne_target c hc iTop)
          mergeW)

/-- Exact branch-independent Toffoli count of `streamingAdder`:
* ungated (`gateCtrl = none`): `n - 1` for all `n` (note `0 - 1 = 0`, `1 - 1 = 0`);
* gated (`gateCtrl.isSome`): `0` for `n = 0`, `1` for `n = 1`, `n + 1` for `n ≥ 2`. -/
theorem toffoliCountAlong_streamingAdder {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (out : Fin (n - 2) → Bool) :
    (W.streamingAdder d mergeDirty gateCtrl).toffoliCountAlong out =
      match n with
      | 0 => 0
      | 1 => if gateCtrl.isSome then 1 else 0
      | k + 2 => k + 1 + if gateCtrl.isSome then 2 else 0 := by
  match n with
  | 0 => simp [streamingAdder]
  | 1 =>
    cases gateCtrl with
    | none => simp [streamingAdder]
    | some p => simp [streamingAdder]
  | 2 =>
    simp only [streamingAdder, AdaptiveCircuit.toffoliCountAlong_unitary,
      gateListToffoliCount_append, gateListToffoliCount_ctrlFlipPrefix,
      gateListToffoliCount_bit0StepGates, zero_add]
    split_ifs <;> omega
  | n' + 3 =>
    simp only [streamingAdder, AdaptiveCircuit.toffoliCountAlong_seq,
      toffoliCountAlong_streamingPrefix, toffoliCountAlong_stepBitVent]
    omega

/-- Classical final state of `streamingAdder`: updates `target` to `addBits`, optionally XORs
`c₁, …, c_{n-2}` into `mergeDirty`, and leaves all other qubits (including `clean0`, `clean1`,
`carryIn`, `ctrl`, and spectators) untouched. -/
noncomputable def streamingAdderMap {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (x : Fin N → Bool) : Fin N → Bool :=
  let xb : Fin n → Bool := fun i => x (W.target i)
  let db : Fin n → Bool := effOffset (ctrlBit W.ctrl x) d
  let c0 : Bool := W.effCarryIn gateCtrl x
  fun q =>
    if hqt : ∃ i : Fin n, W.target i = q then
      addBits xb db c0 hqt.choose
    else
      match mergeDirty with
      | none => x q
      | some M =>
          if hqm : ∃ j : Fin (n - 2), M.dirty j = q then
            x q ^^ carryBit (padBits xb) (padBits db) c0 (hqm.choose.val + 1)
          else x q

theorem streamingAdderMap_target {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W)) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (x : Fin N → Bool) (i : Fin n) :
    W.streamingAdderMap d mergeDirty gateCtrl x (W.target i) =
      addBits (fun j => x (W.target j)) (effOffset (ctrlBit W.ctrl x) d)
        (W.effCarryIn gateCtrl x) i := by
  have hex : ∃ j : Fin n, W.target j = W.target i := ⟨i, rfl⟩
  have hch : hex.choose = i := W.target_inj hex.choose_spec
  simp only [streamingAdderMap, hex, ↓reduceDIte, hch]

theorem streamingAdderMap_dirty {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (M : MergeDirtyWires W) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (x : Fin N → Bool) (j : Fin (n - 2)) :
    W.streamingAdderMap d (some M) gateCtrl x (M.dirty j) =
      (x (M.dirty j) ^^ carryBit (padBits (fun i => x (W.target i)))
        (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1)) := by
  have hnt : ¬∃ i : Fin n, W.target i = M.dirty j := fun ⟨i, hi⟩ => M.dirty_ne_target j i hi.symm
  have hex : ∃ k : Fin (n - 2), M.dirty k = M.dirty j := ⟨j, rfl⟩
  have hch : hex.choose = j := M.dirty_inj hex.choose_spec
  simp only [streamingAdderMap, hnt, hex, ↓reduceDIte, hch]

theorem streamingAdderMap_other {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W)) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (x : Fin N → Bool) (q : Fin N) (hqt : ∀ i : Fin n, W.target i ≠ q)
    (hqm : ∀ M, mergeDirty = some M → ∀ j : Fin (n - 2), M.dirty j ≠ q) :
    W.streamingAdderMap d mergeDirty gateCtrl x q = x q := by
  have hnt : ¬∃ i : Fin n, W.target i = q := fun ⟨i, hi⟩ => hqt i hi
  simp only [streamingAdderMap, hnt, ↓reduceDIte]
  cases hm : mergeDirty with
  | none => rfl
  | some M =>
    have hnd : ¬∃ j : Fin (n - 2), M.dirty j = q := fun ⟨j, hj⟩ => hqm M hm j hj
    simp only [hnd, ↓reduceDIte]

/-- **Exact Kraus-branch correctness of `streamingAdder`** (`fig:streaming-adder`,
`main.tex`, lines 238–253): for any basis state `|x⟩` with `clean0 = clean1 = false` and any
measurement record `out : Fin (n - 2) → Bool`, `streamingAdder` restores both clean ancillae to
`false`, computes `target ↦ (target + ctrl·d + effCarryIn) mod 2^n`, optionally XORs
`c₁, …, c_{n-2}` into `mergeDirty`, and acquires exact amplitude
`((√2)⁻¹)^(n - 2) · ∏_{k < n - 2} (-1)^(out k · c_{k + 1})`. -/
theorem evalBranch_streamingAdder_ket {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (mergeDirty : Option (MergeDirtyWires W))
    (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (out : Fin (n - 2) → Bool) (x : Fin N → Bool)
    (hc0 : x W.clean0 = false) (hc1 : x W.clean1 = false) :
    (W.streamingAdder d mergeDirty gateCtrl).evalBranch out (ket x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - 2) *
        ∏ j : Fin (n - 2), phaseSign (out j)
          (carryBit (padBits (fun i => x (W.target i)))
            (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1))) •
      ket (W.streamingAdderMap d mergeDirty gateCtrl x) := by
  match n with
  | 0 =>
    have hprod : (∏ j : Fin (0 - 2), phaseSign (out j)
        (carryBit (padBits (fun i => x (W.target i)))
          (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1))) = 1 :=
      Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)
    simp only [streamingAdder, AdaptiveCircuit.evalBranch_unitary, evalGates_nil, hprod,
      Nat.zero_sub, pow_zero, mul_one, one_smul]
    congr 1; funext q
    rw [W.streamingAdderMap_other d mergeDirty gateCtrl x q (fun i => i.elim0)
      (fun _ _ j => j.elim0)]
  | 1 =>
    have hprod : (∏ j : Fin (1 - 2), phaseSign (out j)
        (carryBit (padBits (fun i => x (W.target i)))
          (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1))) = 1 :=
      Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)
    simp only [streamingAdder, AdaptiveCircuit.evalBranch_unitary, hprod, Nat.reduceSub, pow_zero,
      mul_one, one_smul, evalGates_append, evalGates_ctrlFlipGate_ket]
    let i0 : Fin 1 := ⟨0, by omega⟩
    trans ket (Function.update x (W.target i0)
      ((x (W.target i0) ^^ (ctrlBit W.ctrl x && d i0)) ^^ W.effCarryIn gateCtrl x))
    · cases gateCtrl with
      | none =>
        simp only [evalGates_cons, evalGates_nil, BasicGate.eval_cnot_ket, Function.update_self,
          Function.update_idem, effCarryIn_none]
        rw [Function.update_of_ne (W.carryIn_ne_target i0)]
      | some p =>
        rcases p with ⟨c, hc⟩
        simp only [evalGates_cons, evalGates_nil, BasicGate.eval_toffoli_ket, Function.update_self,
          Function.update_idem, effCarryIn_some]
        rw [Function.update_of_ne (W.ctrl_ne_target c hc i0),
          Function.update_of_ne (W.carryIn_ne_target i0)]
    · congr 1; funext q
      by_cases hq0 : q = W.target i0
      · subst hq0
        simp only [Function.update_self, W.streamingAdderMap_target, addBits_apply, carryBit_zero,
          effOffset_apply, i0]
      · have hno : ∀ i : Fin 1, W.target i ≠ q := fun i hi =>
          hq0 (hi.symm.trans (congrArg W.target (Subsingleton.elim i i0)))
        rw [Function.update_of_ne hq0, W.streamingAdderMap_other d mergeDirty gateCtrl x q hno
          (fun _ _ j => j.elim0)]
  | 2 =>
    have hprod : (∏ j : Fin (2 - 2), phaseSign (out j)
        (carryBit (padBits (fun i => x (W.target i)))
          (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1))) = 1 :=
      Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)
    simp only [streamingAdder, AdaptiveCircuit.evalBranch_unitary, hprod, Nat.sub_self, pow_zero,
      mul_one, one_smul]
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    have h01 : W.target i0 ≠ W.target i1 := fun h => by
      have := congrArg Fin.val (W.target_inj h); simp [i0, i1] at this
    rw [W.evalGates_flipAndBit0_ket d (by omega) (W.target i1) (W.clean0_ne_target i1)
        (W.carryIn_ne_target i1) h01 (fun c hc => W.ctrl_ne_target c hc i1) gateCtrl x hc0]
    congr 1
    funext q
    by_cases hq1 : q = W.target i1
    · subst hq1
      simp only [Function.update_self, W.streamingAdderMap_target, W.flipTargetState_target,
        addBits_apply, effOffset_apply, i1]
    · by_cases hq0 : q = W.target i0
      · subst hq0
        simp only [Function.update_of_ne hq1, Function.update_self, W.streamingAdderMap_target, i0]
      · have hno : ∀ i : Fin 2, W.target i ≠ q := fun i hi => by
          have h01i : i.val = 0 ∨ i.val = 1 := by omega
          rcases h01i with h0 | h1
          · exact hq0 (hi.symm.trans (congrArg W.target (Fin.ext h0)))
          · exact hq1 (hi.symm.trans (congrArg W.target (Fin.ext h1)))
        rw [Function.update_of_ne hq1, Function.update_of_ne hq0,
          W.streamingAdderMap_other d mergeDirty gateCtrl x q hno (fun _ _ j => j.elim0)]
        exact W.flipTargetState_of_not_target d x q hno
  | n' + 3 =>
    let xb : Fin (n' + 3) → Bool := fun i => x (W.target i)
    let db : Fin (n' + 3) → Bool := effOffset (ctrlBit W.ctrl x) d
    let c0 : Bool := W.effCarryIn gateCtrl x
    let kLast : Fin (n' + 3) := ⟨n' + 1, by omega⟩
    let iTop : Fin (n' + 3) := ⟨n' + 2, by omega⟩
    have hlt_top : W.target kLast ≠ W.target iTop := fun h => by
      have := congrArg Fin.val (W.target_inj h); simp [kLast, iTop] at this
    simp only [streamingAdder, AdaptiveCircuit.evalBranch_seq]
    rw [evalBranch_streamingPrefix_ket W d mergeDirty gateCtrl n' (by omega) (fun _ => by omega)
        _ x hc0 hc1, map_smul]
    set xP := W.prefixState d mergeDirty gateCtrl n' x
    have hxP_prev : xP (W.activeClean (n' + 1)) = carryBit (padBits xb) (padBits db) c0 (n' + 1) :=
      by simp [xP, prefixState, xb, db, c0]
    have hxP_idle : xP (W.idleClean (n' + 1)) = false := by
      simp [xP, prefixState, (W.activeClean_ne_idleClean (n' + 1)).symm]
    have hxP_ctrl : ctrlBit W.ctrl xP = ctrlBit W.ctrl x :=
      W.ctrlBit_prefixState d mergeDirty gateCtrl n' x
    have hxP_kLast :
        xP (W.target kLast) = (x (W.target kLast) ^^ (ctrlBit W.ctrl x && d kLast)) :=
      W.prefixState_target_gt d mergeDirty gateCtrl n' x kLast (by simp [kLast])
    have hxP_iTop :
        xP (W.target iTop) = (x (W.target iTop) ^^ (ctrlBit W.ctrl x && d iTop)) :=
      W.prefixState_target_gt d mergeDirty gateCtrl n' x iTop (by simp [iTop])
    let mergeW : Option { g : Fin N // W.activeClean (n' + 1) ≠ g } :=
      match mergeDirty with
      | none => none
      | some M =>
          some ⟨M.dirty ⟨n', by omega⟩, (W.dirty_ne_activeClean M (n' + 1) ⟨n', by omega⟩).symm⟩
    have hm_tgt : ∀ g hpg, mergeW = some ⟨g, hpg⟩ → g ≠ W.target kLast := by
      cases mergeDirty with | none => simp [mergeW] | some M =>
        intro g hpg h; simp only [mergeW, Option.some.injEq, Subtype.mk.injEq] at h; subst h
        exact M.dirty_ne_target _ _
    have hm_nxt : ∀ g hpg, mergeW = some ⟨g, hpg⟩ → g ≠ W.target iTop := by
      cases mergeDirty with | none => simp [mergeW] | some M =>
        intro g hpg h; simp only [mergeW, Option.some.injEq, Subtype.mk.injEq] at h; subst h
        exact M.dirty_ne_target _ _
    have hm_ctrl : ∀ g hpg, mergeW = some ⟨g, hpg⟩ → ∀ c, W.ctrl = some c → c ≠ g := by
      cases mergeDirty with | none => simp [mergeW] | some M =>
        intro g hpg h c hc; simp only [mergeW, Option.some.injEq, Subtype.mk.injEq] at h; subst h
        exact M.dirty_ne_ctrl c hc _
    change _ • (stepBitVent _ _ _ _ _ _ _ _ _ _ mergeW).evalBranch _ (ket xP) = _
    rw [evalBranch_stepBitVent_ket W.ctrl (d kLast) (W.activeClean (n' + 1)) (W.target kLast)
        (W.target iTop) (W.activeClean_ne_target (n' + 1) kLast)
        (W.activeClean_ne_target (n' + 1) iTop) hlt_top
        (W.ctrl_ne_activeClean (n' + 1)) (fun c hc => W.ctrl_ne_target c hc kLast)
        (fun c hc => W.ctrl_ne_target c hc iTop) mergeW hm_tgt hm_nxt hm_ctrl,
      smul_smul, hxP_prev]
    congr 1
    · change _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n' + 1) *
        ∏ j : Fin (n' + 1), phaseSign (out j) (carryBit (padBits xb) (padBits db) c0 (j.val + 1))
      rw [Fin.prod_univ_castSucc, pow_succ]
      have hcast (j : Fin n') : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl
      have hlast : Fin.natAdd n' (0 : Fin 1) = Fin.last n' := Fin.ext (by simp)
      simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last, hcast, hlast]
      ring
    · congr 1
      funext q
      by_cases hqp : q = W.activeClean (n' + 1)
      · subst hqp
        have hxact : x (W.activeClean (n' + 1)) = false := by
          unfold activeClean; split_ifs <;> assumption
        simp only [↓reduceIte,
          W.streamingAdderMap_other d mergeDirty gateCtrl x _
            (fun i => (W.activeClean_ne_target (n' + 1) i).symm)
            (fun M _ j => W.dirty_ne_activeClean M (n' + 1) j), hxact]
      · by_cases hqk : q = W.target kLast
        · subst hqk
          simp only [hqp, ↓reduceIte, W.streamingAdderMap_target, hxP_kLast,
            addBits_apply, effOffset_apply, xb, db, c0, kLast]
        · by_cases hqi : q = W.target iTop
          · subst hqi
            simp only [hqp, hqk, ↓reduceIte, W.streamingAdderMap_target, hxP_iTop,
              hxP_ctrl, hxP_kLast, addBits_apply, carryBit_succ, padBits_of_lt _ kLast.isLt,
              effOffset_apply, maj_eq_pivot, xb, db, c0, kLast, iTop]
          · simp only [hqp, hqk, hqi, ↓reduceIte]
            by_cases hqt : ∃ i : Fin (n' + 3), W.target i = q
            · obtain ⟨i, rfl⟩ := hqt
              have hle : i.val ≤ n' := by
                have hlt := i.isLt
                have hne1 : i.val ≠ n' + 1 := fun h => hqk (congrArg W.target (Fin.ext h))
                have hne2 : i.val ≠ n' + 2 := fun h => hqi (congrArg W.target (Fin.ext h))
                omega
              have hnotidle : W.target i ≠ W.idleClean (n' + 1) :=
                (W.idleClean_ne_target (n' + 1) i).symm
              have hex : ∃ j : Fin (n' + 3), W.target j = W.target i := ⟨i, rfl⟩
              have hch : hex.choose = i := W.target_inj hex.choose_spec
              rw [W.streamingAdderMap_target]
              cases mergeDirty with
              | none =>
                simp only [mergeW, Option.elim, xP, prefixState, hqp, hnotidle, hex, ↓reduceIte,
                  ↓reduceDIte, hch, hle]
              | some M =>
                have hqne : W.target i ≠ M.dirty ⟨n', by omega⟩ := (M.dirty_ne_target _ i).symm
                simp only [mergeW, Option.elim, hqne, xP, prefixState, hqp, hnotidle, hex,
                  ↓reduceIte, ↓reduceDIte, hch, hle]
            · by_cases hqidle : q = W.idleClean (n' + 1)
              · subst hqidle
                have hxid : x (W.idleClean (n' + 1)) = false := by
                  unfold idleClean; split_ifs <;> assumption
                rw [W.streamingAdderMap_other d mergeDirty gateCtrl x _
                  (fun i => (W.idleClean_ne_target (n' + 1) i).symm)
                  (fun M _ j => W.dirty_ne_idleClean M (n' + 1) j), hxid]
                cases mergeDirty with
                | none => simp only [mergeW, Option.elim, hxP_idle]
                | some M =>
                  simp only [mergeW, Option.elim, (W.dirty_ne_idleClean M (n' + 1) _).symm,
                    ↓reduceIte, hxP_idle]
              · cases mergeDirty with
                | none =>
                  rw [W.streamingAdderMap_other d none gateCtrl x q (fun i hi => hqt ⟨i, hi⟩)
                    (fun _ h => nomatch h)]
                  simp only [mergeW, Option.elim, xP, prefixState, hqp, hqidle, hqt, ↓reduceIte,
                    ↓reduceDIte]
                | some M =>
                  by_cases hqm : q = M.dirty ⟨n', by omega⟩
                  · subst hqm
                    have hno : ¬∃ j : Fin (n' + 3 - 2), j.val < n' ∧
                        M.dirty j = M.dirty ⟨n', by omega⟩ := by
                      rintro ⟨j, hj, heq⟩
                      have := congrArg Fin.val (M.dirty_inj heq); dsimp at this; omega
                    rw [W.streamingAdderMap_dirty]
                    simp only [mergeW, Option.elim, ↓reduceIte, xP, prefixState, hqp, hqidle, hqt,
                      hno, ↓reduceDIte, xb, db, c0]
                  · simp only [mergeW, Option.elim, hqm, ↓reduceIte, xP, prefixState, hqp, hqidle,
                      hqt, ↓reduceDIte]
                    by_cases hex : ∃ j : Fin (n' + 3 - 2), M.dirty j = q
                    · obtain ⟨j, rfl⟩ := hex
                      have hlt : j.val < n' := by
                        have := j.isLt
                        have hne : j.val ≠ n' := fun h => hqm (congrArg M.dirty (Fin.ext h))
                        omega
                      have hex' : ∃ k : Fin (n' + 3 - 2), k.val < n' ∧ M.dirty k = M.dirty j :=
                        ⟨j, hlt, rfl⟩
                      have hch : hex'.choose = j := M.dirty_inj hex'.choose_spec.2
                      rw [W.streamingAdderMap_dirty]
                      simp only [hex', ↓reduceDIte, hch]
                    · have hno' : ¬∃ j : Fin (n' + 3 - 2), j.val < n' ∧ M.dirty j = q :=
                        fun ⟨j, _, hj⟩ => hex ⟨j, hj⟩
                      rw [W.streamingAdderMap_other d (some M) gateCtrl x q
                        (fun i hi => hqt ⟨i, hi⟩) (fun _ h j hj => by
                          injection h with h1; subst h1; exact hex ⟨j, hj⟩)]
                      simp only [hno', ↓reduceDIte]

/-! ### Streaming Vented Adder with Carry-Out (Step 1 of Section 2.4) -/

/-- **Streaming vented adder with carry-out** (Step 1 of Section 2.4, `main.tex`, lines 335–338):
computes `target ↦ (target + ctrl·d + effCarryIn) mod 2^n` AND writes the carry-out `c_n` into
a clean ancilla `carryOut` (initialized to `0`), using `2` streaming clean ancillae (`clean0`,
`clean1`), `n` Toffoli gates (plus `+2` when `gateCtrl.isSome` and `n ≥ 1`), and venting
`n - 1` carries `c₁, …, c_{n-1}`. -/
def streamingAdderWithCarryOut {N n : ℕ} (W : StreamingWires N n) (d : Fin n → Bool)
    (carryOut : Fin N) (hco_c0 : W.clean0 ≠ carryOut) (hco_c1 : W.clean1 ≠ carryOut)
    (hco_ci : W.carryIn ≠ carryOut) (hco_tgt : ∀ i, W.target i ≠ carryOut)
    (hco_ctrl : ∀ c, W.ctrl = some c → c ≠ carryOut)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) : AdaptiveCircuit N (n - 1) :=
  match n with
  | 0 => AdaptiveCircuit.unitary []
  | 1 =>
      AdaptiveCircuit.unitary
        (ctrlFlipPrefix W.ctrl W.target d W.ctrl_ne_target 1 le_rfl ++
          W.bit0StepGates d (by omega) carryOut hco_c0 hco_ci (hco_tgt ⟨0, by omega⟩)
            hco_ctrl gateCtrl)
  | n' + 2 =>
      let kLast : Fin (n' + 2) := ⟨n' + 1, by omega⟩
      let prev := W.activeClean (n' + 1)
      have hprev_co : prev ≠ carryOut := by
        unfold prev activeClean; split_ifs <;> assumption
      AdaptiveCircuit.seq
        (W.streamingPrefix d none gateCtrl n' (by omega) (fun h => nomatch h))
        (stepBitVent W.ctrl (d kLast) prev (W.target kLast) carryOut
          (W.activeClean_ne_target (n' + 1) kLast) hprev_co (hco_tgt kLast)
          (W.ctrl_ne_activeClean (n' + 1)) hco_ctrl none)

/-- Exact branch-independent Toffoli count of `streamingAdderWithCarryOut`:
`n` when `gateCtrl = none` (and `n + 2` for `n ≥ 1` when `gateCtrl.isSome`). -/
theorem toffoliCountAlong_streamingAdderWithCarryOut {N n : ℕ} (W : StreamingWires N n)
    (d : Fin n → Bool) (carryOut : Fin N) (hco_c0 : W.clean0 ≠ carryOut)
    (hco_c1 : W.clean1 ≠ carryOut) (hco_ci : W.carryIn ≠ carryOut)
    (hco_tgt : ∀ i, W.target i ≠ carryOut) (hco_ctrl : ∀ c, W.ctrl = some c → c ≠ carryOut)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (out : Fin (n - 1) → Bool) :
    (W.streamingAdderWithCarryOut d carryOut hco_c0 hco_c1 hco_ci hco_tgt hco_ctrl gateCtrl
      ).toffoliCountAlong out =
      if n = 0 then 0 else n + if gateCtrl.isSome then 2 else 0 := by
  match n with
  | 0 => simp [streamingAdderWithCarryOut]
  | 1 =>
    simp only [streamingAdderWithCarryOut, AdaptiveCircuit.toffoliCountAlong_unitary,
      gateListToffoliCount_append, gateListToffoliCount_ctrlFlipPrefix,
      gateListToffoliCount_bit0StepGates, zero_add]
    split_ifs <;> omega
  | n' + 2 =>
    simp only [streamingAdderWithCarryOut, AdaptiveCircuit.toffoliCountAlong_seq,
      toffoliCountAlong_streamingPrefix, toffoliCountAlong_stepBitVent]
    split_ifs <;> omega

/-- Classical final state of `streamingAdderWithCarryOut` (for `n ≥ 1`): updates `target` to
`addBits`, writes carry-out `c_n` to `carryOut`, and leaves `clean0`, `clean1`, `carryIn`, `ctrl`,
and all spectator qubits unchanged. -/
noncomputable def streamingAdderWithCarryOutMap {N n : ℕ} (W : StreamingWires N n)
    (d : Fin n → Bool) (carryOut : Fin N) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (x : Fin N → Bool) : Fin N → Bool :=
  let xb : Fin n → Bool := fun i => x (W.target i)
  let db : Fin n → Bool := effOffset (ctrlBit W.ctrl x) d
  let c0 : Bool := W.effCarryIn gateCtrl x
  fun q =>
    if q = carryOut then
      if n = 0 then x q else carryBit (padBits xb) (padBits db) c0 n
    else if hqt : ∃ i : Fin n, W.target i = q then
      addBits xb db c0 hqt.choose
    else x q

theorem streamingAdderWithCarryOutMap_carryOut {N n : ℕ} (W : StreamingWires N n)
    (d : Fin n → Bool) (carryOut : Fin N) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (x : Fin N → Bool) (hn : n ≠ 0) :
    W.streamingAdderWithCarryOutMap d carryOut gateCtrl x carryOut =
      carryBit (padBits (fun i => x (W.target i))) (padBits (effOffset (ctrlBit W.ctrl x) d))
        (W.effCarryIn gateCtrl x) n := by
  simp only [streamingAdderWithCarryOutMap, ↓reduceIte, hn]

theorem streamingAdderWithCarryOutMap_target {N n : ℕ} (W : StreamingWires N n)
    (d : Fin n → Bool) (carryOut : Fin N) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (x : Fin N → Bool) (i : Fin n) (hnc : W.target i ≠ carryOut) :
    W.streamingAdderWithCarryOutMap d carryOut gateCtrl x (W.target i) =
      addBits (fun j => x (W.target j)) (effOffset (ctrlBit W.ctrl x) d)
        (W.effCarryIn gateCtrl x) i := by
  have hex : ∃ j : Fin n, W.target j = W.target i := ⟨i, rfl⟩
  have hch : hex.choose = i := W.target_inj hex.choose_spec
  simp only [streamingAdderWithCarryOutMap, hnc, ↓reduceIte, hex, ↓reduceDIte, hch]

theorem streamingAdderWithCarryOutMap_other {N n : ℕ} (W : StreamingWires N n)
    (d : Fin n → Bool) (carryOut : Fin N) (gateCtrl : Option { c : Fin N // W.ctrl = some c })
    (x : Fin N → Bool) (q : Fin N) (hnc : q ≠ carryOut) (hnt : ∀ i : Fin n, W.target i ≠ q) :
    W.streamingAdderWithCarryOutMap d carryOut gateCtrl x q = x q := by
  have hno : ¬∃ i : Fin n, W.target i = q := fun ⟨i, hi⟩ => hnt i hi
  simp only [streamingAdderWithCarryOutMap, hnc, ↓reduceIte, hno, ↓reduceDIte]

/-- **Exact Kraus-branch correctness of `streamingAdderWithCarryOut`** (Step 1 of Section 2.4,
`main.tex`, lines 335–338). -/
theorem evalBranch_streamingAdderWithCarryOut_ket {N n : ℕ} (W : StreamingWires N n)
    (d : Fin n → Bool) (carryOut : Fin N) (hco_c0 : W.clean0 ≠ carryOut)
    (hco_c1 : W.clean1 ≠ carryOut) (hco_ci : W.carryIn ≠ carryOut)
    (hco_tgt : ∀ i, W.target i ≠ carryOut) (hco_ctrl : ∀ c, W.ctrl = some c → c ≠ carryOut)
    (gateCtrl : Option { c : Fin N // W.ctrl = some c }) (out : Fin (n - 1) → Bool)
    (x : Fin N → Bool) (hc0 : x W.clean0 = false) (hc1 : x W.clean1 = false)
    (hco0 : x carryOut = false) :
    (W.streamingAdderWithCarryOut d carryOut hco_c0 hco_c1 hco_ci hco_tgt hco_ctrl gateCtrl
      ).evalBranch out (ket x) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - 1) *
        ∏ j : Fin (n - 1), phaseSign (out j)
          (carryBit (padBits (fun i => x (W.target i)))
            (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1))) •
      ket (W.streamingAdderWithCarryOutMap d carryOut gateCtrl x) := by
  match n with
  | 0 =>
    have hprod : (∏ j : Fin (0 - 1), phaseSign (out j)
        (carryBit (padBits (fun i => x (W.target i)))
          (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1))) = 1 :=
      Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)
    simp only [streamingAdderWithCarryOut, AdaptiveCircuit.evalBranch_unitary, evalGates_nil, hprod,
      Nat.zero_sub, pow_zero, mul_one, one_smul]
    congr 1; funext q
    rw [streamingAdderWithCarryOutMap]
    by_cases hqco : q = carryOut
    · simp [hqco]
    · have hno : ¬∃ i : Fin 0, W.target i = q := fun ⟨i, _⟩ => i.elim0
      simp only [hqco, ↓reduceIte, hno, ↓reduceDIte]
  | 1 =>
    have hprod : (∏ j : Fin (1 - 1), phaseSign (out j)
        (carryBit (padBits (fun i => x (W.target i)))
          (padBits (effOffset (ctrlBit W.ctrl x) d)) (W.effCarryIn gateCtrl x) (j.val + 1))) = 1 :=
      Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)
    simp only [streamingAdderWithCarryOut, AdaptiveCircuit.evalBranch_unitary, hprod, Nat.sub_self,
      pow_zero, mul_one, one_smul]
    let i0 : Fin 1 := ⟨0, by omega⟩
    rw [W.evalGates_flipAndBit0_ket d (by omega) carryOut hco_c0 hco_ci (hco_tgt i0) hco_ctrl
        gateCtrl x hc0]
    congr 1
    funext q
    by_cases hqco : q = carryOut
    · subst q
      simp only [Function.update_self,
        W.streamingAdderWithCarryOutMap_carryOut _ _ _ _ Nat.one_ne_zero,
        W.flipTargetState_of_not_target d x carryOut hco_tgt, hco0, Bool.false_xor]
    · by_cases hqt0 : q = W.target i0
      · subst hqt0
        simp only [Function.update_of_ne hqco, Function.update_self,
          W.streamingAdderWithCarryOutMap_target _ _ _ _ _ (hco_tgt i0), i0]
      · have hno : ∀ i : Fin 1, W.target i ≠ q := fun i hi =>
          hqt0 (hi.symm.trans (congrArg W.target (Subsingleton.elim i i0)))
        rw [Function.update_of_ne hqco, Function.update_of_ne hqt0,
          W.streamingAdderWithCarryOutMap_other d carryOut gateCtrl x q hqco hno]
        exact W.flipTargetState_of_not_target d x q hno
  | n' + 2 =>
    let xb : Fin (n' + 2) → Bool := fun i => x (W.target i)
    let db : Fin (n' + 2) → Bool := effOffset (ctrlBit W.ctrl x) d
    let c0 : Bool := W.effCarryIn gateCtrl x
    let kLast : Fin (n' + 2) := ⟨n' + 1, by omega⟩
    have hprev_co : W.activeClean (n' + 1) ≠ carryOut := by
      unfold activeClean; split_ifs <;> assumption
    have hidle_co : W.idleClean (n' + 1) ≠ carryOut := by
      unfold idleClean; split_ifs <;> assumption
    simp only [streamingAdderWithCarryOut, AdaptiveCircuit.evalBranch_seq]
    rw [evalBranch_streamingPrefix_ket W d none gateCtrl n' (by omega) (fun h => nomatch h)
        _ x hc0 hc1, map_smul]
    set xP := W.prefixState d none gateCtrl n' x
    have hxP_prev : xP (W.activeClean (n' + 1)) = carryBit (padBits xb) (padBits db) c0 (n' + 1) :=
      by simp [xP, prefixState, xb, db, c0]
    have hxP_idle : xP (W.idleClean (n' + 1)) = false := by
      simp [xP, prefixState, (W.activeClean_ne_idleClean (n' + 1)).symm]
    have hxP_co : xP carryOut = false := by
      have hno : ¬∃ i : Fin (n' + 2), W.target i = carryOut := fun ⟨i, hi⟩ => hco_tgt i hi
      simp only [xP, prefixState, hprev_co.symm, hidle_co.symm, hno, ↓reduceIte, ↓reduceDIte, hco0]
    have hxP_ctrl : ctrlBit W.ctrl xP = ctrlBit W.ctrl x :=
      W.ctrlBit_prefixState d none gateCtrl n' x
    have hxP_kLast :
        xP (W.target kLast) = (x (W.target kLast) ^^ (ctrlBit W.ctrl x && d kLast)) :=
      W.prefixState_target_gt d none gateCtrl n' x kLast (by simp [kLast])
    rw [evalBranch_stepBitVent_ket W.ctrl (d kLast) (W.activeClean (n' + 1)) (W.target kLast)
        carryOut (W.activeClean_ne_target (n' + 1) kLast) hprev_co (hco_tgt kLast)
        (W.ctrl_ne_activeClean (n' + 1)) (fun c hc => W.ctrl_ne_target c hc kLast)
        hco_ctrl none (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h),
      smul_smul, hxP_prev]
    congr 1
    · change _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n' + 1) *
        ∏ j : Fin (n' + 1), phaseSign (out j) (carryBit (padBits xb) (padBits db) c0 (j.val + 1))
      rw [Fin.prod_univ_castSucc, pow_succ]
      have hcast (j : Fin n') : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl
      have hlast : Fin.natAdd n' (0 : Fin 1) = Fin.last n' := Fin.ext (by simp)
      simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last, hcast, hlast]
      ring
    · congr 1
      funext q
      by_cases hqp : q = W.activeClean (n' + 1)
      · subst hqp
        have hxact : x (W.activeClean (n' + 1)) = false := by
          unfold activeClean; split_ifs <;> assumption
        simp only [↓reduceIte,
          W.streamingAdderWithCarryOutMap_other d carryOut gateCtrl x _ hprev_co
            (fun i => (W.activeClean_ne_target (n' + 1) i).symm), hxact]
      · by_cases hqk : q = W.target kLast
        · subst hqk
          simp only [hqp, ↓reduceIte,
            W.streamingAdderWithCarryOutMap_target d carryOut gateCtrl x kLast (hco_tgt kLast),
            hxP_kLast, addBits_apply, effOffset_apply, xb, db, c0, kLast]
        · by_cases hqco : q = carryOut
          · subst q
            simp only [hqp, hqk, ↓reduceIte,
              W.streamingAdderWithCarryOutMap_carryOut d carryOut gateCtrl x (by omega),
              hxP_co, hxP_ctrl, hxP_kLast, Bool.false_xor, carryBit_succ,
              padBits_of_lt _ kLast.isLt, effOffset_apply, maj_eq_pivot, xb, db, c0, kLast]
          · simp only [hqp, hqk, hqco, ↓reduceIte, Option.elim]
            by_cases hqt : ∃ i : Fin (n' + 2), W.target i = q
            · obtain ⟨i, rfl⟩ := hqt
              have hle : i.val ≤ n' := by
                have hlt := i.isLt
                have hne : i.val ≠ n' + 1 := fun h => hqk (congrArg W.target (Fin.ext h))
                omega
              have hex : ∃ j : Fin (n' + 2), W.target j = W.target i := ⟨i, rfl⟩
              have hch : hex.choose = i := W.target_inj hex.choose_spec
              simp only [W.streamingAdderWithCarryOutMap_target d carryOut gateCtrl x i (hco_tgt i),
                xP, prefixState, hqp, (W.idleClean_ne_target (n' + 1) i).symm, hex, ↓reduceIte,
                ↓reduceDIte, hch, hle]
            · rw [W.streamingAdderWithCarryOutMap_other d carryOut gateCtrl x q hqco
                (fun i hi => hqt ⟨i, hi⟩)]
              by_cases hqidle : q = W.idleClean (n' + 1)
              · subst hqidle
                have hxid : x (W.idleClean (n' + 1)) = false := by
                  unfold idleClean; split_ifs <;> assumption
                rw [hxP_idle, hxid]
              · simp only [xP, prefixState, hqp, hqidle, hqt, ↓reduceIte, ↓reduceDIte]

end StreamingWires

end Papers.arxiv_2507_23079
