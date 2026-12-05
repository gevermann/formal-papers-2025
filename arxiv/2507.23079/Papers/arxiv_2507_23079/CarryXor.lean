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

public import Papers.arxiv_2507_23079.AdaptiveCircuit
public import Papers.arxiv_2507_23079.BitArithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Carry-XOR Circuit and Phasing by Carries

This module formalizes Section 2.3 (Figure 3, `fig:carry-xor`, and the carry-phasing kickback
constructions) of Craig Gidney, *"A Classical-Quantum Adder with Constant Workspace and Linear
Gates"* (`arXiv:2507.23079`, `main.tex`, lines 255–283).

Given `m` dirty ancilla qubits `dirty`, `m` target qubits `target`, a carry-in qubit `carryIn`,
classical offset bits `d : Fin m → Bool`, and an optional control qubit `ctrl : Option (Fin N)`:
* `carryXorGates` constructs the purely unitary Häner et al. / Gidney carry-XOR circuit with
  exact Toffoli count `2 * m - 1` (for `m ≥ 1`, and `0` for `m = 0`), independent of whether
  `ctrl` is present.
* It maps `|g⟩|c₀⟩|x⟩ ↦ |g ⊕ (c₁, …, c_m)⟩|c₀⟩|x⟩`, where `c_{k+1} = carry(x, ctrl · d, c₀)_{k+1}`
  for all `k : Fin m` (i.e., `dirty ↦ dirty ⊕ ⌊carry(target, ctrl · d, carry_in) / 2⌋`).
* Interleaving classically controlled `Z` gates on `dirty` with `carryXorGates` applies the
  phase `∏_k (-1)^(mask_k · c_{k+1})` while restoring `dirty` to its original state.
* `carryXorGatedGates` additionally handles gating `carryIn` by `ctrl` using one temporary clean
  ancilla (`+2` Toffolis, still `2 * m + 1` for `m ≥ 1`).

## Main definitions

* `Papers.arxiv_2507_23079.CarryXorWires`: pairwise-disjoint wire layout for carry-XOR.
* `Papers.arxiv_2507_23079.ctrlBit`, `Papers.arxiv_2507_23079.ctrlFlipGate`: uniform
  classical (`X^d`) and quantum-controlled (`CNOT^d`) bit-flip primitive.
* `Papers.arxiv_2507_23079.phaseZMask`, `Papers.arxiv_2507_23079.flipAllGates`:
  classically controlled `Z` mask and bitwise-complement gate blocks.
* `Papers.arxiv_2507_23079.CarryXorWires.carryXorGates`: unitary carry-XOR circuit
  (`fig:carry-xor`).
* `Papers.arxiv_2507_23079.CarryXorWires.carryXorGatedGates`: carry-XOR with `carryIn` gated
  by `ctrl`.

## Main results

* `Papers.arxiv_2507_23079.CarryXorWires.gateListToffoliCount_carryXorGates`: exact Toffoli
  count `2 * m - 1` (for `m ≥ 1`, `0` for `m = 0`), invariant under adding a control qubit.
* `Papers.arxiv_2507_23079.CarryXorWires.evalGates_carryXorGates_ket`: exact
  computational-basis action of `carryXorGates`.
* `Papers.arxiv_2507_23079.CarryXorWires.evalGates_singleCarryPhaseFixGates_ket`,
  `Papers.arxiv_2507_23079.CarryXorWires.evalGates_doubleCarryPhaseFixGates_ket`: phase-kickback
  theorems for single (merged) and double carry-XOR carry-phasing.
-/

public section

namespace Papers.arxiv_2507_23079

open Cslib.Quantum Finset

/-! ### Uniform controlled/uncontrolled bit-flip, `Z`-mask, and complement primitives -/

/-- Effective control value on basis string `x`: `true` when `ctrl = none`, or `x c` when
`ctrl = some c`. -/
def ctrlBit {N : ℕ} (ctrl : Option (Fin N)) (x : Fin N → Bool) : Bool :=
  match ctrl with
  | none => true
  | some c => x c

@[simp]
theorem ctrlBit_none {N : ℕ} (x : Fin N → Bool) : ctrlBit none x = true := by
  rfl

@[simp]
theorem ctrlBit_some {N : ℕ} (c : Fin N) (x : Fin N → Bool) : ctrlBit (some c) x = x c := by
  rfl

theorem ctrlBit_update_of_ne {N : ℕ} (ctrl : Option (Fin N)) (x : Fin N → Bool)
    (w : Fin N) (v : Bool) (h : ∀ c, ctrl = some c → c ≠ w) :
    ctrlBit ctrl (Function.update x w v) = ctrlBit ctrl x := by
  cases ctrl with
  | none => rfl
  | some c =>
    simp [ctrlBit, h c rfl]

/-- Effective offset bit vector scaled by control bit `b`: `fun i => b && d i`. -/
def effOffset {m : ℕ} (b : Bool) (d : Fin m → Bool) : Fin m → Bool :=
  fun i => b && d i

@[simp]
theorem effOffset_apply {m : ℕ} (b : Bool) (d : Fin m → Bool) (i : Fin m) :
    effOffset b d i = (b && d i) := by
  rfl

/-- Conditional bit flip on wire `w`: empty if `b = false`, `X(w)` if `b = true` and
`ctrl = none`, or `CNOT(c → w)` if `b = true` and `ctrl = some c`. Uses `0` Toffoli gates. -/
def ctrlFlipGate {N : ℕ} (ctrl : Option (Fin N)) (b : Bool) (w : Fin N)
    (h : ∀ c, ctrl = some c → c ≠ w) : List (BasicGate N) :=
  if b then
    match ctrl, h with
    | none, _ => [BasicGate.pauliX w]
    | some c, hc => [BasicGate.cnot c w (hc c rfl)]
  else []

@[simp]
theorem gateListToffoliCount_ctrlFlipGate {N : ℕ} (ctrl : Option (Fin N)) (b : Bool) (w : Fin N)
    (h : ∀ c, ctrl = some c → c ≠ w) :
    gateListToffoliCount (ctrlFlipGate ctrl b w h) = 0 := by
  cases b <;> cases ctrl <;> simp [ctrlFlipGate]

/-- Action of `ctrlFlipGate` on a computational basis state `|x⟩`. -/
theorem evalGates_ctrlFlipGate_ket {N : ℕ} (ctrl : Option (Fin N)) (b : Bool) (w : Fin N)
    (h : ∀ c, ctrl = some c → c ≠ w) (x : Fin N → Bool) :
    evalGates (ctrlFlipGate ctrl b w h) (ket x) =
      ket (Function.update x w (x w ^^ (ctrlBit ctrl x && b))) := by
  cases b
  · simp only [ctrlFlipGate, Bool.false_eq_true, ↓reduceIte, evalGates_nil, Bool.and_false,
      Bool.xor_false, Function.update_eq_self]
  · cases ctrl with
    | none =>
      simp only [ctrlFlipGate, ↓reduceIte, evalGates_cons, evalGates_nil,
        BasicGate.eval_pauliX_ket, ctrlBit_none, Bool.and_true, Bool.xor_true]
    | some c =>
      simp only [ctrlFlipGate, ↓reduceIte, evalGates_cons, evalGates_nil,
        BasicGate.eval_cnot_ket, ctrlBit_some, Bool.and_true]

/-- Prefix loop applying `ctrlFlipGate` to `wires 0, …, wires (r - 1)` with classical bits `d`. -/
def ctrlFlipPrefix {N m : ℕ} (ctrl : Option (Fin N)) (wires : Fin m → Fin N)
    (d : Fin m → Bool) (h : ∀ c, ctrl = some c → ∀ i, c ≠ wires i) :
    (r : ℕ) → r ≤ m → List (BasicGate N)
  | 0, _ => []
  | r + 1, hr =>
      ctrlFlipPrefix ctrl wires d h r (Nat.le_of_succ_le hr) ++
        ctrlFlipGate ctrl (d ⟨r, hr⟩) (wires ⟨r, hr⟩) (fun c hc => h c hc ⟨r, hr⟩)

@[simp]
theorem gateListToffoliCount_ctrlFlipPrefix {N m : ℕ} (ctrl : Option (Fin N))
    (wires : Fin m → Fin N) (d : Fin m → Bool) (h : ∀ c, ctrl = some c → ∀ i, c ≠ wires i)
    (r : ℕ) (hr : r ≤ m) :
    gateListToffoliCount (ctrlFlipPrefix ctrl wires d h r hr) = 0 := by
  induction r with
  | zero => simp [ctrlFlipPrefix]
  | succ r ih =>
    simp [ctrlFlipPrefix, ih]

theorem evalGates_ctrlFlipPrefix_ket {N m : ℕ} (ctrl : Option (Fin N))
    (wires : Fin m → Fin N) (hinj : Function.Injective wires) (d : Fin m → Bool)
    (h : ∀ c, ctrl = some c → ∀ i, c ≠ wires i) (r : ℕ) (hr : r ≤ m) (x : Fin N → Bool) :
    evalGates (ctrlFlipPrefix ctrl wires d h r hr) (ket x) =
      ket (fun q =>
        if hq : ∃ i : Fin m, i.val < r ∧ wires i = q then
          x q ^^ (ctrlBit ctrl x && d hq.choose)
        else x q) := by
  induction r with
  | zero =>
    simp only [ctrlFlipPrefix, evalGates_nil]
    congr 1
    funext q
    have hno : ¬∃ i : Fin m, i.val < 0 ∧ wires i = q := by rintro ⟨i, hi, _⟩; omega
    simp only [hno, ↓reduceDIte]
  | succ r ih =>
    rw [ctrlFlipPrefix, evalGates_append, ih (Nat.le_of_succ_le hr), evalGates_ctrlFlipGate_ket]
    congr 1
    funext q
    have hctrl : ctrlBit ctrl (fun q =>
        if hq : ∃ i : Fin m, i.val < r ∧ wires i = q then
          x q ^^ (ctrlBit ctrl x && d hq.choose)
        else x q) = ctrlBit ctrl x := by
      cases ctrl with
      | none => rfl
      | some c =>
        simp only [ctrlBit_some]
        have hno : ¬∃ i : Fin m, i.val < r ∧ wires i = c := by
          rintro ⟨i, _, hi⟩
          exact h c rfl i hi.symm
        simp only [hno, ↓reduceDIte]
    rw [hctrl]
    by_cases hqr : q = wires ⟨r, hr⟩
    · subst hqr
      rw [Function.update_self]
      have hno : ¬∃ i : Fin m, i.val < r ∧ wires i = wires ⟨r, hr⟩ := by
        rintro ⟨i, hi, heq⟩
        have := hinj heq
        have : i.val = r := congrArg Fin.val this
        omega
      have hex : ∃ i : Fin m, i.val < r + 1 ∧ wires i = wires ⟨r, hr⟩ :=
        ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
      simp only [hno, hex, ↓reduceDIte]
      have hch : hex.choose = ⟨r, hr⟩ := hinj hex.choose_spec.2
      rw [hch]
    · rw [Function.update_of_ne hqr]
      by_cases hexr : ∃ i : Fin m, i.val < r ∧ wires i = q
      · have hex' : ∃ i : Fin m, i.val < r + 1 ∧ wires i = q := by
          obtain ⟨i, hi, heq⟩ := hexr
          exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
        simp only [hexr, hex', ↓reduceDIte]
        have hch : hexr.choose = hex'.choose :=
          hinj (hexr.choose_spec.2.trans hex'.choose_spec.2.symm)
        rw [hch]
      · have hno' : ¬∃ i : Fin m, i.val < r + 1 ∧ wires i = q := by
          rintro ⟨i, hi, heq⟩
          by_cases hir : i.val = r
          · apply hqr
            rw [← heq]
            exact congrArg wires (Fin.ext hir)
          · exact hexr ⟨i, by omega, heq⟩
        simp only [hexr, hno', ↓reduceDIte]

/-- Bitwise complement gate list applying `X` to every wire `wires 0, …, wires (m - 1)`. -/
def flipAllGates {N m : ℕ} (wires : Fin m → Fin N) : List (BasicGate N) :=
  ctrlFlipPrefix none wires (fun _ => true) (fun _ hc _ => nomatch hc) m le_rfl

@[simp]
theorem gateListToffoliCount_flipAllGates {N m : ℕ} (wires : Fin m → Fin N) :
    gateListToffoliCount (flipAllGates wires) = 0 :=
  gateListToffoliCount_ctrlFlipPrefix _ _ _ _ _ _

/-- Action of `flipAllGates` on `|x⟩`: flips every wire in the range of `wires` and leaves all
other wires unchanged. -/
theorem evalGates_flipAllGates_ket {N m : ℕ} (wires : Fin m → Fin N)
    (hinj : Function.Injective wires) (x : Fin N → Bool) :
    evalGates (flipAllGates wires) (ket x) =
      ket (fun q => if ∃ i : Fin m, wires i = q then !(x q) else x q) := by
  rw [flipAllGates, evalGates_ctrlFlipPrefix_ket _ _ hinj]
  congr 1
  funext q
  by_cases h : ∃ i : Fin m, wires i = q
  · simp [h]
  · simp [h]

/-- Phase factor `(-1)^(a ∧ b)` as a complex number. -/
def phaseSign (a b : Bool) : ℂ :=
  if a && b then (-1 : ℂ) else 1

/-- Explicit conditional formula for `phaseSign`. -/
theorem phaseSign_eq (a b : Bool) : phaseSign a b = if a && b then (-1 : ℂ) else 1 := by
  rfl

@[simp]
theorem phaseSign_mul_self (a b : Bool) : phaseSign a b * phaseSign a b = 1 := by
  cases a <;> cases b <;> simp [phaseSign]

theorem phaseSign_xor_right (a b c : Bool) :
    phaseSign a (b ^^ c) = phaseSign a b * phaseSign a c := by
  cases a <;> cases b <;> cases c <;> simp [phaseSign]

theorem phaseSign_false_left (b : Bool) : phaseSign false b = 1 := by
  simp [phaseSign]

theorem phaseSign_false_right (a : Bool) : phaseSign a false = 1 := by
  simp [phaseSign]

/-- Prefix loop of classically controlled Pauli-`Z` gates on `wires 0, …, wires (r - 1)`. -/
def phaseZPrefix {N m : ℕ} (wires : Fin m → Fin N) (mask : Fin m → Bool) :
    (r : ℕ) → r ≤ m → List (BasicGate N)
  | 0, _ => []
  | r + 1, hr =>
      phaseZPrefix wires mask r (Nat.le_of_succ_le hr) ++
        if mask ⟨r, hr⟩ then [BasicGate.pauliZ (wires ⟨r, hr⟩)] else []

@[simp]
theorem gateListToffoliCount_phaseZPrefix {N m : ℕ} (wires : Fin m → Fin N)
    (mask : Fin m → Bool) (r : ℕ) (hr : r ≤ m) :
    gateListToffoliCount (phaseZPrefix wires mask r hr) = 0 := by
  induction r with
  | zero => simp [phaseZPrefix]
  | succ r ih =>
    rw [phaseZPrefix, gateListToffoliCount_append, ih]
    cases mask ⟨r, hr⟩ <;> simp

/-- Classically controlled Pauli-`Z` mask applying `Z` to `wires j` whenever `mask j = true`. -/
def phaseZMask {N m : ℕ} (wires : Fin m → Fin N) (mask : Fin m → Bool) : List (BasicGate N) :=
  phaseZPrefix wires mask m le_rfl

@[simp]
theorem gateListToffoliCount_phaseZMask {N m : ℕ} (wires : Fin m → Fin N)
    (mask : Fin m → Bool) :
    gateListToffoliCount (phaseZMask wires mask) = 0 :=
  gateListToffoliCount_phaseZPrefix wires mask m le_rfl

private theorem evalGates_phaseZPrefix_ket {N m : ℕ} (wires : Fin m → Fin N)
    (mask : Fin m → Bool) (r : ℕ) (hr : r ≤ m) (x : Fin N → Bool) :
    evalGates (phaseZPrefix wires mask r hr) (ket x) =
      (∏ j : Fin r, phaseSign (mask ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
        (x (wires ⟨j.val, lt_of_lt_of_le j.isLt hr⟩))) • ket x := by
  induction r with
  | zero =>
    simp [phaseZPrefix]
  | succ r ih =>
    rw [phaseZPrefix, evalGates_append, ih (Nat.le_of_succ_le hr), map_smul, Fin.prod_univ_castSucc]
    cases hm : mask ⟨r, hr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, evalGates_nil, Fin.val_last, hm,
        phaseSign_false_left, mul_one]
      rfl
    · simp only [↓reduceIte, evalGates_cons, evalGates_nil, BasicGate.eval_pauliZ_ket,
        smul_smul, Fin.val_last, hm]
      congr 1

/-- Action of `phaseZMask` on `|x⟩`: applies exact phase `∏ j, (-1)^(mask j ∧ x (wires j))`. -/
theorem evalGates_phaseZMask_ket {N m : ℕ} (wires : Fin m → Fin N)
    (mask : Fin m → Bool) (x : Fin N → Bool) :
    evalGates (phaseZMask wires mask) (ket x) =
      (∏ j : Fin m, phaseSign (mask j) (x (wires j))) • ket x :=
  evalGates_phaseZPrefix_ket wires mask m le_rfl x

/-! ### Reusable conjugated-Toffoli building blocks -/

/-- One-control-inverted Toffoli block: flips `t` by `x c₁ ∧ (x c₂ ⊕ ctrl · b)` while restoring
`c₂`. -/
def oneInvToffoli {N : ℕ} (ctrl : Option (Fin N)) (b : Bool) (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (hc₂ : ∀ c, ctrl = some c → c ≠ c₂) : List (BasicGate N) :=
  ctrlFlipGate ctrl b c₂ hc₂ ++ [BasicGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t] ++
    ctrlFlipGate ctrl b c₂ hc₂

@[simp]
theorem gateListToffoliCount_oneInvToffoli {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (hc₂ : ∀ c, ctrl = some c → c ≠ c₂) :
    gateListToffoliCount (oneInvToffoli ctrl b c₁ c₂ t h₁₂ h₁t h₂t hc₂) = 1 := by
  simp [oneInvToffoli]

theorem evalGates_oneInvToffoli_ket {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (hc₂ : ∀ c, ctrl = some c → c ≠ c₂) (hct : ∀ c, ctrl = some c → c ≠ t)
    (x : Fin N → Bool) :
    evalGates (oneInvToffoli ctrl b c₁ c₂ t h₁₂ h₁t h₂t hc₂) (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && (x c₂ ^^ (ctrlBit ctrl x && b))))) := by
  rw [oneInvToffoli, evalGates_append, evalGates_append, evalGates_ctrlFlipGate_ket,
    evalGates_cons, evalGates_nil, BasicGate.eval_toffoli_ket, evalGates_ctrlFlipGate_ket]
  congr 1
  set x1 := Function.update x c₂ (x c₂ ^^ (ctrlBit ctrl x && b))
  set x2 := Function.update x1 t (x1 t ^^ (x1 c₁ && x1 c₂))
  have hctrl2 : ctrlBit ctrl x2 = ctrlBit ctrl x := by
    rw [ctrlBit_update_of_ne _ _ _ _ hct, ctrlBit_update_of_ne _ _ _ _ hc₂]
  rw [hctrl2]
  funext q
  by_cases hqc2 : q = c₂
  · subst hqc2
    simp [x2, x1, h₂t]
  · by_cases hqt : q = t
    · subst hqt
      simp [x2, x1, hqc2, h₁₂]
    · simp [x2, x1, hqc2, hqt]

/-- Two-control-inverted Toffoli block: flips `t` by `(x c₁ ⊕ ctrl · b) ∧ (x c₂ ⊕ ctrl · b)` while
restoring both `c₁` and `c₂`. -/
def twoInvToffoli {N : ℕ} (ctrl : Option (Fin N)) (b : Bool) (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (hc₁ : ∀ c, ctrl = some c → c ≠ c₁) (hc₂ : ∀ c, ctrl = some c → c ≠ c₂) : List (BasicGate N) :=
  ctrlFlipGate ctrl b c₁ hc₁ ++ ctrlFlipGate ctrl b c₂ hc₂ ++
    [BasicGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t] ++
    ctrlFlipGate ctrl b c₁ hc₁ ++ ctrlFlipGate ctrl b c₂ hc₂

@[simp]
theorem gateListToffoliCount_twoInvToffoli {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (hc₁ : ∀ c, ctrl = some c → c ≠ c₁) (hc₂ : ∀ c, ctrl = some c → c ≠ c₂) :
    gateListToffoliCount (twoInvToffoli ctrl b c₁ c₂ t h₁₂ h₁t h₂t hc₁ hc₂) = 1 := by
  simp [twoInvToffoli]

theorem evalGates_twoInvToffoli_ket {N : ℕ} (ctrl : Option (Fin N)) (b : Bool)
    (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (hc₁ : ∀ c, ctrl = some c → c ≠ c₁) (hc₂ : ∀ c, ctrl = some c → c ≠ c₂)
    (hct : ∀ c, ctrl = some c → c ≠ t) (x : Fin N → Bool) :
    evalGates (twoInvToffoli ctrl b c₁ c₂ t h₁₂ h₁t h₂t hc₁ hc₂) (ket x) =
      ket (Function.update x t
        (x t ^^ ((x c₁ ^^ (ctrlBit ctrl x && b)) && (x c₂ ^^ (ctrlBit ctrl x && b))))) := by
  rw [twoInvToffoli, evalGates_append, evalGates_append, evalGates_append, evalGates_append,
    evalGates_ctrlFlipGate_ket]
  set x1 := Function.update x c₁ (x c₁ ^^ (ctrlBit ctrl x && b))
  have hctrl1 : ctrlBit ctrl x1 = ctrlBit ctrl x := ctrlBit_update_of_ne _ _ _ _ hc₁
  rw [evalGates_ctrlFlipGate_ket, hctrl1]
  set x2 := Function.update x1 c₂ (x1 c₂ ^^ (ctrlBit ctrl x && b))
  have hctrl2 : ctrlBit ctrl x2 = ctrlBit ctrl x := by
    rw [ctrlBit_update_of_ne _ _ _ _ hc₂, hctrl1]
  rw [evalGates_cons, evalGates_nil, BasicGate.eval_toffoli_ket]
  set x3 := Function.update x2 t (x2 t ^^ (x2 c₁ && x2 c₂))
  have hctrl3 : ctrlBit ctrl x3 = ctrlBit ctrl x := by
    rw [ctrlBit_update_of_ne _ _ _ _ hct, hctrl2]
  rw [evalGates_ctrlFlipGate_ket, hctrl3]
  set x4 := Function.update x3 c₁ (x3 c₁ ^^ (ctrlBit ctrl x && b))
  have hctrl4 : ctrlBit ctrl x4 = ctrlBit ctrl x := by
    rw [ctrlBit_update_of_ne _ _ _ _ hc₁, hctrl3]
  rw [evalGates_ctrlFlipGate_ket, hctrl4]
  congr 1
  funext q
  by_cases hqc2 : q = c₂
  · subst hqc2
    simp [x4, x3, x2, x1, h₁₂.symm, h₂t]
  · by_cases hqc1 : q = c₁
    · subst hqc1
      simp [x4, x3, x2, x1, hqc2, h₁t]
    · by_cases hqt : q = t
      · subst hqt
        simp [x4, x3, x2, x1, hqc2, hqc1, h₁₂, h₁₂.symm]
      · simp [x4, x3, x2, x1, hqc2, hqc1, hqt]

/-! ### Wire layout and Häner et al. / Gidney Carry-XOR circuit (`fig:carry-xor`) -/

/-- Pairwise-disjoint wire assignment for the `m`-bit carry-XOR circuit on an `N`-qubit register. -/
structure CarryXorWires (N m : ℕ) where
  /-- The `m` dirty ancilla qubits targeted by the carry-XOR. -/
  dirty : Fin m → Fin N
  /-- The `m` target register qubits whose bits determine the carries. -/
  target : Fin m → Fin N
  /-- The carry-in qubit. -/
  carryIn : Fin N
  /-- Optional control qubit (`none` for uncontrolled, `some c` for controlled). -/
  ctrl : Option (Fin N)
  /-- Dirty wires are pairwise distinct. -/
  dirty_inj : Function.Injective dirty
  /-- Target wires are pairwise distinct. -/
  target_inj : Function.Injective target
  /-- Dirty and target registers are disjoint. -/
  dirty_ne_target : ∀ i j, dirty i ≠ target j
  /-- `carryIn` is distinct from every dirty qubit. -/
  carryIn_ne_dirty : ∀ i, carryIn ≠ dirty i
  /-- `carryIn` is distinct from every target qubit. -/
  carryIn_ne_target : ∀ i, carryIn ≠ target i
  /-- Control qubit (if present) is distinct from every dirty qubit. -/
  ctrl_ne_dirty : ∀ c, ctrl = some c → ∀ i, c ≠ dirty i
  /-- Control qubit (if present) is distinct from every target qubit. -/
  ctrl_ne_target : ∀ c, ctrl = some c → ∀ i, c ≠ target i
  /-- Control qubit (if present) is distinct from `carryIn`. -/
  ctrl_ne_carryIn : ∀ c, ctrl = some c → c ≠ carryIn

namespace CarryXorWires

private theorem dirty_ne_of_val_ne {N m : ℕ} (W : CarryXorWires N m) {i j : Fin m}
    (h : i.val ≠ j.val) : W.dirty i ≠ W.dirty j :=
  fun heq => h (congrArg Fin.val (W.dirty_inj heq))

/-- Single top-down step at index `k = r + 1`:
`dirty[k] ^= dirty[k-1] ∧ (target[k] ⊕ ctrl · d[k])` (1 Toffoli). -/
def topDownStep {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r + 1 < m) : List (BasicGate N) :=
  let k : Fin m := ⟨r + 1, hr⟩
  let kp : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  oneInvToffoli W.ctrl (d k) (W.dirty kp) (W.target k) (W.dirty k)
    (W.dirty_ne_target kp k) (W.dirty_ne_of_val_ne (by simp [kp, k]))
    (W.dirty_ne_target k k).symm (fun c hc => W.ctrl_ne_target c hc k)

@[simp]
theorem gateListToffoliCount_topDownStep {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r + 1 < m) :
    gateListToffoliCount (W.topDownStep d r hr) = 1 :=
  gateListToffoliCount_oneInvToffoli _ _ _ _ _ _ _ _ _

theorem evalGates_topDownStep_ket {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r + 1 < m) (x : Fin N → Bool) :
    evalGates (W.topDownStep d r hr) (ket x) =
      ket (Function.update x (W.dirty ⟨r + 1, hr⟩)
        (x (W.dirty ⟨r + 1, hr⟩) ^^
          (x (W.dirty ⟨r, Nat.lt_of_succ_lt hr⟩) &&
            (x (W.target ⟨r + 1, hr⟩) ^^ (ctrlBit W.ctrl x && d ⟨r + 1, hr⟩))))) :=
  evalGates_oneInvToffoli_ket _ _ _ _ _ _ _ _ _ (fun c hc => W.ctrl_ne_dirty c hc ⟨r + 1, hr⟩) x

/-- Top-down sweep of carry-XOR for indices `r - 1` down to `1`. -/
def topDownSweep {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool) :
    (r : ℕ) → r ≤ m → List (BasicGate N)
  | 0, _ => []
  | 1, _ => []
  | r + 2, hr =>
      W.topDownStep d r hr ++ W.topDownSweep d (r + 1) (Nat.le_of_succ_le hr)

theorem gateListToffoliCount_topDownSweep {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r ≤ m) :
    gateListToffoliCount (W.topDownSweep d r hr) = r - 1 := by
  induction r with
  | zero => simp [topDownSweep]
  | succ r ih =>
    cases r with
    | zero => simp [topDownSweep]
    | succ r =>
      rw [topDownSweep, gateListToffoliCount_append, gateListToffoliCount_topDownStep,
        ih (Nat.le_of_succ_le hr)]
      omega

theorem evalGates_topDownSweep_ket {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r ≤ m) (x : Fin N → Bool) :
    evalGates (W.topDownSweep d r hr) (ket x) =
      ket (fun q =>
        if hq : ∃ j : Fin m, 1 ≤ j.val ∧ j.val < r ∧ W.dirty j = q then
          let j := hq.choose
          let jp : Fin m := ⟨j.val - 1, by have := hq.choose_spec.1; omega⟩
          x q ^^ (x (W.dirty jp) && (x (W.target j) ^^ (ctrlBit W.ctrl x && d j)))
        else x q) := by
  induction r generalizing x with
  | zero =>
    simp only [topDownSweep, evalGates_nil]
    congr 1
    funext q
    have hno : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < 0 ∧ W.dirty j = q := by
      rintro ⟨_, _, hlt, _⟩; omega
    simp only [hno, ↓reduceDIte]
  | succ r ih =>
    cases r with
    | zero =>
      simp only [topDownSweep, evalGates_nil]
      congr 1
      funext q
      have hno : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < 1 ∧ W.dirty j = q := by
        rintro ⟨_, h1, hlt, _⟩; omega
      simp only [hno, ↓reduceDIte]
    | succ r =>
      rw [topDownSweep, evalGates_append, evalGates_topDownStep_ket, ih (Nat.le_of_succ_le hr)]
      congr 1
      set x1 := Function.update x (W.dirty ⟨r + 1, hr⟩)
        (x (W.dirty ⟨r + 1, hr⟩) ^^
          (x (W.dirty ⟨r, Nat.lt_of_succ_lt hr⟩) &&
            (x (W.target ⟨r + 1, hr⟩) ^^ (ctrlBit W.ctrl x && d ⟨r + 1, hr⟩))))
      have hx1_ctrl : ctrlBit W.ctrl x1 = ctrlBit W.ctrl x :=
        ctrlBit_update_of_ne _ _ _ _ (fun c hc => W.ctrl_ne_dirty c hc ⟨r + 1, hr⟩)
      have hx1_target (j : Fin m) : x1 (W.target j) = x (W.target j) :=
        Function.update_of_ne (W.dirty_ne_target ⟨r + 1, hr⟩ j).symm _ _
      have hx1_dirty_lt (j : Fin m) (hj : j.val < r + 1) : x1 (W.dirty j) = x (W.dirty j) :=
        Function.update_of_ne (W.dirty_ne_of_val_ne (by simp; omega)) _ _
      funext q
      by_cases hqr : q = W.dirty ⟨r + 1, hr⟩
      · subst hqr
        have hno : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < r + 1 ∧ W.dirty j = W.dirty ⟨r + 1, hr⟩ := by
          rintro ⟨j, _, hj, heq⟩
          have := congrArg Fin.val (W.dirty_inj heq)
          dsimp at this
          omega
        have hex : ∃ j : Fin m, 1 ≤ j.val ∧ j.val < r + 2 ∧ W.dirty j = W.dirty ⟨r + 1, hr⟩ :=
          ⟨⟨r + 1, hr⟩, by simp, by simp, rfl⟩
        simp only [hno, hex, ↓reduceDIte]
        have hch : hex.choose = ⟨r + 1, hr⟩ := W.dirty_inj hex.choose_spec.2.2
        have hchp : (⟨hex.choose.val - 1, by have := hex.choose_spec.1; omega⟩ : Fin m) =
            ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (by simp [hch])
        rw [hchp]
        simp only [x1, Function.update_self, hch]
      · by_cases hex1 : ∃ j : Fin m, 1 ≤ j.val ∧ j.val < r + 1 ∧ W.dirty j = q
        · have hex2 : ∃ j : Fin m, 1 ≤ j.val ∧ j.val < r + 2 ∧ W.dirty j = q := by
            obtain ⟨j, h1, h2, h3⟩ := hex1
            exact ⟨j, h1, Nat.lt_succ_of_lt h2, h3⟩
          simp only [hex1, hex2, ↓reduceDIte]
          have hch : hex1.choose = hex2.choose :=
            W.dirty_inj (hex1.choose_spec.2.2.trans hex2.choose_spec.2.2.symm)
          have hchlt : hex1.choose.val < r + 1 := hex1.choose_spec.2.1
          have hchplt : hex1.choose.val - 1 < r + 1 := by omega
          have hq1 : x1 q = x q := Function.update_of_ne hqr _ _
          have hchp :
              (⟨hex1.choose.val - 1, by have := hex1.choose_spec.1; omega⟩ : Fin m) =
                ⟨hex2.choose.val - 1, by have := hex2.choose_spec.1; omega⟩ :=
            Fin.ext (congrArg (fun j : Fin m => j.val - 1) hch)
          rw [hq1, hx1_dirty_lt _ hchplt, hx1_target, hx1_ctrl, hchp, hch]
        · have hno2 : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < r + 2 ∧ W.dirty j = q := by
            rintro ⟨j, h1, h2, h3⟩
            by_cases hjr : j.val = r + 1
            · apply hqr
              rw [← h3]
              exact congrArg W.dirty (Fin.ext hjr)
            · exact hex1 ⟨j, h1, by omega, h3⟩
          simp only [hex1, hno2, ↓reduceDIte]
          exact Function.update_of_ne hqr _ _

/-- Middle layer of carry-XOR (for `m ≥ 1`): flips every `dirty[j]` by `ctrl · d[j]` and computes
the base Toffoli at `k = 0` (`1` Toffoli). -/
def middleLayer {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool) (hm : 0 < m) :
    List (BasicGate N) :=
  let i0 : Fin m := ⟨0, hm⟩
  ctrlFlipPrefix W.ctrl W.dirty d W.ctrl_ne_dirty m le_rfl ++
    twoInvToffoli W.ctrl (d i0) W.carryIn (W.target i0) (W.dirty i0)
      (W.carryIn_ne_target i0) (W.carryIn_ne_dirty i0) (W.dirty_ne_target i0 i0).symm
      W.ctrl_ne_carryIn (fun c hc => W.ctrl_ne_target c hc i0)

@[simp]
theorem gateListToffoliCount_middleLayer {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (hm : 0 < m) :
    gateListToffoliCount (W.middleLayer d hm) = 1 := by
  simp [middleLayer]

/-- Single bottom-up step at index `k = r + 1`:
`dirty[k] ^= (dirty[k-1] ⊕ ctrl · d[k]) ∧ (target[k] ⊕ ctrl · d[k])` (1 Toffoli). -/
def bottomUpStep {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r + 1 < m) : List (BasicGate N) :=
  let k : Fin m := ⟨r + 1, hr⟩
  let kp : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  twoInvToffoli W.ctrl (d k) (W.dirty kp) (W.target k) (W.dirty k)
    (W.dirty_ne_target kp k) (W.dirty_ne_of_val_ne (by simp [kp, k]))
    (W.dirty_ne_target k k).symm
    (fun c hc => W.ctrl_ne_dirty c hc kp) (fun c hc => W.ctrl_ne_target c hc k)

@[simp]
theorem gateListToffoliCount_bottomUpStep {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r + 1 < m) :
    gateListToffoliCount (W.bottomUpStep d r hr) = 1 :=
  gateListToffoliCount_twoInvToffoli _ _ _ _ _ _ _ _ _ _

theorem evalGates_bottomUpStep_ket {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r + 1 < m) (x : Fin N → Bool) :
    evalGates (W.bottomUpStep d r hr) (ket x) =
      ket (Function.update x (W.dirty ⟨r + 1, hr⟩)
        (x (W.dirty ⟨r + 1, hr⟩) ^^
          ((x (W.dirty ⟨r, Nat.lt_of_succ_lt hr⟩) ^^ (ctrlBit W.ctrl x && d ⟨r + 1, hr⟩)) &&
            (x (W.target ⟨r + 1, hr⟩) ^^ (ctrlBit W.ctrl x && d ⟨r + 1, hr⟩))))) :=
  evalGates_twoInvToffoli_ket _ _ _ _ _ _ _ _ _ _ (fun c hc => W.ctrl_ne_dirty c hc ⟨r + 1, hr⟩) x

/-- Bottom-up sweep of carry-XOR for indices `1` up to `r - 1`. -/
def bottomUpSweep {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool) :
    (r : ℕ) → r ≤ m → List (BasicGate N)
  | 0, _ => []
  | 1, _ => []
  | r + 2, hr =>
      W.bottomUpSweep d (r + 1) (Nat.le_of_succ_le hr) ++ W.bottomUpStep d r hr

theorem gateListToffoliCount_bottomUpSweep {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (r : ℕ) (hr : r ≤ m) :
    gateListToffoliCount (W.bottomUpSweep d r hr) = r - 1 := by
  induction r with
  | zero => simp [bottomUpSweep]
  | succ r ih =>
    cases r with
    | zero => simp [bottomUpSweep]
    | succ r =>
      rw [bottomUpSweep, gateListToffoliCount_append, ih (Nat.le_of_succ_le hr),
        gateListToffoliCount_bottomUpStep]
      omega

/-- **The Häner et al. / Gidney Carry-XOR circuit** (`fig:carry-xor`, `main.tex`, lines 257–272):
computes `dirty[k] ↦ dirty[k] ⊕ carry(target, ctrl · d, carryIn)[k + 1]` for all `k : Fin m`. -/
def carryXorGates {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool) : List (BasicGate N) :=
  if hm : 0 < m then
    W.topDownSweep d m le_rfl ++ W.middleLayer d hm ++ W.bottomUpSweep d m le_rfl
  else []

/-- Exact Toffoli count of `carryXorGates`: `2 * m - 1` for `m ≥ 1` and `0` for `m = 0`,
independent of whether `W.ctrl` is `none` or `some c`. -/
theorem gateListToffoliCount_carryXorGates {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool) :
    gateListToffoliCount (W.carryXorGates d) = if m = 0 then 0 else 2 * m - 1 := by
  unfold carryXorGates
  split_ifs with hm h0
  · omega
  · rw [gateListToffoliCount_append, gateListToffoliCount_append,
      gateListToffoliCount_topDownSweep, gateListToffoliCount_middleLayer,
      gateListToffoliCount_bottomUpSweep]
    omega
  · simp
  · omega

private theorem carryXor_cancel (g_prev g_cur c x d : Bool) :
    ((g_cur ^^ (g_prev && (x ^^ d)) ^^ d) ^^ (((g_prev ^^ c) ^^ d) && (x ^^ d))) =
      (g_cur ^^ maj x d c) := by
  rw [maj_eq_pivot]
  cases g_prev <;> cases g_cur <;> cases c <;> cases x <;> cases d <;> rfl

/-- Classical state transformation computed by `carryXorGates`: XORs `c_{j+1}` into `dirty j`
for every `j : Fin m` and leaves all other wires unchanged. -/
noncomputable def carryXorMap {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (x : Fin N → Bool) : Fin N → Bool :=
  fun q =>
    if hq : ∃ j : Fin m, W.dirty j = q then
      x q ^^ carryBit (padBits (fun i => x (W.target i)))
        (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (hq.choose.val + 1)
    else x q

theorem carryXorMap_dirty {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (x : Fin N → Bool) (j : Fin m) :
    W.carryXorMap d x (W.dirty j) =
      (x (W.dirty j) ^^ carryBit (padBits (fun i => x (W.target i)))
        (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (j.val + 1)) := by
  have hex : ∃ i : Fin m, W.dirty i = W.dirty j := ⟨j, rfl⟩
  simp only [carryXorMap, hex, ↓reduceDIte]
  have hch : hex.choose = j := W.dirty_inj hex.choose_spec
  rw [hch]

theorem carryXorMap_of_not_dirty {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (x : Fin N → Bool) (q : Fin N) (hq : ∀ j : Fin m, W.dirty j ≠ q) :
    W.carryXorMap d x q = x q := by
  have hno : ¬∃ j : Fin m, W.dirty j = q := fun ⟨j, hj⟩ => hq j hj
  simp only [carryXorMap, hno, ↓reduceDIte]

private theorem evalGates_topDown_middle_ket {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (hm : 0 < m) (x : Fin N → Bool) :
    evalGates (W.topDownSweep d m le_rfl ++ W.middleLayer d hm) (ket x) =
      ket (fun q =>
        if hq : ∃ j : Fin m, W.dirty j = q then
          let j := hq.choose
          if j.val = 0 then
            x q ^^ carryBit (padBits (fun i => x (W.target i)))
              (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) 1
          else
            let jp : Fin m := ⟨j.val - 1, by omega⟩
            x q ^^ (x (W.dirty jp) && (x (W.target j) ^^ (ctrlBit W.ctrl x && d j))) ^^
              (ctrlBit W.ctrl x && d j)
        else x q) := by
  let i0 : Fin m := ⟨0, hm⟩
  rw [evalGates_append, evalGates_topDownSweep_ket]
  set xTD : Fin N → Bool := fun q =>
    if hq : ∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = q then
      let j := hq.choose
      let jp : Fin m := ⟨j.val - 1, by have := hq.choose_spec.1; omega⟩
      x q ^^ (x (W.dirty jp) && (x (W.target j) ^^ (ctrlBit W.ctrl x && d j)))
    else x q
  have hxTD_ctrl : ctrlBit W.ctrl xTD = ctrlBit W.ctrl x := by
    cases h : W.ctrl with
    | none => rfl
    | some c =>
      have hno : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = c := by
        rintro ⟨j, _, _, hj⟩
        exact W.ctrl_ne_dirty c h j hj.symm
      simp only [ctrlBit_some, xTD, hno, ↓reduceDIte]
  have hxTD_ci : xTD W.carryIn = x W.carryIn := by
    have hno : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = W.carryIn := by
      rintro ⟨j, _, _, hj⟩
      exact W.carryIn_ne_dirty j hj.symm
    simp only [xTD, hno, ↓reduceDIte]
  have hxTD_target (j : Fin m) : xTD (W.target j) = x (W.target j) := by
    have hno : ¬∃ i : Fin m, 1 ≤ i.val ∧ i.val < m ∧ W.dirty i = W.target j := by
      rintro ⟨i, _, _, hi⟩
      exact W.dirty_ne_target i j hi
    simp only [xTD, hno, ↓reduceDIte]
  rw [middleLayer, evalGates_append, evalGates_ctrlFlipPrefix_ket _ _ W.dirty_inj]
  set xM : Fin N → Bool := fun q =>
    if hq : ∃ i : Fin m, i.val < m ∧ W.dirty i = q then
      xTD q ^^ (ctrlBit W.ctrl xTD && d hq.choose)
    else xTD q
  rw [evalGates_twoInvToffoli_ket _ _ _ _ _ _ _ _ _ _ (fun c hc => W.ctrl_ne_dirty c hc i0)]
  congr 1
  have hxM_ctrl : ctrlBit W.ctrl xM = ctrlBit W.ctrl x := by
    cases h : W.ctrl with
    | none => rfl
    | some c =>
      have hno : ¬∃ i : Fin m, i.val < m ∧ W.dirty i = c := by
        rintro ⟨i, _, hi⟩
        exact W.ctrl_ne_dirty c h i hi.symm
      simp only [ctrlBit_some, xM, hno, ↓reduceDIte]
      simpa [h] using hxTD_ctrl
  have hxM_ci : xM W.carryIn = x W.carryIn := by
    have hno : ¬∃ i : Fin m, i.val < m ∧ W.dirty i = W.carryIn := by
      rintro ⟨i, _, hi⟩
      exact W.carryIn_ne_dirty i hi.symm
    simp only [xM, hno, ↓reduceDIte, hxTD_ci]
  have hxM_target (j : Fin m) : xM (W.target j) = x (W.target j) := by
    have hno : ¬∃ i : Fin m, i.val < m ∧ W.dirty i = W.target j := by
      rintro ⟨i, _, hi⟩
      exact W.dirty_ne_target i j hi
    simp only [xM, hno, ↓reduceDIte, hxTD_target]
  have hxM_dirty0 : xM (W.dirty i0) = (x (W.dirty i0) ^^ (ctrlBit W.ctrl x && d i0)) := by
    have hex : ∃ i : Fin m, i.val < m ∧ W.dirty i = W.dirty i0 := ⟨i0, i0.isLt, rfl⟩
    simp only [xM, hex, ↓reduceDIte]
    have hch : hex.choose = i0 := W.dirty_inj hex.choose_spec.2
    rw [hch, hxTD_ctrl]
    have hno : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = W.dirty i0 := by
      rintro ⟨j, hj1, _, heq⟩
      have := congrArg Fin.val (W.dirty_inj heq)
      simp [i0] at this
      omega
    simp only [xTD, hno, ↓reduceDIte]
  funext q
  by_cases hqd0 : q = W.dirty i0
  · subst hqd0
    have hex : ∃ j : Fin m, W.dirty j = W.dirty i0 := ⟨i0, rfl⟩
    have hch : hex.choose = i0 := W.dirty_inj hex.choose_spec
    have hch0 : hex.choose.val = 0 := by rw [hch]
    simp only [hex, hch0, ↓reduceDIte, ↓reduceIte, Function.update_self, hxM_dirty0, hxM_ci,
      hxM_target, hxM_ctrl, carryBit_succ, carryBit_zero, padBits_of_lt _ hm, effOffset_apply,
      maj_eq_pivot]
    simp only [i0, Bool.xor_assoc]
    rw [Bool.xor_comm (ctrlBit W.ctrl x && d ⟨0, hm⟩)]
  · rw [Function.update_of_ne hqd0]
    by_cases hex : ∃ j : Fin m, W.dirty j = q
    · have hne0 : hex.choose.val ≠ 0 := by
        intro hz
        apply hqd0
        rw [← hex.choose_spec]
        exact congrArg W.dirty (Fin.ext hz)
      have hexm : ∃ i : Fin m, i.val < m ∧ W.dirty i = q :=
        ⟨hex.choose, hex.choose.isLt, hex.choose_spec⟩
      have hextd : ∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = q :=
        ⟨hex.choose, by omega, hex.choose.isLt, hex.choose_spec⟩
      have hchm : hexm.choose = hex.choose :=
        W.dirty_inj (hexm.choose_spec.2.trans hex.choose_spec.symm)
      have hchtd : hextd.choose = hex.choose :=
        W.dirty_inj (hextd.choose_spec.2.2.trans hex.choose_spec.symm)
      simp only [xM, xTD, hex, hne0, hexm, hextd, ↓reduceDIte, ↓reduceIte, hxTD_ctrl, hchm]
      have hchp :
          (⟨hextd.choose.val - 1, by have := hextd.choose_spec.1; omega⟩ : Fin m) =
            ⟨hex.choose.val - 1, by omega⟩ :=
        Fin.ext (congrArg (fun j : Fin m => j.val - 1) hchtd)
      rw [hchp, hchtd]
    · have hnom : ¬∃ i : Fin m, i.val < m ∧ W.dirty i = q := fun ⟨i, _, hi⟩ => hex ⟨i, hi⟩
      have hnotd : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = q :=
        fun ⟨j, _, _, hj⟩ => hex ⟨j, hj⟩
      simp only [xM, xTD, hex, hnom, hnotd, ↓reduceDIte]

private theorem evalGates_topDown_middle_bottomUp_ket {N m : ℕ} (W : CarryXorWires N m)
    (d : Fin m → Bool) (hm : 0 < m) (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (x : Fin N → Bool) :
    evalGates (W.topDownSweep d m le_rfl ++ W.middleLayer d hm ++ W.bottomUpSweep d r hrm)
        (ket x) =
      ket (fun q =>
        if hq : ∃ j : Fin m, W.dirty j = q then
          let j := hq.choose
          if hj : j.val < r then
            x q ^^ carryBit (padBits (fun i => x (W.target i)))
              (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (j.val + 1)
          else
            let jp : Fin m := ⟨j.val - 1, by omega⟩
            x q ^^ (x (W.dirty jp) && (x (W.target j) ^^ (ctrlBit W.ctrl x && d j))) ^^
              (ctrlBit W.ctrl x && d j)
        else x q) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      rw [bottomUpSweep, List.append_nil, evalGates_topDown_middle_ket]
      congr 1
      funext q
      by_cases hq : ∃ j : Fin m, W.dirty j = q
      · simp only [hq, ↓reduceDIte]
        by_cases hj : hq.choose.val = 0
        · simp only [hj, Nat.zero_lt_succ, ↓reduceDIte, ↓reduceIte]
        · have hj1 : ¬hq.choose.val < 0 + 1 := by omega
          simp only [hj, hj1, ↓reduceDIte, ↓reduceIte]
      · simp only [hq, ↓reduceDIte]
    | succ r =>
      rw [bottomUpSweep, ← List.append_assoc, evalGates_append,
        ih (by omega) (Nat.le_of_succ_le hrm)]
      set xPrev : Fin N → Bool := fun q =>
        if hq : ∃ j : Fin m, W.dirty j = q then
          let j := hq.choose
          if hj : j.val < r + 1 then
            x q ^^ carryBit (padBits (fun i => x (W.target i)))
              (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (j.val + 1)
          else
            let jp : Fin m := ⟨j.val - 1, by omega⟩
            x q ^^ (x (W.dirty jp) && (x (W.target j) ^^ (ctrlBit W.ctrl x && d j))) ^^
              (ctrlBit W.ctrl x && d j)
        else x q
      rw [evalGates_bottomUpStep_ket]
      congr 1
      let k : Fin m := ⟨r + 1, hrm⟩
      let kp : Fin m := ⟨r, Nat.lt_of_succ_lt hrm⟩
      have hxP_ctrl : ctrlBit W.ctrl xPrev = ctrlBit W.ctrl x := by
        cases h : W.ctrl with
        | none => rfl
        | some c =>
          have hno : ¬∃ j : Fin m, W.dirty j = c := fun ⟨j, hj⟩ => W.ctrl_ne_dirty c h j hj.symm
          simp only [ctrlBit_some, xPrev, hno, ↓reduceDIte]
      have hxP_target : xPrev (W.target k) = x (W.target k) := by
        have hno : ¬∃ j : Fin m, W.dirty j = W.target k :=
          fun ⟨j, hj⟩ => W.dirty_ne_target j k hj
        simp only [xPrev, hno, ↓reduceDIte]
      have hxP_dirty_kp : xPrev (W.dirty kp) =
          (x (W.dirty kp) ^^ carryBit (padBits (fun i => x (W.target i)))
            (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (r + 1)) := by
        have hex : ∃ j : Fin m, W.dirty j = W.dirty kp := ⟨kp, rfl⟩
        have hch : hex.choose = kp := W.dirty_inj hex.choose_spec
        simp only [xPrev, hex, ↓reduceDIte, hch]
        have hlt : kp.val < r + 1 := by simp [kp]
        simp only [hlt, ↓reduceDIte, kp]
      have hxP_dirty_k : xPrev (W.dirty k) =
          (x (W.dirty k) ^^ (x (W.dirty kp) && (x (W.target k) ^^ (ctrlBit W.ctrl x && d k))) ^^
            (ctrlBit W.ctrl x && d k)) := by
        have hex : ∃ j : Fin m, W.dirty j = W.dirty k := ⟨k, rfl⟩
        have hch : hex.choose = k := W.dirty_inj hex.choose_spec
        simp only [xPrev, hex, ↓reduceDIte, hch]
        have hnotlt : ¬k.val < r + 1 := by simp [k]
        simp only [hnotlt, ↓reduceDIte]
        have hchp : (⟨k.val - 1, by omega⟩ : Fin m) = kp := Fin.ext (by simp [k, kp])
        rw [hchp]
      funext q
      by_cases hqk : q = W.dirty k
      · subst hqk
        rw [Function.update_self, hxP_dirty_k, hxP_dirty_kp, hxP_target, hxP_ctrl]
        have hex : ∃ j : Fin m, W.dirty j = W.dirty k := ⟨k, rfl⟩
        have hch : hex.choose = k := W.dirty_inj hex.choose_spec
        simp only [hex, ↓reduceDIte, hch]
        have hlt : k.val < r + 2 := by simp [k]
        simp only [hlt, ↓reduceDIte, k, carryBit_succ, padBits_of_lt _ hrm, effOffset_apply]
        exact carryXor_cancel _ _ _ _ _
      · rw [Function.update_of_ne hqk]
        by_cases hq : ∃ j : Fin m, W.dirty j = q
        · have hne_val : hq.choose.val ≠ r + 1 := by
            intro heq
            apply hqk
            rw [← hq.choose_spec]
            exact congrArg W.dirty (Fin.ext heq)
          have hiff : hq.choose.val < r + 1 ↔ hq.choose.val < r + 2 := by omega
          by_cases hlt : hq.choose.val < r + 1
          · have hlt2 := hiff.mp hlt
            simp only [xPrev, hq, hlt, hlt2, ↓reduceDIte]
          · have hlt2 := mt hiff.mpr hlt
            simp only [xPrev, hq, hlt, hlt2, ↓reduceDIte]
        · simp only [xPrev, hq, ↓reduceDIte]

/-- **Exact computational-basis correctness of `carryXorGates`** (`fig:carry-xor`,
`main.tex`, lines 257–272): for every `m : ℕ` and every basis state `|x⟩`,
`carryXorGates` maps `|x⟩` to `|carryXorMap W d x⟩`, XORing
`carry(target, ctrl · d, carryIn)[k + 1]` into `dirty[k]` for each `k : Fin m` and preserving
`target`, `carryIn`, `ctrl`, and all spectator qubits. -/
theorem evalGates_carryXorGates_ket {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (x : Fin N → Bool) :
    evalGates (W.carryXorGates d) (ket x) = ket (W.carryXorMap d x) := by
  unfold carryXorGates
  split_ifs with hm
  · rw [evalGates_topDown_middle_bottomUp_ket W d hm m hm le_rfl x]
    congr 1
    funext q
    rw [carryXorMap]
    by_cases hq : ∃ j : Fin m, W.dirty j = q
    · have hlt : hq.choose.val < m := hq.choose.isLt
      simp only [hq, hlt, ↓reduceDIte]
    · simp only [hq, ↓reduceDIte]
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [evalGates_nil]
    exact congrArg ket (funext fun q => (W.carryXorMap_of_not_dirty d x q (fun j => j.elim0)).symm)

/-! ### Phasing by carries via interleaved `Z` gates and carry-XOR (`main.tex`, lines 274–297) -/

/-- Conjugating `carryXorGates` by bitwise complement on `target` computes
`dirty ↦ dirty ⊕ carry(~target, ctrl · d, carryIn)[1..m]` while restoring `target`. -/
def complCarryXorGates {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool) :
    List (BasicGate N) :=
  flipAllGates W.target ++ W.carryXorGates d ++ flipAllGates W.target

@[simp]
theorem gateListToffoliCount_complCarryXorGates {N m : ℕ} (W : CarryXorWires N m)
    (d : Fin m → Bool) :
    gateListToffoliCount (W.complCarryXorGates d) = if m = 0 then 0 else 2 * m - 1 := by
  simp [complCarryXorGates, gateListToffoliCount_carryXorGates]

theorem evalGates_complCarryXorGates_ket {N m : ℕ} (W : CarryXorWires N m) (d : Fin m → Bool)
    (x : Fin N → Bool) :
    evalGates (W.complCarryXorGates d) (ket x) =
      ket (fun q =>
        if hq : ∃ j : Fin m, W.dirty j = q then
          x q ^^ carryBit (padBits (complBits (fun i => x (W.target i))))
            (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (hq.choose.val + 1)
        else x q) := by
  rw [complCarryXorGates, evalGates_append, evalGates_append,
    evalGates_flipAllGates_ket _ W.target_inj, evalGates_carryXorGates_ket,
    evalGates_flipAllGates_ket _ W.target_inj]
  congr 1
  set xF : Fin N → Bool := fun q => if ∃ i : Fin m, W.target i = q then !(x q) else x q
  have hxF_target : (fun i : Fin m => xF (W.target i)) = complBits (fun i => x (W.target i)) := by
    funext i
    have hex : ∃ j : Fin m, W.target j = W.target i := ⟨i, rfl⟩
    simp only [xF, hex, ↓reduceIte, complBits_apply]
  have hxF_ctrl : ctrlBit W.ctrl xF = ctrlBit W.ctrl x := by
    cases h : W.ctrl with
    | none => rfl
    | some c =>
      have hno : ¬∃ i : Fin m, W.target i = c := fun ⟨i, hi⟩ => W.ctrl_ne_target c h i hi.symm
      simp only [ctrlBit_some, xF, hno, ↓reduceIte]
  have hxF_ci : xF W.carryIn = x W.carryIn := by
    have hno : ¬∃ i : Fin m, W.target i = W.carryIn :=
      fun ⟨i, hi⟩ => W.carryIn_ne_target i hi.symm
    simp only [xF, hno, ↓reduceIte]
  funext q
  by_cases hqt : ∃ i : Fin m, W.target i = q
  · have hnod : ∀ j : Fin m, W.dirty j ≠ q := by
      obtain ⟨i, rfl⟩ := hqt
      exact fun j => W.dirty_ne_target j i
    have hnod_ex : ¬∃ j : Fin m, W.dirty j = q := fun ⟨j, hj⟩ => hnod j hj
    simp only [hqt, hnod_ex, ↓reduceIte, ↓reduceDIte, W.carryXorMap_of_not_dirty d xF q hnod, xF,
      Bool.not_not]
  · by_cases hqd : ∃ j : Fin m, W.dirty j = q
    · simp only [hqt, hqd, ↓reduceIte, ↓reduceDIte]
      have heq := W.carryXorMap_dirty d xF hqd.choose
      rw [hqd.choose_spec] at heq
      rw [heq, hxF_target, hxF_ctrl, hxF_ci]
      have hxFq : xF q = x q := by simp only [xF, hqt, ↓reduceIte]
      rw [hxFq]
    · simp only [hqt, hqd, ↓reduceIte, ↓reduceDIte,
        W.carryXorMap_of_not_dirty d xF q (fun j hj => hqd ⟨j, hj⟩), xF]

/-- **Single carry-XOR phase correction (merged case, `fig:add-2-clean-n-dirty` and Step 3 of
`fig:add-3-clean`)**:
applying `Z(dirty, mask)`, then `complCarryXorGates W d`, then `Z(dirty, mask)` XORs `c` into
`dirty` (restoring `g ⊕ c` to `g`) and applies phase `∏ j, (-1)^(mask j ∧ c_{j+1})` using only
**one** carry-XOR (`2m - 1` Toffolis for `m ≥ 1`). -/
def singleCarryPhaseFixGates {N m : ℕ} (W : CarryXorWires N m) (d mask : Fin m → Bool) :
    List (BasicGate N) :=
  phaseZMask W.dirty mask ++ W.complCarryXorGates d ++ phaseZMask W.dirty mask

@[simp]
theorem gateListToffoliCount_singleCarryPhaseFixGates {N m : ℕ} (W : CarryXorWires N m)
    (d mask : Fin m → Bool) :
    gateListToffoliCount (W.singleCarryPhaseFixGates d mask) = if m = 0 then 0 else 2 * m - 1 := by
  simp [singleCarryPhaseFixGates]

theorem evalGates_singleCarryPhaseFixGates_ket {N m : ℕ} (W : CarryXorWires N m)
    (d mask : Fin m → Bool) (x : Fin N → Bool) :
    evalGates (W.singleCarryPhaseFixGates d mask) (ket x) =
      (∏ j : Fin m, phaseSign (mask j)
        (carryBit (padBits (complBits (fun i => x (W.target i))))
          (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (j.val + 1))) •
      ket (fun q =>
        if hq : ∃ j : Fin m, W.dirty j = q then
          x q ^^ carryBit (padBits (complBits (fun i => x (W.target i))))
            (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (hq.choose.val + 1)
        else x q) := by
  rw [singleCarryPhaseFixGates, evalGates_append, evalGates_append, evalGates_phaseZMask_ket,
    map_smul, evalGates_complCarryXorGates_ket, map_smul, evalGates_phaseZMask_ket, smul_smul,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hex : ∃ i : Fin m, W.dirty i = W.dirty j := ⟨j, rfl⟩
  have hch : hex.choose = j := W.dirty_inj hex.choose_spec
  simp only [hex, ↓reduceDIte, hch]
  rw [phaseSign_xor_right, mul_comm (phaseSign (mask j) (x (W.dirty j))), mul_comm,
    ← mul_assoc, phaseSign_mul_self, one_mul]

/-- **Double carry-XOR phase correction (unmerged case, Step 5 of `fig:add-3-clean`)**:
interleaving two complemented carry-XORs with classically controlled `Z` gates restores **all**
computational basis bits (`dirty` and `target`) and applies the exact carry phase
`∏ j, (-1)^(mask j ∧ carry(~target, ctrl·d, carryIn)_{j+1})` using `4m - 2` Toffolis
(for `m ≥ 1`). -/
def doubleCarryPhaseFixGates {N m : ℕ} (W : CarryXorWires N m) (d mask : Fin m → Bool) :
    List (BasicGate N) :=
  W.complCarryXorGates d ++ W.singleCarryPhaseFixGates d mask

@[simp]
theorem gateListToffoliCount_doubleCarryPhaseFixGates {N m : ℕ} (W : CarryXorWires N m)
    (d mask : Fin m → Bool) :
    gateListToffoliCount (W.doubleCarryPhaseFixGates d mask) =
      if m = 0 then 0 else 4 * m - 2 := by
  rw [doubleCarryPhaseFixGates, gateListToffoliCount_append,
    gateListToffoliCount_complCarryXorGates, gateListToffoliCount_singleCarryPhaseFixGates]
  split_ifs <;> omega

theorem evalGates_doubleCarryPhaseFixGates_ket {N m : ℕ} (W : CarryXorWires N m)
    (d mask : Fin m → Bool) (x : Fin N → Bool) :
    evalGates (W.doubleCarryPhaseFixGates d mask) (ket x) =
      (∏ j : Fin m, phaseSign (mask j)
        (carryBit (padBits (complBits (fun i => x (W.target i))))
          (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (j.val + 1))) • ket x := by
  rw [doubleCarryPhaseFixGates, evalGates_append, evalGates_complCarryXorGates_ket]
  set x1 : Fin N → Bool := fun q =>
    if hq : ∃ j : Fin m, W.dirty j = q then
      x q ^^ carryBit (padBits (complBits (fun i => x (W.target i))))
        (padBits (effOffset (ctrlBit W.ctrl x) d)) (x W.carryIn) (hq.choose.val + 1)
    else x q
  rw [evalGates_singleCarryPhaseFixGates_ket]
  have hx1_target : (fun i : Fin m => x1 (W.target i)) = fun i => x (W.target i) := by
    funext i
    have hno : ¬∃ j : Fin m, W.dirty j = W.target i := fun ⟨j, hj⟩ => W.dirty_ne_target j i hj
    simp only [x1, hno, ↓reduceDIte]
  have hx1_ctrl : ctrlBit W.ctrl x1 = ctrlBit W.ctrl x := by
    cases h : W.ctrl with
    | none => rfl
    | some c =>
      have hno : ¬∃ j : Fin m, W.dirty j = c := fun ⟨j, hj⟩ => W.ctrl_ne_dirty c h j hj.symm
      simp only [ctrlBit_some, x1, hno, ↓reduceDIte]
  have hx1_ci : x1 W.carryIn = x W.carryIn := by
    have hno : ¬∃ j : Fin m, W.dirty j = W.carryIn := fun ⟨j, hj⟩ => W.carryIn_ne_dirty j hj.symm
    simp only [x1, hno, ↓reduceDIte]
  rw [hx1_target, hx1_ctrl, hx1_ci]
  congr 2
  funext q
  by_cases hq : ∃ j : Fin m, W.dirty j = q
  · simp only [x1, hq, ↓reduceDIte]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [x1, hq, ↓reduceDIte]

/-! ### Gated-`carryIn` variant for fully controlled `target + ctrl · (d + carryIn)` -/

/-- Carry-XOR variant where `carryIn` is also gated by `ctrl` (`ctrl ∧ carryIn`), using a
temporary clean ancilla `tmp` (`|0⟩ ↦ |0⟩`) for `+2` Toffoli gates. -/
def carryXorGatedGates {N m : ℕ} (W : CarryXorWires N m) (c tmp : Fin N) (hc : W.ctrl = some c)
    (htmp_dirty : ∀ i, tmp ≠ W.dirty i) (htmp_target : ∀ i, tmp ≠ W.target i)
    (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c) (d : Fin m → Bool) : List (BasicGate N) :=
  if hm : 0 < m then
    let Wtmp : CarryXorWires N m :=
      { W with
        carryIn := tmp
        carryIn_ne_dirty := htmp_dirty
        carryIn_ne_target := htmp_target
        ctrl_ne_carryIn := fun c' hc' => by
          rw [hc] at hc'
          injection hc' with hcc
          subst hcc
          exact htmp_c.symm }
    let gAnd := BasicGate.toffoli c W.carryIn tmp (W.ctrl_ne_carryIn c hc) htmp_c.symm htmp_ci.symm
    W.topDownSweep d m le_rfl ++ [gAnd] ++ Wtmp.middleLayer d hm ++ [gAnd] ++
      W.bottomUpSweep d m le_rfl
  else []

theorem gateListToffoliCount_carryXorGatedGates {N m : ℕ} (W : CarryXorWires N m) (c tmp : Fin N)
    (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d : Fin m → Bool) :
    gateListToffoliCount
      (W.carryXorGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d) =
      if m = 0 then 0 else 2 * m + 1 := by
  unfold carryXorGatedGates
  split_ifs with hm h0
  · omega
  · simp only [gateListToffoliCount_append, gateListToffoliCount_cons, gateListToffoliCount_nil,
      BasicGate.isToffoli_toffoli, ↓reduceIte, add_zero, gateListToffoliCount_topDownSweep,
      gateListToffoliCount_middleLayer, gateListToffoliCount_bottomUpSweep]
    omega
  · simp
  · omega

/-- Exact action of `carryXorGatedGates` on `|x⟩` when `x tmp = false`: computes
`dirty[k] ↦ dirty[k] ⊕ carry(target, x c · d, x c ∧ x carryIn)[k + 1]` and restores `tmp = false`.
-/
theorem evalGates_carryXorGatedGates_ket {N m : ℕ} (W : CarryXorWires N m) (c tmp : Fin N)
    (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d : Fin m → Bool) (x : Fin N → Bool) (htmp0 : x tmp = false) :
    evalGates (W.carryXorGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d) (ket x) =
      ket (fun q =>
        if hq : ∃ j : Fin m, W.dirty j = q then
          x q ^^ carryBit (padBits (fun i => x (W.target i)))
            (padBits (effOffset (x c) d)) (x c && x W.carryIn) (hq.choose.val + 1)
        else x q) := by
  let Wtmp : CarryXorWires N m :=
    { W with
      carryIn := tmp
      carryIn_ne_dirty := htmp_dirty
      carryIn_ne_target := htmp_target
      ctrl_ne_carryIn := fun c' hc' => by
        rw [hc] at hc'
        injection hc' with hcc
        subst hcc
        exact htmp_c.symm }
  unfold carryXorGatedGates
  split_ifs with hm
  · let gAnd := BasicGate.toffoli c W.carryIn tmp (W.ctrl_ne_carryIn c hc) htmp_c.symm htmp_ci.symm
    set x' := Function.update x tmp (x c && x W.carryIn)
    have hcomm1 :
        evalGates (W.topDownSweep d m le_rfl ++ [gAnd]) (ket x) =
          evalGates (Wtmp.topDownSweep d m le_rfl) (ket x') := by
      rw [evalGates_append, evalGates_topDownSweep_ket, evalGates_cons, evalGates_nil,
        BasicGate.eval_toffoli_ket, evalGates_topDownSweep_ket]
      congr 1
      have hnot_tmp : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = tmp :=
        fun ⟨j, _, _, hj⟩ => htmp_dirty j hj.symm
      have hnot_c : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = c :=
        fun ⟨j, _, _, hj⟩ => W.ctrl_ne_dirty c hc j hj.symm
      have hnot_ci : ¬∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = W.carryIn :=
        fun ⟨j, _, _, hj⟩ => W.carryIn_ne_dirty j hj.symm
      funext q
      by_cases hqt : q = tmp
      · subst hqt
        simp only [Wtmp, Function.update_self, hnot_tmp, hnot_c, hnot_ci, ↓reduceDIte, htmp0,
          Bool.false_xor, x']
      · rw [Function.update_of_ne hqt]
        have hx'ctrl : ctrlBit Wtmp.ctrl x' = ctrlBit W.ctrl x := by
          simp [Wtmp, hc, x', htmp_c.symm]
        by_cases hex : ∃ j : Fin m, 1 ≤ j.val ∧ j.val < m ∧ W.dirty j = q
        · simp only [Wtmp, hex, ↓reduceDIte, hx'ctrl, x', Function.update_of_ne hqt,
            Function.update_of_ne (htmp_dirty _).symm, Function.update_of_ne (htmp_target _).symm]
        · simp only [Wtmp, hex, ↓reduceDIte, x', Function.update_of_ne hqt]
    have hstep_full := evalGates_carryXorGates_ket Wtmp d x'
    unfold carryXorGates at hstep_full
    simp only [hm, ↓reduceDIte] at hstep_full
    have hmain :
        evalGates (W.topDownSweep d m le_rfl ++ [gAnd] ++ Wtmp.middleLayer d hm ++ [gAnd] ++
            W.bottomUpSweep d m le_rfl) (ket x) =
          evalGates [gAnd] (evalGates (Wtmp.topDownSweep d m le_rfl ++ Wtmp.middleLayer d hm ++
            Wtmp.bottomUpSweep d m le_rfl) (ket x')) := by
      have hmid :
          evalGates (W.topDownSweep d m le_rfl ++ [gAnd] ++ Wtmp.middleLayer d hm) (ket x) =
            evalGates (Wtmp.topDownSweep d m le_rfl ++ Wtmp.middleLayer d hm) (ket x') := by
        rw [evalGates_append, hcomm1, ← evalGates_append]
      have hcomm_step : ∀ (r : ℕ) (hr : r + 1 < m) (ψ : Qubits N),
          evalGates ([gAnd] ++ W.bottomUpStep d r hr) ψ =
            evalGates (Wtmp.bottomUpStep d r hr ++ [gAnd]) ψ := by
        intro r hr ψ
        refine linearMap_ext_ket (f := (evalGates _).toLinearMap) (g := (evalGates _).toLinearMap)
          (fun w => ?_) ψ
        change evalGates ([gAnd] ++ W.bottomUpStep d r hr) (ket w) =
          evalGates (Wtmp.bottomUpStep d r hr ++ [gAnd]) (ket w)
        rw [evalGates_append, evalGates_append, evalGates_cons, evalGates_nil,
          BasicGate.eval_toffoli_ket, evalGates_bottomUpStep_ket, evalGates_bottomUpStep_ket,
          evalGates_cons, evalGates_nil, BasicGate.eval_toffoli_ket]
        congr 1
        set k : Fin m := ⟨r + 1, hr⟩
        set kp : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
        funext q
        by_cases hqt : q = tmp
        · subst hqt
          simp [Wtmp, htmp_dirty, W.ctrl_ne_dirty c hc k, W.carryIn_ne_dirty k]
        · by_cases hqk : q = W.dirty k
          · subst hqk
            have hctrl_u : ctrlBit W.ctrl
                (Function.update w tmp (w tmp ^^ (w c && w W.carryIn))) = ctrlBit W.ctrl w := by
              simp [hc, htmp_c.symm]
            simp only [Wtmp, Function.update_self, Function.update_of_ne hqt,
              Function.update_of_ne (htmp_dirty kp).symm,
              Function.update_of_ne (htmp_target k).symm, hctrl_u]
          · simp [Wtmp, hqt, hqk]
      have hcomm_bu : ∀ (r : ℕ) (hr : r ≤ m) (ψ : Qubits N),
          evalGates ([gAnd] ++ W.bottomUpSweep d r hr) ψ =
            evalGates (Wtmp.bottomUpSweep d r hr ++ [gAnd]) ψ := by
        intro r hr
        induction r with
        | zero => intro ψ; simp [bottomUpSweep]
        | succ r ih =>
          cases r with
          | zero => intro ψ; simp [bottomUpSweep]
          | succ r =>
            intro ψ
            rw [bottomUpSweep, bottomUpSweep, ← List.append_assoc, evalGates_append,
              ih (Nat.le_of_succ_le hr) ψ, evalGates_append, ← evalGates_append [gAnd],
              hcomm_step r hr, evalGates_append (Wtmp.bottomUpStep d r hr),
              evalGates_append (Wtmp.bottomUpSweep d (r + 1) _ ++ Wtmp.bottomUpStep d r hr),
              evalGates_append (Wtmp.bottomUpSweep d (r + 1) _)]
      calc evalGates (W.topDownSweep d m le_rfl ++ [gAnd] ++ Wtmp.middleLayer d hm ++ [gAnd] ++
              W.bottomUpSweep d m le_rfl) (ket x)
          = evalGates ([gAnd] ++ W.bottomUpSweep d m le_rfl)
              (evalGates (W.topDownSweep d m le_rfl ++ [gAnd] ++ Wtmp.middleLayer d hm)
                (ket x)) := by
            rw [evalGates_append, evalGates_append, ← evalGates_append]
        _ = evalGates ([gAnd] ++ W.bottomUpSweep d m le_rfl)
              (evalGates (Wtmp.topDownSweep d m le_rfl ++ Wtmp.middleLayer d hm) (ket x')) := by
            rw [hmid]
        _ = evalGates (Wtmp.bottomUpSweep d m le_rfl ++ [gAnd])
              (evalGates (Wtmp.topDownSweep d m le_rfl ++ Wtmp.middleLayer d hm) (ket x')) :=
            hcomm_bu m le_rfl _
        _ = evalGates [gAnd]
              (evalGates (Wtmp.topDownSweep d m le_rfl ++ Wtmp.middleLayer d hm ++
                Wtmp.bottomUpSweep d m le_rfl) (ket x')) := by
            rw [evalGates_append (Wtmp.bottomUpSweep d m le_rfl),
              evalGates_append (Wtmp.topDownSweep d m le_rfl ++ Wtmp.middleLayer d hm)]
    rw [hmain, hstep_full, evalGates_cons, evalGates_nil, BasicGate.eval_toffoli_ket]
    congr 1
    funext q
    have hx'ctrl : ctrlBit Wtmp.ctrl x' = x c := by simp [Wtmp, hc, x', htmp_c.symm]
    have hx'ci : x' Wtmp.carryIn = (x c && x W.carryIn) := by simp [Wtmp, x']
    have hx'target : (fun i : Fin m => x' (Wtmp.target i)) = fun i => x (W.target i) := by
      funext i; simp [Wtmp, x', (htmp_target i).symm]
    by_cases hqt : q = tmp
    · subst hqt
      have hnotd : ¬∃ j : Fin m, W.dirty j = q := fun ⟨j, hj⟩ => htmp_dirty j hj.symm
      rw [Function.update_self,
        Wtmp.carryXorMap_of_not_dirty d x' q (fun j => (htmp_dirty j).symm),
        Wtmp.carryXorMap_of_not_dirty d x' c (fun j => (W.ctrl_ne_dirty c hc j).symm),
        Wtmp.carryXorMap_of_not_dirty d x' W.carryIn (fun j => (W.carryIn_ne_dirty j).symm)]
      simp only [hnotd, ↓reduceDIte, x', Function.update_self, Function.update_of_ne htmp_c.symm,
        Function.update_of_ne htmp_ci.symm, Bool.xor_self, htmp0]
    · rw [Function.update_of_ne hqt]
      by_cases hqd : ∃ j : Fin m, W.dirty j = q
      · simp only [hqd, ↓reduceDIte]
        have hmap := Wtmp.carryXorMap_dirty d x' hqd.choose
        rw [show Wtmp.dirty hqd.choose = q from hqd.choose_spec] at hmap
        rw [hmap, hx'target, hx'ctrl, hx'ci]
        simp [x', hqt]
      · simp only [hqd, ↓reduceDIte,
          Wtmp.carryXorMap_of_not_dirty d x' q (fun j hj => hqd ⟨j, hj⟩), x',
          Function.update_of_ne hqt]
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [evalGates_nil]
    refine congrArg ket (funext fun q => ?_)
    have hno : ¬∃ j : Fin 0, W.dirty j = q := fun ⟨j, _⟩ => j.elim0
    simp only [hno, ↓reduceDIte]

/-- Gated-`carryIn` complemented carry-XOR (`flipAll ++ carryXorGated ++ flipAll`). -/
def complCarryXorGatedGates {N m : ℕ} (W : CarryXorWires N m) (c tmp : Fin N) (hc : W.ctrl = some c)
    (htmp_dirty : ∀ i, tmp ≠ W.dirty i) (htmp_target : ∀ i, tmp ≠ W.target i)
    (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c) (d : Fin m → Bool) : List (BasicGate N) :=
  flipAllGates W.target ++
    W.carryXorGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d ++
    flipAllGates W.target

theorem gateListToffoliCount_complCarryXorGatedGates {N m : ℕ} (W : CarryXorWires N m)
    (c tmp : Fin N) (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d : Fin m → Bool) :
    gateListToffoliCount
      (W.complCarryXorGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d) =
      if m = 0 then 0 else 2 * m + 1 := by
  simp [complCarryXorGatedGates, gateListToffoliCount_carryXorGatedGates]

theorem evalGates_complCarryXorGatedGates_ket {N m : ℕ} (W : CarryXorWires N m) (c tmp : Fin N)
    (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d : Fin m → Bool) (x : Fin N → Bool) (htmp0 : x tmp = false) :
    evalGates
        (W.complCarryXorGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d) (ket x) =
      ket (fun q =>
        if hq : ∃ j : Fin m, W.dirty j = q then
          x q ^^ carryBit (padBits (complBits (fun i => x (W.target i))))
            (padBits (effOffset (x c) d)) (x c && x W.carryIn) (hq.choose.val + 1)
        else x q) := by
  rw [complCarryXorGatedGates, evalGates_append, evalGates_append,
    evalGates_flipAllGates_ket _ W.target_inj]
  set xF : Fin N → Bool := fun q => if ∃ i : Fin m, W.target i = q then !(x q) else x q
  have hxF_tmp : xF tmp = false := by
    have hno : ¬∃ i : Fin m, W.target i = tmp := fun ⟨i, hi⟩ => htmp_target i hi.symm
    simp only [xF, hno, ↓reduceIte, htmp0]
  rw [evalGates_carryXorGatedGates_ket W c tmp hc htmp_dirty htmp_target htmp_ci htmp_c
    d xF hxF_tmp, evalGates_flipAllGates_ket _ W.target_inj]
  congr 1
  have hxF_target : (fun i : Fin m => xF (W.target i)) = complBits (fun i => x (W.target i)) := by
    funext i
    have hex : ∃ j : Fin m, W.target j = W.target i := ⟨i, rfl⟩
    simp only [xF, hex, ↓reduceIte, complBits_apply]
  have hxF_c : xF c = x c := by
    have hno : ¬∃ i : Fin m, W.target i = c := fun ⟨i, hi⟩ => W.ctrl_ne_target c hc i hi.symm
    simp only [xF, hno, ↓reduceIte]
  have hxF_ci : xF W.carryIn = x W.carryIn := by
    have hno : ¬∃ i : Fin m, W.target i = W.carryIn :=
      fun ⟨i, hi⟩ => W.carryIn_ne_target i hi.symm
    simp only [xF, hno, ↓reduceIte]
  funext q
  by_cases hqt : ∃ i : Fin m, W.target i = q
  · have hnod_ex : ¬∃ j : Fin m, W.dirty j = q := by
      obtain ⟨i, rfl⟩ := hqt
      exact fun ⟨j, hj⟩ => W.dirty_ne_target j i hj
    simp only [hqt, hnod_ex, ↓reduceIte, ↓reduceDIte, xF, Bool.not_not]
  · by_cases hqd : ∃ j : Fin m, W.dirty j = q
    · simp only [hqt, hqd, ↓reduceIte, ↓reduceDIte, hxF_target, hxF_c, hxF_ci, xF]
    · simp only [hqt, hqd, ↓reduceIte, ↓reduceDIte, xF]

/-- Gated-`carryIn` single carry-XOR phase correction (`+2` Toffolis). -/
def singleCarryPhaseFixGatedGates {N m : ℕ} (W : CarryXorWires N m) (c tmp : Fin N)
    (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d mask : Fin m → Bool) : List (BasicGate N) :=
  phaseZMask W.dirty mask ++
    W.complCarryXorGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d ++
    phaseZMask W.dirty mask

theorem gateListToffoliCount_singleCarryPhaseFixGatedGates {N m : ℕ} (W : CarryXorWires N m)
    (c tmp : Fin N) (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d mask : Fin m → Bool) :
    gateListToffoliCount
      (W.singleCarryPhaseFixGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d mask) =
      if m = 0 then 0 else 2 * m + 1 := by
  simp [singleCarryPhaseFixGatedGates, gateListToffoliCount_complCarryXorGatedGates]

theorem evalGates_singleCarryPhaseFixGatedGates_ket {N m : ℕ} (W : CarryXorWires N m)
    (c tmp : Fin N) (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d mask : Fin m → Bool) (x : Fin N → Bool) (htmp0 : x tmp = false) :
    evalGates
      (W.singleCarryPhaseFixGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d mask)
      (ket x) =
      (∏ j : Fin m, phaseSign (mask j)
        (carryBit (padBits (complBits (fun i => x (W.target i))))
          (padBits (effOffset (x c) d)) (x c && x W.carryIn) (j.val + 1))) •
      ket (fun q =>
        if hq : ∃ j : Fin m, W.dirty j = q then
          x q ^^ carryBit (padBits (complBits (fun i => x (W.target i))))
            (padBits (effOffset (x c) d)) (x c && x W.carryIn) (hq.choose.val + 1)
        else x q) := by
  rw [singleCarryPhaseFixGatedGates, evalGates_append, evalGates_append, evalGates_phaseZMask_ket,
    map_smul, evalGates_complCarryXorGatedGates_ket W c tmp hc htmp_dirty htmp_target htmp_ci
      htmp_c d x htmp0, map_smul, evalGates_phaseZMask_ket, smul_smul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hex : ∃ i : Fin m, W.dirty i = W.dirty j := ⟨j, rfl⟩
  have hch : hex.choose = j := W.dirty_inj hex.choose_spec
  simp only [hex, ↓reduceDIte, hch]
  rw [phaseSign_xor_right, mul_comm (phaseSign (mask j) (x (W.dirty j))), mul_comm,
    ← mul_assoc, phaseSign_mul_self, one_mul]

/-- Gated-`carryIn` double carry-XOR phase correction (`+4` Toffolis, i.e., `4m + 2` for `m ≥ 1`).
-/
def doubleCarryPhaseFixGatedGates {N m : ℕ} (W : CarryXorWires N m) (c tmp : Fin N)
    (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d mask : Fin m → Bool) : List (BasicGate N) :=
  W.complCarryXorGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d ++
    W.singleCarryPhaseFixGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d mask

theorem gateListToffoliCount_doubleCarryPhaseFixGatedGates {N m : ℕ} (W : CarryXorWires N m)
    (c tmp : Fin N) (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d mask : Fin m → Bool) :
    gateListToffoliCount
      (W.doubleCarryPhaseFixGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d mask) =
      if m = 0 then 0 else 4 * m + 2 := by
  rw [doubleCarryPhaseFixGatedGates, gateListToffoliCount_append,
    gateListToffoliCount_complCarryXorGatedGates,
    gateListToffoliCount_singleCarryPhaseFixGatedGates]
  split_ifs <;> omega

theorem evalGates_doubleCarryPhaseFixGatedGates_ket {N m : ℕ} (W : CarryXorWires N m)
    (c tmp : Fin N) (hc : W.ctrl = some c) (htmp_dirty : ∀ i, tmp ≠ W.dirty i)
    (htmp_target : ∀ i, tmp ≠ W.target i) (htmp_ci : tmp ≠ W.carryIn) (htmp_c : tmp ≠ c)
    (d mask : Fin m → Bool) (x : Fin N → Bool) (htmp0 : x tmp = false) :
    evalGates
      (W.doubleCarryPhaseFixGatedGates c tmp hc htmp_dirty htmp_target htmp_ci htmp_c d mask)
      (ket x) =
      (∏ j : Fin m, phaseSign (mask j)
        (carryBit (padBits (complBits (fun i => x (W.target i))))
          (padBits (effOffset (x c) d)) (x c && x W.carryIn) (j.val + 1))) • ket x := by
  rw [doubleCarryPhaseFixGatedGates, evalGates_append,
    evalGates_complCarryXorGatedGates_ket W c tmp hc htmp_dirty htmp_target htmp_ci htmp_c
      d x htmp0]
  set x1 : Fin N → Bool := fun q =>
    if hq : ∃ j : Fin m, W.dirty j = q then
      x q ^^ carryBit (padBits (complBits (fun i => x (W.target i))))
        (padBits (effOffset (x c) d)) (x c && x W.carryIn) (hq.choose.val + 1)
    else x q
  have hx1_tmp : x1 tmp = false := by
    have hno : ¬∃ j : Fin m, W.dirty j = tmp := fun ⟨j, hj⟩ => htmp_dirty j hj.symm
    simp only [x1, hno, ↓reduceDIte, htmp0]
  rw [evalGates_singleCarryPhaseFixGatedGates_ket W c tmp hc htmp_dirty htmp_target htmp_ci htmp_c
    d mask x1 hx1_tmp]
  have hx1_target : (fun i : Fin m => x1 (W.target i)) = fun i => x (W.target i) := by
    funext i
    have hno : ¬∃ j : Fin m, W.dirty j = W.target i := fun ⟨j, hj⟩ => W.dirty_ne_target j i hj
    simp only [x1, hno, ↓reduceDIte]
  have hx1_c : x1 c = x c := by
    have hno : ¬∃ j : Fin m, W.dirty j = c := fun ⟨j, hj⟩ => W.ctrl_ne_dirty c hc j hj.symm
    simp only [x1, hno, ↓reduceDIte]
  have hx1_ci : x1 W.carryIn = x W.carryIn := by
    have hno : ¬∃ j : Fin m, W.dirty j = W.carryIn := fun ⟨j, hj⟩ => W.carryIn_ne_dirty j hj.symm
    simp only [x1, hno, ↓reduceDIte]
  rw [hx1_target, hx1_c, hx1_ci]
  congr 2
  funext q
  by_cases hq : ∃ j : Fin m, W.dirty j = q
  · simp only [x1, hq, ↓reduceDIte]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [x1, hq, ↓reduceDIte]

end CarryXorWires

end Papers.arxiv_2507_23079
