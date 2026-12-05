module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Kohl, "Integer Factoring with
   Unoperations", arXiv:2510.08027, https://arxiv.org/abs/2510.08027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Papers.arxiv_2510_08027.FullUnadder
public import Papers.arxiv_2510_08027.RippleCarryUnadder
public import Papers.arxiv_2510_08027.Unoperations

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Unmultiplier Circuit Construction and Exact Amplitudes

This module constructs the `(n ^ 2 + 3 * n)`-qubit quantum unmultiplier circuit from Sections 3.5
and 3.6 (Fig. `fig:UnmultBlackBox` and Fig. `fig:UnmultQCircuit`) of Paul Kohl, *Integer Factoring
with Unoperations* (`arXiv:2510.08027`), and proves its exact zero-interference closed-form
amplitude and measurement-support characterization:

- Wire layout on `unmultiplierQubits n = n ^ 2 + 3 * n` qubits (`2 * n` product/running-sum qubits
  `p`, `n` factor registers `x_0, …, x_{n - 1}` of `n` qubits each, and `n` qubits for `y`).
- Generic 1-controlled circuit lifting `ctrlCircuit` and per-stage construction
  `unmultiplierStage n i` combining `X` on `y_i`, a `y_i`-controlled `n`-bit RCU (embedded via
  `Cslib.Quantum.Circuit.mapWires`), and the `y`-QFB multi-`0`-controlled `X` gate.
- Exact deterministic backward reconstruction `unmultReconstruct` and telescoping arithmetic
  identity (`msbVal_unmultReconstruct`).
- Exact closed-form amplitude (`unmultiplierCircuit_run_apply`) and support characterization
  (`unmultiplierCircuit_measure_pos_iff`).

## Main definitions

- `Papers.arxiv_2510_08027.unmultiplierQubits`: exact qubit count `n ^ 2 + 3 * n`.
- `Papers.arxiv_2510_08027.pWire`, `Papers.arxiv_2510_08027.xWire`,
  `Papers.arxiv_2510_08027.yWire`, `Papers.arxiv_2510_08027.unmultPack`,
  `Papers.arxiv_2510_08027.unmultiplierInit`: register layout and initialization.
- `Papers.arxiv_2510_08027.readP`, `Papers.arxiv_2510_08027.readCarryIn`,
  `Papers.arxiv_2510_08027.readConst0`, `Papers.arxiv_2510_08027.readX`,
  `Papers.arxiv_2510_08027.readY`: classical readout projections.
- `Papers.arxiv_2510_08027.unmultiplierCircuit`: `(n ^ 2 + 3 * n)`-qubit quantum unmultiplier.

## Main results

- `Papers.arxiv_2510_08027.msbVal_unmultReconstruct`: exact telescoping sum identity.
- `Papers.arxiv_2510_08027.unmultiplierCircuit_run_apply`: exact closed-form amplitudes.
- `Papers.arxiv_2510_08027.unmultiplierCircuit_measure_pos_iff`: exact measurement support.
-/

public section

namespace Papers.arxiv_2510_08027

open Cslib Cslib.BitString Cslib.Quantum Matrix

/-! ### Wire Layout and Register Packing (`n ^ 2 + 3 * n` Qubits) -/

/-- Exact number of qubits `n ^ 2 + 3 * n` of the `n`-bit quantum unmultiplier circuit
(`main.tex:433`): `2 * n` product/running-sum qubits, `n ^ 2` ancilla/`x_i` qubits, and `n`
qubits for `y`. -/
@[expose] def unmultiplierQubits (n : ℕ) : ℕ :=
  n ^ 2 + 3 * n

/-- Exact polynomial qubit count `n ^ 2 + 3 * n` of the `n`-bit quantum unmultiplier
(`main.tex:433`). -/
theorem unmultiplierQubits_formula (n : ℕ) : unmultiplierQubits n = n ^ 2 + 3 * n := by
  rfl

private theorem unmult_p_lt {n : ℕ} (k : Fin (2 * n)) : k.val < unmultiplierQubits n := by
  have hk := k.isLt
  simp only [unmultiplierQubits]
  nlinarith

private theorem unmult_x_lt {n : ℕ} (i j : Fin n) :
    2 * n + i.val * n + j.val < unmultiplierQubits n := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [unmultiplierQubits]
  nlinarith

private theorem unmult_y_lt {n : ℕ} (i : Fin n) :
    2 * n + n ^ 2 + i.val < unmultiplierQubits n := by
  have hi := i.isLt
  simp only [unmultiplierQubits]
  nlinarith

/-- Product / running-sum wire `k ∈ [0, 2 * n)`. -/
def pWire (n : ℕ) (k : Fin (2 * n)) : Fin (unmultiplierQubits n) :=
  ⟨k.val, unmult_p_lt k⟩

/-- Factor register `x_i`, bit `j` wire `2 * n + i * n + j`. -/
def xWire (n : ℕ) (i j : Fin n) : Fin (unmultiplierQubits n) :=
  ⟨2 * n + i.val * n + j.val, unmult_x_lt i j⟩

/-- Factor `y` wire `2 * n + n ^ 2 + i`. -/
def yWire (n : ℕ) (i : Fin n) : Fin (unmultiplierQubits n) :=
  ⟨2 * n + n ^ 2 + i.val, unmult_y_lt i⟩

/-- Pack `(pBits, xBits, yBits)` into a basis state of the `(n ^ 2 + 3 * n)`-qubit register. -/
def unmultPack {n : ℕ} (pBits : BitString (2 * n)) (xBits : Fin n → BitString n)
    (yBits : BitString n) : Fin (unmultiplierQubits n) → Bool :=
  fun q ↦
    if hp : q.val < 2 * n then
      pBits ⟨q.val, hp⟩
    else if hx : q.val < 2 * n + n ^ 2 then
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        omega
      let off := q.val - 2 * n
      have hoff : off < n ^ 2 := by omega
      have hdiv : off / n < n := by
        rw [Nat.div_lt_iff_lt_mul hn]
        simpa [sq] using hoff
      xBits ⟨off / n, hdiv⟩ ⟨off % n, Nat.mod_lt off hn⟩
    else
      yBits ⟨q.val - (2 * n + n ^ 2), by have hq := q.isLt; simp [unmultiplierQubits] at hq; omega⟩

/-- Read the `2 * n`-bit `p` register from a basis state `z`. -/
def readP {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) : BitString (2 * n) :=
  fun k ↦ z (pWire n k)

/-- Read the carry-in bit `c_{in, x_i}` (wire `p_i`) from a final basis state `z`. -/
def readCarryIn {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) (i : Fin n) : Bool :=
  z (pWire n ⟨i.val, by omega⟩)

/-- Read the final `n`-bit `const0` register (wires `p_n, …, p_{2n - 1}`) from `z`. -/
def readConst0 {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) : BitString n :=
  fun j ↦ z (pWire n ⟨n + j.val, by omega⟩)

/-- Read the `i`-th `n`-bit factor register `x_i` from `z`. -/
def readX {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) (i : Fin n) : BitString n :=
  fun j ↦ z (xWire n i j)

/-- Read the `n`-bit factor register `y` from `z`. -/
def readY {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) : BitString n :=
  fun i ↦ z (yWire n i)

/-- Initial basis state of the `n`-bit quantum unmultiplier with product `p` encoded in `2 * n`
bits and all `x_i` and `y` registers initialized to `0` (`main.tex:410-415`). -/
def unmultiplierInit {n : ℕ} (p : ℕ) : Fin (unmultiplierQubits n) → Bool :=
  unmultPack (natToMsbBits (2 * n) p) (fun _ _ ↦ false) (fun _ ↦ false)

@[simp] theorem unmultPack_pWire {n : ℕ} (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) (k : Fin (2 * n)) :
    unmultPack pBits xBits yBits (pWire n k) = pBits k := by
  simp [unmultPack, pWire, k.isLt]

@[simp] theorem unmultPack_xWire {n : ℕ} (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) (i j : Fin n) :
    unmultPack pBits xBits yBits (xWire n i j) = xBits i j := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by have := i.isLt; omega
  have h1 : ¬(xWire n i j).val < 2 * n := by simp only [xWire]; omega
  have h2 : (xWire n i j).val < 2 * n + n ^ 2 := by
    simp only [xWire]
    have hi := i.isLt
    have hj := j.isLt
    nlinarith
  simp only [unmultPack, h1, ↓reduceDIte, h2]
  have hoff : (xWire n i j).val - 2 * n = i.val * n + j.val := by simp [xWire]; omega
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1
  · ext; simpa [hoff] using hdiv
  · ext; simpa [hoff] using hmod

@[simp] theorem unmultPack_yWire {n : ℕ} (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) (i : Fin n) :
    unmultPack pBits xBits yBits (yWire n i) = yBits i := by
  have h1 : ¬(yWire n i).val < 2 * n := by simp [yWire]; omega
  have h2 : ¬(yWire n i).val < 2 * n + n ^ 2 := by simp [yWire]
  simp only [unmultPack, h1, ↓reduceDIte, h2]
  congr 1
  ext
  simp [yWire]

@[simp] theorem readP_unmultPack {n : ℕ} (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) :
    readP (unmultPack pBits xBits yBits) = pBits :=
  funext fun k ↦ unmultPack_pWire pBits xBits yBits k

@[simp] theorem readCarryIn_unmultPack {n : ℕ} (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) (i : Fin n) :
    readCarryIn (unmultPack pBits xBits yBits) i = pBits ⟨i.val, by omega⟩ :=
  unmultPack_pWire pBits xBits yBits ⟨i.val, by omega⟩

@[simp] theorem readConst0_unmultPack {n : ℕ} (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) :
    readConst0 (unmultPack pBits xBits yBits) = fun j ↦ pBits ⟨n + j.val, by omega⟩ :=
  funext fun j ↦ unmultPack_pWire pBits xBits yBits ⟨n + j.val, by omega⟩

@[simp] theorem readX_unmultPack {n : ℕ} (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) (i : Fin n) :
    readX (unmultPack pBits xBits yBits) i = xBits i :=
  funext fun j ↦ unmultPack_xWire pBits xBits yBits i j

@[simp] theorem readY_unmultPack {n : ℕ} (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) :
    readY (unmultPack pBits xBits yBits) = yBits :=
  funext fun i ↦ unmultPack_yWire pBits xBits yBits i

@[simp] theorem readP_false (n : ℕ) :
    readP (fun _ : Fin (unmultiplierQubits n) ↦ false) = fun _ ↦ false := by
  rfl

@[simp] theorem readCarryIn_false (n : ℕ) (i : Fin n) :
    readCarryIn (fun _ : Fin (unmultiplierQubits n) ↦ false) i = false := by
  rfl

@[simp] theorem readConst0_false (n : ℕ) :
    readConst0 (fun _ : Fin (unmultiplierQubits n) ↦ false) = fun _ ↦ false := by
  rfl

@[simp] theorem readX_false (n : ℕ) (i : Fin n) :
    readX (fun _ : Fin (unmultiplierQubits n) ↦ false) i = fun _ ↦ false := by
  rfl

@[simp] theorem readX_false_fun (n : ℕ) :
    readX (fun _ : Fin (unmultiplierQubits n) ↦ false) = fun _ _ ↦ false := by
  rfl

@[simp] theorem readY_false (n : ℕ) :
    readY (fun _ : Fin (unmultiplierQubits n) ↦ false) = fun _ ↦ false := by
  rfl

/-- `readCarryIn z i` equals `readP z ⟨i.val, _⟩`. -/
theorem readCarryIn_eq_readP {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) (i : Fin n) :
    readCarryIn z i = readP z ⟨i.val, by omega⟩ := by
  rfl

/-- `readConst0 z j` equals `readP z ⟨n + j.val, _⟩`. -/
theorem readConst0_eq_readP {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) (j : Fin n) :
    readConst0 z j = readP z ⟨n + j.val, by omega⟩ := by
  rfl

/-- All-false packed state equals `fun _ ↦ false`. -/
@[simp] theorem unmultPack_false (n : ℕ) :
    unmultPack (fun _ : Fin (2 * n) ↦ false) (fun _ _ ↦ false) (fun _ : Fin n ↦ false) =
      fun _ ↦ false := by
  funext q
  simp [unmultPack]

/-- Initial state on `p = 0` is the all-zero basis state. -/
@[simp] theorem unmultiplierInit_zero (n : ℕ) :
    unmultiplierInit (n := n) 0 = fun _ ↦ false := by
  simp [unmultiplierInit]

/-- Unpacking and repacking any `(n ^ 2 + 3 * n)`-qubit register state recovers `z`. -/
theorem unmultPack_unpack {n : ℕ} (z : Fin (unmultiplierQubits n) → Bool) :
    unmultPack (readP z) (readX z) (readY z) = z := by
  funext q
  simp only [unmultPack, readP, readX, readY]
  split_ifs with hp hx
  · congr 1
  · congr 1
    ext
    simp only [xWire]
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      omega
    have hdm := Nat.div_add_mod (q.val - 2 * n) n
    rw [mul_comm] at hdm
    omega
  · congr 1
    ext
    simp only [yWire]
    omega

/-- `unmultPack` is injective in all three register components. -/
theorem unmultPack_injective {n : ℕ} {p₁ p₂ : BitString (2 * n)}
    {x₁ x₂ : Fin n → BitString n} {y₁ y₂ : BitString n}
    (h : unmultPack p₁ x₁ y₁ = unmultPack p₂ x₂ y₂) :
    p₁ = p₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨funext fun k ↦ ?_, funext fun i ↦ funext fun j ↦ ?_, funext fun i ↦ ?_⟩
  · simpa using congrFun h (pWire n k)
  · simpa using congrFun h (xWire n i j)
  · simpa using congrFun h (yWire n i)

/-! ### Controlled Circuits and the `n`-Bit Quantum Unmultiplier Construction -/

private def ctrlLiftEmb {k m : ℕ} (w : Fin k ↪ Fin m) : Fin (1 + k) ↪ Fin (m + 1) :=
  ⟨fun i ↦ if h : i.val = 0 then 0 else (w ⟨i.val - 1, by omega⟩).succ,
    by
      intro a b hab
      dsimp only at hab
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (ha.trans hb.symm)
      · exfalso
        simp only [ha, hb, ↓reduceDIte] at hab
        exact Fin.succ_ne_zero _ hab.symm
      · exfalso
        simp only [ha, hb, ↓reduceDIte] at hab
        exact Fin.succ_ne_zero _ hab
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hw : w ⟨a.val - 1, by omega⟩ = w ⟨b.val - 1, by omega⟩ := Fin.succ_injective _ hab
        have hidx := congrArg Fin.val (w.injective hw)
        exact Fin.ext (by dsimp at hidx; omega)⟩

private theorem ctrlLiftEmb_apply {k m : ℕ} (w : Fin k ↪ Fin m) (i : Fin (1 + k)) :
    ctrlLiftEmb w i = if h : i.val = 0 then 0 else (w ⟨i.val - 1, by omega⟩).succ := by
  rfl

/-- Lift a placed gate `g` on `m` qubits to a `1`-controlled placed gate on `m + 1` qubits with
control qubit `0` active on `|1⟩`. -/
noncomputable def ctrlPlacedGate {m : ℕ} (g : PlacedGate m) : PlacedGate (m + 1) :=
  ⟨1 + g.arity, multiCtrlGate ![true] g.gate, ctrlLiftEmb g.wires⟩

/-- Lift a quantum circuit `C` on `m` qubits to a `1`-controlled circuit on `m + 1` qubits with
control qubit `0` active on `|1⟩`. -/
noncomputable def ctrlCircuit {m : ℕ} (C : Circuit m) : Circuit (m + 1) :=
  C.map ctrlPlacedGate

private theorem ctrlPlacedGate_matrix_true {m : ℕ} (g : PlacedGate m) (b : Bool)
    (y x : Fin m → Bool) :
    ((ctrlPlacedGate g).matrix : Matrix _ _ ℂ)
      (Fin.cons (α := fun _ ↦ Bool) b y) (Fin.cons (α := fun _ ↦ Bool) true x) =
    if b = true then (g.matrix : Matrix _ _ ℂ) y x else 0 := by
  rw [ctrlPlacedGate, PlacedGate.matrix_apply, PlacedGate.matrix_apply]
  have hcomp_fst : ∀ (c : Bool) (u : Fin m → Bool),
      BitString.fstBits (a := 1) (b := g.arity)
        (Fin.cons (α := fun _ ↦ Bool) c u ∘ ctrlLiftEmb g.wires) = ![c] := by
    intro c u
    funext i
    fin_cases i
    simp [BitString.fstBits_apply, ctrlLiftEmb_apply]
  have hcomp_snd : ∀ (c : Bool) (u : Fin m → Bool),
      BitString.sndBits (a := 1) (b := g.arity)
        (Fin.cons (α := fun _ ↦ Bool) c u ∘ ctrlLiftEmb g.wires) = u ∘ g.wires := by
    intro c u
    funext i
    simp only [BitString.sndBits_apply, Function.comp_apply, ctrlLiftEmb_apply, Fin.val_natAdd]
    have hne : ¬1 + i.val = 0 := by omega
    rw [dite_eq_right hne]
    have hsub : (⟨1 + i.val - 1, by omega⟩ : Fin g.arity) = i := Fin.ext (by dsimp; omega)
    rw [hsub, Fin.cons_succ]
  have hoff_iff :
      (∀ j : Fin (m + 1), (¬∃ i : Fin (1 + g.arity), ctrlLiftEmb g.wires i = j) →
        Fin.cons (α := fun _ ↦ Bool) b y j = Fin.cons (α := fun _ ↦ Bool) true x j) ↔
      (∀ j : Fin m, (¬∃ i : Fin g.arity, g.wires i = j) → y j = x j) := by
    constructor
    · intro h j hj
      have hnot : ¬∃ i : Fin (1 + g.arity), ctrlLiftEmb g.wires i = j.succ := by
        rintro ⟨i, hi⟩
        rw [ctrlLiftEmb_apply] at hi
        by_cases hi0 : i.val = 0
        · rw [dite_eq_left hi0] at hi
          exact Fin.succ_ne_zero j hi.symm
        · rw [dite_eq_right hi0] at hi
          exact hj ⟨⟨i.val - 1, by omega⟩, Fin.succ_injective _ hi⟩
      simpa using h j.succ hnot
    · intro h j hj
      cases j using Fin.cases with
      | zero =>
        exfalso
        exact hj ⟨0, by simp [ctrlLiftEmb_apply]⟩
      | succ j =>
        have hnot : ¬∃ i : Fin g.arity, g.wires i = j := by
          rintro ⟨i, hi⟩
          refine hj ⟨⟨1 + i.val, by omega⟩, ?_⟩
          rw [ctrlLiftEmb_apply]
          have hne : ¬1 + i.val = 0 := by omega
          rw [dite_eq_right hne]
          have hsub : (⟨1 + i.val - 1, by omega⟩ : Fin g.arity) = i := Fin.ext (by dsimp; omega)
          rw [hsub, hi]
        simpa using h j hnot
  rw [if_congr hoff_iff rfl rfl]
  by_cases hoff : ∀ j : Fin m, (¬∃ i : Fin g.arity, g.wires i = j) → y j = x j
  · rw [ite_eq_left hoff, ite_eq_left hoff]
    change (multiCtrlGate ![true] g.gate : Matrix _ _ ℂ)
        (Fin.cons (α := fun _ ↦ Bool) b y ∘ ctrlLiftEmb g.wires)
        (Fin.cons (α := fun _ ↦ Bool) true x ∘ ctrlLiftEmb g.wires) = _
    rw [multiCtrlGate_apply_hit ![true] g.gate _ _ (hcomp_fst true x),
      hcomp_fst, hcomp_snd, hcomp_snd]
    cases b <;> simp
  · rw [ite_eq_right hoff, ite_eq_right hoff]
    cases b <;> simp

private def consBoolEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun z := (z 0, Fin.tail z)
  invFun p := Fin.cons (α := fun _ ↦ Bool) p.1 p.2
  left_inv z := Fin.cons_self_tail z
  right_inv p := Prod.ext (by simp) (by simp)

/-- When the control qubit `0` is `|1⟩`, `ctrlCircuit C` acts identically to `C` on the remaining
`m` qubits and preserves the control qubit as `|1⟩`. -/
theorem ctrlCircuit_matrix_true {m : ℕ} (C : Circuit m) (b : Bool) (y x : Fin m → Bool) :
    ((ctrlCircuit C).matrix : Matrix _ _ ℂ)
      (Fin.cons (α := fun _ ↦ Bool) b y) (Fin.cons (α := fun _ ↦ Bool) true x) =
    if b = true then (C.matrix : Matrix _ _ ℂ) y x else 0 := by
  induction C generalizing b y x with
  | nil =>
    simp only [ctrlCircuit, List.map_nil, Circuit.matrix_nil, OneMemClass.coe_one,
      Matrix.one_apply]
    have hiff : Fin.cons (α := fun _ ↦ Bool) b y = Fin.cons (α := fun _ ↦ Bool) true x ↔
        b = true ∧ y = x := by
      constructor
      · intro h
        exact ⟨by simpa using congrFun h 0, funext fun i ↦ by simpa using congrFun h i.succ⟩
      · rintro ⟨rfl, rfl⟩; rfl
    cases b <;> simp [hiff]
  | cons g C ih =>
    have hcons : ctrlCircuit (g :: C) = ctrlPlacedGate g :: ctrlCircuit C := rfl
    rw [hcons, Circuit.matrix_cons, Circuit.matrix_cons]
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    have hsum :
        ∑ z : Fin (m + 1) → Bool,
          ((ctrlCircuit C).matrix : Matrix _ _ ℂ) (Fin.cons (α := fun _ ↦ Bool) b y) z *
            ((ctrlPlacedGate g).matrix : Matrix _ _ ℂ) z (Fin.cons (α := fun _ ↦ Bool) true x) =
        ∑ p : Bool × (Fin m → Bool),
          ((ctrlCircuit C).matrix : Matrix _ _ ℂ) (Fin.cons (α := fun _ ↦ Bool) b y)
              (Fin.cons (α := fun _ ↦ Bool) p.1 p.2) *
            ((ctrlPlacedGate g).matrix : Matrix _ _ ℂ) (Fin.cons (α := fun _ ↦ Bool) p.1 p.2)
              (Fin.cons (α := fun _ ↦ Bool) true x) := by
      rw [Fintype.sum_equiv (consBoolEquiv m) _
        (fun p ↦ ((ctrlCircuit C).matrix : Matrix _ _ ℂ) (Fin.cons (α := fun _ ↦ Bool) b y)
            (Fin.cons (α := fun _ ↦ Bool) p.1 p.2) *
          ((ctrlPlacedGate g).matrix : Matrix _ _ ℂ) (Fin.cons (α := fun _ ↦ Bool) p.1 p.2)
            (Fin.cons (α := fun _ ↦ Bool) true x))]
      intro z
      have hback : Fin.cons (α := fun _ ↦ Bool) (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
      change _ = ((ctrlCircuit C).matrix : Matrix _ _ ℂ) (Fin.cons (α := fun _ ↦ Bool) b y)
          (Fin.cons (α := fun _ ↦ Bool) (z 0) (Fin.tail z)) *
        ((ctrlPlacedGate g).matrix : Matrix _ _ ℂ)
          (Fin.cons (α := fun _ ↦ Bool) (z 0) (Fin.tail z)) (Fin.cons (α := fun _ ↦ Bool) true x)
      rw [hback]
    rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ctrlPlacedGate_matrix_true, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero,
      Finset.sum_const_zero, ih]
    cases b
    · simp
    · simp

private def singleWireEmb {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ q, fun a b _ ↦ by fin_cases a; fin_cases b; rfl⟩

private theorem singleWireEmb_apply {N : ℕ} (q : Fin N) (i : Fin 1) :
    singleWireEmb q i = q := by
  rfl

/-- Step 1 of stage `i`: apply `X` gate to `y_i` (`main.tex:413`). -/
noncomputable def stageSetY (n : ℕ) (i : Fin n) : PlacedGate (unmultiplierQubits n) :=
  ⟨1, Gate.not, singleWireEmb (yWire n i)⟩

/-- Wire embedding for the controlled `n`-bit RCU at stage `i`:
qubit `0` is control `y_i`, qubit `1` is carry `p_i`, qubits `2 .. n + 1` are sum wires
`p_{i + 1} .. p_{i + n}`, and qubits `n + 2 .. 2n + 1` are ancilla wires `x_{i, 0} .. x_{i, n - 1}`
(`main.tex:401-413`). -/
def stageRcuWires (n : ℕ) (i : Fin n) : Fin ((2 * n + 1) + 1) ↪ Fin (unmultiplierQubits n) :=
  ⟨fun t ↦
    if h0 : t.val = 0 then yWire n i
    else if h1 : t.val = 1 then pWire n ⟨i.val, by omega⟩
    else if h2 : t.val < 2 + n then pWire n ⟨i.val + 1 + (t.val - 2), by omega⟩
    else xWire n i ⟨t.val - (2 + n), by omega⟩,
    by
      intro a b hab
      dsimp only at hab
      have hne_yp : ∀ k, yWire n i ≠ pWire n k := fun k h ↦ by
        have hv := congrArg Fin.val h; simp [yWire, pWire] at hv; omega
      have hne_yx : ∀ j, yWire n i ≠ xWire n i j := fun j h ↦ by
        have hv := congrArg Fin.val h; simp [yWire, xWire] at hv; nlinarith [i.isLt, j.isLt]
      have hne_px : ∀ k j, pWire n k ≠ xWire n i j := fun k j h ↦ by
        have hv := congrArg Fin.val h; simp [pWire, xWire] at hv; omega
      split_ifs at hab with ha0 hb0 hb1 hb2 ha1 hb0' hb1' hb2' ha2 hb0'' hb1'' hb2''
      · exact Fin.ext (by omega)
      · exact absurd hab (hne_yp _)
      · exact absurd hab (hne_yp _)
      · exact absurd hab (hne_yx _)
      · exact absurd hab.symm (hne_yp _)
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hab; simp [pWire] at hv; omega
      · exact absurd hab (hne_px _ _)
      · exact absurd hab.symm (hne_yp _)
      · have hv := congrArg Fin.val hab; simp [pWire] at hv; omega
      · have hv := congrArg Fin.val hab; simp [pWire] at hv; exact Fin.ext (by omega)
      · exact absurd hab (hne_px _ _)
      · exact absurd hab.symm (hne_yx _)
      · exact absurd hab.symm (hne_px _ _)
      · exact absurd hab.symm (hne_px _ _)
      · have hv := congrArg Fin.val hab; simp [xWire] at hv; exact Fin.ext (by omega)⟩

private theorem stageRcuWires_apply (n : ℕ) (i : Fin n) (t : Fin ((2 * n + 1) + 1)) :
    stageRcuWires n i t =
      if h0 : t.val = 0 then yWire n i
      else if h1 : t.val = 1 then pWire n ⟨i.val, by omega⟩
      else if h2 : t.val < 2 + n then pWire n ⟨i.val + 1 + (t.val - 2), by omega⟩
      else xWire n i ⟨t.val - (2 + n), by omega⟩ := by
  rfl

/-- Step 2 of stage `i`: controlled `n`-bit RCU embedded via `Cslib.Quantum.Circuit.mapWires`. -/
noncomputable def stageRcuCircuit (n : ℕ) (i : Fin n) : Circuit (unmultiplierQubits n) :=
  Circuit.mapWires (stageRcuWires n i) (ctrlCircuit (rcuCircuit n))

/-- Wire embedding for the `y`-QFB multi-`0`-controlled `X` gate at stage `i`:
controls are `x_{i, 0}, …, x_{i, n - 1}` and target is `y_i` (`main.tex:413`). -/
def stageQfbWires (n : ℕ) (i : Fin n) : Fin (n + 1) ↪ Fin (unmultiplierQubits n) :=
  ⟨fun t ↦
    if h : t.val < n then xWire n i ⟨t.val, h⟩ else yWire n i,
    by
      intro a b hab
      dsimp only at hab
      split_ifs at hab with ha hb
      · have hv := congrArg Fin.val hab; simp only [xWire] at hv; exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hab; simp [xWire, yWire] at hv; nlinarith [i.isLt]
      · have hv := congrArg Fin.val hab; simp [xWire, yWire] at hv; nlinarith [i.isLt]
      · exact Fin.ext (by omega)⟩

private theorem stageQfbWires_apply (n : ℕ) (i : Fin n) (t : Fin (n + 1)) :
    stageQfbWires n i t = if h : t.val < n then xWire n i ⟨t.val, h⟩ else yWire n i := by
  rfl

/-- Step 3 of stage `i`: `y`-QFB multi-`0`-controlled `X` gate flipping `y_i` back to `0` iff all
`n` bits of `x_i` are `0` (`main.tex:413`). -/
noncomputable def stageQfbGate (n : ℕ) (i : Fin n) : PlacedGate (unmultiplierQubits n) :=
  ⟨n + 1, multiCtrlGate (fun _ : Fin n ↦ false) Gate.not, stageQfbWires n i⟩

/-- Complete stage `i` of the `n`-bit quantum unmultiplier: set `y_i := 1`, apply the
`y_i`-controlled `n`-bit RCU, and apply `y`-QFB (`main.tex:408-416`). -/
noncomputable def unmultiplierStage (n : ℕ) (i : Fin n) : Circuit (unmultiplierQubits n) :=
  [stageSetY n i] ++ stageRcuCircuit n i ++ [stageQfbGate n i]

/-- The `(n ^ 2 + 3 * n)`-qubit quantum unmultiplier circuit consisting of `n` sequential RCU +
`y`-QFB stages (`main.tex`, Sections 3.5–3.6, Fig. `fig:UnmultQCircuit`). -/
noncomputable def unmultiplierCircuit (n : ℕ) : Circuit (unmultiplierQubits n) :=
  (List.finRange n).flatMap (unmultiplierStage n)

/-! ### Exact Backward Reconstruction and Zero-Interference Amplitude Formula -/

/-- Extract the `n`-bit sub-register `p_{i + 1}, …, p_{i + n}` from `pBits : BitString (2 * n)`. -/
def sliceB {n : ℕ} (i : Fin n) (pBits : BitString (2 * n)) : BitString n :=
  fun j ↦ pBits ⟨i.val + 1 + j.val, by omega⟩

/-- Deterministic backward step inverting stage `i`: replaces bits `i, i + 1, …, i + n` of `pCur`
with the `(n + 1)`-bit binary encoding of `msbVal a + msbVal (sliceB i pCur) + pCur i`. -/
def unmultBackStep {n : ℕ} (i : Fin n) (pCur : BitString (2 * n)) (a : BitString n) :
    BitString (2 * n) :=
  let s := msbVal a + msbVal (sliceB i pCur) + (pCur ⟨i.val, by omega⟩).toNat
  let sBits := natToMsbBits (n + 1) s
  fun k ↦
    if h : i.val ≤ k.val ∧ k.val ≤ i.val + n then
      sBits ⟨k.val - i.val, by omega⟩
    else pCur k

/-- Deterministic `k`-stage backward reconstruction of the initial `2 * n`-bit `p` register from
the state `(pOut, xOut)` after `k` stages (`k ≤ n`). -/
def unmultReconstruct {n : ℕ} :
    (k : ℕ) → k ≤ n → BitString (2 * n) → (Fin n → BitString n) → BitString (2 * n)
  | 0, _, pOut, _ => pOut
  | k + 1, hk, pOut, xOut =>
    let i : Fin n := ⟨k, hk⟩
    unmultReconstruct k (Nat.le_of_succ_le hk) (unmultBackStep i pOut (xOut i)) xOut

/-- Total carry-mismatch count along the unique backward path of `(pOut, xOut)` through the first
`k` unmultiplier stages (`k ≤ n`). -/
def unmultMismatchCount {n : ℕ} :
    (k : ℕ) → k ≤ n → BitString (2 * n) → (Fin n → BitString n) → ℕ
  | 0, _, _, _ => 0
  | k + 1, hk, pOut, xOut =>
    let i : Fin n := ⟨k, hk⟩
    rcaMismatchCount (xOut i) (sliceB i pOut) (pOut ⟨k, by omega⟩) +
      unmultMismatchCount k (Nat.le_of_succ_le hk) (unmultBackStep i pOut (xOut i)) xOut

/-- On all-zero registers, `unmultMismatchCount` is `0`. -/
@[simp] theorem unmultMismatchCount_false {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    unmultMismatchCount k hk (fun _ ↦ false) (fun _ _ ↦ false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    have hslice : sliceB ⟨k, hk⟩ (fun _ : Fin (2 * n) ↦ false) = fun _ ↦ false := rfl
    have hback : unmultBackStep ⟨k, hk⟩ (fun _ ↦ false) (fun _ ↦ false) = fun _ ↦ false := by
      funext j
      simp only [unmultBackStep, hslice, msbVal_false, Bool.toNat_false, add_zero,
        natToMsbBits_zero]
      split_ifs <;> rfl
    simp only [unmultMismatchCount, hslice, rcaMismatchCount_false, hback, zero_add]
    exact ihk (Nat.le_of_succ_le hk)

private def suffixVal {n : ℕ} (m : ℕ) (_hm : m ≤ n) (q : BitString (2 * n)) : ℕ :=
  msbVal (fun j : Fin (2 * n - m) ↦ q ⟨m + j.val, by omega⟩)

private theorem suffixVal_zero {n : ℕ} (q : BitString (2 * n)) :
    suffixVal 0 (Nat.zero_le n) q = msbVal q := by
  have heq : (fun j : Fin (2 * n - 0) ↦ q ⟨0 + j.val, by omega⟩) =
      q ∘ Fin.cast (by omega) := by
    funext j; congr 1; ext; simp
  rw [suffixVal, heq, msbVal_comp_cast]

private theorem suffixVal_n {n : ℕ} (q : BitString (2 * n)) :
    suffixVal n le_rfl q = msbVal (fun j : Fin n ↦ q ⟨n + j.val, by omega⟩) := by
  have heq : (fun j : Fin (2 * n - n) ↦ q ⟨n + j.val, by omega⟩) =
      (fun j : Fin n ↦ q ⟨n + j.val, by omega⟩) ∘ Fin.cast (by omega) := by
    funext j; rfl
  rw [suffixVal, heq, msbVal_comp_cast]

private theorem suffixVal_unmultBackStep {n : ℕ} (i : Fin n) (pCur : BitString (2 * n))
    (a : BitString n) :
    suffixVal i.val (Nat.le_of_lt i.isLt) (unmultBackStep i pCur a) =
      2 ^ (n - 1 - i.val) * (msbVal a + (pCur ⟨i.val, by omega⟩).toNat) +
        suffixVal (i.val + 1) (Nat.succ_le_of_lt i.isLt) pCur := by
  let S := msbVal a + msbVal (sliceB i pCur) + (pCur ⟨i.val, by omega⟩).toNat
  have hSlt : S < 2 ^ (n + 1) := by
    have ha := msbVal_lt a
    have hb := msbVal_lt (sliceB i pCur)
    have hc : (pCur ⟨i.val, by omega⟩).toNat ≤ 1 := by cases pCur ⟨i.val, by omega⟩ <;> decide
    rw [pow_succ]
    omega
  let tailLen := n - 1 - i.val
  let tailBits : BitString tailLen := fun j ↦ pCur ⟨i.val + n + 1 + j.val, by omega⟩
  have hlen1 : 2 * n - i.val = (n + 1) + tailLen := by omega
  have hlen2 : 2 * n - (i.val + 1) = n + tailLen := by omega
  have hsplit1 :
      (fun j : Fin (2 * n - i.val) ↦ unmultBackStep i pCur a ⟨i.val + j.val, by omega⟩) =
      (Fin.append (natToMsbBits (n + 1) S) tailBits) ∘ Fin.cast hlen1 := by
    funext j
    simp only [Function.comp_apply, unmultBackStep]
    by_cases hj : j.val < n + 1
    · have hcond : i.val ≤ i.val + j.val ∧ i.val + j.val ≤ i.val + n := by omega
      rw [dite_eq_left hcond]
      have hcast : Fin.cast hlen1 j = Fin.castAdd tailLen ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hcast, Fin.append_left]
      congr 1; ext; simp
    · have hcond : ¬(i.val ≤ i.val + j.val ∧ i.val + j.val ≤ i.val + n) := by omega
      rw [dite_eq_right hcond]
      have hcast : Fin.cast hlen1 j = Fin.natAdd (n + 1) ⟨j.val - (n + 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hcast, Fin.append_right]
      simp only [tailBits]
      congr 1; ext; dsimp; omega
  have hsplit2 :
      (fun j : Fin (2 * n - (i.val + 1)) ↦ pCur ⟨i.val + 1 + j.val, by omega⟩) =
      (Fin.append (sliceB i pCur) tailBits) ∘ Fin.cast hlen2 := by
    funext j
    simp only [Function.comp_apply]
    by_cases hj : j.val < n
    · have hcast : Fin.cast hlen2 j = Fin.castAdd tailLen ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hcast, Fin.append_left]
      rfl
    · have hcast : Fin.cast hlen2 j = Fin.natAdd n ⟨j.val - n, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hcast, Fin.append_right]
      simp only [tailBits]
      congr 1; ext; dsimp; omega
  rw [suffixVal, hsplit1, msbVal_comp_cast, msbVal_append, msbVal_natToMsbBits_of_lt hSlt,
    suffixVal, hsplit2, msbVal_comp_cast, msbVal_append]
  dsimp only [S, tailLen]
  ring

private theorem suffixVal_unmultReconstruct {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (pOut : BitString (2 * n)) (xOut : Fin n → BitString n) :
    msbVal (unmultReconstruct k hk pOut xOut) =
      (∑ i : Fin k, 2 ^ (n - 1 - i.val) *
        (msbVal (xOut ⟨i.val, by omega⟩) + (pOut ⟨i.val, by omega⟩).toNat)) +
      suffixVal k hk pOut := by
  induction k generalizing pOut with
  | zero =>
    simp [unmultReconstruct, suffixVal_zero]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [unmultReconstruct, ih hk' (unmultBackStep i pOut (xOut i)), Fin.sum_univ_castSucc]
    have hsum_eq :
        ∑ j : Fin k, 2 ^ (n - 1 - j.val) *
          (msbVal (xOut ⟨j.val, by omega⟩) +
            (unmultBackStep i pOut (xOut i) ⟨j.val, by omega⟩).toNat) =
        ∑ j : Fin k, 2 ^ (n - 1 - j.val) *
          (msbVal (xOut ⟨j.val, by omega⟩) + (pOut ⟨j.val, by omega⟩).toNat) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcond : ¬(i.val ≤ j.val ∧ j.val ≤ i.val + n) := by
        have hj := j.isLt; dsimp only [i]; omega
      simp [unmultBackStep, hcond]
    rw [hsum_eq, suffixVal_unmultBackStep i pOut (xOut i)]
    simp only [Fin.val_castSucc, Fin.val_last, i]
    ring

/-- Exact telescoping arithmetic identity for full backward reconstruction:
`msbVal (unmultReconstruct n le_rfl pOut xOut) =
  ∑ i, 2 ^ (n - 1 - i) * (msbVal (xOut i) + pOut i) + msbVal (const0)`. -/
theorem msbVal_unmultReconstruct {n : ℕ} (pOut : BitString (2 * n)) (xOut : Fin n → BitString n) :
    msbVal (unmultReconstruct n le_rfl pOut xOut) =
      (∑ i : Fin n, 2 ^ (n - 1 - i.val) *
        (msbVal (xOut i) + (pOut ⟨i.val, by omega⟩).toNat)) +
      msbVal (fun j : Fin n ↦ pOut ⟨n + j.val, by omega⟩) := by
  simpa [suffixVal_n] using suffixVal_unmultReconstruct n le_rfl pOut xOut

private theorem stageSetY_eval_ket {n : ℕ} (i : Fin n) (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) :
    (stageSetY n i).eval (ket (unmultPack pBits xBits yBits)) =
      ket (unmultPack pBits xBits (Function.update yBits i (!(yBits i)))) := by
  ext z
  rw [PlacedGate.eval_ket_apply, stageSetY, PlacedGate.matrix_apply, ket_apply, Gate.not_apply]
  rw [← unmultPack_unpack z]
  have hagree :
      (∀ q : Fin (unmultiplierQubits n), (¬∃ t : Fin 1, singleWireEmb (yWire n i) t = q) →
        unmultPack (readP z) (readX z) (readY z) q = unmultPack pBits xBits yBits q) ↔
      readP z = pBits ∧ readX z = xBits ∧ ∀ j : Fin n, j ≠ i → readY z j = yBits j := by
    constructor
    · intro h
      refine ⟨funext fun k ↦ ?_, funext fun r ↦ funext fun s ↦ ?_, fun j hji ↦ ?_⟩
      · have hnot : ¬∃ t : Fin 1, singleWireEmb (yWire n i) t = pWire n k := by
          rintro ⟨t, ht⟩
          have hv := congrArg Fin.val ht
          simp [singleWireEmb_apply, yWire, pWire] at hv; omega
        simpa using h (pWire n k) hnot
      · have hnot : ¬∃ t : Fin 1, singleWireEmb (yWire n i) t = xWire n r s := by
          rintro ⟨t, ht⟩
          have hv := congrArg Fin.val ht
          simp [singleWireEmb_apply, yWire, xWire] at hv
          nlinarith [r.isLt, s.isLt]
        simpa using h (xWire n r s) hnot
      · have hnot : ¬∃ t : Fin 1, singleWireEmb (yWire n i) t = yWire n j := by
          rintro ⟨t, ht⟩
          have hv := congrArg Fin.val ht
          simp [singleWireEmb_apply, yWire] at hv
          exact hji (Fin.ext hv.symm)
        simpa using h (yWire n j) hnot
    · rintro ⟨hp, hx, hy⟩ q hq
      have hne : q ≠ yWire n i := fun heq ↦ hq ⟨0, heq.symm⟩
      simp only [unmultPack]
      split_ifs with h1 h2
      · exact congrFun hp ⟨q.val, h1⟩
      · exact congrFun (congrFun hx _) _
      · have hji : (⟨q.val - (2 * n + n ^ 2), by
            have := q.isLt; simp [unmultiplierQubits] at this; omega⟩ : Fin n) ≠ i := by
          intro heq
          apply hne
          ext
          have hv := congrArg Fin.val heq
          simp only [yWire] at hv ⊢
          omega
        exact hy _ hji
  have hbit :
      (unmultPack (readP z) (readX z) (readY z) ∘ singleWireEmb (yWire n i) =
        fun _ : Fin 1 ↦ !(unmultPack pBits xBits yBits ∘ singleWireEmb (yWire n i)) 0) ↔
      readY z i = !(yBits i) := by
    simp [funext_iff, singleWireEmb_apply]
  have hpack :
      unmultPack (readP z) (readX z) (readY z) =
        unmultPack pBits xBits (Function.update yBits i (!(yBits i))) ↔
      readP z = pBits ∧ readX z = xBits ∧
        (∀ j : Fin n, j ≠ i → readY z j = yBits j) ∧ readY z i = !(yBits i) := by
    constructor
    · intro h
      obtain ⟨hp, hx, hy⟩ := unmultPack_injective h
      exact ⟨hp, hx, fun j hji ↦ by rw [hy, Function.update_of_ne hji],
        by rw [hy, Function.update_self]⟩
    · rintro ⟨hp, hx, hyne, hyi⟩
      rw [hp, hx]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simpa using hyi
      · simp [hji, hyne j hji]
  rw [if_congr hagree rfl rfl, if_congr hbit rfl rfl, if_congr hpack rfl rfl]
  by_cases h1 : readP z = pBits ∧ readX z = xBits ∧ ∀ j : Fin n, j ≠ i → readY z j = yBits j
  · by_cases h2 : readY z i = !(yBits i)
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h2⟩]
    · have hne : ¬(readP z = pBits ∧ readX z = xBits ∧
          (∀ j : Fin n, j ≠ i → readY z j = yBits j) ∧ readY z i = !(yBits i)) :=
        fun h ↦ h2 h.2.2.2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hne]
  · have hne : ¬(readP z = pBits ∧ readX z = xBits ∧
        (∀ j : Fin n, j ≠ i → readY z j = yBits j) ∧ readY z i = !(yBits i)) :=
      fun h ↦ h1 ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right h1, ite_eq_right hne]

private theorem stageQfbGate_eval_ket {n : ℕ} (i : Fin n) (pBits : BitString (2 * n))
    (xBits : Fin n → BitString n) (yBits : BitString n) (hyi : yBits i = true) :
    (stageQfbGate n i).eval (ket (unmultPack pBits xBits yBits)) =
      ket (unmultPack pBits xBits (Function.update yBits i (decide (msbVal (xBits i) ≠ 0)))) := by
  have hfst : BitString.fstBits (a := n) (b := 1)
      (unmultPack pBits xBits yBits ∘ stageQfbWires n i) = xBits i := by
    funext j
    simp only [BitString.fstBits_apply, Function.comp_apply, stageQfbWires_apply,
      Fin.val_castAdd, j.isLt, ↓reduceDIte, unmultPack_xWire]
  by_cases hzero : msbVal (xBits i) = 0
  · have hpat : BitString.fstBits (a := n) (b := 1)
        (unmultPack pBits xBits yBits ∘ stageQfbWires n i) = (fun _ : Fin n ↦ false) := by
      rw [hfst]
      exact (msbVal_eq_zero_iff (xBits i)).mp hzero
    rw [stageQfbGate, placedGate_eval_multiCtrlNot_ket_hit _ _ _ hpat]
    congr 1
    have hlast : stageQfbWires n i (Fin.last n) = yWire n i := by
      simp only [stageQfbWires_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    rw [hlast, unmultPack_yWire, hyi, Bool.not_true]
    have hdec : decide (msbVal (xBits i) ≠ 0) = false := by simp [hzero]
    rw [hdec]
    rw [← unmultPack_unpack (Function.update (unmultPack pBits xBits yBits) (yWire n i) false)]
    congr 1
    · funext k
      have hne : pWire n k ≠ yWire n i := fun h ↦ by
        have hv := congrArg Fin.val h; simp [pWire, yWire] at hv; omega
      simp [readP, Function.update_of_ne hne]
    · funext r j
      have hne : xWire n r j ≠ yWire n i := fun h ↦ by
        have hv := congrArg Fin.val h; simp [xWire, yWire] at hv; nlinarith [r.isLt, j.isLt]
      simp [readX, Function.update_of_ne hne]
    · funext j
      by_cases hji : j = i
      · subst hji; simp [readY]
      · have hne : yWire n j ≠ yWire n i := fun h ↦ hji (Fin.ext (by
          have hv := congrArg Fin.val h; simp only [yWire] at hv; omega))
        simp [readY, hji, Function.update_of_ne hne]
  · have hpat : BitString.fstBits (a := n) (b := 1)
        (unmultPack pBits xBits yBits ∘ stageQfbWires n i) ≠ (fun _ : Fin n ↦ false) := by
      rw [hfst]
      intro h
      exact hzero ((msbVal_eq_zero_iff (xBits i)).mpr h)
    rw [stageQfbGate, placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ hpat]
    have hdec : decide (msbVal (xBits i) ≠ 0) = true := by simp [hzero]
    rw [hdec, ← hyi, Function.update_eq_self]

private theorem stageRcuCircuit_matrix_apply {n : ℕ} (i : Fin n)
    (pOut pIn : BitString (2 * n)) (xOut xIn : Fin n → BitString n) (yOut yIn : BitString n)
    (hyIn : yIn i = true) (hxIn : xIn i = fun _ ↦ false) :
    ((stageRcuCircuit n i).matrix : Matrix _ _ ℂ)
      (unmultPack pOut xOut yOut) (unmultPack pIn xIn yIn) =
    if yOut = yIn ∧ (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧ pIn = unmultBackStep i pOut (xOut i)
    then (((Real.sqrt 3)⁻¹ : ℝ) ^
      rcaMismatchCount (xOut i) (sliceB i pOut) (pOut ⟨i.val, by omega⟩) : ℂ)
    else 0 := by
  rw [stageRcuCircuit, Circuit.matrix_mapWires]
  have hcomp_in : unmultPack pIn xIn yIn ∘ stageRcuWires n i =
      Fin.cons (α := fun _ ↦ Bool) true (rcuInput (pIn ⟨i.val, by omega⟩) (sliceB i pIn)) := by
    funext t
    cases t using Fin.cases with
    | zero =>
      simp [stageRcuWires_apply, hyIn]
    | succ t =>
      simp only [Function.comp_apply, Fin.cons_succ, stageRcuWires_apply, Fin.val_succ,
        rcuInput_eq_rcuPack]
      have h0 : ¬t.val + 1 = 0 := by omega
      rw [dite_eq_right h0]
      by_cases ht0 : t.val = 0
      · have h1 : t.val + 1 = 1 := by omega
        have htw : t = rcuCarryWire n := Fin.ext (by rw [ht0, rcuCarryWire_val])
        rw [dite_eq_left h1, unmultPack_pWire, htw, rcuPack_carry]
      · have h1 : ¬t.val + 1 = 1 := by omega
        rw [dite_eq_right h1]
        by_cases ht1 : t.val < 1 + n
        · have h2 : t.val + 1 < 2 + n := by omega
          have htw : t = rcuSumWire n ⟨t.val - 1, by omega⟩ :=
            Fin.ext (by rw [rcuSumWire_val]; dsimp; omega)
          rw [dite_eq_left h2, unmultPack_pWire]
          conv_rhs => rw [htw]
          rw [rcuPack_sum]
          simp only [sliceB]
          congr 1
        · have h2 : ¬t.val + 1 < 2 + n := by omega
          have htw : t = rcuAncWire n ⟨t.val - (1 + n), by omega⟩ :=
            Fin.ext (by rw [rcuAncWire_val]; dsimp; omega)
          rw [dite_eq_right h2, unmultPack_xWire, hxIn]
          conv_rhs => rw [htw]
          rw [rcuPack_anc]
  have hcomp_out : unmultPack pOut xOut yOut ∘ stageRcuWires n i =
      Fin.cons (α := fun _ ↦ Bool) (yOut i)
        (rcuPack (pOut ⟨i.val, by omega⟩) (sliceB i pOut) (xOut i)) := by
    funext t
    cases t using Fin.cases with
    | zero =>
      simp [stageRcuWires_apply]
    | succ t =>
      simp only [Function.comp_apply, Fin.cons_succ, stageRcuWires_apply, Fin.val_succ]
      have h0 : ¬t.val + 1 = 0 := by omega
      rw [dite_eq_right h0]
      by_cases ht0 : t.val = 0
      · have h1 : t.val + 1 = 1 := by omega
        have htw : t = rcuCarryWire n := Fin.ext (by rw [ht0, rcuCarryWire_val])
        rw [dite_eq_left h1, unmultPack_pWire, htw, rcuPack_carry]
      · have h1 : ¬t.val + 1 = 1 := by omega
        rw [dite_eq_right h1]
        by_cases ht1 : t.val < 1 + n
        · have h2 : t.val + 1 < 2 + n := by omega
          have htw : t = rcuSumWire n ⟨t.val - 1, by omega⟩ :=
            Fin.ext (by rw [rcuSumWire_val]; dsimp; omega)
          rw [dite_eq_left h2, unmultPack_pWire]
          conv_rhs => rw [htw]
          rw [rcuPack_sum]
          simp only [sliceB]
          congr 1
        · have h2 : ¬t.val + 1 < 2 + n := by omega
          have htw : t = rcuAncWire n ⟨t.val - (1 + n), by omega⟩ :=
            Fin.ext (by rw [rcuAncWire_val]; dsimp; omega)
          rw [dite_eq_right h2, unmultPack_xWire]
          conv_rhs => rw [htw]
          rw [rcuPack_anc]
          congr 1; ext; dsimp; omega
  have hagree_iff :
      AgreeOff (stageRcuWires n i) (unmultPack pOut xOut yOut) (unmultPack pIn xIn yIn) ↔
      (∀ j : Fin n, j ≠ i → yOut j = yIn j) ∧
      (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧
      (∀ k : Fin (2 * n), ¬(i.val ≤ k.val ∧ k.val ≤ i.val + n) → pOut k = pIn k) := by
    constructor
    · intro h
      refine ⟨fun j hji ↦ ?_, fun r hri ↦ funext fun s ↦ ?_, fun k hk ↦ ?_⟩
      · have hnot : ∀ t, stageRcuWires n i t ≠ yWire n j := fun t ht ↦ by
          have hv := congrArg Fin.val ht
          simp only [stageRcuWires_apply] at hv
          split_ifs at hv
          · simp [yWire] at hv; exact hji (Fin.ext hv.symm)
          · simp [pWire, yWire] at hv; omega
          · simp [pWire, yWire] at hv; omega
          · simp only [xWire, yWire] at hv
            have htlt : t.val - (2 + n) < n := by omega
            nlinarith [i.isLt, htlt]
        simpa using h (yWire n j) hnot
      · have hnot : ∀ t, stageRcuWires n i t ≠ xWire n r s := fun t ht ↦ by
          have hv := congrArg Fin.val ht
          simp only [stageRcuWires_apply] at hv
          split_ifs at hv
          · simp [yWire, xWire] at hv; nlinarith [r.isLt, s.isLt]
          · simp [pWire, xWire] at hv; omega
          · simp [pWire, xWire] at hv; omega
          · simp only [xWire] at hv
            have hmul : i.val * n + (t.val - (2 + n)) = r.val * n + s.val := by omega
            have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by have := r.isLt; omega
            have hlt1 : t.val - (2 + n) < n := by omega
            have hd := congrArg (· / n) hmul
            rw [mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt1, add_zero,
              mul_comm r.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt s.isLt, add_zero] at hd
            exact hri (Fin.ext hd.symm)
        simpa using h (xWire n r s) hnot
      · have hnot : ∀ t, stageRcuWires n i t ≠ pWire n k := fun t ht ↦ by
          have hv := congrArg Fin.val ht
          simp only [stageRcuWires_apply] at hv
          split_ifs at hv
          · simp [yWire, pWire] at hv; omega
          · simp [pWire] at hv; omega
          · simp [pWire] at hv; omega
          · simp [xWire, pWire] at hv; omega
        simpa using h (pWire n k) hnot
    · rintro ⟨hy, hx, hp⟩ q hq
      have hne_y : q ≠ yWire n i := fun h ↦ hq 0 (by simp [stageRcuWires_apply, h])
      simp only [unmultPack]
      split_ifs with h1 h2
      · refine hp ⟨q.val, h1⟩ fun hrange ↦ ?_
        dsimp only at hrange
        by_cases hqi : q.val = i.val
        · exact hq ⟨1, by omega⟩ (Fin.ext (by simp [stageRcuWires_apply, pWire, hqi]))
        · refine hq ⟨2 + (q.val - (i.val + 1)), by omega⟩ ?_
          ext
          rw [stageRcuWires_apply]
          have c0 : ¬(⟨2 + (q.val - (i.val + 1)), by omega⟩ : Fin ((2 * n + 1) + 1)).val = 0 := by
            dsimp; omega
          have c1 : ¬(⟨2 + (q.val - (i.val + 1)), by omega⟩ : Fin ((2 * n + 1) + 1)).val = 1 := by
            dsimp; omega
          have c2 : (⟨2 + (q.val - (i.val + 1)), by omega⟩ : Fin ((2 * n + 1) + 1)).val <
              2 + n := by
            dsimp; omega
          rw [dite_eq_right c0, dite_eq_right c1, dite_eq_left c2]
          simp only [pWire]
          omega
      · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        let r : Fin n := ⟨(q.val - 2 * n) / n, by
          rw [Nat.div_lt_iff_lt_mul hn]; have : q.val - 2 * n < n ^ 2 := by omega
          simpa [sq] using this⟩
        let s : Fin n := ⟨(q.val - 2 * n) % n, Nat.mod_lt _ hn⟩
        have hri : r ≠ i := by
          intro hreq
          refine hq ⟨2 + n + s.val, by omega⟩ ?_
          ext
          rw [stageRcuWires_apply]
          have c0 : ¬(⟨2 + n + s.val, by omega⟩ : Fin ((2 * n + 1) + 1)).val = 0 := by
            dsimp; omega
          have c1 : ¬(⟨2 + n + s.val, by omega⟩ : Fin ((2 * n + 1) + 1)).val = 1 := by
            dsimp; omega
          have c2 : ¬(⟨2 + n + s.val, by omega⟩ : Fin ((2 * n + 1) + 1)).val < 2 + n := by
            dsimp; omega
          rw [dite_eq_right c0, dite_eq_right c1, dite_eq_right c2]
          simp only [xWire]
          have hrval : (q.val - 2 * n) / n = i.val := congrArg Fin.val hreq
          have hdm := Nat.div_add_mod (q.val - 2 * n) n
          rw [mul_comm, hrval] at hdm
          dsimp only [s]
          omega
        exact congrFun (hx r hri) s
      · let j : Fin n := ⟨q.val - (2 * n + n ^ 2), by
          have := q.isLt; simp [unmultiplierQubits] at this; omega⟩
        have hji : j ≠ i := fun heq ↦ hne_y (Fin.ext (by
          have hv := congrArg Fin.val heq; simp [j, yWire] at hv ⊢; omega))
        exact hy j hji
  rw [hcomp_out, hcomp_in, ctrlCircuit_matrix_true]
  have hrcu :
      ((rcuCircuit n).matrix : Matrix _ _ ℂ)
        (rcuPack (pOut ⟨i.val, by omega⟩) (sliceB i pOut) (xOut i))
        (rcuInput (pIn ⟨i.val, by omega⟩) (sliceB i pIn)) =
      if msbVal (xOut i) + msbVal (sliceB i pOut) + (pOut ⟨i.val, by omega⟩).toNat =
          2 ^ n * (pIn ⟨i.val, by omega⟩).toNat + msbVal (sliceB i pIn) then
        (((Real.sqrt 3)⁻¹ : ℝ) ^
          rcaMismatchCount (xOut i) (sliceB i pOut) (pOut ⟨i.val, by omega⟩) : ℂ)
      else 0 := by
    rw [← Circuit.eval_ket_apply]
    exact rcuCircuit_run_apply (pIn ⟨i.val, by omega⟩) (pOut ⟨i.val, by omega⟩)
      (sliceB i pIn) (sliceB i pOut) (xOut i)
  rw [hrcu]
  have hback_iff :
      ((∀ k : Fin (2 * n), ¬(i.val ≤ k.val ∧ k.val ≤ i.val + n) → pOut k = pIn k) ∧
        msbVal (xOut i) + msbVal (sliceB i pOut) + (pOut ⟨i.val, by omega⟩).toNat =
          2 ^ n * (pIn ⟨i.val, by omega⟩).toNat + msbVal (sliceB i pIn)) ↔
      pIn = unmultBackStep i pOut (xOut i) := by
    let S := msbVal (xOut i) + msbVal (sliceB i pOut) + (pOut ⟨i.val, by omega⟩).toNat
    have hSlt : S < 2 ^ (n + 1) := by
      have ha := msbVal_lt (xOut i)
      have hb := msbVal_lt (sliceB i pOut)
      have hc : (pOut ⟨i.val, by omega⟩).toNat ≤ 1 := by
        cases pOut ⟨i.val, by omega⟩ <;> decide
      rw [pow_succ]; omega
    let sliceIn : BitString (n + 1) := Fin.cons (pIn ⟨i.val, by omega⟩) (sliceB i pIn)
    have hval_sliceIn : msbVal sliceIn =
        2 ^ n * (pIn ⟨i.val, by omega⟩).toNat + msbVal (sliceB i pIn) := by
      rw [msbVal_cons]; ring
    constructor
    · rintro ⟨hout, harith⟩
      have hbits : sliceIn = natToMsbBits (n + 1) S :=
        msbVal_injective (by rw [hval_sliceIn, msbVal_natToMsbBits_of_lt hSlt]; exact harith.symm)
      funext k
      simp only [unmultBackStep]
      split_ifs with hrange
      · have hidx := congrFun hbits ⟨k.val - i.val, by omega⟩
        by_cases hki : k.val = i.val
        · have hk0 : (⟨k.val - i.val, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [hk0] at hidx
          have hk' : k = ⟨i.val, by omega⟩ := Fin.ext hki
          simpa [sliceIn, hk'] using hidx
        · have hks : (⟨k.val - i.val, by omega⟩ : Fin (n + 1)) =
              Fin.succ ⟨k.val - i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hks] at hidx
          simp only [sliceIn, Fin.cons_succ, sliceB] at hidx
          convert hidx using 2
          ext; dsimp; omega
      · exact (hout k hrange).symm
    · rintro rfl
      refine ⟨fun k hk ↦ by simp [unmultBackStep, hk], ?_⟩
      have hslice_eq : sliceIn = natToMsbBits (n + 1) S := by
        funext t
        cases t using Fin.cases with
        | zero =>
          simp only [sliceIn, Fin.cons_zero, unmultBackStep]
          have hcond : i.val ≤ i.val ∧ i.val ≤ i.val + n := ⟨le_rfl, by omega⟩
          rw [dite_eq_left hcond]
          congr 1; ext; simp
        | succ t =>
          simp only [sliceIn, Fin.cons_succ, sliceB, unmultBackStep]
          have hcond : i.val ≤ i.val + 1 + t.val ∧ i.val + 1 + t.val ≤ i.val + n := by omega
          rw [dite_eq_left hcond]
          congr 1; ext; simp; omega
      have hv := congrArg msbVal hslice_eq
      rw [hval_sliceIn, msbVal_natToMsbBits_of_lt hSlt] at hv
      exact hv.symm
  have hfull_iff :
      (AgreeOff (stageRcuWires n i) (unmultPack pOut xOut yOut) (unmultPack pIn xIn yIn) ∧
        yOut i = true ∧
        msbVal (xOut i) + msbVal (sliceB i pOut) + (pOut ⟨i.val, by omega⟩).toNat =
          2 ^ n * (pIn ⟨i.val, by omega⟩).toNat + msbVal (sliceB i pIn)) ↔
      (yOut = yIn ∧ (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧
        pIn = unmultBackStep i pOut (xOut i)) := by
    rw [hagree_iff]
    constructor
    · rintro ⟨⟨hyne, hxne, hpout⟩, hyi, harith⟩
      refine ⟨funext fun j ↦ ?_, hxne, hback_iff.mp ⟨hpout, harith⟩⟩
      by_cases hji : j = i
      · subst hji; exact hyi.trans hyIn.symm
      · exact hyne j hji
    · rintro ⟨rfl, hxne, hpback⟩
      obtain ⟨hpout, harith⟩ := hback_iff.mpr hpback
      exact ⟨⟨fun _ _ ↦ rfl, hxne, hpout⟩, hyIn, harith⟩
  by_cases hcond : yOut = yIn ∧ (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧
      pIn = unmultBackStep i pOut (xOut i)
  · obtain ⟨ha, hyi, harith⟩ := hfull_iff.mpr hcond
    rw [ite_eq_left ha, ite_eq_left hyi, ite_eq_left harith, ite_eq_left hcond]
  · rw [ite_eq_right hcond]
    by_cases ha : AgreeOff (stageRcuWires n i) (unmultPack pOut xOut yOut)
        (unmultPack pIn xIn yIn)
    · rw [ite_eq_left ha]
      by_cases hyi : yOut i = true
      · rw [ite_eq_left hyi]
        have hna : ¬(msbVal (xOut i) + msbVal (sliceB i pOut) + (pOut ⟨i.val, by omega⟩).toNat =
            2 ^ n * (pIn ⟨i.val, by omega⟩).toNat + msbVal (sliceB i pIn)) := fun harith ↦
          hcond (hfull_iff.mp ⟨ha, hyi, harith⟩)
        rw [ite_eq_right hna]
      · rw [ite_eq_right hyi]
    · rw [ite_eq_right ha]

private theorem ofLp_sum_smul {ι : Type*} {N : ℕ} (s : Finset ι) (c : ι → ℂ)
    (v : ι → Qubits N) (y : Fin N → Bool) :
    (∑ x ∈ s, c x • v x).ofLp y = ∑ x ∈ s, c x * (v x).ofLp y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (c a • v a).ofLp y + (∑ x ∈ s, c x • v x).ofLp y = _
    rw [ih]
    rfl

private theorem unmultiplierStage_matrix_apply {n : ℕ} (i : Fin n)
    (pOut pIn : BitString (2 * n)) (xOut xIn : Fin n → BitString n) (yOut yIn : BitString n)
    (hyIn : yIn i = false) (hxIn : xIn i = fun _ ↦ false) :
    ((unmultiplierStage n i).matrix : Matrix _ _ ℂ)
      (unmultPack pOut xOut yOut) (unmultPack pIn xIn yIn) =
    if yOut = Function.update yIn i (decide (msbVal (xOut i) ≠ 0)) ∧
       (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧
       pIn = unmultBackStep i pOut (xOut i) then
      (((Real.sqrt 3)⁻¹ : ℝ) ^
        rcaMismatchCount (xOut i) (sliceB i pOut) (pOut ⟨i.val, by omega⟩) : ℂ)
    else 0 := by
  have heval :
      ((unmultiplierStage n i).matrix : Matrix _ _ ℂ)
        (unmultPack pOut xOut yOut) (unmultPack pIn xIn yIn) =
      ((stageQfbGate n i).eval
        ((stageRcuCircuit n i).eval
          ((stageSetY n i).eval (ket (unmultPack pIn xIn yIn))))).ofLp
        (unmultPack pOut xOut yOut) := by
    rw [← Circuit.eval_ket_apply, unmultiplierStage, Circuit.eval_append, Circuit.eval_append]
    simp
  rw [heval, stageSetY_eval_ket, hyIn, Bool.not_false]
  let yMid : BitString n := Function.update yIn i true
  have hrcu_vec :
      (stageRcuCircuit n i).eval (ket (unmultPack pIn xIn yMid)) =
      ∑ z : Fin (unmultiplierQubits n) → Bool,
        ((stageRcuCircuit n i).matrix : Matrix _ _ ℂ) z (unmultPack pIn xIn yMid) • ket z := by
    rw [← sum_smul_ket ((stageRcuCircuit n i).eval (ket (unmultPack pIn xIn yMid)))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Circuit.eval_ket_apply]
  rw [hrcu_vec, map_sum]
  simp only [map_smul]
  rw [ofLp_sum_smul]
  let z0 : Fin (unmultiplierQubits n) → Bool := unmultPack pOut xOut yMid
  have hzero : ∀ z : Fin (unmultiplierQubits n) → Bool, z ≠ z0 →
      ((stageRcuCircuit n i).matrix : Matrix _ _ ℂ) z (unmultPack pIn xIn yMid) *
        ((stageQfbGate n i).eval (ket z)).ofLp (unmultPack pOut xOut yOut) = 0 := by
    intro z hz
    rw [← unmultPack_unpack z, stageRcuCircuit_matrix_apply i _ pIn _ xIn _ yMid
      (Function.update_self i true yIn) hxIn]
    by_cases hc : readY z = yMid ∧ (∀ r : Fin n, r ≠ i → readX z r = xIn r) ∧
        pIn = unmultBackStep i (readP z) (readX z i)
    · rw [ite_eq_left hc]
      have hyzi : readY z i = true := by rw [hc.1]; exact Function.update_self i true yIn
      rw [stageQfbGate_eval_ket i _ _ _ hyzi, ket_apply]
      have hne : unmultPack pOut xOut yOut ≠
          unmultPack (readP z) (readX z)
            (Function.update (readY z) i (decide (msbVal (readX z i) ≠ 0))) := by
        intro heq
        obtain ⟨hp, hx, _⟩ := unmultPack_injective heq
        apply hz
        dsimp only [z0]
        rw [← unmultPack_unpack z, ← hp, ← hx, hc.1]
      rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hc, zero_mul]
  rw [Finset.sum_eq_single z0 (fun z _ hz ↦ hzero z hz) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [z0]
  rw [stageRcuCircuit_matrix_apply i pOut pIn xOut xIn yMid yMid
    (Function.update_self i true yIn) hxIn,
    stageQfbGate_eval_ket i pOut xOut yMid (Function.update_self i true yIn), ket_apply]
  have hupd : Function.update yMid i (decide (msbVal (xOut i) ≠ 0)) =
      Function.update yIn i (decide (msbVal (xOut i) ≠ 0)) := by
    funext j
    by_cases hj : j = i <;> simp [yMid, hj]
  rw [hupd]
  have hkeq :
      unmultPack pOut xOut yOut =
        unmultPack pOut xOut (Function.update yIn i (decide (msbVal (xOut i) ≠ 0))) ↔
      yOut = Function.update yIn i (decide (msbVal (xOut i) ≠ 0)) := by
    constructor
    · intro h; exact (unmultPack_injective h).2.2
    · intro h; rw [h]
  rw [if_congr hkeq rfl rfl]
  by_cases h1 : yOut = Function.update yIn i (decide (msbVal (xOut i) ≠ 0))
  · by_cases h2 : (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧ pIn = unmultBackStep i pOut (xOut i)
    · rw [ite_eq_left ⟨rfl, h2⟩, ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, mul_one]
    · have hne1 : ¬(yMid = yMid ∧ (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧
          pIn = unmultBackStep i pOut (xOut i)) := fun h ↦ h2 h.2
      have hne2 : ¬(yOut = Function.update yIn i (decide (msbVal (xOut i) ≠ 0)) ∧
          (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧
          pIn = unmultBackStep i pOut (xOut i)) := fun h ↦ h2 h.2
      rw [ite_eq_right hne1, ite_eq_left h1, ite_eq_right hne2, zero_mul]
  · have hne : ¬(yOut = Function.update yIn i (decide (msbVal (xOut i) ≠ 0)) ∧
        (∀ r : Fin n, r ≠ i → xOut r = xIn r) ∧
        pIn = unmultBackStep i pOut (xOut i)) := fun h ↦ h1 h.1
    rw [ite_eq_right h1, ite_eq_right hne, mul_zero]

private noncomputable def unmultPrefix (n : ℕ) : (k : ℕ) → k ≤ n → Circuit (unmultiplierQubits n)
  | 0, _ => []
  | k + 1, hk => unmultPrefix n k (Nat.le_of_succ_le hk) ++ unmultiplierStage n ⟨k, hk⟩

private theorem unmultPrefix_eq_take (n k : ℕ) (hk : k ≤ n) :
    unmultPrefix n k hk = ((List.finRange n).take k).flatMap (unmultiplierStage n) := by
  induction k with
  | zero => simp [unmultPrefix]
  | succ k ih =>
    rw [unmultPrefix, ih (Nat.le_of_succ_le hk)]
    have htake : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hk⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.length_take, List.length_finRange] at hj1
        rw [List.getElem_take, List.getElem_finRange]
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_finRange]
        · have hjeq : j = k := by omega
          rw [List.getElem_append_right (by simp; omega)]
          simp [hjeq]
    rw [htake, List.flatMap_append, List.flatMap_singleton]

private theorem unmultPrefix_self (n : ℕ) : unmultPrefix n n le_rfl = unmultiplierCircuit n := by
  rw [unmultPrefix_eq_take, List.take_of_length_le (by simp), unmultiplierCircuit]

private theorem unmultPrefix_run_apply {n k : ℕ} (hk : k ≤ n)
    (pInit pOut : BitString (2 * n)) (xOut : Fin n → BitString n) (yOut : BitString n) :
    ((unmultPrefix n k hk).run (unmultPack pInit (fun _ _ ↦ false) (fun _ ↦ false))).ofLp
      (unmultPack pOut xOut yOut) =
    if (∀ i : Fin n, i.val < k → yOut i = decide (msbVal (xOut i) ≠ 0)) ∧
       (∀ i : Fin n, k ≤ i.val → xOut i = (fun _ ↦ false) ∧ yOut i = false) ∧
       unmultReconstruct k hk pOut xOut = pInit then
      (((Real.sqrt 3)⁻¹ : ℝ) ^ unmultMismatchCount k hk pOut xOut : ℂ)
    else 0 := by
  induction k generalizing pOut xOut yOut with
  | zero =>
    simp only [unmultPrefix, Circuit.run, Circuit.eval_nil, ket_apply, unmultReconstruct,
      unmultMismatchCount, pow_zero]
    have hiff :
        unmultPack pOut xOut yOut = unmultPack pInit (fun _ _ ↦ false) (fun _ ↦ false) ↔
        (∀ i : Fin n, i.val < 0 → yOut i = decide (msbVal (xOut i) ≠ 0)) ∧
        (∀ i : Fin n, 0 ≤ i.val → xOut i = (fun _ ↦ false) ∧ yOut i = false) ∧
        pOut = pInit := by
      constructor
      · intro h
        obtain ⟨hp, hx, hy⟩ := unmultPack_injective h
        exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _),
          fun i _ ↦ ⟨congrFun hx i, congrFun hy i⟩, hp⟩
      · rintro ⟨_, hxy, hp⟩
        rw [hp]
        congr 1
        · funext i; exact (hxy i (Nat.zero_le _)).1
        · funext i; exact (hxy i (Nat.zero_le _)).2
    simp [hiff]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let i : Fin n := ⟨k, hk⟩
    have hstep :
        ((unmultPrefix n (k + 1) hk).run
          (unmultPack pInit (fun _ _ ↦ false) (fun _ ↦ false))).ofLp
          (unmultPack pOut xOut yOut) =
        ∑ z : Fin (unmultiplierQubits n) → Bool,
          ((unmultiplierStage n i).matrix : Matrix _ _ ℂ) (unmultPack pOut xOut yOut) z *
            ((unmultPrefix n k hk').run
              (unmultPack pInit (fun _ _ ↦ false) (fun _ ↦ false))).ofLp z := by
      rw [unmultPrefix, Circuit.run, Circuit.eval_append]
      simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Circuit.run]
      rfl
    rw [hstep]
    let pPrev := unmultBackStep i pOut (xOut i)
    let xPrev := Function.update xOut i (fun _ ↦ false)
    let yPrev := Function.update yOut i false
    let z0 := unmultPack pPrev xPrev yPrev
    have hsingle : ∀ z : Fin (unmultiplierQubits n) → Bool, z ≠ z0 →
        ((unmultiplierStage n i).matrix : Matrix _ _ ℂ) (unmultPack pOut xOut yOut) z *
          ((unmultPrefix n k hk').run
            (unmultPack pInit (fun _ _ ↦ false) (fun _ ↦ false))).ofLp z = 0 := by
      intro z hz
      rw [← unmultPack_unpack z, ih hk']
      by_cases hih :
          (∀ j : Fin n, j.val < k → readY z j = decide (msbVal (readX z j) ≠ 0)) ∧
          (∀ j : Fin n, k ≤ j.val → readX z j = (fun _ ↦ false) ∧ readY z j = false) ∧
          unmultReconstruct k hk' (readP z) (readX z) = pInit
      · rw [ite_eq_left hih]
        have hxi : readX z i = fun _ ↦ false := (hih.2.1 i le_rfl).1
        have hyi : readY z i = false := (hih.2.1 i le_rfl).2
        rw [unmultiplierStage_matrix_apply i pOut (readP z) xOut (readX z) yOut (readY z) hyi hxi]
        by_cases hst :
            yOut = Function.update (readY z) i (decide (msbVal (xOut i) ≠ 0)) ∧
            (∀ r : Fin n, r ≠ i → xOut r = readX z r) ∧
            readP z = unmultBackStep i pOut (xOut i)
        · exfalso
          apply hz
          dsimp only [z0]
          rw [← unmultPack_unpack z]
          congr 1
          · exact hst.2.2
          · funext r
            by_cases hri : r = i
            · subst hri; simp [xPrev, hxi]
            · simp [xPrev, hri, (hst.2.1 r hri).symm]
          · funext r
            by_cases hri : r = i
            · subst hri; simp [yPrev, hyi]
            · have hr := congrFun hst.1 r
              simp only [yPrev, Function.update_of_ne hri] at hr ⊢
              exact hr.symm
        · rw [ite_eq_right hst, zero_mul]
      · rw [ite_eq_right hih, mul_zero]
    rw [Finset.sum_eq_single z0 (fun z _ hz ↦ hsingle z hz) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [z0]
    rw [unmultiplierStage_matrix_apply i pOut pPrev xOut xPrev yOut yPrev
      (Function.update_self i false yOut) (Function.update_self i _ xOut),
      ih hk']
    have hx_agree : ∀ r : Fin n, r ≠ i → xOut r = xPrev r := fun r hri ↦ by
      simp [xPrev, hri]
    have hrec_eq : unmultReconstruct k hk' pPrev xPrev = unmultReconstruct k hk' pPrev xOut := by
      have hgen : ∀ (m : ℕ) (hm : m ≤ k) (p : BitString (2 * n)),
          unmultReconstruct m (hm.trans hk') p xPrev =
          unmultReconstruct m (hm.trans hk') p xOut := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro hm p
          have hmi : (⟨m, hm.trans hk'⟩ : Fin n) ≠ i := by
            simp [i, Fin.ext_iff]; omega
          simp only [unmultReconstruct, xPrev, Function.update_of_ne hmi]
          exact ihm (Nat.le_of_succ_le hm) _
      exact hgen k le_rfl pPrev
    have hmismatch_eq :
        unmultMismatchCount k hk' pPrev xPrev = unmultMismatchCount k hk' pPrev xOut := by
      have hgen : ∀ (m : ℕ) (hm : m ≤ k) (p : BitString (2 * n)),
          unmultMismatchCount m (hm.trans hk') p xPrev =
          unmultMismatchCount m (hm.trans hk') p xOut := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro hm p
          have hmi : (⟨m, hm.trans hk'⟩ : Fin n) ≠ i := by
            simp [i, Fin.ext_iff]; omega
          simp only [unmultMismatchCount, xPrev, Function.update_of_ne hmi]
          rw [ihm (Nat.le_of_succ_le hm)]
      exact hgen k le_rfl pPrev
    have hcond_iff :
        ((yOut = Function.update yPrev i (decide (msbVal (xOut i) ≠ 0)) ∧
          (∀ r : Fin n, r ≠ i → xOut r = xPrev r) ∧ pPrev = unmultBackStep i pOut (xOut i)) ∧
         ((∀ j : Fin n, j.val < k → yPrev j = decide (msbVal (xPrev j) ≠ 0)) ∧
          (∀ j : Fin n, k ≤ j.val → xPrev j = (fun _ ↦ false) ∧ yPrev j = false) ∧
          unmultReconstruct k hk' pPrev xPrev = pInit)) ↔
        ((∀ j : Fin n, j.val < k + 1 → yOut j = decide (msbVal (xOut j) ≠ 0)) ∧
         (∀ j : Fin n, k + 1 ≤ j.val → xOut j = (fun _ ↦ false) ∧ yOut j = false) ∧
         unmultReconstruct (k + 1) hk pOut xOut = pInit) := by
      rw [hrec_eq]
      constructor
      · rintro ⟨⟨hyupd, _, _⟩, hylt, hxyge, hrec⟩
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, hrec⟩
        · by_cases hjk : j.val < k
          · have hji : j ≠ i := by simp [i, Fin.ext_iff]; omega
            have h := hylt j hjk
            simpa [yPrev, xPrev, hji] using h
          · have hji : j = i := Fin.ext (by simp [i]; omega)
            subst hji
            have h := congrFun hyupd i
            simpa using h
        · have hji : j ≠ i := by simp [i, Fin.ext_iff]; omega
          have h := hxyge j (by omega)
          simpa [xPrev, yPrev, hji] using h
      · rintro ⟨hylt, hxyge, hrec⟩
        refine ⟨⟨?_, hx_agree, rfl⟩, ?_, ?_, hrec⟩
        · funext j
          by_cases hji : j = i
          · subst hji; simpa using hylt i (by simp [i])
          · simp [yPrev, hji]
        · intro j hjk
          have hji : j ≠ i := by simp [i, Fin.ext_iff]; omega
          simpa [yPrev, xPrev, hji] using hylt j (by omega)
        · intro j hj
          by_cases hji : j = i
          · subst hji; simp [xPrev, yPrev]
          · have hj' : k + 1 ≤ j.val := by
              have : j.val ≠ k := fun heq ↦ hji (Fin.ext heq)
              omega
            simpa [xPrev, yPrev, hji] using hxyge j hj'
    by_cases hgoal :
        (∀ j : Fin n, j.val < k + 1 → yOut j = decide (msbVal (xOut j) ≠ 0)) ∧
        (∀ j : Fin n, k + 1 ≤ j.val → xOut j = (fun _ ↦ false) ∧ yOut j = false) ∧
        unmultReconstruct (k + 1) hk pOut xOut = pInit
    · obtain ⟨h1, h2⟩ := hcond_iff.mpr hgoal
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hgoal, hmismatch_eq]
      simp only [unmultMismatchCount, i]
      rw [← pow_add]
    · rw [ite_eq_right hgoal]
      by_cases h1 : yOut = Function.update yPrev i (decide (msbVal (xOut i) ≠ 0)) ∧
          (∀ r : Fin n, r ≠ i → xOut r = xPrev r) ∧ pPrev = unmultBackStep i pOut (xOut i)
      · have h2 : ¬((∀ j : Fin n, j.val < k → yPrev j = decide (msbVal (xPrev j) ≠ 0)) ∧
            (∀ j : Fin n, k ≤ j.val → xPrev j = (fun _ ↦ false) ∧ yPrev j = false) ∧
            unmultReconstruct k hk' pPrev xPrev = pInit) := fun h2 ↦
          hgoal (hcond_iff.mp ⟨h1, h2⟩)
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]

/-- Exact closed-form amplitude of the `n`-bit quantum unmultiplier started on `pInit` (`main.tex`,
Section 3.6): zero interference across all `n` stages, with strictly positive real amplitude on
states satisfying `y`-QFB and the telescoping sum equation. -/
theorem unmultiplierCircuit_run_apply {n : ℕ} (pInit : BitString (2 * n))
    (z : Fin (unmultiplierQubits n) → Bool) :
    ((unmultiplierCircuit n).run
      (unmultPack pInit (fun _ _ ↦ false) (fun _ ↦ false))).ofLp z =
    if (∀ i : Fin n, readY z i = decide (msbVal (readX z i) ≠ 0)) ∧
       (∑ i : Fin n, 2 ^ (n - 1 - i.val) *
         (msbVal (readX z i) + (readCarryIn z i).toNat)) +
         msbVal (readConst0 z) = msbVal pInit then
      (((Real.sqrt 3)⁻¹ : ℝ) ^ unmultMismatchCount n le_rfl (readP z) (readX z) : ℂ)
    else 0 := by
  conv_lhs => rw [← unmultPack_unpack z, ← unmultPrefix_self n]
  rw [unmultPrefix_run_apply le_rfl]
  have hrec_iff :
      unmultReconstruct n le_rfl (readP z) (readX z) = pInit ↔
      (∑ i : Fin n, 2 ^ (n - 1 - i.val) *
        (msbVal (readX z i) + (readCarryIn z i).toNat)) +
        msbVal (readConst0 z) = msbVal pInit := by
    constructor
    · intro h
      rw [← h, msbVal_unmultReconstruct]
      rfl
    · intro h
      apply msbVal_injective
      rw [msbVal_unmultReconstruct]
      exact h
  have hcond :
      ((∀ i : Fin n, i.val < n → readY z i = decide (msbVal (readX z i) ≠ 0)) ∧
       (∀ i : Fin n, n ≤ i.val → readX z i = (fun _ ↦ false) ∧ readY z i = false) ∧
       unmultReconstruct n le_rfl (readP z) (readX z) = pInit) ↔
      ((∀ i : Fin n, readY z i = decide (msbVal (readX z i) ≠ 0)) ∧
       (∑ i : Fin n, 2 ^ (n - 1 - i.val) *
         (msbVal (readX z i) + (readCarryIn z i).toNat)) +
         msbVal (readConst0 z) = msbVal pInit) := by
    constructor
    · rintro ⟨hy, _, hrec⟩
      exact ⟨fun i ↦ hy i i.isLt, hrec_iff.mp hrec⟩
    · rintro ⟨hy, hsum⟩
      exact ⟨fun i _ ↦ hy i, fun i hi ↦ absurd hi (Nat.not_le.mpr i.isLt), hrec_iff.mpr hsum⟩
  exact if_congr hcond rfl rfl

/-- Exact support characterization of the `n`-bit quantum unmultiplier (`main.tex`, Section 3.6):
for any `p < 2 ^ (2 * n)`, a final measurement outcome `z` occurs with strictly positive
probability iff `z` satisfies `y`-QFB and the telescoping sum identity for `p`. -/
theorem unmultiplierCircuit_measure_pos_iff {n p : ℕ} (hp : p < 2 ^ (2 * n))
    (z : Fin (unmultiplierQubits n) → Bool) :
    0 < (unmultiplierCircuit n).measure (unmultiplierInit p) z ↔
      (∀ i : Fin n, readY z i = decide (msbVal (readX z i) ≠ 0)) ∧
      (∑ i : Fin n, 2 ^ (n - 1 - i.val) *
        (msbVal (readX z i) + (readCarryIn z i).toNat)) +
        msbVal (readConst0 z) = p := by
  rw [Circuit.measure_apply, unmultiplierInit, unmultiplierCircuit_run_apply,
    msbVal_natToMsbBits_of_lt hp]
  split_ifs with h
  · rw [iff_true_intro h, iff_true, ENNReal.ofReal_pos]
    have hbase : 0 < (Real.sqrt 3)⁻¹ := by positivity
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hbase)]
    exact sq_pos_of_pos (pow_pos hbase _)
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, lt_self_iff_false, false_iff]
    exact h

end Papers.arxiv_2510_08027
