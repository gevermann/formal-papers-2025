module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.DirectCircuits
public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-DAG Constant-Depth Circuit Evaluation in `ACDL` and `TCDLStar`

Proves that any constant-depth polynomial-size circuit family on `Cslib.Circuits.Circuit` over
`Unbounded.signature` (resp. `Unbounded.extSignature` with `majority`) whose direct-connection
functions lie in `ACDL` computes a function in `ACDL` (resp. `TCDLStar`), by depth-layer induction
on `Program.wireDepths`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### General-DAG Constant-Depth Evaluation on `Cslib.Circuits.Circuit` -/

private theorem bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

/-- Maximum bit-length `max_i ℓ(x_i)` of a `p`-tuple of natural numbers. -/
@[expose] def inputMaxEll {p : ℕ} (x : Fin p → ℕ) : ℕ :=
  Finset.univ.sup (fun i : Fin p => ell (x i))

theorem ell_le_inputMaxEll {p : ℕ} (x : Fin p → ℕ) (i : Fin p) :
    ell (x i) ≤ inputMaxEll x :=
  Finset.le_sup (f := fun j : Fin p => ell (x j)) (Finset.mem_univ i)

/-- Encode a `p`-tuple `x` of naturals of bit-length `≤ n` into a `BitString (p * n)` in
little-endian blocks of width `n`. -/
@[expose] def encodeTupleBits {p : ℕ} (n : ℕ) (x : Fin p → ℕ) : BitString (p * n) :=
  fun idx =>
    if h : n = 0 then false
    else
      let i : Fin p := ⟨idx.val / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)).mpr idx.isLt⟩
      (x i).testBit (idx.val % n)

/-- Decode a `BitString m` to a natural number in little-endian order. -/
@[expose] def decodeBitsNat {m : ℕ} (y : BitString m) : ℕ :=
  ∑ j : Fin m, (y j).toNat * 2 ^ j.val

theorem decodeBitsNat_eq_range {m : ℕ} (y : BitString m) :
    decodeBitsNat y = ∑ j ∈ range m, (if h : j < m then (y ⟨j, h⟩).toNat else 0) * 2 ^ j := by
  unfold decodeBitsNat
  have h1 : ∑ j : Fin m, (y j).toNat * 2 ^ j.val =
      ∑ j : Fin m, (if h : j.val < m then (y ⟨j.val, h⟩).toNat else 0) * 2 ^ j.val :=
    Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => (if h : j < m then (y ⟨j, h⟩).toNat else 0) * 2 ^ j)]

/-- Maximum entry `max_i x_i` of a `p`-tuple, satisfying `ℓ(inputMaxArg x) = inputMaxEll x`. -/
@[expose] def inputMaxArg {p : ℕ} (x : Fin p → ℕ) : ℕ :=
  Finset.univ.sup x

theorem ell_inputMaxArg {p : ℕ} (x : Fin p → ℕ) : ell (inputMaxArg x) = inputMaxEll x := by
  induction p with
  | zero => simp [inputMaxArg, inputMaxEll]
  | succ p ih =>
    unfold inputMaxArg inputMaxEll
    rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map, Finset.sup_cons, Finset.sup_map]
    have htail : ell (Finset.univ.sup fun i : Fin p => x i.succ) =
        Finset.univ.sup fun i : Fin p => ell (x i.succ) := ih (Fin.tail x)
    have hmax : ∀ a b : ℕ, ell (a ⊔ b) = ell a ⊔ ell b := fun a b => by
      by_cases h : a ≤ b
      · rw [sup_eq_right.mpr h, sup_eq_right.mpr (ell_mono h)]
      · rw [sup_eq_left.mpr (by omega), sup_eq_left.mpr (ell_mono (by omega))]
    rw [hmax]
    exact congrArg (ell (x 0) ⊔ ·) htail

/-- Helper: `inputMaxArg` belongs to every `HasACDLCore` algebra. -/
theorem HasACDLCore.inputMaxArg_gen {base : FuncClass} {S : SchemaFlags}
    (H : HasACDLCore base S) (p : ℕ) :
    Generated base S (fun x : Fin p → ℕ => inputMaxArg x) := by
  induction p with
  | zero => exact (H.zero 0).of_eq fun x => by simp [inputMaxArg]
  | succ p ih =>
    have hTail : Generated base S (fun x : Fin (p + 1) → ℕ => inputMaxArg (Fin.tail x)) :=
      Generated.reindex ih Fin.succ
    have hHead : Generated base S (fun x : Fin (p + 1) → ℕ => x 0) := .proj 0
    refine (H.ifNat (H.leInd hHead hTail) hHead hTail).of_eq fun x => ?_
    dsimp only [ifNat_eq_ite]
    have hrhs : inputMaxArg x = x 0 ⊔ inputMaxArg (Fin.tail x) := by
      unfold inputMaxArg
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
      rfl
    rw [hrhs]
    by_cases hle : x 0 ≤ inputMaxArg (Fin.tail x)
    · rw [ite_eq_left hle, ite_eq_right Nat.one_ne_zero, sup_eq_right.mpr hle]
    · rw [ite_eq_right hle, ite_eq_left rfl, sup_eq_left.mpr (by omega)]

/-- Helper: `inputMaxEll` belongs to every `HasACDLCore` algebra. -/
theorem HasACDLCore.inputMaxEll_gen {base : FuncClass} {S : SchemaFlags}
    (H : HasACDLCore base S) (p : ℕ) :
    Generated base S (fun x : Fin p → ℕ => inputMaxEll x) :=
  (H.ell (H.inputMaxArg_gen p)).of_eq fun x => ell_inputMaxArg x

/-- Helper: `foldl max` bounds every element. -/
private theorem le_foldl_max {n : ℕ} (f : Fin n → ℕ) (init : ℕ) :
    init ≤ Fin.foldl n (fun d k => max d (f k)) init ∧
    ∀ k : Fin n, f k ≤ Fin.foldl n (fun d k => max d (f k)) init := by
  induction n generalizing init with
  | zero => exact ⟨le_rfl, fun k => Fin.elim0 k⟩
  | succ n ih =>
    rw [Fin.foldl_succ]
    obtain ⟨h1, h2⟩ := ih (fun k => f k.succ) (max init (f 0))
    refine ⟨(le_max_left _ _).trans h1, fun k => ?_⟩
    cases k using Fin.cases with
    | zero => exact (le_max_right _ _).trans h1
    | succ j => exact h2 j

private theorem program_wireDepths_castSucc {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (l : Line σ n g) (w : Wire n g) :
    (p.gate l).wireDepths w.castSucc = p.wireDepths w := by
  cases w with
  | input i => rfl
  | gate j => simp [Program.wireDepths, Program.depths]

private theorem line_wires_castSucc {σ : Signature} {n g : ℕ} {l₁ : Line σ n (g + 1)}
    {l₂ : Line σ n g} (h : l₁ = l₂.mapWires .castSucc) (a : Fin (σ.Arity l₁.op)) :
    ∃ a' : Fin (σ.Arity l₂.op), l₁.wires a = (l₂.wires a').castSucc := by
  subst h
  exact ⟨a, rfl⟩

/-- Every input wire of gate `g` in a `Cslib.Circuits.Program` has strictly smaller depth than
`g` itself. -/
theorem program_lines_wireDepth_lt {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (gate : Fin g) (a : Fin (σ.Arity (p.lines gate).op)) :
    p.wireDepths ((p.lines gate).wires a) < p.depths gate := by
  induction p with
  | empty => exact Fin.elim0 gate
  | @gate g q line ih =>
    revert a
    refine Fin.lastCases (fun a => ?_) (fun j a => ?_) gate
    · obtain ⟨a', hw⟩ := line_wires_castSucc (Program.lines_gate_last q line) a
      have hdep : (q.gate line).depths (Fin.last g) = line.depth q.wireDepths := by
        simp [Program.depths, Program.wireDepths]
      rw [hdep, hw, program_wireDepths_castSucc]
      have hle := (le_foldl_max (fun k => q.wireDepths (line.wires k)) 0).2 a'
      unfold Line.depth; omega
    · obtain ⟨a', hw⟩ := line_wires_castSucc (Program.lines_gate_castSucc q line j) a
      have hdep : (q.gate line).depths j.castSucc = q.depths j := by
        simp [Program.depths]
      rw [hdep, hw, program_wireDepths_castSucc]
      exact ih j a'

/-- Every designated output wire of a `Cslib.Circuits.Circuit` has depth `≤ c.depth`. -/
theorem circuit_outputDepth_le_depth {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) (j : Fin m) :
    c.program.wireDepths (c.outputs j) ≤ c.depth :=
  (le_foldl_max c.outputDepths 0).2 j

/-- Encode a `Wire n g` as a natural number `< n + g`: inputs map to `[0, n)`, gates to
`[n, n + g)`. -/
@[expose] def encodeWire {n g : ℕ} : Wire n g → ℕ
  | .input i => i.val
  | .gate j => n + j.val

theorem encodeWire_lt {n g : ℕ} (w : Wire n g) : encodeWire w < n + g := by
  cases w with
  | input i => exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  | gate j => exact Nat.add_lt_add_left j.isLt n

/-- Gate kind code for `Unbounded.Op`: `0 = not`, `1 = and`, `2 = or`. -/
@[expose] def unboundedOpKind : Unbounded.Op → ℕ
  | .not => 0
  | .and _ => 1
  | .or _ => 2

/-- Gate kind code for `Unbounded.ExtOp`: `0 = not`, `1 = and`, `2 = or`, `3 = majority`. -/
@[expose] def extOpKind : Unbounded.ExtOp → ℕ
  | .ac op => unboundedOpKind op
  | .gate _ => 3

/-- Gate-kind direct-connection query function for a family of `Unbounded.signature` circuits. -/
@[expose] def acGateKind {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (n g : ℕ) : ℕ :=
  if h : g < (C n).size then unboundedOpKind ((C n).program.lines ⟨g, h⟩).op else 0

/-- Gate-arity direct-connection query function for a family of `Unbounded.signature` circuits. -/
@[expose] def acGateArity {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (n g : ℕ) : ℕ :=
  if h : g < (C n).size then ((C n).program.lines ⟨g, h⟩).op.arity else 0

/-- Gate-wire direct-connection query function for a family of `Unbounded.signature` circuits. -/
@[expose] def acGateWire {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (n g a : ℕ) : ℕ :=
  if hg : g < (C n).size then
    let line := (C n).program.lines ⟨g, hg⟩
    if ha : a < line.op.arity then encodeWire (line.wires ⟨a, ha⟩) else 0
  else 0

/-- Output-wire direct-connection query function for a family of `Unbounded.signature` circuits. -/
@[expose] def acOutWire {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (n j : ℕ) : ℕ :=
  if hj : j < outLen n then encodeWire ((C n).outputs ⟨j, hj⟩) else 0

/-- Gate-kind direct-connection query function for a family of `Unbounded.extSignature` circuits. -/
@[expose] def tcGateKind {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (n g : ℕ) : ℕ :=
  if h : g < (C n).size then extOpKind ((C n).program.lines ⟨g, h⟩).op else 0

/-- Gate-arity direct-connection query function for a family of `Unbounded.extSignature`
circuits. -/
@[expose] def tcGateArity {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (n g : ℕ) : ℕ :=
  if h : g < (C n).size then ((C n).program.lines ⟨g, h⟩).op.arity else 0

/-- Gate-wire direct-connection query function for a family of `Unbounded.extSignature`
circuits. -/
@[expose] def tcGateWire {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (n g a : ℕ) : ℕ :=
  if hg : g < (C n).size then
    let line := (C n).program.lines ⟨g, hg⟩
    if ha : a < line.op.arity then encodeWire (line.wires ⟨a, ha⟩) else 0
  else 0

/-- Output-wire direct-connection query function for a family of `Unbounded.extSignature`
circuits. -/
@[expose] def tcOutWire {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (n j : ℕ) : ℕ :=
  if hj : j < outLen n then encodeWire ((C n).outputs ⟨j, hj⟩) else 0

/-- Helper: reading bit `w` of `encodeTupleBits n x` (for `w < p * n`) is in `ACDL`. -/
private theorem HasACDLCore.readInputWire_gen {base : FuncClass} {S : SchemaFlags}
    (H : HasACDLCore base S) (p : ℕ) :
    Generated base S (fun v : Fin (p + 2) → ℕ =>
      let w := v 0
      let n := v 1
      let x : Fin p → ℕ := fun i => v i.succ.succ
      if h : w < p * n then (encodeTupleBits n x ⟨w, h⟩).toNat else 0) := by
  induction p with
  | zero =>
    exact (H.zero 2).of_eq fun v => by simp
  | succ p ih =>
    -- Split `w < n` (coord `0`) vs `n ≤ w < (p + 1) * n` (tail coords with `w - n`).
    have hTail : Generated base S (fun v : Fin (p + 3) → ℕ =>
        let w := v 0 - v 1
        let n := v 1
        let x : Fin p → ℕ := fun i => v i.succ.succ.succ
        if h : w < p * n then (encodeTupleBits n x ⟨w, h⟩).toNat else 0) := by
      refine (Generated.comp ih
        (gs := Fin.cons (fun v : Fin (p + 3) → ℕ => v 0 - v 1)
          (Fin.cons (fun v => v 1) (fun i v => v i.succ.succ.succ))) ?_).of_eq fun v => ?_
      · intro idx
        exact Fin.cases (H.sub (.proj 0) (.proj 1))
          (fun idx => Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ) idx) idx
      · rfl
    have hHead := H.bitFun_gen (.proj (p := p + 3) 2) (.proj (p := p + 3) 0)
    have hLtN := H.ltInd (.proj (p := p + 3) 0) (.proj (p := p + 3) 1)
    refine (H.ifNat hLtN hTail hHead).of_eq fun v => ?_
    dsimp only [ifNat_eq_ite]
    by_cases hwn : v 0 < v 1
    · rw [ite_eq_left hwn, ite_eq_right Nat.one_ne_zero]
      have hlt : v 0 < (p + 1) * v 1 := by
        calc v 0 < v 1 := hwn
          _ = 1 * v 1 := (one_mul _).symm
          _ ≤ (p + 1) * v 1 := Nat.mul_le_mul_right _ (by omega)
      have hn0 : v 1 ≠ 0 := by omega
      rw [dite_eq_left hlt]
      dsimp only [encodeTupleBits]
      rw [dite_eq_right hn0, Nat.mod_eq_of_lt hwn]
      have hidx : (⟨v 0 / v 1,
          (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn0)).mpr hlt⟩ : Fin (p + 1)).succ.succ =
          (2 : Fin (p + 3)) := by
        ext; simp [Nat.div_eq_of_lt hwn]
      rw [hidx, bitFun_eq_testBit]
    · rw [ite_eq_right hwn, ite_eq_left rfl]
      by_cases hlt : v 0 < (p + 1) * v 1
      · have hn0 : v 1 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hlt; omega
        have hsub : v 0 - v 1 < p * v 1 := by rw [Nat.succ_mul] at hlt; omega
        rw [dite_eq_left hsub, dite_eq_left hlt]
        dsimp only [encodeTupleBits]
        rw [dite_eq_right hn0, dite_eq_right hn0]
        have hdiv : v 0 / v 1 = (v 0 - v 1) / v 1 + 1 := by
          have : v 0 = (v 0 - v 1) + v 1 := by omega
          conv_lhs => rw [this]
          exact Nat.add_div_right _ (Nat.pos_of_ne_zero hn0)
        have hmod : v 0 % v 1 = (v 0 - v 1) % v 1 := by
          have : v 0 = (v 0 - v 1) + v 1 := by omega
          conv_lhs => rw [this]
          exact Nat.add_mod_right _ _
        have hidx : (⟨(v 0 - v 1) / v 1,
            (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn0)).mpr hsub⟩ : Fin p).succ.succ.succ =
            (⟨v 0 / v 1, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn0)).mpr hlt⟩ :
              Fin (p + 1)).succ.succ := by
          ext; simp [hdiv]
        rw [hidx, hmod]
      · have hnsub : ¬(v 0 - v 1 < p * v 1) := by
          by_cases hn0 : v 1 = 0
          · simp [hn0]
          · rw [Nat.succ_mul] at hlt; omega
        rw [dite_eq_right hnsub, dite_eq_right hlt]

private lemma ifNat_lt_input_branch {p : ℕ} {x : Fin p → ℕ} {i : Fin (p * inputMaxEll x)}
    {w : ℕ} (hw : w = i.val) (a : ℕ) :
    ifNat (if (Fin.cons w x : Fin (p + 1) → ℕ) 0 <
        p * inputMaxEll (Fin.tail (Fin.cons w x : Fin (p + 1) → ℕ)) then 1 else 0) a
      (if h : (Fin.cons w x : Fin (p + 1) → ℕ) 0 <
        p * inputMaxEll (Fin.tail (Fin.cons w x : Fin (p + 1) → ℕ)) then
        (encodeTupleBits (inputMaxEll (Fin.tail (Fin.cons w x : Fin (p + 1) → ℕ)))
          (Fin.tail (Fin.cons w x : Fin (p + 1) → ℕ)) ⟨_, h⟩).toNat else 0) =
      (encodeTupleBits (inputMaxEll x) x i).toNat := by
  subst hw
  have hlt : (Fin.cons i.val x : Fin (p + 1) → ℕ) 0 <
      p * inputMaxEll (Fin.tail (Fin.cons i.val x : Fin (p + 1) → ℕ)) := by
    simp
  rw [ifNat, ite_eq_left hlt, ite_eq_right Nat.one_ne_zero, dite_eq_left hlt]
  have htail : Fin.tail (Fin.cons i.val x : Fin (p + 1) → ℕ) = x := Fin.tail_cons _ _
  revert hlt
  rw [Fin.cons_zero, htail]
  intro _
  rfl

/-- General-DAG constant-depth evaluation on `Cslib.Circuits.Circuit Unbounded.signature`:
if `C` has depth `≤ d`, polynomial size/arity/output-length bound `(n + 1)^K`, and its direct
connection functions `outLen, gateKind, gateArity, gateWire, outWire` belong to `ACDL`, then the
integer function computed by `C` on `p`-tuples of bit-length `n = inputMaxEll x` belongs to
`ACDL`. -/
theorem eval_unbounded_circuit_mem_ACDL {p d K : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n))
    (hDepth : ∀ n, (C n).depth ≤ d)
    (hOut : ∀ n, outLen n ≤ (n + 2) ^ K)
    (hArity : ∀ n (g : Fin (C n).size), ((C n).program.lines g).op.arity ≤ (n + 2) ^ K)
    (hOutLen : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => outLen (ell (v 0))))
    (hKind : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => acGateKind C (ell (v 0)) (v 1)))
    (hAr : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => acGateArity C (ell (v 0)) (v 1)))
    (hWire : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 3 → ℕ => acGateWire C (ell (v 0)) (v 1) (v 2)))
    (hOutW : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => acOutWire C (ell (v 0)) (v 1))) :
    Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun x : Fin p → ℕ =>
        decodeBitsNat ((C (inputMaxEll x)).eval Unbounded.interpretation
          (encodeTupleBits (inputMaxEll x) x))) := by
  have H := hasACDLCore_ACDL
  let S : SchemaFlags := { hasODE2 := true, hasODE3 := true }
  obtain ⟨T, hT, hTge⟩ := tupleClock_gen H p
  obtain ⟨M, hM, hBound_le⟩ : ∃ M : (Fin p → ℕ) → ℕ, Generated acdlBase S M ∧
      ∀ x : Fin p → ℕ, (inputMaxEll x + 2) ^ K ≤ ell (M x) :=
    ⟨fun x => polyClock (K + 1) (2 * T x + 1), H.polyClock_gen (K + 1) (H.binSucc1 hT), fun x => by
      have h1 : inputMaxEll x + 1 ≤ ell (T x) := by
        have hsup : inputMaxEll x ≤ ∑ i : Fin p, ell (x i) :=
          Finset.sup_le fun i _ =>
            Finset.single_le_sum (f := fun j : Fin p => ell (x j))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have := hTge x; omega
      have h2 := ell_polyClock_ge (K + 1) (2 * T x + 1)
      have h3 : ell (2 * T x + 1) = ell (T x) + 1 := ell_two_mul_add_one (T x)
      rw [h3] at h2
      calc (inputMaxEll x + 2) ^ K ≤ (ell (T x) + 2) ^ K := Nat.pow_le_pow_left (by omega) K
        _ ≤ (ell (T x) + 2) ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ ell (polyClock (K + 1) (2 * T x + 1)) := h2⟩
  have hArgGen : Generated acdlBase S (fun x : Fin p → ℕ => inputMaxArg x) := H.inputMaxArg_gen p
  have hnGen : Generated acdlBase S (fun x : Fin p → ℕ => inputMaxEll x) := H.inputMaxEll_gen p
  have hpnGen : Generated acdlBase S (fun x : Fin p → ℕ => p * inputMaxEll x) := H.constMul p hnGen
  have hReadBase : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
      if h : v 0 < p * inputMaxEll (Fin.tail v) then
        (encodeTupleBits (inputMaxEll (Fin.tail v)) (Fin.tail v) ⟨v 0, h⟩).toNat
      else 0) := by
    refine (Generated.comp (H.readInputWire_gen p)
      (gs := Fin.cons (fun v : Fin (p + 1) → ℕ => v 0)
        (Fin.cons (fun v => inputMaxEll (Fin.tail v)) (fun i v => v i.succ))) ?_).of_eq fun v => rfl
    intro idx
    exact Fin.cases (.proj 0)
      (fun idx => Fin.cases (Generated.reindex hnGen Fin.succ) (fun i => .proj i.succ) idx) idx
  have hEvalW : ∀ e : ℕ, ∃ E : (Fin (p + 1) → ℕ) → ℕ,
      Generated acdlBase S E ∧
      (∀ w (x : Fin p → ℕ), E (Fin.cons w x) ≤ 1) ∧
      (∀ (x : Fin p → ℕ) (wire : Wire (p * inputMaxEll x) (C (inputMaxEll x)).size),
        (C (inputMaxEll x)).program.wireDepths wire ≤ e →
        E (Fin.cons (encodeWire wire) x) =
          ((C (inputMaxEll x)).program.trace Unbounded.interpretation
            (encodeTupleBits (inputMaxEll x) x) wire).toNat) := by
    intro e
    induction e with
    | zero =>
      refine ⟨_, hReadBase, fun w x => by
        simp only [Fin.cons_zero, Fin.tail_cons]
        split_ifs
        · exact bool_toNat_le_one _
        · omega, fun x wire hdep => ?_⟩
      cases wire with
      | input i =>
        change (if h : i.val < p * inputMaxEll x then
          (encodeTupleBits (inputMaxEll x) x ⟨i.val, h⟩).toNat else 0) = _
        rw [dite_eq_left i.isLt, Program.trace_input]
      | gate g =>
        exfalso
        have hdep_pos : ∀ {m k : ℕ} (prog : Program Unbounded.signature m k) (j : Fin k),
            0 < prog.depths j := by
          intro m k prog j
          induction prog with
          | empty => exact Fin.elim0 j
          | gate q line ih =>
            cases j using Fin.lastCases with
            | last => simp [Program.depths, Line.depth]
            | cast j => simpa [Program.depths] using ih j
        have := hdep_pos (C (inputMaxEll x)).program g
        change (C (inputMaxEll x)).program.depths g ≤ 0 at hdep
        omega
    | succ e ih =>
      rcases ih with ⟨E, hE, hE01, hEspec⟩
      have hRead0 := hReadBase
      have hArg1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ => inputMaxArg (Fin.tail v)) :=
        Generated.reindex hArgGen Fin.succ
      have hpn1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ => p * inputMaxEll (Fin.tail v)) :=
        Generated.reindex hpnGen Fin.succ
      have hM1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ => M (Fin.tail v)) :=
        Generated.reindex hM Fin.succ
      have hgIdx : Generated acdlBase S
          (fun v : Fin (p + 1) → ℕ => v 0 - p * inputMaxEll (Fin.tail v)) :=
        H.sub (.proj 0) hpn1
      have hKind1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
          acGateKind C (inputMaxEll (Fin.tail v)) (v 0 - p * inputMaxEll (Fin.tail v))) :=
        (Generated.comp2 hKind hArg1 hgIdx).of_eq fun v => by simp [ell_inputMaxArg]
      have hAr1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
          acGateArity C (inputMaxEll (Fin.tail v)) (v 0 - p * inputMaxEll (Fin.tail v))) :=
        (Generated.comp2 hAr hArg1 hgIdx).of_eq fun v => by simp [ell_inputMaxArg]
      -- Child wire `acGateWire C (inputMaxEll x) g a` evaluated via `E`.
      have hChildW : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          acGateWire C (inputMaxEll (fun i => w i.succ.succ))
            (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0)) :=
        (Generated.comp3 hWire (Generated.reindex hArgGen (fun i => i.succ.succ))
          (H.sub (.proj 1) (Generated.reindex hpnGen (fun i => i.succ.succ))) (.proj 0)).of_eq
          fun w => by simp [ell_inputMaxArg]
      have hChildE : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          E (Fin.cons (acGateWire C (inputMaxEll (fun i => w i.succ.succ))
            (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
            (fun i => w i.succ.succ))) :=
        Generated.apply_cons hE hChildW (fun i => .proj i.succ.succ)
      -- `.not`: `1 - E(child 0, x)`.
      have hNot := H.sub (H.one (p + 1))
        (Generated.apply_cons hChildE (H.zero (p + 1)) (fun i => .proj i))
      -- `.and`: `∀ a ≤ ell (M x), a < arity → E(child a, x) = 1`.
      have hAr2 : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          acGateArity C (inputMaxEll (fun i => w i.succ.succ))
            (w 1 - p * inputMaxEll (fun i => w i.succ.succ))) :=
        Generated.reindex hAr1 Fin.succ
      have hAndBody : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          if w 0 < acGateArity C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) →
            E (Fin.cons (acGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
              (fun i => w i.succ.succ)) = 1 then 1 else 0) :=
        (H.ifNat (H.ltInd (.proj 0) hAr2) (H.one (p + 2)) hChildE).of_eq fun w => by
          dsimp only [ifNat]
          have h01 := hE01 (acGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0)) (fun i => w i.succ.succ)
          by_cases hlt : w 0 < acGateArity C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ))
          · simp only [hlt, ↓reduceIte, Nat.one_ne_zero, true_implies]
            interval_cases E (Fin.cons (acGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
              (fun i => w i.succ.succ)) <;> simp
          · simp [hlt]
      have hAnd := H.boundedForall hM1 hAndBody (fun _ _ => by split_ifs <;> omega)
      -- `.or`: `∃ a ≤ ell (M x), a < arity ∧ E(child a, x) = 1`.
      have hOrBody : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          if w 0 < acGateArity C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) ∧
            E (Fin.cons (acGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
              (fun i => w i.succ.succ)) = 1 then 1 else 0) :=
        (H.ifNat (H.ltInd (.proj 0) hAr2) (H.zero (p + 2)) hChildE).of_eq fun w => by
          dsimp only [ifNat]
          have h01 := hE01 (acGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0)) (fun i => w i.succ.succ)
          by_cases hlt : w 0 < acGateArity C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ))
          · simp only [hlt, ↓reduceIte, Nat.one_ne_zero, true_and]
            interval_cases E (Fin.cons (acGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
              (fun i => w i.succ.succ)) <;> simp
          · simp [hlt]
      have hOr := H.boundedExists hM1 hOrBody (fun _ _ => by split_ifs <;> omega)
      have hGateVal := H.ifNat hKind1 hNot
        (H.ifNat (H.eqInd hKind1 (H.one (p + 1))) hOr hAnd)
      have hNext := H.ifNat (H.ltInd (.proj 0) hpn1) hGateVal hRead0
      refine ⟨_, hNext, fun w x => by
        dsimp only [ifNat]; classical
        split_ifs <;> first | exact Nat.zero_le 1 | exact le_rfl | omega |
          exact bool_toNat_le_one _,
        fun x wire hdep => ?_⟩
      classical
      cases wire with
      | input i =>
        rw [Program.trace_input]
        exact ifNat_lt_input_branch rfl _
      | gate g =>
        rw [ifNat, ite_eq_left (by
          simp only [Fin.cons_zero, Fin.tail_cons, encodeWire]
          exact ite_eq_right (by omega))]
        simp only [Fin.cons_zero, Fin.tail_cons, encodeWire, Nat.add_sub_cancel_left]
        let n := inputMaxEll x
        dsimp only [ifNat]
        simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ, Nat.add_sub_cancel_left]
        have hline_eval := Program.lines_eval (C n).program Unbounded.interpretation
          (encodeTupleBits n x) g
        change _ = ((C n).program.eval Unbounded.interpretation (encodeTupleBits n x) g).toNat
        rw [← hline_eval, Line.eval]
        have hArity_g := hArity n g
        have hk_eq : acGateKind C (inputMaxEll x) g.val =
            unboundedOpKind ((C n).program.lines g).op := by
          unfold acGateKind; exact dite_eq_left g.isLt
        have ha_eq : acGateArity C n g.val = ((C n).program.lines g).op.arity := by
          unfold acGateArity; exact dite_eq_left g.isLt
        have hchild_eq : ∀ a : Fin ((C n).program.lines g).op.arity,
            E (Fin.cons (acGateWire C n g.val a.val) x) =
              ((C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
                (((C n).program.lines g).wires a)).toNat := fun a => by
          have hw : acGateWire C n g.val a.val = encodeWire (((C n).program.lines g).wires a) := by
            unfold acGateWire; rw [dite_eq_left g.isLt]; exact dite_eq_left a.isLt
          rw [hw]
          apply hEspec x (((C n).program.lines g).wires a)
          have hlt := program_lines_wireDepth_lt (C n).program g a
          change (C n).program.depths g ≤ e + 1 at hdep
          change (C n).program.wireDepths (((C n).program.lines g).wires a) ≤ e
          omega
        rw [hk_eq]
        generalize (C n).program.lines g = line at hArity_g ha_eq hchild_eq ⊢
        rcases line with ⟨op, wires⟩
        dsimp only at hArity_g ha_eq hchild_eq ⊢
        cases op with
        | not =>
          simp only [unboundedOpKind, ↓reduceIte, Unbounded.interpretation_not]
          have h0 := hchild_eq ⟨0, by decide⟩
          change 1 - E (Fin.cons (acGateWire C n g.val 0) x) =
            (!((C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
              (wires ⟨0, by decide⟩))).toNat
          rw [h0]
          cases (C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
            (wires ⟨0, by decide⟩) <;> rfl
        | and m =>
          simp only [unboundedOpKind, Nat.one_ne_zero, ↓reduceIte, Unbounded.interpretation_and]
          have hm_le : m ≤ ell (M x) := hArity_g.trans (hBound_le x)
          have hiff : (∀ a ≤ ell (M x), (if a < acGateArity C n g.val →
              E (Fin.cons (acGateWire C n g.val a) x) = 1 then 1 else 0) = 1) ↔
              ∀ a : Fin m, (C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
                (wires a) = true := by
            rw [ha_eq]; simp only [Unbounded.Op.arity]
            constructor
            · intro hall a
              have h1 := hall a.val (a.isLt.le.trans hm_le)
              split_ifs at h1 with h2
              have h3 := h2 a.isLt
              rw [hchild_eq a] at h3
              cases hb : (C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
                  (wires a) <;> simp [hb] at h3 ⊢
            · intro hall a _
              rw [ite_eq_left]
              intro hlt
              rw [hchild_eq ⟨a, hlt⟩]
              simpa using hall ⟨a, hlt⟩
          change (if ∀ a ≤ ell (M x), (if a < acGateArity C n g.val →
              E (Fin.cons (acGateWire C n g.val a) x) = 1 then 1 else 0) = 1 then 1 else 0) =
            (decide (∀ j : Fin m, (C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
              (wires j) = true)).toNat
          by_cases hall : ∀ a : Fin m,
              (C n).program.trace Unbounded.interpretation (encodeTupleBits n x) (wires a) = true
          · rw [ite_eq_left (hiff.mpr hall), decide_eq_true hall]; rfl
          · rw [ite_eq_right (fun h => hall (hiff.mp h)), decide_eq_false hall]; rfl
        | or m =>
          simp only [unboundedOpKind, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte, Unbounded.interpretation_or]
          have hm_le : m ≤ ell (M x) := hArity_g.trans (hBound_le x)
          have hiff : (∃ a ≤ ell (M x), (if a < acGateArity C n g.val ∧
              E (Fin.cons (acGateWire C n g.val a) x) = 1 then 1 else 0) = 1) ↔
              ∃ a : Fin m, (C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
                (wires a) = true := by
            rw [ha_eq]; simp only [Unbounded.Op.arity]
            constructor
            · rintro ⟨a, _, ha⟩
              split_ifs at ha with h2
              refine ⟨⟨a, h2.1⟩, ?_⟩
              have h3 := h2.2
              rw [hchild_eq ⟨a, h2.1⟩] at h3
              cases hb : (C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
                  (wires ⟨a, h2.1⟩) <;> simp [hb] at h3 ⊢
            · rintro ⟨a, ha⟩
              refine ⟨a.val, a.isLt.le.trans hm_le, ite_eq_left ⟨a.isLt, ?_⟩⟩
              rw [hchild_eq a]
              simpa using ha
          change (if ∃ a ≤ ell (M x), (if a < acGateArity C n g.val ∧
              E (Fin.cons (acGateWire C n g.val a) x) = 1 then 1 else 0) = 1 then 1 else 0) =
            (decide (∃ j : Fin m, (C n).program.trace Unbounded.interpretation (encodeTupleBits n x)
              (wires j) = true)).toNat
          by_cases hex : ∃ a : Fin m,
              (C n).program.trace Unbounded.interpretation (encodeTupleBits n x) (wires a) = true
          · rw [ite_eq_left (hiff.mpr hex), decide_eq_true hex]; rfl
          · rw [ite_eq_right (fun h => hex (hiff.mp h)), decide_eq_false hex]; rfl
  rcases hEvalW d with ⟨Ed, hEd, hEd01, hEdSpec⟩
  have hOutLenX : Generated acdlBase S (fun x : Fin p → ℕ => outLen (inputMaxEll x)) :=
    (Generated.comp1 hOutLen hArgGen).of_eq fun x => by simp [ell_inputMaxArg]
  have hOutW1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
      acOutWire C (inputMaxEll (Fin.tail v)) (v 0)) :=
    (Generated.comp2 hOutW (Generated.reindex hArgGen Fin.succ) (.proj 0)).of_eq fun v => by
      have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, htail, ell_inputMaxArg]
  have hOutBit : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
      if v 0 < outLen (inputMaxEll (Fin.tail v)) then
        Ed (Fin.cons (acOutWire C (inputMaxEll (Fin.tail v)) (v 0)) (Fin.tail v))
      else 0) :=
    (H.ifNat (H.ltInd (.proj 0) (Generated.reindex hOutLenX Fin.succ)) (H.zero (p + 1))
      (Generated.apply_cons hEd hOutW1 (fun i => .proj i.succ))).of_eq fun v => by
      dsimp only [ifNat]
      have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
      rw [htail]
      by_cases hlt : v 0 < outLen (inputMaxEll (Fin.tail v)) <;> simp [hlt]
  refine (H.bitReconstruct hM hOutBit (fun j x => by
    split_ifs
    · exact hEd01 _ _
    · omega)).of_eq fun x => ?_
  rw [decodeBitsNat_eq_range]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hout_le : outLen (inputMaxEll x) ≤ ell (M x) :=
    (hOut (inputMaxEll x)).trans (hBound_le x)
  rw [← Finset.sum_subset (Finset.range_mono hout_le)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < outLen (inputMaxEll x) := Finset.mem_range.mp hj
    rw [ite_eq_left hjlt, dite_eq_left hjlt]
    congr 1
    have hw : acOutWire C (inputMaxEll x) j =
        encodeWire ((C (inputMaxEll x)).outputs ⟨j, hjlt⟩) := by
      unfold acOutWire; exact dite_eq_left hjlt
    rw [hw]
    exact hEdSpec x ((C (inputMaxEll x)).outputs ⟨j, hjlt⟩)
      ((circuit_outputDepth_le_depth _ _).trans (hDepth (inputMaxEll x)))
  · intro j _ hj
    have hge : ¬j < outLen (inputMaxEll x) := fun h => hj (Finset.mem_range.mpr h)
    simp [hge]

private lemma bcount_sum_bit_two_pow (L : ℕ) (f : ℕ → ℕ) (hf : ∀ j < L, f j ≤ 1) :
    bcount (∑ j ∈ range L, f j * 2 ^ j) = ∑ j ∈ range L, f j := by
  set V := ∑ j ∈ range L, f j * 2 ^ j
  have hVell : ell V ≤ L := ell_le_iff.mpr (sum_bit_lt_two_pow L f hf)
  have hbitV : ∀ j < L, bitFun V j = f j := fun j hj => by
    have hVeq : V = (∑ i ∈ range j, f i * 2 ^ i) + f j * 2 ^ j +
        ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ (j + 1 + i) := by
      have h1 : L = j + 1 + (L - j - 1) := by omega
      dsimp only [V]
      conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
    have hlow := sum_bit_lt_two_pow j f (fun i hi => hf i (by omega))
    have hhi : ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ (j + 1 + i) =
        2 ^ j * (2 * ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, pow_add, pow_one]; ring
    rw [bitFun, hVeq, hhi]
    set lo := ∑ i ∈ range j, f i * 2 ^ i
    set hi := ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ i
    have hrew : lo + f j * 2 ^ j + 2 ^ j * (2 * hi) =
        lo + 2 ^ j * (f j + 2 * hi) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlow,
      zero_add, Nat.add_mul_mod_self_left]
    have := hf j hj; omega
  rw [bcount_eq_sum]
  rw [Finset.sum_subset (Finset.range_mono hVell) fun u _ hu =>
    bitFun_eq_zero_of_ell_le (by simp only [Finset.mem_range] at hu; omega)]
  exact Finset.sum_congr rfl fun j hj => hbitV j (Finset.mem_range.mp hj)

private lemma sum_range_ite_eq_weight {m : ℕ} (f : Fin m → Bool) (g : ℕ → ℕ)
    (hg : ∀ a : Fin m, g a.val = (f a).toNat) :
    (∑ j ∈ range m, if j < m ∧ g j = 1 then 1 else 0) = BitString.weight f := by
  unfold BitString.weight
  rw [Finset.card_filter]
  have hfn : (∑ i : Fin m, if f i = true then 1 else 0) =
      ∑ j ∈ range m, if h : j < m then if f ⟨j, h⟩ = true then 1 else 0 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      if h : j < m then if f ⟨j, h⟩ = true then 1 else 0 else 0)]
    refine Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.isLt]
  rw [hfn]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < m := Finset.mem_range.mp hj
  rw [dite_eq_left hjlt, hg ⟨j, hjlt⟩]
  cases f ⟨j, hjlt⟩ <;> simp [hjlt]

/-- General-DAG constant-depth evaluation on `Cslib.Circuits.Circuit Unbounded.extSignature`
with `majority` gates: if `C` has depth `≤ d`, polynomial size/arity/output-length bound
`(n + 1)^K`, and its direct connection functions belong to `ACDL`, then the integer function
computed by `C` belongs to `TCDLStar`. -/
theorem eval_majority_circuit_mem_TCDLStar {p d K : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n))
    (hDepth : ∀ n, (C n).depth ≤ d)
    (hOut : ∀ n, outLen n ≤ (n + 2) ^ K)
    (hArity : ∀ n (g : Fin (C n).size), ((C n).program.lines g).op.arity ≤ (n + 2) ^ K)
    (hOutLen : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => outLen (ell (v 0))))
    (hKind : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => tcGateKind C (ell (v 0)) (v 1)))
    (hAr : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => tcGateArity C (ell (v 0)) (v 1)))
    (hWire : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 3 → ℕ => tcGateWire C (ell (v 0)) (v 1) (v 2)))
    (hOutW : Generated acdlBase { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => tcOutWire C (ell (v 0)) (v 1))) :
    Generated acdlBase { hasODE2Star := true, hasODE3 := true }
      (fun x : Fin p → ℕ =>
        decodeBitsNat ((C (inputMaxEll x)).eval (Unbounded.extInterpretation majority)
          (encodeTupleBits (inputMaxEll x) x))) := by
  have H := hasACDLCore_TCDLStar
  let S : SchemaFlags := { hasODE2Star := true, hasODE3 := true }
  have hLift : ∀ {q : ℕ} {f : (Fin q → ℕ) → ℕ},
      Generated acdlBase { hasODE2 := true, hasODE3 := true } f →
      Generated acdlBase S f := fun {q} {f} hf => by
    have hf' : f ∈ ACDL q := hf
    rw [acdl_eq_cloteA0] at hf'
    exact H.cloteA0_subset q hf'
  have hbcount1 : ∀ {q : ℕ} {a : (Fin q → ℕ) → ℕ},
      Generated acdlBase S a → Generated acdlBase S (fun x => bcount (a x)) := fun ha =>
    (Generated.comp1 bcount_mem_TCDLStar ha).of_eq fun _ => rfl
  have hOutLen' := hLift hOutLen
  have hKind' := hLift hKind
  have hAr' := hLift hAr
  have hWire' := hLift hWire
  have hOutW' := hLift hOutW
  obtain ⟨T, hT, hTge⟩ := tupleClock_gen H p
  obtain ⟨M, hM, hBound_le⟩ : ∃ M : (Fin p → ℕ) → ℕ, Generated acdlBase S M ∧
      ∀ x : Fin p → ℕ, (inputMaxEll x + 2) ^ K ≤ ell (M x) :=
    ⟨fun x => polyClock (K + 1) (2 * T x + 1), H.polyClock_gen (K + 1) (H.binSucc1 hT), fun x => by
      have h1 : inputMaxEll x + 1 ≤ ell (T x) := by
        have hsup : inputMaxEll x ≤ ∑ i : Fin p, ell (x i) :=
          Finset.sup_le fun i _ =>
            Finset.single_le_sum (f := fun j : Fin p => ell (x j))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have := hTge x; omega
      have h2 := ell_polyClock_ge (K + 1) (2 * T x + 1)
      have h3 : ell (2 * T x + 1) = ell (T x) + 1 := ell_two_mul_add_one (T x)
      rw [h3] at h2
      calc (inputMaxEll x + 2) ^ K ≤ (ell (T x) + 2) ^ K := Nat.pow_le_pow_left (by omega) K
        _ ≤ (ell (T x) + 2) ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ ell (polyClock (K + 1) (2 * T x + 1)) := h2⟩
  have hArgGen : Generated acdlBase S (fun x : Fin p → ℕ => inputMaxArg x) := H.inputMaxArg_gen p
  have hnGen : Generated acdlBase S (fun x : Fin p → ℕ => inputMaxEll x) := H.inputMaxEll_gen p
  have hpnGen : Generated acdlBase S (fun x : Fin p → ℕ => p * inputMaxEll x) := H.constMul p hnGen
  have hReadBase : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
      if h : v 0 < p * inputMaxEll (Fin.tail v) then
        (encodeTupleBits (inputMaxEll (Fin.tail v)) (Fin.tail v) ⟨v 0, h⟩).toNat
      else 0) := by
    refine (Generated.comp (H.readInputWire_gen p)
      (gs := Fin.cons (fun v : Fin (p + 1) → ℕ => v 0)
        (Fin.cons (fun v => inputMaxEll (Fin.tail v)) (fun i v => v i.succ))) ?_).of_eq fun v => rfl
    intro idx
    exact Fin.cases (.proj 0)
      (fun idx => Fin.cases (Generated.reindex hnGen Fin.succ) (fun i => .proj i.succ) idx) idx
  have hEvalW : ∀ e : ℕ, ∃ E : (Fin (p + 1) → ℕ) → ℕ,
      Generated acdlBase S E ∧
      (∀ w (x : Fin p → ℕ), E (Fin.cons w x) ≤ 1) ∧
      (∀ (x : Fin p → ℕ) (wire : Wire (p * inputMaxEll x) (C (inputMaxEll x)).size),
        (C (inputMaxEll x)).program.wireDepths wire ≤ e →
        E (Fin.cons (encodeWire wire) x) =
          ((C (inputMaxEll x)).program.trace (Unbounded.extInterpretation majority)
            (encodeTupleBits (inputMaxEll x) x) wire).toNat) := by
    intro e
    induction e with
    | zero =>
      refine ⟨_, hReadBase, fun w x => by
        simp only [Fin.cons_zero, Fin.tail_cons]
        split_ifs
        · exact bool_toNat_le_one _
        · omega, fun x wire hdep => ?_⟩
      cases wire with
      | input i =>
        change (if h : i.val < p * inputMaxEll x then
          (encodeTupleBits (inputMaxEll x) x ⟨i.val, h⟩).toNat else 0) = _
        rw [dite_eq_left i.isLt, Program.trace_input]
      | gate g =>
        exfalso
        have hdep_pos : ∀ {m k : ℕ} (prog : Program Unbounded.extSignature m k) (j : Fin k),
            0 < prog.depths j := by
          intro m k prog j
          induction prog with
          | empty => exact Fin.elim0 j
          | gate q line ih =>
            cases j using Fin.lastCases with
            | last => simp [Program.depths, Line.depth]
            | cast j => simpa [Program.depths] using ih j
        have := hdep_pos (C (inputMaxEll x)).program g
        change (C (inputMaxEll x)).program.depths g ≤ 0 at hdep
        omega
    | succ e ih =>
      rcases ih with ⟨E, hE, hE01, hEspec⟩
      have hRead0 := hReadBase
      have hArg1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ => inputMaxArg (Fin.tail v)) :=
        Generated.reindex hArgGen Fin.succ
      have hpn1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ => p * inputMaxEll (Fin.tail v)) :=
        Generated.reindex hpnGen Fin.succ
      have hM1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ => M (Fin.tail v)) :=
        Generated.reindex hM Fin.succ
      have hgIdx : Generated acdlBase S
          (fun v : Fin (p + 1) → ℕ => v 0 - p * inputMaxEll (Fin.tail v)) :=
        H.sub (.proj 0) hpn1
      have hKind1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
          tcGateKind C (inputMaxEll (Fin.tail v)) (v 0 - p * inputMaxEll (Fin.tail v))) :=
        (Generated.comp2 hKind' hArg1 hgIdx).of_eq fun v => by simp [ell_inputMaxArg]
      have hAr1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
          tcGateArity C (inputMaxEll (Fin.tail v)) (v 0 - p * inputMaxEll (Fin.tail v))) :=
        (Generated.comp2 hAr' hArg1 hgIdx).of_eq fun v => by simp [ell_inputMaxArg]
      have hChildW : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          tcGateWire C (inputMaxEll (fun i => w i.succ.succ))
            (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0)) :=
        (Generated.comp3 hWire' (Generated.reindex hArgGen (fun i => i.succ.succ))
          (H.sub (.proj 1) (Generated.reindex hpnGen (fun i => i.succ.succ))) (.proj 0)).of_eq
          fun w => by simp [ell_inputMaxArg]
      have hChildE : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          E (Fin.cons (tcGateWire C (inputMaxEll (fun i => w i.succ.succ))
            (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
            (fun i => w i.succ.succ))) :=
        Generated.apply_cons hE hChildW (fun i => .proj i.succ.succ)
      have hAr2 : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          tcGateArity C (inputMaxEll (fun i => w i.succ.succ))
            (w 1 - p * inputMaxEll (fun i => w i.succ.succ))) :=
        Generated.reindex hAr1 Fin.succ
      have hNot := H.sub (H.one (p + 1))
        (Generated.apply_cons hChildE (H.zero (p + 1)) (fun i => .proj i))
      have hAndBody : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          if w 0 < tcGateArity C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) →
            E (Fin.cons (tcGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
              (fun i => w i.succ.succ)) = 1 then 1 else 0) :=
        (H.ifNat (H.ltInd (.proj 0) hAr2) (H.one (p + 2)) hChildE).of_eq fun w => by
          dsimp only [ifNat]
          have h01 := hE01 (tcGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0)) (fun i => w i.succ.succ)
          by_cases hlt : w 0 < tcGateArity C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ))
          · simp only [hlt, ↓reduceIte, Nat.one_ne_zero, true_implies]
            interval_cases E (Fin.cons (tcGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
              (fun i => w i.succ.succ)) <;> simp
          · simp [hlt]
      have hAnd := H.boundedForall hM1 hAndBody (fun _ _ => by split_ifs <;> omega)
      have hOrBody : Generated acdlBase S (fun w : Fin (p + 2) → ℕ =>
          if w 0 < tcGateArity C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) ∧
            E (Fin.cons (tcGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
              (fun i => w i.succ.succ)) = 1 then 1 else 0) :=
        (H.ifNat (H.ltInd (.proj 0) hAr2) (H.zero (p + 2)) hChildE).of_eq fun w => by
          dsimp only [ifNat]
          have h01 := hE01 (tcGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0)) (fun i => w i.succ.succ)
          by_cases hlt : w 0 < tcGateArity C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ))
          · simp only [hlt, ↓reduceIte, Nat.one_ne_zero, true_and]
            interval_cases E (Fin.cons (tcGateWire C (inputMaxEll (fun i => w i.succ.succ))
              (w 1 - p * inputMaxEll (fun i => w i.succ.succ)) (w 0))
              (fun i => w i.succ.succ)) <;> simp
          · simp [hlt]
      have hOr := H.boundedExists hM1 hOrBody (fun _ _ => by split_ifs <;> omega)
      -- Majority gate: `arity ≤ 2 * bcount(∑_{a < arity} E(child a) * 2^a)`.
      have hMajVec := H.bitReconstruct hM1 hOrBody (fun _ _ => by split_ifs <;> omega)
      have hMajCnt := hbcount1 hMajVec
      have hMaj := H.leInd hAr1 (H.twoMul hMajCnt)
      have hGateVal := H.ifNat hKind1 hNot
        (H.ifNat (H.eqInd hKind1 (H.one (p + 1)))
          (H.ifNat (H.eqInd hKind1 (H.const (p + 1) 2)) hMaj hOr) hAnd)
      have hNext := H.ifNat (H.ltInd (.proj 0) hpn1) hGateVal hRead0
      refine ⟨_, hNext, fun w x => by
        dsimp only [ifNat]; classical
        split_ifs <;> first | exact Nat.zero_le 1 | exact le_rfl | omega |
          exact bool_toNat_le_one _,
        fun x wire hdep => ?_⟩
      classical
      cases wire with
      | input i =>
        rw [Program.trace_input]
        exact ifNat_lt_input_branch rfl _
      | gate g =>
        rw [ifNat, ite_eq_left (by
          simp only [Fin.cons_zero, Fin.tail_cons, encodeWire]
          exact ite_eq_right (by omega))]
        simp only [Fin.cons_zero, Fin.tail_cons, encodeWire, Nat.add_sub_cancel_left]
        let n := inputMaxEll x
        dsimp only [ifNat]
        simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ, Nat.add_sub_cancel_left]
        have hline_eval := Program.lines_eval (C n).program (Unbounded.extInterpretation majority)
          (encodeTupleBits n x) g
        change _ = ((C n).program.eval (Unbounded.extInterpretation majority)
          (encodeTupleBits n x) g).toNat
        rw [← hline_eval, Line.eval]
        have hArity_g := hArity n g
        have hk_eq : tcGateKind C (inputMaxEll x) g.val =
            extOpKind ((C n).program.lines g).op := by
          unfold tcGateKind; exact dite_eq_left g.isLt
        have ha_eq : tcGateArity C n g.val = ((C n).program.lines g).op.arity := by
          unfold tcGateArity; exact dite_eq_left g.isLt
        have hchild_eq : ∀ a : Fin ((C n).program.lines g).op.arity,
            E (Fin.cons (tcGateWire C n g.val a.val) x) =
              ((C n).program.trace (Unbounded.extInterpretation majority) (encodeTupleBits n x)
                (((C n).program.lines g).wires a)).toNat := fun a => by
          have hw : tcGateWire C n g.val a.val = encodeWire (((C n).program.lines g).wires a) := by
            unfold tcGateWire; rw [dite_eq_left g.isLt]; exact dite_eq_left a.isLt
          rw [hw]
          apply hEspec x (((C n).program.lines g).wires a)
          have hlt := program_lines_wireDepth_lt (C n).program g a
          change (C n).program.depths g ≤ e + 1 at hdep
          change (C n).program.wireDepths (((C n).program.lines g).wires a) ≤ e
          omega
        rw [hk_eq]
        generalize (C n).program.lines g = line at hArity_g ha_eq hchild_eq ⊢
        rcases line with ⟨op, wires⟩
        dsimp only at hArity_g ha_eq hchild_eq ⊢
        cases op with
        | ac op =>
          cases op with
          | not =>
            simp only [extOpKind, unboundedOpKind, ↓reduceIte,
              Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
            have h0 := hchild_eq ⟨0, by decide⟩
            change 1 - E (Fin.cons (tcGateWire C n g.val 0) x) =
              (!((C n).program.trace (Unbounded.extInterpretation majority) (encodeTupleBits n x)
                (wires ⟨0, by decide⟩))).toNat
            rw [h0]
            cases (C n).program.trace (Unbounded.extInterpretation majority) (encodeTupleBits n x)
              (wires ⟨0, by decide⟩) <;> rfl
          | and m =>
            simp only [extOpKind, unboundedOpKind, Nat.one_ne_zero, ↓reduceIte,
              Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
            have hm_le : m ≤ ell (M x) := hArity_g.trans (hBound_le x)
            have hiff : (∀ a ≤ ell (M x), (if a < tcGateArity C n g.val →
                E (Fin.cons (tcGateWire C n g.val a) x) = 1 then 1 else 0) = 1) ↔
                ∀ a : Fin m, (C n).program.trace (Unbounded.extInterpretation majority)
                  (encodeTupleBits n x) (wires a) = true := by
              rw [ha_eq]; simp only [Unbounded.ExtOp.arity, Unbounded.Op.arity]
              constructor
              · intro hall a
                have h1 := hall a.val (a.isLt.le.trans hm_le)
                split_ifs at h1 with h2
                have h3 := h2 a.isLt
                rw [hchild_eq a] at h3
                cases hb : (C n).program.trace (Unbounded.extInterpretation majority)
                    (encodeTupleBits n x) (wires a) <;> simp [hb] at h3 ⊢
              · intro hall a _
                rw [ite_eq_left]
                intro hlt
                rw [hchild_eq ⟨a, hlt⟩]
                simpa using hall ⟨a, hlt⟩
            change (if ∀ a ≤ ell (M x), (if a < tcGateArity C n g.val →
                E (Fin.cons (tcGateWire C n g.val a) x) = 1 then 1 else 0) = 1 then 1 else 0) =
              (decide (∀ j : Fin m, (C n).program.trace (Unbounded.extInterpretation majority)
                (encodeTupleBits n x) (wires j) = true)).toNat
            by_cases hall : ∀ a : Fin m,
                (C n).program.trace (Unbounded.extInterpretation majority) (encodeTupleBits n x)
                  (wires a) = true
            · rw [ite_eq_left (hiff.mpr hall), decide_eq_true hall]; rfl
            · rw [ite_eq_right (fun h => hall (hiff.mp h)), decide_eq_false hall]; rfl
          | or m =>
            simp only [extOpKind, unboundedOpKind, show (2 : ℕ) ≠ 0 by decide,
              show (2 : ℕ) ≠ 1 by decide, Nat.one_ne_zero, ↓reduceIte,
              Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
            have hm_le : m ≤ ell (M x) := hArity_g.trans (hBound_le x)
            have hiff : (∃ a ≤ ell (M x), (if a < tcGateArity C n g.val ∧
                E (Fin.cons (tcGateWire C n g.val a) x) = 1 then 1 else 0) = 1) ↔
                ∃ a : Fin m, (C n).program.trace (Unbounded.extInterpretation majority)
                  (encodeTupleBits n x) (wires a) = true := by
              rw [ha_eq]; simp only [Unbounded.ExtOp.arity, Unbounded.Op.arity]
              constructor
              · rintro ⟨a, _, ha⟩
                split_ifs at ha with h2
                refine ⟨⟨a, h2.1⟩, ?_⟩
                have h3 := h2.2
                rw [hchild_eq ⟨a, h2.1⟩] at h3
                cases hb : (C n).program.trace (Unbounded.extInterpretation majority)
                    (encodeTupleBits n x) (wires ⟨a, h2.1⟩) <;> simp [hb] at h3 ⊢
              · rintro ⟨a, ha⟩
                refine ⟨a.val, a.isLt.le.trans hm_le, ite_eq_left ⟨a.isLt, ?_⟩⟩
                rw [hchild_eq a]
                simpa using ha
            change (if ∃ a ≤ ell (M x), (if a < tcGateArity C n g.val ∧
                E (Fin.cons (tcGateWire C n g.val a) x) = 1 then 1 else 0) = 1 then 1 else 0) =
              (decide (∃ j : Fin m, (C n).program.trace (Unbounded.extInterpretation majority)
                (encodeTupleBits n x) (wires j) = true)).toNat
            by_cases hex : ∃ a : Fin m,
                (C n).program.trace (Unbounded.extInterpretation majority) (encodeTupleBits n x)
                  (wires a) = true
            · rw [ite_eq_left (hiff.mpr hex), decide_eq_true hex]; rfl
            · rw [ite_eq_right (fun h => hex (hiff.mp h)), decide_eq_false hex]; rfl
        | gate m =>
          simp only [extOpKind, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Unbounded.extInterpretation_gate,
            majority, threshold_apply]
          have hm_le : m ≤ ell (M x) := hArity_g.trans (hBound_le x)
          have hwt : bcount (∑ j ∈ range (ell (M x)),
              (if j < tcGateArity C n g.val ∧
                E (Fin.cons (tcGateWire C n g.val j) x) = 1 then 1 else 0) * 2 ^ j) =
              BitString.weight (fun a : Fin m =>
                (C n).program.trace (Unbounded.extInterpretation majority) (encodeTupleBits n x)
                  (wires a)) := by
            rw [bcount_sum_bit_two_pow _ _ (fun _ _ => by split_ifs <;> omega)]
            rw [ha_eq]; simp only [Unbounded.ExtOp.arity]
            rw [← Finset.sum_subset (Finset.range_mono hm_le)]
            · exact sum_range_ite_eq_weight
                (fun a : Fin m => (C n).program.trace (Unbounded.extInterpretation majority)
                  (encodeTupleBits n x) (wires a))
                (fun j => E (Fin.cons (tcGateWire C n g.val j) x))
                (fun a => hchild_eq a)
            · intro j _ hj; exact ite_eq_right fun h => hj (Finset.mem_range.mpr h.1)
          change (if tcGateArity C n g.val ≤ 2 * bcount (∑ j ∈ range (ell (M x)),
              (if j < tcGateArity C n g.val ∧
                E (Fin.cons (tcGateWire C n g.val j) x) = 1 then 1 else 0) * 2 ^ j)
            then 1 else 0) =
            (decide ((m + 1) / 2 ≤ BitString.weight (fun a : Fin m =>
              (C n).program.trace (Unbounded.extInterpretation majority) (encodeTupleBits n x)
                (wires a)))).toNat
          rw [hwt, ha_eq]
          simp only [Unbounded.ExtOp.arity]
          set wv := BitString.weight (fun a : Fin m =>
            (C n).program.trace (Unbounded.extInterpretation majority) (encodeTupleBits n x)
              (wires a))
          have hiff : m ≤ 2 * wv ↔ (m + 1) / 2 ≤ wv := by omega
          by_cases hmaj : (m + 1) / 2 ≤ wv
          · rw [ite_eq_left (hiff.mpr hmaj), decide_eq_true hmaj]; rfl
          · rw [ite_eq_right (fun h => hmaj (hiff.mp h)), decide_eq_false hmaj]; rfl
  rcases hEvalW d with ⟨Ed, hEd, hEd01, hEdSpec⟩
  have hOutLenX : Generated acdlBase S (fun x : Fin p → ℕ => outLen (inputMaxEll x)) :=
    (Generated.comp1 hOutLen' hArgGen).of_eq fun x => by simp [ell_inputMaxArg]
  have hOutW1 : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
      tcOutWire C (inputMaxEll (Fin.tail v)) (v 0)) :=
    (Generated.comp2 hOutW' (Generated.reindex hArgGen Fin.succ) (.proj 0)).of_eq fun v => by
      have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, htail, ell_inputMaxArg]
  have hOutBit : Generated acdlBase S (fun v : Fin (p + 1) → ℕ =>
      if v 0 < outLen (inputMaxEll (Fin.tail v)) then
        Ed (Fin.cons (tcOutWire C (inputMaxEll (Fin.tail v)) (v 0)) (Fin.tail v))
      else 0) :=
    (H.ifNat (H.ltInd (.proj 0) (Generated.reindex hOutLenX Fin.succ)) (H.zero (p + 1))
      (Generated.apply_cons hEd hOutW1 (fun i => .proj i.succ))).of_eq fun v => by
      dsimp only [ifNat]
      have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
      rw [htail]
      by_cases hlt : v 0 < outLen (inputMaxEll (Fin.tail v)) <;> simp [hlt]
  refine (H.bitReconstruct hM hOutBit (fun j x => by
    split_ifs
    · exact hEd01 _ _
    · omega)).of_eq fun x => ?_
  rw [decodeBitsNat_eq_range]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hout_le : outLen (inputMaxEll x) ≤ ell (M x) :=
    (hOut (inputMaxEll x)).trans (hBound_le x)
  rw [← Finset.sum_subset (Finset.range_mono hout_le)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < outLen (inputMaxEll x) := Finset.mem_range.mp hj
    rw [ite_eq_left hjlt, dite_eq_left hjlt]
    congr 1
    have hw : tcOutWire C (inputMaxEll x) j =
        encodeWire ((C (inputMaxEll x)).outputs ⟨j, hjlt⟩) := by
      unfold tcOutWire; exact dite_eq_left hjlt
    rw [hw]
    exact hEdSpec x ((C (inputMaxEll x)).outputs ⟨j, hjlt⟩)
      ((circuit_outputDepth_le_depth _ _).trans (hDepth (inputMaxEll x)))
  · intro j _ hj
    have hge : ¬j < outLen (inputMaxEll x) := fun h => hj (Finset.mem_range.mpr h)
    simp [hge]

/-! ### Semantic Wire, Gate, and Evaluation Projection Lemmas -/

@[simp] theorem encodeWire_input {n g : ℕ} (i : Fin n) :
    encodeWire (g := g) (.input i) = i.val := rfl

@[simp] theorem encodeWire_gate {n g : ℕ} (j : Fin g) :
    encodeWire (n := n) (.gate j) = n + j.val := rfl

@[simp] theorem unboundedOpKind_not : unboundedOpKind .not = 0 := rfl

@[simp] theorem unboundedOpKind_and (m : ℕ) : unboundedOpKind (.and m) = 1 := rfl

@[simp] theorem unboundedOpKind_or (m : ℕ) : unboundedOpKind (.or m) = 2 := rfl

@[simp] theorem extOpKind_ac (op : Unbounded.Op) : extOpKind (.ac op) = unboundedOpKind op := rfl

@[simp] theorem extOpKind_gate (m : ℕ) : extOpKind (.gate m) = 3 := rfl

theorem inputMaxEll_eq_sup {p : ℕ} (x : Fin p → ℕ) :
    inputMaxEll x = Finset.univ.sup (fun i : Fin p => ell (x i)) := rfl

theorem encodeTupleBits_eq_dite {p : ℕ} (n : ℕ) (x : Fin p → ℕ) (idx : Fin (p * n)) :
    encodeTupleBits n x idx =
      if h : n = 0 then false
      else
        let i : Fin p := ⟨idx.val / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)).mpr idx.isLt⟩
        (x i).testBit (idx.val % n) := rfl

theorem decodeBitsNat_eq_sum {m : ℕ} (y : BitString m) :
    decodeBitsNat y = ∑ j : Fin m, (y j).toNat * 2 ^ j.val := rfl

theorem acGateKind_eq_dite {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (n g : ℕ) :
    acGateKind C n g =
      if h : g < (C n).size then unboundedOpKind ((C n).program.lines ⟨g, h⟩).op else 0 := rfl

theorem acGateArity_eq_dite {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (n g : ℕ) :
    acGateArity C n g =
      if h : g < (C n).size then ((C n).program.lines ⟨g, h⟩).op.arity else 0 := rfl

theorem acGateWire_eq_dite {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (n g a : ℕ) :
    acGateWire C n g a =
      if hg : g < (C n).size then
        let line := (C n).program.lines ⟨g, hg⟩
        if ha : a < line.op.arity then encodeWire (line.wires ⟨a, ha⟩) else 0
      else 0 := rfl

theorem acOutWire_eq_dite {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)) (n j : ℕ) :
    acOutWire C n j =
      if hj : j < outLen n then encodeWire ((C n).outputs ⟨j, hj⟩) else 0 := rfl

theorem tcGateKind_eq_dite {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (n g : ℕ) :
    tcGateKind C n g =
      if h : g < (C n).size then extOpKind ((C n).program.lines ⟨g, h⟩).op else 0 := rfl

theorem tcGateArity_eq_dite {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (n g : ℕ) :
    tcGateArity C n g =
      if h : g < (C n).size then ((C n).program.lines ⟨g, h⟩).op.arity else 0 := rfl

theorem tcGateWire_eq_dite {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (n g a : ℕ) :
    tcGateWire C n g a =
      if hg : g < (C n).size then
        let line := (C n).program.lines ⟨g, hg⟩
        if ha : a < line.op.arity then encodeWire (line.wires ⟨a, ha⟩) else 0
      else 0 := rfl

theorem tcOutWire_eq_dite {p : ℕ} {outLen : ℕ → ℕ}
    (C : ∀ n, Circuit Unbounded.extSignature (p * n) (outLen n)) (n j : ℕ) :
    tcOutWire C n j =
      if hj : j < outLen n then encodeWire ((C n).outputs ⟨j, hj⟩) else 0 := rfl

theorem circuit_eval_apply {σ : Signature} {n m : ℕ} (I : Interpretation σ Bool)
    (C : Circuit σ n m) (x : BitString n) (j : Fin m) :
    C.eval I x j = C.program.trace I x (C.outputs j) := rfl

theorem circuit_outputDepths_apply {σ : Signature} {n m : ℕ} (C : Circuit σ n m) (j : Fin m) :
    C.outputDepths j = C.program.wireDepths (C.outputs j) := rfl

end Papers.arxiv_2508_19392
