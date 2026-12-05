module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin

/-!
# Straight-Line Arithmetic Circuits, Evaluation, and Gate Counts

Straight-line arithmetic DAGs over commutative rings $R$, acyclic evaluation semantics, and
multiplicative/additive gate-count accounting.

## Main declarations

- `Papers.«arxiv-2505.03101».ArithWire`, `ArithGate`, `ArithCircuit`: stage-indexed wires, binary
  arithmetic gates (`add`, `sub`, `mul`), acyclic evaluation (`gateVal`, `wireVal`, `eval`,
  `Computes`), and gate counts (`mulCount`, `addCount`, `totalCount`, `totalCount_eq_size`).

## Source correspondence

Supports the arithmetic and bit-operation complexity accounting in
`main.tex` (Sections 2–5).
-/

@[expose] public section

namespace Papers.arxiv_2505_03101

open Finset

/-! ### Stage Wires -/

/-- A wire at stage $k \in \mathbb{N}$ over ring $R$ and input type $\alpha$. -/
inductive ArithWire (R α : Type*) (k : ℕ) : Type _ where
  | const (c : R) : ArithWire R α k
  | input (x : α) : ArithWire R α k
  | gate (j : Fin k) : ArithWire R α k
  deriving DecidableEq

namespace ArithWire

section Defs

variable {R α γ : Type*} {k m : ℕ}

/-- Widens the stage index of a wire from $k$ to $m \ge k$. -/
def castLE (h : k ≤ m) : ArithWire R α k → ArithWire R α m
  | .const c => .const c
  | .input x => .input x
  | .gate j => .gate (j.castLE h)

/-- Shifts all gate references in a wire upward by $s$. -/
def shiftGates (s : ℕ) : ArithWire R α k → ArithWire R α (s + k)
  | .const c => .const c
  | .input x => .input x
  | .gate j => .gate ⟨s + j.val, Nat.add_lt_add_left j.isLt s⟩

/-- Relabels input references in a wire along `f : α → γ`. -/
def mapInput (f : α → γ) : ArithWire R α k → ArithWire R γ k
  | .const c => .const c
  | .input x => .input (f x)
  | .gate j => .gate j

/-- Substitutes each input reference in a wire with a stage-$k$ wire over $\gamma$. -/
def substInput (f : α → ArithWire R γ k) : ArithWire R α k → ArithWire R γ k
  | .const c => .const c
  | .input x => f x
  | .gate j => .gate j

/-- Evaluates a stage-$k$ wire given input assignment `v` and previous gate values `prev`. -/
def evalVal (v : α → R) (prev : Fin k → R) : ArithWire R α k → R
  | .const c => c
  | .input x => v x
  | .gate j => prev j

end Defs

section Lemmas

variable {R α γ δ : Type*} {k : ℕ} {c : R} {x : α} {j : Fin k} {s : ℕ}

@[simp, grind =] lemma castLE_const {m : ℕ} {h : k ≤ m} :
    (const c : ArithWire R α k).castLE h = .const c := rfl

@[simp, grind =] lemma castLE_input {m : ℕ} {h : k ≤ m} :
    (input x : ArithWire R α k).castLE h = .input x := rfl

@[simp, grind =] lemma castLE_gate {m : ℕ} {h : k ≤ m} :
    (gate j : ArithWire R α k).castLE h = .gate (j.castLE h) := rfl

@[simp, grind =] lemma castLE_rfl (w : ArithWire R α k) : w.castLE le_rfl = w := by
  cases w <;> rfl

@[simp, grind =] lemma castLE_castLE {m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n)
    (w : ArithWire R α k) : (w.castLE h₁).castLE h₂ = w.castLE (le_trans h₁ h₂) := by
  cases w <;> rfl

@[simp, grind =] lemma shiftGates_const :
    (const c : ArithWire R α k).shiftGates s = .const c := rfl

@[simp, grind =] lemma shiftGates_input :
    (input x : ArithWire R α k).shiftGates s = .input x := rfl

@[simp, grind =] lemma shiftGates_gate :
    (gate j : ArithWire R α k).shiftGates s = .gate ⟨s + j.val, Nat.add_lt_add_left j.isLt s⟩ :=
  rfl

@[simp, grind =] lemma mapInput_const {f : α → γ} :
    (const c : ArithWire R α k).mapInput f = .const c := rfl

@[simp, grind =] lemma mapInput_input {f : α → γ} :
    (input x : ArithWire R α k).mapInput f = .input (f x) := rfl

@[simp, grind =] lemma mapInput_gate {f : α → γ} :
    (gate j : ArithWire R α k).mapInput f = .gate j := rfl

@[simp, grind =] lemma mapInput_id (w : ArithWire R α k) : w.mapInput id = w := by
  cases w <;> rfl

@[simp, grind =] lemma mapInput_comp (g : γ → δ) (f : α → γ) (w : ArithWire R α k) :
    (w.mapInput f).mapInput g = w.mapInput (g ∘ f) := by cases w <;> rfl

@[simp, grind =] lemma mapInput_castLE {m : ℕ} (f : α → γ) (h : k ≤ m) (w : ArithWire R α k) :
    (w.castLE h).mapInput f = (w.mapInput f).castLE h := by cases w <;> rfl

@[simp, grind =] lemma mapInput_shiftGates (f : α → γ) (s : ℕ) (w : ArithWire R α k) :
    (w.shiftGates s).mapInput f = (w.mapInput f).shiftGates s := by cases w <;> rfl

@[simp, grind =] lemma substInput_const {f : α → ArithWire R γ k} :
    (const c : ArithWire R α k).substInput f = .const c := rfl

@[simp, grind =] lemma substInput_input {f : α → ArithWire R γ k} :
    (input x : ArithWire R α k).substInput f = f x := rfl

@[simp, grind =] lemma substInput_gate {f : α → ArithWire R γ k} :
    (gate j : ArithWire R α k).substInput f = .gate j := rfl

@[simp, grind =] lemma substInput_id (w : ArithWire R α k) : w.substInput .input = w := by
  cases w <;> rfl

@[simp, grind =] lemma evalVal_const {v : α → R} {prev : Fin k → R} :
    (const c : ArithWire R α k).evalVal v prev = c := rfl

@[simp, grind =] lemma evalVal_input {v : α → R} {prev : Fin k → R} :
    (input x : ArithWire R α k).evalVal v prev = v x := rfl

@[simp, grind =] lemma evalVal_gate {v : α → R} {prev : Fin k → R} :
    (gate j : ArithWire R α k).evalVal v prev = prev j := rfl

@[simp, grind =] lemma evalVal_castLE {m : ℕ} (h : k ≤ m) (v : α → R) (prev : Fin m → R)
    (w : ArithWire R α k) :
    (w.castLE h).evalVal v prev = w.evalVal v (fun j ↦ prev (j.castLE h)) := by cases w <;> rfl

@[simp, grind =] lemma evalVal_shiftGates (s : ℕ) (v : α → R) (prev : Fin (s + k) → R)
    (w : ArithWire R α k) :
    (w.shiftGates s).evalVal v prev =
      w.evalVal v (fun j ↦ prev ⟨s + j.val, Nat.add_lt_add_left j.isLt s⟩) := by
  cases w <;> rfl

@[simp, grind =] lemma evalVal_mapInput (f : α → γ) (v : γ → R) (prev : Fin k → R)
    (w : ArithWire R α k) :
    (w.mapInput f).evalVal v prev = w.evalVal (v ∘ f) prev := by cases w <;> rfl

@[simp, grind =] lemma evalVal_substInput (f : α → ArithWire R γ k) (v : γ → R) (prev : Fin k → R)
    (w : ArithWire R α k) :
    (w.substInput f).evalVal v prev = w.evalVal (fun x ↦ (f x).evalVal v prev) prev := by
  cases w <;> rfl

end Lemmas

end ArithWire

/-! ### Arithmetic Gates -/

/-- A binary fan-in-$2$ arithmetic gate at stage $k$: addition, subtraction, or multiplication. -/
inductive ArithGate (R α : Type*) (k : ℕ) : Type _ where
  | add (w₁ w₂ : ArithWire R α k) : ArithGate R α k
  | sub (w₁ w₂ : ArithWire R α k) : ArithGate R α k
  | mul (w₁ w₂ : ArithWire R α k) : ArithGate R α k
  deriving DecidableEq

namespace ArithGate

section Defs

variable {R α γ : Type*} {k m : ℕ}

/-- Returns `true` for additive gates (`add` or `sub`) and `false` for `mul`. -/
def isAdd : ArithGate R α k → Bool
  | .add _ _ => true
  | .sub _ _ => true
  | .mul _ _ => false

/-- Returns `true` for multiplicative gates (`mul`) and `false` for additive gates. -/
def isMul : ArithGate R α k → Bool
  | .add _ _ => false
  | .sub _ _ => false
  | .mul _ _ => true

/-- Widens the stage index of a gate from $k$ to $m \ge k$. -/
def castLE (h : k ≤ m) : ArithGate R α k → ArithGate R α m
  | .add w₁ w₂ => .add (w₁.castLE h) (w₂.castLE h)
  | .sub w₁ w₂ => .sub (w₁.castLE h) (w₂.castLE h)
  | .mul w₁ w₂ => .mul (w₁.castLE h) (w₂.castLE h)

/-- Shifts all gate references in a gate upward by $s$. -/
def shiftGates (s : ℕ) : ArithGate R α k → ArithGate R α (s + k)
  | .add w₁ w₂ => .add (w₁.shiftGates s) (w₂.shiftGates s)
  | .sub w₁ w₂ => .sub (w₁.shiftGates s) (w₂.shiftGates s)
  | .mul w₁ w₂ => .mul (w₁.shiftGates s) (w₂.shiftGates s)

/-- Relabels input references in a gate along `f : α → γ`. -/
def mapInput (f : α → γ) : ArithGate R α k → ArithGate R γ k
  | .add w₁ w₂ => .add (w₁.mapInput f) (w₂.mapInput f)
  | .sub w₁ w₂ => .sub (w₁.mapInput f) (w₂.mapInput f)
  | .mul w₁ w₂ => .mul (w₁.mapInput f) (w₂.mapInput f)

/-- Substitutes each input reference in a gate with a stage-$k$ wire over $\gamma$. -/
def substInput (f : α → ArithWire R γ k) : ArithGate R α k → ArithGate R γ k
  | .add w₁ w₂ => .add (w₁.substInput f) (w₂.substInput f)
  | .sub w₁ w₂ => .sub (w₁.substInput f) (w₂.substInput f)
  | .mul w₁ w₂ => .mul (w₁.substInput f) (w₂.substInput f)

/-- Evaluates a stage-$k$ arithmetic gate given inputs `v` and previous gate values `prev`. -/
def evalVal [CommRing R] (v : α → R) (prev : Fin k → R) : ArithGate R α k → R
  | .add w₁ w₂ => w₁.evalVal v prev + w₂.evalVal v prev
  | .sub w₁ w₂ => w₁.evalVal v prev - w₂.evalVal v prev
  | .mul w₁ w₂ => w₁.evalVal v prev * w₂.evalVal v prev

end Defs

section Lemmas

variable {R α γ δ : Type*} {k : ℕ} {w₁ w₂ : ArithWire R α k}

@[simp, grind =] lemma isAdd_add : (add w₁ w₂).isAdd = true := rfl
@[simp, grind =] lemma isAdd_sub : (sub w₁ w₂).isAdd = true := rfl
@[simp, grind =] lemma isAdd_mul : (mul w₁ w₂).isAdd = false := rfl
@[simp, grind =] lemma isMul_add : (add w₁ w₂).isMul = false := rfl
@[simp, grind =] lemma isMul_sub : (sub w₁ w₂).isMul = false := rfl
@[simp, grind =] lemma isMul_mul : (mul w₁ w₂).isMul = true := rfl

/-- Every gate is additive if and only if it is not multiplicative. -/
lemma isAdd_eq_not_isMul (g : ArithGate R α k) : g.isAdd = !g.isMul := by cases g <;> rfl

/-- Every gate is multiplicative if and only if it is not additive. -/
lemma isMul_eq_not_isAdd (g : ArithGate R α k) : g.isMul = !g.isAdd := by cases g <;> rfl

@[simp, grind =] lemma castLE_add {m : ℕ} (h : k ≤ m) :
    (add w₁ w₂).castLE h = .add (w₁.castLE h) (w₂.castLE h) := rfl

@[simp, grind =] lemma castLE_sub {m : ℕ} (h : k ≤ m) :
    (sub w₁ w₂).castLE h = .sub (w₁.castLE h) (w₂.castLE h) := rfl

@[simp, grind =] lemma castLE_mul {m : ℕ} (h : k ≤ m) :
    (mul w₁ w₂).castLE h = .mul (w₁.castLE h) (w₂.castLE h) := rfl

@[simp, grind =] lemma castLE_rfl (g : ArithGate R α k) : g.castLE le_rfl = g := by
  cases g <;> simp

@[simp, grind =] lemma castLE_castLE {m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n)
    (g : ArithGate R α k) : (g.castLE h₁).castLE h₂ = g.castLE (le_trans h₁ h₂) := by
  cases g <;> simp

@[simp, grind =] lemma isAdd_castLE {m : ℕ} (h : k ≤ m) (g : ArithGate R α k) :
    (g.castLE h).isAdd = g.isAdd := by cases g <;> rfl

@[simp, grind =] lemma isMul_castLE {m : ℕ} (h : k ≤ m) (g : ArithGate R α k) :
    (g.castLE h).isMul = g.isMul := by cases g <;> rfl

@[simp, grind =] lemma shiftGates_add (s : ℕ) :
    (add w₁ w₂).shiftGates s = .add (w₁.shiftGates s) (w₂.shiftGates s) := rfl

@[simp, grind =] lemma shiftGates_sub (s : ℕ) :
    (sub w₁ w₂).shiftGates s = .sub (w₁.shiftGates s) (w₂.shiftGates s) := rfl

@[simp, grind =] lemma shiftGates_mul (s : ℕ) :
    (mul w₁ w₂).shiftGates s = .mul (w₁.shiftGates s) (w₂.shiftGates s) := rfl

@[simp, grind =] lemma isAdd_shiftGates (s : ℕ) (g : ArithGate R α k) :
    (g.shiftGates s).isAdd = g.isAdd := by cases g <;> rfl

@[simp, grind =] lemma isMul_shiftGates (s : ℕ) (g : ArithGate R α k) :
    (g.shiftGates s).isMul = g.isMul := by cases g <;> rfl

@[simp, grind =] lemma mapInput_add (f : α → γ) :
    (add w₁ w₂).mapInput f = .add (w₁.mapInput f) (w₂.mapInput f) := rfl

@[simp, grind =] lemma mapInput_sub (f : α → γ) :
    (sub w₁ w₂).mapInput f = .sub (w₁.mapInput f) (w₂.mapInput f) := rfl

@[simp, grind =] lemma mapInput_mul (f : α → γ) :
    (mul w₁ w₂).mapInput f = .mul (w₁.mapInput f) (w₂.mapInput f) := rfl

@[simp, grind =] lemma mapInput_id (g : ArithGate R α k) : g.mapInput id = g := by
  cases g <;> simp

@[simp, grind =] lemma mapInput_comp (h : γ → δ) (f : α → γ) (g : ArithGate R α k) :
    (g.mapInput f).mapInput h = g.mapInput (h ∘ f) := by cases g <;> simp

@[simp, grind =] lemma mapInput_castLE {m : ℕ} (f : α → γ) (h : k ≤ m) (g : ArithGate R α k) :
    (g.castLE h).mapInput f = (g.mapInput f).castLE h := by cases g <;> simp

@[simp, grind =] lemma mapInput_shiftGates (f : α → γ) (s : ℕ) (g : ArithGate R α k) :
    (g.shiftGates s).mapInput f = (g.mapInput f).shiftGates s := by cases g <;> simp

@[simp, grind =] lemma isAdd_mapInput (f : α → γ) (g : ArithGate R α k) :
    (g.mapInput f).isAdd = g.isAdd := by cases g <;> rfl

@[simp, grind =] lemma isMul_mapInput (f : α → γ) (g : ArithGate R α k) :
    (g.mapInput f).isMul = g.isMul := by cases g <;> rfl

@[simp, grind =] lemma substInput_add (f : α → ArithWire R γ k) :
    (add w₁ w₂).substInput f = .add (w₁.substInput f) (w₂.substInput f) := rfl

@[simp, grind =] lemma substInput_sub (f : α → ArithWire R γ k) :
    (sub w₁ w₂).substInput f = .sub (w₁.substInput f) (w₂.substInput f) := rfl

@[simp, grind =] lemma substInput_mul (f : α → ArithWire R γ k) :
    (mul w₁ w₂).substInput f = .mul (w₁.substInput f) (w₂.substInput f) := rfl

@[simp, grind =] lemma substInput_id (g : ArithGate R α k) : g.substInput .input = g := by
  cases g <;> simp

@[simp, grind =] lemma isAdd_substInput (f : α → ArithWire R γ k) (g : ArithGate R α k) :
    (g.substInput f).isAdd = g.isAdd := by cases g <;> rfl

@[simp, grind =] lemma isMul_substInput (f : α → ArithWire R γ k) (g : ArithGate R α k) :
    (g.substInput f).isMul = g.isMul := by cases g <;> rfl

@[simp, grind =] lemma evalVal_add [CommRing R] {v : α → R} {prev : Fin k → R} :
    (add w₁ w₂).evalVal v prev = w₁.evalVal v prev + w₂.evalVal v prev := rfl

@[simp, grind =] lemma evalVal_sub [CommRing R] {v : α → R} {prev : Fin k → R} :
    (sub w₁ w₂).evalVal v prev = w₁.evalVal v prev - w₂.evalVal v prev := rfl

@[simp, grind =] lemma evalVal_mul [CommRing R] {v : α → R} {prev : Fin k → R} :
    (mul w₁ w₂).evalVal v prev = w₁.evalVal v prev * w₂.evalVal v prev := rfl

@[simp, grind =] lemma evalVal_castLE [CommRing R] {m : ℕ} (h : k ≤ m) (v : α → R)
    (prev : Fin m → R) (g : ArithGate R α k) :
    (g.castLE h).evalVal v prev = g.evalVal v (fun j ↦ prev (j.castLE h)) := by cases g <;> simp

@[simp, grind =] lemma evalVal_shiftGates [CommRing R] (s : ℕ) (v : α → R)
    (prev : Fin (s + k) → R) (g : ArithGate R α k) :
    (g.shiftGates s).evalVal v prev =
      g.evalVal v (fun j ↦ prev ⟨s + j.val, Nat.add_lt_add_left j.isLt s⟩) := by
  cases g <;> simp

@[simp, grind =] lemma evalVal_mapInput [CommRing R] (f : α → γ) (v : γ → R) (prev : Fin k → R)
    (g : ArithGate R α k) :
    (g.mapInput f).evalVal v prev = g.evalVal (v ∘ f) prev := by cases g <;> simp

@[simp, grind =] lemma evalVal_substInput [CommRing R] (f : α → ArithWire R γ k) (v : γ → R)
    (prev : Fin k → R) (g : ArithGate R α k) :
    (g.substInput f).evalVal v prev = g.evalVal (fun x ↦ (f x).evalVal v prev) prev := by
  cases g <;> simp

end Lemmas

end ArithGate

/-! ### Straight-Line Arithmetic Circuits -/

/-- A straight-line arithmetic circuit over ring $R$ with input type $\alpha$ and output type
$\beta$. -/
@[ext]
structure ArithCircuit (R α β : Type*) where
  /-- Number of arithmetic gates in the straight-line program. -/
  size : ℕ
  /-- The $k$-th gate, referencing only earlier gates $0, \dots, k - 1$ and inputs. -/
  gates : (k : Fin size) → ArithGate R α k.val
  /-- Wire selecting each output coordinate $b : \beta$. -/
  outputs : β → ArithWire R α size

namespace ArithCircuit

section Evaluation

variable {R α β : Type*}

@[simp] lemma mk_size (s : ℕ) (g : (k : Fin s) → ArithGate R α k.val)
    (o : β → ArithWire R α s) : (mk s g o).size = s := rfl

@[simp] lemma mk_gates (s : ℕ) (g : (k : Fin s) → ArithGate R α k.val)
    (o : β → ArithWire R α s) : (mk s g o).gates = g := rfl

@[simp] lemma mk_outputs (s : ℕ) (g : (k : Fin s) → ArithGate R α k.val)
    (o : β → ArithWire R α s) : (mk s g o).outputs = o := rfl

/-- Value computed at gate `k` of circuit `C` on input assignment `v`. -/
def gateVal [CommRing R] (C : ArithCircuit R α β) (v : α → R) (k : Fin C.size) : R :=
  (C.gates k).evalVal v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `gateVal`. -/
lemma gateVal_eq [CommRing R] (C : ArithCircuit R α β) (v : α → R) (k : Fin C.size) :
    C.gateVal v k = (C.gates k).evalVal v
      (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateVal]

/-- `gateVal` depends only on the pointwise values of the input assignment `v`. -/
lemma gateVal_congr [CommRing R] (C : ArithCircuit R α β) {v₁ v₂ : α → R}
    (hv : ∀ x, v₁ x = v₂ x) (k : Fin C.size) : C.gateVal v₁ k = C.gateVal v₂ k := by
  rw [funext hv]

/-- Two circuits sharing the same first $m$ gates compute identical values on those gates. -/
lemma gateVal_congr_prefix [CommRing R] {β₁ β₂ : Type*}
    {C₁ : ArithCircuit R α β₁} {C₂ : ArithCircuit R α β₂} {m : ℕ}
    (hm₁ : m ≤ C₁.size) (hm₂ : m ≤ C₂.size)
    (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (v : α → R) (k : ℕ) (hk : k < m) :
    C₁.gateVal v ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.gateVal v ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [gateVal_eq, gateVal_eq, hg n hk]; congr 1; ext j
    exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

/-- Evaluates a stage-$k$ wire ($k \le C.\mathrm{size}$) in the environment of circuit `C`. -/
def wireVal [CommRing R] (C : ArithCircuit R α β) (v : α → R) {k : ℕ} (hk : k ≤ C.size)
    (w : ArithWire R α k) : R :=
  w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Definitional expansion of `wireVal`. -/
lemma wireVal_def [CommRing R] (C : ArithCircuit R α β) (v : α → R) {k : ℕ} (hk : k ≤ C.size)
    (w : ArithWire R α k) :
    C.wireVal v hk w =
      w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := rfl

@[simp, grind =] lemma wireVal_const [CommRing R] (C : ArithCircuit R α β) (v : α → R) {k : ℕ}
    (hk : k ≤ C.size) (c : R) : C.wireVal v hk (.const c) = c := rfl

@[simp, grind =] lemma wireVal_input [CommRing R] (C : ArithCircuit R α β) (v : α → R) {k : ℕ}
    (hk : k ≤ C.size) (x : α) : C.wireVal v hk (.input x) = v x := rfl

@[simp, grind =] lemma wireVal_gate [CommRing R] (C : ArithCircuit R α β) (v : α → R) {k : ℕ}
    (hk : k ≤ C.size) (j : Fin k) :
    C.wireVal v hk (.gate j) = C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

@[simp, grind =] lemma wireVal_castLE [CommRing R] (C : ArithCircuit R α β) (v : α → R)
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ C.size) (w : ArithWire R α k) :
    C.wireVal v hm (w.castLE hkm) = C.wireVal v (le_trans hkm hm) w := by simp [wireVal]

/-- Output function computed by circuit `C` on input assignment `v : α → R`. -/
def eval [CommRing R] (C : ArithCircuit R α β) (v : α → R) : β → R :=
  fun b ↦ C.wireVal v le_rfl (C.outputs b)

/-- Definitional expansion of `eval` at output coordinate `b`. -/
lemma eval_def [CommRing R] (C : ArithCircuit R α β) (v : α → R) (b : β) :
    C.eval v b = C.wireVal v le_rfl (C.outputs b) := rfl

/-- `eval` depends only on the pointwise values of the input assignment `v`. -/
lemma eval_congr [CommRing R] (C : ArithCircuit R α β) {v₁ v₂ : α → R}
    (hv : ∀ x, v₁ x = v₂ x) : C.eval v₁ = C.eval v₂ := by rw [funext hv]

/-- Predicate asserting that circuit `C` computes the function `f` on all inputs. -/
def Computes [CommRing R] (C : ArithCircuit R α β) (f : (α → R) → (β → R)) : Prop :=
  ∀ v, C.eval v = f v

/-- Definitional expansion of `Computes`. -/
lemma computes_def [CommRing R] (C : ArithCircuit R α β) (f : (α → R) → (β → R)) :
    C.Computes f = ∀ v, C.eval v = f v := rfl

@[simp, grind =] lemma computes_iff [CommRing R] {C : ArithCircuit R α β}
    {f : (α → R) → (β → R)} : C.Computes f ↔ ∀ v, C.eval v = f v := Iff.rfl

end Evaluation

section Counts

variable {R α β : Type*}

/-- Number of multiplication gates in circuit `C`. -/
def mulCount (C : ArithCircuit R α β) : ℕ := #{k : Fin C.size | (C.gates k).isMul}

/-- Number of addition and subtraction gates in circuit `C`. -/
def addCount (C : ArithCircuit R α β) : ℕ := #{k : Fin C.size | (C.gates k).isAdd}

/-- Total number of arithmetic gates (`addCount + mulCount`) in circuit `C`. -/
def totalCount (C : ArithCircuit R α β) : ℕ := C.addCount + C.mulCount

/-- Definitional expansion of `mulCount`. -/
lemma mulCount_def (C : ArithCircuit R α β) :
    C.mulCount = #{k : Fin C.size | (C.gates k).isMul} := rfl

/-- Definitional expansion of `addCount`. -/
lemma addCount_def (C : ArithCircuit R α β) :
    C.addCount = #{k : Fin C.size | (C.gates k).isAdd} := rfl

/-- Definitional expansion of `totalCount`. -/
lemma totalCount_def (C : ArithCircuit R α β) : C.totalCount = C.addCount + C.mulCount := rfl

/-- The sum of additive and multiplicative gate counts equals the circuit size. -/
lemma totalCount_eq_size (C : ArithCircuit R α β) : C.totalCount = C.size := by
  have hnot : (Finset.univ.filter (fun k : Fin C.size ↦ ((C.gates k).isMul : Prop))) =
      Finset.univ.filter (fun k : Fin C.size ↦ ¬ ((C.gates k).isAdd : Prop)) := by
    ext k; simp [ArithGate.isMul_eq_not_isAdd]
  rw [totalCount_def, addCount_def, mulCount_def, hnot,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- If no gate is multiplicative, then `mulCount` is zero. -/
lemma mulCount_eq_zero_of_forall {C : ArithCircuit R α β}
    (h : ∀ k : Fin C.size, (C.gates k).isMul = false) : C.mulCount = 0 := by
  rw [mulCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; simp [h k]

/-- If no gate is additive, then `addCount` is zero. -/
lemma addCount_eq_zero_of_forall {C : ArithCircuit R α β}
    (h : ∀ k : Fin C.size, (C.gates k).isAdd = false) : C.addCount = 0 := by
  rw [addCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; simp [h k]

/-- If every gate is multiplicative, then `mulCount` equals `size`. -/
lemma mulCount_eq_size_of_forall {C : ArithCircuit R α β}
    (h : ∀ k : Fin C.size, (C.gates k).isMul = true) : C.mulCount = C.size := by
  rw [mulCount_def, Finset.filter_true_of_mem (fun k _ ↦ h k), Finset.card_univ, Fintype.card_fin]

/-- If every gate is additive, then `addCount` equals `size`. -/
lemma addCount_eq_size_of_forall {C : ArithCircuit R α β}
    (h : ∀ k : Fin C.size, (C.gates k).isAdd = true) : C.addCount = C.size := by
  rw [addCount_def, Finset.filter_true_of_mem (fun k _ ↦ h k), Finset.card_univ, Fintype.card_fin]

end Counts

end ArithCircuit

end Papers.arxiv_2505_03101

end
