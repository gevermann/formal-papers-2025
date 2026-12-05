module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Tippeconnic, "Breaking a 5-Bit
   Elliptic Curve Key using a 133-Qubit Quantum Computer", arXiv:2507.10592,
   https://arxiv.org/abs/2507.10592. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2507_10592.ShorCore
import Mathlib.Tactic.Ring

/-!
# Sections 2–7 & Qiskit Code: Gate-Level `3n`-Qubit Shor ECDLP Quantum Circuit

Formalizes the gate-level `3n`-qubit circuit (`15` qubits for `n = 5`) from Sections 2–7 and the
Qiskit implementation of Steve Tippeconnic,
*Breaking a 5-Bit Elliptic Curve Key using a 133-Qubit Quantum Computer* (`arXiv:2507.10592`),
using `Cslib.Quantum.Circuit` (`CslibFrontier`).

## Main definitions

* `Papers.arxiv_2507_10592.bitsToZMod`: canonical little-endian equivalence
  `(Fin n → Bool) ≃ ZMod (2 ^ n)` matching qubit weight `2 ^ i` (`arXiv:2507.10592`, Section 4 &
  Qiskit oracle).
* `Papers.arxiv_2507_10592.bitRev`: bit-reversal involution on `Fin n → Bool` matching the
  endian-flip `bits_to_int(bs) = int(bs[::-1], 2)` (`arXiv:2507.10592`, Section 10 & Qiskit
  post-processing).
* `Papers.arxiv_2507_10592.threeRegEquiv`: partition of `3 * n` qubits into registers
  `a` (wires `0..n-1`), `b` (wires `n..2n-1`), and `p` (wires `2n..3n-1`).
* `Papers.arxiv_2507_10592.hadamardLayerCirc`: `2 * n` placed `Cslib.Quantum.Gate.hadamard`
  gates preparing the uniform superposition on registers `a` and `b` (`arXiv:2507.10592`,
  Section 3 & Qiskit circuit).
* `Papers.arxiv_2507_10592.addConstGate`, `ctrlAddConstGate`, `ecdlpOracleCirc`:
  constant-adder modulo `2 ^ n`, single-qubit controlled adder, and the `2 * n`-gate bitwise
  controlled-adder oracle (`arXiv:2507.10592`, Section 4 & Qiskit oracle).
* `Papers.arxiv_2507_10592.qftGate`, `qftNoSwapsGate`, `shorEcdlpCirc`,
  `shorEcdlpNoSwapsCirc`: the full `3n`-qubit Shor ECDLP circuit with standard QFT and with
  bit-reversed `QFT(n, do_swaps=False)` (`arXiv:2507.10592`, Section 7 & Qiskit circuit).

## Main results

* `Papers.arxiv_2507_10592.hadamardLayerCirc_run_zero_apply`: Step 3 gate-level Hadamard layer
  produces `shorSuperpositionState (2 ^ n)`.
* `Papers.arxiv_2507_10592.ecdlpOracleCirc_eval_ket`: Step 4 bitwise controlled-adder circuit
  computes `|a, b, y⟩ ↦ |a, b, y + a * pIdx + b * qIdx⟩`.
* `Papers.arxiv_2507_10592.shorOracleCirc_run_zero_apply`: Step 5 global state after oracle.
* `Papers.arxiv_2507_10592.shorEcdlpCirc_run_zero_apply` and
  `Papers.arxiv_2507_10592.shorEcdlpCirc_measure_eq_shorOutcome`: exact equivalence between
  the gate-level `3n`-qubit circuit and `shorFinalState` / `shorOutcome`.
* `Papers.arxiv_2507_10592.shorEcdlpNoSwapsCirc_bitRev_measure_eq`: measuring
  `QFT(n, do_swaps=False)` followed by bit-reversal (`bits_to_int`) yields the exact same
  measurement distribution `shorOutcome (2 ^ n) pIdx qIdx`.
-/

public section

namespace Papers.arxiv_2507_10592

open Matrix Finset ZMod Cslib.Quantum

section BitEncoding

/-- Little-endian binary decoding `(Fin n → Bool) → ℕ`:
qubit `i` carries weight `2 ^ i` (`arXiv:2507.10592`, Section 4 & Qiskit oracle). -/
def bitsToNat (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

theorem bitsToNat_lt (n : ℕ) (x : Fin n → Bool) : bitsToNat n x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hinit :
        (∑ i : Fin n, if x i.castSucc then 2 ^ (i.castSucc : ℕ) else 0) =
          bitsToNat n (fun i ↦ x i.castSucc) := rfl
    rw [hinit]
    have h1 := ih (fun i ↦ x i.castSucc)
    have h2 : (if x (Fin.last n) then 2 ^ (Fin.last n : ℕ) else 0) ≤ 2 ^ n := by
      split_ifs <;> simp
    rw [pow_succ']
    omega

/-- Little-endian binary encoding `ℕ → (Fin n → Bool)` via `Nat.testBit`. -/
def natToBits (n : ℕ) (m : ℕ) : Fin n → Bool :=
  fun i ↦ m.testBit i.val

theorem bitsToNat_natToBits_of_lt {n m : ℕ} (hm : m < 2 ^ n) :
    bitsToNat n (natToBits n m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    simp [bitsToNat, hm]
  | succ n ih =>
    have hdiv : m / 2 < 2 ^ n := by
      rw [pow_succ'] at hm
      omega
    rw [bitsToNat, Fin.sum_univ_succ]
    have h0 : (if natToBits (n + 1) m 0 then 2 ^ (0 : Fin (n + 1)).val else 0) = m % 2 := by
      simp only [natToBits, Fin.val_zero, pow_zero, Nat.testBit_zero]
      cases hmod : m % 2 with
      | zero => simp
      | succ k =>
        have hlt2 : m % 2 < 2 := Nat.mod_lt m (by omega)
        have hk : k = 0 := by omega
        subst hk
        simp
    have htail :
        (∑ i : Fin n, if natToBits (n + 1) m i.succ then 2 ^ (i.succ : ℕ) else 0) =
          2 * bitsToNat n (natToBits n (m / 2)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ, pow_succ']
      by_cases h : (m / 2).testBit i.val = true <;> simp [h]
    rw [h0, htail, ih hdiv]
    omega

theorem natToBits_bitsToNat (n : ℕ) (x : Fin n → Bool) :
    natToBits n (bitsToNat n x) = x := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have hsplit :
        bitsToNat (n + 1) x =
          (if x 0 then 1 else 0) + 2 * bitsToNat n (fun i ↦ x i.succ) := by
      rw [bitsToNat, Fin.sum_univ_succ, bitsToNat, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [Fin.val_succ, pow_succ']
      split_ifs <;> simp
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [natToBits, Fin.val_zero, Nat.testBit_zero, hsplit]
      cases hx0 : x 0 <;> simp [Nat.add_mul_mod_self_left]
    · simp only [natToBits, Fin.val_succ, Nat.testBit_succ, hsplit]
      have hdiv :
          ((if x 0 then 1 else 0) + 2 * bitsToNat n (fun k ↦ x k.succ)) / 2 =
            bitsToNat n (fun k ↦ x k.succ) := by
        cases hx0 : x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] <;> omega
      rw [hdiv]
      exact congrFun (ih (fun k ↦ x k.succ)) j

/-- Canonical little-endian equivalence `(Fin n → Bool) ≃ ZMod (2 ^ n)`. -/
def bitsToZMod (n : ℕ) : (Fin n → Bool) ≃ ZMod (2 ^ n) where
  toFun x := (bitsToNat n x : ZMod (2 ^ n))
  invFun z := natToBits n z.val
  left_inv x := by
    change natToBits n ((bitsToNat n x : ZMod (2 ^ n)).val) = x
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt n x), natToBits_bitsToNat]
  right_inv z := by
    change (bitsToNat n (natToBits n z.val) : ZMod (2 ^ n)) = z
    rw [bitsToNat_natToBits_of_lt (ZMod.val_lt z), ZMod.natCast_zmod_val]

theorem bitsToZMod_apply (n : ℕ) (x : Fin n → Bool) :
    bitsToZMod n x = ∑ i : Fin n, if x i then ((2 ^ i.val : ℕ) : ZMod (2 ^ n)) else 0 := by
  change (bitsToNat n x : ZMod (2 ^ n)) = _
  rw [bitsToNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

theorem bitsToZMod_false (n : ℕ) : bitsToZMod n (fun _ ↦ false) = 0 := by
  rw [bitsToZMod_apply]
  simp

theorem bitsToZMod_eq_zero_iff (n : ℕ) (x : Fin n → Bool) :
    bitsToZMod n x = 0 ↔ ∀ i : Fin n, x i = false := by
  rw [← bitsToZMod_false n, (bitsToZMod n).apply_eq_iff_eq, funext_iff]

/-- Bit-reversal permutation on `Fin n → Bool` (`arXiv:2507.10592`, Section 10 & Qiskit
post-processing). -/
def bitRev (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp]
theorem bitRev_apply (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    bitRev n x i = x i.rev := by
  rfl

@[simp]
theorem bitRev_symm (n : ℕ) : (bitRev n).symm = bitRev n := by
  rfl

end BitEncoding

section ThreeRegisterLayout

/-- Wire embedding of the `n`-qubit register `a` into the `3n`-qubit circuit (`wires 0..n-1`). -/
def regAWire (n : ℕ) : Fin n ↪ Fin (3 * n) where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Wire embedding of the `n`-qubit register `b` into the `3n`-qubit circuit (`wires n..2n-1`). -/
def regBWire (n : ℕ) : Fin n ↪ Fin (3 * n) where
  toFun i := ⟨n + i.val, by omega⟩
  inj' i j h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Wire embedding of the `n`-qubit point register `p` into the `3n`-qubit circuit
(`wires 2n..3n-1`). -/
def regPWire (n : ℕ) : Fin n ↪ Fin (3 * n) where
  toFun i := ⟨2 * n + i.val, by omega⟩
  inj' i j h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp]
theorem regAWire_val (n : ℕ) (i : Fin n) : (regAWire n i).val = i.val := by
  rfl

@[simp]
theorem regBWire_val (n : ℕ) (i : Fin n) : (regBWire n i).val = n + i.val := by
  rfl

@[simp]
theorem regPWire_val (n : ℕ) (i : Fin n) : (regPWire n i).val = 2 * n + i.val := by
  rfl

/-- `(n + 1)`-wire embedding `[a[i], p[0], ..., p[n-1]]` for a controlled adder controlled by
qubit `a[i]` (`arXiv:2507.10592`, Section 4 & Qiskit oracle). -/
def ctrlAWires (n : ℕ) (i : Fin n) : Fin (n + 1) ↪ Fin (3 * n) where
  toFun := Fin.cons (regAWire n i) (regPWire n)
  inj' := by
    intro u v
    refine Fin.cases ?_ (fun u' ↦ ?_) u <;> refine Fin.cases ?_ (fun v' ↦ ?_) v <;> intro h
    · rfl
    · exfalso
      have hv := congrArg Fin.val h
      simp only [Fin.cons_zero, Fin.cons_succ, regAWire_val, regPWire_val] at hv
      omega
    · exfalso
      have hv := congrArg Fin.val h
      simp only [Fin.cons_zero, Fin.cons_succ, regAWire_val, regPWire_val] at hv
      omega
    · simp only [Fin.cons_succ] at h
      exact congrArg Fin.succ ((regPWire n).injective h)

/-- `(n + 1)`-wire embedding `[b[i], p[0], ..., p[n-1]]` for a controlled adder controlled by
qubit `b[i]` (`arXiv:2507.10592`, Section 4 & Qiskit oracle). -/
def ctrlBWires (n : ℕ) (i : Fin n) : Fin (n + 1) ↪ Fin (3 * n) where
  toFun := Fin.cons (regBWire n i) (regPWire n)
  inj' := by
    intro u v
    refine Fin.cases ?_ (fun u' ↦ ?_) u <;> refine Fin.cases ?_ (fun v' ↦ ?_) v <;> intro h
    · rfl
    · exfalso
      have hv := congrArg Fin.val h
      simp only [Fin.cons_zero, Fin.cons_succ, regBWire_val, regPWire_val] at hv
      omega
    · exfalso
      have hv := congrArg Fin.val h
      simp only [Fin.cons_zero, Fin.cons_succ, regBWire_val, regPWire_val] at hv
      omega
    · simp only [Fin.cons_succ] at h
      exact congrArg Fin.succ ((regPWire n).injective h)

@[simp]
theorem ctrlAWires_zero (n : ℕ) (i : Fin n) : ctrlAWires n i 0 = regAWire n i := by
  rfl

@[simp]
theorem ctrlAWires_succ (n : ℕ) (i j : Fin n) : ctrlAWires n i j.succ = regPWire n j := by
  rfl

@[simp]
theorem ctrlBWires_zero (n : ℕ) (i : Fin n) : ctrlBWires n i 0 = regBWire n i := by
  rfl

@[simp]
theorem ctrlBWires_succ (n : ℕ) (i j : Fin n) : ctrlBWires n i j.succ = regPWire n j := by
  rfl

/-- Partition of a `3n`-bit string into `(a, b)` and `p` (`n` bits each). -/
def threeRegBitsEquiv (n : ℕ) :
    (Fin (3 * n) → Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) where
  toFun x := ((x ∘ regAWire n, x ∘ regBWire n), x ∘ regPWire n)
  invFun t j :=
    if h1 : j.val < n then t.1.1 ⟨j.val, h1⟩
    else if h2 : j.val < 2 * n then t.1.2 ⟨j.val - n, by omega⟩
    else t.2 ⟨j.val - 2 * n, by omega⟩
  left_inv x := by
    funext j
    dsimp only
    split_ifs with h1 h2
    · rfl
    · exact congrArg x (Fin.ext (by simp [regBWire_val]; omega))
    · exact congrArg x (Fin.ext (by simp [regPWire_val]; omega))
  right_inv t := by
    rcases t with ⟨⟨a, b⟩, p⟩
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) (funext fun i ↦ ?_)
    · dsimp only [Function.comp_apply]
      rw [dite_eq_left (by simp [regAWire_val])]
      exact congrArg a (Fin.ext (regAWire_val n i))
    · dsimp only [Function.comp_apply]
      rw [dite_eq_right (by simp [regBWire_val]), dite_eq_left (by simp [regBWire_val]; omega)]
      exact congrArg b (Fin.ext (by simp [regBWire_val]))
    · dsimp only [Function.comp_apply]
      rw [dite_eq_right (by simp [regPWire_val]; omega),
        dite_eq_right (by simp [regPWire_val])]
      exact congrArg p (Fin.ext (by simp [regPWire_val]))

/-- Full register equivalence `(Fin (3 * n) → Bool) ≃ (ZMod (2 ^ n) × ZMod (2 ^ n)) × ZMod (2 ^ n)`.
-/
def threeRegEquiv (n : ℕ) :
    (Fin (3 * n) → Bool) ≃ (ZMod (2 ^ n) × ZMod (2 ^ n)) × ZMod (2 ^ n) :=
  (threeRegBitsEquiv n).trans
    (((bitsToZMod n).prodCongr (bitsToZMod n)).prodCongr (bitsToZMod n))

@[simp]
theorem threeRegEquiv_apply_fst_fst (n : ℕ) (x : Fin (3 * n) → Bool) :
    (threeRegEquiv n x).1.1 = bitsToZMod n (x ∘ regAWire n) := by
  rfl

@[simp]
theorem threeRegEquiv_apply_fst_snd (n : ℕ) (x : Fin (3 * n) → Bool) :
    (threeRegEquiv n x).1.2 = bitsToZMod n (x ∘ regBWire n) := by
  rfl

@[simp]
theorem threeRegEquiv_apply_snd (n : ℕ) (x : Fin (3 * n) → Bool) :
    (threeRegEquiv n x).2 = bitsToZMod n (x ∘ regPWire n) := by
  rfl

end ThreeRegisterLayout

section HadamardLayer

/-- Single-qubit Hadamard gate placed on wire `w` of an `m`-qubit circuit. -/
noncomputable def hadamardOnWire {m : ℕ} (w : Fin m) : PlacedGate m :=
  ⟨1, Gate.hadamard, ⟨fun _ ↦ w, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

private theorem eval_hadamardOnWire_apply {m : ℕ} (w : Fin m) (ψ : Qubits m) (x : Fin m → Bool) :
    ((hadamardOnWire w).eval ψ).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update x w false) +
          (if x w then -1 else 1) * ψ.ofLp (Function.update x w true)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hterm : ∀ y : Fin m → Bool,
      ((hadamardOnWire w).matrix : Matrix _ _ ℂ) x y * ψ.ofLp y =
        if ∀ j, j ≠ w → x j = y j then
          (if x w && y w then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp y
        else 0 := fun y ↦ by
    unfold hadamardOnWire
    rw [PlacedGate.matrix_apply, Gate.hadamard_apply]
    have hiff :
        (∀ j, (¬∃ i : Fin 1, (⟨fun _ ↦ w, fun _ _ _ ↦ Subsingleton.elim _ _⟩ :
            Fin 1 ↪ Fin m) i = j) → x j = y j) ↔
          (∀ j, j ≠ w → x j = y j) := by
      constructor <;> intro h j hj
      · exact h j (by rintro ⟨_, rfl⟩; exact hj rfl)
      · exact h j (fun heq ↦ hj ⟨0, heq.symm⟩)
    rw [if_congr hiff rfl rfl]
    by_cases h : ∀ j, j ≠ w → x j = y j
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  simp_rw [hterm]
  have hsum :
      (∑ y : Fin m → Bool,
          if ∀ j, j ≠ w → x j = y j then
            (if x w && y w then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp y
          else 0) =
        ∑ y ∈ ({Function.update x w false, Function.update x w true} : Finset (Fin m → Bool)),
          (if x w && y w then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp y := by
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      cases hyw : y w
      · left
        funext j
        by_cases hj : j = w
        · subst hj; simp [hyw]
        · rw [Function.update_of_ne hj, (h j hj).symm]
      · right
        funext j
        by_cases hj : j = w
        · subst hj; simp [hyw]
        · rw [Function.update_of_ne hj, (h j hj).symm]
    · rintro (rfl | rfl) j hj <;> rw [Function.update_of_ne hj]
  rw [hsum]
  have hne : Function.update x w false ≠ Function.update x w true := by
    intro h
    have := congrFun h w
    simp at this
  rw [Finset.sum_pair hne]
  simp only [Function.update_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    one_mul]
  ring

private theorem hadamardList_run_zero_apply {m : ℕ} (ws : List (Fin m)) (hnd : ws.Nodup)
    (x : Fin m → Bool) :
    (Circuit.run (ws.map hadamardOnWire) (fun _ ↦ false)).ofLp x =
      if ∀ j, j ∉ ws → x j = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ws.length else 0 := by
  induction ws using List.reverseRecOn generalizing x with
  | nil =>
    simp only [List.map_nil, Circuit.run, Circuit.eval_nil, ket_apply, List.not_mem_nil,
      not_false_eq_true, forall_const, List.length_nil, pow_zero]
    exact if_congr funext_iff rfl rfl
  | append_singleton ws w ih =>
    rw [List.nodup_append] at hnd
    have hw_not_mem : w ∉ ws := fun hw ↦ hnd.2.2 w hw w (List.mem_singleton_self w) rfl
    have hrun :
        (Circuit.run ((ws ++ [w]).map hadamardOnWire) (fun _ ↦ false)).ofLp x =
          ((hadamardOnWire w).eval
            (Circuit.run (ws.map hadamardOnWire) (fun _ ↦ false))).ofLp x := by
      simp only [Circuit.run, List.map_append, List.map_singleton, Circuit.eval_append,
        Circuit.eval_cons, Circuit.eval_nil]
    rw [hrun, eval_hadamardOnWire_apply, ih hnd.1, ih hnd.1]
    have htrue_zero : ¬(∀ j, j ∉ ws → Function.update x w true j = false) := by
      intro h
      have := h w hw_not_mem
      simp at this
    rw [ite_eq_right htrue_zero, mul_zero, add_zero]
    have hiff :
        (∀ j, j ∉ ws → Function.update x w false j = false) ↔
          (∀ j, j ∉ ws ++ [w] → x j = false) := by
      constructor
      · intro h j hj
        have hjws : j ∉ ws := fun hm ↦ hj (List.mem_append_left _ hm)
        have hjw : j ≠ w := fun heq ↦
          hj (List.mem_append_right _ (heq ▸ List.mem_singleton_self w))
        simpa [Function.update_of_ne hjw] using h j hjws
      · intro h j hj
        by_cases hjw : j = w
        · subst hjw; simp
        · rw [Function.update_of_ne hjw]
          exact h j (by simp [hj, hjw])
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rw [List.length_append, List.length_singleton, pow_succ']
    · simp

/-- Step 3 ("Superposition Preparation", `arXiv:2507.10592`, Section 3 & Qiskit circuit): Hadamard
gates applied to every qubit of registers `a` and `b` (`2 * n` gates total). -/
noncomputable def hadamardLayerCirc (n : ℕ) : Circuit (3 * n) :=
  ((List.finRange n).map (regAWire n) ++ (List.finRange n).map (regBWire n)).map hadamardOnWire

/-- Step 3 correctness: applying `hadamardLayerCirc n` (`H^{\otimes n} ⊗ H^{\otimes n} ⊗ I`) to
`|0⟩_a |0⟩_b |0⟩_p` produces the exact uniform superposition `shorSuperpositionState (2 ^ n)`
(`arXiv:2507.10592`, Section 3). -/
theorem hadamardLayerCirc_run_zero_apply (n : ℕ) (x : Fin (3 * n) → Bool) :
    ((hadamardLayerCirc n).run (fun _ ↦ false)).ofLp x =
      (shorSuperpositionState (2 ^ n)).ofLp (threeRegEquiv n x) := by
  let ws : List (Fin (3 * n)) :=
    (List.finRange n).map (regAWire n) ++ (List.finRange n).map (regBWire n)
  have hnd : ws.Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange n).map (regAWire n).injective,
      (List.nodup_finRange n).map (regBWire n).injective, ?_⟩
    intro u hu v hv heq
    rw [List.mem_map] at hu hv
    obtain ⟨i, -, rfl⟩ := hu
    obtain ⟨j, -, rfl⟩ := hv
    have := congrArg Fin.val heq
    simp only [regAWire_val, regBWire_val] at this
    omega
  rw [hadamardLayerCirc, hadamardList_run_zero_apply ws hnd x, shorSuperpositionState_apply]
  have hlen : ws.length = 2 * n := by
    simp [ws, two_mul]
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ws.length = ((2 ^ n : ℕ) : ℂ)⁻¹ := by
    rw [hlen, pow_mul, sq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Cslib.Quantum.sqrt_inv_mul_sqrt_inv 2, inv_pow]
    push_cast
    rfl
  have hiff : (∀ j, j ∉ ws → x j = false) ↔ (threeRegEquiv n x).2 = 0 := by
    rw [threeRegEquiv_apply_snd, bitsToZMod_eq_zero_iff]
    constructor
    · intro h i
      refine h (regPWire n i) ?_
      intro hm
      simp only [ws, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
      · have := congrArg Fin.val hj
        simp only [regAWire_val, regPWire_val] at this
        omega
      · have := congrArg Fin.val hj
        simp only [regBWire_val, regPWire_val] at this
        omega
    · intro h j hj
      have hjge : 2 * n ≤ j.val := by
        by_contra hlt
        push Not at hlt
        apply hj
        simp only [ws, List.mem_append, List.mem_map, List.mem_finRange, true_and]
        by_cases hlt1 : j.val < n
        · left; exact ⟨⟨j.val, hlt1⟩, Fin.ext (regAWire_val n _)⟩
        · right; exact ⟨⟨j.val - n, by omega⟩, Fin.ext (by simp [regBWire_val]; omega)⟩
      have hjeq : j = regPWire n ⟨j.val - 2 * n, by omega⟩ := by
        ext; simp [regPWire_val]; omega
      rw [hjeq]
      exact h ⟨j.val - 2 * n, by omega⟩
  rw [hpow, if_congr hiff rfl rfl]

end HadamardLayer

section BitwiseOracleCircuit

/-- Constant-addition permutation `|x⟩ ↦ |x + c (mod 2 ^ n)⟩` on `n` qubits
(`arXiv:2507.10592`, Section 4 & Qiskit oracle). -/
def addConstPerm (n : ℕ) (c : ZMod (2 ^ n)) : Equiv.Perm (Fin n → Bool) :=
  (bitsToZMod n).trans ((Equiv.addRight c).trans (bitsToZMod n).symm)

theorem bitsToZMod_addConstPerm (n : ℕ) (c : ZMod (2 ^ n)) (x : Fin n → Bool) :
    bitsToZMod n (addConstPerm n c x) = bitsToZMod n x + c := by
  simp [addConstPerm]

/-- Constant-adder modulo `2 ^ n` as an `n`-qubit reversible quantum gate
(`add_const_mod32_gate`, `arXiv:2507.10592`, Qiskit oracle). -/
noncomputable def addConstGate (n : ℕ) (c : ZMod (2 ^ n)) : Gate n :=
  Gate.ofPerm (addConstPerm n c)

/-- Single-qubit controlled constant-addition permutation on `n + 1` qubits
(`wire 0` controls addition of `c mod 2 ^ n` to `wires 1..n`; `arXiv:2507.10592`, Qiskit oracle). -/
def ctrlAddConstPerm (n : ℕ) (c : ZMod (2 ^ n)) : Equiv.Perm (Fin (n + 1) → Bool) where
  toFun z := Fin.cons (z 0) (if z 0 then addConstPerm n c (Fin.tail z) else Fin.tail z)
  invFun z := Fin.cons (z 0) (if z 0 then (addConstPerm n c).symm (Fin.tail z) else Fin.tail z)
  left_inv z := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Fin.cons_zero, Fin.cons_succ]
      cases hz : z 0
      · simp [Fin.tail]
      · simp [Fin.tail]
  right_inv z := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Fin.cons_zero, Fin.cons_succ]
      cases hz : z 0
      · simp [Fin.tail]
      · simp [Fin.tail]

/-- Single-qubit controlled constant-adder modulo `2 ^ n` (`ADDERS[c].control()`,
`arXiv:2507.10592`, Qiskit oracle). -/
noncomputable def ctrlAddConstGate (n : ℕ) (c : ZMod (2 ^ n)) : Gate (n + 1) :=
  Gate.ofPerm (ctrlAddConstPerm n c)

/-- Placed controlled adder controlled by qubit `a[i]` adding `c` to point register `p`. -/
noncomputable def ctrlAddFromA (n : ℕ) (i : Fin n) (c : ZMod (2 ^ n)) : PlacedGate (3 * n) :=
  ⟨n + 1, ctrlAddConstGate n c, ctrlAWires n i⟩

/-- Placed controlled adder controlled by qubit `b[i]` adding `c` to point register `p`. -/
noncomputable def ctrlAddFromB (n : ℕ) (i : Fin n) (c : ZMod (2 ^ n)) : PlacedGate (3 * n) :=
  ⟨n + 1, ctrlAddConstGate n c, ctrlBWires n i⟩

/-- Step 4 ("Oracle construction `U_f`", `arXiv:2507.10592`, Section 4 & Qiskit oracle):
the `2 * n`-gate bitwise controlled-adder circuit constructed solely from public indices
`(pIdx, qIdx)`: for each `i : Fin n`, adds `2 ^ i * pIdx` controlled on `a[i]` and `2 ^ i * qIdx`
controlled on `b[i]` into register `p`. -/
noncomputable def ecdlpOracleCirc (n : ℕ) (pIdx qIdx : ZMod (2 ^ n)) : Circuit (3 * n) :=
  ((List.finRange n).map fun i ↦ ctrlAddFromA n i (pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n)))) ++
    ((List.finRange n).map fun i ↦ ctrlAddFromB n i (qIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))))

private theorem eval_ctrlAddFromA_ket (n : ℕ) (i : Fin n) (c : ZMod (2 ^ n))
    (x : Fin (3 * n) → Bool) :
    (ctrlAddFromA n i c).eval (ket x) =
      ket ((threeRegEquiv n).symm
        ((threeRegEquiv n x).1,
          if x (regAWire n i) then (threeRegEquiv n x).2 + c else (threeRegEquiv n x).2)) := by
  rw [ctrlAddFromA, ctrlAddConstGate, PlacedGate.eval_ofPerm_ket]
  congr 1
  apply (threeRegEquiv n).injective
  rw [Equiv.apply_symm_apply]
  set y : Fin (3 * n) → Bool :=
    (splitEquiv (ctrlAWires n i)).symm
      (ctrlAddConstPerm n c (x ∘ ctrlAWires n i), (splitEquiv (ctrlAWires n i) x).2)
  have hyA : y ∘ regAWire n = x ∘ regAWire n := by
    funext j
    change y (regAWire n j) = x (regAWire n j)
    by_cases hji : j = i
    · subst hji
      rw [← ctrlAWires_zero n j]
      have h0 : y (ctrlAWires n j 0) = ctrlAddConstPerm n c (x ∘ ctrlAWires n j) 0 :=
        splitEquiv_symm_apply_wire _ _ _ 0
      rw [h0]
      simp [ctrlAddConstPerm]
    · have hnot : ¬∃ k : Fin (n + 1), ctrlAWires n i k = regAWire n j := by
        rintro ⟨k, hk⟩
        refine Fin.cases ?_ (fun k' ↦ ?_) k hk
        · intro h0
          rw [ctrlAWires_zero] at h0
          exact hji ((regAWire n).injective h0).symm
        · intro hs
          rw [ctrlAWires_succ] at hs
          have := congrArg Fin.val hs
          simp only [regAWire_val, regPWire_val] at this
          omega
      rw [show y (regAWire n j) = (splitEquiv (ctrlAWires n i) x).2 ⟨regAWire n j, hnot⟩ from
          splitEquiv_symm_apply_of_not _ _ _ _ hnot]
      rfl
  have hyB : y ∘ regBWire n = x ∘ regBWire n := by
    funext j
    have hnot : ¬∃ k : Fin (n + 1), ctrlAWires n i k = regBWire n j := by
      rintro ⟨k, hk⟩
      refine Fin.cases ?_ (fun k' ↦ ?_) k hk
      · intro h0
        rw [ctrlAWires_zero] at h0
        have := congrArg Fin.val h0
        simp only [regAWire_val, regBWire_val] at this
        omega
      · intro hs
        rw [ctrlAWires_succ] at hs
        have := congrArg Fin.val hs
        simp only [regBWire_val, regPWire_val] at this
        omega
    change y (regBWire n j) = x (regBWire n j)
    rw [show y (regBWire n j) = (splitEquiv (ctrlAWires n i) x).2 ⟨regBWire n j, hnot⟩ from
        splitEquiv_symm_apply_of_not _ _ _ _ hnot]
    rfl
  have hyP : y ∘ regPWire n =
      if x (regAWire n i) then addConstPerm n c (x ∘ regPWire n) else x ∘ regPWire n := by
    funext j
    change y (regPWire n j) = _
    rw [← ctrlAWires_succ n i j]
    have h1 : y (ctrlAWires n i j.succ) =
        ctrlAddConstPerm n c (x ∘ ctrlAWires n i) j.succ :=
      splitEquiv_symm_apply_wire _ _ _ j.succ
    rw [h1]
    have htail : Fin.tail (x ∘ ctrlAWires n i) = x ∘ regPWire n := by
      funext k; rfl
    simp only [ctrlAddConstPerm, Equiv.coe_fn_mk, Fin.cons_succ, Function.comp_apply, htail,
      ctrlAWires_zero]
  ext
  · simp only [threeRegEquiv_apply_fst_fst, hyA]
  · simp only [threeRegEquiv_apply_fst_snd, hyB]
  · simp only [threeRegEquiv_apply_snd, hyP]
    split_ifs
    · rw [bitsToZMod_addConstPerm]
    · rfl

private theorem eval_ctrlAddFromB_ket (n : ℕ) (i : Fin n) (c : ZMod (2 ^ n))
    (x : Fin (3 * n) → Bool) :
    (ctrlAddFromB n i c).eval (ket x) =
      ket ((threeRegEquiv n).symm
        ((threeRegEquiv n x).1,
          if x (regBWire n i) then (threeRegEquiv n x).2 + c else (threeRegEquiv n x).2)) := by
  rw [ctrlAddFromB, ctrlAddConstGate, PlacedGate.eval_ofPerm_ket]
  congr 1
  apply (threeRegEquiv n).injective
  rw [Equiv.apply_symm_apply]
  set y : Fin (3 * n) → Bool :=
    (splitEquiv (ctrlBWires n i)).symm
      (ctrlAddConstPerm n c (x ∘ ctrlBWires n i), (splitEquiv (ctrlBWires n i) x).2)
  have hyA : y ∘ regAWire n = x ∘ regAWire n := by
    funext j
    have hnot : ¬∃ k : Fin (n + 1), ctrlBWires n i k = regAWire n j := by
      rintro ⟨k, hk⟩
      refine Fin.cases ?_ (fun k' ↦ ?_) k hk
      · intro h0
        rw [ctrlBWires_zero] at h0
        have := congrArg Fin.val h0
        simp only [regAWire_val, regBWire_val] at this
        omega
      · intro hs
        rw [ctrlBWires_succ] at hs
        have := congrArg Fin.val hs
        simp only [regAWire_val, regPWire_val] at this
        omega
    change y (regAWire n j) = x (regAWire n j)
    rw [show y (regAWire n j) = (splitEquiv (ctrlBWires n i) x).2 ⟨regAWire n j, hnot⟩ from
        splitEquiv_symm_apply_of_not _ _ _ _ hnot]
    rfl
  have hyB : y ∘ regBWire n = x ∘ regBWire n := by
    funext j
    change y (regBWire n j) = x (regBWire n j)
    by_cases hji : j = i
    · subst hji
      rw [← ctrlBWires_zero n j]
      have h0 : y (ctrlBWires n j 0) = ctrlAddConstPerm n c (x ∘ ctrlBWires n j) 0 :=
        splitEquiv_symm_apply_wire _ _ _ 0
      rw [h0]
      simp [ctrlAddConstPerm]
    · have hnot : ¬∃ k : Fin (n + 1), ctrlBWires n i k = regBWire n j := by
        rintro ⟨k, hk⟩
        refine Fin.cases ?_ (fun k' ↦ ?_) k hk
        · intro h0
          rw [ctrlBWires_zero] at h0
          exact hji ((regBWire n).injective h0).symm
        · intro hs
          rw [ctrlBWires_succ] at hs
          have := congrArg Fin.val hs
          simp only [regBWire_val, regPWire_val] at this
          omega
      rw [show y (regBWire n j) = (splitEquiv (ctrlBWires n i) x).2 ⟨regBWire n j, hnot⟩ from
          splitEquiv_symm_apply_of_not _ _ _ _ hnot]
      rfl
  have hyP : y ∘ regPWire n =
      if x (regBWire n i) then addConstPerm n c (x ∘ regPWire n) else x ∘ regPWire n := by
    funext j
    change y (regPWire n j) = _
    rw [← ctrlBWires_succ n i j]
    have h1 : y (ctrlBWires n i j.succ) =
        ctrlAddConstPerm n c (x ∘ ctrlBWires n i) j.succ :=
      splitEquiv_symm_apply_wire _ _ _ j.succ
    rw [h1]
    have htail : Fin.tail (x ∘ ctrlBWires n i) = x ∘ regPWire n := by
      funext k; rfl
    simp only [ctrlAddConstPerm, Equiv.coe_fn_mk, Fin.cons_succ, Function.comp_apply, htail,
      ctrlBWires_zero]
  ext
  · simp only [threeRegEquiv_apply_fst_fst, hyA]
  · simp only [threeRegEquiv_apply_fst_snd, hyB]
  · simp only [threeRegEquiv_apply_snd, hyP]
    split_ifs
    · rw [bitsToZMod_addConstPerm]
    · rfl

private theorem eval_ctrlAddFromA_list_ket (n : ℕ) (pIdx : ZMod (2 ^ n)) (l : List (Fin n))
    (x : Fin (3 * n) → Bool) :
    Circuit.eval
        (l.map fun i ↦ ctrlAddFromA n i (pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n)))) (ket x) =
      ket ((threeRegEquiv n).symm
        ((threeRegEquiv n x).1,
          (threeRegEquiv n x).2 +
            (l.map fun i ↦
              if x (regAWire n i) then pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n)) else 0).sum)) := by
  induction l generalizing x with
  | nil =>
    simp only [List.map_nil, Circuit.eval_nil, List.sum_nil, add_zero, Prod.mk.eta,
      Equiv.symm_apply_apply]
  | cons i l ih =>
    rw [List.map_cons, Circuit.eval_cons, eval_ctrlAddFromA_ket, ih]
    congr 1
    apply (threeRegEquiv n).injective
    simp only [Equiv.apply_symm_apply, List.map_cons, List.sum_cons]
    have hA : ∀ j : Fin n,
        ((threeRegEquiv n).symm
          ((threeRegEquiv n x).1,
            if x (regAWire n i) then
              (threeRegEquiv n x).2 + pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
            else (threeRegEquiv n x).2)) (regAWire n j) = x (regAWire n j) := fun j ↦ by
      have h1 :
          bitsToZMod n
              (((threeRegEquiv n).symm
                ((threeRegEquiv n x).1,
                  if x (regAWire n i) then
                    (threeRegEquiv n x).2 + pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
                  else (threeRegEquiv n x).2)) ∘ regAWire n) =
            bitsToZMod n (x ∘ regAWire n) := by
        rw [← threeRegEquiv_apply_fst_fst, Equiv.apply_symm_apply, threeRegEquiv_apply_fst_fst]
      exact congrFun ((bitsToZMod n).injective h1) j
    have hmap :
        (l.map fun j ↦
          if ((threeRegEquiv n).symm
            ((threeRegEquiv n x).1,
              if x (regAWire n i) then
                (threeRegEquiv n x).2 + pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
              else (threeRegEquiv n x).2)) (regAWire n j) then
            pIdx * ((2 ^ j.val : ℕ) : ZMod (2 ^ n))
          else 0) =
        (l.map fun j ↦
          if x (regAWire n j) then pIdx * ((2 ^ j.val : ℕ) : ZMod (2 ^ n)) else 0) :=
      List.map_congr_left fun j _ ↦ by rw [hA j]
    rw [hmap]
    ext
    · rfl
    · rfl
    · split_ifs <;> ring

private theorem eval_ctrlAddFromB_list_ket (n : ℕ) (qIdx : ZMod (2 ^ n)) (l : List (Fin n))
    (x : Fin (3 * n) → Bool) :
    Circuit.eval
        (l.map fun i ↦ ctrlAddFromB n i (qIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n)))) (ket x) =
      ket ((threeRegEquiv n).symm
        ((threeRegEquiv n x).1,
          (threeRegEquiv n x).2 +
            (l.map fun i ↦
              if x (regBWire n i) then qIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n)) else 0).sum)) := by
  induction l generalizing x with
  | nil =>
    simp only [List.map_nil, Circuit.eval_nil, List.sum_nil, add_zero, Prod.mk.eta,
      Equiv.symm_apply_apply]
  | cons i l ih =>
    rw [List.map_cons, Circuit.eval_cons, eval_ctrlAddFromB_ket, ih]
    congr 1
    apply (threeRegEquiv n).injective
    simp only [Equiv.apply_symm_apply, List.map_cons, List.sum_cons]
    have hB : ∀ j : Fin n,
        ((threeRegEquiv n).symm
          ((threeRegEquiv n x).1,
            if x (regBWire n i) then
              (threeRegEquiv n x).2 + qIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
            else (threeRegEquiv n x).2)) (regBWire n j) = x (regBWire n j) := fun j ↦ by
      have h1 :
          bitsToZMod n
              (((threeRegEquiv n).symm
                ((threeRegEquiv n x).1,
                  if x (regBWire n i) then
                    (threeRegEquiv n x).2 + qIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
                  else (threeRegEquiv n x).2)) ∘ regBWire n) =
            bitsToZMod n (x ∘ regBWire n) := by
        rw [← threeRegEquiv_apply_fst_snd, Equiv.apply_symm_apply, threeRegEquiv_apply_fst_snd]
      exact congrFun ((bitsToZMod n).injective h1) j
    have hmap :
        (l.map fun j ↦
          if ((threeRegEquiv n).symm
            ((threeRegEquiv n x).1,
              if x (regBWire n i) then
                (threeRegEquiv n x).2 + qIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
              else (threeRegEquiv n x).2)) (regBWire n j) then
            qIdx * ((2 ^ j.val : ℕ) : ZMod (2 ^ n))
          else 0) =
        (l.map fun j ↦
          if x (regBWire n j) then qIdx * ((2 ^ j.val : ℕ) : ZMod (2 ^ n)) else 0) :=
      List.map_congr_left fun j _ ↦ by rw [hB j]
    rw [hmap]
    ext
    · rfl
    · rfl
    · split_ifs <;> ring

/-- **Step 4 correctness (`arXiv:2507.10592`, Section 4 & Qiskit oracle)**: the `2n`-gate bitwise
controlled-adder circuit `ecdlpOracleCirc` implements the exact reversible modular
linear-combination oracle `|a, b, y⟩ ↦ |a, b, y + a * pIdx + b * qIdx⟩`. -/
theorem ecdlpOracleCirc_eval_ket (n : ℕ) (pIdx qIdx : ZMod (2 ^ n)) (x : Fin (3 * n) → Bool) :
    (ecdlpOracleCirc n pIdx qIdx).eval (ket x) =
      ket ((threeRegEquiv n).symm
        ((threeRegEquiv n x).1,
          (threeRegEquiv n x).2 +
            (threeRegEquiv n x).1.1 * pIdx + (threeRegEquiv n x).1.2 * qIdx)) := by
  rw [ecdlpOracleCirc, Circuit.eval_append, eval_ctrlAddFromA_list_ket, eval_ctrlAddFromB_list_ket]
  congr 1
  apply (threeRegEquiv n).injective
  simp only [Equiv.apply_symm_apply]
  have hsumA :
      ((List.finRange n).map fun i ↦
          if x (regAWire n i) then pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n)) else 0).sum =
        (threeRegEquiv n x).1.1 * pIdx := by
    rw [← Fin.sum_univ_def, threeRegEquiv_apply_fst_fst, bitsToZMod_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply]
    split_ifs <;> ring
  have hB : ∀ j : Fin n,
      ((threeRegEquiv n).symm
        ((threeRegEquiv n x).1,
          (threeRegEquiv n x).2 +
            ((List.finRange n).map fun i ↦
              if x (regAWire n i) then pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n)) else 0).sum))
        (regBWire n j) = x (regBWire n j) := fun j ↦ by
    have h1 :
        bitsToZMod n
            (((threeRegEquiv n).symm
              ((threeRegEquiv n x).1,
                (threeRegEquiv n x).2 +
                  ((List.finRange n).map fun i ↦
                    if x (regAWire n i) then
                      pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
                    else 0).sum)) ∘ regBWire n) =
          bitsToZMod n (x ∘ regBWire n) := by
      rw [← threeRegEquiv_apply_fst_snd, Equiv.apply_symm_apply, threeRegEquiv_apply_fst_snd]
    exact congrFun ((bitsToZMod n).injective h1) j
  have hsumB :
      ((List.finRange n).map fun j ↦
          if ((threeRegEquiv n).symm
            ((threeRegEquiv n x).1,
              (threeRegEquiv n x).2 +
                ((List.finRange n).map fun i ↦
                  if x (regAWire n i) then
                    pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
                  else 0).sum)) (regBWire n j) then
            qIdx * ((2 ^ j.val : ℕ) : ZMod (2 ^ n))
          else 0).sum =
        (threeRegEquiv n x).1.2 * qIdx := by
    have hcongr :
        ((List.finRange n).map fun j ↦
          if ((threeRegEquiv n).symm
            ((threeRegEquiv n x).1,
              (threeRegEquiv n x).2 +
                ((List.finRange n).map fun i ↦
                  if x (regAWire n i) then
                    pIdx * ((2 ^ i.val : ℕ) : ZMod (2 ^ n))
                  else 0).sum)) (regBWire n j) then
            qIdx * ((2 ^ j.val : ℕ) : ZMod (2 ^ n))
          else 0) =
        ((List.finRange n).map fun j ↦
          if x (regBWire n j) then qIdx * ((2 ^ j.val : ℕ) : ZMod (2 ^ n)) else 0) :=
      List.map_congr_left fun j _ ↦ by rw [hB j]
    rw [hcongr, ← Fin.sum_univ_def, threeRegEquiv_apply_fst_snd, bitsToZMod_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply]
    split_ifs <;> ring
  rw [hsumB, hsumA]

/-- **Step 5 correctness (`arXiv:2507.10592`, Section 5)**: after Hadamard superposition preparation
and the bitwise controlled-adder oracle, the `3n`-qubit state matches
`shorOracleState (2 ^ n) pIdx qIdx`. -/
theorem shorOracleCirc_run_zero_apply (n : ℕ) (pIdx qIdx : ZMod (2 ^ n))
    (x : Fin (3 * n) → Bool) :
    ((hadamardLayerCirc n ++ ecdlpOracleCirc n pIdx qIdx).run (fun _ ↦ false)).ofLp x =
      (shorOracleState (2 ^ n) pIdx qIdx).ofLp (threeRegEquiv n x) := by
  rw [Circuit.run, Circuit.eval_append]
  set ψ := (hadamardLayerCirc n).run (fun _ ↦ false)
  have hdecom : (ecdlpOracleCirc n pIdx qIdx).eval ψ =
      ∑ y : Fin (3 * n) → Bool, ψ.ofLp y • (ecdlpOracleCirc n pIdx qIdx).eval (ket y) := by
    conv_lhs => rw [← sum_smul_ket ψ, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [_root_.map_smul]
  rw [show (hadamardLayerCirc n).eval (ket fun _ ↦ false) = ψ from rfl, hdecom,
    WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ecdlpOracleCirc_eval_ket, ket_apply, smul_eq_mul]
  let y₀ : Fin (3 * n) → Bool :=
    (threeRegEquiv n).symm
      ((threeRegEquiv n x).1,
        (threeRegEquiv n x).2 -
          ((threeRegEquiv n x).1.1 * pIdx + (threeRegEquiv n x).1.2 * qIdx))
  have hy_iff : ∀ y : Fin (3 * n) → Bool,
      x = (threeRegEquiv n).symm
          ((threeRegEquiv n y).1,
            (threeRegEquiv n y).2 +
              (threeRegEquiv n y).1.1 * pIdx + (threeRegEquiv n y).1.2 * qIdx) ↔
        y = y₀ := fun y ↦ by
    rw [Equiv.eq_symm_apply, ← (threeRegEquiv n).apply_eq_iff_eq]
    simp only [y₀, Equiv.apply_symm_apply, Prod.ext_iff]
    constructor
    · rintro ⟨⟨h1a, h1b⟩, h2⟩
      refine ⟨⟨h1a.symm, h1b.symm⟩, ?_⟩
      rw [h1a, h1b, h2]
      ring
    · rintro ⟨⟨h1a, h1b⟩, h2⟩
      refine ⟨⟨h1a.symm, h1b.symm⟩, ?_⟩
      rw [h1a, h1b, h2]
      ring
  simp_rw [hy_iff]
  rw [Fintype.sum_eq_single y₀ (fun y hy ↦ by rw [ite_eq_right hy, mul_zero]), ite_eq_left rfl,
    mul_one]
  change ((hadamardLayerCirc n).run (fun _ ↦ false)).ofLp y₀ = _
  rw [hadamardLayerCirc_run_zero_apply, shorSuperpositionState_apply, shorOracleState_apply]
  simp only [y₀, Equiv.apply_symm_apply]
  exact if_congr (sub_eq_zero.trans eq_comm) rfl rfl

end BitwiseOracleCircuit

section QFTAndFullCircuit

/-- The `n`-qubit Quantum Fourier Transform gate conjugated from `Cslib.Quantum.qft (2 ^ n)`
along `bitsToZMod n` (`arXiv:2507.10592`, Section 7). -/
noncomputable def qftGate (n : ℕ) : Gate n :=
  ⟨(Cslib.Quantum.qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ).submatrix
      (bitsToZMod n) (bitsToZMod n),
    submatrix_equiv_mem_unitary.mpr (Cslib.Quantum.qft (2 ^ n)).2⟩

theorem qftGate_apply (n : ℕ) (y x : Fin n → Bool) :
    (qftGate n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      (Cslib.Quantum.qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ)
        (bitsToZMod n y) (bitsToZMod n x) := by
  rfl

/-- The bit-reversed `n`-qubit QFT gate modeling Qiskit's `QFT(n, do_swaps=False)`
(`arXiv:2507.10592`, Qiskit circuit): applies `qftGate n` followed by the bit-reversal permutation
`bitRev n`. -/
noncomputable def qftNoSwapsGate (n : ℕ) : Gate n :=
  Gate.ofPerm (bitRev n) * qftGate n

theorem qftNoSwapsGate_apply (n : ℕ) (y x : Fin n → Bool) :
    (qftNoSwapsGate n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      (Cslib.Quantum.qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ)
        (bitsToZMod n (bitRev n y)) (bitsToZMod n x) := by
  rw [qftNoSwapsGate, Submonoid.coe_mul, Matrix.mul_apply]
  simp only [Gate.ofPerm_apply, ite_mul, one_mul, zero_mul]
  have hiff : ∀ w : Fin n → Bool, y = bitRev n w ↔ w = bitRev n y := fun w ↦ by
    constructor <;> intro h
    · rw [h]; exact ((bitRev n).left_inv w).symm
    · rw [h]; exact ((bitRev n).right_inv y).symm
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' univ (bitRev n y), ite_eq_left (mem_univ _), qftGate_apply]

/-- Full `3n`-qubit Shor ECDLP circuit (`15` qubits for `n = 5`, `arXiv:2507.10592`, Sections 2–9):
Hadamards on `a, b` → bitwise controlled-adder oracle → standard QFT on `a` and `b`. -/
noncomputable def shorEcdlpCirc (n : ℕ) (pIdx qIdx : ZMod (2 ^ n)) : Circuit (3 * n) :=
  hadamardLayerCirc n ++ ecdlpOracleCirc n pIdx qIdx ++
    [⟨n, qftGate n, regAWire n⟩, ⟨n, qftGate n, regBWire n⟩]

/-- Full `3n`-qubit Shor ECDLP circuit matching Qiskit `shor_ecdlp_circuit` (`arXiv:2507.10592`,
Qiskit circuit) with `QFT(n, do_swaps=False)` on registers `a` and `b`. -/
noncomputable def shorEcdlpNoSwapsCirc (n : ℕ) (pIdx qIdx : ZMod (2 ^ n)) : Circuit (3 * n) :=
  hadamardLayerCirc n ++ ecdlpOracleCirc n pIdx qIdx ++
    [⟨n, qftNoSwapsGate n, regAWire n⟩, ⟨n, qftNoSwapsGate n, regBWire n⟩]

/-- Endian-flipped classical register parser matching `bits_to_int(k[N_Q:])` and
`bits_to_int(k[:N_Q])` in `arXiv:2507.10592` (Qiskit execution script). -/
def parseNoSwapsAB (n : ℕ) (x : Fin (3 * n) → Bool) : ZMod (2 ^ n) × ZMod (2 ^ n) :=
  (bitsToZMod n (bitRev n (x ∘ regAWire n)), bitsToZMod n (bitRev n (x ∘ regBWire n)))

private theorem eval_regA_gate_apply (n : ℕ) (G : Gate n) (ψ : Qubits (3 * n))
    (x : Fin (3 * n) → Bool) :
    ((PlacedGate.mk n G (regAWire n)).eval ψ).ofLp x =
      ∑ a : Fin n → Bool,
        (G : Matrix _ _ ℂ) (x ∘ regAWire n) a *
          ψ.ofLp ((threeRegBitsEquiv n).symm ((a, x ∘ regBWire n), x ∘ regPWire n)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hrew :
      (∑ y : Fin (3 * n) → Bool,
          ((PlacedGate.mk n G (regAWire n)).matrix : Matrix _ _ ℂ) x y * ψ.ofLp y) =
        ∑ t : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool),
          ((PlacedGate.mk n G (regAWire n)).matrix : Matrix _ _ ℂ)
              x ((threeRegBitsEquiv n).symm t) *
            ψ.ofLp ((threeRegBitsEquiv n).symm t) :=
    (Fintype.sum_equiv (threeRegBitsEquiv n).symm _ _ fun _ ↦ rfl).symm
  rw [hrew, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hiff : ∀ a b p : Fin n → Bool,
      (∀ j : Fin (3 * n), (¬∃ i : Fin n, regAWire n i = j) →
          x j = (threeRegBitsEquiv n).symm ((a, b), p) j) ↔
        (b = x ∘ regBWire n ∧ p = x ∘ regPWire n) := fun a b p ↦ by
    constructor
    · intro h
      constructor
      · funext i
        have hnot : ¬∃ k : Fin n, regAWire n k = regBWire n i := by
          rintro ⟨k, hk⟩
          have := congrArg Fin.val hk
          simp only [regAWire_val, regBWire_val] at this
          omega
        have hEq := (h (regBWire n i) hnot).symm
        have hb : (threeRegBitsEquiv n).symm ((a, b), p) (regBWire n i) = b i :=
          congrArg (fun t ↦ t.1.2 i) ((threeRegBitsEquiv n).apply_symm_apply ((a, b), p))
        rw [← hb, hEq]; rfl
      · funext i
        have hnot : ¬∃ k : Fin n, regAWire n k = regPWire n i := by
          rintro ⟨k, hk⟩
          have := congrArg Fin.val hk
          simp only [regAWire_val, regPWire_val] at this
          omega
        have hEq := (h (regPWire n i) hnot).symm
        have hp : (threeRegBitsEquiv n).symm ((a, b), p) (regPWire n i) = p i :=
          congrArg (fun t ↦ t.2 i) ((threeRegBitsEquiv n).apply_symm_apply ((a, b), p))
        rw [← hp, hEq]; rfl
    · rintro ⟨rfl, rfl⟩ j hj
      have hjge : n ≤ j.val := by
        by_contra hlt
        push Not at hlt
        exact hj ⟨⟨j.val, hlt⟩, Fin.ext (regAWire_val n _)⟩
      by_cases hlt2 : j.val < 2 * n
      · have hjeq : j = regBWire n ⟨j.val - n, by omega⟩ := by ext; simp [regBWire_val]; omega
        rw [hjeq]
        have hb : (threeRegBitsEquiv n).symm ((a, x ∘ regBWire n), x ∘ regPWire n)
            (regBWire n ⟨j.val - n, by omega⟩) = (x ∘ regBWire n) ⟨j.val - n, by omega⟩ :=
          congrArg (fun t ↦ t.1.2 ⟨j.val - n, by omega⟩)
            ((threeRegBitsEquiv n).apply_symm_apply ((a, x ∘ regBWire n), x ∘ regPWire n))
        exact hb.symm
      · have hjeq : j = regPWire n ⟨j.val - 2 * n, by omega⟩ := by ext; simp [regPWire_val]; omega
        rw [hjeq]
        have hp : (threeRegBitsEquiv n).symm ((a, x ∘ regBWire n), x ∘ regPWire n)
            (regPWire n ⟨j.val - 2 * n, by omega⟩) = (x ∘ regPWire n) ⟨j.val - 2 * n, by omega⟩ :=
          congrArg (fun t ↦ t.2 ⟨j.val - 2 * n, by omega⟩)
            ((threeRegBitsEquiv n).apply_symm_apply ((a, x ∘ regBWire n), x ∘ regPWire n))
        exact hp.symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_eq_single (x ∘ regBWire n) (fun b hb ↦ sum_eq_zero fun p _ ↦ by
      rw [PlacedGate.matrix_apply, if_congr (hiff a b p) rfl rfl,
        ite_eq_right (fun h ↦ hb h.1), zero_mul])]
  rw [Fintype.sum_eq_single (x ∘ regPWire n) (fun p hp ↦ by
      rw [PlacedGate.matrix_apply, if_congr (hiff a _ p) rfl rfl,
        ite_eq_right (fun h ↦ hp h.2), zero_mul])]
  rw [PlacedGate.matrix_apply, if_congr (hiff a _ _) rfl rfl, ite_eq_left ⟨rfl, rfl⟩]
  have hcomp :
      ((threeRegBitsEquiv n).symm ((a, x ∘ regBWire n), x ∘ regPWire n)) ∘ regAWire n = a :=
    congrArg (fun t ↦ t.1.1)
      ((threeRegBitsEquiv n).apply_symm_apply ((a, x ∘ regBWire n), x ∘ regPWire n))
  rw [hcomp]

private theorem eval_regB_gate_apply (n : ℕ) (G : Gate n) (ψ : Qubits (3 * n))
    (x : Fin (3 * n) → Bool) :
    ((PlacedGate.mk n G (regBWire n)).eval ψ).ofLp x =
      ∑ b : Fin n → Bool,
        (G : Matrix _ _ ℂ) (x ∘ regBWire n) b *
          ψ.ofLp ((threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hrew :
      (∑ y : Fin (3 * n) → Bool,
          ((PlacedGate.mk n G (regBWire n)).matrix : Matrix _ _ ℂ) x y * ψ.ofLp y) =
        ∑ t : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool),
          ((PlacedGate.mk n G (regBWire n)).matrix : Matrix _ _ ℂ)
              x ((threeRegBitsEquiv n).symm t) *
            ψ.ofLp ((threeRegBitsEquiv n).symm t) :=
    (Fintype.sum_equiv (threeRegBitsEquiv n).symm _ _ fun _ ↦ rfl).symm
  rw [hrew, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hiff : ∀ a b p : Fin n → Bool,
      (∀ j : Fin (3 * n), (¬∃ i : Fin n, regBWire n i = j) →
          x j = (threeRegBitsEquiv n).symm ((a, b), p) j) ↔
        (a = x ∘ regAWire n ∧ p = x ∘ regPWire n) := fun a b p ↦ by
    constructor
    · intro h
      constructor
      · funext i
        have hnot : ¬∃ k : Fin n, regBWire n k = regAWire n i := by
          rintro ⟨k, hk⟩
          have := congrArg Fin.val hk
          simp only [regAWire_val, regBWire_val] at this
          omega
        have hEq := (h (regAWire n i) hnot).symm
        have ha : (threeRegBitsEquiv n).symm ((a, b), p) (regAWire n i) = a i :=
          congrArg (fun t ↦ t.1.1 i) ((threeRegBitsEquiv n).apply_symm_apply ((a, b), p))
        rw [← ha, hEq]; rfl
      · funext i
        have hnot : ¬∃ k : Fin n, regBWire n k = regPWire n i := by
          rintro ⟨k, hk⟩
          have := congrArg Fin.val hk
          simp only [regBWire_val, regPWire_val] at this
          omega
        have hEq := (h (regPWire n i) hnot).symm
        have hp : (threeRegBitsEquiv n).symm ((a, b), p) (regPWire n i) = p i :=
          congrArg (fun t ↦ t.2 i) ((threeRegBitsEquiv n).apply_symm_apply ((a, b), p))
        rw [← hp, hEq]; rfl
    · rintro ⟨rfl, rfl⟩ j hj
      by_cases hlt1 : j.val < n
      · have hjeq : j = regAWire n ⟨j.val, hlt1⟩ := Fin.ext (regAWire_val n ⟨j.val, hlt1⟩).symm
        rw [hjeq]
        have ha : (threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n)
            (regAWire n ⟨j.val, hlt1⟩) = (x ∘ regAWire n) ⟨j.val, hlt1⟩ :=
          congrArg (fun t ↦ t.1.1 ⟨j.val, hlt1⟩)
            ((threeRegBitsEquiv n).apply_symm_apply ((x ∘ regAWire n, b), x ∘ regPWire n))
        exact ha.symm
      · have hjge : 2 * n ≤ j.val := by
          by_contra hlt2
          push Not at hlt2
          exact hj ⟨⟨j.val - n, by omega⟩, Fin.ext (by simp [regBWire_val]; omega)⟩
        have hjeq : j = regPWire n ⟨j.val - 2 * n, by omega⟩ := by ext; simp [regPWire_val]; omega
        rw [hjeq]
        have hp : (threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n)
            (regPWire n ⟨j.val - 2 * n, by omega⟩) = (x ∘ regPWire n) ⟨j.val - 2 * n, by omega⟩ :=
          congrArg (fun t ↦ t.2 ⟨j.val - 2 * n, by omega⟩)
            ((threeRegBitsEquiv n).apply_symm_apply ((x ∘ regAWire n, b), x ∘ regPWire n))
        exact hp.symm
  rw [Fintype.sum_eq_single (x ∘ regAWire n) (fun a ha ↦ sum_eq_zero fun b _ ↦
      sum_eq_zero fun p _ ↦ by
        rw [PlacedGate.matrix_apply, if_congr (hiff a b p) rfl rfl,
          ite_eq_right (fun h ↦ ha h.1), zero_mul])]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_eq_single (x ∘ regPWire n) (fun p hp ↦ by
      rw [PlacedGate.matrix_apply, if_congr (hiff _ b p) rfl rfl,
        ite_eq_right (fun h ↦ hp h.2), zero_mul])]
  rw [PlacedGate.matrix_apply, if_congr (hiff _ b _) rfl rfl, ite_eq_left ⟨rfl, rfl⟩]
  have hcomp :
      ((threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n)) ∘ regBWire n = b :=
    congrArg (fun t ↦ t.1.2)
      ((threeRegBitsEquiv n).apply_symm_apply ((x ∘ regAWire n, b), x ∘ regPWire n))
  rw [hcomp]

private theorem eval_two_qft_apply (n : ℕ) (pIdx qIdx : ZMod (2 ^ n))
    (G : Gate n) (σ : Equiv.Perm (Fin n → Bool))
    (hG : ∀ y x : Fin n → Bool,
      (G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        (Cslib.Quantum.qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ)
          (bitsToZMod n (σ y)) (bitsToZMod n x))
    (x : Fin (3 * n) → Bool) :
    (Circuit.run (hadamardLayerCirc n ++ ecdlpOracleCirc n pIdx qIdx ++
        ([⟨n, G, regAWire n⟩, ⟨n, G, regBWire n⟩] : Circuit (3 * n))) (fun _ ↦ false)).ofLp x =
      (shorFinalState (2 ^ n) pIdx qIdx).ofLp
        ((bitsToZMod n (σ (x ∘ regAWire n)), bitsToZMod n (σ (x ∘ regBWire n))),
          bitsToZMod n (x ∘ regPWire n)) := by
  rw [Circuit.run, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_regB_gate_apply]
  have hinner : ∀ b : Fin n → Bool,
      ((PlacedGate.mk n G (regAWire n)).eval
          ((hadamardLayerCirc n ++ ecdlpOracleCirc n pIdx qIdx).run (fun _ ↦ false))).ofLp
          ((threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n)) =
        ∑ a : Fin n → Bool,
          (Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ)
              (bitsToZMod n (σ (x ∘ regAWire n))) (bitsToZMod n a) *
            (shorOracleState (2 ^ n) pIdx qIdx).ofLp
              ((bitsToZMod n a, bitsToZMod n b), bitsToZMod n (x ∘ regPWire n)) := fun b ↦ by
    rw [eval_regA_gate_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hA : ((threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n)) ∘ regAWire n =
        x ∘ regAWire n :=
      congrArg (fun t ↦ t.1.1)
        ((threeRegBitsEquiv n).apply_symm_apply ((x ∘ regAWire n, b), x ∘ regPWire n))
    have hB : ((threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n)) ∘ regBWire n = b :=
      congrArg (fun t ↦ t.1.2)
        ((threeRegBitsEquiv n).apply_symm_apply ((x ∘ regAWire n, b), x ∘ regPWire n))
    have hP : ((threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n)) ∘ regPWire n =
        x ∘ regPWire n :=
      congrArg (fun t ↦ t.2)
        ((threeRegBitsEquiv n).apply_symm_apply ((x ∘ regAWire n, b), x ∘ regPWire n))
    rw [hA, hB, hP, hG, shorOracleCirc_run_zero_apply]
    congr 1
    simp [threeRegEquiv]
  change (∑ b : Fin n → Bool,
      (G : Matrix _ _ ℂ) (x ∘ regBWire n) b *
        ((PlacedGate.mk n G (regAWire n)).eval
          ((hadamardLayerCirc n ++ ecdlpOracleCirc n pIdx qIdx).run (fun _ ↦ false))).ofLp
          ((threeRegBitsEquiv n).symm ((x ∘ regAWire n, b), x ∘ regPWire n))) = _
  simp_rw [hinner, hG, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Fintype.sum_equiv (bitsToZMod n) _
      (fun a : ZMod (2 ^ n) ↦ ∑ b : ZMod (2 ^ n),
        (Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsToZMod n (σ (x ∘ regBWire n))) b *
          ((Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsToZMod n (σ (x ∘ regAWire n))) a *
            (shorOracleState (2 ^ n) pIdx qIdx).ofLp
              ((a, b), bitsToZMod n (x ∘ regPWire n))))
      (fun a ↦ Fintype.sum_equiv (bitsToZMod n) _ _ fun _ ↦ rfl)]
  rw [shorFinalState_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [qft_apply, shorOracleState_apply]
  split_ifs
  · calc
      ((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) * stdAddChar (bitsToZMod n (σ (x ∘ regBWire n)) * b) *
          (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) * stdAddChar (bitsToZMod n (σ (x ∘ regAWire n)) * a) *
            ((2 ^ n : ℕ) : ℂ)⁻¹)
          = ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)) *
              ((2 ^ n : ℕ) : ℂ)⁻¹ *
              (stdAddChar (bitsToZMod n (σ (x ∘ regAWire n)) * a) *
                stdAddChar (bitsToZMod n (σ (x ∘ regBWire n)) * b)) := by ring
      _ = ((2 ^ n : ℕ) : ℂ)⁻¹ * ((2 ^ n : ℕ) : ℂ)⁻¹ *
            stdAddChar (a * bitsToZMod n (σ (x ∘ regAWire n)) +
              b * bitsToZMod n (σ (x ∘ regBWire n))) := by
          rw [sqrt_inv_mul_sqrt_inv, ← AddChar.map_add_eq_mul]
          congr 2
          ring
  · simp

/-- **Full gate-level circuit amplitude theorem**: the `3n`-qubit Shor ECDLP circuit
`shorEcdlpCirc n pIdx qIdx` started in `|0...0⟩` yields the exact state `shorFinalState`. -/
theorem shorEcdlpCirc_run_zero_apply (n : ℕ) (pIdx qIdx : ZMod (2 ^ n))
    (x : Fin (3 * n) → Bool) :
    ((shorEcdlpCirc n pIdx qIdx).run (fun _ ↦ false)).ofLp x =
      (shorFinalState (2 ^ n) pIdx qIdx).ofLp (threeRegEquiv n x) :=
  eval_two_qft_apply n pIdx qIdx (qftGate n) (Equiv.refl _) (qftGate_apply n) x

/-- **Gate-level measurement equivalence**: measuring registers `(a, b)` of the `3n`-qubit
circuit `shorEcdlpCirc n pIdx qIdx` yields the exact distribution `shorOutcome (2 ^ n) pIdx qIdx`.
-/
theorem shorEcdlpCirc_measure_eq_shorOutcome (n : ℕ) (pIdx qIdx : ZMod (2 ^ n)) :
    (Circuit.measure (shorEcdlpCirc n pIdx qIdx) (fun _ ↦ false)).map
        (fun x ↦ (threeRegEquiv n x).1) =
      shorOutcome (2 ^ n) pIdx qIdx := by
  ext ⟨u, v⟩
  rw [PMF.map_apply, shorOutcome_apply_tsum]
  refine (tsum_congr fun x ↦ ?_).trans (Equiv.tsum_eq (threeRegEquiv n) fun t ↦
      if (u, v) = t.1 then
        ENNReal.ofReal (‖(shorFinalState (2 ^ n) pIdx qIdx).ofLp t‖ ^ 2)
      else 0)
  by_cases h : (u, v) = (threeRegEquiv n x).1
  · simp [h, Circuit.measure_apply, shorEcdlpCirc_run_zero_apply]
  · simp [h]

/-- Amplitude theorem for the Qiskit `do_swaps=False` circuit `shorEcdlpNoSwapsCirc`:
every amplitude equals `shorFinalState` evaluated at the bit-reversed `(a, b)` coordinates. -/
theorem shorEcdlpNoSwapsCirc_run_zero_apply (n : ℕ) (pIdx qIdx : ZMod (2 ^ n))
    (x : Fin (3 * n) → Bool) :
    ((shorEcdlpNoSwapsCirc n pIdx qIdx).run (fun _ ↦ false)).ofLp x =
      (shorFinalState (2 ^ n) pIdx qIdx).ofLp
        (parseNoSwapsAB n x, bitsToZMod n (x ∘ regPWire n)) :=
  eval_two_qft_apply n pIdx qIdx (qftNoSwapsGate n) (bitRev n) (qftNoSwapsGate_apply n) x

/-- **Bit-reversal / endian-flip equivalence (`arXiv:2507.10592`, Section 10 & Qiskit execution
script)**: running Qiskit's `QFT(n, do_swaps=False)` circuit and parsing the measured bitstrings
with endian reversal (`parseNoSwapsAB`) produces the exact same distribution `shorOutcome` as the
standard swapped QFT circuit. -/
theorem shorEcdlpNoSwapsCirc_bitRev_measure_eq (n : ℕ) (pIdx qIdx : ZMod (2 ^ n)) :
    (Circuit.measure (shorEcdlpNoSwapsCirc n pIdx qIdx) (fun _ ↦ false)).map (parseNoSwapsAB n) =
      shorOutcome (2 ^ n) pIdx qIdx := by
  let e : (Fin (3 * n) → Bool) ≃ (ZMod (2 ^ n) × ZMod (2 ^ n)) × ZMod (2 ^ n) :=
    (threeRegBitsEquiv n).trans
      ((((bitRev n).trans (bitsToZMod n)).prodCongr
        ((bitRev n).trans (bitsToZMod n))).prodCongr (bitsToZMod n))
  ext ⟨u, v⟩
  rw [PMF.map_apply, shorOutcome_apply_tsum]
  refine (tsum_congr fun x ↦ ?_).trans (Equiv.tsum_eq e fun t ↦
      if (u, v) = t.1 then
        ENNReal.ofReal (‖(shorFinalState (2 ^ n) pIdx qIdx).ofLp t‖ ^ 2)
      else 0)
  have he : e x = (parseNoSwapsAB n x, bitsToZMod n (x ∘ regPWire n)) := rfl
  rw [he]
  by_cases h : (u, v) = parseNoSwapsAB n x
  · simp [h, Circuit.measure_apply, shorEcdlpNoSwapsCirc_run_zero_apply]
  · simp [h]

end QFTAndFullCircuit

end Papers.arxiv_2507_10592
