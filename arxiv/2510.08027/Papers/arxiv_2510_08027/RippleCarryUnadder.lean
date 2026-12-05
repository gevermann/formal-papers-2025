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
public import Papers.arxiv_2510_08027.FullUnadder
public import Papers.arxiv_2510_08027.Unoperations

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Ripple-Carry-Unadder (RCU)

This module formalizes Section 3.3, Section 3.4.2, and Appendix A (Fig. `fig:RCU6QCircuit`) of
Paul Kohl, *Integer Factoring with Unoperations* (`arXiv:2510.08027`):

- The `(2 * n + 1)`-qubit quantum Ripple-Carry-Unadder circuit `rcuCircuit n`, constructed by
  cascading `n` instances of the optimised 3-qubit full-unadder gate `optFullUnadderGate`
  from MSB (`0`) to LSB (`n - 1`) along a shared carry wire (`main.tex:308-313`).
- Exact closed-form amplitude formula (`rcuCircuit_run_apply`): every valid output triple
  `(c_in, b, a)` is reached by a unique intermediate carry trajectory (zero quantum
  interference) with strictly positive real amplitude `(1/√3)^(rcaMismatchCount a b c_in)`.
- Exact support characterization (`rcuCircuit_measure_pos_iff` and
  `rcuCircuit_measure_pos_iff_zero_carry`): an output `(c_in, b, a)` has strictly positive
  measurement probability iff `a + b + c_in = 2 ^ n * c_out + sum` (in particular
  `a + b + c_in = sum` when `c_out = 0`, Eq. `eq:RCU`, `main.tex:204`).
- Exact support cardinality (`rcuCircuit_support_card`, `main.tex:380`): for `c_out = 0` and
  `n`-bit input `sum` representing `N < 2 ^ n`, there are exactly `2 * N + 1` triples in the
  support, with total measurement probability `1`.
- Concrete 3-bit example `sum = 6` (`110₂`, Fig. `fig:RCU6QCircuit`, `main.tex:312, 497`),
  yielding `13` valid triples and explicit witness `(a = 2, b = 4, c_in = 0)`.

## Main definitions

- `Papers.arxiv_2510_08027.rcuCircuit`: `(2 * n + 1)`-qubit quantum Ripple-Carry-Unadder.
- `Papers.arxiv_2510_08027.rcuPack`, `Papers.arxiv_2510_08027.rcuInput`: register
  packing and initial basis state `|c_out⟩|sum⟩|0^n⟩`.
- `Papers.arxiv_2510_08027.rcaMismatchCount`: number of carry/sum mismatches along the unique
  ripple-carry trace of `(a, b, c_in)`.

## Main results

- `Papers.arxiv_2510_08027.rcuCircuit_run_apply`: exact closed-form output amplitudes.
- `Papers.arxiv_2510_08027.rcuCircuit_measure_pos_iff`,
  `Papers.arxiv_2510_08027.rcuCircuit_measure_pos_iff_zero_carry`: exact support
  characterization (Eq. `eq:RCU`).
- `Papers.arxiv_2510_08027.rcuCircuit_measureProb_valid_eq_one`: total probability on valid
  triples equals `1`.
- `Papers.arxiv_2510_08027.rcuCircuit_support_card`: exact support cardinality `2 * N + 1`.
- `Papers.arxiv_2510_08027.rcuCircuit_three_six_card`,
  `Papers.arxiv_2510_08027.rcuCircuit_three_six_witness`: 3-bit `sum = 6` example.
-/

public section

namespace Papers.arxiv_2510_08027

open Cslib Cslib.BitString Cslib.Quantum Matrix

/-! ### Wire Layout and Register Packing for the `(2 * n + 1)`-Qubit RCU -/

/-- Carry qubit index `0` of the `(2 * n + 1)`-qubit RCU register. -/
def rcuCarryWire (n : ℕ) : Fin (2 * n + 1) :=
  ⟨0, by omega⟩

/-- Sum / `b`-output qubit index `1 + i` of the `(2 * n + 1)`-qubit RCU register. -/
def rcuSumWire (n : ℕ) (i : Fin n) : Fin (2 * n + 1) :=
  ⟨1 + i.val, by omega⟩

/-- Ancilla / `a`-output qubit index `1 + n + i` of the `(2 * n + 1)`-qubit RCU register. -/
def rcuAncWire (n : ℕ) (i : Fin n) : Fin (2 * n + 1) :=
  ⟨1 + n + i.val, by omega⟩

/-- The 3-qubit wire embedding `(carry, sum_i, anc_i)` for stage `i` of the `n`-bit RCU. -/
def rcuStepWires (n : ℕ) (i : Fin n) : Fin 3 ↪ Fin (2 * n + 1) :=
  ⟨![rcuCarryWire n, rcuSumWire n i, rcuAncWire n i], by
    intro a b hab
    have hi := i.isLt
    fin_cases a <;> fin_cases b <;>
      simp [rcuCarryWire, rcuSumWire, rcuAncWire, Fin.ext_iff] at hab ⊢ <;> omega⟩

/-- Single placed `optFullUnadderGate` at bit position `i` of the `n`-bit RCU. -/
noncomputable def rcuStepGate (n : ℕ) (i : Fin n) : PlacedGate (2 * n + 1) :=
  ⟨3, optFullUnadderGate, rcuStepWires n i⟩

/-- The `(2 * n + 1)`-qubit quantum Ripple-Carry-Unadder circuit (`main.tex`, Section 3.3),
applying `optFullUnadderGate` sequentially from MSB (`0`) to LSB (`n - 1`). -/
noncomputable def rcuCircuit (n : ℕ) : Circuit (2 * n + 1) :=
  (List.finRange n).map (rcuStepGate n)

/-- Pack a carry bit `c` and two `n`-bit registers `u, v` into a `(2 * n + 1)`-bit basis string
`|c⟩|u⟩|v⟩`. -/
def rcuPack {n : ℕ} (c : Bool) (u v : BitString n) : Fin (2 * n + 1) → Bool :=
  fun q ↦
    if h0 : q.val = 0 then c
    else if h1 : q.val < 1 + n then u ⟨q.val - 1, by omega⟩
    else v ⟨q.val - (1 + n), by omega⟩

/-- Read the carry wire from a `(2 * n + 1)`-bit RCU register state. -/
def rcuCarry {n : ℕ} (z : Fin (2 * n + 1) → Bool) : Bool :=
  z (rcuCarryWire n)

/-- Read the `n`-bit sum / `b` register from a `(2 * n + 1)`-bit RCU register state. -/
def rcuSumReg {n : ℕ} (z : Fin (2 * n + 1) → Bool) : BitString n :=
  fun i ↦ z (rcuSumWire n i)

/-- Read the `n`-bit ancilla / `a` register from a `(2 * n + 1)`-bit RCU register state. -/
def rcuAncReg {n : ℕ} (z : Fin (2 * n + 1) → Bool) : BitString n :=
  fun i ↦ z (rcuAncWire n i)

/-- Initial basis state `|c_out⟩|sum⟩|0^n⟩` of the `n`-bit RCU. -/
def rcuInput {n : ℕ} (cOut : Bool) (sum : BitString n) : Fin (2 * n + 1) → Bool :=
  rcuPack cOut sum (fun _ ↦ false)

/-- `rcuInput cOut sum` equals `rcuPack cOut sum (fun _ ↦ false)`. -/
theorem rcuInput_eq_rcuPack {n : ℕ} (cOut : Bool) (sum : BitString n) :
    rcuInput cOut sum = rcuPack cOut sum (fun _ ↦ false) := by
  rfl

/-- Underlying index of `rcuCarryWire n` is `0`. -/
theorem rcuCarryWire_val (n : ℕ) : (rcuCarryWire n).val = 0 := by
  rfl

/-- Underlying index of `rcuSumWire n i` is `1 + i.val`. -/
theorem rcuSumWire_val (n : ℕ) (i : Fin n) : (rcuSumWire n i).val = 1 + i.val := by
  rfl

/-- Underlying index of `rcuAncWire n i` is `1 + n + i.val`. -/
theorem rcuAncWire_val (n : ℕ) (i : Fin n) : (rcuAncWire n i).val = 1 + n + i.val := by
  rfl

@[simp] theorem rcuPack_carry {n : ℕ} (c : Bool) (u v : BitString n) :
    rcuPack c u v (rcuCarryWire n) = c := by
  simp [rcuPack, rcuCarryWire]

@[simp] theorem rcuPack_sum {n : ℕ} (c : Bool) (u v : BitString n) (i : Fin n) :
    rcuPack c u v (rcuSumWire n i) = u i := by
  have h1 : (rcuSumWire n i).val ≠ 0 := by simp [rcuSumWire]
  have h2 : (rcuSumWire n i).val < 1 + n := by simp [rcuSumWire]
  simp only [rcuPack, h1, ↓reduceDIte, h2]
  congr 1
  ext
  simp [rcuSumWire]

@[simp] theorem rcuPack_anc {n : ℕ} (c : Bool) (u v : BitString n) (i : Fin n) :
    rcuPack c u v (rcuAncWire n i) = v i := by
  have h1 : (rcuAncWire n i).val ≠ 0 := by simp [rcuAncWire]
  have h2 : ¬(rcuAncWire n i).val < 1 + n := by simp [rcuAncWire]
  simp only [rcuPack, h1, ↓reduceDIte, h2]
  congr 1
  ext
  simp [rcuAncWire]

@[simp] theorem rcuCarry_rcuPack {n : ℕ} (c : Bool) (u v : BitString n) :
    rcuCarry (rcuPack c u v) = c :=
  rcuPack_carry c u v

@[simp] theorem rcuSumReg_rcuPack {n : ℕ} (c : Bool) (u v : BitString n) :
    rcuSumReg (rcuPack c u v) = u :=
  funext fun i ↦ rcuPack_sum c u v i

@[simp] theorem rcuAncReg_rcuPack {n : ℕ} (c : Bool) (u v : BitString n) :
    rcuAncReg (rcuPack c u v) = v :=
  funext fun i ↦ rcuPack_anc c u v i

/-- Unpacking and repacking any `(2 * n + 1)`-bit RCU register recovers the original state. -/
theorem rcuPack_unpack {n : ℕ} (z : Fin (2 * n + 1) → Bool) :
    rcuPack (rcuCarry z) (rcuSumReg z) (rcuAncReg z) = z := by
  funext q
  simp only [rcuPack, rcuCarry, rcuSumReg, rcuAncReg]
  split_ifs with h0 h1
  · congr 1; ext; exact h0.symm
  · congr 1; ext; simp [rcuSumWire]; omega
  · congr 1; ext; simp [rcuAncWire]; omega

/-- Equivalence between RCU register basis strings and triples `(c, u, v)`. -/
def rcuEquiv (n : ℕ) : (Fin (2 * n + 1) → Bool) ≃ Bool × BitString n × BitString n where
  toFun z := (rcuCarry z, rcuSumReg z, rcuAncReg z)
  invFun p := rcuPack p.1 p.2.1 p.2.2
  left_inv z := rcuPack_unpack z
  right_inv p := by
    rcases p with ⟨c, u, v⟩
    refine Prod.ext (rcuPack_carry c u v) (Prod.ext ?_ ?_)
    · funext i; exact rcuPack_sum c u v i
    · funext i; exact rcuPack_anc c u v i

/-- `rcuPack` is injective in all three components. -/
theorem rcuPack_injective {n : ℕ} {c₁ c₂ : Bool} {u₁ u₂ v₁ v₂ : BitString n}
    (h : rcuPack c₁ u₁ v₁ = rcuPack c₂ u₂ v₂) : c₁ = c₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have h' := congrArg (rcuEquiv n) h
  simpa [rcuEquiv] using h'

/-! ### Exact Closed-Form Amplitude of the Quantum RCU -/

/-- Number of bit positions where the carry-out differs from the sum bit along the forward
ripple-carry addition of `(a, b, c_in)`; each such position contributes a factor `1/√3` to the
RCU amplitude. -/
def rcaMismatchCount : {n : ℕ} → BitString n → BitString n → Bool → ℕ
  | 0, _, _, _ => 0
  | _ + 1, a, b, cIn =>
    let cMid := fullAdderCarry (a (Fin.last _)) (b (Fin.last _)) cIn
    let sLast := fullAdderSum (a (Fin.last _)) (b (Fin.last _)) cIn
    rcaMismatchCount (Fin.init a) (Fin.init b) cMid + if cMid = sLast then 0 else 1

/-- The mismatch count is bounded by the bit width `n`. -/
theorem rcaMismatchCount_le {n : ℕ} (a b : BitString n) (cIn : Bool) :
    rcaMismatchCount a b cIn ≤ n := by
  induction n generalizing cIn with
  | zero => simp [rcaMismatchCount]
  | succ n ih =>
    simp only [rcaMismatchCount]
    have h := ih (Fin.init a) (Fin.init b) (fullAdderCarry (a (Fin.last n)) (b (Fin.last n)) cIn)
    split_ifs <;> omega

/-- The mismatch count on all-zero inputs with zero carry-in is `0`. -/
@[simp] theorem rcaMismatchCount_false (n : ℕ) :
    rcaMismatchCount (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) false = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hfc : fullAdderCarry false false false = false :=
      (fullAdder_unique (a := false) (b := false) (cIn := false)
        (cOut := false) (sum := false) (by decide)).1.symm
    have hfs : fullAdderSum false false false = false :=
      (fullAdder_unique (a := false) (b := false) (cIn := false)
        (cOut := false) (sum := false) (by decide)).2.symm
    simp only [rcaMismatchCount, hfc, hfs, ↓reduceIte, add_zero]
    exact ih

private def takeBits {n k : ℕ} (hk : k ≤ n) (u : BitString n) : BitString k :=
  fun i ↦ u ⟨i.val, by omega⟩

private noncomputable def rcuPrefix (n : ℕ) : (k : ℕ) → k ≤ n → Circuit (2 * n + 1)
  | 0, _ => []
  | k + 1, hk => rcuPrefix n k (Nat.le_of_succ_le hk) ++ [rcuStepGate n ⟨k, hk⟩]

private theorem rcuPrefix_eq_take (n k : ℕ) (hk : k ≤ n) :
    rcuPrefix n k hk = ((List.finRange n).take k).map (rcuStepGate n) := by
  induction k with
  | zero => simp [rcuPrefix]
  | succ k ih =>
    rw [rcuPrefix, ih (Nat.le_of_succ_le hk)]
    have htake : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hk⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.length_take, List.length_finRange] at hi1
        rw [List.getElem_take, List.getElem_finRange]
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_finRange]
        · have hi_eq : i = k := by omega
          rw [List.getElem_append_right (by simp; omega)]
          simp [hi_eq]
    rw [htake, List.map_append, List.map_singleton]

private theorem rcuPrefix_self (n : ℕ) : rcuPrefix n n le_rfl = rcuCircuit n := by
  rw [rcuPrefix_eq_take, List.take_of_length_le (by simp), rcuCircuit]

private theorem rcuStepGate_matrix_apply_pack {n : ℕ} (i : Fin n)
    (cOut cIn : Bool) (b u a v : BitString n) :
    ((rcuStepGate n i).matrix : Matrix _ _ ℂ) (rcuPack cIn b a) (rcuPack cOut u v) =
    if (∀ j : Fin n, j ≠ i → b j = u j ∧ a j = v j) then
      (optFullUnadderGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
        ![cIn, b i, a i] ![cOut, u i, v i]
    else 0 := by
  rw [rcuStepGate, PlacedGate.matrix_apply]
  have hcond :
      (∀ q : Fin (2 * n + 1), (¬∃ t : Fin 3, rcuStepWires n i t = q) →
        rcuPack cIn b a q = rcuPack cOut u v q) ↔
      (∀ j : Fin n, j ≠ i → b j = u j ∧ a j = v j) := by
    constructor
    · intro h j hji
      constructor
      · have hnot : ¬∃ t : Fin 3, rcuStepWires n i t = rcuSumWire n j := by
          rintro ⟨t, ht⟩
          fin_cases t <;>
            simp [rcuStepWires, rcuCarryWire, rcuSumWire, rcuAncWire, Fin.ext_iff] at ht
          · omega
          · exact hji (Fin.ext ht.symm)
          · omega
        simpa using h (rcuSumWire n j) hnot
      · have hnot : ¬∃ t : Fin 3, rcuStepWires n i t = rcuAncWire n j := by
          rintro ⟨t, ht⟩
          fin_cases t <;>
            simp [rcuStepWires, rcuCarryWire, rcuSumWire, rcuAncWire, Fin.ext_iff] at ht
          · omega
          · omega
          · exact hji (Fin.ext (by omega))
        simpa using h (rcuAncWire n j) hnot
    · intro h q hq
      have hq0 : q.val ≠ 0 := fun h0 ↦ hq ⟨0, Fin.ext (by simp [rcuStepWires, rcuCarryWire, h0])⟩
      by_cases h1 : q.val < 1 + n
      · let j : Fin n := ⟨q.val - 1, by omega⟩
        have hqeq : q = rcuSumWire n j := Fin.ext (by simp [rcuSumWire, j]; omega)
        have hji : j ≠ i := fun heq ↦
          hq ⟨1, by rw [hqeq, heq]; rfl⟩
        rw [hqeq, rcuPack_sum, rcuPack_sum]
        exact (h j hji).1
      · let j : Fin n := ⟨q.val - (1 + n), by omega⟩
        have hqeq : q = rcuAncWire n j := Fin.ext (by simp [rcuAncWire, j]; omega)
        have hji : j ≠ i := fun heq ↦
          hq ⟨2, by rw [hqeq, heq]; rfl⟩
        rw [hqeq, rcuPack_anc, rcuPack_anc]
        exact (h j hji).2
  have hcomp1 : rcuPack cIn b a ∘ rcuStepWires n i = ![cIn, b i, a i] := by
    funext t
    fin_cases t
    · exact rcuPack_carry cIn b a
    · exact rcuPack_sum cIn b a i
    · exact rcuPack_anc cIn b a i
  have hcomp2 : rcuPack cOut u v ∘ rcuStepWires n i = ![cOut, u i, v i] := by
    funext t
    fin_cases t
    · exact rcuPack_carry cOut u v
    · exact rcuPack_sum cOut u v i
    · exact rcuPack_anc cOut u v i
  rw [if_congr hcond rfl rfl, hcomp1, hcomp2]

private theorem rcuPrefix_run_apply {n k : ℕ} (hk : k ≤ n)
    (cOut cIn : Bool) (sum b a : BitString n) :
    ((rcuPrefix n k hk).run (rcuPack cOut sum (fun _ ↦ false))).ofLp (rcuPack cIn b a) =
    if (∀ j : Fin n, k ≤ j.val → b j = sum j ∧ a j = false) ∧
       msbVal (takeBits hk a) + msbVal (takeBits hk b) + cIn.toNat =
         2 ^ k * cOut.toNat + msbVal (takeBits hk sum) then
      (((Real.sqrt 3)⁻¹ : ℝ) ^ rcaMismatchCount (takeBits hk a) (takeBits hk b) cIn : ℂ)
    else 0 := by
  induction k generalizing cIn b a with
  | zero =>
    simp only [rcuPrefix, Circuit.run, Circuit.eval_nil, ket_apply, rcaMismatchCount, pow_zero,
      one_mul, msbVal_zero_len, zero_add]
    have hiff : rcuPack cIn b a = rcuPack cOut sum (fun _ ↦ false) ↔
        (∀ j : Fin n, 0 ≤ j.val → b j = sum j ∧ a j = false) ∧ cIn.toNat = cOut.toNat := by
      constructor
      · intro h
        obtain ⟨hc, hb, ha⟩ := rcuPack_injective h
        refine ⟨fun j _ ↦ ⟨congrFun hb j, congrFun ha j⟩, by rw [hc]⟩
      · rintro ⟨hba, hc⟩
        have hc' : cIn = cOut := by cases cIn <;> cases cOut <;> simp_all
        have hb' : b = sum := funext fun j ↦ (hba j (Nat.zero_le _)).1
        have ha' : a = fun _ ↦ false := funext fun j ↦ (hba j (Nat.zero_le _)).2
        rw [hc', hb', ha']
    simp [hiff]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let i : Fin n := ⟨k, hk⟩
    have hstep :
        ((rcuPrefix n (k + 1) hk).run (rcuPack cOut sum (fun _ ↦ false))).ofLp (rcuPack cIn b a) =
        ∑ z : Fin (2 * n + 1) → Bool,
          ((rcuStepGate n i).matrix : Matrix _ _ ℂ) (rcuPack cIn b a) z *
            ((rcuPrefix n k hk').run (rcuPack cOut sum (fun _ ↦ false))).ofLp z := by
      rw [rcuPrefix, Circuit.run, Circuit.eval_append]
      simp only [Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, unitaryEquiv_apply,
        Matrix.mulVec, dotProduct, Circuit.run]
      rfl
    rw [hstep]
    let cMid0 : Bool := fullAdderCarry (a i) (b i) cIn
    let sLast0 : Bool := fullAdderSum (a i) (b i) cIn
    let u0 : BitString n := Function.update b i (sum i)
    let v0 : BitString n := Function.update a i false
    let z0 : Fin (2 * n + 1) → Bool := rcuPack cMid0 u0 v0
    have hsingle : ∀ z : Fin (2 * n + 1) → Bool, z ≠ z0 →
        ((rcuStepGate n i).matrix : Matrix _ _ ℂ) (rcuPack cIn b a) z *
          ((rcuPrefix n k hk').run (rcuPack cOut sum (fun _ ↦ false))).ofLp z = 0 := by
      intro z hz
      rw [← rcuPack_unpack z, rcuStepGate_matrix_apply_pack, ih hk']
      by_cases h1 : ∀ j : Fin n, j ≠ i → b j = rcuSumReg z j ∧ a j = rcuAncReg z j
      · by_cases h2 :
            (∀ j : Fin n, k ≤ j.val → rcuSumReg z j = sum j ∧ rcuAncReg z j = false) ∧
            msbVal (takeBits hk' (rcuAncReg z)) + msbVal (takeBits hk' (rcuSumReg z)) +
              (rcuCarry z).toNat = 2 ^ k * cOut.toNat + msbVal (takeBits hk' sum)
        · rw [ite_eq_left h1, ite_eq_left h2]
          have hvi : rcuAncReg z i = false := (h2.1 i le_rfl).2
          have hui : rcuSumReg z i = sum i := (h2.1 i le_rfl).1
          rw [hvi, optFullUnadderGate_apply_ancZero]
          by_cases hrel : fullUnadderRelation (rcuCarry z) (rcuSumReg z i) cIn (b i) (a i)
          · exfalso
            apply hz
            have huniq := fullAdder_unique hrel
            have hcz : rcuCarry z = cMid0 := huniq.1
            have huz : rcuSumReg z = u0 := by
              funext j
              by_cases hji : j = i
              · subst hji; simp [u0, hui]
              · simp [u0, hji, (h1 j hji).1]
            have hvz : rcuAncReg z = v0 := by
              funext j
              by_cases hji : j = i
              · subst hji; simp [v0, hvi]
              · simp [v0, hji, (h1 j hji).2]
            rw [← rcuPack_unpack z, hcz, huz, hvz]
          · rw [fullUnadderAmp_eq_zero_of_not hrel]
            simp
        · simp [h2]
      · simp [h1]
    rw [Finset.sum_eq_single z0 (fun z _ hz ↦ hsingle z hz) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [z0]
    rw [rcuStepGate_matrix_apply_pack, ih hk']
    have hagree : ∀ j : Fin n, j ≠ i → b j = u0 j ∧ a j = v0 j := fun j hji ↦ by
      simp [u0, v0, hji]
    rw [ite_eq_left hagree]
    have hv0i : v0 i = false := by simp [v0]
    have hu0i : u0 i = sum i := by simp [u0]
    rw [hv0i, hu0i, optFullUnadderGate_apply_ancZero]
    -- Compare prefix `takeBits` of `u0, v0` with `Fin.init` of `takeBits hk`
    have hinit_a : Fin.init (takeBits hk a) = takeBits hk' a := by
      funext j; rfl
    have hinit_b : Fin.init (takeBits hk b) = takeBits hk' b := by
      funext j; rfl
    have hinit_s : Fin.init (takeBits hk sum) = takeBits hk' sum := by
      funext j; rfl
    have htake_v0 : takeBits hk' v0 = takeBits hk' a := by
      funext j
      have hji : (⟨j.val, by omega⟩ : Fin n) ≠ i := by
        simp [i, Fin.ext_iff]; omega
      simp [takeBits, v0, hji]
    have htake_u0 : takeBits hk' u0 = takeBits hk' b := by
      funext j
      have hji : (⟨j.val, by omega⟩ : Fin n) ≠ i := by
        simp [i, Fin.ext_iff]; omega
      simp [takeBits, u0, hji]
    have hlast_a : takeBits hk a (Fin.last k) = a i := rfl
    have hlast_b : takeBits hk b (Fin.last k) = b i := rfl
    have hlast_s : takeBits hk sum (Fin.last k) = sum i := rfl
    have htail_iff :
        (∀ j : Fin n, k ≤ j.val → u0 j = sum j ∧ v0 j = false) ↔
        (∀ j : Fin n, k + 1 ≤ j.val → b j = sum j ∧ a j = false) := by
      constructor
      · intro h j hj
        have hji : j ≠ i := by simp [i, Fin.ext_iff]; omega
        have h' := h j (by omega)
        simpa [u0, v0, hji] using h'
      · intro h j hj
        by_cases hji : j = i
        · subst hji; simp [u0, v0]
        · have hj' : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun heq ↦ hji (Fin.ext heq)
            omega
          simpa [u0, v0, hji] using h j hj'
    have harith_iff :
        (fullUnadderRelation cMid0 (sum i) cIn (b i) (a i) ∧
         msbVal (takeBits hk' a) + msbVal (takeBits hk' b) + cMid0.toNat =
           2 ^ k * cOut.toNat + msbVal (takeBits hk' sum)) ↔
        msbVal (takeBits hk a) + msbVal (takeBits hk b) + cIn.toNat =
          2 ^ (k + 1) * cOut.toNat + msbVal (takeBits hk sum) := by
      rw [msbVal_succ_last (takeBits hk a), msbVal_succ_last (takeBits hk b),
        msbVal_succ_last (takeBits hk sum), hinit_a, hinit_b, hinit_s, hlast_a, hlast_b, hlast_s,
        pow_succ']
      constructor
      · rintro ⟨hrel, hprev⟩
        rw [← fullUnadderRelation_iff_unop_fullAdder, mem_unop, fullAdder_eq_iff] at hrel
        linarith
      · intro hbig
        have hfa := fullAdder_spec (a i) (b i) cIn
        change (a i).toNat + (b i).toNat + cIn.toNat = sLast0.toNat + 2 * cMid0.toNat at hfa
        have hbig' : 2 * (msbVal (takeBits hk' a) + msbVal (takeBits hk' b) + cMid0.toNat) +
            sLast0.toNat =
            2 * (2 ^ k * cOut.toNat + msbVal (takeBits hk' sum)) + (sum i).toNat := by
          linarith
        have hlt1 : sLast0.toNat < 2 := by cases sLast0 <;> decide
        have hlt2 : (sum i).toNat < 2 := by cases sum i <;> decide
        have hmod : sLast0.toNat = (sum i).toNat := by omega
        have hrel : fullUnadderRelation cMid0 (sum i) cIn (b i) (a i) := by
          rw [← fullUnadderRelation_iff_unop_fullAdder, mem_unop, fullAdder_eq_iff]
          linarith
        exact ⟨hrel, by omega⟩
    rw [htake_v0, htake_u0]
    by_cases hgoal :
        (∀ j : Fin n, k + 1 ≤ j.val → b j = sum j ∧ a j = false) ∧
        msbVal (takeBits hk a) + msbVal (takeBits hk b) + cIn.toNat =
          2 ^ (k + 1) * cOut.toNat + msbVal (takeBits hk sum)
    · rw [ite_eq_left hgoal]
      have h1 : ∀ j : Fin n, k ≤ j.val → u0 j = sum j ∧ v0 j = false := htail_iff.mpr hgoal.1
      obtain ⟨hrel, hprev⟩ := harith_iff.mpr hgoal.2
      rw [ite_eq_left ⟨h1, hprev⟩]
      have hsEq : sum i = sLast0 := (fullAdder_unique hrel).2
      rw [fullUnadderAmp_eq_of_rel hrel]
      simp only [rcaMismatchCount, hinit_a, hinit_b, hlast_a, hlast_b]
      rw [hsEq]
      split_ifs <;> simp [pow_succ, mul_comm, cMid0]
    · rw [ite_eq_right hgoal]
      by_cases hcond :
          (∀ j : Fin n, k ≤ j.val → u0 j = sum j ∧ v0 j = false) ∧
          msbVal (takeBits hk' a) + msbVal (takeBits hk' b) + cMid0.toNat =
            2 ^ k * cOut.toNat + msbVal (takeBits hk' sum)
      · rw [ite_eq_left hcond]
        have hnotrel : ¬fullUnadderRelation cMid0 (sum i) cIn (b i) (a i) := fun hrel ↦
          hgoal ⟨htail_iff.mp hcond.1, harith_iff.mp ⟨hrel, hcond.2⟩⟩
        rw [fullUnadderAmp_eq_zero_of_not hnotrel]
        simp
      · rw [ite_eq_right hcond, mul_zero]

/-- Exact closed-form amplitude of the `(2 * n + 1)`-qubit quantum Ripple-Carry-Unadder started on
`|c_out⟩|sum⟩|0^n⟩` (`main.tex`, Section 3.3). -/
theorem rcuCircuit_run_apply {n : ℕ} (cOut cIn : Bool) (sum b a : BitString n) :
    ((rcuCircuit n).run (rcuInput cOut sum)).ofLp (rcuPack cIn b a) =
    if msbVal a + msbVal b + cIn.toNat = 2 ^ n * cOut.toNat + msbVal sum then
      (((Real.sqrt 3)⁻¹ : ℝ) ^ rcaMismatchCount a b cIn : ℂ)
    else 0 := by
  rw [← rcuPrefix_self n, rcuInput, rcuPrefix_run_apply le_rfl]
  have htake : ∀ u : BitString n, takeBits (le_rfl : n ≤ n) u = u := fun u ↦ by
    funext i; rfl
  have hvac : ∀ j : Fin n, n ≤ j.val → b j = sum j ∧ a j = false := fun j hj ↦
    absurd hj (Nat.not_le.mpr j.isLt)
  simp [htake]

/-- Exact support characterization of the quantum RCU (`main.tex`, Section 3.3):
an output basis state `|c_in⟩|b⟩|a⟩` has strictly positive measurement probability iff
`a + b + c_in = 2 ^ n * c_out + sum`. -/
theorem rcuCircuit_measure_pos_iff {n : ℕ} (cOut cIn : Bool) (sum b a : BitString n) :
    0 < (rcuCircuit n).measure (rcuInput cOut sum) (rcuPack cIn b a) ↔
      msbVal a + msbVal b + cIn.toNat = 2 ^ n * cOut.toNat + msbVal sum := by
  rw [Circuit.measure_apply, rcuCircuit_run_apply]
  split_ifs with h
  · simp only [h, iff_true]
    rw [ENNReal.ofReal_pos]
    have hbase : 0 < (Real.sqrt 3)⁻¹ := by positivity
    have hpow : 0 < ((Real.sqrt 3)⁻¹ : ℝ) ^ rcaMismatchCount a b cIn := pow_pos hbase _
    rw [Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hbase)]
    positivity
  · simp [h]

/-- Exact support characterization of the quantum RCU with `c_out = 0` (`main.tex:204`,
Eq. `eq:RCU`): an output `(c_in, b, a)` has strictly positive measurement probability iff
`a + b + c_in = sum`. -/
theorem rcuCircuit_measure_pos_iff_zero_carry {n : ℕ} (cIn : Bool) (sum b a : BitString n) :
    0 < (rcuCircuit n).measure (rcuInput false sum) (rcuPack cIn b a) ↔
      msbVal a + msbVal b + cIn.toNat = msbVal sum := by
  simpa using rcuCircuit_measure_pos_iff false cIn sum b a

/-- The set of all valid `(2 * n + 1)`-bit RCU output basis states satisfying
`a + b + c_in = 2 ^ n * c_out + sum`. -/
def rcuValidOutputs {n : ℕ} (cOut : Bool) (sum : BitString n) : Finset (Fin (2 * n + 1) → Bool) :=
  Finset.univ.filter fun z ↦
    msbVal (rcuAncReg z) + msbVal (rcuSumReg z) + (rcuCarry z).toNat =
      2 ^ n * cOut.toNat + msbVal sum

/-- Total measurement probability of the quantum RCU on the valid output set equals `1`. -/
theorem rcuCircuit_measureProb_valid_eq_one {n : ℕ} (cOut : Bool) (sum : BitString n) :
    measureProb ((rcuCircuit n).run (rcuInput cOut sum)) (rcuValidOutputs cOut sum) = 1 := by
  have hcompl :
      measureProb ((rcuCircuit n).run (rcuInput cOut sum)) (rcuValidOutputs cOut sum)ᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [Finset.mem_compl, rcuValidOutputs, Finset.mem_filter] at hz
    have hne : msbVal (rcuAncReg z) + msbVal (rcuSumReg z) + (rcuCarry z).toNat ≠
        2 ^ n * cOut.toNat + msbVal sum := fun heq ↦ hz ⟨Finset.mem_univ _, heq⟩
    rw [← rcuPack_unpack z, rcuCircuit_run_apply, ite_eq_right hne]
    simp
  have htot := measureProb_compl ((rcuCircuit n).run (rcuInput cOut sum)) (rcuValidOutputs cOut sum)
  rw [hcompl, Circuit.norm_run, one_pow] at htot
  linarith

/-! ### Section 3.4.2: Support Cardinality `2 * N + 1` -/

/-- Exact support cardinality of the quantum RCU (`main.tex:380`, Section 3.4.2):
for `c_out = 0` and `n`-bit input `sum` representing `N = msbVal sum < 2 ^ n`, the number of
output triples `(c_in, b, a)` with strictly positive measurement probability is `2 * N + 1`. -/
theorem rcuCircuit_support_card {n : ℕ} (sum : BitString n) :
    (rcuValidOutputs false sum).card = 2 * msbVal sum + 1 := by
  set N := msbVal sum
  have hN : N < 2 ^ n := msbVal_lt sum
  let S0 : Finset (Fin (2 * n + 1) → Bool) :=
    (Finset.range (N + 1)).image fun a ↦
      rcuPack false (natToMsbBits n (N - a)) (natToMsbBits n a)
  let S1 : Finset (Fin (2 * n + 1) → Bool) :=
    (Finset.range N).image fun a ↦
      rcuPack true (natToMsbBits n (N - 1 - a)) (natToMsbBits n a)
  have hunion : rcuValidOutputs false sum = S0 ∪ S1 := by
    ext z
    simp only [rcuValidOutputs, Finset.mem_filter, Finset.mem_univ, true_and, Bool.toNat_false,
      mul_zero, zero_add, Finset.mem_union, S0, S1, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      rcases hc : rcuCarry z with _ | _
      · left
        refine ⟨msbVal (rcuAncReg z), by rw [hc] at h; simp at h; omega, ?_⟩
        have hb : N - msbVal (rcuAncReg z) = msbVal (rcuSumReg z) := by
          rw [hc] at h; simp at h; omega
        rw [hb, natToMsbBits_msbVal, natToMsbBits_msbVal, ← hc, rcuPack_unpack]
      · right
        refine ⟨msbVal (rcuAncReg z), by rw [hc] at h; simp at h; omega, ?_⟩
        have hb : N - 1 - msbVal (rcuAncReg z) = msbVal (rcuSumReg z) := by
          rw [hc] at h; simp at h; omega
        rw [hb, natToMsbBits_msbVal, natToMsbBits_msbVal, ← hc, rcuPack_unpack]
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · simp only [rcuAncReg_rcuPack, rcuSumReg_rcuPack, rcuCarry_rcuPack, Bool.toNat_false,
          add_zero]
        rw [msbVal_natToMsbBits_of_lt (by omega), msbVal_natToMsbBits_of_lt (by omega)]
        omega
      · simp only [rcuAncReg_rcuPack, rcuSumReg_rcuPack, rcuCarry_rcuPack, Bool.toNat_true]
        rw [msbVal_natToMsbBits_of_lt (by omega), msbVal_natToMsbBits_of_lt (by omega)]
        omega
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [S0, S1, Finset.mem_image] at hz0 hz1
    rcases hz0 with ⟨a0, _, rfl⟩
    rcases hz1 with ⟨a1, _, hEq⟩
    have hc := (rcuPack_injective hEq).1
    exact Bool.false_ne_true hc.symm
  have hcard0 : S0.card = N + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a1 ha1 a2 ha2 hEq
    simp only [Finset.coe_range, Set.mem_Iio] at ha1 ha2
    have ha := (rcuPack_injective hEq).2.2
    have hv := congrArg msbVal ha
    rwa [msbVal_natToMsbBits_of_lt (by omega), msbVal_natToMsbBits_of_lt (by omega)] at hv
  have hcard1 : S1.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a1 ha1 a2 ha2 hEq
    simp only [Finset.coe_range, Set.mem_Iio] at ha1 ha2
    have ha := (rcuPack_injective hEq).2.2
    have hv := congrArg msbVal ha
    rwa [msbVal_natToMsbBits_of_lt (by omega), msbVal_natToMsbBits_of_lt (by omega)] at hv
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard0, hcard1]
  omega

/-! ### Appendix A: Concrete 3-Bit RCU Example (`sum = 6`, Fig. `fig:RCU6QCircuit`) -/

/-- For the 3-bit RCU with input `sum = 6` (`110₂`, `main.tex:312, 497`), there are exactly
`13 = 2 * 6 + 1` output triples in the support. -/
theorem rcuCircuit_three_six_card :
    (rcuValidOutputs false (natToMsbBits 3 6)).card = 13 := by
  rw [rcuCircuit_support_card, msbVal_natToMsbBits_of_lt (by norm_num)]

/-- Concrete non-degenerate witness for the 3-bit RCU with input `sum = 6`:
the triple `(a = 2, b = 4, c_in = 0)` occurs with strictly positive measurement probability. -/
theorem rcuCircuit_three_six_witness :
    0 < (rcuCircuit 3).measure (rcuInput false (natToMsbBits 3 6))
      (rcuPack false (natToMsbBits 3 4) (natToMsbBits 3 2)) := by
  rw [rcuCircuit_measure_pos_iff_zero_carry, msbVal_natToMsbBits_of_lt (by norm_num),
    msbVal_natToMsbBits_of_lt (by norm_num), msbVal_natToMsbBits_of_lt (by norm_num)]
  norm_num

end Papers.arxiv_2510_08027
