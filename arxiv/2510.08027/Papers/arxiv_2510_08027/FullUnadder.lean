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
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2510_08027.Unoperations

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full-Unadder Truth Table, 5-Qubit Circuit, and Optimised 3-Qubit Gate

This module formalizes Section 3.2 (Table 1, Section 3.2.1, Section 3.2.2) and the exact
quantum equivalence underlying Section 3.4.1 of Paul Kohl, *Integer Factoring with Unoperations*
(`arXiv:2510.08027`):

- The 1-bit full-unadder relation `fullUnadderRelation` and uniform output probability table
  `fullUnadderTableProb` (Table `tab:Full-UnadderTruthTable`, `main.tex:209-232`).
- The single-qubit Bloch-sphere rotation `ryGate θ` and the explicit evaluation
  `ryGate (2 * Real.arccos (Real.sqrt (2 / 3)))` (`main.tex:252-258`, Eq. 7).
- General multi-controlled quantum gates `multiCtrlGate` with arbitrary `0`/`1` control patterns.
- The 5-qubit full-unadder quantum circuit `fullUnadderCircuit5` built from controlled `R_y`, `H`,
  and `X` gates (`main.tex:235-262`), proved to reproduce Table 1 exactly.
- The optimised 3-qubit unitary gate `optFullUnadderGate` given entry-for-entry by the explicit
  `8 × 8` unitary matrix in Eq. `eq:OptFull-UnadderMatrix` (`main.tex:277-303`), proved unitary
  and proved to have the exact same `(c_in, b, a)` measurement probability distribution as
  `fullUnadderCircuit5` and Table 1.

## Main definitions

- `Papers.arxiv_2510_08027.fullUnadderRelation`,
  `Papers.arxiv_2510_08027.fullUnadderTableProb`: specification and Table 1 probabilities.
- `Papers.arxiv_2510_08027.ryGate`, `Papers.arxiv_2510_08027.unadderAngle`: single-qubit
  `R_y` rotation gate and the angle `2 * arccos(√(2/3))`.
- `Papers.arxiv_2510_08027.multiCtrlGate`: multi-controlled quantum gate with arbitrary `0`/`1`
  control pattern.
- `Papers.arxiv_2510_08027.fullUnadderCircuit5`: 5-qubit full-unadder quantum circuit.
- `Papers.arxiv_2510_08027.optFullUnadderMatrix`,
  `Papers.arxiv_2510_08027.optFullUnadderGate`: optimised 3-qubit full-unadder unitary gate.

## Main results

- `Papers.arxiv_2510_08027.ryGate_unadderAngle_apply`: exact matrix of `R_y(2 arccos √(2/3))`.
- `Papers.arxiv_2510_08027.fullUnadderCircuit5_measureProb`: 5-qubit circuit matches Table 1.
- `Papers.arxiv_2510_08027.optFullUnadderMatrix_mem_unitaryGroup`: Eq. `eq:OptFull-UnadderMatrix`
  is unitary.
- `Papers.arxiv_2510_08027.optFullUnadderGate_measureProb`: optimised 3-qubit gate matches
  Table 1.
- `Papers.arxiv_2510_08027.fullUnadder5_equiv_optFullUnadder3`: exact equivalence of the
  5-qubit circuit and 3-qubit optimised gate (`main.tex`, Section 3.4.1).
-/

public section

namespace Papers.arxiv_2510_08027

open Cslib Cslib.BitString Cslib.Quantum Matrix

/-! ### Section 3.2: Full-Unadder Specification and Truth Table (Table 1) -/

/-- Valid input-output relation for the 1-bit full-unadder:
`a + b + c_in = sum + 2 * c_out` (`main.tex`, Table `tab:Full-UnadderTruthTable`). -/
@[expose] def fullUnadderRelation (cOut sum cIn b a : Bool) : Prop :=
  a.toNat + b.toNat + cIn.toNat = sum.toNat + 2 * cOut.toNat

instance instDecidableFullUnadderRelation (cOut sum cIn b a : Bool) :
    Decidable (fullUnadderRelation cOut sum cIn b a) :=
  inferInstanceAs (Decidable (a.toNat + b.toNat + cIn.toNat = sum.toNat + 2 * cOut.toNat))

/-- The full-unadder relation is the exact unoperation of the classical 1-bit full-adder. -/
theorem fullUnadderRelation_iff_unop_fullAdder (cOut sum cIn b a : Bool) :
    (cIn, b, a) ∈ unop fullAdder (cOut, sum) ↔ fullUnadderRelation cOut sum cIn b a := by
  rw [mem_unop, fullAdder_eq_iff]
  rfl

/-- Exact output probability of `(c_in, b, a)` given `(c_out, sum)` from Table 1
(`main.tex:209-232`): `1` for `(0, 0) ↦ (0, 0, 0)` and `(1, 1) ↦ (1, 1, 1)`, `1/3` for the three
valid outputs of `(0, 1)` and `(1, 0)`, and `0` otherwise. -/
noncomputable def fullUnadderTableProb (cOut sum cIn b a : Bool) : ℝ :=
  if fullUnadderRelation cOut sum cIn b a then
    if cOut = sum then 1 else (1 : ℝ) / 3
  else 0

/-- An output `(c_in, b, a)` has strictly positive probability in Table 1 iff it satisfies
`fullUnadderRelation`. -/
theorem fullUnadderTableProb_pos_iff (cOut sum cIn b a : Bool) :
    0 < fullUnadderTableProb cOut sum cIn b a ↔ fullUnadderRelation cOut sum cIn b a := by
  unfold fullUnadderTableProb
  split_ifs with hrel heq
  · simp [hrel]
  · simp [hrel]
  · simp [hrel]

/-- Non-negative real amplitude of the full-unadder output `(c_in, b, a)` on input `(c_out, sum)`
with ancilla `0`: `1` if valid and `c_out = sum`, `1/√3` if valid and `c_out ≠ sum`, else `0`. -/
noncomputable def fullUnadderAmp (cOut sum cIn b a : Bool) : ℝ :=
  if fullUnadderRelation cOut sum cIn b a then
    if cOut = sum then 1 else (Real.sqrt 3)⁻¹
  else 0

/-- `fullUnadderAmp` is always non-negative. -/
theorem fullUnadderAmp_nonneg (cOut sum cIn b a : Bool) :
    0 ≤ fullUnadderAmp cOut sum cIn b a := by
  unfold fullUnadderAmp
  split_ifs <;> positivity

/-- `fullUnadderAmp` is strictly positive iff `fullUnadderRelation` holds. -/
theorem fullUnadderAmp_pos_iff (cOut sum cIn b a : Bool) :
    0 < fullUnadderAmp cOut sum cIn b a ↔ fullUnadderRelation cOut sum cIn b a := by
  unfold fullUnadderAmp
  split_ifs with hrel heq
  · simp [hrel]
  · simp [hrel, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · simp [hrel]

/-- Squaring `fullUnadderAmp` yields the Table 1 probability `fullUnadderTableProb`. -/
theorem fullUnadderAmp_sq (cOut sum cIn b a : Bool) :
    (fullUnadderAmp cOut sum cIn b a) ^ 2 = fullUnadderTableProb cOut sum cIn b a := by
  unfold fullUnadderAmp fullUnadderTableProb
  split_ifs
  · norm_num
  · rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  · norm_num

/-- `fullUnadderAmp` vanishes whenever `fullUnadderRelation` fails. -/
theorem fullUnadderAmp_eq_zero_of_not {cOut sum cIn b a : Bool}
    (h : ¬fullUnadderRelation cOut sum cIn b a) :
    fullUnadderAmp cOut sum cIn b a = 0 := by
  unfold fullUnadderAmp
  exact ite_eq_right h

/-- Value of `fullUnadderAmp` when `fullUnadderRelation` holds. -/
theorem fullUnadderAmp_eq_of_rel {cOut sum cIn b a : Bool}
    (h : fullUnadderRelation cOut sum cIn b a) :
    fullUnadderAmp cOut sum cIn b a = if cOut = sum then 1 else (Real.sqrt 3)⁻¹ := by
  unfold fullUnadderAmp
  exact ite_eq_left h

/-! ### Section 3.2.1: The `R_y` Rotation Gate and Multi-Controlled Quantum Gates -/

/-- The single-qubit rotation matrix `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
around the `y`-axis of the Bloch sphere (`main.tex`, Section 3.2.1). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun y x ↦
    match y 0, x 0 with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => (-Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

/-- `ryMatrix θ` is unitary for every real angle `θ`. -/
theorem ryMatrix_mem_unitaryGroup (θ : ℝ) :
    ryMatrix θ ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext y x
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b ↦ f (fun _ ↦ b)) (fun z ↦ by
      congr 1; funext i; fin_cases i; rfl), Fintype.sum_bool, add_comm]
  have hsc : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h := Real.cos_sq_add_sin_sq (θ / 2)
    rw [sq, sq] at h
    exact_mod_cast h
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
    intro h; exact Bool.false_ne_true (congrFun h 0)
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hy, hx, Matrix.mul_apply, hsum, Matrix.one_apply]
  cases hby : y 0 <;> cases hbx : x 0 <;>
    simp only [ryMatrix, Matrix.conjTranspose_apply, star_neg, Complex.star_def,
      Complex.conj_ofReal, neg_mul, mul_neg, neg_neg, ↓reduceIte, hne, Ne.symm hne]
  · exact hsc
  · ring
  · ring
  · rw [add_comm]; exact hsc

/-- The single-qubit `R_y(θ)` quantum gate (`Cslib.Quantum.Gate 1`). -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨ryMatrix θ, ryMatrix_mem_unitaryGroup θ⟩

/-- Entry evaluation of `ryGate θ`. -/
theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = ryMatrix θ y x := by
  rfl

/-- The rotation angle `2 arccos(√(2/3))` used in the 5-qubit full-unadder circuit
(`main.tex:253`, Eq. 7). -/
noncomputable def unadderAngle : ℝ :=
  2 * Real.arccos (Real.sqrt (2 / 3))

/-- Exact matrix entries of `R_y(2 arccos √(2/3))` (`main.tex:252-258`, Eq. 7):
`[[√2 / √3, -1 / √3], [1 / √3, √2 / √3]]`. -/
theorem ryGate_unadderAngle_apply (y x : Fin 1 → Bool) :
    (ryGate unadderAngle : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)
      | false, true => ((-1 / Real.sqrt 3 : ℝ) : ℂ)
      | true, false => ((1 / Real.sqrt 3 : ℝ) : ℂ)
      | true, true => ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) := by
  have hhalf : unadderAngle / 2 = Real.arccos (Real.sqrt (2 / 3)) := by
    unfold unadderAngle
    ring
  have hle1 : Real.sqrt (2 / 3) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have hge : (-1 : ℝ) ≤ Real.sqrt (2 / 3) := by linarith [Real.sqrt_nonneg (2 / 3)]
  have hcos : Real.cos (unadderAngle / 2) = Real.sqrt 2 / Real.sqrt 3 := by
    rw [hhalf, Real.cos_arccos hge hle1, Real.sqrt_div (by norm_num)]
  have hsin : Real.sin (unadderAngle / 2) = 1 / Real.sqrt 3 := by
    rw [hhalf, Real.sin_arccos, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [h13, Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [ryGate_apply, ryMatrix]
  cases y 0 <;> cases x 0 <;> simp [hcos, hsin, neg_div]

/-- Matrix of a multi-controlled `m`-qubit gate `U` with `k` control qubits matching `pattern`
(filled control `true`, empty control `false`, `main.tex:250`). -/
noncomputable def multiCtrlMatrix {k m : ℕ} (pattern : Fin k → Bool) (U : Gate m) :
    Matrix (Fin (k + m) → Bool) (Fin (k + m) → Bool) ℂ :=
  fun y x ↦
    if BitString.fstBits y = BitString.fstBits x then
      if BitString.fstBits x = pattern then
        (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (BitString.sndBits y) (BitString.sndBits x)
      else if BitString.sndBits y = BitString.sndBits x then 1 else 0
    else 0

/-- `multiCtrlMatrix pattern U` is unitary whenever `U` is a quantum gate. -/
theorem multiCtrlMatrix_mem_unitaryGroup {k m : ℕ} (pattern : Fin k → Bool) (U : Gate m) :
    multiCtrlMatrix pattern U ∈ unitaryGroup (Fin (k + m) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU : (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
      (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have heq : ∑ z : Fin (k + m) → Bool,
      multiCtrlMatrix pattern U y z * (multiCtrlMatrix pattern U)ᴴ z x =
      ∑ p : BitString k × BitString m,
        multiCtrlMatrix pattern U y (Fin.append p.1 p.2) *
          star (multiCtrlMatrix pattern U x (Fin.append p.1 p.2)) := by
    rw [Fintype.sum_equiv (Fin.appendEquiv k m).symm _
      (fun p ↦ multiCtrlMatrix pattern U y (Fin.append p.1 p.2) *
        star (multiCtrlMatrix pattern U x (Fin.append p.1 p.2)))]
    intro z
    have hback : Fin.append ((Fin.appendEquiv k m).symm z).1 ((Fin.appendEquiv k m).symm z).2 =
        z := BitString.append_fstBits_sndBits z
    rw [hback, Matrix.conjTranspose_apply]
  rw [heq, Fintype.sum_prod_type]
  by_cases hctrl : BitString.fstBits y = BitString.fstBits x
  · rw [Finset.sum_eq_single (BitString.fstBits x)]
    · by_cases hpat : BitString.fstBits x = pattern
      · have hterm : ∀ t : BitString m,
            multiCtrlMatrix pattern U y (Fin.append (BitString.fstBits x) t) *
              star (multiCtrlMatrix pattern U x (Fin.append (BitString.fstBits x) t)) =
              (U : Matrix _ _ ℂ) (BitString.sndBits y) t *
                (U : Matrix _ _ ℂ)ᴴ t (BitString.sndBits x) := fun t ↦ by
          simp [multiCtrlMatrix, hctrl, hpat, Matrix.conjTranspose_apply]
        simp_rw [hterm]
        rw [← Matrix.mul_apply, hU, Matrix.one_apply]
        have hiff : BitString.sndBits y = BitString.sndBits x ↔ y = x := by
          constructor
          · intro hs
            rw [← BitString.append_fstBits_sndBits y, ← BitString.append_fstBits_sndBits x,
              hctrl, hs]
          · rintro rfl; rfl
        simp [hiff]
      · have hterm : ∀ t : BitString m,
            multiCtrlMatrix pattern U y (Fin.append (BitString.fstBits x) t) *
              star (multiCtrlMatrix pattern U x (Fin.append (BitString.fstBits x) t)) =
              if BitString.sndBits y = t ∧ BitString.sndBits x = t then 1 else 0 := fun t ↦ by
          simp only [multiCtrlMatrix, BitString.fstBits_append, BitString.sndBits_append, hctrl,
            ↓reduceIte, hpat]
          split_ifs <;> simp_all
        simp_rw [hterm]
        rw [Finset.sum_eq_single (BitString.sndBits x)]
        · have hiff : BitString.sndBits y = BitString.sndBits x ↔ y = x := by
            constructor
            · intro hs
              rw [← BitString.append_fstBits_sndBits y, ← BitString.append_fstBits_sndBits x,
                hctrl, hs]
            · rintro rfl; rfl
          simp [hiff]
        · intro t _ ht
          simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [multiCtrlMatrix, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hyx : y ≠ x := fun h ↦ hctrl (congrArg BitString.fstBits h)
    rw [ite_eq_right hyx]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hcy : BitString.fstBits y = c
    · have hcx : BitString.fstBits x ≠ c := fun h ↦ hctrl (hcy.trans h.symm)
      simp [multiCtrlMatrix, hcx]
    · simp [multiCtrlMatrix, hcy]

/-- Multi-controlled quantum gate on `k + m` qubits with control pattern `pattern` on the first
`k` wires and target gate `U` on the last `m` wires. -/
noncomputable def multiCtrlGate {k m : ℕ} (pattern : Fin k → Bool) (U : Gate m) :
    Gate (k + m) :=
  ⟨multiCtrlMatrix pattern U, multiCtrlMatrix_mem_unitaryGroup pattern U⟩

/-- Entry evaluation of `multiCtrlGate`. -/
theorem multiCtrlGate_apply {k m : ℕ} (pattern : Fin k → Bool) (U : Gate m)
    (y x : Fin (k + m) → Bool) :
    (multiCtrlGate pattern U : Matrix _ _ ℂ) y x = multiCtrlMatrix pattern U y x := by
  rfl

/-- Entry evaluation of `multiCtrlGate` when the input control bits match `pattern`. -/
theorem multiCtrlGate_apply_hit {k m : ℕ} (pattern : Fin k → Bool) (U : Gate m)
    (y x : Fin (k + m) → Bool) (hx : BitString.fstBits x = pattern) :
    (multiCtrlGate pattern U : Matrix _ _ ℂ) y x =
      if BitString.fstBits y = pattern then
        (U : Matrix _ _ ℂ) (BitString.sndBits y) (BitString.sndBits x)
      else 0 := by
  rw [multiCtrlGate_apply, multiCtrlMatrix]
  by_cases hy : BitString.fstBits y = pattern
  · rw [ite_eq_left (hy.trans hx.symm), ite_eq_left hx, ite_eq_left hy]
  · rw [ite_eq_right (fun h ↦ hy (h.trans hx)), ite_eq_right hy]

/-- Applying a placed multi-controlled gate to a basis state `|x⟩` when the control wires do NOT
match `pattern` leaves `|x⟩` unchanged. -/
theorem placedGate_eval_multiCtrlGate_ket_of_ne {n k m : ℕ}
    (pattern : Fin k → Bool) (U : Gate m) (wires : Fin (k + m) ↪ Fin n)
    (x : Fin n → Bool) (hpat : BitString.fstBits (x ∘ wires) ≠ pattern) :
    (PlacedGate.mk (k + m) (multiCtrlGate pattern U) wires).eval (ket x) = ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  by_cases hagree : ∀ j, (¬∃ i, wires i = j) → y j = x j
  · rw [ite_eq_left hagree, multiCtrlGate_apply, multiCtrlMatrix]
    by_cases hyx : y = x
    · subst hyx
      simp [hpat]
    · rw [ite_eq_right hyx]
      by_cases h1 : BitString.fstBits (y ∘ wires) = BitString.fstBits (x ∘ wires)
      · rw [ite_eq_left h1, ite_eq_right hpat]
        have hsne : BitString.sndBits (y ∘ wires) ≠ BitString.sndBits (x ∘ wires) := by
          intro hs
          apply hyx
          funext j
          by_cases hj : ∃ i, wires i = j
          · obtain ⟨i, rfl⟩ := hj
            have hw : y ∘ wires = x ∘ wires := by
              rw [← BitString.append_fstBits_sndBits (y ∘ wires),
                ← BitString.append_fstBits_sndBits (x ∘ wires), h1, hs]
            exact congrFun hw i
          · exact hagree j hj
        rw [ite_eq_right hsne]
      · rw [ite_eq_right h1]
  · rw [ite_eq_right hagree]
    have hyx : y ≠ x := by
      rintro rfl
      exact hagree (fun _ _ ↦ rfl)
    rw [ite_eq_right hyx]

/-- Applying a placed multi-controlled 1-qubit gate `U` to `|x⟩` when the control wires match
`pattern` updates only the target wire `wires (Fin.last k)` according to column `x (target)` of
`U`. -/
theorem placedGate_eval_multiCtrlGate_one_ket_hit {n k : ℕ}
    (pattern : Fin k → Bool) (U : Gate 1) (wires : Fin (k + 1) ↪ Fin n)
    (x : Fin n → Bool) (hpat : BitString.fstBits (x ∘ wires) = pattern) :
    (PlacedGate.mk (k + 1) (multiCtrlGate pattern U) wires).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false)
        (fun _ ↦ x (wires (Fin.last k))) • ket (Function.update x (wires (Fin.last k)) false) +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true)
        (fun _ ↦ x (wires (Fin.last k))) • ket (Function.update x (wires (Fin.last k)) true) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  let t : Fin n := wires (Fin.last k)
  have hagree_iff :
      ((∀ j, (¬∃ i, wires i = j) → y j = x j) ∧
        BitString.fstBits (y ∘ wires) = BitString.fstBits (x ∘ wires)) ↔
      (∀ j, j ≠ t → y j = x j) := by
    constructor
    · rintro ⟨hoff, hfst⟩ j hjt
      by_cases hj : ∃ i, wires i = j
      · obtain ⟨i, rfl⟩ := hj
        have hilt : i.val < k := by
          have hne : i ≠ Fin.last k := fun heq ↦ hjt (congrArg wires heq)
          have hlt := i.isLt
          have : i.val ≠ k := fun hv ↦ hne (Fin.ext hv)
          omega
        have hi : Fin.castAdd 1 ⟨i.val, hilt⟩ = i := Fin.ext rfl
        have h := congrFun hfst ⟨i.val, hilt⟩
        rw [BitString.fstBits_apply, BitString.fstBits_apply, Function.comp_apply,
          Function.comp_apply, hi] at h
        exact h
      · exact hoff j hj
    · intro hall
      refine ⟨fun j hj ↦ hall j fun hjt ↦ hj ⟨Fin.last k, hjt.symm⟩, ?_⟩
      funext i
      simp only [BitString.fstBits_apply, Function.comp_apply]
      apply hall
      intro heq
      have hfin := wires.injective heq
      have hval := congrArg Fin.val hfin
      simp only [Fin.val_castAdd, Fin.val_last] at hval
      omega
  have hupd_iff : ∀ b : Bool, y = Function.update x t b ↔ (∀ j, j ≠ t → y j = x j) ∧ y t = b :=
    fun b ↦ by
      constructor
      · rintro rfl
        exact ⟨fun j hj ↦ Function.update_of_ne hj b x, Function.update_self t b x⟩
      · rintro ⟨hoff, ht⟩
        funext j
        by_cases hj : j = t
        · subst hj; simp [ht]
        · simp [hj, hoff j hj]
  by_cases hoff : ∀ j, j ≠ t → y j = x j
  · obtain ⟨h1, h2⟩ := hagree_iff.mpr hoff
    rw [ite_eq_left h1, multiCtrlGate_apply, multiCtrlMatrix, ite_eq_left h2, ite_eq_left hpat]
    have hsnd_y : BitString.sndBits (y ∘ wires) = fun _ : Fin 1 ↦ y t := by
      funext i; fin_cases i; rfl
    have hsnd_x : BitString.sndBits (x ∘ wires) = fun _ : Fin 1 ↦ x t := by
      funext i; fin_cases i; rfl
    rw [hsnd_y, hsnd_x]
    cases hyt : y t
    · rw [ite_eq_left ((hupd_iff false).mpr ⟨hoff, hyt⟩),
        ite_eq_right (fun h ↦ Bool.false_ne_true (hyt.symm.trans ((hupd_iff true).mp h).2)),
        add_zero]
    · rw [ite_eq_right (fun h ↦ Bool.false_ne_true.symm (hyt.symm.trans ((hupd_iff false).mp h).2)),
        ite_eq_left ((hupd_iff true).mpr ⟨hoff, hyt⟩), zero_add]
  · have hf : y ≠ Function.update x t false := fun h ↦ hoff ((hupd_iff false).mp h).1
    have ht : y ≠ Function.update x t true := fun h ↦ hoff ((hupd_iff true).mp h).1
    rw [ite_eq_right hf, ite_eq_right ht, add_zero]
    by_cases h1 : ∀ j, (¬∃ i, wires i = j) → y j = x j
    · rw [ite_eq_left h1, multiCtrlGate_apply, multiCtrlMatrix]
      have h2 : BitString.fstBits (y ∘ wires) ≠ BitString.fstBits (x ∘ wires) := fun heq ↦
        hoff (hagree_iff.mp ⟨h1, heq⟩)
      rw [ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- Specialization of `placedGate_eval_multiCtrlGate_one_ket_hit` to `Gate.not` (multi-controlled
`X` gate): when the control wires match `pattern`, flips the target wire `wires (Fin.last k)`. -/
theorem placedGate_eval_multiCtrlNot_ket_hit {n k : ℕ}
    (pattern : Fin k → Bool) (wires : Fin (k + 1) ↪ Fin n)
    (x : Fin n → Bool) (hpat : BitString.fstBits (x ∘ wires) = pattern) :
    (PlacedGate.mk (k + 1) (multiCtrlGate pattern Gate.not) wires).eval (ket x) =
      ket (Function.update x (wires (Fin.last k)) (!x (wires (Fin.last k)))) := by
  rw [placedGate_eval_multiCtrlGate_one_ket_hit pattern Gate.not wires x hpat]
  cases h : x (wires (Fin.last k)) <;>
    simp [Gate.not_apply, funext_iff]

/-! ### Section 3.2.1: 5-Qubit Full-Unadder Quantum Circuit -/

private def emb3of5 (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin (2 + 1) ↪ Fin 5 :=
  ⟨![a, b, c], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def emb4of5 (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fin (3 + 1) ↪ Fin 5 :=
  ⟨![a, b, c, d], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def emb5of5 : Fin (4 + 1) ↪ Fin 5 :=
  Function.Embedding.refl (Fin 5)

/-- Section of the 5-qubit full-unadder circuit preparing the uniform W-state on qubits `(2, 3, 4)`
when `(q₀, q₁) = (cOut, sum)` using only controlled `R_y(2 arccos √(2/3))`, `H`, and `X` gates
(`main.tex:235-261`). -/
private noncomputable def fullUnadderWSection (cOut sum : Bool) : Circuit 5 :=
  [ PlacedGate.mk 3 (multiCtrlGate ![cOut, sum] (ryGate unadderAngle))
      (emb3of5 0 1 2 (by decide) (by decide) (by decide)),
    PlacedGate.mk 4 (multiCtrlGate ![cOut, sum, false] Gate.hadamard)
      (emb4of5 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    PlacedGate.mk 5 (multiCtrlGate ![cOut, sum, false, false] Gate.not) emb5of5 ]

/-- Section flipping all three output qubits `(2, 3, 4)` controlled on `(q₀, q₁) = (cOut, sum)`. -/
private noncomputable def fullUnadderFlipSection (cOut sum : Bool) : Circuit 5 :=
  [ PlacedGate.mk 3 (multiCtrlGate ![cOut, sum] Gate.not)
      (emb3of5 0 1 2 (by decide) (by decide) (by decide)),
    PlacedGate.mk 3 (multiCtrlGate ![cOut, sum] Gate.not)
      (emb3of5 0 1 3 (by decide) (by decide) (by decide)),
    PlacedGate.mk 3 (multiCtrlGate ![cOut, sum] Gate.not)
      (emb3of5 0 1 4 (by decide) (by decide) (by decide)) ]

/-- The 5-qubit quantum circuit implementing the 1-bit full-unadder on `|c_out⟩|sum⟩|000⟩`
(`main.tex`, Section 3.2.1, Fig. `fig:Full-UnadderQCircuit`).
The action on `|00⟩` is implicit (identity), and the three sections act on `|01⟩`, `|10⟩`, and
`|11⟩` using only controlled `R_y(2 arccos √(2/3))`, `H`, and `X` gates. -/
noncomputable def fullUnadderCircuit5 : Circuit 5 :=
  fullUnadderWSection false true ++
  (fullUnadderWSection true false ++ fullUnadderFlipSection true false) ++
  fullUnadderFlipSection true true

private theorem eval_fullUnadderWSection_of_ne (cOut sum cOut' sum' : Bool)
    (hne : (cOut', sum') ≠ (cOut, sum)) (cIn b a : Bool) :
    (fullUnadderWSection cOut sum).eval (ket ![cOut', sum', cIn, b, a]) =
      ket ![cOut', sum', cIn, b, a] := by
  simp only [fullUnadderWSection, Circuit.eval_cons, Circuit.eval_nil]
  have h1 : BitString.fstBits (a := 2) (b := 1) (![cOut', sum', cIn, b, a] ∘
      emb3of5 0 1 2 (by decide) (by decide) (by decide)) ≠ ![cOut, sum] := by
    intro h
    apply hne
    have h0 : cOut' = cOut := congrFun h 0
    have h1 : sum' = sum := congrFun h 1
    exact Prod.ext h0 h1
  have h2 : BitString.fstBits (a := 3) (b := 1) (![cOut', sum', cIn, b, a] ∘
      emb4of5 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ≠
      ![cOut, sum, false] := by
    intro h
    apply hne
    have h0 : cOut' = cOut := congrFun h 0
    have h1 : sum' = sum := congrFun h 1
    exact Prod.ext h0 h1
  have h3 : BitString.fstBits (a := 4) (b := 1) (![cOut', sum', cIn, b, a] ∘ emb5of5) ≠
      ![cOut, sum, false, false] := by
    intro h
    apply hne
    have h0 : cOut' = cOut := congrFun h 0
    have h1 : sum' = sum := congrFun h 1
    exact Prod.ext h0 h1
  rw [placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ h1,
    placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ h2,
    placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ h3]

private theorem eval_fullUnadderFlipSection_of_ne (cOut sum cOut' sum' : Bool)
    (hne : (cOut', sum') ≠ (cOut, sum)) (cIn b a : Bool) :
    (fullUnadderFlipSection cOut sum).eval (ket ![cOut', sum', cIn, b, a]) =
      ket ![cOut', sum', cIn, b, a] := by
  simp only [fullUnadderFlipSection, Circuit.eval_cons, Circuit.eval_nil]
  have hmk : ∀ (t : Fin 5) (h0t : (0 : Fin 5) ≠ t) (h1t : (1 : Fin 5) ≠ t),
      BitString.fstBits (a := 2) (b := 1) (![cOut', sum', cIn, b, a] ∘
        emb3of5 0 1 t (by decide) h0t h1t) ≠ ![cOut, sum] := fun t h0t h1t h ↦ by
    apply hne
    have h0 : cOut' = cOut := congrFun h 0
    have h1 : sum' = sum := congrFun h 1
    exact Prod.ext h0 h1
  rw [placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ (hmk 2 (by decide) (by decide)),
    placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ (hmk 3 (by decide) (by decide)),
    placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ (hmk 4 (by decide) (by decide))]

private theorem eval_fullUnadderFlipSection_hit (cOut sum cIn b a : Bool) :
    (fullUnadderFlipSection cOut sum).eval (ket ![cOut, sum, cIn, b, a]) =
      ket ![cOut, sum, !cIn, !b, !a] := by
  simp only [fullUnadderFlipSection, Circuit.eval_cons, Circuit.eval_nil]
  have hpat2 : BitString.fstBits (a := 2) (b := 1) (![cOut, sum, cIn, b, a] ∘
      emb3of5 0 1 2 (by decide) (by decide) (by decide)) = ![cOut, sum] := by
    funext i; fin_cases i <;> rfl
  have hupd2 : Function.update (![cOut, sum, cIn, b, a] : Fin 5 → Bool) 2 (!cIn) =
      ![cOut, sum, !cIn, b, a] := by
    funext i; fin_cases i <;> rfl
  have hpat3 : BitString.fstBits (a := 2) (b := 1) (![cOut, sum, !cIn, b, a] ∘
      emb3of5 0 1 3 (by decide) (by decide) (by decide)) = ![cOut, sum] := by
    funext i; fin_cases i <;> rfl
  have hupd3 : Function.update (![cOut, sum, !cIn, b, a] : Fin 5 → Bool) 3 (!b) =
      ![cOut, sum, !cIn, !b, a] := by
    funext i; fin_cases i <;> rfl
  have hpat4 : BitString.fstBits (a := 2) (b := 1) (![cOut, sum, !cIn, !b, a] ∘
      emb3of5 0 1 4 (by decide) (by decide) (by decide)) = ![cOut, sum] := by
    funext i; fin_cases i <;> rfl
  have hupd4 : Function.update (![cOut, sum, !cIn, !b, a] : Fin 5 → Bool) 4 (!a) =
      ![cOut, sum, !cIn, !b, !a] := by
    funext i; fin_cases i <;> rfl
  rw [placedGate_eval_multiCtrlNot_ket_hit _ _ _ hpat2]
  change (PlacedGate.mk 3 _ _).eval ((PlacedGate.mk 3 _ _).eval
    (ket (Function.update ![cOut, sum, cIn, b, a] 2 (!cIn)))) = _
  rw [hupd2, placedGate_eval_multiCtrlNot_ket_hit _ _ _ hpat3]
  change (PlacedGate.mk 3 _ _).eval
    (ket (Function.update ![cOut, sum, !cIn, b, a] 3 (!b))) = _
  rw [hupd3, placedGate_eval_multiCtrlNot_ket_hit _ _ _ hpat4]
  change ket (Function.update ![cOut, sum, !cIn, !b, a] 4 (!a)) = _
  rw [hupd4]

private theorem eval_fullUnadderWSection_hit (cOut sum : Bool) :
    (fullUnadderWSection cOut sum).eval (ket ![cOut, sum, false, false, false]) =
      ((Real.sqrt 3)⁻¹ : ℂ) • ket ![cOut, sum, false, false, true] +
      ((Real.sqrt 3)⁻¹ : ℂ) • ket ![cOut, sum, false, true, false] +
      ((Real.sqrt 3)⁻¹ : ℂ) • ket ![cOut, sum, true, false, false] := by
  simp only [fullUnadderWSection, Circuit.eval_cons, Circuit.eval_nil]
  have hpat1 : BitString.fstBits (a := 2) (b := 1) (![cOut, sum, false, false, false] ∘
      emb3of5 0 1 2 (by decide) (by decide) (by decide)) = ![cOut, sum] := by
    funext i; fin_cases i <;> rfl
  have hstep1 :
      (PlacedGate.mk 3 (multiCtrlGate ![cOut, sum] (ryGate unadderAngle))
        (emb3of5 0 1 2 (by decide) (by decide) (by decide))).eval
        (ket ![cOut, sum, false, false, false]) =
      ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) • ket ![cOut, sum, false, false, false] +
      ((1 / Real.sqrt 3 : ℝ) : ℂ) • ket ![cOut, sum, true, false, false] := by
    rw [placedGate_eval_multiCtrlGate_one_ket_hit _ _ _ _ hpat1]
    have h0 : Function.update (![cOut, sum, false, false, false] : Fin 5 → Bool) 2 false =
        ![cOut, sum, false, false, false] := by funext i; fin_cases i <;> rfl
    have h1 : Function.update (![cOut, sum, false, false, false] : Fin 5 → Bool) 2 true =
        ![cOut, sum, true, false, false] := by funext i; fin_cases i <;> rfl
    change (ryGate unadderAngle : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false)
        (fun _ ↦ false) • ket (Function.update ![cOut, sum, false, false, false] 2 false) +
      (ryGate unadderAngle : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true)
        (fun _ ↦ false) • ket (Function.update ![cOut, sum, false, false, false] 2 true) = _
    rw [h0, h1, ryGate_unadderAngle_apply, ryGate_unadderAngle_apply]
  have hpat2 : BitString.fstBits (a := 3) (b := 1) (![cOut, sum, false, false, false] ∘
      emb4of5 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) =
      ![cOut, sum, false] := by
    funext i; fin_cases i <;> rfl
  have hstep2a :
      (PlacedGate.mk 4 (multiCtrlGate ![cOut, sum, false] Gate.hadamard)
        (emb4of5 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide))).eval (ket ![cOut, sum, false, false, false]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket ![cOut, sum, false, false, false] +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket ![cOut, sum, false, true, false] := by
    rw [placedGate_eval_multiCtrlGate_one_ket_hit _ _ _ _ hpat2]
    have h0 : Function.update (![cOut, sum, false, false, false] : Fin 5 → Bool) 3 false =
        ![cOut, sum, false, false, false] := by funext i; fin_cases i <;> rfl
    have h1 : Function.update (![cOut, sum, false, false, false] : Fin 5 → Bool) 3 true =
        ![cOut, sum, false, true, false] := by funext i; fin_cases i <;> rfl
    change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false)
        (fun _ ↦ false) • ket (Function.update ![cOut, sum, false, false, false] 3 false) +
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true)
        (fun _ ↦ false) • ket (Function.update ![cOut, sum, false, false, false] 3 true) = _
    rw [h0, h1, Gate.hadamard_apply, Gate.hadamard_apply]
    simp
  have hstep2b :
      (PlacedGate.mk 4 (multiCtrlGate ![cOut, sum, false] Gate.hadamard)
        (emb4of5 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide))).eval (ket ![cOut, sum, true, false, false]) =
      ket ![cOut, sum, true, false, false] := by
    refine placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ fun h ↦ ?_
    have h2 : true = false := congrFun h 2
    exact Bool.false_ne_true h2.symm
  have hpat3 : BitString.fstBits (a := 4) (b := 1)
      (![cOut, sum, false, false, false] ∘ emb5of5) = ![cOut, sum, false, false] := by
    funext i; fin_cases i <;> rfl
  have hstep3a :
      (PlacedGate.mk 5 (multiCtrlGate ![cOut, sum, false, false] Gate.not) emb5of5).eval
        (ket ![cOut, sum, false, false, false]) = ket ![cOut, sum, false, false, true] := by
    rw [placedGate_eval_multiCtrlNot_ket_hit _ _ _ hpat3]
    congr 1; funext i; fin_cases i <;> rfl
  have hstep3b :
      (PlacedGate.mk 5 (multiCtrlGate ![cOut, sum, false, false] Gate.not) emb5of5).eval
        (ket ![cOut, sum, false, true, false]) = ket ![cOut, sum, false, true, false] := by
    refine placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ fun h ↦ ?_
    have h3 := congrFun h 3
    simp [BitString.fstBits_apply, emb5of5] at h3
  have hstep3c :
      (PlacedGate.mk 5 (multiCtrlGate ![cOut, sum, false, false] Gate.not) emb5of5).eval
        (ket ![cOut, sum, true, false, false]) = ket ![cOut, sum, true, false, false] := by
    refine placedGate_eval_multiCtrlGate_ket_of_ne _ _ _ _ fun h ↦ ?_
    have h2 := congrFun h 2
    simp [BitString.fstBits_apply, emb5of5] at h2
  have hmul : ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt 3)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hEq : Real.sqrt 2 / Real.sqrt 3 * (Real.sqrt 2)⁻¹ = (Real.sqrt 3)⁻¹ := by
      field_simp [h2]
    exact_mod_cast hEq
  have hone : ((1 / Real.sqrt 3 : ℝ) : ℂ) = ((Real.sqrt 3)⁻¹ : ℂ) := by
    simp [one_div]
  rw [hstep1, map_add, map_smul, map_smul, hstep2a, hstep2b, smul_add, smul_smul, smul_smul,
    hmul, hone, map_add, map_add, map_smul, map_smul, map_smul, hstep3a, hstep3b, hstep3c]

/-- Exact output state amplitude of `fullUnadderCircuit5` started on `|c_out⟩|sum⟩|000⟩`
(`main.tex`, Section 3.2.1). -/
theorem fullUnadderCircuit5_run_apply (cOut sum cOut' sum' cIn b a : Bool) :
    (fullUnadderCircuit5.run ![cOut, sum, false, false, false]).ofLp
      ![cOut', sum', cIn, b, a] =
    if cOut' = cOut ∧ sum' = sum then (fullUnadderAmp cOut sum cIn b a : ℂ) else 0 := by
  have hrun : fullUnadderCircuit5.run ![cOut, sum, false, false, false] =
      (fullUnadderFlipSection true true).eval
        ((fullUnadderFlipSection true false).eval
          ((fullUnadderWSection true false).eval
            ((fullUnadderWSection false true).eval (ket ![cOut, sum, false, false, false])))) := by
    simp only [Circuit.run, fullUnadderCircuit5, Circuit.eval_append]
  rw [hrun]
  cases cOut <;> cases sum
  · rw [eval_fullUnadderWSection_of_ne false true false false (by decide),
      eval_fullUnadderWSection_of_ne true false false false (by decide),
      eval_fullUnadderFlipSection_of_ne true false false false (by decide),
      eval_fullUnadderFlipSection_of_ne true true false false (by decide), ket_apply]
    cases cOut' <;> cases sum' <;> cases cIn <;> cases b <;> cases a <;>
      simp [fullUnadderAmp, fullUnadderRelation, funext_iff, Fin.forall_fin_succ]
  · rw [eval_fullUnadderWSection_hit false true]
    simp only [map_add, map_smul]
    rw [eval_fullUnadderWSection_of_ne true false false true (by decide),
      eval_fullUnadderWSection_of_ne true false false true (by decide),
      eval_fullUnadderWSection_of_ne true false false true (by decide),
      eval_fullUnadderFlipSection_of_ne true false false true (by decide),
      eval_fullUnadderFlipSection_of_ne true false false true (by decide),
      eval_fullUnadderFlipSection_of_ne true false false true (by decide),
      eval_fullUnadderFlipSection_of_ne true true false true (by decide),
      eval_fullUnadderFlipSection_of_ne true true false true (by decide),
      eval_fullUnadderFlipSection_of_ne true true false true (by decide)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    cases cOut' <;> cases sum' <;> cases cIn <;> cases b <;> cases a <;>
      simp [fullUnadderAmp, fullUnadderRelation, funext_iff, Fin.forall_fin_succ]
  · rw [eval_fullUnadderWSection_of_ne false true true false (by decide),
      eval_fullUnadderWSection_hit true false]
    simp only [map_add, map_smul]
    rw [eval_fullUnadderFlipSection_hit true false,
      eval_fullUnadderFlipSection_hit true false,
      eval_fullUnadderFlipSection_hit true false]
    simp only [Bool.not_false, Bool.not_true]
    rw [eval_fullUnadderFlipSection_of_ne true true true false (by decide),
      eval_fullUnadderFlipSection_of_ne true true true false (by decide),
      eval_fullUnadderFlipSection_of_ne true true true false (by decide)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    cases cOut' <;> cases sum' <;> cases cIn <;> cases b <;> cases a <;>
      simp [fullUnadderAmp, fullUnadderRelation, funext_iff, Fin.forall_fin_succ]
  · rw [eval_fullUnadderWSection_of_ne false true true true (by decide),
      eval_fullUnadderWSection_of_ne true false true true (by decide),
      eval_fullUnadderFlipSection_of_ne true false true true (by decide),
      eval_fullUnadderFlipSection_hit true true]
    simp only [Bool.not_false, ket_apply]
    cases cOut' <;> cases sum' <;> cases cIn <;> cases b <;> cases a <;>
      simp [fullUnadderAmp, fullUnadderRelation, funext_iff, Fin.forall_fin_succ]

/-- The 5-qubit full-unadder circuit reproduces Table 1 (`main.tex:209-232`) with exact
probabilities (`1` or `1/3` on valid outputs, `0` elsewhere) while preserving `(c_out, sum)`. -/
theorem fullUnadderCircuit5_measureProb (cOut sum cOut' sum' cIn b a : Bool) :
    ‖(fullUnadderCircuit5.run ![cOut, sum, false, false, false]).ofLp
      ![cOut', sum', cIn, b, a]‖ ^ 2 =
    if cOut' = cOut ∧ sum' = sum then fullUnadderTableProb cOut sum cIn b a else 0 := by
  rw [fullUnadderCircuit5_run_apply]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (fullUnadderAmp_nonneg ..), fullUnadderAmp_sq]
  · simp

/-! ### Section 3.2.2: Optimised 3-Qubit Unitary Gate for Full-Unadders -/

private noncomputable def optFullUnadderEntry (r c : Fin 8) : ℝ :=
  match r.val with
  | 0 => if c.val = 0 then 1 else 0
  | 1 => if c.val = 1 then 1 / Real.sqrt 2 else if c.val = 2 then 1 / Real.sqrt 3
         else if c.val = 3 then -1 / Real.sqrt 6 else 0
  | 2 => if c.val = 1 then -1 / Real.sqrt 2 else if c.val = 2 then 1 / Real.sqrt 3
         else if c.val = 3 then -1 / Real.sqrt 6 else 0
  | 3 => if c.val = 4 then 1 / Real.sqrt 3 else if c.val = 5 then 1 / Real.sqrt 2
         else if c.val = 7 then -1 / Real.sqrt 6 else 0
  | 4 => if c.val = 2 then 1 / Real.sqrt 3 else if c.val = 3 then 2 / Real.sqrt 6 else 0
  | 5 => if c.val = 4 then 1 / Real.sqrt 3 else if c.val = 5 then -1 / Real.sqrt 2
         else if c.val = 7 then -1 / Real.sqrt 6 else 0
  | 6 => if c.val = 4 then 1 / Real.sqrt 3 else if c.val = 7 then 2 / Real.sqrt 6 else 0
  | 7 => if c.val = 6 then 1 else 0
  | _ => 0

private noncomputable def optFullUnadderMatrix8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of optFullUnadderEntry

private theorem optFullUnadderMatrix8_mul_transpose :
    optFullUnadderMatrix8 * optFullUnadderMatrix8ᵀ = 1 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have h6 : (1 / Real.sqrt 6) * (1 / Real.sqrt 6) = 1 / 6 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hn2 : (-1 / Real.sqrt 2) * (-1 / Real.sqrt 2) = 1 / 2 := by
    rw [neg_div, neg_mul_neg, one_div, h2]
  have h2n : (Real.sqrt 2)⁻¹ * (-1 / Real.sqrt 2) = -(1 / 2) := by
    rw [neg_div, mul_neg, one_div, h2]
  have hn2p : (-1 / Real.sqrt 2) * (Real.sqrt 2)⁻¹ = -(1 / 2) := by
    rw [mul_comm, h2n]
  have hn6 : (-1 / Real.sqrt 6) * (-1 / Real.sqrt 6) = 1 / 6 := by
    rw [neg_div, neg_mul_neg, h6]
  have h62 : (2 / Real.sqrt 6) * (2 / Real.sqrt 6) = 2 / 3 := by
    calc (2 / Real.sqrt 6) * (2 / Real.sqrt 6) = 4 * ((1 / Real.sqrt 6) * (1 / Real.sqrt 6)) := by
          ring
      _ = 4 * (1 / 6) := by rw [h6]
      _ = 2 / 3 := by norm_num
  have h6c : (-1 / Real.sqrt 6) * (2 / Real.sqrt 6) = -(1 / 3) := by
    calc (-1 / Real.sqrt 6) * (2 / Real.sqrt 6) = -2 * ((1 / Real.sqrt 6) * (1 / Real.sqrt 6)) := by
          ring
      _ = -2 * (1 / 6) := by rw [h6]
      _ = -(1 / 3) := by norm_num
  have h6c' : (2 / Real.sqrt 6) * (-1 / Real.sqrt 6) = -(1 / 3) := by
    rw [mul_comm, h6c]
  have hv : ∀ (r c : Fin 8),
      (optFullUnadderMatrix8 * optFullUnadderMatrix8ᵀ) r c =
      optFullUnadderEntry r 0 * optFullUnadderEntry c 0 +
      optFullUnadderEntry r 1 * optFullUnadderEntry c 1 +
      optFullUnadderEntry r 2 * optFullUnadderEntry c 2 +
      optFullUnadderEntry r 3 * optFullUnadderEntry c 3 +
      optFullUnadderEntry r 4 * optFullUnadderEntry c 4 +
      optFullUnadderEntry r 5 * optFullUnadderEntry c 5 +
      optFullUnadderEntry r 6 * optFullUnadderEntry c 6 +
      optFullUnadderEntry r 7 * optFullUnadderEntry c 7 := fun r c ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_eight]
    rfl
  ext r c
  rw [hv, Matrix.one_apply]
  have hsum124 : ∀ r c : Fin 8,
      optFullUnadderEntry r 0 = 0 → optFullUnadderEntry r 4 = 0 →
      optFullUnadderEntry r 5 = 0 → optFullUnadderEntry r 6 = 0 →
      optFullUnadderEntry r 7 = 0 →
      optFullUnadderEntry r 0 * optFullUnadderEntry c 0 +
      optFullUnadderEntry r 1 * optFullUnadderEntry c 1 +
      optFullUnadderEntry r 2 * optFullUnadderEntry c 2 +
      optFullUnadderEntry r 3 * optFullUnadderEntry c 3 +
      optFullUnadderEntry r 4 * optFullUnadderEntry c 4 +
      optFullUnadderEntry r 5 * optFullUnadderEntry c 5 +
      optFullUnadderEntry r 6 * optFullUnadderEntry c 6 +
      optFullUnadderEntry r 7 * optFullUnadderEntry c 7 =
      optFullUnadderEntry r 1 * optFullUnadderEntry c 1 +
      optFullUnadderEntry r 2 * optFullUnadderEntry c 2 +
      optFullUnadderEntry r 3 * optFullUnadderEntry c 3 := by
    intro r c h0 h4 h5 h6 h7
    rw [h0, h4, h5, h6, h7]
    ring
  have hsum356 : ∀ r c : Fin 8,
      optFullUnadderEntry r 0 = 0 → optFullUnadderEntry r 1 = 0 →
      optFullUnadderEntry r 2 = 0 → optFullUnadderEntry r 3 = 0 →
      optFullUnadderEntry r 6 = 0 →
      optFullUnadderEntry r 0 * optFullUnadderEntry c 0 +
      optFullUnadderEntry r 1 * optFullUnadderEntry c 1 +
      optFullUnadderEntry r 2 * optFullUnadderEntry c 2 +
      optFullUnadderEntry r 3 * optFullUnadderEntry c 3 +
      optFullUnadderEntry r 4 * optFullUnadderEntry c 4 +
      optFullUnadderEntry r 5 * optFullUnadderEntry c 5 +
      optFullUnadderEntry r 6 * optFullUnadderEntry c 6 +
      optFullUnadderEntry r 7 * optFullUnadderEntry c 7 =
      optFullUnadderEntry r 4 * optFullUnadderEntry c 4 +
      optFullUnadderEntry r 5 * optFullUnadderEntry c 5 +
      optFullUnadderEntry r 7 * optFullUnadderEntry c 7 := by
    intro r c h0 h1 h2 h3 h6
    rw [h0, h1, h2, h3, h6]
    ring
  fin_cases r
  · fin_cases c <;> simp [optFullUnadderEntry]
  · rw [hsum124 _ c (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry])]
    fin_cases c <;> simp [optFullUnadderEntry] <;> linarith [h2, h3, h2n, hn6, h6c]
  · rw [hsum124 _ c (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry])]
    fin_cases c <;> simp [optFullUnadderEntry] <;> linarith [hn2, h3, hn2p, hn6, h6c]
  · rw [hsum356 _ c (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry])]
    fin_cases c <;> simp [optFullUnadderEntry] <;> linarith [h2, h3, h2n, hn6, h6c]
  · rw [hsum124 _ c (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry])]
    fin_cases c <;> simp [optFullUnadderEntry] <;> linarith [h3, h62, h6c']
  · rw [hsum356 _ c (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry])]
    fin_cases c <;> simp [optFullUnadderEntry] <;> linarith [hn2, h3, hn2p, hn6, h6c]
  · rw [hsum356 _ c (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry]) (by simp [optFullUnadderEntry])
      (by simp [optFullUnadderEntry])]
    fin_cases c <;> simp [optFullUnadderEntry] <;> linarith [h3, h62, h6c']
  · fin_cases c <;> simp [optFullUnadderEntry]

private def msbEquiv3 : (Fin 3 → Bool) ≃ Fin 8 where
  toFun x := ⟨msbVal x, msbVal_lt x⟩
  invFun i := natToMsbBits 3 i.val
  left_inv x := natToMsbBits_msbVal x
  right_inv i := Fin.ext (msbVal_natToMsbBits_of_lt i.isLt)

/-- The explicit `8 × 8` matrix from Eq. `eq:OptFull-UnadderMatrix` (`main.tex:292-301`),
indexed in MSB-first 3-bit order `(c_in, b, a)` for rows and `(c_out, sum, anc)` for columns. -/
noncomputable def optFullUnadderMatrix :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  (optFullUnadderMatrix8.map Complex.ofReal).submatrix msbEquiv3 msbEquiv3

/-- The explicit `8 × 8` matrix in Eq. `eq:OptFull-UnadderMatrix` (`main.tex:292-301`) is
unitary (`U * Uᴴ = 1`). -/
theorem optFullUnadderMatrix_mem_unitaryGroup :
    optFullUnadderMatrix ∈ unitaryGroup (Fin 3 → Bool) ℂ := by
  refine Matrix.submatrix_equiv_mem_unitary.mpr ?_
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hreal := congrFun (congrFun optFullUnadderMatrix8_mul_transpose i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hreal
  have hcast :
      ∑ k : Fin 8, (optFullUnadderMatrix8.map Complex.ofReal) i k *
        (optFullUnadderMatrix8.map Complex.ofReal)ᴴ k j =
      ((∑ k : Fin 8, optFullUnadderMatrix8 i k * optFullUnadderMatrix8ᵀ k j : ℝ) : ℂ) := by
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hcast, hreal]
  split_ifs <;> simp

/-- The optimised 3-qubit full-unadder quantum gate `Un+_{opt}`
(`main.tex`, Section 3.2.2, Eq. `eq:OptFull-UnadderMatrix`). -/
noncomputable def optFullUnadderGate : Gate 3 :=
  ⟨optFullUnadderMatrix, optFullUnadderMatrix_mem_unitaryGroup⟩

/-- Entry evaluation of `optFullUnadderGate`. -/
theorem optFullUnadderGate_apply (y x : Fin 3 → Bool) :
    (optFullUnadderGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      optFullUnadderMatrix y x := by
  rfl

/-- Exact amplitude of `optFullUnadderGate` on input `|c_out, sum, 0⟩` and output `|c_in, b, a⟩`:
equals `fullUnadderAmp cOut sum cIn b a`. -/
theorem optFullUnadderGate_apply_ancZero (cOut sum cIn b a : Bool) :
    (optFullUnadderGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
      ![cIn, b, a] ![cOut, sum, false] =
    (fullUnadderAmp cOut sum cIn b a : ℂ) := by
  rw [optFullUnadderGate_apply]
  cases cOut <;> cases sum <;> cases cIn <;> cases b <;> cases a <;>
    simp [optFullUnadderMatrix, optFullUnadderMatrix8, optFullUnadderEntry, msbEquiv3,
      msbVal_three, fullUnadderAmp, fullUnadderRelation, one_div]

/-- Exact measurement probability of the optimised 3-qubit full-unadder gate on `|c_out, sum, 0⟩`
matches Table 1 (`main.tex:209-232`). -/
theorem optFullUnadderGate_measureProb (cOut sum cIn b a : Bool) :
    ‖((unitaryEquiv optFullUnadderGate) (ket ![cOut, sum, false])).ofLp ![cIn, b, a]‖ ^ 2 =
    fullUnadderTableProb cOut sum cIn b a := by
  have hval : ((unitaryEquiv optFullUnadderGate) (ket ![cOut, sum, false])).ofLp ![cIn, b, a] =
      (fullUnadderAmp cOut sum cIn b a : ℂ) := by
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact optFullUnadderGate_apply_ancZero cOut sum cIn b a
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (fullUnadderAmp_nonneg ..), fullUnadderAmp_sq]

/-- Exact equivalence between the 5-qubit full-unadder quantum circuit and the 3-qubit optimised
full-unadder gate (`main.tex`, Section 3.4.1): for every input `(c_out, sum)` and output
`(c_in, b, a)`, both yield the identical output measurement probability given by Table 1. -/
theorem fullUnadder5_equiv_optFullUnadder3 (cOut sum cIn b a : Bool) :
    ‖(fullUnadderCircuit5.run ![cOut, sum, false, false, false]).ofLp
      ![cOut, sum, cIn, b, a]‖ ^ 2 =
    ‖((unitaryEquiv optFullUnadderGate) (ket ![cOut, sum, false])).ofLp ![cIn, b, a]‖ ^ 2 := by
  rw [fullUnadderCircuit5_measureProb, ite_eq_left ⟨rfl, rfl⟩, optFullUnadderGate_measureProb]

end Papers.arxiv_2510_08027
