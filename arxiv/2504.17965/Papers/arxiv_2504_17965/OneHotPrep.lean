module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17965.StatePrep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Hot Uniform Superposition Preparation Circuit `V_i`

This module constructs and verifies the `i`-qubit one-hot uniform superposition preparation
circuit `V_i` (`oneHotPrepSchedule i`, `main.tex:692-693`, sketched by Barenco et al., 1997)
used in the one-hot-encoded quantum Fisher-Yates variants `A_oh, Ã_oh, B_oh, B̃_oh, C_oh` of
`arXiv:2504.17965`.

## Main definitions

* `Papers.arxiv_2504_17965.oneHotBits`: `i`-qubit one-hot basis bitstring `|e_j⟩`.
* `Papers.arxiv_2504_17965.oneHotPrepSchedule`: explicit `i`-qubit schedule `V_i` using
  `1 RY + (i - 1) CRY + (i - 1) CX` gates.

## Main results

* `Papers.arxiv_2504_17965.oneHotPrep_correct`: `V_i |0…0⟩ = (1 / √(i + 1)) (|0…0⟩ + ∑_j |e_j⟩)`.
* `Papers.arxiv_2504_17965.oneHotPrep_gateCount`,
  `Papers.arxiv_2504_17965.oneHotPrep_cycleCount`: exact `O(i)` gate and cycle counts.
-/

public section

namespace Papers.arxiv_2504_17965

open Cslib.Quantum Finset

/-- One-hot basis bitstring `|e_j⟩` of length `i` having a single `true` at position `j`. -/
@[expose] def oneHotBits {i : ℕ} (j : Fin i) : Fin i → Bool :=
  fun k ↦ decide (k = j)

/-- `oneHotBits j` is `true` at `j`. -/
@[simp]
theorem oneHotBits_self {i : ℕ} (j : Fin i) : oneHotBits j j = true := by
  simp [oneHotBits]

/-- `oneHotBits j` is `false` at `k ≠ j`. -/
theorem oneHotBits_ne {i : ℕ} {j k : Fin i} (h : k ≠ j) : oneHotBits j k = false := by
  simp [oneHotBits, h]

/-- `oneHotBits` is distinct from the all-`false` bitstring. -/
theorem oneHotBits_ne_zero {i : ℕ} (j : Fin i) : oneHotBits j ≠ fun _ ↦ false := by
  intro h
  have := congrFun h j
  simp [oneHotBits] at this

/-- `oneHotBits` is injective. -/
theorem oneHotBits_injective {i : ℕ} : Function.Injective (@oneHotBits i) := by
  intro a b h
  have := congrFun h a
  simpa [oneHotBits] using this

/-- Single ladder step `k` (`1 ≤ k < i`): `CRY(ryAngle 1 (i - k))` on `(k - 1, k)` followed by
`CX(k, k - 1)`. -/
private noncomputable def oneHotStep (i k : ℕ) (hk1 : 1 ≤ k) (hki : k < i) : CircuitSchedule i :=
  have hne1 : (⟨k - 1, by omega⟩ : Fin i) ≠ ⟨k, hki⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  .seq (.single (.cry (ryAngle 1 ((i - k : ℕ) : ℝ)) ⟨k - 1, by omega⟩ ⟨k, hki⟩ hne1))
    (.single (.cx ⟨k, hki⟩ ⟨k - 1, by omega⟩ hne1.symm))

/-- Explicit one-hot superposition preparation schedule `V_i` on `i` qubits (`main.tex:692-693`).
Prepares `(1 / √(i + 1)) (|0…0⟩ + ∑_{j=0}^{i-1} |e_j⟩)` using `1 RY + (i - 1) CRY + (i - 1) CX`. -/
noncomputable def oneHotPrepSchedule (i : ℕ) : CircuitSchedule i :=
  if hi : 1 ≤ i then
    .seq (.single (.ry (ryAngle 1 (i : ℝ)) ⟨0, by omega⟩))
      (CircuitSchedule.ofList
        ((List.finRange (i - 1)).map fun m ↦ oneHotStep i (m.val + 1) (by omega) (by omega)))
  else
    .empty

/-- `oneHotPrepSchedule i` is valid. -/
theorem oneHotPrepSchedule_isValid (i : ℕ) : (oneHotPrepSchedule i).IsValid := by
  unfold oneHotPrepSchedule
  split_ifs with hi
  · rw [CircuitSchedule.isValid_seq_iff]
    refine ⟨CircuitSchedule.isValid_single _, CircuitSchedule.isValid_ofList fun s hs ↦ ?_⟩
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hs
    rw [oneHotStep, CircuitSchedule.isValid_seq_iff]
    exact ⟨CircuitSchedule.isValid_single _, CircuitSchedule.isValid_single _⟩
  · exact CircuitSchedule.isValid_empty

/-- Exact gate count of `V_i`: `G(RY) + (i - 1) G(CRY) + (i - 1) G(CX)` (`main.tex:693`). -/
theorem oneHotPrep_gateCount (gc : GateCosts) {i : ℕ} (hi : 1 ≤ i) :
    (oneHotPrepSchedule i).gateCount gc = gc.ry + (i - 1) * gc.cry + (i - 1) * gc.cx := by
  simp only [oneHotPrepSchedule, dite_eq_left hi, CircuitSchedule.gateCount_seq,
    CircuitSchedule.gateCount_single, PrimitiveOp.cost_ry,
    CircuitSchedule.gateCount_ofList, List.map_map]
  have hconst :
      (List.finRange (i - 1)).map
        (CircuitSchedule.gateCount gc ∘ fun m : Fin (i - 1) ↦
          oneHotStep i (m.val + 1) (by omega) (by omega)) =
      List.replicate (i - 1) (gc.cry + gc.cx) := by
    refine List.ext_getElem (by simp) ?_
    intro j hj1 hj2
    simp [oneHotStep]
  rw [hconst, List.sum_replicate, smul_eq_mul]
  ring

/-- Exact cycle count of `V_i`: `C(RY) + (i - 1) C(CRY) + (i - 1) C(CX)` (`main.tex:693`). -/
theorem oneHotPrep_cycleCount (gc : GateCosts) {i : ℕ} (hi : 1 ≤ i) :
    (oneHotPrepSchedule i).cycleCount gc = gc.ry + (i - 1) * gc.cry + (i - 1) * gc.cx := by
  simp only [oneHotPrepSchedule, dite_eq_left hi, CircuitSchedule.cycleCount_seq,
    CircuitSchedule.cycleCount_single, PrimitiveOp.cost_ry,
    CircuitSchedule.cycleCount_ofList, List.map_map]
  have hconst :
      (List.finRange (i - 1)).map
        (CircuitSchedule.cycleCount gc ∘ fun m : Fin (i - 1) ↦
          oneHotStep i (m.val + 1) (by omega) (by omega)) =
      List.replicate (i - 1) (gc.cry + gc.cx) := by
    refine List.ext_getElem (by simp) ?_
    intro j hj1 hj2
    simp [oneHotStep]
  rw [hconst, List.sum_replicate, smul_eq_mul]
  ring

/-- Action of `oneHotStep i k` on `|0…0⟩`: identity. -/
private theorem eval_oneHotStep_zero {i k : ℕ} (hk1 : 1 ≤ k) (hki : k < i) :
    (oneHotStep i k hk1 hki).toCircuit.eval (ket (fun _ : Fin i ↦ false)) =
      ket (fun _ : Fin i ↦ false) := by
  simp only [oneHotStep, CircuitSchedule.toCircuit_seq, CircuitSchedule.toCircuit_single,
    Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    PrimitiveOp.toPlacedGate_cry, PrimitiveOp.toPlacedGate_cx]
  rw [eval_placedControlled_ket]
  simp only [Bool.false_eq_true, ↓reduceIte, eval_placedCnot_ket]
  congr 1
  funext j
  by_cases hj : j = ⟨k - 1, by omega⟩ <;> simp [hj]

/-- Action of `oneHotStep i k` on `|e_j⟩` for `j < k - 1`: identity. -/
private theorem eval_oneHotStep_lt {i k : ℕ} (hk1 : 1 ≤ k) (hki : k < i)
    {j : Fin i} (hj : j.val < k - 1) :
    (oneHotStep i k hk1 hki).toCircuit.eval (ket (oneHotBits j)) = ket (oneHotBits j) := by
  simp only [oneHotStep, CircuitSchedule.toCircuit_seq, CircuitSchedule.toCircuit_single,
    Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    PrimitiveOp.toPlacedGate_cry, PrimitiveOp.toPlacedGate_cx]
  have hne1 : (⟨k - 1, by omega⟩ : Fin i) ≠ j := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hne2 : (⟨k, hki⟩ : Fin i) ≠ j := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [eval_placedControlled_ket, oneHotBits_ne hne1]
  simp only [Bool.false_eq_true, ↓reduceIte, eval_placedCnot_ket, oneHotBits_ne hne2]
  congr 1
  funext u
  by_cases hu : u = ⟨k - 1, by omega⟩
  · subst hu; simp [oneHotBits_ne hne1]
  · simp [Function.update_of_ne hu]

/-- Action of `oneHotStep i k` on `|e_{k-1}⟩`: splits into `|e_{k-1}⟩` and `|e_k⟩`. -/
private theorem eval_oneHotStep_prev {i k : ℕ} (hk1 : 1 ≤ k) (hki : k < i) :
    (oneHotStep i k hk1 hki).toCircuit.eval (ket (oneHotBits ⟨k - 1, by omega⟩)) =
      ((Real.sqrt (1 / (1 + ((i - k : ℕ) : ℝ))) : ℝ) : ℂ) •
        ket (oneHotBits ⟨k - 1, by omega⟩) +
      ((Real.sqrt (((i - k : ℕ) : ℝ) / (1 + ((i - k : ℕ) : ℝ))) : ℝ) : ℂ) •
        ket (oneHotBits ⟨k, hki⟩) := by
  simp only [oneHotStep, CircuitSchedule.toCircuit_seq, CircuitSchedule.toCircuit_single,
    Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    PrimitiveOp.toPlacedGate_cry, PrimitiveOp.toPlacedGate_cx]
  have hne : (⟨k, hki⟩ : Fin i) ≠ ⟨k - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [eval_placedControlled_ket, oneHotBits_self, ite_eq_left rfl, oneHotBits_ne hne,
    ryGate_apply, ryGate_apply]
  have ha : (0 : ℝ) ≤ 1 := by norm_num
  have hb : (0 : ℝ) ≤ ((i - k : ℕ) : ℝ) := by positivity
  have hab : (0 : ℝ) < 1 + ((i - k : ℕ) : ℝ) := by positivity
  simp only [↓reduceIte, Bool.true_eq_false, cos_ryAngle_div_two hb hab,
    sin_ryAngle_div_two ha hab, map_add, map_smul, eval_placedCnot_ket]
  have hupd0 : Function.update (oneHotBits (⟨k - 1, by omega⟩ : Fin i)) ⟨k, hki⟩ false =
      oneHotBits ⟨k - 1, by omega⟩ := by
    funext u; by_cases hu : u = ⟨k, hki⟩ <;> simp [hu, oneHotBits_ne hne]
  rw [hupd0]
  congr 1
  · congr 2
    funext u
    by_cases hu : u = ⟨k - 1, by omega⟩
    · subst hu; simp [oneHotBits_ne hne]
    · simp [Function.update_of_ne hu]
  · congr 2
    funext u
    by_cases hu : u = ⟨k - 1, by omega⟩
    · subst hu
      simp only [Function.update_self, Function.update_of_ne hne.symm, oneHotBits_self,
        Bool.xor_self]
      exact (oneHotBits_ne hne.symm).symm
    · rw [Function.update_of_ne hu]
      by_cases hu2 : u = ⟨k, hki⟩
      · subst hu2; simp
      · rw [Function.update_of_ne hu2, oneHotBits_ne hu, oneHotBits_ne hu2]

/-- **Correctness of one-hot superposition circuit `V_i` (`main.tex:692-693`)**:
For every `i ≥ 1`, `(oneHotPrepSchedule i).toCircuit` maps `|0…0⟩` to the uniform superposition
`(1 / √(i + 1)) (|0…0⟩ + ∑_{j=0}^{i-1} |e_j⟩)`. -/
theorem oneHotPrep_correct {i : ℕ} (hi : 1 ≤ i) :
    (oneHotPrepSchedule i).toCircuit.eval (ket (fun _ ↦ false)) =
      (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        (ket (fun _ ↦ false) + ∑ j : Fin i, ket (oneHotBits j)) := by
  simp only [oneHotPrepSchedule, dite_eq_left hi, CircuitSchedule.toCircuit_seq,
    CircuitSchedule.toCircuit_single, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    PrimitiveOp.toPlacedGate_ry, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  rw [eval_placedRY_ket_false _ _ _ rfl]
  have ha0 : (0 : ℝ) ≤ 1 := by norm_num
  have hb0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hab0 : (0 : ℝ) < 1 + (i : ℝ) := by positivity
  rw [cos_ryAngle_div_two hb0 hab0, sin_ryAngle_div_two ha0 hab0]
  have hupd0 : Function.update (fun _ : Fin i ↦ false) ⟨0, by omega⟩ true =
      oneHotBits ⟨0, by omega⟩ := by
    funext u
    by_cases hu : u = ⟨0, by omega⟩
    · subst hu; simp
    · simp [Function.update_of_ne hu, oneHotBits_ne hu]
  rw [hupd0]
  have hprefix : ∀ (t : ℕ) (ht : t ≤ i - 1),
      Circuit.eval ((List.finRange t).flatMap fun m ↦
        (oneHotStep i (m.val + 1) (by omega) (by omega)).toCircuit)
          (((Real.sqrt (1 / (1 + (i : ℝ))) : ℝ) : ℂ) • ket (fun _ ↦ false) +
            ((Real.sqrt ((i : ℝ) / (1 + (i : ℝ))) : ℝ) : ℂ) • ket (oneHotBits ⟨0, by omega⟩)) =
        (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          (ket (fun _ ↦ false) + ∑ j : Fin t, ket (oneHotBits ⟨j.val, by have := j.isLt; omega⟩)) +
        ((Real.sqrt (((i - t : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
          ket (oneHotBits ⟨t, by omega⟩) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero, Nat.sub_zero]
      have h1i : (1 : ℝ) + (i : ℝ) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1i, one_div, Real.sqrt_inv]
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hcast :
          ((List.finRange t).map Fin.castSucc).flatMap (fun m : Fin (t + 1) ↦
            (oneHotStep i (m.val + 1) (by omega) (by omega)).toCircuit) =
          (List.finRange t).flatMap (fun m : Fin t ↦
            (oneHotStep i (m.val + 1) (by omega) (by omega)).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hcast, ih (by omega)]
      simp only [Fin.val_last, map_add, map_smul, map_sum]
      rw [eval_oneHotStep_zero (by omega) (by omega)]
      have hlt_terms :
          ∑ j : Fin t, (oneHotStep i (t + 1) (by omega) (by omega)).toCircuit.eval
            (ket (oneHotBits ⟨j.val, by omega⟩)) =
          ∑ j : Fin t, ket (oneHotBits ⟨j.val, by omega⟩) :=
        Finset.sum_congr rfl fun j _ ↦
          eval_oneHotStep_lt (by omega) (by omega) (by dsimp only; have := j.isLt; omega)
      have hfin_eq : (⟨t + 1 - 1, by omega⟩ : Fin i) = ⟨t, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel t 1)
      have hprev := eval_oneHotStep_prev (i := i) (k := t + 1) (by omega) (by omega)
      rw [hfin_eq] at hprev
      rw [hlt_terms, hprev]
      have h1_sub_nat : 1 + (i - (t + 1)) = i - t := by omega
      have hpos_it : (0 : ℝ) < ((i - t : ℕ) : ℝ) := by
        have : 0 < i - t := by omega
        exact_mod_cast this
      have hc1 :
          ((Real.sqrt (((i - t : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (1 / (1 + ((i - (t + 1) : ℕ) : ℝ))) : ℝ) : ℂ) =
          (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
        norm_cast
        rw [h1_sub_nat, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
        congr 1
        field_simp [ne_of_gt hpos_it]
      have hc2 :
          ((Real.sqrt (((i - t : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (((i - (t + 1) : ℕ) : ℝ) / (1 + ((i - (t + 1) : ℕ) : ℝ))) : ℝ) : ℂ) =
          ((Real.sqrt (((i - (t + 1) : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        norm_cast
        rw [h1_sub_nat, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [ne_of_gt hpos_it]
      simp only [smul_add, smul_smul, hc1, hc2, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last]
      abel
  have hfull := hprefix (i - 1) (le_refl _)
  rw [hfull]
  have hlast_sub : i - (i - 1) = 1 := by omega
  rw [hlast_sub, Nat.cast_one, one_div, Real.sqrt_inv, ← smul_add]
  congr 1
  rw [add_assoc]
  congr 1
  have hi_eq : i - 1 + 1 = i := by omega
  let e : Fin (i - 1 + 1) ≃ Fin i := finCongr hi_eq
  rw [← Fintype.sum_equiv e _ (fun j : Fin i ↦ ket (oneHotBits j)) (fun _ ↦ rfl),
    Fin.sum_univ_castSucc]
  rfl

end Papers.arxiv_2504_17965
