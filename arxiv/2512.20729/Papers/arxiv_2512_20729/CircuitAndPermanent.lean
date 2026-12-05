module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren J. Edwards, "Shifted Partial
   Derivative Polynomial Rank and Codimension", arXiv:2512.20729,
   https://arxiv.org/abs/2512.20729. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2512_20729.Foundational

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Arithmetic Circuit SPDP Upper Bound and Permanent Lower Bound

This module formalizes Sections 8.1 and 9 of Darren J. Edwards, *Shifted Partial Derivative
Polynomial Rank and Codimension* (`arXiv:2512.20729`):

* **Section 8.1 (Circuit upper bound)**: Using the canonical `Cslib.Circuits.Circuit` arithmetic
  circuit model (`Cslib.Circuits.arithSignature` and `Circuit.polynomial`), we build the
  gate-to-gate formal sensitivity algebra of any straight-line arithmetic program of size `s` and
  prove unconditionally over any field `K` (in any characteristic and without degree restrictions):
  - `stdSPDPRank_circuit_le` & `spdpRank_circuit_le` (`lem:circuit-ub`):
    `Γ_{κ,ℓ}(c.polynomial 0) ≤ (c.size + 1) ^ (6 * κ) * (n + ℓ).choose ℓ`, and for `2 ≤ s` with
    `c.size ≤ s`, `Γ_{κ,ℓ}(c.polynomial 0) ≤ s ^ (12 * κ) * (n + ℓ).choose ℓ`.
  - `circuit_log_params` (`cor:circuit-log-params`): for `κ, ℓ = O(log n)` and `s = poly(n)`,
    `Γ_{κ,ℓ}(f) ≤ n ^ (A * log n)`.
  - `circuit_const_params` (`cor:circuit-const-params`): for fixed `κ, ℓ = O(1)` and
    `s = poly(n)`, `Γ_{κ,ℓ}(f) ≤ n ^ A` (for `n ≥ 2`).
* **Section 9 (Permanent lower bound)**:
  - `perm_high_order_der_rank_general` & `perm_high_order_der_rank`
    (`lem:perm-high-order-der-rank`):
    for every field `F`, `n : ℕ`, and `κ ≤ n`, `n.choose κ ≤ Γ_{κ,0}(Perm_n)` (and in particular
    at `κ = n / 2`, `n.choose (n / 2) ≤ Γ_{n/2, 0}(Perm_n)`), together with the corresponding
    statement on `Cslib.Circuits.Arithmetic.genericMatrix F n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_20729

open MvPolynomial Cslib.Circuits

/-! ### Section 8.1: Formal sensitivity algebra and arithmetic circuit upper bound -/

/-- Formal polynomial interpretation of the arithmetic signature inside `MvPolynomial (Fin n) K`. -/
private noncomputable abbrev polyInterp (K : Type*) [CommSemiring K] (n : ℕ) :
    Interpretation (arithSignature K) (MvPolynomial (Fin n) K) :=
  arithInterpretationWith K MvPolynomial.C

section CircuitUpperBound

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- Formal polynomial computed at wire `w` of an arithmetic program `p`. -/
private noncomputable def wirePoly {g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) : MvPolynomial (Fin n) K :=
  p.trace (polyInterp K n) X w

/-- Formal polynomial computed at internal gate `v` of an arithmetic program `p`. -/
private noncomputable def gatePoly {g : ℕ} (p : Program (arithSignature K) n g)
    (v : Fin g) : MvPolynomial (Fin n) K :=
  p.eval (polyInterp K n) X v

private lemma wirePoly_input {g : ℕ} (p : Program (arithSignature K) n g) (i : Fin n) :
    wirePoly p (.input i) = X i := rfl

private lemma wirePoly_gate {g : ℕ} (p : Program (arithSignature K) n g) (v : Fin g) :
    wirePoly p (.gate v) = gatePoly p v := rfl

private lemma wirePoly_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Wire n g) :
    wirePoly (p.gate line) w.castSucc = wirePoly p w :=
  p.trace_gate_castSucc line (polyInterp K n) X w

private lemma castSucc_apply_eq {g : ℕ} (w : Wire n g) :
    Wire.Renaming.castSucc.apply w = w.castSucc := rfl

/-- Gate-to-gate formal sensitivity `∂(gatePoly w) / ∂(gatePoly u)` defined inductively along the
straight-line program. -/
private noncomputable def gateSens :
    {g : ℕ} → Program (arithSignature K) n g → Fin g → Fin g → MvPolynomial (Fin n) K
  | 0, .empty, u, _ => Fin.elim0 u
  | g + 1, .gate p line, u, w =>
    Fin.lastCases
      (Fin.lastCases 1
        (fun u' ↦
          let ws : Wire n g → MvPolynomial (Fin n) K := fun x ↦
            match x with
            | .input _ => 0
            | .gate v => gateSens p u' v
          match line.op, line.wires with
          | .const _, _ => 0
          | .add, wires => ws (wires 0) + ws (wires 1)
          | .mul, wires =>
            ws (wires 0) * wirePoly p (wires 1) + ws (wires 1) * wirePoly p (wires 0))
        u)
      (fun w' ↦ Fin.lastCases 0 (fun u' ↦ gateSens p u' w') u)
      w

/-- Wire-to-gate sensitivity helper (`0` on input wires, `gateSens p u v` on gate wires). -/
private noncomputable def wireSens {g : ℕ} (p : Program (arithSignature K) n g)
    (u : Fin g) : Wire n g → MvPolynomial (Fin n) K
  | .input _ => 0
  | .gate v => gateSens p u v

private lemma gateSens_castSucc_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (u w : Fin g) :
    gateSens (p.gate line) u.castSucc w.castSucc = gateSens p u w := by
  simp [gateSens]

private lemma gateSens_last_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Fin g) :
    gateSens (p.gate line) (Fin.last g) w.castSucc = 0 := by
  simp [gateSens]

private lemma gateSens_last_last {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) :
    gateSens (p.gate line) (Fin.last g) (Fin.last g) = 1 := by
  simp [gateSens]

private lemma wireSens_castSucc_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (u : Fin g) (w : Wire n g) :
    wireSens (p.gate line) u.castSucc w.castSucc = wireSens p u w := by
  cases w with
  | input _ => rfl
  | gate v => exact gateSens_castSucc_castSucc p line u v

private lemma wireSens_last_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Wire n g) :
    wireSens (p.gate line) (Fin.last g) w.castSucc = 0 := by
  cases w with
  | input _ => rfl
  | gate v => exact gateSens_last_castSucc p line v

/-- Weight polynomial multiplying slot `t ∈ {0, 1}` of a line (`1` for `.add`, sibling wire for
`.mul`, `0` for `.const`). -/
private noncomputable def lineSlotWeight {g : ℕ} (val : Wire n g → MvPolynomial (Fin n) K)
    (line : Line (arithSignature K) n g) (t : Fin 2) : MvPolynomial (Fin n) K :=
  match line.op, line.wires with
  | .const _, _ => 0
  | .add, _ => 1
  | .mul, wires => if t = 0 then val (wires 1) else val (wires 0)

/-- Indicator scalar (`1` or `0`) testing whether slot `t ∈ {0, 1}` of `line` directly reads
input variable `i`. -/
private def lineInputInd {g : ℕ} (line : Line (arithSignature K) n g)
    (i : Fin n) (t : Fin 2) : K :=
  match line.op, line.wires with
  | .const _, _ => 0
  | .add, wires => if wires t = .input i then 1 else 0
  | .mul, wires => if wires t = .input i then 1 else 0

private lemma lineSlotWeight_mapWires_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (old : Line (arithSignature K) n g) (t : Fin 2) :
    lineSlotWeight (wirePoly (p.gate line)) (old.mapWires Wire.Renaming.castSucc) t =
      lineSlotWeight (wirePoly p) old t := by
  cases old with
  | mk op wires =>
    cases op with
    | const c => rfl
    | add => rfl
    | mul =>
      dsimp only [lineSlotWeight, Line.mapWires, Function.comp_apply, Wire.Renaming.castSucc_apply]
      split_ifs <;> exact wirePoly_castSucc p line _

private lemma lineInputInd_mapWires_castSucc {g : ℕ} (old : Line (arithSignature K) n g)
    (i : Fin n) (t : Fin 2) :
    lineInputInd (old.mapWires Wire.Renaming.castSucc) i t = lineInputInd old i t := by
  cases old with
  | mk op wires =>
    cases op with
    | const c => rfl
    | add =>
      dsimp only [lineInputInd, Line.mapWires, Function.comp_apply]
      refine if_congr ?_ rfl rfl
      rw [castSucc_apply_eq]
      cases wires t <;> simp [Wire.castSucc]
    | mul =>
      dsimp only [lineInputInd, Line.mapWires, Function.comp_apply]
      refine if_congr ?_ rfl rfl
      rw [castSucc_apply_eq]
      cases wires t <;> simp [Wire.castSucc]

/-- Reverse-mode chain rule for first partial derivatives of an arithmetic program's gates. -/
private lemma pderiv_gatePoly_eq_sum {g : ℕ} (p : Program (arithSignature K) n g)
    (i : Fin n) (w : Fin g) :
    pderiv i (gatePoly p w) =
      ∑ v : Fin g, ∑ t : Fin 2,
        lineInputInd (p.lines v) i t •
          (lineSlotWeight (wirePoly p) (p.lines v) t * gateSens p v w) := by
  induction p with
  | empty => exact Fin.elim0 w
  | @gate g q line ih =>
    refine Fin.lastCases ?_ (fun w' ↦ ?_) w
    · have heval : gatePoly (q.gate line) (Fin.last g) =
          line.eval (polyInterp K n) X (q.eval (polyInterp K n) X) :=
        q.eval_gate_last line (polyInterp K n) X
      rw [heval, Fin.sum_univ_castSucc]
      cases line with
      | mk op wires =>
        cases op with
        | const c =>
          simp only [Line.eval, polyInterp, arithInterpretationWith_const, pderiv_C]
          have hsum1 : (∑ v' : Fin g, ∑ t : Fin 2,
              lineInputInd ((q.gate ⟨.const c, wires⟩).lines v'.castSucc) i t •
                (lineSlotWeight (wirePoly (q.gate ⟨.const c, wires⟩))
                    ((q.gate ⟨.const c, wires⟩).lines v'.castSucc) t *
                  gateSens (q.gate ⟨.const c, wires⟩) v'.castSucc (Fin.last g))) = 0 := by
            refine Finset.sum_eq_zero fun v' _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
            have hgs : gateSens (q.gate ⟨.const c, wires⟩) v'.castSucc (Fin.last g) = 0 := by
              simp [gateSens]
            simp [hgs]
          have hsum2 : (∑ t : Fin 2,
              lineInputInd ((q.gate ⟨.const c, wires⟩).lines (Fin.last g)) i t •
                (lineSlotWeight (wirePoly (q.gate ⟨.const c, wires⟩))
                    ((q.gate ⟨.const c, wires⟩).lines (Fin.last g)) t *
                  gateSens (q.gate ⟨.const c, wires⟩) (Fin.last g) (Fin.last g))) = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [Program.lines_gate_last]
            simp [lineInputInd, Line.mapWires]
          rw [hsum1, hsum2, add_zero]
        | add =>
          have h0 : pderiv i (wirePoly q (wires 0)) =
              (if wires 0 = .input i then (1 : MvPolynomial (Fin n) K) else 0) +
                ∑ v' : Fin g, ∑ t : Fin 2,
                  lineInputInd (q.lines v') i t •
                    (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 0)) := by
            cases h0w : wires 0 with
            | input k =>
              simp only [wirePoly_input, wireSens, mul_zero, smul_zero, Finset.sum_const_zero,
                add_zero, pderiv_X, Pi.single_apply, Wire.input.injEq, eq_comm (a := k)]
            | gate u =>
              simp only [wirePoly_gate, wireSens, reduceCtorEq, ↓reduceIte, zero_add]
              exact ih u
          have h1 : pderiv i (wirePoly q (wires 1)) =
              (if wires 1 = .input i then (1 : MvPolynomial (Fin n) K) else 0) +
                ∑ v' : Fin g, ∑ t : Fin 2,
                  lineInputInd (q.lines v') i t •
                    (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 1)) := by
            cases h1w : wires 1 with
            | input k =>
              simp only [wirePoly_input, wireSens, mul_zero, smul_zero, Finset.sum_const_zero,
                add_zero, pderiv_X, Pi.single_apply, Wire.input.injEq, eq_comm (a := k)]
            | gate u =>
              simp only [wirePoly_gate, wireSens, reduceCtorEq, ↓reduceIte, zero_add]
              exact ih u
          change pderiv i (wirePoly q (wires 0) + wirePoly q (wires 1)) = _
          rw [map_add, h0, h1]
          have hlast :
              (∑ t : Fin 2,
                lineInputInd ((q.gate ⟨.add, wires⟩).lines (Fin.last g)) i t •
                  (lineSlotWeight (wirePoly (q.gate ⟨.add, wires⟩))
                      ((q.gate ⟨.add, wires⟩).lines (Fin.last g)) t *
                    gateSens (q.gate ⟨.add, wires⟩) (Fin.last g) (Fin.last g))) =
              (if wires 0 = .input i then (1 : MvPolynomial (Fin n) K) else 0) +
                (if wires 1 = .input i then (1 : MvPolynomial (Fin n) K) else 0) := by
            rw [Fin.sum_univ_two, Program.lines_gate_last, lineInputInd_mapWires_castSucc,
              lineInputInd_mapWires_castSucc, lineSlotWeight_mapWires_castSucc,
              lineSlotWeight_mapWires_castSucc, gateSens_last_last]
            simp only [lineInputInd, lineSlotWeight, mul_one]
            split_ifs <;> simp
          have hcast :
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd ((q.gate ⟨.add, wires⟩).lines v'.castSucc) i t •
                  (lineSlotWeight (wirePoly (q.gate ⟨.add, wires⟩))
                      ((q.gate ⟨.add, wires⟩).lines v'.castSucc) t *
                    gateSens (q.gate ⟨.add, wires⟩) v'.castSucc (Fin.last g))) =
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd (q.lines v') i t •
                  (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 0))) +
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd (q.lines v') i t •
                  (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 1))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v' _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Program.lines_gate_castSucc, lineInputInd_mapWires_castSucc,
              lineSlotWeight_mapWires_castSucc]
            have hgs : gateSens (q.gate ⟨.add, wires⟩) v'.castSucc (Fin.last g) =
                wireSens q v' (wires 0) + wireSens q v' (wires 1) := by
              simp [gateSens, wireSens]
            rw [hgs, mul_add, smul_add]
          rw [hlast, hcast]
          abel
        | mul =>
          have h0 : pderiv i (wirePoly q (wires 0)) =
              (if wires 0 = .input i then (1 : MvPolynomial (Fin n) K) else 0) +
                ∑ v' : Fin g, ∑ t : Fin 2,
                  lineInputInd (q.lines v') i t •
                    (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 0)) := by
            cases h0w : wires 0 with
            | input k =>
              simp only [wirePoly_input, wireSens, mul_zero, smul_zero, Finset.sum_const_zero,
                add_zero, pderiv_X, Pi.single_apply, Wire.input.injEq, eq_comm (a := k)]
            | gate u =>
              simp only [wirePoly_gate, wireSens, reduceCtorEq, ↓reduceIte, zero_add]
              exact ih u
          have h1 : pderiv i (wirePoly q (wires 1)) =
              (if wires 1 = .input i then (1 : MvPolynomial (Fin n) K) else 0) +
                ∑ v' : Fin g, ∑ t : Fin 2,
                  lineInputInd (q.lines v') i t •
                    (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 1)) := by
            cases h1w : wires 1 with
            | input k =>
              simp only [wirePoly_input, wireSens, mul_zero, smul_zero, Finset.sum_const_zero,
                add_zero, pderiv_X, Pi.single_apply, Wire.input.injEq, eq_comm (a := k)]
            | gate u =>
              simp only [wirePoly_gate, wireSens, reduceCtorEq, ↓reduceIte, zero_add]
              exact ih u
          change pderiv i (wirePoly q (wires 0) * wirePoly q (wires 1)) = _
          rw [pderiv_mul, h0, h1]
          have hlast :
              (∑ t : Fin 2,
                lineInputInd ((q.gate ⟨.mul, wires⟩).lines (Fin.last g)) i t •
                  (lineSlotWeight (wirePoly (q.gate ⟨.mul, wires⟩))
                      ((q.gate ⟨.mul, wires⟩).lines (Fin.last g)) t *
                    gateSens (q.gate ⟨.mul, wires⟩) (Fin.last g) (Fin.last g))) =
              (if wires 0 = .input i then (1 : MvPolynomial (Fin n) K) else 0) *
                  wirePoly q (wires 1) +
                wirePoly q (wires 0) *
                  (if wires 1 = .input i then (1 : MvPolynomial (Fin n) K) else 0) := by
            rw [Fin.sum_univ_two, Program.lines_gate_last, lineInputInd_mapWires_castSucc,
              lineInputInd_mapWires_castSucc, lineSlotWeight_mapWires_castSucc,
              lineSlotWeight_mapWires_castSucc, gateSens_last_last]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [lineInputInd, lineSlotWeight, ↓reduceIte, h10, mul_one]
            split_ifs <;> simp [mul_comm]
          have hcast :
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd ((q.gate ⟨.mul, wires⟩).lines v'.castSucc) i t •
                  (lineSlotWeight (wirePoly (q.gate ⟨.mul, wires⟩))
                      ((q.gate ⟨.mul, wires⟩).lines v'.castSucc) t *
                    gateSens (q.gate ⟨.mul, wires⟩) v'.castSucc (Fin.last g))) =
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd (q.lines v') i t •
                  (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 0))) *
                  wirePoly q (wires 1) +
              wirePoly q (wires 0) *
                (∑ v' : Fin g, ∑ t : Fin 2,
                  lineInputInd (q.lines v') i t •
                    (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 1))) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v' _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Program.lines_gate_castSucc, lineInputInd_mapWires_castSucc,
              lineSlotWeight_mapWires_castSucc]
            have hgs : gateSens (q.gate ⟨.mul, wires⟩) v'.castSucc (Fin.last g) =
                wireSens q v' (wires 0) * wirePoly q (wires 1) +
                  wireSens q v' (wires 1) * wirePoly q (wires 0) := by
              simp [gateSens, wireSens]
            rw [hgs, mul_add, smul_add, smul_mul_assoc, mul_smul_comm]
            congr 1
            · congr 1; ring
            · congr 1; ring
          rw [hlast, hcast, add_mul, mul_add]
          abel
    · rw [Fin.sum_univ_castSucc]
      have hcast_eval : gatePoly (q.gate line) w'.castSucc = gatePoly q w' :=
        q.eval_gate_castSucc line (polyInterp K n) X w'
      rw [hcast_eval, ih w']
      have hzero :
          (∑ t : Fin 2,
            lineInputInd ((q.gate line).lines (Fin.last g)) i t •
              (lineSlotWeight (wirePoly (q.gate line)) ((q.gate line).lines (Fin.last g)) t *
                gateSens (q.gate line) (Fin.last g) w'.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [gateSens_last_castSucc, mul_zero, smul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Program.lines_gate_castSucc, lineInputInd_mapWires_castSucc,
        lineSlotWeight_mapWires_castSucc, gateSens_castSucc_castSucc]

/-- Local product-rule contribution of a gate `v` to `∂_i (gateSens p u w)`. -/
private noncomputable def mulDerivTerm {g : ℕ} (p : Program (arithSignature K) n g)
    (u v : Fin g) (i : Fin n) : MvPolynomial (Fin n) K :=
  match (p.lines v).op, (p.lines v).wires with
  | .const _, _ => 0
  | .add, _ => 0
  | .mul, wires =>
    wireSens p u (wires 0) * pderiv i (wirePoly p (wires 1)) +
      wireSens p u (wires 1) * pderiv i (wirePoly p (wires 0))

private lemma mulDerivTerm_castSucc_castSucc {g : ℕ} (q : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (u v : Fin g) (i : Fin n) :
    mulDerivTerm (q.gate line) u.castSucc v.castSucc i = mulDerivTerm q u v i := by
  unfold mulDerivTerm
  rw [Program.lines_gate_castSucc]
  cases hline : q.lines v with
  | mk op wires =>
    cases op with
    | const c => rfl
    | add => rfl
    | mul =>
      dsimp only [Line.mapWires, Function.comp_apply]
      rw [castSucc_apply_eq, castSucc_apply_eq, wireSens_castSucc_castSucc,
        wireSens_castSucc_castSucc, wirePoly_castSucc, wirePoly_castSucc]

private lemma mulDerivTerm_last_eq_zero {g : ℕ} (q : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (v : Fin (g + 1)) (i : Fin n) :
    mulDerivTerm (q.gate line) (Fin.last g) v i = 0 := by
  unfold mulDerivTerm
  refine Fin.lastCases ?_ (fun v' ↦ ?_) v
  · rw [Program.lines_gate_last]
    cases line with
    | mk op wires =>
      cases op with
      | const c => rfl
      | add => rfl
      | mul =>
        dsimp only [Line.mapWires, Function.comp_apply]
        rw [castSucc_apply_eq, castSucc_apply_eq, wireSens_last_castSucc, wireSens_last_castSucc]
        simp
  · rw [Program.lines_gate_castSucc]
    cases hline : q.lines v' with
    | mk op wires =>
      cases op with
      | const c => rfl
      | add => rfl
      | mul =>
        dsimp only [Line.mapWires, Function.comp_apply]
        rw [castSucc_apply_eq, castSucc_apply_eq, wireSens_last_castSucc, wireSens_last_castSucc]
        simp

/-- Derivative formula for gate-to-gate sensitivities: differentiating `gateSens p u w` splits at
an intermediate multiplication gate `v`. -/
private lemma pderiv_gateSens_eq_sum {g : ℕ} (p : Program (arithSignature K) n g)
    (u w : Fin g) (i : Fin n) :
    pderiv i (gateSens p u w) =
      ∑ v : Fin g, mulDerivTerm p u v i * gateSens p v w := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g q line ih =>
    refine Fin.lastCases ?_ (fun w' ↦ ?_) w
    · refine Fin.lastCases ?_ (fun u' ↦ ?_) u
      · rw [gateSens_last_last, pderiv_one]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [mulDerivTerm_last_eq_zero, zero_mul]
      · rw [Fin.sum_univ_castSucc]
        cases line with
        | mk op wires =>
          cases op with
          | const c =>
            have hgs0 : gateSens (q.gate ⟨.const c, wires⟩) u'.castSucc (Fin.last g) = 0 := by
              simp [gateSens]
            have hsum0 : (∑ v' : Fin g,
                mulDerivTerm (q.gate ⟨.const c, wires⟩) u'.castSucc v'.castSucc i *
                  gateSens (q.gate ⟨.const c, wires⟩) v'.castSucc (Fin.last g)) = 0 := by
              refine Finset.sum_eq_zero fun v' _ ↦ ?_
              have hgs' : gateSens (q.gate ⟨.const c, wires⟩) v'.castSucc (Fin.last g) = 0 := by
                simp [gateSens]
              rw [hgs', mul_zero]
            have hm0 : mulDerivTerm (q.gate ⟨.const c, wires⟩) u'.castSucc (Fin.last g) i = 0 := by
              unfold mulDerivTerm
              rw [Program.lines_gate_last]
              rfl
            rw [hgs0, map_zero, hsum0, hm0, zero_mul, add_zero]
          | add =>
            have hgs : gateSens (q.gate ⟨.add, wires⟩) u'.castSucc (Fin.last g) =
                wireSens q u' (wires 0) + wireSens q u' (wires 1) := by
              simp [gateSens, wireSens]
            have h0 : pderiv i (wireSens q u' (wires 0)) =
                ∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 0) := by
              cases h0w : wires 0 with
              | input _ => simp [wireSens]
              | gate t => exact ih u' t
            have h1 : pderiv i (wireSens q u' (wires 1)) =
                ∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 1) := by
              cases h1w : wires 1 with
              | input _ => simp [wireSens]
              | gate t => exact ih u' t
            have hm0 : mulDerivTerm (q.gate ⟨.add, wires⟩) u'.castSucc (Fin.last g) i = 0 := by
              unfold mulDerivTerm
              rw [Program.lines_gate_last]
              rfl
            rw [hgs, map_add, h0, h1, hm0, zero_mul, add_zero, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v' _ ↦ ?_
            rw [mulDerivTerm_castSucc_castSucc]
            have hgv : gateSens (q.gate ⟨.add, wires⟩) v'.castSucc (Fin.last g) =
                wireSens q v' (wires 0) + wireSens q v' (wires 1) := by
              simp [gateSens, wireSens]
            rw [hgv, mul_add]
          | mul =>
            have hgs : gateSens (q.gate ⟨.mul, wires⟩) u'.castSucc (Fin.last g) =
                wireSens q u' (wires 0) * wirePoly q (wires 1) +
                  wireSens q u' (wires 1) * wirePoly q (wires 0) := by
              simp [gateSens, wireSens]
            have h0 : pderiv i (wireSens q u' (wires 0)) =
                ∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 0) := by
              cases h0w : wires 0 with
              | input _ => simp [wireSens]
              | gate t => exact ih u' t
            have h1 : pderiv i (wireSens q u' (wires 1)) =
                ∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 1) := by
              cases h1w : wires 1 with
              | input _ => simp [wireSens]
              | gate t => exact ih u' t
            have hmLast : mulDerivTerm (q.gate ⟨.mul, wires⟩) u'.castSucc (Fin.last g) i =
                wireSens q u' (wires 0) * pderiv i (wirePoly q (wires 1)) +
                  wireSens q u' (wires 1) * pderiv i (wirePoly q (wires 0)) := by
              unfold mulDerivTerm
              rw [Program.lines_gate_last]
              dsimp only [Line.mapWires, Function.comp_apply]
              rw [castSucc_apply_eq, castSucc_apply_eq, wireSens_castSucc_castSucc,
                wireSens_castSucc_castSucc, wirePoly_castSucc, wirePoly_castSucc]
            rw [hgs, map_add, pderiv_mul, pderiv_mul, h0, h1, hmLast, gateSens_last_last, mul_one]
            have hsum :
                (∑ v' : Fin g, mulDerivTerm (q.gate ⟨.mul, wires⟩) u'.castSucc v'.castSucc i *
                    gateSens (q.gate ⟨.mul, wires⟩) v'.castSucc (Fin.last g)) =
                (∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 0)) *
                    wirePoly q (wires 1) +
                  (∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 1)) *
                    wirePoly q (wires 0) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v' _ ↦ ?_
              rw [mulDerivTerm_castSucc_castSucc]
              have hgv : gateSens (q.gate ⟨.mul, wires⟩) v'.castSucc (Fin.last g) =
                  wireSens q v' (wires 0) * wirePoly q (wires 1) +
                    wireSens q v' (wires 1) * wirePoly q (wires 0) := by
                simp [gateSens, wireSens]
              rw [hgv]
              ring
            rw [hsum]
            abel
    · refine Fin.lastCases ?_ (fun u' ↦ ?_) u
      · rw [gateSens_last_castSucc, map_zero]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [mulDerivTerm_last_eq_zero, zero_mul]
      · rw [gateSens_castSucc_castSucc, ih u' w', Fin.sum_univ_castSucc,
          gateSens_last_castSucc, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun v' _ ↦ ?_
        rw [mulDerivTerm_castSucc_castSucc, gateSens_castSucc_castSucc]

/-- Index type for the `(g + 1)²` atomic polynomials generating all iterated partial derivatives
of a `g`-gate arithmetic program. -/
private abbrev CircuitGenIdx (g : ℕ) : Type :=
  Unit ⊕ (Fin g × Fin 2) ⊕ (Fin g × Fin g)

private lemma card_circuitGenIdx (g : ℕ) : Fintype.card (CircuitGenIdx g) = (g + 1) ^ 2 := by
  simp only [CircuitGenIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin]
  ring

/-- The `(g + 1)²` atomic polynomials associated to a `g`-gate arithmetic program: `1`, all slot
weights, and all gate-to-gate sensitivities. -/
private noncomputable def circuitGen {g : ℕ} (p : Program (arithSignature K) n g) :
    CircuitGenIdx g → MvPolynomial (Fin n) K
  | .inl () => 1
  | .inr (.inl (v, t)) => lineSlotWeight (wirePoly p) (p.lines v) t
  | .inr (.inr (u, v)) => gateSens p u v

/-- Span of all `r`-fold products of the `(g + 1)²` atomic generators of `p`. -/
private noncomputable def prodSpan {g : ℕ} (p : Program (arithSignature K) n g) (r : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun f : Fin r → CircuitGenIdx g ↦ ∏ t : Fin r, circuitGen p (f t))

private lemma one_mem_prodSpan {g : ℕ} (p : Program (arithSignature K) n g) (r : ℕ) :
    (1 : MvPolynomial (Fin n) K) ∈ prodSpan p r := by
  refine Submodule.subset_span ⟨fun _ ↦ .inl (), ?_⟩
  simp [circuitGen]

private lemma circuitGen_mem_prodSpan_one {g : ℕ} (p : Program (arithSignature K) n g)
    (idx : CircuitGenIdx g) : circuitGen p idx ∈ prodSpan p 1 := by
  refine Submodule.subset_span ⟨fun _ ↦ idx, ?_⟩
  simp

private lemma prodSpan_mul_mem {g : ℕ} (p : Program (arithSignature K) n g) {r₁ r₂ : ℕ}
    {q₁ q₂ : MvPolynomial (Fin n) K} (hq₁ : q₁ ∈ prodSpan p r₁) (hq₂ : q₂ ∈ prodSpan p r₂) :
    q₁ * q₂ ∈ prodSpan p (r₁ + r₂) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) hq₁
  rintro _ ⟨f₁, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha) hq₂
  rintro _ ⟨f₂, rfl⟩
  refine Submodule.subset_span ⟨Fin.append f₁ f₂, ?_⟩
  dsimp only
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [Fin.append_right]

private lemma prodSpan_mono {g : ℕ} (p : Program (arithSignature K) n g) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : prodSpan p r₁ ≤ prodSpan p r₂ := by
  intro q hq
  have hmul := prodSpan_mul_mem p hq (one_mem_prodSpan p (r₂ - r₁))
  rwa [mul_one, Nat.add_sub_of_le h] at hmul

private lemma pderiv_wirePoly_mem_prodSpan_two {g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) (i : Fin n) : pderiv i (wirePoly p w) ∈ prodSpan p 2 := by
  cases w with
  | input k =>
    rw [wirePoly_input, pderiv_X, Pi.single_apply]
    split_ifs
    · exact one_mem_prodSpan p 2
    · exact Submodule.zero_mem _
  | gate v =>
    rw [wirePoly_gate, pderiv_gatePoly_eq_sum]
    refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ ?_
    have h := prodSpan_mul_mem p (circuitGen_mem_prodSpan_one p (.inr (.inl (u, t))))
      (circuitGen_mem_prodSpan_one p (.inr (.inr (u, v))))
    rwa [show (1 + 1 : ℕ) = 2 from rfl] at h

private lemma pderiv_circuitGen_mem_prodSpan_four {g : ℕ} (p : Program (arithSignature K) n g)
    (idx : CircuitGenIdx g) (i : Fin n) : pderiv i (circuitGen p idx) ∈ prodSpan p 4 := by
  rcases idx with ⟨⟩ | ⟨v, t⟩ | ⟨u, w⟩
  · simp [circuitGen]
  · simp only [circuitGen, lineSlotWeight]
    cases hline : p.lines v with
    | mk op wires =>
      cases op with
      | const c => simp
      | add => simp
      | mul =>
        split_ifs
        · exact prodSpan_mono p (by omega : 2 ≤ 4) (pderiv_wirePoly_mem_prodSpan_two p _ i)
        · exact prodSpan_mono p (by omega : 2 ≤ 4) (pderiv_wirePoly_mem_prodSpan_two p _ i)
  · simp only [circuitGen]
    rw [pderiv_gateSens_eq_sum]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    have hmul : mulDerivTerm p u v i ∈ prodSpan p 3 := by
      unfold mulDerivTerm
      cases hline : p.lines v with
      | mk op wires =>
        cases op with
        | const c => exact Submodule.zero_mem _
        | add => exact Submodule.zero_mem _
        | mul =>
          have hws : ∀ w : Wire n g, wireSens p u w ∈ prodSpan p 1 := fun w ↦ by
            cases w with
            | input _ => exact Submodule.zero_mem _
            | gate v' => exact circuitGen_mem_prodSpan_one p (.inr (.inr (u, v')))
          refine Submodule.add_mem _ ?_ ?_
          · have h := prodSpan_mul_mem p (hws (wires 0))
              (pderiv_wirePoly_mem_prodSpan_two p (wires 1) i)
            rwa [show (1 + 2 : ℕ) = 3 from rfl] at h
          · have h := prodSpan_mul_mem p (hws (wires 1))
              (pderiv_wirePoly_mem_prodSpan_two p (wires 0) i)
            rwa [show (1 + 2 : ℕ) = 3 from rfl] at h
    have h4 := prodSpan_mul_mem p hmul (circuitGen_mem_prodSpan_one p (.inr (.inr (v, w))))
    rwa [show (3 + 1 : ℕ) = 4 from rfl] at h4

private lemma pderiv_finset_prod {ι : Type*} [DecidableEq ι] (i : Fin n) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) K) :
    pderiv i (∏ t ∈ s, f t) = ∑ t ∈ s, (∏ t' ∈ s.erase t, f t') * pderiv i (f t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (pderiv i (f a))]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hta : t ≠ a := fun h ↦ ha (h ▸ ht)
    have haNot : a ∉ s.erase t := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hta.symm, Finset.prod_insert haNot]
    ring

private lemma pderiv_mem_prodSpan_add_three {g : ℕ} (p : Program (arithSignature K) n g)
    {r : ℕ} {q : MvPolynomial (Fin n) K} (hq : q ∈ prodSpan p r) (i : Fin n) :
    pderiv i q ∈ prodSpan p (r + 3) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [(pderiv i).map_smul]; exact Submodule.smul_mem _ _ ha) hq
  rintro _ ⟨f, rfl⟩
  rw [pderiv_finset_prod]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  have hprod_mem : (∏ t' ∈ Finset.univ.erase t, circuitGen p (f t')) ∈ prodSpan p (r - 1) := by
    have hcard : Fintype.card (Fin (r - 1)) =
      Fintype.card (Finset.univ.erase t : Finset (Fin r)) := by
      simp
    obtain ⟨e⟩ := Fintype.card_eq.1 hcard
    refine Submodule.subset_span ⟨fun j ↦ f (e j).1, ?_⟩
    rw [← Finset.prod_attach (Finset.univ.erase t)]
    exact Fintype.prod_equiv e (fun j ↦ circuitGen p (f (e j).1))
      (fun x ↦ circuitGen p (f x.1)) (fun _ ↦ rfl)
  have hmul := prodSpan_mul_mem p hprod_mem (pderiv_circuitGen_mem_prodSpan_four p (f t) i)
  have hle : r - 1 + 4 = r + 3 := by
    have hr : 1 ≤ r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos t).ne')
    omega
  rwa [hle] at hmul

private lemma iteratedPDeriv_wirePoly_mem_prodSpan {g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) {k : ℕ} (hk : 1 ≤ k) (α : Fin k → Fin n) :
    iteratedPDeriv α (wirePoly p w) ∈ prodSpan p (3 * k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [iteratedPDeriv_succ_apply, iteratedPDeriv_zero]
      exact pderiv_wirePoly_mem_prodSpan_two p w (α 0)
    | succ k' =>
      rw [iteratedPDeriv_succ_apply]
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le k')) (Fin.tail α)
      have hstep := pderiv_mem_prodSpan_add_three p hprev (α 0)
      have hEq : 3 * (k' + 1) - 1 + 3 = 3 * (k' + 2) - 1 := by omega
      rwa [hEq] at hstep

end CircuitUpperBound

section CircuitBoundsField

variable {K : Type*} [Field K]

/-- Every arithmetic circuit `c : Circuit (arithSignature K) n 1` has order-`κ` partial derivative
rank at most `(c.size + 1) ^ (6 * κ)` over any field `K`. -/
theorem finrank_partialDerivatives_circuit_le {n : ℕ} (c : Circuit (arithSignature K) n 1)
    (κ : ℕ) :
    Module.finrank K (LinearMap.range (partialDerivatives κ (c.polynomial 0))) ≤
      (c.size + 1) ^ (6 * κ) := by
  classical
  by_cases hκ : κ = 0
  · subst hκ
    rw [mul_zero, pow_zero, range_partialDerivatives]
    have hset : (Set.range fun α : Fin 0 → Fin n ↦ iteratedPDeriv α (c.polynomial 0)) ⊆
        {c.polynomial 0} := by
      rintro _ ⟨α, rfl⟩
      simp
    have hle : Submodule.span K (Set.range fun α : Fin 0 → Fin n ↦
        iteratedPDeriv α (c.polynomial 0)) ≤ Submodule.span K ({c.polynomial 0} : Set _) :=
      Submodule.span_mono hset
    have hfin : Module.Finite K (Submodule.span K ({c.polynomial 0} : Set (MvPolynomial (Fin n) K)))
      :=
      Module.Finite.span_of_finite K (Set.finite_singleton _)
    exact (Submodule.finrank_mono hle).trans (by
      simpa using finrank_span_le_card ({c.polynomial 0} : Set (MvPolynomial (Fin n) K)))
  · have hk1 : 1 ≤ κ := Nat.one_le_iff_ne_zero.2 hκ
    have hrange : LinearMap.range (partialDerivatives κ (c.polynomial 0)) ≤
        prodSpan c.program (3 * κ - 1) := by
      rw [range_partialDerivatives, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact iteratedPDeriv_wirePoly_mem_prodSpan c.program (c.outputs 0) hk1 α
    have hfin : Module.Finite K (prodSpan c.program (3 * κ - 1)) :=
      Module.Finite.span_of_finite K (Set.finite_range _)
    have hdim : Module.finrank K (prodSpan c.program (3 * κ - 1)) ≤
        ((c.size + 1) ^ 2) ^ (3 * κ - 1) := by
      calc Module.finrank K (prodSpan c.program (3 * κ - 1))
          ≤ Fintype.card (Fin (3 * κ - 1) → CircuitGenIdx c.size) :=
            (finrank_span_le_card _).trans (by
              rw [Set.toFinset_range]
              exact Finset.card_image_le)
        _ = ((c.size + 1) ^ 2) ^ (3 * κ - 1) := by
            rw [Fintype.card_fun, card_circuitGenIdx, Fintype.card_fin]
    calc Module.finrank K (LinearMap.range (partialDerivatives κ (c.polynomial 0)))
        ≤ Module.finrank K (prodSpan c.program (3 * κ - 1)) := Submodule.finrank_mono hrange
      _ ≤ ((c.size + 1) ^ 2) ^ (3 * κ - 1) := hdim
      _ = (c.size + 1) ^ (2 * (3 * κ - 1)) := (pow_mul _ _ _).symm
      _ ≤ (c.size + 1) ^ (6 * κ) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

/-- Shifting a `d`-dimensional subspace by all monomials of degree at most `ℓ` yields dimension at
most `d * choose(n + ℓ, ℓ)`. -/
theorem stdSPDPRank_le_finrank_partialDerivatives_mul {n : ℕ}
    (p : MvPolynomial (Fin n) K) (κ ℓ : ℕ) :
    stdSPDPRank p κ ℓ ≤
      Module.finrank K (LinearMap.range (partialDerivatives κ p)) * (n + ℓ).choose ℓ := by
  classical
  let V₀ : Submodule K (MvPolynomial (Fin n) K) := LinearMap.range (partialDerivatives κ p)
  have hfinV₀ : Module.Finite K V₀ := by
    have hfin : Module.Finite K
        (Submodule.span K (Set.range fun α : Fin κ → Fin n ↦ iteratedPDeriv α p)) :=
      Module.Finite.span_of_finite K (Set.finite_range _)
    rwa [← range_partialDerivatives] at hfin
  let b := Module.finBasis K V₀
  let gen : Fin (Module.finrank K V₀) × stdMonomialIdx (Fin n) ℓ → MvPolynomial (Fin n) K :=
    fun pair ↦ monomial pair.2.1 1 * (b pair.1 : MvPolynomial (Fin n) K)
  have hle : stdSPDPSpace p κ ℓ ≤ Submodule.span K (Set.range gen) := by
    rw [stdSPDPSpace_eq_span, Submodule.span_le]
    rintro _ ⟨α, m, rfl⟩
    have hmem : iteratedPDeriv α p ∈ V₀ := by
      dsimp only [V₀]
      rw [range_partialDerivatives]
      exact Submodule.subset_span ⟨α, rfl⟩
    let v : V₀ := ⟨iteratedPDeriv α p, hmem⟩
    have hv : iteratedPDeriv α p = ∑ j : Fin (Module.finrank K V₀),
        b.repr v j • (b j : MvPolynomial (Fin n) K) := by
      have hv0 := (congrArg Subtype.val (b.sum_repr v)).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at hv0
      exact hv0
    rw [hv, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, m), rfl⟩)
  have hfinSpan : Module.Finite K (Submodule.span K (Set.range gen)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  rw [stdSPDPRank_eq_finrank]
  calc Module.finrank K (stdSPDPSpace p κ ℓ)
      ≤ Module.finrank K (Submodule.span K (Set.range gen)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank K V₀) × stdMonomialIdx (Fin n) ℓ) :=
        (finrank_span_le_card _).trans (by
          rw [Set.toFinset_range]
          exact Finset.card_image_le)
    _ = Module.finrank K V₀ * (n + ℓ).choose ℓ := by
        rw [Fintype.card_prod, Fintype.card_fin, card_stdMonomialIdx, Fintype.card_fin]

/-- **Lemma (`lem:circuit-ub`, unquotiented form, `main.tex:1706-1712`)**: For any arithmetic
circuit `c` of size `c.size` computing a polynomial in `n` variables, its unquotiented SPDP rank
satisfies `stdSPDPRank (c.polynomial 0) κ ℓ ≤ (c.size + 1) ^ (6 * κ) * (n + ℓ).choose ℓ`. -/
theorem stdSPDPRank_circuit_le {n : ℕ} (c : Circuit (arithSignature K) n 1) (κ ℓ : ℕ) :
    stdSPDPRank (c.polynomial 0) κ ℓ ≤ (c.size + 1) ^ (6 * κ) * (n + ℓ).choose ℓ :=
  (stdSPDPRank_le_finrank_partialDerivatives_mul (c.polynomial 0) κ ℓ).trans
    (Nat.mul_le_mul_right _ (finrank_partialDerivatives_circuit_le c κ))

/-- **Lemma (`lem:circuit-ub`, multilinear SPDP form, `main.tex:1706-1712`)**: For any arithmetic
circuit `c` computing a polynomial `f̃`, `Γ_{κ,ℓ}(f̃) ≤
  (c.size + 1) ^ (6 * κ) * (n + ℓ).choose ℓ`. -/
theorem spdpRank_circuit_le {n : ℕ} (c : Circuit (arithSignature K) n 1) (κ ℓ : ℕ) :
    spdpRank (c.polynomial 0) κ ℓ ≤ (c.size + 1) ^ (6 * κ) * (n + ℓ).choose ℓ :=
  (spdpRank_le_stdSPDPRank _ κ ℓ).trans (stdSPDPRank_circuit_le c κ ℓ)

/-- **Lemma (`lem:circuit-ub`, pure `s ^ (O(κ))` form)**: For any size bound `s ≥ 2` with
`c.size ≤ s`, `Γ_{κ,ℓ}(c.polynomial 0) ≤ s ^ (12 * κ) * (n + ℓ).choose ℓ`. -/
theorem spdpRank_circuit_le_size_pow {n s : ℕ} (c : Circuit (arithSignature K) n 1)
    (hs2 : 2 ≤ s) (hsize : c.size ≤ s) (κ ℓ : ℕ) :
    spdpRank (c.polynomial 0) κ ℓ ≤ s ^ (12 * κ) * (n + ℓ).choose ℓ := by
  have h1 : c.size + 1 ≤ s ^ 2 := by
    have h2s : s + 1 ≤ 2 * s := by omega
    have hss : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs2
    calc c.size + 1 ≤ s + 1 := Nat.add_le_add_right hsize 1
      _ ≤ 2 * s := h2s
      _ ≤ s * s := hss
      _ = s ^ 2 := (sq s).symm
  have hpow : (c.size + 1) ^ (6 * κ) ≤ s ^ (12 * κ) := by
    calc (c.size + 1) ^ (6 * κ) ≤ (s ^ 2) ^ (6 * κ) := Nat.pow_le_pow_left h1 _
      _ = s ^ (2 * (6 * κ)) := (pow_mul _ _ _).symm
      _ = s ^ (12 * κ) := by ring_nf
  exact (spdpRank_circuit_le c κ ℓ).trans (Nat.mul_le_mul_right _ hpow)

/-- Elementary binomial upper bound `(n + ℓ).choose ℓ ≤ (n + ℓ) ^ ℓ`. -/
theorem choose_add_le_pow (n ℓ : ℕ) : (n + ℓ).choose ℓ ≤ (n + ℓ) ^ ℓ := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)

/-- **Corollary (`cor:circuit-log-params`, `main.tex:1739-1745`)**: For `κ, ℓ = O(log n)` and
polynomial circuit size `s = poly(n)`, `Γ_{κ,ℓ}(f̃) ≤ n ^ (A * log n)` for all `n ≥ 3`. -/
theorem circuit_log_params {C_s C_κ C_ℓ : ℝ} {d_s : ℕ}
    (hCs : 1 ≤ C_s) (hCκ : 0 ≤ C_κ) (hCℓ : 0 ≤ C_ℓ)
    (c : ∀ n : ℕ, Circuit (arithSignature K) n 1) (κ ℓ : ℕ → ℕ)
    (hsize : ∀ n ≥ 3, ((c n).size : ℝ) ≤ C_s * (n : ℝ) ^ d_s)
    (hκ : ∀ n ≥ 3, (κ n : ℝ) ≤ C_κ * Real.log (n : ℝ))
    (hℓ : ∀ n ≥ 3, (ℓ n : ℝ) ≤ C_ℓ * Real.log (n : ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n ≥ 3,
      (spdpRank ((c n).polynomial 0) (κ n) (ℓ n) : ℝ) ≤ (n : ℝ) ^ (A * Real.log (n : ℝ)) := by
  let A : ℝ := 6 * C_κ * (C_s + (d_s : ℝ) + 1) + C_ℓ * (C_ℓ + 2)
  refine ⟨A, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hn_ge3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hnat : (spdpRank ((c n).polynomial 0) (κ n) (ℓ n) : ℝ) ≤
      (((c n).size + 1 : ℕ) : ℝ) ^ (6 * κ n) * (((n + ℓ n : ℕ) : ℝ) ^ (ℓ n)) := by
    have h0 := (spdpRank_circuit_le (c n) (κ n) (ℓ n)).trans
      (Nat.mul_le_mul_left _ (choose_add_le_pow n (ℓ n)))
    exact_mod_cast h0
  have hbase1 : (((c n).size + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (C_s + (d_s : ℝ) + 1) := by
    have hs := hsize n hn
    have hcs_le : C_s + 1 ≤ (n : ℝ) ^ (C_s + 1) := by
      have h1 : C_s + 1 ≤ Real.exp (C_s + 1) := (Real.add_one_le_exp _).trans' (by linarith)
      have h2 : Real.exp (C_s + 1) ≤ (n : ℝ) ^ (C_s + 1) := by
        rw [Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.2 (by nlinarith)
      exact h1.trans h2
    calc (((c n).size + 1 : ℕ) : ℝ)
        = ((c n).size : ℝ) + 1 := by push_cast; rfl
      _ ≤ C_s * (n : ℝ) ^ d_s + 1 := by linarith
      _ ≤ (C_s + 1) * (n : ℝ) ^ d_s := by
          have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ d_s := one_le_pow₀ (by linarith)
          nlinarith
      _ ≤ (n : ℝ) ^ (C_s + 1) * (n : ℝ) ^ (d_s : ℝ) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right hcs_le (by positivity)
      _ = (n : ℝ) ^ (C_s + 1 + (d_s : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (C_s + (d_s : ℝ) + 1) := by ring_nf
  have hbase2 : ((n + ℓ n : ℕ) : ℝ) ≤ (n : ℝ) ^ (C_ℓ + 2) := by
    have hl := hℓ n hn
    have hcoeff : 1 + C_ℓ ≤ (n : ℝ) ^ (C_ℓ + 1) := by
      have h1 : 1 + C_ℓ ≤ Real.exp (C_ℓ + 1) := by
        have := Real.add_one_le_exp (C_ℓ + 1)
        linarith
      have h2 : Real.exp (C_ℓ + 1) ≤ (n : ℝ) ^ (C_ℓ + 1) := by
        rw [Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.2 (by nlinarith)
      exact h1.trans h2
    calc ((n + ℓ n : ℕ) : ℝ)
        = (n : ℝ) + (ℓ n : ℝ) := by push_cast; rfl
      _ ≤ (n : ℝ) + C_ℓ * Real.log (n : ℝ) := by linarith
      _ ≤ (n : ℝ) + C_ℓ * (n : ℝ) := by nlinarith
      _ = (1 + C_ℓ) * (n : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (C_ℓ + 1) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hcoeff (by linarith)
      _ = (n : ℝ) ^ (C_ℓ + 1 + 1) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (C_ℓ + 2) := by ring_nf
  have hf1 : (((c n).size + 1 : ℕ) : ℝ) ^ (6 * κ n) ≤
      (n : ℝ) ^ (6 * C_κ * (C_s + (d_s : ℝ) + 1) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    calc (((c n).size + 1 : ℕ) : ℝ) ^ ((6 * κ n : ℕ) : ℝ)
        ≤ ((n : ℝ) ^ (C_s + (d_s : ℝ) + 1)) ^ ((6 * κ n : ℕ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase1 (by positivity)
      _ = (n : ℝ) ^ ((C_s + (d_s : ℝ) + 1) * ((6 * κ n : ℕ) : ℝ)) :=
          (Real.rpow_mul hn_pos.le _ _).symm
      _ ≤ (n : ℝ) ^ (6 * C_κ * (C_s + (d_s : ℝ) + 1) * Real.log (n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          have hκn := hκ n hn
          push_cast
          nlinarith
  have hf2 : (((n + ℓ n : ℕ) : ℝ) ^ (ℓ n)) ≤
      (n : ℝ) ^ (C_ℓ * (C_ℓ + 2) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    calc ((n + ℓ n : ℕ) : ℝ) ^ ((ℓ n : ℕ) : ℝ)
        ≤ ((n : ℝ) ^ (C_ℓ + 2)) ^ ((ℓ n : ℕ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase2 (by positivity)
      _ = (n : ℝ) ^ ((C_ℓ + 2) * (ℓ n : ℝ)) :=
          (Real.rpow_mul hn_pos.le _ _).symm
      _ ≤ (n : ℝ) ^ (C_ℓ * (C_ℓ + 2) * Real.log (n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          have hℓn := hℓ n hn
          nlinarith
  calc (spdpRank ((c n).polynomial 0) (κ n) (ℓ n) : ℝ)
      ≤ (((c n).size + 1 : ℕ) : ℝ) ^ (6 * κ n) * (((n + ℓ n : ℕ) : ℝ) ^ (ℓ n)) := hnat
    _ ≤ (n : ℝ) ^ (6 * C_κ * (C_s + (d_s : ℝ) + 1) * Real.log (n : ℝ)) *
          (n : ℝ) ^ (C_ℓ * (C_ℓ + 2) * Real.log (n : ℝ)) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = (n : ℝ) ^ (6 * C_κ * (C_s + (d_s : ℝ) + 1) * Real.log (n : ℝ) +
          C_ℓ * (C_ℓ + 2) * Real.log (n : ℝ)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (A * Real.log (n : ℝ)) := by congr 1; simp only [A]; ring

/-- **Corollary (`cor:circuit-const-params`, `main.tex:1753-1759`)**: For constant `κ, ℓ = O(1)`
and polynomial circuit size `s = poly(n)`, `Γ_{κ,ℓ}(f̃) ≤ n ^ A` for all `n ≥ 2`. -/
theorem circuit_const_params {C_s d_s κ ℓ : ℕ}
    (c : ∀ n : ℕ, Circuit (arithSignature K) n 1)
    (hsize : ∀ n ≥ 2, (c n).size ≤ C_s * n ^ d_s) :
    ∃ A : ℕ, ∀ n ≥ 2, spdpRank ((c n).polynomial 0) κ ℓ ≤ n ^ A := by
  let e₁ : ℕ := C_s + d_s + 1
  let e₂ : ℕ := ℓ + 1
  refine ⟨6 * κ * e₁ + ℓ * e₂, fun n hn ↦ ?_⟩
  have hpow2 : ∀ m : ℕ, m + 1 ≤ n ^ (m + 1) := fun m ↦ by
    have h2m : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
    exact h2m.trans (Nat.pow_le_pow_left hn _)
  have hbase1 : (c n).size + 1 ≤ n ^ e₁ := by
    have hs := hsize n hn
    have h1 : 1 ≤ n ^ d_s := Nat.one_le_pow d_s n (by omega)
    calc (c n).size + 1 ≤ C_s * n ^ d_s + 1 := Nat.add_le_add_right hs 1
      _ ≤ (C_s + 1) * n ^ d_s := by nlinarith
      _ ≤ n ^ (C_s + 1) * n ^ d_s := Nat.mul_le_mul_right _ (hpow2 C_s)
      _ = n ^ e₁ := by rw [← pow_add]; congr 1; omega
  have hbase2_tight : n + ℓ ≤ n ^ e₂ := by
    induction ℓ with
    | zero => simp [e₂]
    | succ m ih =>
      have hm1 : 1 ≤ n ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      calc n + (m + 1) = (n + m) + 1 := by omega
        _ ≤ n ^ (m + 1) + n ^ (m + 1) := Nat.add_le_add ih hm1
        _ = 2 * n ^ (m + 1) := by ring
        _ ≤ n * n ^ (m + 1) := Nat.mul_le_mul_right _ hn
        _ = n ^ (m + 2) := by ring
  calc spdpRank ((c n).polynomial 0) κ ℓ
      ≤ ((c n).size + 1) ^ (6 * κ) * (n + ℓ).choose ℓ := spdpRank_circuit_le (c n) κ ℓ
    _ ≤ ((c n).size + 1) ^ (6 * κ) * (n + ℓ) ^ ℓ :=
        Nat.mul_le_mul_left _ (choose_add_le_pow n ℓ)
    _ ≤ (n ^ e₁) ^ (6 * κ) * (n ^ e₂) ^ ℓ :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase1 _) (Nat.pow_le_pow_left hbase2_tight _)
    _ = n ^ (e₁ * (6 * κ)) * n ^ (e₂ * ℓ) := by rw [← pow_mul, ← pow_mul]
    _ = n ^ (6 * κ * e₁ + ℓ * e₂) := by rw [← pow_add]; congr 1; ring

end CircuitBoundsField

/-! ### Section 9: High-order derivative rank lower bound for the permanent -/

section PermanentLowerBound

/-- The `n × n` permanent polynomial `Perm_n(X) = ∑_{π ∈ Sₙ} ∏_{i=1}^n x_{i, π(i)}` in variables
`Fin n × Fin n` (`lem:perm-high-order-der-rank`, `main.tex:1777-1781`). -/
noncomputable def permPoly (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) F :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) F).permanent

/-- Each permutation summand of `permPoly F n` is the squarefree monomial
`mlMonomial (univ.image fun i ↦ (π i, i))`. -/
private lemma prod_mvPolynomialX_eq_mlMonomial {F : Type*} [CommSemiring F] {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, (Matrix.mvPolynomialX (Fin n) (Fin n) F) (π i) i) =
      mlMonomial (Finset.univ.image fun i : Fin n ↦ (π i, i)) := by
  have hinj : Function.Injective (fun i : Fin n ↦ (π i, i)) := fun i j h ↦ (Prod.mk.inj h).2
  rw [mlMonomial_eq_prod, Finset.prod_image (fun i _ j _ h ↦ hinj h)]
  rfl

/-- `permPoly F n` is multilinear over any commutative semiring `F`. -/
theorem permPoly_isMultilinear (F : Type*) [CommSemiring F] (n : ℕ) :
    IsMultilinearPoly (permPoly F n) := by
  rw [isMultilinearPoly_iff, permPoly, Matrix.permanent]
  refine Submodule.sum_mem _ fun π _ ↦ ?_
  rw [prod_mvPolynomialX_eq_mlMonomial]
  exact mlMonomial_mem_restrictDegree _

/-- The diagonal derivative subset `S_R = {(i, i) : i ∈ R}` for `R ⊆ Fin n`. -/
def diagSet {n : ℕ} (R : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  R.image fun i ↦ (i, i)

private lemma card_diagSet {n : ℕ} (R : Finset (Fin n)) : (diagSet R).card = R.card :=
  Finset.card_image_of_injective R fun _ _ h ↦ (Prod.mk.inj h).1

/-- Diagonal monomial exponent `m_{R₀} = ∏_{i ∉ R₀} x_{i, i}`. -/
private noncomputable def diagComplExp {n : ℕ} (R₀ : Finset (Fin n)) :
    (Fin n × Fin n) →₀ ℕ :=
  subsetExponents (diagSet R₀ᶜ)

/-- Coefficient of the full diagonal monomial `∏ i, x_{i, i}` in `permPoly F n` equals `1`. -/
private lemma coeff_fullDiag_permPoly {F : Type*} [CommSemiring F] (n : ℕ) :
    (permPoly F n).coeff (subsetExponents (diagSet (Finset.univ : Finset (Fin n)))) = 1 := by
  rw [permPoly, Matrix.permanent, coeff_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [prod_mvPolynomialX_eq_mlMonomial, coeff_mlMonomial]
    have hEq : (Finset.univ.image fun i : Fin n ↦ ((1 : Equiv.Perm (Fin n)) i, i)) =
        diagSet Finset.univ := rfl
    rw [hEq, ite_eq_left rfl]
  · intro π _ hπ
    rw [prod_mvPolynomialX_eq_mlMonomial, coeff_mlMonomial]
    refine ite_eq_right fun h ↦ hπ ?_
    have hset := subsetExponents_injective h
    ext i
    have hmem : (π i, i) ∈ diagSet (Finset.univ : Finset (Fin n)) := by
      rw [← hset]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
    have h1 := (Prod.mk.inj hj).1
    have h2 := (Prod.mk.inj hj).2
    exact congrArg Fin.val (h1.symm.trans h2)
  · intro h1; exact (h1 (Finset.mem_univ 1)).elim

/-- Key monomial-isolation lemma (`main.tex:1851-1868`): for equal-sized subsets `R, R₀ ⊆ Fin n`,
the coefficient of `m_{R₀}` in `∂_{S_R} Perm_n` is `1` if `R = R₀` and `0` otherwise. -/
private lemma coeff_diagCompl_setPDeriv_permPoly {F : Type*} [CommSemiring F] {n : ℕ}
    {R R₀ : Finset (Fin n)} (hcard : R.card = R₀.card) :
    (setPDeriv (diagSet R) (permPoly F n)).coeff (diagComplExp R₀) =
      if R = R₀ then 1 else 0 := by
  rw [coeff_setPDeriv]
  split_ifs with hEq
  · subst hEq
    have hadd : diagComplExp R + subsetExponents (diagSet R) =
        subsetExponents (diagSet (Finset.univ : Finset (Fin n))) := by
      ext ⟨a, b⟩
      rw [Finsupp.add_apply, diagComplExp, subsetExponents_apply, subsetExponents_apply,
        subsetExponents_apply]
      by_cases hab : a = b
      · subst hab
        have hmem1 : (a, a) ∈ diagSet Rᶜ ↔ a ∉ R := by
          simp [diagSet]
        have hmem2 : (a, a) ∈ diagSet R ↔ a ∈ R := by
          simp [diagSet]
        have hmem3 : (a, a) ∈ diagSet (Finset.univ : Finset (Fin n)) := by
          simp [diagSet]
        by_cases ha : a ∈ R
        · simp [hmem1, hmem2, hmem3, ha]
        · simp [hmem1, hmem2, hmem3, ha]
      · have hn1 : (a, b) ∉ diagSet Rᶜ := by simp [diagSet, Ne.symm hab]
        have hn2 : (a, b) ∉ diagSet R := by simp [diagSet, Ne.symm hab]
        have hn3 : (a, b) ∉ diagSet (Finset.univ : Finset (Fin n)) := by
          simp [diagSet, hab]
        simp [hn1, hn2, hn3]
    have hprod : (∏ p ∈ diagSet R, ((diagComplExp R p + 1 : ℕ) : F)) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have hnot : (i, i) ∉ diagSet Rᶜ := by
        simp [diagSet, hi]
      simp [diagComplExp, subsetExponents_apply, hnot]
    rw [hadd, coeff_fullDiag_permPoly, hprod, mul_one]
  · have hnotSub : ¬ R ⊆ R₀ := fun hsub ↦ hEq (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    obtain ⟨i₀, hi₀R, hi₀R₀⟩ := Finset.not_subset.1 hnotSub
    have h2 : (diagComplExp R₀ + subsetExponents (diagSet R)) (i₀, i₀) = 2 := by
      rw [Finsupp.add_apply, diagComplExp, subsetExponents_apply, subsetExponents_apply]
      have hm1 : (i₀, i₀) ∈ diagSet R₀ᶜ := Finset.mem_image.2 ⟨i₀, Finset.mem_compl.2 hi₀R₀, rfl⟩
      have hm2 : (i₀, i₀) ∈ diagSet R := Finset.mem_image.2 ⟨i₀, hi₀R, rfl⟩
      simp [hm1, hm2]
    have hcoeff0 : (permPoly F n).coeff (diagComplExp R₀ + subsetExponents (diagSet R)) = 0 := by
      by_contra hne
      have hml := isMultilinearPoly_iff.1 (permPoly_isMultilinear F n)
      have hle := (mem_restrictDegree _ _ _).1 hml _ (mem_support_iff.2 hne) (i₀, i₀)
      omega
    rw [hcoeff0, zero_mul]

/-- The `choose n κ` diagonal derivatives `{∂_{S_R} Perm_n : |R| = κ}` are linearly independent
over any field `F` (`main.tex:1869-1879`). -/
theorem linearIndependent_diag_setPDeriv_permPoly (F : Type*) [Field F] (n κ : ℕ) :
    LinearIndependent F
      (fun R : { R : Finset (Fin n) // R.card = κ } ↦ setPDeriv (diagSet R.1) (permPoly F n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc R₀
  have h0 := congrArg (fun q : MvPolynomial (Fin n × Fin n) F ↦ q.coeff (diagComplExp R₀.1)) hc
  simp only [coeff_sum, coeff_smul, smul_eq_mul] at h0
  rw [show (0 : MvPolynomial (Fin n × Fin n) F).coeff (diagComplExp R₀.1) = 0 from rfl] at h0
  rw [Finset.sum_eq_single R₀] at h0
  · have h1 := coeff_diagCompl_setPDeriv_permPoly (F := F) (R := R₀.1) (R₀ := R₀.1) rfl
    simp only [↓reduceIte] at h1
    simpa [h1] using h0
  · intro R _ hne
    have h0' := coeff_diagCompl_setPDeriv_permPoly (F := F) (R := R.1) (R₀ := R₀.1)
      (R.2.trans R₀.2.symm)
    have hneVal : R.1 ≠ R₀.1 := fun h ↦ hne (Subtype.ext h)
    simp only [hneVal, ↓reduceIte] at h0'
    simp [h0']
  · intro hR₀; exact (hR₀ (Finset.mem_univ R₀)).elim

/-- **General high-order derivative rank lower bound for the permanent**: for every field `F`,
`n : ℕ`, and `κ : ℕ`, `n.choose κ ≤ Γ_{κ,0}(Perm_n)`. -/
theorem perm_high_order_der_rank_general (F : Type*) [Field F] (n κ : ℕ) :
    n.choose κ ≤ spdpRank (permPoly F n) κ 0 := by
  rw [spdpRank_eq_finrank_spdpSpace, spdpSpace_ell_zero_of_multilinear (permPoly_isMultilinear F n)]
  let f : { R : Finset (Fin n) // R.card = κ } → MvPolynomial (Fin n × Fin n) F :=
    fun R ↦ setPDeriv (diagSet R.1) (permPoly F n)
  have hle : Submodule.span F (Set.range f) ≤
      Submodule.span F (Set.range fun S : { S : Finset (Fin n × Fin n) // S.card = κ } ↦
        setPDeriv S.1 (permPoly F n)) := by
    rw [Submodule.span_le]
    rintro _ ⟨R, rfl⟩
    exact Submodule.subset_span ⟨⟨diagSet R.1, (card_diagSet R.1).trans R.2⟩, rfl⟩
  have hfin : Module.Finite F
      (Submodule.span F (Set.range fun S : { S : Finset (Fin n × Fin n) // S.card = κ } ↦
        setPDeriv S.1 (permPoly F n))) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have hcard : Fintype.card { R : Finset (Fin n) // R.card = κ } = n.choose κ := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun R : Finset (Fin n) ↦ R.card = κ) =
        Finset.powersetCard κ (Finset.univ : Finset (Fin n)) := by
      ext R
      simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc n.choose κ
      = Fintype.card { R : Finset (Fin n) // R.card = κ } := hcard.symm
    _ = Module.finrank F (Submodule.span F (Set.range f)) :=
        (finrank_span_eq_card (linearIndependent_diag_setPDeriv_permPoly F n κ)).symm
    _ ≤ Module.finrank F
          (Submodule.span F (Set.range fun S : { S : Finset (Fin n × Fin n) // S.card = κ } ↦
            setPDeriv S.1 (permPoly F n))) :=
        Submodule.finrank_mono hle

/-- **Lemma (`lem:perm-high-order-der-rank`, `main.tex:1775-1786`)**: For `κ = ⌊n/2⌋` and `ℓ = 0`,
`Γ_{κ,0}(Perm_n) ≥ choose(n, κ)` over every field `F`. -/
theorem perm_high_order_der_rank (F : Type*) [Field F] (n : ℕ) :
    n.choose (n / 2) ≤ spdpRank (permPoly F n) (n / 2) 0 :=
  perm_high_order_der_rank_general F n (n / 2)

/-- Unquotiented SPD rank form of `lem:perm-high-order-der-rank`. -/
theorem stdSPDPRank_perm_ge (F : Type*) [Field F] (n κ : ℕ) :
    n.choose κ ≤ stdSPDPRank (permPoly F n) κ 0 :=
  (perm_high_order_der_rank_general F n κ).trans (spdpRank_le_stdSPDPRank _ κ 0)

/-- Equivalence with `Cslib.Circuits.Arithmetic.genericMatrix F n`: the permanent of the canonical
`Fin (n * n)` generic matrix has SPDP rank at least `n.choose (n / 2)` at `(⌊n/2⌋, 0)`. -/
theorem perm_genericMatrix_high_order_der_rank (F : Type*) [Field F] (n : ℕ) :
    n.choose (n / 2) ≤
      spdpRank (Cslib.Circuits.Arithmetic.genericMatrix F n).permanent (n / 2) 0 := by
  have hperm : (Cslib.Circuits.Arithmetic.genericMatrix F n).permanent =
      rename finProdFinEquiv (permPoly F n) := by
    rw [Cslib.Circuits.Arithmetic.genericMatrix_eq_map_rename, permPoly,
      Matrix.permanent, Matrix.permanent, map_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [map_prod]
    rfl
  rw [hperm, spdpRank_eq_finrank_spdpSpace]
  have hmap : (spdpSpace (permPoly F n) (n / 2) 0).map (rename finProdFinEquiv).toLinearMap =
      spdpSpace (rename finProdFinEquiv (permPoly F n)) (n / 2) 0 := by
    rw [spdpSpace_eq_span, spdpSpace_eq_span, Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      refine ⟨⟨r.derivSet.map finProdFinEquiv.toEmbedding, by simp [r.derivCard],
        r.shiftSet.map finProdFinEquiv.toEmbedding, by simp [r.shiftCard]⟩, ?_⟩
      change _ = rename finProdFinEquiv (spdpGen (permPoly F n) r)
      rw [spdpGen_eq, spdpGen_eq, ← multilinearReduce_rename finProdFinEquiv]
      congr 1
      rw [map_mul, rename_mlMonomial, ← setPDeriv_rename finProdFinEquiv.injective]
    · rintro ⟨r, rfl⟩
      let r' : SPDPRowIdx (Fin n × Fin n) (n / 2) 0 :=
        ⟨r.derivSet.map finProdFinEquiv.symm.toEmbedding, by simp [r.derivCard],
         r.shiftSet.map finProdFinEquiv.symm.toEmbedding, by simp [r.shiftCard]⟩
      refine ⟨spdpGen (permPoly F n) r', ⟨r', rfl⟩, ?_⟩
      change rename finProdFinEquiv (spdpGen (permPoly F n) r') = _
      rw [spdpGen_eq, spdpGen_eq, ← multilinearReduce_rename finProdFinEquiv]
      congr 1
      rw [map_mul, rename_mlMonomial, ← setPDeriv_rename finProdFinEquiv.injective]
      have hd : (r'.derivSet.map ⟨⇑finProdFinEquiv, finProdFinEquiv.injective⟩) = r.derivSet := by
        ext x
        simp only [r', Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
            have : z = x := by rw [← hyx, ← hzy, finProdFinEquiv.apply_symm_apply]
            rwa [← this],
          fun hx ↦ ⟨finProdFinEquiv.symm x, ⟨x, hx, rfl⟩, finProdFinEquiv.apply_symm_apply x⟩⟩
      have hs : r'.shiftSet.map finProdFinEquiv.toEmbedding = r.shiftSet := by
        ext x
        simp only [r', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
            have : z = x := by rw [← hyx, ← hzy, finProdFinEquiv.apply_symm_apply]
            rwa [← this],
          fun hx ↦ ⟨finProdFinEquiv.symm x, ⟨x, hx, rfl⟩, finProdFinEquiv.apply_symm_apply x⟩⟩
      rw [hd, hs]
  rw [← hmap,
    ((Submodule.equivMapOfInjective (rename finProdFinEquiv).toLinearMap
      (rename_injective _ finProdFinEquiv.injective) _).finrank_eq).symm,
    ← spdpRank_eq_finrank_spdpSpace]
  exact perm_high_order_der_rank F n

end PermanentLowerBound

end Papers.arxiv_2512_20729
