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

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Quantum Circuits, Circuit Notation Equivalences, and Qubit Venting

This module builds an adaptive quantum circuit model directly on top of
`Cslib.Quantum.Qubits`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, and
`Cslib.Quantum.Gate.{not, pauliZ, hadamard, cnot, toffoli}`, supporting mid-circuit
`X`-basis measurement and reset ("venting") with classically controlled subsequent operations.

It formalizes:
* Figure 1 (`main.tex`, lines 182–195): bit-inverted controls (`Z ⊕ b`) and parity controls (`ZZ`).
* Section 2.2 (`main.tex`, lines 232–236): venting of a `Z`-redundant qubit via `X`-basis
  measurement and reset, yielding uniform 50/50 outcomes and an exact phase kickback `Z_q^m`.
* Section 2.3 (`main.tex`, lines 274–276): the phase-kickback identity
  `Z_q · CX_{c → q} · Z_q · CX_{c → q} = Z_c`.
* A linearity bridge lifting exact basis-state evaluations of an adaptive circuit to full
  quantum superpositions (with uniform measurement distribution and exact unitary post-measurement
  states).

## Main definitions

* `Papers.arxiv_2507_23079.BasicGate`: elementary `{X, Z, H, CNOT, Toffoli}` gates with built-in
  wire distinctness proofs, denoting `Cslib.Quantum.PlacedGate`.
* `Papers.arxiv_2507_23079.AdaptiveCircuit`: adaptive quantum circuits with unitary blocks,
  `X`-basis measurement-and-reset (`ventX`), and classically controlled sequential composition
  (`bind`).
* `Papers.arxiv_2507_23079.AdaptiveCircuit.evalBranch`: Kraus linear map for a fixed measurement
  outcome record.
* `Papers.arxiv_2507_23079.AdaptiveCircuit.outcomePMF`,
  `Papers.arxiv_2507_23079.AdaptiveCircuit.postState`: exact Born-rule outcome distribution and
  normalized post-measurement state.
* `Papers.arxiv_2507_23079.AdaptiveCircuit.toffoliCountAlong`: exact Toffoli gate count along a
  measurement branch.
* `Papers.arxiv_2507_23079.IsZRedundant`: `Z`-redundancy of a qubit in a quantum state.

## Main results

* `Papers.arxiv_2507_23079.evalGates_phaseKickback`:
  `Z_q · CX_{c → q} · Z_q · CX_{c → q} = Z_c`.
* `Papers.arxiv_2507_23079.ventStep_zRedundant`: venting a `Z`-redundant qubit yields uniform
  50/50 outcomes and deletes the qubit up to a conditional `Z` phase flip.
* `Papers.arxiv_2507_23079.AdaptiveCircuit.sum_norm_sq_evalBranch`: completeness of Kraus
  branches (`∑ out, ‖evalBranch C out ψ‖ ^ 2 = ‖ψ‖ ^ 2`).
* `Papers.arxiv_2507_23079.AdaptiveCircuit.correct_of_basis_action`: linearity bridge from
  basis-state evaluation to uniform outcome distribution and coherent unitary action on arbitrary
  superpositions.
-/

public section

namespace Papers.arxiv_2507_23079

open Cslib.Quantum Finset

/-! ### Elementary gates over `{X, Z, H, CNOT, Toffoli}` -/

/-- Elementary quantum gates on an `N`-qubit register from the `{X, Z, H, CNOT, Toffoli}` gate set,
carrying wire-distinctness proofs so every gate denotes a valid `Cslib.Quantum.PlacedGate N`. -/
inductive BasicGate (N : ℕ) where
  /-- Single-qubit Pauli-`X` (NOT) gate. -/
  | pauliX (t : Fin N)
  /-- Single-qubit Pauli-`Z` phase-flip gate. -/
  | pauliZ (t : Fin N)
  /-- Single-qubit Hadamard gate. -/
  | hadamard (t : Fin N)
  /-- Two-qubit CNOT gate with control `c` and target `t`. -/
  | cnot (c t : Fin N) (h : c ≠ t)
  /-- Three-qubit Toffoli (CCX) gate with controls `c₁, c₂` and target `t`. -/
  | toffoli (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)

namespace BasicGate

/-- Indicator of whether a `BasicGate` is a Toffoli gate. -/
def isToffoli {N : ℕ} : BasicGate N → Bool
  | .toffoli _ _ _ _ _ _ => true
  | _ => false

@[simp] theorem isToffoli_pauliX {N : ℕ} (t : Fin N) : (pauliX t).isToffoli = false := by rfl
@[simp] theorem isToffoli_pauliZ {N : ℕ} (t : Fin N) : (pauliZ t).isToffoli = false := by rfl
@[simp] theorem isToffoli_hadamard {N : ℕ} (t : Fin N) : (hadamard t).isToffoli = false := by rfl
@[simp] theorem isToffoli_cnot {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (cnot c t h).isToffoli = false := by rfl
@[simp] theorem isToffoli_toffoli {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : (toffoli c₁ c₂ t h₁₂ h₁t h₂t).isToffoli = true := by rfl

/-- Single-qubit wire embedding `Fin 1 ↪ Fin N`. -/
def emb1 {N : ℕ} (t : Fin N) : Fin 1 ↪ Fin N :=
  ⟨![t], fun i j _ => Subsingleton.elim i j⟩

/-- Two-qubit wire embedding `Fin 2 ↪ Fin N`. -/
def emb2 {N : ℕ} (c t : Fin N) (h : c ≠ t) : Fin 2 ↪ Fin N :=
  ⟨![c, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij.symm h
    · rfl⟩

/-- Three-qubit wire embedding `Fin 3 ↪ Fin N`. -/
def emb3 {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    Fin 3 ↪ Fin N :=
  ⟨![c₁, c₂, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h₁₂
    · exact absurd hij h₁t
    · exact absurd hij.symm h₁₂
    · rfl
    · exact absurd hij h₂t
    · exact absurd hij.symm h₁t
    · exact absurd hij.symm h₂t
    · rfl⟩

/-- The canonical `Cslib.Quantum.PlacedGate N` denoted by a `BasicGate N`. -/
noncomputable def toPlacedGate {N : ℕ} : BasicGate N → PlacedGate N
  | .pauliX t => ⟨1, Gate.not, emb1 t⟩
  | .pauliZ t => ⟨1, Gate.pauliZ, emb1 t⟩
  | .hadamard t => ⟨1, Gate.hadamard, emb1 t⟩
  | .cnot c t h => ⟨2, Gate.cnot, emb2 c t h⟩
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t => ⟨3, Gate.toffoli, emb3 c₁ c₂ t h₁₂ h₁t h₂t⟩

/-- The `{X, Z, H, CNOT, Toffoli}` gate set inside `Σ k, Cslib.Quantum.Gate k`. -/
noncomputable def cliffordToffoliGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.not⟩, ⟨1, Gate.pauliZ⟩, ⟨1, Gate.hadamard⟩, ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩}

/-- Every `BasicGate` lies in `cliffordToffoliGateSet`. -/
theorem toPlacedGate_mem_gateSet {N : ℕ} (g : BasicGate N) :
    ⟨g.toPlacedGate.arity, g.toPlacedGate.gate⟩ ∈ cliffordToffoliGateSet := by
  cases g <;> simp [toPlacedGate, cliffordToffoliGateSet]

/-- Action of `BasicGate.pauliX` on a computational basis state `|x⟩`. -/
theorem eval_pauliX_ket {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    (BasicGate.pauliX t).toPlacedGate.eval (ket x) =
      ket (Function.update x t (!x t)) := by
  change (PlacedGate.mk 1 (Gate.ofPerm _) (emb1 t)).eval (ket x) = _
  refine (PlacedGate.eval_ofPerm_ket_of_update _ (emb1 t) 0 (fun z => !z 0) (fun z => ?_) x).trans
    ?_
  · funext i
    rw [Subsingleton.elim i 0, Function.update_self]
    rfl
  · rfl

/-- Action of `BasicGate.cnot` on a computational basis state `|x⟩`. -/
theorem eval_cnot_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (x : Fin N → Bool) :
    (BasicGate.cnot c t h).toPlacedGate.eval (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  change (PlacedGate.mk 2 (Gate.ofPerm _) (emb2 c t h)).eval (ket x) = _
  exact PlacedGate.eval_ofPerm_ket_of_update _ (emb2 c t h) 1 (fun z => z 1 ^^ z 0)
    (fun _ => rfl) x

/-- Action of `BasicGate.toffoli` on a computational basis state `|x⟩`. -/
theorem eval_toffoli_ket {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (x : Fin N → Bool) :
    (BasicGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t).toPlacedGate.eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  change (PlacedGate.mk 3 (Gate.ofPerm _) (emb3 c₁ c₂ t h₁₂ h₁t h₂t)).eval (ket x) = _
  exact PlacedGate.eval_ofPerm_ket_of_update _ (emb3 c₁ c₂ t h₁₂ h₁t h₂t) 2
    (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x

private theorem emb1_agree_iff {N : ℕ} (t : Fin N) (y x : Fin N → Bool) :
    (∀ j, (¬∃ i, emb1 t i = j) → y j = x j) ↔ ∀ j ≠ t, y j = x j := by
  refine forall_congr' fun j => ⟨fun h hj => h ?_, fun h hj => h ?_⟩
  · rintro ⟨i, rfl⟩
    exact hj (by rw [Subsingleton.elim i 0]; rfl)
  · rintro rfl
    exact hj ⟨0, rfl⟩

private theorem emb1_zero {N : ℕ} (t : Fin N) : emb1 t 0 = t := rfl

/-- Action of `BasicGate.pauliZ` on a computational basis state `|x⟩`. -/
theorem eval_pauliZ_ket {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    (BasicGate.pauliZ t).toPlacedGate.eval (ket x) =
      (if x t then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i, emb1 t i = j) → y j = x j then
      (Gate.pauliZ : Matrix _ _ ℂ) (y ∘ emb1 t) (x ∘ emb1 t) else 0) = _
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Gate.pauliZ_apply]
  by_cases hagree : ∀ j ≠ t, y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((emb1_agree_iff t y x).mpr hagree))]
    have hyx : y = x ↔ y t = x t := by
      refine ⟨fun h => congrFun h t, fun ht => funext fun j => ?_⟩
      by_cases hj : j = t
      · subst hj; exact ht
      · exact hagree j hj
    simp only [Function.comp_apply, emb1_zero, hyx]
    by_cases ht : y t = x t <;> simp [ht]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (emb1_agree_iff t y x).mp hagree))]
    have hne : y ≠ x := fun h => hagree (fun j _ => congrFun h j)
    simp [hne]

/-- Action of `BasicGate.hadamard` on a computational basis state `|x⟩`. -/
theorem eval_hadamard_ket {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    (BasicGate.hadamard t).toPlacedGate.eval (ket x) =
      ∑ b : Bool, ((if x t && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update x t b) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i, emb1 t i = j) → y j = x j then
      (Gate.hadamard : Matrix _ _ ℂ) (y ∘ emb1 t) (x ∘ emb1 t) else 0) = _
  rw [Fintype.sum_bool]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Function.eq_update_iff]
  by_cases hagree : ∀ j ≠ t, y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((emb1_agree_iff t y x).mpr hagree)),
      Gate.hadamard_apply]
    simp only [Function.comp_apply, emb1_zero, iff_true_intro hagree, and_true]
    rcases Bool.eq_false_or_eq_true (y t) with hy | hy <;>
      rcases Bool.eq_false_or_eq_true (x t) with hx | hx <;> simp [hy, hx]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (emb1_agree_iff t y x).mp hagree))]
    simp only [hagree, and_false, ↓reduceIte, add_zero]

end BasicGate

/-! ### Unitary gate lists and circuit identities -/

/-- Exact number of Toffoli gates in a gate list. -/
def gateListToffoliCount {N : ℕ} (C : List (BasicGate N)) : ℕ :=
  C.countP BasicGate.isToffoli

@[simp]
theorem gateListToffoliCount_nil {N : ℕ} : gateListToffoliCount ([] : List (BasicGate N)) = 0 := by
  rfl

@[simp]
theorem gateListToffoliCount_cons {N : ℕ} (g : BasicGate N) (C : List (BasicGate N)) :
    gateListToffoliCount (g :: C) = (if g.isToffoli then 1 else 0) + gateListToffoliCount C := by
  simp only [gateListToffoliCount, List.countP_cons]
  cases g.isToffoli <;> omega

@[simp]
theorem gateListToffoliCount_append {N : ℕ} (C D : List (BasicGate N)) :
    gateListToffoliCount (C ++ D) = gateListToffoliCount C + gateListToffoliCount D :=
  List.countP_append

/-- Compile a `List (BasicGate N)` to a `Cslib.Quantum.Circuit N`. -/
noncomputable def toCircuit {N : ℕ} (C : List (BasicGate N)) : Circuit N :=
  C.map BasicGate.toPlacedGate

/-- Every compiled gate list lies over `{X, Z, H, CNOT, Toffoli}`. -/
theorem isOver_toCircuit {N : ℕ} (C : List (BasicGate N)) :
    Circuit.IsOver BasicGate.cliffordToffoliGateSet (toCircuit C) := by
  intro g hg
  rw [toCircuit, List.mem_map] at hg
  obtain ⟨b, _, rfl⟩ := hg
  exact b.toPlacedGate_mem_gateSet

/-- Unitary action of a `List (BasicGate N)` on `Qubits N`, via `Cslib.Quantum.Circuit.eval`. -/
noncomputable def evalGates {N : ℕ} (C : List (BasicGate N)) : Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  Circuit.eval (toCircuit C)

@[simp]
theorem evalGates_nil {N : ℕ} (ψ : Qubits N) : evalGates ([] : List (BasicGate N)) ψ = ψ :=
  Circuit.eval_nil ψ

@[simp]
theorem evalGates_cons {N : ℕ} (g : BasicGate N) (C : List (BasicGate N)) (ψ : Qubits N) :
    evalGates (g :: C) ψ = evalGates C (g.toPlacedGate.eval ψ) :=
  Circuit.eval_cons g.toPlacedGate (toCircuit C) ψ

theorem evalGates_append {N : ℕ} (C D : List (BasicGate N)) (ψ : Qubits N) :
    evalGates (C ++ D) ψ = evalGates D (evalGates C ψ) := by
  simp only [evalGates, toCircuit, List.map_append, Circuit.eval_append]

/-- Two `ℂ`-linear maps on `Qubits N` that agree on all computational basis states `ket x` are
equal on all states `ψ : Qubits N`. -/
theorem linearMap_ext_ket {N : ℕ} {f g : Qubits N →ₗ[ℂ] Qubits N}
    (h : ∀ x : Fin N → Bool, f (ket x) = g (ket x)) (ψ : Qubits N) :
    f ψ = g ψ := by
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, h x]

/-- **Phase-kickback identity** (`main.tex`, lines 274–276):
applying `Z_q`, then `CX_{c → q}`, then `Z_q`, then `CX_{c → q}` is equivalent on all quantum
states `ψ : Qubits N` to applying `Z_c`. -/
theorem evalGates_phaseKickback {N : ℕ} (c q : Fin N) (h : c ≠ q) (ψ : Qubits N) :
    evalGates [BasicGate.pauliZ q, BasicGate.cnot c q h,
      BasicGate.pauliZ q, BasicGate.cnot c q h] ψ =
      evalGates [BasicGate.pauliZ c] ψ := by
  refine linearMap_ext_ket (f := (evalGates _).toLinearMap) (g := (evalGates _).toLinearMap)
    (fun x => ?_) ψ
  change evalGates [BasicGate.pauliZ q, BasicGate.cnot c q h,
      BasicGate.pauliZ q, BasicGate.cnot c q h] (ket x) =
      evalGates [BasicGate.pauliZ c] (ket x)
  simp only [evalGates_cons, evalGates_nil, BasicGate.eval_pauliZ_ket, map_smul,
    BasicGate.eval_cnot_ket, Function.update_self, Function.update_of_ne h, Function.update_idem,
    smul_smul]
  have hcancel : Function.update x q ((x q ^^ x c) ^^ x c) = x := by
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [hi]
  rw [hcancel]
  cases x c <;> cases x q <;> simp

/-- **Bit-inverted control equivalence** (Figure 1, left; `main.tex`, line 187):
conjugating the first control of a Toffoli gate by `X^b` flips the target iff
`(x c₁ ⊕ b) ∧ x c₂`. -/
theorem evalGates_bitInvertedToffoli_ket {N : ℕ} (b : Bool) (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin N → Bool) :
    evalGates ((if b then [BasicGate.pauliX c₁] else []) ++
      [BasicGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t] ++
      (if b then [BasicGate.pauliX c₁] else [])) (ket x) =
      ket (Function.update x t (x t ^^ ((x c₁ ^^ b) && x c₂))) := by
  cases b
  · simp [BasicGate.eval_toffoli_ket]
  · simp only [↓reduceIte, List.cons_append, List.nil_append, evalGates_cons, evalGates_nil,
      BasicGate.eval_pauliX_ket, BasicGate.eval_toffoli_ket]
    congr 1
    funext i
    by_cases hit : i = t
    · subst hit
      simp [h₁t, h₁t.symm, h₁₂.symm]
    · by_cases hic : i = c₁
      · subst hic
        simp [hit]
      · simp [hit, hic]

/-- **Parity-control (`ZZ`) equivalence** (Figure 1, middle; `main.tex`, lines 188–190):
conjugating a control wire `c₁` by `CNOT(a → c₁)` controls the Toffoli on the parity `x a ⊕ x c₁`
while restoring `c₁` and `a`. -/
theorem evalGates_parityControlToffoli_ket {N : ℕ} (a c₁ c₂ t : Fin N)
    (ha₁ : a ≠ c₁) (hat : a ≠ t)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin N → Bool) :
    evalGates [BasicGate.cnot a c₁ ha₁, BasicGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t,
      BasicGate.cnot a c₁ ha₁] (ket x) =
      ket (Function.update x t (x t ^^ ((x c₁ ^^ x a) && x c₂))) := by
  simp only [evalGates_cons, evalGates_nil, BasicGate.eval_cnot_ket, BasicGate.eval_toffoli_ket]
  congr 1
  funext i
  by_cases hit : i = t
  · subst hit
    simp [h₁t, h₁t.symm, h₁₂.symm]
  · by_cases hic : i = c₁
    · subst hic
      simp [hit, ha₁, hat]
    · simp [hit, hic]

/-! ### Single-qubit `X`-basis measurement and reset ("venting") -/

/-- Computational-basis projection onto outcome `b` on qubit `q`. -/
noncomputable def projQubit {N : ℕ} (q : Fin N) (b : Bool) : Qubits N →ₗ[ℂ] Qubits N where
  toFun ψ := WithLp.toLp 2 fun x => if x q = b then ψ.ofLp x else 0
  map_add' ψ φ := by
    ext x
    by_cases h : x q = b <;> simp [h]
  map_smul' c ψ := by
    ext x
    by_cases h : x q = b <;> simp [h]

@[simp]
theorem projQubit_apply {N : ℕ} (q : Fin N) (b : Bool) (ψ : Qubits N) (x : Fin N → Bool) :
    (projQubit q b ψ).ofLp x = if x q = b then ψ.ofLp x else 0 := by
  rfl

/-- Orthogonality of the two computational-basis projections on qubit `q`. -/
theorem norm_sq_projQubit_add {N : ℕ} (q : Fin N) (ψ : Qubits N) :
    ‖projQubit q false ψ‖ ^ 2 + ‖projQubit q true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hx : x q <;> simp [hx]

/-- One Kraus branch of **venting** qubit `q` (`X`-basis measurement with outcome `b`, followed by
reset to `|0⟩` via `X` when `b = true`):
`ventStep q b ψ = X_q^b (P_{q = b} (H_q ψ))`. -/
noncomputable def ventStep {N : ℕ} (q : Fin N) (b : Bool) : Qubits N →ₗ[ℂ] Qubits N :=
  (if b then (BasicGate.pauliX q).toPlacedGate.eval.toLinearMap else LinearMap.id).comp
    ((projQubit q b).comp (BasicGate.hadamard q).toPlacedGate.eval.toLinearMap)

/-- Completeness of the two venting branches: their squared norms sum to `‖ψ‖ ^ 2`. -/
theorem norm_sq_ventStep_add {N : ℕ} (q : Fin N) (ψ : Qubits N) :
    ‖ventStep q false ψ‖ ^ 2 + ‖ventStep q true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h0 : ‖ventStep q false ψ‖ =
      ‖projQubit q false ((BasicGate.hadamard q).toPlacedGate.eval ψ)‖ := rfl
  have h1 : ‖ventStep q true ψ‖ =
      ‖projQubit q true ((BasicGate.hadamard q).toPlacedGate.eval ψ)‖ := by
    change ‖(BasicGate.pauliX q).toPlacedGate.eval
      (projQubit q true ((BasicGate.hadamard q).toPlacedGate.eval ψ))‖ = _
    exact LinearIsometryEquiv.norm_map _ _
  rw [h0, h1, norm_sq_projQubit_add, LinearIsometryEquiv.norm_map]

/-- Exact action of `ventStep q b` on a computational basis state `|x⟩`:
resets qubit `q` to `false` with amplitude `(1 / √2) · (-1)^(b ∧ x q)`. -/
theorem ventStep_ket {N : ℕ} (q : Fin N) (b : Bool) (x : Fin N → Bool) :
    ventStep q b (ket x) =
      (((if b && x q then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update x q false)) := by
  have hne_upd : Function.update x q true ≠ Function.update x q false := fun h => by
    have := congrFun h q
    simp at this
  have hproj : projQubit q b ((BasicGate.hadamard q).toPlacedGate.eval (ket x)) =
      (((if x q && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update x q b)) := by
    rw [BasicGate.eval_hadamard_ket, map_sum, Fintype.sum_bool]
    ext y
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, projQubit_apply,
      map_smul, ket_apply, smul_eq_mul]
    cases b
    · by_cases hyf : y = Function.update x q false
      · subst hyf
        simp [hne_upd.symm]
      · by_cases hyt : y = Function.update x q true
        · subst hyt
          simp [hne_upd]
        · simp [hyf, hyt]
    · by_cases hyt : y = Function.update x q true
      · subst hyt
        simp [hne_upd]
      · by_cases hyf : y = Function.update x q false
        · subst hyf
          simp [hne_upd.symm]
        · simp [hyf, hyt]
  have hcomm : (b && x q) = (x q && b) := Bool.and_comm b (x q)
  cases b
  · simpa [ventStep, hcomm] using hproj
  · change (BasicGate.pauliX q).toPlacedGate.eval
      (projQubit q true ((BasicGate.hadamard q).toPlacedGate.eval (ket x))) = _
    rw [hproj, map_smul, BasicGate.eval_pauliX_ket, Function.update_self, Function.update_idem,
      Bool.not_true, hcomm]

/-- Qubit `q` is **`Z`-redundant** in state `ψ` (`main.tex`, line 232) with functional value `f`
if `f` does not depend on qubit `q` and every computational basis state in the support of `ψ`
satisfies `x q = f x`. -/
def IsZRedundant {N : ℕ} (ψ : Qubits N) (q : Fin N) (f : (Fin N → Bool) → Bool) : Prop :=
  (∀ x, f (Function.update x q false) = f x) ∧ ∀ x, ψ.ofLp x ≠ 0 → x q = f x

/-- **Venting a `Z`-redundant qubit** (`main.tex`, lines 232–236):
if qubit `q` is `Z`-redundant in `ψ` with value `f`, then measuring `q` in the `X` basis and
resetting it to `|0⟩` produces each outcome `b ∈ {false, true}` with exact probability
`(1 / 2) ‖ψ‖ ^ 2`, leaving the qubit reset to `|0⟩` and multiplying each basis component by
`(-1)^(b ∧ f x)` (no phase change for `b = false`, and phase `Z_q` before deletion for `b = true`).
-/
theorem ventStep_zRedundant {N : ℕ} (ψ : Qubits N) (q : Fin N) (f : (Fin N → Bool) → Bool)
    (hred : IsZRedundant ψ q f) (b : Bool) :
    ventStep q b ψ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ∑ x : Fin N → Bool,
          (ψ.ofLp x * (if b && f x then (-1 : ℂ) else 1)) • ket (Function.update x q false) ∧
      ‖ventStep q b ψ‖ ^ 2 = (1 / 2 : ℝ) * ‖ψ‖ ^ 2 := by
  have hvec : ventStep q b ψ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ∑ x : Fin N → Bool,
          (ψ.ofLp x * (if b && f x then (-1 : ℂ) else 1)) • ket (Function.update x q false) := by
    conv_lhs => rw [← sum_smul_ket ψ]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, ventStep_ket, smul_smul, smul_smul]
    by_cases hx : ψ.ofLp x = 0
    · simp [hx]
    · rw [hred.2 x hx]
      congr 1
      ring
  refine ⟨hvec, ?_⟩
  rw [hvec, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set v : Qubits N :=
    ∑ x : Fin N → Bool,
      (ψ.ofLp x * (if b && f x then (-1 : ℂ) else 1)) • ket (Function.update x q false)
  have hv_norm : ‖v‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hf_upd (x : Fin N → Bool) (c : Bool) : f (Function.update x q c) = f x := by
      rw [← hred.1 (Function.update x q c), Function.update_idem, hred.1 x]
    let σ : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x q (x q ^^ f x)
    have hσ_inv : Function.Involutive σ := fun x => by
      funext i
      by_cases hi : i = q
      · subst hi
        simp only [σ, Function.update_self, hf_upd]
        cases x i <;> cases f x <;> rfl
      · simp [σ, hi]
    have hcoeff (y : Fin N → Bool) : ‖v.ofLp y‖ ^ 2 = ‖ψ.ofLp (σ y)‖ ^ 2 := by
      have hsum : v.ofLp y = ∑ x : Fin N → Bool,
          if y = Function.update x q false then
            ψ.ofLp x * (if b && f x then (-1 : ℂ) else 1)
          else 0 := by
        simp only [v, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [hsum]
      by_cases hyq : y q = false
      · have hσy : σ y = Function.update y q (f y) := by
          simp [σ, hyq]
        have hsingle : (∑ x : Fin N → Bool,
            if y = Function.update x q false then
              ψ.ofLp x * (if b && f x then (-1 : ℂ) else 1)
            else 0) = ψ.ofLp (σ y) * (if b && f y then (-1 : ℂ) else 1) := by
          rw [Finset.sum_eq_single (σ y)]
          · have hupd : Function.update (σ y) q false = y := by
              funext i
              by_cases hi : i = q
              · subst hi; simp [hyq]
              · simp [σ, hi]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hupd.symm), hf_upd]
          · intro x _ hne
            by_cases heq : y = Function.update x q false
            · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
              by_cases hx0 : ψ.ofLp x = 0
              · simp [hx0]
              · exfalso
                apply hne
                funext i
                by_cases hi : i = q
                · subst hi
                  rw [hσy, Function.update_self, hred.2 x hx0, heq, hred.1 x]
                · rw [hσy, Function.update_of_ne hi, heq, Function.update_of_ne hi]
            · exact ite_eq_right_of_eq_false _ _ (eq_false heq)
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsingle, norm_mul]
        cases b <;> cases f y <;> simp
      · have hyqt : y q = true := by cases h : y q <;> simp_all
        have hzero : (∑ x : Fin N → Bool,
            if y = Function.update x q false then
              ψ.ofLp x * (if b && f x then (-1 : ℂ) else 1)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : y ≠ Function.update x q false := fun heq => by
            have := congrFun heq q
            simp [hyqt] at this
          exact ite_eq_right_of_eq_false _ _ (eq_false hne)
        have hψ0 : ψ.ofLp (σ y) = 0 := by
          by_contra hne
          have hq := hred.2 (σ y) hne
          simp only [σ, Function.update_self, hyqt, Bool.true_xor, hf_upd] at hq
          cases f y <;> simp at hq
        rw [hzero, hψ0]
    simp_rw [hcoeff]
    exact Fintype.sum_equiv (hσ_inv.toPerm σ) (fun y => ‖ψ.ofLp (σ y)‖ ^ 2)
      (fun x => ‖ψ.ofLp x‖ ^ 2) (fun _ => rfl)
  rw [hv_norm]
  ring

/-! ### Adaptive quantum circuits -/

/-- An **adaptive quantum circuit** on `N` qubits producing `m` classical measurement bits from
mid-circuit `X`-basis measurement-and-reset ("venting") steps. -/
inductive AdaptiveCircuit (N : ℕ) : ℕ → Type
  /-- A unitary block of elementary `{X, Z, H, CNOT, Toffoli}` gates (0 measurements). -/
  | unitary (C : List (BasicGate N)) : AdaptiveCircuit N 0
  /-- Vent qubit `q` in the `X` basis and reset it to `|0⟩`, producing 1 measurement bit. -/
  | ventX (q : Fin N) : AdaptiveCircuit N 1
  /-- Sequential composition where the second stage may depend on the `m₁` measurement bits
  produced by the first stage. -/
  | bind {m₁ m₂ : ℕ} (first : AdaptiveCircuit N m₁)
      (second : (Fin m₁ → Bool) → AdaptiveCircuit N m₂) : AdaptiveCircuit N (m₁ + m₂)

namespace AdaptiveCircuit

/-- Empty adaptive circuit (identity unitary, 0 measurements). -/
def nil (N : ℕ) : AdaptiveCircuit N 0 :=
  .unitary []

/-- Non-adaptive sequential composition of two adaptive circuits. -/
def seq {N m₁ m₂ : ℕ} (A : AdaptiveCircuit N m₁) (B : AdaptiveCircuit N m₂) :
    AdaptiveCircuit N (m₁ + m₂) :=
  .bind A (fun _ => B)

/-- Exact Toffoli gate count along measurement outcome branch `out : Fin m → Bool`. -/
def toffoliCountAlong {N : ℕ} : {m : ℕ} → AdaptiveCircuit N m → (Fin m → Bool) → ℕ
  | _, .unitary C, _ => gateListToffoliCount C
  | _, .ventX _, _ => 0
  | _, .bind (m₁ := m₁) (m₂ := m₂) A B, out =>
      toffoliCountAlong A (out ∘ Fin.castAdd m₂) +
        toffoliCountAlong (B (out ∘ Fin.castAdd m₂)) (out ∘ Fin.natAdd m₁)

@[simp]
theorem toffoliCountAlong_unitary {N : ℕ} (C : List (BasicGate N)) (out : Fin 0 → Bool) :
    toffoliCountAlong (.unitary C) out = gateListToffoliCount C := by
  rfl

@[simp]
theorem toffoliCountAlong_ventX {N : ℕ} (q : Fin N) (out : Fin 1 → Bool) :
    toffoliCountAlong (.ventX q) out = 0 := by
  rfl

@[simp]
theorem toffoliCountAlong_bind {N m₁ m₂ : ℕ} (A : AdaptiveCircuit N m₁)
    (B : (Fin m₁ → Bool) → AdaptiveCircuit N m₂) (out : Fin (m₁ + m₂) → Bool) :
    toffoliCountAlong (.bind A B) out =
      toffoliCountAlong A (out ∘ Fin.castAdd m₂) +
        toffoliCountAlong (B (out ∘ Fin.castAdd m₂)) (out ∘ Fin.natAdd m₁) := by
  rfl

@[simp]
theorem toffoliCountAlong_seq {N m₁ m₂ : ℕ} (A : AdaptiveCircuit N m₁)
    (B : AdaptiveCircuit N m₂) (out : Fin (m₁ + m₂) → Bool) :
    toffoliCountAlong (seq A B) out =
      toffoliCountAlong A (out ∘ Fin.castAdd m₂) +
        toffoliCountAlong B (out ∘ Fin.natAdd m₁) := by
  rfl

/-- Kraus branch linear operator `K_out : Qubits N →ₗ[ℂ] Qubits N` of an adaptive circuit on
measurement outcome record `out : Fin m → Bool`. -/
noncomputable def evalBranch {N : ℕ} :
    {m : ℕ} → AdaptiveCircuit N m → (Fin m → Bool) → (Qubits N →ₗ[ℂ] Qubits N)
  | _, .unitary C, _ => (evalGates C).toLinearMap
  | _, .ventX q, out => ventStep q (out 0)
  | _, .bind (m₁ := m₁) (m₂ := m₂) A B, out =>
      (evalBranch (B (out ∘ Fin.castAdd m₂)) (out ∘ Fin.natAdd m₁)).comp
        (evalBranch A (out ∘ Fin.castAdd m₂))

@[simp]
theorem evalBranch_unitary {N : ℕ} (C : List (BasicGate N)) (out : Fin 0 → Bool) (ψ : Qubits N) :
    evalBranch (.unitary C) out ψ = evalGates C ψ := by
  rfl

@[simp]
theorem evalBranch_ventX {N : ℕ} (q : Fin N) (out : Fin 1 → Bool) (ψ : Qubits N) :
    evalBranch (.ventX q) out ψ = ventStep q (out 0) ψ := by
  rfl

@[simp]
theorem evalBranch_bind {N m₁ m₂ : ℕ} (A : AdaptiveCircuit N m₁)
    (B : (Fin m₁ → Bool) → AdaptiveCircuit N m₂) (out : Fin (m₁ + m₂) → Bool) (ψ : Qubits N) :
    evalBranch (.bind A B) out ψ =
      evalBranch (B (out ∘ Fin.castAdd m₂)) (out ∘ Fin.natAdd m₁)
        (evalBranch A (out ∘ Fin.castAdd m₂) ψ) := by
  rfl

@[simp]
theorem evalBranch_seq {N m₁ m₂ : ℕ} (A : AdaptiveCircuit N m₁)
    (B : AdaptiveCircuit N m₂) (out : Fin (m₁ + m₂) → Bool) (ψ : Qubits N) :
    evalBranch (seq A B) out ψ =
      evalBranch B (out ∘ Fin.natAdd m₁) (evalBranch A (out ∘ Fin.castAdd m₂) ψ) := by
  rfl

/-- Splitting equivalence `(Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool)`. -/
def outcomeSplitEquiv (m₁ m₂ : ℕ) :
    (Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool) where
  toFun out := (out ∘ Fin.castAdd m₂, out ∘ Fin.natAdd m₁)
  invFun p i := if h : i.val < m₁ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m₁, by omega⟩
  left_inv out := by
    funext i
    simp only [Function.comp_apply]
    split_ifs with h
    · exact congrArg out (Fin.ext rfl)
    · exact congrArg out (Fin.ext (by simp; omega))
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> funext i <;> simp

/-- Completeness of Kraus branches: the squared norms of `evalBranch C out ψ` sum to `‖ψ‖ ^ 2`. -/
theorem sum_norm_sq_evalBranch {N : ℕ} :
    ∀ {m : ℕ} (C : AdaptiveCircuit N m) (ψ : Qubits N),
      ∑ out : Fin m → Bool, ‖evalBranch C out ψ‖ ^ 2 = ‖ψ‖ ^ 2
  | _, .unitary C, ψ => by
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact i.elim0
    rw [hcard, Finset.sum_singleton, evalBranch_unitary, LinearIsometryEquiv.norm_map]
  | _, .ventX q, ψ => by
    have hsum := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun out : Fin 1 → Bool => ‖ventStep q (out 0) ψ‖ ^ 2)
      (fun b : Bool => ‖ventStep q b ψ‖ ^ 2)
      (fun _ => rfl)
    rw [show (∑ out : Fin 1 → Bool, ‖evalBranch (.ventX q) out ψ‖ ^ 2) =
      ∑ out : Fin 1 → Bool, ‖ventStep q (out 0) ψ‖ ^ 2 from rfl, hsum, Fintype.sum_bool,
      add_comm, norm_sq_ventStep_add]
  | _, .bind (m₁ := m₁) (m₂ := m₂) A B, ψ => by
    have hsum := Fintype.sum_equiv (outcomeSplitEquiv m₁ m₂)
      (fun out : Fin (m₁ + m₂) → Bool => ‖evalBranch (.bind A B) out ψ‖ ^ 2)
      (fun p : (Fin m₁ → Bool) × (Fin m₂ → Bool) =>
        ‖evalBranch (B p.1) p.2 (evalBranch A p.1 ψ)‖ ^ 2)
      (fun _ => rfl)
    rw [hsum, Fintype.sum_prod_type]
    have hinner : ∀ out₁ : Fin m₁ → Bool,
        ∑ out₂ : Fin m₂ → Bool, ‖evalBranch (B out₁) out₂ (evalBranch A out₁ ψ)‖ ^ 2 =
          ‖evalBranch A out₁ ψ‖ ^ 2 :=
      fun out₁ => sum_norm_sq_evalBranch (B out₁) (evalBranch A out₁ ψ)
    simp_rw [hinner]
    exact sum_norm_sq_evalBranch A ψ

/-- Born-rule probability mass function over measurement records `out : Fin m → Bool` when running
adaptive circuit `C` on unit state `ψ`. -/
noncomputable def outcomePMF {N m : ℕ} (C : AdaptiveCircuit N m) (ψ : Qubits N) (hψ : ‖ψ‖ = 1) :
    PMF (Fin m → Bool) :=
  PMF.ofFintype (fun out => ENNReal.ofReal (‖evalBranch C out ψ‖ ^ 2)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      sum_norm_sq_evalBranch, hψ, one_pow, ENNReal.ofReal_one]

@[simp]
theorem outcomePMF_apply {N m : ℕ} (C : AdaptiveCircuit N m) (ψ : Qubits N) (hψ : ‖ψ‖ = 1)
    (out : Fin m → Bool) :
    outcomePMF C ψ hψ out = ENNReal.ofReal (‖evalBranch C out ψ‖ ^ 2) := by
  rfl

/-- Normalized post-measurement state conditioned on measurement outcome record `out`. -/
noncomputable def postState {N m : ℕ} (C : AdaptiveCircuit N m) (out : Fin m → Bool)
    (ψ : Qubits N) : Qubits N :=
  ((‖evalBranch C out ψ‖⁻¹ : ℝ) : ℂ) • evalBranch C out ψ

/-- Predicate asserting that every qubit in `clean` is initialized to `|0⟩` in basis string `x`. -/
def CleanZero {N : ℕ} (clean : Finset (Fin N)) (x : Fin N → Bool) : Prop :=
  ∀ q ∈ clean, x q = false

/-- Characterization of `CleanZero`. -/
theorem cleanZero_iff {N : ℕ} {clean : Finset (Fin N)} {x : Fin N → Bool} :
    CleanZero clean x ↔ ∀ q ∈ clean, x q = false := by
  rfl

/-- Predicate asserting that a state `ψ : Qubits N` is supported strictly on basis states where
every clean ancilla in `clean` is in `|0⟩`. -/
def SupportedOnClean {N : ℕ} (clean : Finset (Fin N)) (ψ : Qubits N) : Prop :=
  ∀ x : Fin N → Bool, ψ.ofLp x ≠ 0 → CleanZero clean x

/-- Characterization of `SupportedOnClean`. -/
theorem supportedOnClean_iff {N : ℕ} {clean : Finset (Fin N)} {ψ : Qubits N} :
    SupportedOnClean clean ψ ↔ ∀ x : Fin N → Bool, ψ.ofLp x ≠ 0 → CleanZero clean x := by
  rfl

/-- Coherent linear action induced by a classical reversible permutation `F` on `Fin N → Bool`:
maps `∑ x, α_x |x⟩` to `∑ x, α_x |F x⟩`. -/
noncomputable def permLinearMap {N : ℕ} (F : (Fin N → Bool) → (Fin N → Bool)) :
    Qubits N →ₗ[ℂ] Qubits N :=
  { toFun := fun ψ => ∑ x : Fin N → Bool, ψ.ofLp x • ket (F x)
    map_add' := fun ψ φ => by
      simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c ψ => by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
        RingHom.id_apply] }

theorem permLinearMap_ket {N : ℕ} (F : (Fin N → Bool) → (Fin N → Bool)) (x : Fin N → Bool) :
    permLinearMap F (ket x) = ket (F x) := by
  simp only [permLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ket_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem norm_permLinearMap {N : ℕ} {F : (Fin N → Bool) → (Fin N → Bool)}
    (hF : Function.Injective F) (ψ : Qubits N) :
    ‖permLinearMap F ψ‖ = ‖ψ‖ := by
  have hsq : ‖permLinearMap F ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hval (y : Fin N → Bool) :
        (permLinearMap F ψ).ofLp y = ∑ x : Fin N → Bool, if y = F x then ψ.ofLp x else 0 := by
      simp only [permLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sum,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
    have hbij : Function.Bijective F := Finite.injective_iff_bijective.mp hF
    let e : (Fin N → Bool) ≃ (Fin N → Bool) := Equiv.ofBijective F hbij
    have hcoord (y : Fin N → Bool) : (permLinearMap F ψ).ofLp y = ψ.ofLp (e.symm y) := by
      rw [hval]
      rw [Finset.sum_eq_single (e.symm y)]
      · have he : F (e.symm y) = y := e.apply_symm_apply y
        simp [he]
      · intro x _ hne
        split_ifs with heq
        · exfalso
          exact hne (e.injective (by simpa [e] using heq.symm.trans (e.apply_symm_apply y).symm))
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hcoord]
    exact Fintype.sum_equiv e.symm (fun y => ‖ψ.ofLp (e.symm y)‖ ^ 2)
      (fun x => ‖ψ.ofLp x‖ ^ 2) (fun _ => rfl)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Master Linearity Bridge**: if on every computational basis state `x` with clean ancillae
`clean` in `|0⟩`, an adaptive circuit `C` maps `|x⟩` along every measurement branch `out` to
`((√2)⁻¹)^m • |F x⟩` for an injective classical map `F`, then for **every** unit superposition
`ψ : Qubits N` supported on `CleanZero clean`:
1. the measurement outcome distribution `outcomePMF C ψ hψ` is **uniform** on `Fin m → Bool`;
2. for **every** measurement outcome record `out : Fin m → Bool`, the normalized post-measurement
   state `postState C out ψ` equals the exact coherent unitary action `permLinearMap F ψ`. -/
theorem correct_of_basis_action {N m : ℕ} (C : AdaptiveCircuit N m)
    (clean : Finset (Fin N)) (F : (Fin N → Bool) → (Fin N → Bool))
    (hF : Function.Injective F)
    (hbasis : ∀ (out : Fin m → Bool) (x : Fin N → Bool), CleanZero clean x →
      evalBranch C out (ket x) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m • ket (F x))
    (ψ : Qubits N) (hψ : ‖ψ‖ = 1) (hclean : SupportedOnClean clean ψ) :
    outcomePMF C ψ hψ = Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool) ∧
      ∀ out : Fin m → Bool, postState C out ψ = permLinearMap F ψ := by
  have hbranch (out : Fin m → Bool) :
      evalBranch C out ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m • permLinearMap F ψ := by
    conv_lhs => rw [← sum_smul_ket ψ]
    rw [map_sum]
    simp only [permLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ψ.ofLp x = 0
    · simp [hx]
    · rw [map_smul, hbasis out x (hclean x hx), smul_smul, smul_smul, mul_comm]
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ ^ m := by positivity
  have hnorm (out : Fin m → Bool) : ‖evalBranch C out ψ‖ = (Real.sqrt 2)⁻¹ ^ m := by
    rw [hbranch out, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), norm_permLinearMap hF, hψ, mul_one]
  have hsq (out : Fin m → Bool) : ‖evalBranch C out ψ‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
    rw [hnorm out, ← pow_mul, mul_comm m 2, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  refine ⟨?_, ?_⟩
  · ext out
    rw [outcomePMF_apply, hsq out, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_cast
  · intro out
    rw [postState, hnorm out, hbranch out, smul_smul]
    have hcancel : (((((Real.sqrt 2)⁻¹ ^ m)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) = 1 := by
      have hcast : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m = ((((Real.sqrt 2)⁻¹ ^ m : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]
    rw [hcancel, one_smul]

end AdaptiveCircuit

end Papers.arxiv_2507_23079
