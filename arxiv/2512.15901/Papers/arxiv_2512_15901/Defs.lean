module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Closed-Form Optimal
   Quantum Circuits for Single-Query Identification of Boolean Functions", arXiv:2512.15901,
   https://arxiv.org/abs/2512.15901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Defs

/-!
# Setting: Four One-Bit Boolean Oracles and One-Query Discrimination Protocol

This module formalizes Section 2 (`main.tex:85–132`) and the symmetry group structure of
Section 3.1 (`main.tex:135–148`) of Leonardo Bohac, *Closed-Form Optimal Quantum Circuits for
Single-Query Identification of Boolean Functions* (`arXiv:2512.15901`).

We build directly on the canonical `Cslib.Quantum` carriers (`Qubits 2`, `Gate 2`, `PlacedGate 2`,
`xorQuery`, `POVM`, `pauliX`, `Gate.cnot`, `Gate.not`).

## Main definitions

* `Papers.arxiv_2512_15901.basisEquiv`: the standard computational-basis ordering
  `|0⟩ = |00⟩, |1⟩ = |01⟩, |2⟩ = |10⟩, |3⟩ = |11⟩` (`main.tex:109–121`).
* `Papers.arxiv_2512_15901.boolFun`, `boolFunEquiv`: the four one-bit Boolean functions
  `f₀(x) = 0, f₁(x) = 1, f₂(x) = x, f₃(x) = 1 - x` (`main.tex:87–93`).
* `Papers.arxiv_2512_15901.oraclePlacedGate`, `oracleUnitary`, `oracleEval`: the coherent
  quantum oracle `O_f |x⟩|y⟩ = |x⟩|y ⊕ f(x)⟩` (`eq:oracle`, `main.tex:95–98`).
* `Papers.arxiv_2512_15901.oracleSubgroup`, `oracleGroupHom`: the order-4 unitary symmetry
  group `G = {I, I ⊗ X, CNOT₀₁, (I ⊗ X) CNOT₀₁}` (`main.tex:137`).
* `Papers.arxiv_2512_15901.unitarySuccessProb`, `twoQubitPovmSuccessProb`, `povmSuccessProb`:
  the average single-query identification success probability (`eq:psucc`, `main.tex:125–131`),
  both for two-qubit unitary protocols and for arbitrary POVMs (with or without ancilla registers).

## Main results

* `Papers.arxiv_2512_15901.oracleEval_ket`: verifies `O_f |x, y⟩ = |x, y ⊕ f(x)⟩` (`eq:oracle`).
* `Papers.arxiv_2512_15901.oracleUnitary_zero_eq`, `oracleUnitary_one_eq`,
  `oracleUnitary_two_eq`, `oracleUnitary_three_eq`: identifies the four oracles with
  `{I, I ⊗ X, CNOT₀₁, (I ⊗ X) CNOT₀₁}`.
* `Papers.arxiv_2512_15901.oracleUnitary_linear_relation`: proves the operator identity
  `O_{f₀} + O_{f₁} = O_{f₂} + O_{f₃}`.
* `Papers.arxiv_2512_15901.unitarySuccessProb_eq_povmSuccessProb`: equates the unitary protocol
  success probability with the corresponding computational-basis-after-`U₁` POVM probability.
-/

public section

namespace Papers.arxiv_2512_15901

open Matrix
open scoped InnerProductSpace Kronecker ComplexOrder

/-! ### Computational-basis ordering and wire placements -/

/-- The all-zero two-qubit bit string `|00⟩`. -/
def zeroBits : Fin 2 → Bool := fun _ ↦ false

@[simp] theorem zeroBits_apply (i : Fin 2) : zeroBits i = false := by rfl

/-- Standard bijection between basis labels `m ∈ {0, 1, 2, 3}` and bit pairs `(x, y) ∈ {0, 1}²`:
`0 ↦ (0, 0)`, `1 ↦ (0, 1)`, `2 ↦ (1, 0)`, `3 ↦ (1, 1)` (`main.tex:109–121`). -/
def pairEquiv : Fin 4 ≃ Bool × Bool where
  toFun
    | 0 => (false, false)
    | 1 => (false, true)
    | 2 => (true, false)
    | 3 => (true, true)
  invFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  left_inv m := by fin_cases m <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Standard computational-basis ordering `|0⟩ = |00⟩, |1⟩ = |01⟩, |2⟩ = |10⟩, |3⟩ = |11⟩`
on `Fin 2 → Bool` (`main.tex:109–121`). -/
def basisEquiv : Fin 4 ≃ (Fin 2 → Bool) :=
  pairEquiv.trans (finTwoArrowEquiv Bool).symm

/-- Reindexing a `Bool × Bool`-indexed matrix onto `Fin 2 → Bool` via `finTwoArrowEquiv Bool`. -/
def reindexTwoQubit (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  M.submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)

/-- Explicit submatrix formula for `reindexTwoQubit`. -/
theorem reindexTwoQubit_eq (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    reindexTwoQubit M = M.submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by rfl

@[simp] theorem basisEquiv_zero : basisEquiv 0 = ![false, false] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem basisEquiv_one : basisEquiv 1 = ![false, true] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem basisEquiv_two : basisEquiv 2 = ![true, false] := by
  funext i; fin_cases i <;> rfl

@[simp] theorem basisEquiv_three : basisEquiv 3 = ![true, true] := by
  funext i; fin_cases i <;> rfl

theorem basisEquiv_zero_eq_zeroBits : basisEquiv 0 = zeroBits := by
  funext i; fin_cases i <;> rfl

theorem basisEquiv_apply_zero (m : Fin 4) : basisEquiv m 0 = (pairEquiv m).1 := by
  fin_cases m <;> rfl

theorem basisEquiv_apply_one (m : Fin 4) : basisEquiv m 1 = (pairEquiv m).2 := by
  fin_cases m <;> rfl

/-- Single-qubit wire embedding selecting qubit `q₀` (wire `0`) of a two-qubit register. -/
def wire0 : Fin 1 ↪ Fin 2 :=
  ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Single-qubit wire embedding selecting qubit `q₁` (wire `1`) of a two-qubit register. -/
def wire1 : Fin 1 ↪ Fin 2 :=
  ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Ordered two-qubit wire embedding `(q₀, q₁)` (control `q₀`, target `q₁`). -/
def wires01 : Fin 2 ↪ Fin 2 :=
  Function.Embedding.refl (Fin 2)

/-- Reversed two-qubit wire embedding `(q₁, q₀)` (control `q₁`, target `q₀`). -/
def wires10 : Fin 2 ↪ Fin 2 :=
  (Equiv.swap (0 : Fin 2) 1).toEmbedding

@[simp] theorem wire0_apply (i : Fin 1) : wire0 i = 0 := by rfl

@[simp] theorem wire1_apply (i : Fin 1) : wire1 i = 1 := by rfl

@[simp] theorem wires01_apply (i : Fin 2) : wires01 i = i := by rfl

@[simp] theorem wires10_zero : wires10 0 = 1 := by rfl

@[simp] theorem wires10_one : wires10 1 = 0 := by rfl

/-! ### The four one-bit Boolean functions -/

/-- The four one-bit Boolean functions `f₀(x) = 0`, `f₁(x) = 1`, `f₂(x) = x`, `f₃(x) = 1 - x`
(`main.tex:87–93`). -/
def boolFun : Fin 4 → (Bool → Bool)
  | 0 => fun _ ↦ false
  | 1 => fun _ ↦ true
  | 2 => fun x ↦ x
  | 3 => fun x ↦ !x

@[simp] theorem boolFun_zero (x : Bool) : boolFun 0 x = false := by rfl

@[simp] theorem boolFun_one (x : Bool) : boolFun 1 x = true := by rfl

@[simp] theorem boolFun_two (x : Bool) : boolFun 2 x = x := by rfl

@[simp] theorem boolFun_three (x : Bool) : boolFun 3 x = !x := by rfl

/-- Exhaustive bijection showing `{f₀, f₁, f₂, f₃}` consists of all functions `{0, 1} → {0, 1}`. -/
def boolFunEquiv : Fin 4 ≃ (Bool → Bool) where
  toFun := boolFun
  invFun f := match f false, f true with
    | false, false => 0
    | true, true => 1
    | false, true => 2
    | true, false => 3
  left_inv m := by fin_cases m <;> rfl
  right_inv f := by
    funext x
    cases h0 : f false <;> cases h1 : f true <;> cases x <;> simp [boolFun, h0, h1]

/-- Pointwise XOR on function indices `Fin 4`, matching `f_m(x) ⊕ f_k(x) = f_{m ⊕ k}(x)`. -/
def fin4Xor (m k : Fin 4) : Fin 4 :=
  pairEquiv.symm (xor (pairEquiv m).1 (pairEquiv k).1, xor (pairEquiv m).2 (pairEquiv k).2)

/-- Pointwise XOR of two one-bit Boolean functions corresponds to `fin4Xor` on their indices. -/
theorem boolFun_xor (m k : Fin 4) (x : Bool) :
    xor (boolFun m x) (boolFun k x) = boolFun (fin4Xor m k) x := by
  fin_cases m <;> fin_cases k <;> cases x <;> rfl

/-- Every index is self-inverse under `fin4Xor`. -/
@[simp] theorem fin4Xor_self (m : Fin 4) : fin4Xor m m = 0 := by
  fin_cases m <;> rfl

/-! ### Standard quantum oracle `O_f` and the four-element symmetry group `G` -/

/-- Coherent quantum oracle `O_f` as a placed two-qubit gate on `(q₀, q₁)` built from
`Cslib.Quantum.xorQuery` (`eq:oracle`, `main.tex:95–98`). -/
noncomputable def oraclePlacedGate (f : Bool → Bool) : Cslib.Quantum.PlacedGate 2 :=
  Cslib.Quantum.xorQuery (a := 1) (b := 1) (m := 2) (fun x _ ↦ f (x 0)) wires01

/-- The unitary matrix of the coherent quantum oracle `O_f` (`eq:oracle`, `main.tex:95–98`). -/
noncomputable def oracleUnitary (f : Bool → Bool) : Cslib.Quantum.Gate 2 :=
  (oraclePlacedGate f).matrix

/-- The linear isometry action of the quantum oracle `O_f` on two-qubit states. -/
noncomputable def oracleEval (f : Bool → Bool) :
    Cslib.Quantum.Qubits 2 ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits 2 :=
  (oraclePlacedGate f).eval

/-- The unitary matrix of `oraclePlacedGate f` is `oracleUnitary f`. -/
theorem oraclePlacedGate_matrix (f : Bool → Bool) :
    (oraclePlacedGate f).matrix = oracleUnitary f := by rfl

/-- The linear isometry action of `oraclePlacedGate f` is `oracleEval f`. -/
theorem oraclePlacedGate_eval (f : Bool → Bool) :
    (oraclePlacedGate f).eval = oracleEval f := by rfl

/-- Explicit entry formula for `O_f`: `⟨y | O_f | x⟩ = 1` iff `y₀ = x₀` and `y₁ = x₁ ⊕ f(x₀)`. -/
theorem oracleUnitary_apply (f : Bool → Bool) (y x : Fin 2 → Bool) :
    (oracleUnitary f : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = xor (x 1) (f (x 0)) then 1 else 0 := by
  have h : (oraclePlacedGate f).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket ![x 0, xor (x 1) (f (x 0))] := by
    have hq := Cslib.Quantum.xorQuery_eval_ket (a := 1) (b := 1) (m := 2)
      (fun u _ ↦ f (u 0)) wires01 (fun _ ↦ x 0) (fun _ ↦ x 1)
      (fun j ↦ False.elim (j.2 ⟨j.1, rfl⟩))
    have h1 : (Cslib.Quantum.queryRegisters (a := 1) (b := 1) (m := 2) wires01).symm
        (fun _ ↦ x 0, fun _ ↦ x 1, fun j ↦ False.elim (j.2 ⟨j.1, rfl⟩)) = x := by
      funext i
      fin_cases i
      · exact Cslib.Quantum.queryRegisters_symm_query (a := 1) (b := 1) (m := 2) wires01 _ _ _ 0
      · exact Cslib.Quantum.queryRegisters_symm_response (a := 1) (b := 1) (m := 2)
          wires01 _ _ _ 0
    have h2 : (Cslib.Quantum.queryRegisters (a := 1) (b := 1) (m := 2) wires01).symm
        (fun _ ↦ x 0, (fun _ ↦ x 1) + (fun _ ↦ f (x 0)), fun j ↦ False.elim (j.2 ⟨j.1, rfl⟩)) =
        ![x 0, xor (x 1) (f (x 0))] := by
      funext i
      fin_cases i
      · exact Cslib.Quantum.queryRegisters_symm_query (a := 1) (b := 1) (m := 2) wires01 _ _ _ 0
      · exact Cslib.Quantum.queryRegisters_symm_response (a := 1) (b := 1) (m := 2)
          wires01 _ _ _ 0
    simpa only [oraclePlacedGate, h1, h2] using hq
  have hev := Cslib.Quantum.PlacedGate.eval_ket_apply (oraclePlacedGate f) x y
  rw [h, Cslib.Quantum.ket_apply] at hev
  rw [oracleUnitary, ← hev]
  have hiff : (y = ![x 0, xor (x 1) (f (x 0))]) ↔ (y 0 = x 0 ∧ y 1 = xor (x 1) (f (x 0))) := by
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  exact if_congr hiff rfl rfl

/-- Defining action of the standard quantum oracle (`eq:oracle`, `main.tex:95–98`):
`O_f |x⟩|y⟩ = |x⟩|y ⊕ f(x)⟩` for all `x, y ∈ {0, 1}`. -/
theorem oracleEval_ket (f : Bool → Bool) (x y : Bool) :
    oracleEval f (Cslib.Quantum.ket ![x, y]) = Cslib.Quantum.ket ![x, xor y (f x)] := by
  ext z
  rw [oracleEval, Cslib.Quantum.PlacedGate.eval_ket_apply, ← oracleUnitary, oracleUnitary_apply,
    Cslib.Quantum.ket_apply]
  have hiff : (z 0 = x ∧ z 1 = xor y (f x)) ↔ (z = ![x, xor y (f x)]) := by
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  exact if_congr hiff rfl rfl

/-- Amplitude action of the oracle: `(O_f |ψ⟩)_{x, y} = ψ_{x, y ⊕ f(x)}`. -/
theorem oracleEval_apply (f : Bool → Bool) (ψ : Cslib.Quantum.Qubits 2) (z : Fin 2 → Bool) :
    (oracleEval f ψ).ofLp z = ψ.ofLp ![z 0, xor (z 1) (f (z 0))] := by
  have hinv : Function.Involutive (fun w : Fin 2 → Bool ↦ ![w 0, xor (w 1) (f (w 0))]) := by
    intro w
    funext i
    fin_cases i <;> simp
  have hket : ∀ w : Fin 2 → Bool,
      (oraclePlacedGate f).eval (Cslib.Quantum.ket w) =
        Cslib.Quantum.ket ![w 0, xor (w 1) (f (w 0))] := by
    intro w
    have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hw]
    exact oracleEval_ket f (w 0) (w 1)
  exact Cslib.Quantum.PlacedGate.eval_apply_of_involutive (oraclePlacedGate f) hinv hket ψ z

/-- Distinct one-bit Boolean functions determine distinct oracle unitaries. -/
theorem oracleUnitary_injective : Function.Injective oracleUnitary := by
  intro f g h
  have heq : (oracleUnitary f : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (oracleUnitary g : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := congrArg Subtype.val h
  funext x
  have hval := congrFun (congrFun heq ![x, f x]) ![x, false]
  simp only [oracleUnitary_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Bool.false_xor, true_and, ↓reduceIte] at hval
  by_contra hne
  simp only [hne, ↓reduceIte, one_ne_zero] at hval

/-- Every oracle `O_f` is Hermitian. -/
theorem oracleUnitary_isHermitian (f : Bool → Bool) :
    (oracleUnitary f : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).IsHermitian := by
  ext y x
  rw [Matrix.conjTranspose_apply, oracleUnitary_apply, oracleUnitary_apply]
  have hiff : (x 0 = y 0 ∧ x 1 = xor (y 1) (f (y 0))) ↔
      (y 0 = x 0 ∧ y 1 = xor (x 1) (f (x 0))) := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases k0 : y 0 <;> cases k1 : y 1 <;>
      cases hf : f false <;> cases ht : f true <;> simp_all
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

/-- Composition of two oracles corresponds to pointwise XOR of their Boolean functions. -/
theorem oracleUnitary_mul (f g : Bool → Bool) :
    oracleUnitary f * oracleUnitary g = oracleUnitary (fun x ↦ xor (f x) (g x)) := by
  apply Subtype.ext
  ext y x
  change ∑ z : Fin 2 → Bool,
      (oracleUnitary f : Matrix _ _ ℂ) y z * (oracleUnitary g : Matrix _ _ ℂ) z x =
    (oracleUnitary (fun u ↦ xor (f u) (g u)) : Matrix _ _ ℂ) y x
  have hsum : ∀ z : Fin 2 → Bool,
      (oracleUnitary f : Matrix _ _ ℂ) y z * (oracleUnitary g : Matrix _ _ ℂ) z x =
        if z = ![x 0, xor (x 1) (g (x 0))] then
          if y 0 = x 0 ∧ y 1 = xor (x 1) (xor (f (x 0)) (g (x 0))) then 1 else 0
        else 0 := by
    intro z
    rw [oracleUnitary_apply, oracleUnitary_apply]
    have hz : (z 0 = x 0 ∧ z 1 = xor (x 1) (g (x 0))) ↔ z = ![x 0, xor (x 1) (g (x 0))] := by
      simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    rw [if_congr hz rfl rfl]
    by_cases hzeq : z = ![x 0, xor (x 1) (g (x 0))]
    · subst hzeq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
        mul_one]
      have hxor : xor (xor (x 1) (g (x 0))) (f (x 0)) = xor (x 1) (xor (f (x 0)) (g (x 0))) := by
        cases x 1 <;> cases f (x 0) <;> cases g (x 0) <;> rfl
      rw [hxor]
    · simp only [hzeq, ↓reduceIte, mul_zero]
  simp_rw [hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, oracleUnitary_apply]

/-- Every oracle is its own inverse: `O_f² = I`. -/
@[simp] theorem oracleUnitary_mul_self (f : Bool → Bool) :
    oracleUnitary f * oracleUnitary f = 1 := by
  rw [oracleUnitary_mul]
  apply Subtype.ext
  ext y x
  rw [oracleUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hiff : (y 0 = x 0 ∧ y 1 = xor (x 1) (xor (f (x 0)) (f (x 0)))) ↔ y = x := by
    simp only [Bool.xor_self, Bool.xor_false, funext_iff, Fin.forall_fin_two]
  rw [if_congr hiff rfl rfl]

/-- Any two one-bit Boolean oracles commute. -/
theorem oracleUnitary_comm (f g : Bool → Bool) :
    oracleUnitary f * oracleUnitary g = oracleUnitary g * oracleUnitary f := by
  rw [oracleUnitary_mul, oracleUnitary_mul]
  congr 1
  funext x
  exact Bool.xor_comm (f x) (g x)

/-- Fundamental linear dependence of the four oracle unitaries:
`O_{f₀} + O_{f₁} = O_{f₂} + O_{f₃}`. -/
theorem oracleUnitary_linear_relation :
    (oracleUnitary (boolFun 0) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
      (oracleUnitary (boolFun 1) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
    (oracleUnitary (boolFun 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
      (oracleUnitary (boolFun 3) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
  ext y x
  simp only [Matrix.add_apply, oracleUnitary_apply, boolFun_zero, boolFun_one, boolFun_two,
    boolFun_three]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp

/-- `CNOT₀₁` (control `q₀`, target `q₁`) as a two-qubit gate. -/
noncomputable def cnot01 : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.cnot

/-- `CNOT₁₀` (control `q₁`, target `q₀`) as a two-qubit gate. -/
noncomputable def cnot10 : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.place wires10 Cslib.Quantum.Gate.cnot

/-- `I ⊗ X` acting on qubit `q₁`. -/
noncomputable def idKronX : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.place wire1 Cslib.Quantum.Gate.not

/-- Matrix entries of `CNOT₀₁`: `|x₀, x₁⟩ ↦ |x₀, x₁ ⊕ x₀⟩`. -/
theorem cnot01_apply (y x : Fin 2 → Bool) :
    (cnot01 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = xor (x 1) (x 0) then 1 else 0 := by
  rw [cnot01, Cslib.Quantum.Gate.cnot_apply]
  have hiff : (y = Function.update x 1 (xor (x 1) (x 0))) ↔
      (y 0 = x 0 ∧ y 1 = xor (x 1) (x 0)) := by
    simp only [funext_iff, Fin.forall_fin_two, Function.update_apply, Fin.isValue, zero_ne_one,
      ↓reduceIte]
  exact if_congr hiff rfl rfl

/-- Matrix entries of `CNOT₁₀`: `|x₀, x₁⟩ ↦ |x₀ ⊕ x₁, x₁⟩`. -/
theorem cnot10_apply (y x : Fin 2 → Bool) :
    (cnot10 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = xor (x 0) (x 1) ∧ y 1 = x 1 then 1 else 0 := by
  rw [cnot10, Cslib.Quantum.place_apply]
  have hall : ∀ j : Fin 2, (¬∃ i : Fin 2, wires10 i = j) → y j = x j := by
    intro j hj
    fin_cases j
    · exact False.elim (hj ⟨1, rfl⟩)
    · exact False.elim (hj ⟨0, rfl⟩)
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hall), Cslib.Quantum.Gate.cnot_apply]
  have hiff : (y ∘ wires10 = Function.update (x ∘ wires10) 1
      (xor ((x ∘ wires10) 1) ((x ∘ wires10) 0))) ↔ (y 0 = xor (x 0) (x 1) ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Function.comp_apply, Function.update_apply,
      wires10_zero, wires10_one, Fin.isValue, zero_ne_one, ↓reduceIte, and_comm]
  exact if_congr hiff rfl rfl

/-- Matrix entries of `I ⊗ X`: `|x₀, x₁⟩ ↦ |x₀, ¬x₁⟩`. -/
theorem idKronX_apply (y x : Fin 2 → Bool) :
    (idKronX : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = !x 1 then 1 else 0 := by
  rw [idKronX, Cslib.Quantum.place_apply]
  have hcond : (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 i = j) → y j = x j) ↔ y 0 = x 0 := by
    constructor
    · intro h
      refine h 0 fun ⟨i, hi⟩ ↦ ?_
      rw [wire1_apply] at hi
      exact one_ne_zero hi
    · intro h j hj
      fin_cases j
      · exact h
      · exact False.elim (hj ⟨0, rfl⟩)
  rw [if_congr hcond rfl rfl, Cslib.Quantum.Gate.not_apply]
  have h1 : (y ∘ wire1 = fun _ ↦ !(x ∘ wire1) 0) ↔ y 1 = !x 1 := by
    simp only [funext_iff, Fin.forall_fin_one, Function.comp_apply, wire1_apply]
  rw [if_congr h1 rfl rfl]
  by_cases ha : y 0 = x 0 <;> by_cases hb : y 1 = !x 1 <;> simp [ha, hb]

/-- `I ⊗ X` agrees with the Kronecker product `1 ⊗ₖ Cslib.Quantum.pauliX`. -/
theorem idKronX_eq_kronecker :
    (idKronX : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      reindexTwoQubit ((1 : Matrix Bool Bool ℂ) ⊗ₖ Cslib.Quantum.pauliX) := by
  ext y x
  rw [idKronX_apply, reindexTwoQubit, Matrix.submatrix_apply, Matrix.kronecker_apply]
  change (if y 0 = x 0 ∧ y 1 = !x 1 then (1 : ℂ) else 0) =
    (1 : Matrix Bool Bool ℂ) (y 0) (x 0) * Cslib.Quantum.pauliX (y 1) (x 1)
  rw [Matrix.one_apply, Cslib.Quantum.pauliX_apply]
  by_cases ha : y 0 = x 0 <;> by_cases hb : y 1 = !x 1 <;> simp [ha, hb]

/-- `O_{f₀} = I` (`main.tex:137`). -/
theorem oracleUnitary_zero_eq : oracleUnitary (boolFun 0) = 1 := by
  apply Subtype.ext
  ext y x
  rw [oracleUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
  simp only [boolFun_zero, Bool.xor_false]
  have hiff : (y 0 = x 0 ∧ y 1 = x 1) ↔ y = x := by
    simp only [funext_iff, Fin.forall_fin_two]
  exact if_congr hiff rfl rfl

/-- `O_{f₁} = I ⊗ X` (`main.tex:137`). -/
theorem oracleUnitary_one_eq : oracleUnitary (boolFun 1) = idKronX := by
  apply Subtype.ext
  ext y x
  rw [oracleUnitary_apply, idKronX_apply]
  simp only [boolFun_one, Bool.xor_true]

/-- `O_{f₂} = CNOT₀₁` (`main.tex:137`). -/
theorem oracleUnitary_two_eq : oracleUnitary (boolFun 2) = cnot01 := by
  apply Subtype.ext
  ext y x
  rw [oracleUnitary_apply, cnot01_apply]
  rfl

/-- `O_{f₃} = (I ⊗ X) CNOT₀₁` (`main.tex:137`). -/
theorem oracleUnitary_three_eq : oracleUnitary (boolFun 3) = idKronX * cnot01 := by
  rw [← oracleUnitary_one_eq, ← oracleUnitary_two_eq, oracleUnitary_mul]
  congr 1
  funext x
  cases x <;> rfl

/-- Bijection between `Fin 4` and the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`
indexing the four Boolean oracles. -/
def fin4EquivKlein : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | 0 => Multiplicative.ofAdd (0, 0)
    | 1 => Multiplicative.ofAdd (0, 1)
    | 2 => Multiplicative.ofAdd (1, 0)
    | 3 => Multiplicative.ofAdd (1, 1)
  invFun g :=
    let p := Multiplicative.toAdd g
    match p.1.val, p.2.val with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 2
    | _, _ => 3
  left_inv m := by fin_cases m <;> rfl
  right_inv g := by
    rcases g with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl

/-- Unitary group homomorphism realizing the symmetry group
`G = {I, I ⊗ X, CNOT₀₁, (I ⊗ X) CNOT₀₁}` (`main.tex:137–142`). -/
noncomputable def oracleGroupHom :
    Multiplicative (ZMod 2 × ZMod 2) →* Cslib.Quantum.Gate 2 where
  toFun g := oracleUnitary (boolFun (fin4EquivKlein.symm g))
  map_one' := by
    change oracleUnitary (boolFun 0) = 1
    exact oracleUnitary_zero_eq
  map_mul' g h := by
    rw [oracleUnitary_mul]
    congr 1
    rcases g with ⟨a₁, b₁⟩
    rcases h with ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      (funext x; cases x <;> rfl)

/-- Evaluation formula for `oracleGroupHom`. -/
theorem oracleGroupHom_apply (g : Multiplicative (ZMod 2 × ZMod 2)) :
    oracleGroupHom g = oracleUnitary (boolFun (fin4EquivKlein.symm g)) := by rfl

/-- The oracle group representation maps `fin4EquivKlein m` to `O_{f_m}`. -/
@[simp] theorem oracleGroupHom_fin4EquivKlein (m : Fin 4) :
    oracleGroupHom (fin4EquivKlein m) = oracleUnitary (boolFun m) := by
  simp [oracleGroupHom]

/-- `oracleGroupHom` is injective: the four oracle unitaries are pairwise distinct. -/
theorem oracleGroupHom_injective : Function.Injective oracleGroupHom := by
  intro g₁ g₂ h
  exact fin4EquivKlein.symm.injective (boolFunEquiv.injective (oracleUnitary_injective h))

/-- The symmetry subgroup `G = {I, I ⊗ X, CNOT₀₁, (I ⊗ X) CNOT₀₁} ≤ U(4)` (`main.tex:137`). -/
noncomputable def oracleSubgroup : Subgroup (Cslib.Quantum.Gate 2) :=
  oracleGroupHom.range

/-- The symmetry group `G` has order `4`. -/
theorem natCard_oracleSubgroup : Nat.card oracleSubgroup = 4 := by
  have he : Multiplicative (ZMod 2 × ZMod 2) ≃ oracleSubgroup :=
    Equiv.ofBijective (fun g ↦ ⟨oracleGroupHom g, g, rfl⟩)
      ⟨fun _ _ h ↦ oracleGroupHom_injective (congrArg Subtype.val h),
        fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  rw [Nat.card_congr he.symm, Nat.card_eq_fintype_card]
  decide

/-! ### Post-oracle ensemble and single-query success probability -/

/-- The post-oracle state `|ψ_m⟩ = O_{f_m} |φ⟩` (`main.tex:103, 140`). -/
noncomputable def postOracleState (φ : Cslib.Quantum.Qubits 2) (m : Fin 4) :
    Cslib.Quantum.Qubits 2 :=
  oracleEval (boolFun m) φ

/-- Action formula for `postOracleState`. -/
theorem postOracleState_eq (φ : Cslib.Quantum.Qubits 2) (m : Fin 4) :
    postOracleState φ m = oracleEval (boolFun m) φ := by rfl

/-- Amplitude formula for `postOracleState`. -/
theorem postOracleState_apply (φ : Cslib.Quantum.Qubits 2) (m : Fin 4) (z : Fin 2 → Bool) :
    (postOracleState φ m).ofLp z =
      ((oracleUnitary (boolFun m) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *ᵥ φ.ofLp) z := by
  rfl

/-- Post-oracle states preserve norms. -/
@[simp] theorem norm_postOracleState (φ : Cslib.Quantum.Qubits 2) (m : Fin 4) :
    ‖postOracleState φ m‖ = ‖φ‖ :=
  (oracleEval (boolFun m)).norm_map φ

/-- For every probe `|φ⟩`, the four post-oracle states satisfy the linear relation
`|ψ₀⟩ + |ψ₁⟩ = |ψ₂⟩ + |ψ₃⟩`. -/
theorem postOracleState_linear_relation (φ : Cslib.Quantum.Qubits 2) :
    postOracleState φ 0 + postOracleState φ 1 =
      postOracleState φ 2 + postOracleState φ 3 := by
  ext y
  change ((oracleUnitary (boolFun 0) : Matrix _ _ ℂ) *ᵥ φ.ofLp) y +
      ((oracleUnitary (boolFun 1) : Matrix _ _ ℂ) *ᵥ φ.ofLp) y =
    ((oracleUnitary (boolFun 2) : Matrix _ _ ℂ) *ᵥ φ.ofLp) y +
      ((oracleUnitary (boolFun 3) : Matrix _ _ ℂ) *ᵥ φ.ofLp) y
  rw [← Pi.add_apply, ← Matrix.add_mulVec, ← Pi.add_apply, ← Matrix.add_mulVec,
    oracleUnitary_linear_relation]

/-- The post-oracle ensemble is generated by the unitary group representation `oracleGroupHom`
(`main.tex:138–142`). -/
theorem postOracleState_eq_groupAction (φ : Cslib.Quantum.Qubits 2) (m : Fin 4) :
    postOracleState φ m = Cslib.Quantum.unitaryEquiv (oracleGroupHom (fin4EquivKlein m)) φ := by
  rw [oracleGroupHom_fin4EquivKlein]
  rfl

/-- The projective computational-basis measurement after preprocessing unitary `U₁`, decoded by the
rule "outcome `m` reports `f_m`" (`main.tex:106–121`). -/
noncomputable def measurementPOVM (U₁ : Cslib.Quantum.Gate 2) :
    Cslib.Quantum.POVM (Fin 4) (Fin 2 → Bool) where
  effect m :=
    (Cslib.Quantum.POVM.basis.comap (U₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) U₁.2).effect
      (basisEquiv m)
  posSemidef m :=
    (Cslib.Quantum.POVM.basis.comap (U₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) U₁.2).posSemidef
      (basisEquiv m)
  sum_effect := by
    rw [Equiv.sum_comp basisEquiv]
    exact (Cslib.Quantum.POVM.basis.comap
      (U₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) U₁.2).sum_effect

/-- Explicit effect formula for `measurementPOVM U₁`: `U₁ᴴ |m⟩⟨m| U₁`. -/
theorem measurementPOVM_effect (U₁ : Cslib.Quantum.Gate 2) (m : Fin 4) :
    (measurementPOVM U₁).effect m =
      (U₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)ᴴ *
        Matrix.single (basisEquiv m) (basisEquiv m) 1 *
        (U₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
  simp only [measurementPOVM, Cslib.Quantum.POVM.comap, Cslib.Quantum.POVM.basis_effect]

/-- Outcome probability of `measurementPOVM U₁` equals `|⟨m | U₁ | ψ⟩|²` and `|(U₁ ψ)_m|²`. -/
theorem measurementPOVM_prob (U₁ : Cslib.Quantum.Gate 2) (ψ : Cslib.Quantum.Qubits 2)
    (m : Fin 4) :
    (measurementPOVM U₁).prob ψ m =
      ‖inner ℂ (Cslib.Quantum.ket (basisEquiv m)) (Cslib.Quantum.unitaryEquiv U₁ ψ)‖ ^ 2 := by
  have h1 : (measurementPOVM U₁).prob ψ m =
      (Cslib.Quantum.POVM.basis.comap (U₁ : Matrix _ _ ℂ) U₁.2).prob ψ (basisEquiv m) := by rfl
  rw [h1, Cslib.Quantum.POVM.prob_comap, Cslib.Quantum.POVM.prob_basis]
  have hinner : inner ℂ (Cslib.Quantum.ket (basisEquiv m)) (Cslib.Quantum.unitaryEquiv U₁ ψ) =
      (Cslib.Quantum.unitaryEquiv U₁ ψ).ofLp (basisEquiv m) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (basisEquiv m)]
    · simp [Cslib.Quantum.ket_apply]
    · intro b _ hb
      simp [Cslib.Quantum.ket_apply, hb]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hinner]
  rfl

/-- Average success probability of a one-query unitary protocol `(U₀, U₁)` (`eq:psucc`,
`main.tex:125–131`):
`P_succ(U₀, U₁) = (1/4) ∑_{m=0}^3 |⟨m | U₁ O_{f_m} |φ⟩|²`, where `|φ⟩ = U₀ |00⟩`. -/
noncomputable def unitarySuccessProb (U₀ U₁ : Cslib.Quantum.Gate 2) : ℝ :=
  (1 / 4 : ℝ) * ∑ m : Fin 4,
    ‖inner ℂ (Cslib.Quantum.ket (basisEquiv m))
      (Cslib.Quantum.unitaryEquiv U₁
        (postOracleState (Cslib.Quantum.unitaryEquiv U₀ (Cslib.Quantum.ket zeroBits)) m))‖ ^ 2

/-- Average success probability of a general two-qubit POVM `M` on probe state `|φ⟩`. -/
noncomputable def twoQubitPovmSuccessProb (φ : Cslib.Quantum.Qubits 2)
    (M : Cslib.Quantum.POVM (Fin 4) (Fin 2 → Bool)) : ℝ :=
  (1 / 4 : ℝ) * ∑ m : Fin 4, M.prob (postOracleState φ m) m

/-- Oracle unitary tensored with the identity on an arbitrary finite ancilla register `ι`. -/
noncomputable def oracleAncillaUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Bool → Bool) : Matrix.unitaryGroup ((Fin 2 → Bool) × ι) ℂ :=
  ⟨(oracleUnitary f : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ),
    Matrix.kronecker_mem_unitary (oracleUnitary f).2 (one_mem _)⟩

/-- Matrix coercion of `oracleAncillaUnitary`. -/
theorem oracleAncillaUnitary_coe {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Bool → Bool) :
    (oracleAncillaUnitary (ι := ι) f : Matrix ((Fin 2 → Bool) × ι) ((Fin 2 → Bool) × ι) ℂ) =
      (oracleUnitary f : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ⊗ₖ (1 : Matrix ι ι ℂ) := by
  rfl

/-- Post-oracle state on a two-qubit-plus-ancilla register `(Fin 2 → Bool) × ι`. -/
noncomputable def postOracleAncillaState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι)) (m : Fin 4) :
    EuclideanSpace ℂ ((Fin 2 → Bool) × ι) :=
  Cslib.Quantum.unitaryEquiv (oracleAncillaUnitary (boolFun m)) φ

/-- Action formula for `postOracleAncillaState`. -/
theorem postOracleAncillaState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι)) (m : Fin 4) :
    postOracleAncillaState φ m =
      Cslib.Quantum.unitaryEquiv (oracleAncillaUnitary (boolFun m)) φ := by
  rfl

/-- Average success probability of a general POVM `M` on an ancilla-assisted probe state `|φ⟩`. -/
noncomputable def povmSuccessProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι))
    (M : Cslib.Quantum.POVM (Fin 4) ((Fin 2 → Bool) × ι)) : ℝ :=
  (1 / 4 : ℝ) * ∑ m : Fin 4, M.prob (postOracleAncillaState φ m) m

/-- Explicit sum formula for `unitarySuccessProb`. -/
theorem unitarySuccessProb_eq (U₀ U₁ : Cslib.Quantum.Gate 2) :
    unitarySuccessProb U₀ U₁ = (1 / 4 : ℝ) * ∑ m : Fin 4,
      ‖inner ℂ (Cslib.Quantum.ket (basisEquiv m))
        (Cslib.Quantum.unitaryEquiv U₁
          (postOracleState
            (Cslib.Quantum.unitaryEquiv U₀ (Cslib.Quantum.ket zeroBits)) m))‖ ^ 2 := by
  rfl

/-- Explicit sum formula for `twoQubitPovmSuccessProb`. -/
theorem twoQubitPovmSuccessProb_eq (φ : Cslib.Quantum.Qubits 2)
    (M : Cslib.Quantum.POVM (Fin 4) (Fin 2 → Bool)) :
    twoQubitPovmSuccessProb φ M = (1 / 4 : ℝ) * ∑ m : Fin 4, M.prob (postOracleState φ m) m := by
  rfl

/-- Explicit sum formula for `povmSuccessProb`. -/
theorem povmSuccessProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι))
    (M : Cslib.Quantum.POVM (Fin 4) ((Fin 2 → Bool) × ι)) :
    povmSuccessProb φ M = (1 / 4 : ℝ) * ∑ m : Fin 4, M.prob (postOracleAncillaState φ m) m := by
  rfl

/-- The unitary protocol success probability equals the two-qubit POVM success probability for
probe `|φ⟩ = U₀ |00⟩` and projective measurement `measurementPOVM U₁`. -/
theorem unitarySuccessProb_eq_povmSuccessProb (U₀ U₁ : Cslib.Quantum.Gate 2) :
    unitarySuccessProb U₀ U₁ =
      twoQubitPovmSuccessProb (Cslib.Quantum.unitaryEquiv U₀ (Cslib.Quantum.ket zeroBits))
        (measurementPOVM U₁) := by
  simp only [unitarySuccessProb, twoQubitPovmSuccessProb, measurementPOVM_prob]

/-- `|⟨m | ψ⟩|²` coincides with the computational-basis amplitude squared `|ψ_m|²`. -/
theorem norm_inner_ket_sq_eq_ofLp (ψ : Cslib.Quantum.Qubits 2) (m : Fin 4) :
    ‖inner ℂ (Cslib.Quantum.ket (basisEquiv m)) ψ‖ ^ 2 = ‖ψ.ofLp (basisEquiv m)‖ ^ 2 := by
  have hinner : inner ℂ (Cslib.Quantum.ket (basisEquiv m)) ψ = ψ.ofLp (basisEquiv m) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (basisEquiv m)]
    · simp [Cslib.Quantum.ket_apply]
    · intro b _ hb
      simp [Cslib.Quantum.ket_apply, hb]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hinner]

end Papers.arxiv_2512_15901
