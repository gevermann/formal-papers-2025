module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Algebra.Field.ZMod

/-!
# Multi-Qubit Pauli Group and Unitary Representations

Formalization of the $n$-qubit Pauli group $\mathcal{G}_n$, bit-vector and phase conventions,
faithful unitary operator and matrix representations on `QuantumInformation.QubitSpace n`,
symplectic commutation characterization, and Pauli trace formulas.

## Main declarations

- `zmod2ToBool`, `phaseFactor`: bit-vector equivalence between `Fin n → ZMod 2` and
  `Fin n → Bool`, and fourth roots of unity $i^r \in \{1, i, -1, -i\}$.
- `PauliOp`, `pauliX`, `pauliY`, `pauliZ`, `pauliZAll`, `negOne`, `phasePow`: $n$-qubit Pauli
  group $\mathcal{G}_n$ with exact group multiplication and weight / $XY$-support counters.
- `PauliOp.toLinearMap`, `PauliOp.toMatrix`, `PauliOp.toLinearMap_injective`: faithful unitary
  operator and computational-basis matrix representations of $\mathcal{G}_n$.
- `PauliOp.commute_iff`, `PauliOp.commute_or_anticommute`,
  `PauliOp.commute_pauliZAll_iff_even_xyCount`: symplectic inner-product commutation law and
  commutation with $Z^{\otimes n}$.
- `PauliOp.trace_toMatrix`, `PauliOp.trace_toLinearMap`,
  `PauliOp.trace_toLinearMap_of_phaseFree`: exact trace formulas for Pauli operators.

## Source correspondence

- `arXiv:2507.10395v2`, Section II, Section IV, and Appendix A.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

section BitAndPhaseHelpers

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma zmod4_cases : ∀ r : ZMod 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide

private lemma zmod4_add_table :
    ((1 : ZMod 4) + 1 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧ ((1 : ZMod 4) + 3 = 0) ∧
    ((2 : ZMod 4) + 1 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧ ((2 : ZMod 4) + 3 = 1) ∧
    ((3 : ZMod 4) + 1 = 0) ∧ ((3 : ZMod 4) + 2 = 1) ∧ ((3 : ZMod 4) + 3 = 2) := by decide

/-- Canonical equivalence between `Fin n → ZMod 2` and `Fin n → Bool`. -/
@[expose] def zmod2ToBool (n : ℕ) : (Fin n → ZMod 2) ≃ (Fin n → Bool) where
  toFun v i := decide (v i ≠ 0)
  invFun b i := if b i then 1 else 0
  left_inv v := by ext i; rcases zmod2_cases (v i) with h | h <;> simp [h]
  right_inv b := by ext i; cases h : b i <;> simp [h]

@[simp, grind =] lemma zmod2ToBool_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    zmod2ToBool n v i = decide (v i ≠ 0) := rfl

@[simp, grind =] lemma zmod2ToBool_symm_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    (zmod2ToBool n).symm b i = if b i then 1 else 0 := rfl

@[simp] lemma zmod2ToBool_zero (n : ℕ) : zmod2ToBool n 0 = fun _ ↦ false := by ext i; simp

private lemma zmod2_add_ne_zero (a b : ZMod 2) :
    decide (a + b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

@[simp] lemma zmod2ToBool_add {n : ℕ} (u v : Fin n → ZMod 2) :
    zmod2ToBool n (u + v) = fun i ↦ xor (zmod2ToBool n u i) (zmod2ToBool n v i) := by
  ext i; exact zmod2_add_ne_zero (u i) (v i)

@[simp] lemma zmod2ToBool_symm_xor {n : ℕ} (a b : Fin n → Bool) :
    (zmod2ToBool n).symm (fun i ↦ xor (a i) (b i)) =
      (zmod2ToBool n).symm a + (zmod2ToBool n).symm b := by
  apply (zmod2ToBool n).injective; simp

/-- Complex phase factor $i^r \in \{1, i, -1, -i\}$ for $r \in \mathbb{Z}/4\mathbb{Z}$. -/
@[expose] noncomputable def phaseFactor (r : ZMod 4) : ℂ :=
  if r = 0 then 1 else if r = 1 then Complex.I else if r = 2 then -1 else -Complex.I

lemma phaseFactor_def (r : ZMod 4) :
    phaseFactor r =
      if r = 0 then 1 else if r = 1 then Complex.I else if r = 2 then -1 else -Complex.I := rfl

@[simp] lemma phaseFactor_zero : phaseFactor 0 = 1 := ite_eq_left rfl

@[simp] lemma phaseFactor_one : phaseFactor 1 = Complex.I := by
  rw [phaseFactor_def, ite_eq_right (by decide), ite_eq_left rfl]

@[simp] lemma phaseFactor_two : phaseFactor 2 = -1 := by
  rw [phaseFactor_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

@[simp] lemma phaseFactor_three : phaseFactor 3 = -Complex.I := by
  rw [phaseFactor_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]

lemma phaseFactor_add (r s : ZMod 4) :
    phaseFactor (r + s) = phaseFactor r * phaseFactor s := by
  rcases zmod4_cases r with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases s with rfl | rfl | rfl | rfl <;> simp [zmod4_add_table]

lemma phaseFactor_neg (r : ZMod 4) :
    phaseFactor (-r) = starRingEnd ℂ (phaseFactor r) := by
  rcases zmod4_cases r with rfl | rfl | rfl | rfl
  · simp
  · rw [show (-1 : ZMod 4) = 3 by decide]; simp
  · rw [show (-2 : ZMod 4) = 2 by decide]; simp
  · rw [show (-3 : ZMod 4) = 1 by decide]; simp

lemma phaseFactor_ne_zero (r : ZMod 4) : phaseFactor r ≠ 0 := by
  rcases zmod4_cases r with rfl | rfl | rfl | rfl <;> simp [Complex.ext_iff]

@[simp] lemma norm_phaseFactor (r : ZMod 4) : ‖phaseFactor r‖ = 1 := by
  rcases zmod4_cases r with rfl | rfl | rfl | rfl <;> simp

lemma phaseFactor_injective : Function.Injective phaseFactor := by
  intro r s hrs
  rcases zmod4_cases r with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases s with rfl | rfl | rfl | rfl <;> simp [Complex.ext_iff] at hrs ⊢
  all_goals norm_num at hrs

lemma phaseFactor_natCast (k : ℕ) : phaseFactor (k : ZMod 4) = Complex.I ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, phaseFactor_add, ih, phaseFactor_one, pow_succ]

lemma phaseFactor_two_mul_nat (k : ℕ) : phaseFactor (2 * (k : ZMod 4)) = (-1 : ℂ) ^ k := by
  rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, ← Nat.cast_mul, phaseFactor_natCast,
    pow_mul, Complex.I_sq]

lemma two_mul_nat_zmod4 (a : ℕ) : 2 * (a : ZMod 4) = if Even a then 0 else 2 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ih]
    by_cases hn : Even n
    · rw [ite_eq_left hn, ite_eq_right (Nat.not_even_iff_odd.mpr (Even.add_one hn))]; decide
    · rw [ite_eq_right hn, ite_eq_left (Nat.even_add_one.mpr hn)]; decide

lemma natCast_zmod2 (a : ℕ) : (a : ZMod 2) = if Even a then 0 else 1 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    by_cases hn : Even n
    · rw [ite_eq_left hn, ite_eq_right (Nat.not_even_iff_odd.mpr (Even.add_one hn))]; decide
    · rw [ite_eq_right hn, ite_eq_left (Nat.even_add_one.mpr hn)]; decide

lemma negOne_pow_card_filter_eq_prod {n : ℕ} (p : Fin n → Bool) :
    (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ p j).card =
      ∏ j : Fin n, if p j then (-1 : ℂ) else 1 := by
  rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum Finset.univ]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; cases p j <;> simp

private lemma two_mul_card_filter_add {n : ℕ} (p q : Fin n → Bool) :
    2 * ((Finset.univ.filter fun j : Fin n ↦ p j).card : ZMod 4) +
        2 * ((Finset.univ.filter fun j : Fin n ↦ q j).card : ZMod 4) =
      2 * ((Finset.univ.filter fun j : Fin n ↦ xor (p j) (q j)).card : ZMod 4) := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; cases p j <;> cases q j <;> rfl

end BitAndPhaseHelpers

section PauliGroupSection

/-- Element $i^r \prod_{j=0}^{n-1} X_j^{x_j} Z_j^{z_j}$ of the $n$-qubit Pauli group
$\mathcal{G}_n$. -/
@[ext]
structure PauliOp (n : ℕ) where
  /-- Fourth-root-of-unity phase exponent $r \in \mathbb{Z}/4\mathbb{Z}$ representing $i^r$. -/
  phase : ZMod 4
  /-- Boolean support vector of Pauli-$X$ factors across the $n$ qubits. -/
  xVec : Fin n → Bool
  /-- Boolean support vector of Pauli-$Z$ factors across the $n$ qubits. -/
  zVec : Fin n → Bool

/-- Equivalence between `PauliOp n` and its `(phase, xVec, zVec)` coordinates. -/
@[expose] def pauliEquiv (n : ℕ) : PauliOp n ≃ ZMod 4 × (Fin n → Bool) × (Fin n → Bool) where
  toFun g := (g.phase, g.xVec, g.zVec); invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

instance (n : ℕ) : Fintype (PauliOp n) := Fintype.ofEquiv _ (pauliEquiv n).symm
instance (n : ℕ) : DecidableEq (PauliOp n) := Equiv.decidableEq (pauliEquiv n)

/-- Multiplication in $\mathcal{G}_n$ with anticommutation sign $Z_j X_j = i^2 X_j Z_j$. -/
@[expose] def pauliMul {n : ℕ} (g h : PauliOp n) : PauliOp n where
  phase := g.phase + h.phase +
    2 * ((Finset.univ.filter fun j : Fin n ↦ g.zVec j && h.xVec j).card : ZMod 4)
  xVec j := xor (g.xVec j) (h.xVec j)
  zVec j := xor (g.zVec j) (h.zVec j)

/-- Identity operator $I^{\otimes n} \in \mathcal{G}_n$. -/
@[expose] def pauliOne (n : ℕ) : PauliOp n where phase := 0; xVec _ := false; zVec _ := false

/-- Multiplicative inverse in $\mathcal{G}_n$. -/
@[expose] def pauliInv {n : ℕ} (g : PauliOp n) : PauliOp n where
  phase := -g.phase +
    2 * ((Finset.univ.filter fun j : Fin n ↦ g.zVec j && g.xVec j).card : ZMod 4)
  xVec := g.xVec; zVec := g.zVec

instance (n : ℕ) : Group (PauliOp n) where
  mul := pauliMul; one := pauliOne n; inv := pauliInv
  mul_assoc a b c := by
    change pauliMul (pauliMul a b) c = pauliMul a (pauliMul b c)
    ext j
    · simp only [pauliMul]
      have h1 :
          2 * ((Finset.univ.filter fun j : Fin n ↦ a.zVec j && b.xVec j).card : ZMod 4) +
            2 * ((Finset.univ.filter fun j : Fin n ↦
              xor (a.zVec j) (b.zVec j) && c.xVec j).card : ZMod 4) =
          2 * ((Finset.univ.filter fun j : Fin n ↦ b.zVec j && c.xVec j).card : ZMod 4) +
            2 * ((Finset.univ.filter fun j : Fin n ↦
              a.zVec j && xor (b.xVec j) (c.xVec j)).card : ZMod 4) := by
        rw [two_mul_card_filter_add, two_mul_card_filter_add]
        simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases a.zVec j <;> cases b.xVec j <;> cases b.zVec j <;>
          cases c.xVec j <;> decide
      calc
        a.phase + b.phase +
            2 * ((Finset.univ.filter fun j : Fin n ↦ a.zVec j && b.xVec j).card : ZMod 4) +
            c.phase +
            2 * ((Finset.univ.filter fun j : Fin n ↦
              xor (a.zVec j) (b.zVec j) && c.xVec j).card : ZMod 4)
          = a.phase + (b.phase + c.phase) +
              (2 * ((Finset.univ.filter fun j : Fin n ↦ a.zVec j && b.xVec j).card : ZMod 4) +
                2 * ((Finset.univ.filter fun j : Fin n ↦
                  xor (a.zVec j) (b.zVec j) && c.xVec j).card : ZMod 4)) := by ring
        _ = a.phase + (b.phase + c.phase) +
              (2 * ((Finset.univ.filter fun j : Fin n ↦ b.zVec j && c.xVec j).card : ZMod 4) +
                2 * ((Finset.univ.filter fun j : Fin n ↦
                  a.zVec j && xor (b.xVec j) (c.xVec j)).card : ZMod 4)) := by rw [h1]
        _ = a.phase + (b.phase + c.phase +
              2 * ((Finset.univ.filter fun j : Fin n ↦ b.zVec j && c.xVec j).card : ZMod 4)) +
              2 * ((Finset.univ.filter fun j : Fin n ↦
                a.zVec j && xor (b.xVec j) (c.xVec j)).card : ZMod 4) := by ring
    · simp [pauliMul]
    · simp [pauliMul]
  one_mul a := by change pauliMul (pauliOne n) a = a; ext <;> simp [pauliMul, pauliOne]
  mul_one a := by change pauliMul a (pauliOne n) = a; ext <;> simp [pauliMul, pauliOne]
  inv_mul_cancel a := by
    change pauliMul (pauliInv a) a = pauliOne n
    ext j
    · let k := (Finset.univ.filter fun j : Fin n ↦ a.zVec j && a.xVec j).card
      have hk1 : (Finset.univ.filter fun j : Fin n ↦ (pauliInv a).zVec j && a.xVec j).card = k :=
        rfl
      have hk2 : (Finset.univ.filter fun j : Fin n ↦ a.zVec j && a.xVec j).card = k := rfl
      change (-a.phase +
          2 * ((Finset.univ.filter fun j : Fin n ↦ (pauliInv a).zVec j && a.xVec j).card :
            ZMod 4)) + a.phase +
          2 * ((Finset.univ.filter fun j : Fin n ↦ a.zVec j && a.xVec j).card : ZMod 4) = 0
      rw [hk1, hk2]
      rw [show (-a.phase + 2 * (k : ZMod 4)) + a.phase + 2 * (k : ZMod 4) =
        (4 : ZMod 4) * (k : ZMod 4) by ring, show (4 : ZMod 4) = 0 by decide, zero_mul]
    · simp [pauliMul, pauliInv, pauliOne]
    · simp [pauliMul, pauliInv, pauliOne]

@[simp, grind =] lemma one_phase {n : ℕ} : (1 : PauliOp n).phase = 0 := rfl
@[simp, grind =] lemma one_xVec {n : ℕ} (j : Fin n) : (1 : PauliOp n).xVec j = false := rfl
@[simp, grind =] lemma one_zVec {n : ℕ} (j : Fin n) : (1 : PauliOp n).zVec j = false := rfl

@[simp, grind =] lemma mul_phase {n : ℕ} (g h : PauliOp n) :
    (g * h).phase = g.phase + h.phase +
      2 * ((Finset.univ.filter fun j : Fin n ↦ g.zVec j && h.xVec j).card : ZMod 4) := rfl

@[simp, grind =] lemma mul_xVec {n : ℕ} (g h : PauliOp n) (j : Fin n) :
    (g * h).xVec j = xor (g.xVec j) (h.xVec j) := rfl

@[simp, grind =] lemma mul_zVec {n : ℕ} (g h : PauliOp n) (j : Fin n) :
    (g * h).zVec j = xor (g.zVec j) (h.zVec j) := rfl

@[simp, grind =] lemma inv_phase {n : ℕ} (g : PauliOp n) :
    g⁻¹.phase = -g.phase +
      2 * ((Finset.univ.filter fun j : Fin n ↦ g.zVec j && g.xVec j).card : ZMod 4) := rfl

@[simp, grind =] lemma inv_xVec {n : ℕ} (g : PauliOp n) : g⁻¹.xVec = g.xVec := rfl
@[simp, grind =] lemma inv_zVec {n : ℕ} (g : PauliOp n) : g⁻¹.zVec = g.zVec := rfl

/-- Scalar phase element $i^\alpha I^{\otimes n} \in \mathcal{G}_n$. -/
@[expose] def phasePow {n : ℕ} (α : ZMod 4) : PauliOp n where
  phase := α; xVec _ := false; zVec _ := false

@[simp, grind =] lemma phasePow_phase {n : ℕ} (α : ZMod 4) :
    (phasePow (n := n) α).phase = α := rfl

@[simp, grind =] lemma phasePow_xVec {n : ℕ} (α : ZMod 4) (j : Fin n) :
    (phasePow (n := n) α).xVec j = false := rfl

@[simp, grind =] lemma phasePow_zVec {n : ℕ} (α : ZMod 4) (j : Fin n) :
    (phasePow (n := n) α).zVec j = false := rfl

@[simp] lemma phasePow_zero {n : ℕ} : phasePow (n := n) 0 = 1 := rfl

/-- Negated identity $-I^{\otimes n} = i^2 I^{\otimes n} \in \mathcal{G}_n$. -/
@[expose] def negOne {n : ℕ} : PauliOp n := phasePow 2
lemma negOne_def {n : ℕ} : (negOne : PauliOp n) = phasePow 2 := rfl
@[simp, grind =] lemma negOne_phase {n : ℕ} : (negOne (n := n)).phase = 2 := rfl
@[simp, grind =] lemma negOne_xVec {n : ℕ} (j : Fin n) : (negOne (n := n)).xVec j = false := rfl
@[simp, grind =] lemma negOne_zVec {n : ℕ} (j : Fin n) : (negOne (n := n)).zVec j = false := rfl

lemma negOne_ne_one {n : ℕ} : (negOne : PauliOp n) ≠ 1 := fun h ↦ by
  have hp := congrArg PauliOp.phase h
  rw [negOne_phase, one_phase] at hp
  exact absurd hp (by decide)

/-- Predicate asserting that `g.phase = 0` in the $X^{\mathbf{a}} Z^{\mathbf{b}}$ normal-form
decomposition $i^r X^{\mathbf{a}} Z^{\mathbf{b}}$ of $g \in \mathcal{G}_n$ (whereas elements of
$\bar{\mathcal{G}}_n = \{I, X, Y, Z\}^{\otimes n}$ such as single-site $Y_i = i X_i Z_i$ have
`phase = 1` in `X`/`Z` form). -/
@[expose] def phaseFree {n : ℕ} (g : PauliOp n) : Prop := g.phase = 0
lemma phaseFree_def {n : ℕ} (g : PauliOp n) : phaseFree g ↔ g.phase = 0 := Iff.rfl
@[simp, grind =] lemma phaseFree_iff {n : ℕ} (g : PauliOp n) : phaseFree g ↔ g.phase = 0 := Iff.rfl

/-- Single-qubit Pauli-$X$ operator on site $i$. -/
@[expose] def pauliX {n : ℕ} (i : Fin n) : PauliOp n where
  phase := 0; xVec j := decide (j = i); zVec _ := false

/-- Single-qubit Pauli-$Z$ operator on site $i$. -/
@[expose] def pauliZ {n : ℕ} (i : Fin n) : PauliOp n where
  phase := 0; xVec _ := false; zVec j := decide (j = i)

/-- Single-qubit Pauli-$Y$ operator $Y_i = i X_i Z_i$ on site $i$. -/
@[expose] def pauliY {n : ℕ} (i : Fin n) : PauliOp n where
  phase := 1; xVec j := decide (j = i); zVec j := decide (j = i)

/-- Global transversal Pauli-$Z$ operator $Z^{\otimes n} \in \mathcal{G}_n$. -/
@[expose] def pauliZAll {n : ℕ} : PauliOp n where phase := 0; xVec _ := false; zVec _ := true

@[simp, grind =] lemma pauliX_phase {n : ℕ} (i : Fin n) : (pauliX i).phase = 0 := rfl
@[simp, grind =] lemma pauliX_xVec {n : ℕ} (i j : Fin n) :
    (pauliX i).xVec j = decide (j = i) := rfl
@[simp, grind =] lemma pauliX_zVec {n : ℕ} (i j : Fin n) : (pauliX i).zVec j = false := rfl
@[simp, grind =] lemma pauliZ_phase {n : ℕ} (i : Fin n) : (pauliZ i).phase = 0 := rfl
@[simp, grind =] lemma pauliZ_xVec {n : ℕ} (i j : Fin n) : (pauliZ i).xVec j = false := rfl
@[simp, grind =] lemma pauliZ_zVec {n : ℕ} (i j : Fin n) :
    (pauliZ i).zVec j = decide (j = i) := rfl
@[simp, grind =] lemma pauliY_phase {n : ℕ} (i : Fin n) : (pauliY i).phase = 1 := rfl
@[simp, grind =] lemma pauliY_xVec {n : ℕ} (i j : Fin n) :
    (pauliY i).xVec j = decide (j = i) := rfl
@[simp, grind =] lemma pauliY_zVec {n : ℕ} (i j : Fin n) :
    (pauliY i).zVec j = decide (j = i) := rfl
@[simp, grind =] lemma pauliZAll_phase {n : ℕ} : (pauliZAll (n := n)).phase = 0 := rfl
@[simp, grind =] lemma pauliZAll_xVec {n : ℕ} (j : Fin n) :
    (pauliZAll (n := n)).xVec j = false := rfl
@[simp, grind =] lemma pauliZAll_zVec {n : ℕ} (j : Fin n) :
    (pauliZAll (n := n)).zVec j = true := rfl

/-- Pauli weight of $g \in \mathcal{G}_n$. -/
@[expose] def PauliOp.weight {n : ℕ} (g : PauliOp n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ g.xVec i || g.zVec i).card

lemma PauliOp.weight_def {n : ℕ} (g : PauliOp n) :
    g.weight = (Finset.univ.filter fun i : Fin n ↦ g.xVec i || g.zVec i).card := rfl

@[simp] lemma PauliOp.weight_one {n : ℕ} : (1 : PauliOp n).weight = 0 := by
  simp [PauliOp.weight_def]

@[simp] lemma PauliOp.weight_inv {n : ℕ} (g : PauliOp n) : g⁻¹.weight = g.weight := rfl

/-- Number of qubit coordinates where $g \in \mathcal{G}_n$ has an $X$ or $Y$ component. -/
@[expose] def PauliOp.xyCount {n : ℕ} (g : PauliOp n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ g.xVec i).card

lemma PauliOp.xyCount_def {n : ℕ} (g : PauliOp n) :
    g.xyCount = (Finset.univ.filter fun i : Fin n ↦ g.xVec i).card := rfl

@[simp] lemma PauliOp.xyCount_one {n : ℕ} : (1 : PauliOp n).xyCount = 0 := by
  simp [PauliOp.xyCount_def]

@[simp] lemma PauliOp.xyCount_pauliZAll {n : ℕ} : (pauliZAll (n := n)).xyCount = 0 := by
  simp [PauliOp.xyCount_def]

private lemma pauliPhase_mul_eq {n : ℕ} (g h : PauliOp n) (u : Fin n → Bool) :
    phaseFactor (g * h).phase *
      (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ (g * h).zVec j && u j).card =
    (phaseFactor g.phase *
      (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ g.zVec j && xor (u j) (h.xVec j)).card) *
    (phaseFactor h.phase *
      (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ h.zVec j && u j).card) := by
  rw [negOne_pow_card_filter_eq_prod, negOne_pow_card_filter_eq_prod,
    negOne_pow_card_filter_eq_prod]
  simp only [mul_phase, mul_zVec]
  rw [phaseFactor_add, phaseFactor_add, phaseFactor_two_mul_nat, negOne_pow_card_filter_eq_prod]
  have hprod :
      (∏ j : Fin n, if (g.zVec j && h.xVec j) = true then (-1 : ℂ) else 1) *
        (∏ j : Fin n, if (xor (g.zVec j) (h.zVec j) && u j) = true then (-1 : ℂ) else 1) =
      (∏ j : Fin n, if (g.zVec j && xor (u j) (h.xVec j)) = true then (-1 : ℂ) else 1) *
        (∏ j : Fin n, if (h.zVec j && u j) = true then (-1 : ℂ) else 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases g.zVec j <;> cases h.zVec j <;> cases u j <;> cases h.xVec j <;> norm_num
  calc
    phaseFactor g.phase * phaseFactor h.phase *
        (∏ j : Fin n, if (g.zVec j && h.xVec j) = true then (-1 : ℂ) else 1) *
        (∏ j : Fin n, if (xor (g.zVec j) (h.zVec j) && u j) = true then (-1 : ℂ) else 1)
      = (phaseFactor g.phase * phaseFactor h.phase) *
          ((∏ j : Fin n, if (g.zVec j && h.xVec j) = true then (-1 : ℂ) else 1) *
            (∏ j : Fin n,
              if (xor (g.zVec j) (h.zVec j) && u j) = true then (-1 : ℂ) else 1)) := by ring
    _ = (phaseFactor g.phase * phaseFactor h.phase) *
          ((∏ j : Fin n, if (g.zVec j && xor (u j) (h.xVec j)) = true then (-1 : ℂ) else 1) *
            (∏ j : Fin n, if (h.zVec j && u j) = true then (-1 : ℂ) else 1)) := by rw [hprod]
    _ = (phaseFactor g.phase *
          ∏ j : Fin n, if (g.zVec j && xor (u j) (h.xVec j)) = true then (-1 : ℂ) else 1) *
          (phaseFactor h.phase *
            ∏ j : Fin n, if (h.zVec j && u j) = true then (-1 : ℂ) else 1) := by ring

/-- Action of a Pauli operator $g \in \mathcal{G}_n$ on `QuantumInformation.QubitSpace n`. -/
@[expose] noncomputable def pauliActionFun {n : ℕ} (g : PauliOp n)
    (ψ : QuantumInformation.QubitSpace n) : QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 fun y : Fin n → Bool ↦
    phaseFactor g.phase *
      (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ g.zVec j && xor (y j) (g.xVec j)).card *
      ψ.ofLp (fun j ↦ xor (y j) (g.xVec j))

/-- Faithful unitary representation of $\mathcal{G}_n$ on `QuantumInformation.QubitSpace n`. -/
@[expose] noncomputable def PauliOp.toLinearMap {n : ℕ} :
    PauliOp n →* (QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n) where
  toFun g :=
    { toFun := pauliActionFun g
      map_add' := fun ψ φ ↦ by ext y; simp [pauliActionFun, mul_add]
      map_smul' := fun c ψ ↦ by ext y; simp [pauliActionFun, mul_left_comm] }
  map_one' := by ext ψ y; simp [pauliActionFun]
  map_mul' g h := by
    apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
    simp only [pauliActionFun, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    have hp := pauliPhase_mul_eq g h (fun j ↦ xor (y j) (xor (g.xVec j) (h.xVec j)))
    have hxor : ∀ j : Fin n, xor (xor (y j) (xor (g.xVec j) (h.xVec j))) (h.xVec j) =
        xor (y j) (g.xVec j) := fun j ↦ by simp
    simp_rw [hxor] at hp
    simp only [mul_xVec]
    calc
      phaseFactor (g * h).phase *
          (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
            (g * h).zVec j && xor (y j) (xor (g.xVec j) (h.xVec j))).card *
          ψ.ofLp (fun j ↦ xor (y j) (xor (g.xVec j) (h.xVec j)))
        = (phaseFactor g.phase *
            (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
              g.zVec j && xor (y j) (g.xVec j)).card) *
          (phaseFactor h.phase *
            (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
              h.zVec j && xor (y j) (xor (g.xVec j) (h.xVec j))).card) *
          ψ.ofLp (fun j ↦ xor (y j) (xor (g.xVec j) (h.xVec j))) := by rw [hp]
      _ = phaseFactor g.phase *
            (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
              g.zVec j && xor (y j) (g.xVec j)).card *
            (phaseFactor h.phase *
              (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
                h.zVec j && xor (xor (y j) (g.xVec j)) (h.xVec j)).card *
              ψ.ofLp (fun j ↦ xor (xor (y j) (g.xVec j)) (h.xVec j))) := by
          simp only [Bool.xor_assoc]; ring

@[simp, grind =] lemma PauliOp.toLinearMap_apply {n : ℕ} (g : PauliOp n)
    (ψ : QuantumInformation.QubitSpace n) (y : Fin n → Bool) :
    (g.toLinearMap ψ).ofLp y =
      phaseFactor g.phase *
        (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ g.zVec j && xor (y j) (g.xVec j)).card *
        ψ.ofLp (fun j ↦ xor (y j) (g.xVec j)) := rfl

lemma PauliOp.toLinearMap_ket {n : ℕ} (g : PauliOp n) (u : Fin n → Bool) :
    g.toLinearMap (QuantumInformation.ket u) =
      (phaseFactor g.phase *
        (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ g.zVec j && u j).card) •
        QuantumInformation.ket (fun j ↦ xor (u j) (g.xVec j)) := by
  ext y
  rw [PauliOp.toLinearMap_apply, PiLp.smul_apply, smul_eq_mul,
    QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  by_cases hy : y = fun j ↦ xor (u j) (g.xVec j)
  · subst hy
    have hxy : ∀ j : Fin n, xor (xor (u j) (g.xVec j)) (g.xVec j) = u j := fun j ↦ by simp
    simp [hxy]
  · have hne : (fun j : Fin n ↦ xor (y j) (g.xVec j)) ≠ u := fun heq ↦ hy <| by
      ext j; rw [← heq]; simp
    rw [ite_eq_right hne, ite_eq_right hy, mul_zero, mul_zero]

lemma phasePow_toLinearMap {n : ℕ} (α : ZMod 4) :
    (phasePow (n := n) α).toLinearMap =
      phaseFactor α • (LinearMap.id : QuantumInformation.QubitSpace n →ₗ[ℂ] _) := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [PauliOp.toLinearMap_apply]
  have h0 : (Finset.univ.filter fun j : Fin n ↦
      (phasePow (n := n) α).zVec j && xor (y j) ((phasePow (n := n) α).xVec j)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ by simp)
  rw [h0]; simp

lemma pauliX_toLinearMap {n : ℕ} (i : Fin n) :
    (pauliX i).toLinearMap = QuantumInformation.pauliXOp i := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  simp only [PauliOp.toLinearMap_apply, pauliX_phase, phaseFactor_zero, pauliX_zVec,
    Bool.false_and, one_mul, pauliX_xVec, QuantumInformation.pauliXOp_apply]
  have hflip : (fun j : Fin n ↦ xor (y j) (decide (j = i))) = QuantumInformation.bitFlip i y := by
    ext j; by_cases hj : j = i
    · subst hj; simp [QuantumInformation.bitFlip_same]
    · simp [hj, QuantumInformation.bitFlip_ne y hj]
  simp [hflip]

lemma pauliZ_toLinearMap {n : ℕ} (i : Fin n) :
    (pauliZ i).toLinearMap = QuantumInformation.pauliZOp i := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [PauliOp.toLinearMap_apply]
  have hcard : (Finset.univ.filter fun j : Fin n ↦
      (pauliZ i).zVec j && xor (y j) ((pauliZ i).xVec j)).card = if y i then 1 else 0 := by
    cases hy : y i
    · have hf : (Finset.univ.filter fun j : Fin n ↦
          (pauliZ i).zVec j && xor (y j) ((pauliZ i).xVec j)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ by by_cases hj : j = i <;> simp [hj, hy]
      rw [hf, Finset.card_empty]; simp
    · have hf : (Finset.univ.filter fun j : Fin n ↦
          (pauliZ i).zVec j && xor (y j) ((pauliZ i).xVec j)) = {i} := by
        ext j; rw [Finset.mem_filter]; by_cases hj : j = i <;> simp [hj, hy]
      rw [hf, Finset.card_singleton]; simp
  have hp : (pauliZ i).phase = 0 := rfl
  have hx : (fun j : Fin n ↦ xor (y j) ((pauliZ i).xVec j)) = y := by ext j; simp
  rw [hp, phaseFactor_zero, one_mul, hcard, hx]
  cases hy : y i <;> simp [QuantumInformation.pauliZOp_apply, hy]

lemma pauliY_toLinearMap {n : ℕ} (i : Fin n) :
    (pauliY i).toLinearMap = QuantumInformation.pauliYOp i := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  have hcomp : pauliY i = phasePow 1 * (pauliX i * pauliZ i) := by ext <;> simp [add_comm]
  rw [hcomp, map_mul, map_mul, phasePow_toLinearMap, pauliX_toLinearMap, pauliZ_toLinearMap,
    phaseFactor_one]
  change Complex.I *
      ((QuantumInformation.pauliXOp i) ((QuantumInformation.pauliZOp i) ψ)).ofLp y =
    (QuantumInformation.pauliYOp i ψ).ofLp y
  rw [QuantumInformation.pauliXOp_apply, QuantumInformation.pauliZOp_apply,
    QuantumInformation.pauliYOp_apply, QuantumInformation.bitFlip_same,
    QuantumInformation.bitSpin_not]
  push_cast; ring

lemma PauliOp.inner_toLinearMap {n : ℕ} (g : PauliOp n)
    (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪g.toLinearMap ψ, g.toLinearMap φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y j ↦ xor (y j) (g.xVec j), invFun := fun y j ↦ xor (y j) (g.xVec j)
      left_inv := fun y ↦ by ext j; simp, right_inv := fun y ↦ by ext j; simp }
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun y _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, PauliOp.toLinearMap_apply, PauliOp.toLinearMap_apply]
  simp only [map_mul, map_pow, map_neg, map_one]
  have hp : phaseFactor g.phase * (starRingEnd ℂ) (phaseFactor g.phase) = 1 := by
    rw [← phaseFactor_neg, ← phaseFactor_add, add_neg_cancel, phaseFactor_zero]
  have hs : ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
        g.zVec j && xor (y j) (g.xVec j)).card) *
      ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
        g.zVec j && xor (y j) (g.xVec j)).card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  change (phaseFactor g.phase * (-1 : ℂ) ^ _ * φ.ofLp (e y)) *
    ((starRingEnd ℂ) (phaseFactor g.phase) * (-1 : ℂ) ^ _ * (starRingEnd ℂ) (ψ.ofLp (e y))) =
    φ.ofLp (e y) * (starRingEnd ℂ) (ψ.ofLp (e y))
  linear_combination
    ((-1 : ℂ) ^ _ * (-1 : ℂ) ^ _ * φ.ofLp (e y) * (starRingEnd ℂ) (ψ.ofLp (e y))) * hp +
      (φ.ofLp (e y) * (starRingEnd ℂ) (ψ.ofLp (e y))) * hs

@[simp] lemma PauliOp.norm_toLinearMap {n : ℕ} (g : PauliOp n)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖g.toLinearMap ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), g.inner_toLinearMap, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

theorem PauliOp.toLinearMap_injective {n : ℕ} :
    Function.Injective (PauliOp.toLinearMap (n := n)) := by
  intro g h hgh
  have hx : g.xVec = h.xVec ∧ g.phase = h.phase := by
    have hk := congrArg (fun T : QuantumInformation.QubitSpace n →ₗ[ℂ] _ ↦
      (T (QuantumInformation.ket fun _ ↦ false)).ofLp g.xVec) hgh
    simp only [PauliOp.toLinearMap_ket, PiLp.smul_apply, QuantumInformation.ket_apply,
      smul_eq_mul, Bool.false_bne, Bool.and_false] at hk
    have h0 : (Finset.univ.filter fun _ : Fin n ↦ false = true).card = 0 := by simp
    rw [h0, pow_zero, mul_one, mul_one] at hk
    by_cases hxh : g.xVec = h.xVec
    · have hfun : (g.xVec = fun j ↦ h.xVec j) := hxh ▸ rfl
      simp only [hfun, ↓reduceIte, mul_one] at hk
      exact ⟨hxh, phaseFactor_injective hk⟩
    · have hfun : ¬ (g.xVec = fun j ↦ h.xVec j) := fun heq ↦ hxh (funext (congrFun heq))
      simp only [hfun, ↓reduceIte, mul_one, mul_zero] at hk
      exact absurd hk (phaseFactor_ne_zero g.phase)
  rcases hx with ⟨hxv, hp⟩
  ext j
  · exact hp
  · exact congrFun hxv j
  · let u : Fin n → Bool := fun i ↦ decide (i = j)
    have hk := congrArg (fun T : QuantumInformation.QubitSpace n →ₗ[ℂ] _ ↦
      (T (QuantumInformation.ket u)).ofLp (fun i ↦ xor (u i) (g.xVec i))) hgh
    have hcard (z : Fin n → Bool) :
        (Finset.univ.filter fun i : Fin n ↦ z i && u i).card = if z j then 1 else 0 := by
      cases hz : z j
      · have hf : (Finset.univ.filter fun i : Fin n ↦ z i && u i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ ↦ by by_cases hij : i = j <;> simp [u, hij, hz]
        rw [hf, Finset.card_empty]; simp
      · have hf : (Finset.univ.filter fun i : Fin n ↦ z i && u i) = {j} := by
          ext i; by_cases hij : i = j <;> simp [u, hij, hz]
        rw [hf, Finset.card_singleton]; simp
    have hid : (fun i : Fin n ↦ xor (u i) (h.xVec i)) = fun i ↦ xor (u i) (g.xVec i) := by
      rw [hxv]
    simp only [PauliOp.toLinearMap_ket, PiLp.smul_apply, QuantumInformation.ket_apply,
      smul_eq_mul, hp, hid, ↓reduceIte, mul_one, hcard] at hk
    have hpow := mul_left_cancel₀ (phaseFactor_ne_zero h.phase) hk
    cases hgz : g.zVec j <;> cases hhz : h.zVec j <;> simp only [hgz, hhz, Bool.false_eq_true,
      ↓reduceIte, pow_zero, pow_one] at hpow ⊢
    · norm_num at hpow
    · norm_num at hpow

/-- Matrix representation of $g \in \mathcal{G}_n$ in the computational basis. -/
@[expose] noncomputable def PauliOp.toMatrix {n : ℕ} :
    PauliOp n →* Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun g := Matrix.of fun y u ↦
    if y = (fun j ↦ xor (u j) (g.xVec j)) then
      phaseFactor g.phase *
        (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ g.zVec j && u j).card
    else 0
  map_one' := by
    ext y u
    rw [Matrix.of_apply, Matrix.one_apply, one_phase, phaseFactor_zero, one_mul]
    have h0 : (Finset.univ.filter fun j : Fin n ↦ (1 : PauliOp n).zVec j && u j).card = 0 := by
      simp
    rw [h0, pow_zero]
    by_cases hyu : y = u
    · subst hyu; have h1 : y = fun j ↦ xor (y j) ((1 : PauliOp n).xVec j) := by ext j; simp
      rw [ite_eq_left h1, ite_eq_left rfl]
    · have hne : y ≠ fun j ↦ xor (u j) ((1 : PauliOp n).xVec j) := fun h ↦ hyu <| by
        ext j; simpa using congrFun h j
      rw [ite_eq_right hne, ite_eq_right hyu]
  map_mul' g h := by
    ext y u; simp only [Matrix.mul_apply, Matrix.of_apply]
    let x₀ : Fin n → Bool := fun j ↦ xor (u j) (h.xVec j)
    rw [Finset.sum_eq_single x₀]
    · have hx0 : (y = fun j ↦ xor (x₀ j) (g.xVec j)) ↔
          y = fun j ↦ xor (u j) ((g * h).xVec j) := by
        constructor <;> rintro rfl <;> ext j <;> simp [x₀, Bool.xor_comm, Bool.xor_left_comm]
      have hid : x₀ = fun j ↦ xor (u j) (h.xVec j) := rfl
      rw [ite_eq_left hid]
      by_cases hy2 : y = fun j ↦ xor (u j) ((g * h).xVec j)
      · rw [ite_eq_left (hx0.mpr hy2), ite_eq_left hy2, pauliPhase_mul_eq g h u]
      · rw [ite_eq_right (fun h1 ↦ absurd (hx0.mp h1) hy2), ite_eq_right hy2, zero_mul]
    · intro x _ hx; rw [ite_eq_right hx, mul_zero]
    · intro hbad; exact absurd (Finset.mem_univ x₀) hbad

@[simp, grind =] lemma PauliOp.toMatrix_apply {n : ℕ} (g : PauliOp n) (y u : Fin n → Bool) :
    g.toMatrix y u =
      if y = (fun j ↦ xor (u j) (g.xVec j)) then
        phaseFactor g.phase *
          (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ g.zVec j && u j).card
      else 0 := rfl

lemma PauliOp.toMatrix_apply_eq_inner {n : ℕ} (g : PauliOp n) (y u : Fin n → Bool) :
    g.toMatrix y u = ⟪QuantumInformation.ket y, g.toLinearMap (QuantumInformation.ket u)⟫_ℂ := by
  rw [QuantumInformation.inner_ket_left, PauliOp.toLinearMap_ket, PiLp.smul_apply,
    QuantumInformation.ket_apply, smul_eq_mul, PauliOp.toMatrix_apply]
  split_ifs <;> simp

lemma PauliOp.toMatrix_conjTranspose {n : ℕ} (g : PauliOp n) :
    g.toMatrix.conjTranspose = (g⁻¹).toMatrix := by
  ext y u
  rw [Matrix.conjTranspose_apply, RCLike.star_def, PauliOp.toMatrix_apply_eq_inner,
    PauliOp.toMatrix_apply_eq_inner, inner_conj_symm]
  have hinv := g.inner_toLinearMap (QuantumInformation.ket y)
    ((g⁻¹).toLinearMap (QuantumInformation.ket u))
  have hmul : g.toLinearMap ((g⁻¹).toLinearMap (QuantumInformation.ket u)) =
      QuantumInformation.ket u := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rwa [hmul] at hinv

private lemma two_mul_cases_zmod4 (a b : ℕ) :
    2 * (a : ZMod 4) = 2 * (b : ZMod 4) ∨ 2 * (a : ZMod 4) = 2 + 2 * (b : ZMod 4) := by
  rw [two_mul_nat_zmod4 a, two_mul_nat_zmod4 b]; split_ifs <;> decide

theorem PauliOp.commute_iff {n : ℕ} (g h : PauliOp n) :
    Commute g h ↔
      (∑ j : Fin n,
        ((if g.xVec j then (1 : ZMod 2) else 0) * (if h.zVec j then 1 else 0) +
          (if g.zVec j then 1 else 0) * (if h.xVec j then 1 else 0))) = 0 := by
  have hcomm : Commute g h ↔
      2 * ((Finset.univ.filter fun j : Fin n ↦ g.zVec j && h.xVec j).card : ZMod 4) =
        2 * ((Finset.univ.filter fun j : Fin n ↦ h.zVec j && g.xVec j).card : ZMod 4) := by
    rw [Commute, SemiconjBy, PauliOp.ext_iff]
    constructor
    · intro hp; have hp1 := hp.1; simp only [mul_phase] at hp1; linear_combination hp1
    · intro hp; refine ⟨?_, ?_, ?_⟩
      · simp only [mul_phase]; linear_combination hp
      · ext j; exact Bool.xor_comm (g.xVec j) (h.xVec j)
      · ext j; exact Bool.xor_comm (g.zVec j) (h.zVec j)
  rw [hcomm]
  have hmod2 (a b : ℕ) :
      (2 * (a : ZMod 4) = 2 * (b : ZMod 4)) ↔ ((a : ZMod 2) + (b : ZMod 2) = 0) := by
    rw [two_mul_nat_zmod4 a, two_mul_nat_zmod4 b, natCast_zmod2 a, natCast_zmod2 b]
    by_cases ha : Even a <;> by_cases hb : Even b
    · simp only [ha, hb, ↓reduceIte]; decide
    · simp only [ha, hb, ↓reduceIte]; decide
    · simp only [ha, hb, ↓reduceIte]; decide
    · simp only [ha, hb, ↓reduceIte]; decide
  rw [hmod2, Finset.card_filter, Finset.card_filter]
  simp only [Nat.cast_sum, ← Finset.sum_add_distrib]
  have hsum : (∑ x : Fin n,
      (((if (g.zVec x && h.xVec x) = true then 1 else 0 : ℕ) : ZMod 2) +
        ((if (h.zVec x && g.xVec x) = true then 1 else 0 : ℕ) : ZMod 2))) =
      ∑ j : Fin n,
        ((if g.xVec j then (1 : ZMod 2) else 0) * (if h.zVec j then 1 else 0) +
          (if g.zVec j then 1 else 0) * (if h.xVec j then 1 else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases g.xVec j <;> cases g.zVec j <;> cases h.xVec j <;> cases h.zVec j <;> decide
  rw [hsum]

@[simp] lemma PauliOp.commute_phasePow_mul_left {n : ℕ} (g : PauliOp n) (α : ZMod 4)
    (h : PauliOp n) :
    Commute g (phasePow α * h) ↔ Commute g h := by simp [PauliOp.commute_iff]

lemma PauliOp.commute_or_anticommute {n : ℕ} (g h : PauliOp n) :
    g * h = h * g ∨ g * h = negOne * (h * g) := by
  rcases two_mul_cases_zmod4
      (Finset.univ.filter fun j : Fin n ↦ g.zVec j && h.xVec j).card
      (Finset.univ.filter fun j : Fin n ↦ h.zVec j && g.xVec j).card with hp | hp
  · left; ext j
    · simp only [mul_phase, Finset.card_filter] at hp ⊢; linear_combination hp
    · simp [Bool.xor_comm]
    · simp [Bool.xor_comm]
  · right; ext j
    · dsimp [mul_phase, negOne]
      have h0 : (Finset.univ.filter fun _ : Fin n ↦ false = true).card = 0 := by simp
      simp only [Bool.false_and]; rw [h0]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      simp only [Finset.card_filter] at hp ⊢
      linear_combination hp
    · simp [Bool.xor_comm]
    · simp [Bool.xor_comm]

theorem PauliOp.commute_pauliZAll_iff_even_xyCount {n : ℕ} (g : PauliOp n) :
    Commute g pauliZAll ↔ Even g.xyCount := by
  rw [PauliOp.commute_iff, PauliOp.xyCount_def]
  simp only [pauliZAll_zVec, ↓reduceIte, mul_one, pauliZAll_xVec, Bool.false_eq_true, mul_zero,
    add_zero]
  have hsum : (∑ j : Fin n, if g.xVec j then (1 : ZMod 2) else 0) =
      ((Finset.univ.filter fun j : Fin n ↦ g.xVec j).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]; simp
  rw [hsum, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

theorem PauliOp.trace_toMatrix {n : ℕ} (g : PauliOp n) :
    g.toMatrix.trace =
      if g.xVec = (fun _ ↦ false) ∧ g.zVec = (fun _ ↦ false) then
        phaseFactor g.phase * (2 ^ n : ℂ)
      else 0 := by
  simp only [Matrix.trace, Matrix.diag, PauliOp.toMatrix_apply]
  by_cases hx : g.xVec = (fun _ ↦ false)
  · have hdiag : ∀ y : Fin n → Bool,
        (y = fun j ↦ xor (y j) (g.xVec j)) ↔ True := fun y ↦
      iff_true_intro (by ext j; simp [hx])
    simp_rw [hdiag, ite_true, ← Finset.mul_sum]
    have hprod : (∑ y : Fin n → Bool,
        (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ g.zVec j && y j).card) =
        ∏ j : Fin n, ∑ b : Bool, (-1 : ℂ) ^ (if g.zVec j && b then 1 else 0) := by
      have hterm : ∀ y : Fin n → Bool,
          (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ g.zVec j && y j).card =
            ∏ j : Fin n, (-1 : ℂ) ^ (if g.zVec j && y j then 1 else 0) := fun y ↦ by
        rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum Finset.univ]
      simp_rw [hterm]
      exact (Fintype.prod_sum fun j b ↦ (-1 : ℂ) ^ (if g.zVec j && b then 1 else 0)).symm
    rw [hprod]
    by_cases hz : g.zVec = (fun _ ↦ false)
    · rw [ite_eq_left ⟨hx, hz⟩, hz]
      have hprod2 : (∏ j : Fin n,
          ∑ b : Bool, (-1 : ℂ) ^ (if (fun _ : Fin n ↦ false) j && b then 1 else 0)) =
          (2 ^ n : ℂ) := by
        calc
          (∏ j : Fin n,
              ∑ b : Bool, (-1 : ℂ) ^ (if (fun _ : Fin n ↦ false) j && b then 1 else 0))
            = ∏ _j : Fin n, (2 : ℂ) := by
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                rw [Fintype.sum_bool]; norm_num
          _ = (2 ^ n : ℂ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod2]
    · rw [ite_eq_right (fun h ↦ absurd h.2 hz)]
      have hex : ∃ j : Fin n, g.zVec j = true := by
        by_contra hno; apply hz; ext j; cases hj : g.zVec j
        · rfl
        · exact absurd ⟨j, hj⟩ hno
      obtain ⟨j₀, hj₀⟩ := hex
      have hjz : (∑ b : Bool, (-1 : ℂ) ^ (if g.zVec j₀ && b then 1 else 0)) = 0 := by
        rw [hj₀, Fintype.sum_bool]; norm_num
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hjz, mul_zero]
  · rw [ite_eq_right (fun h ↦ absurd h.1 hx)]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : y ≠ (fun j ↦ xor (y j) (g.xVec j)) := fun heq ↦ hx <| by
      ext j; have hj := congrFun heq j
      cases hy : y j <;> cases hgx : g.xVec j <;> rw [hy, hgx] at hj <;> cases hj
    rw [ite_eq_right hne]

theorem PauliOp.trace_toLinearMap {n : ℕ} (g : PauliOp n) :
    LinearMap.trace ℂ (QuantumInformation.QubitSpace n) g.toLinearMap =
      if g.xVec = (fun _ ↦ false) ∧ g.zVec = (fun _ ↦ false) then
        phaseFactor g.phase * (2 ^ n : ℂ)
      else 0 := by
  let b := (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b g.toLinearMap, ← PauliOp.trace_toMatrix]
  congr 1; ext y u; rw [LinearMap.toMatrix_apply]
  have hbu : b u = QuantumInformation.ket u := (QuantumInformation.ket_eq_basisFun u).symm
  have hrep : ∀ ψ : QuantumInformation.QubitSpace n, b.repr ψ y = ψ.ofLp y := fun ψ ↦ by
    simp [b]
  rw [hbu, hrep, PauliOp.toMatrix_apply_eq_inner, QuantumInformation.inner_ket_left]

theorem PauliOp.trace_toLinearMap_of_phaseFree {n : ℕ} {g : PauliOp n} (hg : phaseFree g) :
    LinearMap.trace ℂ (QuantumInformation.QubitSpace n) g.toLinearMap =
      if g = 1 then (2 ^ n : ℂ) else 0 := by
  rw [PauliOp.trace_toLinearMap]
  by_cases hg1 : g = 1
  · subst hg1
    rw [ite_eq_left ⟨rfl, rfl⟩, one_phase, phaseFactor_zero, one_mul, ite_eq_left rfl]
  · have hnot : ¬ (g.xVec = (fun _ ↦ false) ∧ g.zVec = (fun _ ↦ false)) := by
      rintro ⟨hx, hz⟩; apply hg1; ext
      · exact hg
      · exact congrFun hx _
      · exact congrFun hz _
    rw [ite_eq_right hnot, ite_eq_right hg1]

end PauliGroupSection

end Papers.arxiv_2507_10395
