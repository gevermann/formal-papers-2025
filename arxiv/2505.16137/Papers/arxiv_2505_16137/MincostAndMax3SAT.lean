module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Duan, Ehab Al-Shaer, "Outsourcing
   SAT-based Verification Computations in Network Security", arXiv:2505.16137,
   https://arxiv.org/abs/2505.16137. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.16137/README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
public import Papers.arxiv_2505_16137.Defs
public import Papers.arxiv_2505_16137.MatrixRandomization
public import Papers.arxiv_2505_16137.SolutionSetRandomization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Randomizing Mincost SAT and MAX3SAT (`arXiv:2505.16137`, Sections 3.4 & 3.5)

This module formalizes Sections 3.4 and 3.5 (`main.tex:646-721`) of Qi Duan and Ehab Al-Shaer,
*"Outsourcing SAT-based Verification Computations in Network Security"* (`arXiv:2505.16137`):

- **Section 3.4 (`main.tex:646-679`) — Randomizing Mincost SAT**:
  - `MincostSAT`, `evalCost`, and `IsOptimalMincost`.
  - Preservation of solution costs under zero-cost dummy-variable extension and matrix
    multiplication randomization (`mincost_matrix_randomization_preserves_cost`).
  - Explicit `O(n B)`-clause 3CNF binary ripple-carry cost-circuit encoding `costCircuitCNF`:
    proves exact soundness, completeness, optimal-solution equivalence with binary-weighted cost
    `C'(b) = ∑_{k=0}^{B-1} 2^k b_k` whenever `∑ i, cost i < 2 ^ B`, and clause bound
    `(costCircuitCNF cost B).length ≤ 19 * n * B + n + B`.
  - Formalization notes with compiling counterexamples for Equation (2) (`main.tex:666-676`):
    total-cost bit-width overflow (`counterexample_mincost_bitwidth_overflow`) and off-by-one
    exponent parity (`counterexample_mincost_eq2_parity`).
- **Section 3.5 (`main.tex:681-721`) — Randomizing MAX3SAT**:
  - Clause-indicator CNF `max3SATIndicatorCNF` encoding `y_i ↔ (x_{i1} ∨ x_{i2} ∨ x_{i3})` for
    `1 ≤ i ≤ m`, proving exact bijection with original assignments and exact equivalence between
    MAX3SAT (`satClauseCount`), maximizing `∑ y_i`, minimizing `-∑ y_i`, and minimizing
    `∑ (1 - y_i) = countUnsat` (including 3CNF conversion via `Cslib.Logic.PL.CNF.to3CNF`).
  - Formalization note with compiling counterexample (`counterexample_max3sat_conjoined_original`)
    showing that conjoining the original CNF with the indicator formulas (`main.tex:692`) renders
    any unsatisfiable MAX3SAT instance unsatisfiable.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_16137

open Cslib.Logic.PL Matrix

/-! ## Section 3.4: Mincost SAT and Binary Cost-Circuit Encoding (`main.tex:646-679`) -/

/-- A Mincost SAT instance (`main.tex:648-664`): a CNF formula over `n` Boolean variables together
with a nonnegative integer cost `c_i` for each variable `x_i`. -/
@[ext]
structure MincostSAT (n : ℕ) where
  /-- Underlying CNF formula. -/
  formula : CNF (Fin n)
  /-- Nonnegative cost `c_i` assigned to variable `x_i`. -/
  cost : Fin n → ℕ

/-- Cost function `C(x) = ∑_{i=1}^n c_i x_i` (`main.tex:662`). -/
def evalCost {n : ℕ} (cost : Fin n → ℕ) (σ : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if σ i then cost i else 0

/-- An assignment `σ` is an optimal solution to a Mincost SAT instance if it satisfies the formula
and achieves minimum cost among all satisfying assignments. -/
def IsOptimalMincost {n : ℕ} (inst : MincostSAT n) (σ : Fin n → Bool) : Prop :=
  inst.formula.eval σ = true ∧
    ∀ τ : Fin n → Bool, inst.formula.eval τ = true → evalCost inst.cost σ ≤ evalCost inst.cost τ

/-- Zero-cost extension of `cost : Fin n → ℕ` to the `n + 2m` variables of the 0/1 linear system
(`main.tex:653-654`: all dummy variables receive cost `0`). -/
def extendZeroCost {n m : ℕ} (cost : Fin n → ℕ) : Fin (n + 2 * m) → ℕ :=
  fun col ↦ if h : col.1 < n then cost ⟨col.1, h⟩ else 0

/-- For any 0/1 solution `X` of the randomized linear system `R A X = R B`, its zero-cost-extended
cost equals the Mincost SAT cost of the extracted Boolean assignment (`main.tex:650-655`). -/
theorem mincost_matrix_randomization_preserves_cost {n m : ℕ}
    (φ : ThreeSAT n m) (cost : Fin n → ℕ)
    {R : Matrix (Fin m) (Fin m) ℤ} (hR : R.det ≠ 0)
    {X : Fin (n + 2 * m) → ℤ} (h01 : IsZeroOneVec X)
    (hsol : (R * clauseMatrix ℤ φ) *ᵥ X = R *ᵥ clauseRHS ℤ φ) :
    φ.toCNF.eval (extractAssignment X) = true ∧
      (∑ col : Fin (n + 2 * m), (extendZeroCost (m := m) cost col : ℤ) * X col) =
        (evalCost cost (extractAssignment X) : ℤ) := by
  refine ⟨theorem_1_soundness φ hR h01 hsol, ?_⟩
  rw [sum_fin_add_two_mul]
  have hdum :
      (∑ i : Fin m,
          ((extendZeroCost (m := m) cost (dummyCol1 i) : ℤ) * X (dummyCol1 i) +
            (extendZeroCost (m := m) cost (dummyCol2 i) : ℤ) * X (dummyCol2 i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : ¬ ((dummyCol1 (n := n) i).1 < n) := by rw [val_dummyCol1]; omega
    have h2 : ¬ ((dummyCol2 (n := n) i).1 < n) := by rw [val_dummyCol2]; omega
    simp only [extendZeroCost, h1, h2, ↓reduceDIte, Nat.cast_zero, zero_mul, add_zero]
  rw [hdum, add_zero, evalCost]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt : (varCol (m := m) j).1 < n := by simp [j.isLt]
  have h01j := (isZeroOneVec_iff X).1 h01 (varCol j)
  simp only [extendZeroCost, hlt, ↓reduceDIte, extractAssignment_apply]
  have hfin : (⟨(varCol (m := m) j).1, hlt⟩ : Fin n) = j := Fin.ext (val_varCol j)
  rw [hfin]
  rcases h01j with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### Binary Cost-Circuit Tseitin 3CNF (`main.tex:656-678`) -/

/-- Three 3-clauses encoding the Tseitin AND gate `w ↔ (a ∧ b)`. -/
def andGateClauses {V : Type*} (w a b : V) : CNF V :=
  [[(w, false), (a, true)],
   [(w, false), (b, true)],
   [(w, true), (a, false), (b, false)]]

/-- Three 3-clauses encoding the Tseitin OR gate `w ↔ (a ∨ b)`. -/
def orGateClauses {V : Type*} (w a b : V) : CNF V :=
  [[(w, true), (a, false)],
   [(w, true), (b, false)],
   [(w, false), (a, true), (b, true)]]

/-- Unit clause forcing `w = b`. -/
def constGateClause {V : Type*} (w : V) (b : Bool) : CNF V :=
  [[(w, b)]]

theorem eval_andGateClauses_iff {V : Type*} (σ : V → Bool) (w a b : V) :
    (andGateClauses w a b).eval σ = true ↔ σ w = (σ a && σ b) := by
  simp only [andGateClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]
  cases σ w <;> cases σ a <;> cases σ b <;> decide

theorem eval_orGateClauses_iff {V : Type*} (σ : V → Bool) (w a b : V) :
    (orGateClauses w a b).eval σ = true ↔ σ w = (σ a || σ b) := by
  simp only [orGateClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]
  cases σ w <;> cases σ a <;> cases σ b <;> decide

theorem eval_constGateClause_iff {V : Type*} (σ : V → Bool) (w : V) (b : Bool) :
    (constGateClause w b).eval σ = true ↔ σ w = b := by
  simp only [constGateClause, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]
  cases σ w <;> cases b <;> decide

/-- Every clause in `andGateClauses` has at most 3 literals. -/
theorem length_le_three_andGateClauses {V : Type*} (w a b : V)
    {c : Clause V} (hc : c ∈ andGateClauses w a b) : c.length ≤ 3 := by
  simp only [andGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp

/-- Every clause in `orGateClauses` has at most 3 literals. -/
theorem length_le_three_orGateClauses {V : Type*} (w a b : V)
    {c : Clause V} (hc : c ∈ orGateClauses w a b) : c.length ≤ 3 := by
  simp only [orGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp

/-- Every clause in `constGateClause` has at most 3 literals. -/
theorem length_le_three_constGateClause {V : Type*} (w : V) (b : Bool)
    {c : Clause V} (hc : c ∈ constGateClause w b) : c.length ≤ 3 := by
  simp only [constGateClause, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  simp

@[simp]
theorem length_andGateClauses {V : Type*} (w a b : V) :
    (andGateClauses w a b).length = 3 := by rfl

@[simp]
theorem length_orGateClauses {V : Type*} (w a b : V) :
    (orGateClauses w a b).length = 3 := by rfl

@[simp]
theorem length_constGateClause {V : Type*} (w : V) (b : Bool) :
    (constGateClause w b).length = 1 := by rfl

/-- Integer value represented in little-endian binary by a `B`-bit vector:
`∑_{k=0}^{B-1} 2^k b_k`. -/
def bitsToNat {B : ℕ} (b : Fin B → Bool) : ℕ :=
  ∑ k : Fin B, if b k then 2 ^ k.1 else 0

/-- Binary evaluation of the first `r` bits of `b : Fin B → Bool`. -/
def bitsPrefixToNat {B : ℕ} (b : Fin B → Bool) (r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range r, if h : k < B then (if b ⟨k, h⟩ then 2 ^ k else 0) else 0

private theorem bitsPrefixToNat_eq_bitsToNat {B : ℕ} (b : Fin B → Bool) :
    bitsPrefixToNat b B = bitsToNat b := by
  rw [bitsPrefixToNat, bitsToNat, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [k.isLt]

private theorem testBit_sum_eq (m B : ℕ) (hm : m < 2 ^ B) :
    bitsToNat (fun k : Fin B ↦ m.testBit k.1) = m := by
  induction B generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have h0 : m = 0 := by omega
    subst h0
    simp [bitsToNat]
  | succ B ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have hdiv : m / 2 < 2 ^ B := by
      have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
      omega
    have ih' := ih (m / 2) hdiv
    have hshift :
        (∑ k : Fin B, if m.testBit k.succ.1 then 2 ^ k.succ.1 else 0) =
          2 * bitsToNat (fun k : Fin B ↦ (m / 2).testBit k.1) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hbit : m.testBit (k.1 + 1) = (m / 2).testBit k.1 := by
        rw [Nat.testBit_div_two]
      simp only [Fin.val_succ, hbit, pow_succ']
      split_ifs <;> ring
    rw [hshift, ih']
    have hbit0 : m.testBit 0 = decide (m % 2 = 1) := Nat.testBit_zero m
    simp only [Fin.val_zero, pow_zero, hbit0]
    have hrem : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · simp only [h1, decide_true, ↓reduceIte]
      omega

/-- Variable namespace for the binary cost-circuit CNF `C₂` (`main.tex:665-676`). -/
inductive CostVar (n B : ℕ) : Type
  | input (i : Fin n)
  | acc (step : Fin (n + 1)) (k : Fin B)
  | carry (step : Fin n) (k : Fin (B + 1))
  | termBit (step : Fin n) (k : Fin B)
  | xorMid (step : Fin n) (k : Fin B)
  | and1 (step : Fin n) (k : Fin B)
  | and2 (step : Fin n) (k : Fin B)
  deriving DecidableEq

/-- Full-adder Tseitin 3CNF for step `step` and bit position `k` (`≤ 19` clauses of length `≤ 3`).
-/
def fullAdderStepCNF {n B : ℕ} (cost : Fin n → ℕ) (step : Fin n) (k : Fin B) :
    CNF (CostVar n B) :=
  (if (cost step).testBit k.1 then
    eqGateClauses (CostVar.termBit step k) (CostVar.input step)
  else
    constGateClause (CostVar.termBit step k) false) ++
  xorGateClauses (CostVar.xorMid step k)
    (CostVar.acc step.castSucc k) (CostVar.termBit step k) ++
  xorGateClauses (CostVar.acc step.succ k)
    (CostVar.xorMid step k) (CostVar.carry step k.castSucc) ++
  andGateClauses (CostVar.and1 step k)
    (CostVar.acc step.castSucc k) (CostVar.termBit step k) ++
  andGateClauses (CostVar.and2 step k)
    (CostVar.xorMid step k) (CostVar.carry step k.castSucc) ++
  orGateClauses (CostVar.carry step k.succ)
    (CostVar.and1 step k) (CostVar.and2 step k)

/-- Complete `O(n B)`-clause 3CNF `C₂` encoding the binary cost circuit `C₁` (`main.tex:665-672`)
computing `∑_{i=0}^{n-1} c_i x_i` into output bits `CostVar.acc (Fin.last n) k` (`k : Fin B`). -/
def costCircuitCNF {n : ℕ} (cost : Fin n → ℕ) (B : ℕ) : CNF (CostVar n B) :=
  (List.finRange B).flatMap (fun k ↦ constGateClause (CostVar.acc 0 k) false) ++
  (List.finRange n).flatMap (fun step ↦ constGateClause (CostVar.carry step 0) false) ++
  (List.finRange n).flatMap fun step ↦
    (List.finRange B).flatMap fun k ↦ fullAdderStepCNF cost step k

/-- Combined CNF `C₃ = φ ∧ C₂` (`main.tex:670-671`) over `CostVar n B`. -/
def mincostHiddenCNF {n : ℕ} (inst : MincostSAT n) (B : ℕ) : CNF (CostVar n B) :=
  inst.formula.relabel CostVar.input ++ costCircuitCNF inst.cost B

/-- New binary-weighted cost function `C' = ∑_{k=0}^{B-1} 2^k b_k` evaluated on the `B` output
bits `CostVar.acc (Fin.last n) k` (`main.tex:673-676`, with exact `0`-indexed binary weights). -/
def evalBinaryOutputCost {n B : ℕ} (τ : CostVar n B → Bool) : ℕ :=
  bitsToNat fun k : Fin B ↦ τ (CostVar.acc (Fin.last n) k)

private theorem length_fullAdderStepCNF_le {n B : ℕ} (cost : Fin n → ℕ)
    (step : Fin n) (k : Fin B) :
    (fullAdderStepCNF cost step k).length ≤ 19 := by
  unfold fullAdderStepCNF
  split_ifs <;> simp [constGateClause, andGateClauses, orGateClauses]

/-- Linear-in-`n B` clause-count bound matching `main.tex:665`: `C₂` has at most `19 n B + n + B`
clauses. -/
theorem length_costCircuitCNF_le {n : ℕ} (cost : Fin n → ℕ) (B : ℕ) :
    (costCircuitCNF cost B).length ≤ 19 * n * B + n + B := by
  simp only [costCircuitCNF, List.length_append, List.length_flatMap]
  have h1 : ((List.finRange B).map fun k ↦
      (constGateClause (CostVar.acc (n := n) 0 k) false).length).sum = B := by
    have : ((List.finRange B).map fun k ↦
        (constGateClause (CostVar.acc (n := n) 0 k) false).length) = List.replicate B 1 := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
      simp [constGateClause]
    rw [this, List.sum_replicate, smul_eq_mul, mul_one]
  have h2 : ((List.finRange n).map fun step ↦
      (constGateClause (CostVar.carry (B := B) step 0) false).length).sum = n := by
    have : ((List.finRange n).map fun step ↦
        (constGateClause (CostVar.carry (B := B) step 0) false).length) = List.replicate n 1 := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
      simp [constGateClause]
    rw [this, List.sum_replicate, smul_eq_mul, mul_one]
  have h3 :
      ((List.finRange n).map fun step ↦
        ((List.finRange B).map fun k ↦ (fullAdderStepCNF cost step k).length).sum).sum ≤
        19 * n * B := by
    have hsum1 :
        ((List.finRange n).map fun step ↦
          ((List.finRange B).map fun k ↦ (fullAdderStepCNF cost step k).length).sum).sum =
          ∑ step : Fin n, ∑ k : Fin B, (fullAdderStepCNF cost step k).length := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun step _ ↦ ?_
      exact (Fin.sum_univ_def _).symm
    rw [hsum1]
    calc ∑ step : Fin n, ∑ k : Fin B, (fullAdderStepCNF cost step k).length
        ≤ ∑ _step : Fin n, ∑ _k : Fin B, 19 :=
          Finset.sum_le_sum fun step _ ↦
            Finset.sum_le_sum fun k _ ↦ length_fullAdderStepCNF_le cost step k
      _ = 19 * n * B := by simp [mul_comm, mul_left_comm]
  omega

/-- Every clause of `costCircuitCNF` has length at most `3` (3CNF). -/
theorem costCircuitCNF_is_3CNF {n : ℕ} (cost : Fin n → ℕ) (B : ℕ)
    {c : Clause (CostVar n B)} (hc : c ∈ costCircuitCNF cost B) : c.length ≤ 3 := by
  simp only [costCircuitCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (⟨k, _, hk⟩ | ⟨step, _, hstep⟩) | ⟨step, _, k, _, hfa⟩
  · simp only [constGateClause, List.mem_singleton] at hk; subst hk; simp
  · simp only [constGateClause, List.mem_singleton] at hstep; subst hstep; simp
  · simp only [fullAdderStepCNF, List.mem_append] at hfa
    rcases hfa with (((((h0 | h1) | h2) | h3) | h4) | h5)
    · split_ifs at h0
      · exact length_le_three_eqGateClauses _ _ h0
      · simp only [constGateClause, List.mem_singleton] at h0; subst h0; simp
    · exact length_le_three_xorGateClauses _ _ _ h1
    · exact length_le_three_xorGateClauses _ _ _ h2
    · simp only [andGateClauses, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl <;> simp
    · simp only [andGateClauses, List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with rfl | rfl | rfl <;> simp
    · simp only [orGateClauses, List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with rfl | rfl | rfl <;> simp

private theorem fullAdder_arith (a b c : Bool) :
    (if xor (xor a b) c then 1 else 0) +
      2 * (if (a && b) || (xor a b && c) then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem ripple_adder_invariant {B : ℕ} (u v s : Fin B → Bool) (c : Fin (B + 1) → Bool)
    (hc0 : c 0 = false)
    (hstep : ∀ k : Fin B,
      s k = xor (xor (u k) (v k)) (c k.castSucc) ∧
      c k.succ = ((u k && v k) || (xor (u k) (v k) && c k.castSucc))) :
    bitsToNat s + 2 ^ B * (if c (Fin.last B) then 1 else 0) = bitsToNat u + bitsToNat v := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ B),
      bitsPrefixToNat s r + 2 ^ r * (if c ⟨r, by omega⟩ then 1 else 0) =
        bitsPrefixToNat u r + bitsPrefixToNat v r by
    have hB := h B le_rfl
    rw [bitsPrefixToNat_eq_bitsToNat, bitsPrefixToNat_eq_bitsToNat,
      bitsPrefixToNat_eq_bitsToNat] at hB
    exact hB
  intro r hr
  induction r with
  | zero =>
    simp [bitsPrefixToNat, hc0]
  | succ r ih =>
    have hrB : r < B := by omega
    have ih' := ih (by omega)
    let k : Fin B := ⟨r, hrB⟩
    have ⟨hs, hc⟩ := hstep k
    have hbit := fullAdder_arith (u k) (v k) (c k.castSucc)
    have hps : bitsPrefixToNat s (r + 1) = bitsPrefixToNat s r + (if s k then 2 ^ r else 0) := by
      simp [bitsPrefixToNat, Finset.sum_range_succ, hrB, k]
    have hpu : bitsPrefixToNat u (r + 1) = bitsPrefixToNat u r + (if u k then 2 ^ r else 0) := by
      simp [bitsPrefixToNat, Finset.sum_range_succ, hrB, k]
    have hpv : bitsPrefixToNat v (r + 1) = bitsPrefixToNat v r + (if v k then 2 ^ r else 0) := by
      simp [bitsPrefixToNat, Finset.sum_range_succ, hrB, k]
    have hsucc : (⟨r + 1, by omega⟩ : Fin (B + 1)) = k.succ := rfl
    have hcast : (⟨r, by omega⟩ : Fin (B + 1)) = k.castSucc := rfl
    rw [hps, hpu, hpv, hsucc, hc, hs]
    rw [hcast] at ih'
    have hscale :
        (if xor (xor (u k) (v k)) (c k.castSucc) then 2 ^ r else 0) +
          2 ^ (r + 1) * (if (u k && v k) || (xor (u k) (v k) && c k.castSucc) then 1 else 0) =
        (if u k then 2 ^ r else 0) + (if v k then 2 ^ r else 0) +
          2 ^ r * (if c k.castSucc then 1 else 0) := by
      have hmul := congrArg (fun t ↦ 2 ^ r * t) hbit
      have hite : ∀ b : Bool, (if b then 2 ^ r else 0) = 2 ^ r * (if b then 1 else 0) := by
        intro b; cases b <;> simp
      simp only [hite, pow_succ']
      linarith
    linarith

/-- Soundness of the binary cost-circuit CNF `C₂`: for any satisfying assignment `τ` of
`costCircuitCNF cost B`, whenever `∑ i, cost i < 2 ^ B`, the `B` output bits
`CostVar.acc (Fin.last n) k` equal `evalCost cost (τ ∘ CostVar.input)` in binary. -/
theorem costCircuitCNF_sound {n B : ℕ} (cost : Fin n → ℕ)
    (hbound : (∑ i : Fin n, cost i) < 2 ^ B)
    {τ : CostVar n B → Bool} (hτ : (costCircuitCNF cost B).eval τ = true) :
    evalBinaryOutputCost τ = evalCost cost (fun i ↦ τ (CostVar.input i)) := by
  simp only [costCircuitCNF, CNF.eval_append, Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff] at hτ
  have hacc0 : ∀ k : Fin B, τ (CostVar.acc 0 k) = false := fun k ↦
    (eval_constGateClause_iff _ _ _).1 (hτ.1.1 k (List.mem_finRange k))
  have hcar0 : ∀ step : Fin n, τ (CostVar.carry step 0) = false := fun step ↦
    (eval_constGateClause_iff _ _ _).1 (hτ.1.2 step (List.mem_finRange step))
  have hfa : ∀ (step : Fin n) (k : Fin B),
      τ (CostVar.termBit step k) =
        (if (cost step).testBit k.1 then τ (CostVar.input step) else false) ∧
      τ (CostVar.acc step.succ k) =
        xor (xor (τ (CostVar.acc step.castSucc k)) (τ (CostVar.termBit step k)))
          (τ (CostVar.carry step k.castSucc)) ∧
      τ (CostVar.carry step k.succ) =
        ((τ (CostVar.acc step.castSucc k) && τ (CostVar.termBit step k)) ||
          (xor (τ (CostVar.acc step.castSucc k)) (τ (CostVar.termBit step k)) &&
            τ (CostVar.carry step k.castSucc))) := by
    intro step k
    have hstep := hτ.2 step (List.mem_finRange step) k (List.mem_finRange k)
    simp only [fullAdderStepCNF, CNF.eval_append, Bool.and_eq_true] at hstep
    have htb : τ (CostVar.termBit step k) =
        (if (cost step).testBit k.1 then τ (CostVar.input step) else false) := by
      split_ifs with hbit
      · simp only [hbit, ↓reduceIte] at hstep
        exact (eval_eqGateClauses_iff _ _ _).1 hstep.1.1.1.1.1
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hstep
        exact (eval_constGateClause_iff _ _ _).1 hstep.1.1.1.1.1
    have hxm := (eval_xorGateClauses_iff _ _ _ _).1 hstep.1.1.1.1.2
    have hsum := (eval_xorGateClauses_iff _ _ _ _).1 hstep.1.1.1.2
    have ha1 := (eval_andGateClauses_iff _ _ _ _).1 hstep.1.1.2
    have ha2 := (eval_andGateClauses_iff _ _ _ _).1 hstep.1.2
    have hco := (eval_orGateClauses_iff _ _ _ _).1 hstep.2
    rw [hxm] at hsum ha2
    rw [ha1, ha2] at hco
    exact ⟨htb, hsum, hco⟩
  suffices hinv : ∀ (s : ℕ) (hs : s ≤ n),
      bitsToNat (fun k : Fin B ↦ τ (CostVar.acc ⟨s, by omega⟩ k)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s),
          if τ (CostVar.input i) then cost i else 0 by
    have hn := hinv n le_rfl
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < n) = Finset.univ := by
      ext i; simp
    rw [hfilt] at hn
    exact hn
  intro s hs
  induction s with
  | zero =>
    have hempty : (Finset.univ.filter fun i : Fin n ↦ i.1 < 0) = ∅ := by
      ext i; simp
    rw [hempty, Finset.sum_empty]
    change bitsToNat (fun k : Fin B ↦ τ (CostVar.acc 0 k)) = 0
    simp [bitsToNat, hacc0]
  | succ s ih =>
    have hs' : s < n := by omega
    have ih' := ih (by omega)
    let step : Fin n := ⟨s, hs'⟩
    have hrip := ripple_adder_invariant
      (fun k ↦ τ (CostVar.acc step.castSucc k))
      (fun k ↦ τ (CostVar.termBit step k))
      (fun k ↦ τ (CostVar.acc step.succ k))
      (fun k ↦ τ (CostVar.carry step k))
      (hcar0 step)
      (fun k ↦ ⟨(hfa step k).2.1, (hfa step k).2.2⟩)
    have hcostLt : cost step < 2 ^ B := by
      calc cost step ≤ ∑ i : Fin n, cost i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ step)
        _ < 2 ^ B := hbound
    have htermVal : bitsToNat (fun k : Fin B ↦ τ (CostVar.termBit step k)) =
        if τ (CostVar.input step) then cost step else 0 := by
      cases hx : τ (CostVar.input step)
      · simp only [Bool.false_eq_true, ↓reduceIte, bitsToNat]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have htb := (hfa step k).1
        rw [hx] at htb
        simp [htb]
      · simp only [↓reduceIte]
        have hfun : (fun k : Fin B ↦ τ (CostVar.termBit step k)) =
            (fun k : Fin B ↦ (cost step).testBit k.1) := by
          funext k
          have htb := (hfa step k).1
          rw [hx] at htb
          cases hbit : (cost step).testBit k.1 <;> simpa [hbit] using htb
        rw [hfun, testBit_sum_eq (cost step) B hcostLt]
    have hfiltSucc :
        (Finset.univ.filter fun i : Fin n ↦ i.1 < s + 1) =
          insert step (Finset.univ.filter fun i : Fin n ↦ i.1 < s) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        by_cases hEq : i.1 = s
        · exact Or.inl (Fin.ext hEq)
        · exact Or.inr (by omega)
      · rintro (rfl | hi)
        · dsimp only [step]; omega
        · omega
    have hnotmem : step ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < s) := by
      simp [step]
    have hsumStep :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s + 1),
            if τ (CostVar.input i) then cost i else 0) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s),
            if τ (CostVar.input i) then cost i else 0) +
          (if τ (CostVar.input step) then cost step else 0) := by
      rw [hfiltSucc, Finset.sum_insert hnotmem, add_comm]
    have hsumLt :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s + 1),
            if τ (CostVar.input i) then cost i else 0) < 2 ^ B := by
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s + 1), cost i :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ ≤ ∑ i : Fin n, cost i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Nat.zero_le _)
        _ < 2 ^ B := hbound
    have haccEq : bitsToNat (fun k : Fin B ↦ τ (CostVar.acc step.succ k)) +
        2 ^ B * (if τ (CostVar.carry step (Fin.last B)) then 1 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s + 1),
          if τ (CostVar.input i) then cost i else 0 := by
      rw [hsumStep, ← ih', ← htermVal]
      exact hrip
    have hcarFalse : τ (CostVar.carry step (Fin.last B)) = false := by
      cases hc : τ (CostVar.carry step (Fin.last B))
      · rfl
      · rw [hc] at haccEq
        simp only [↓reduceIte, mul_one] at haccEq
        omega
    rw [hcarFalse] at haccEq
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at haccEq
    exact haccEq

/-- Partial sum `∑_{i < s} c_i x_i` used to construct the canonical satisfying assignment of
`costCircuitCNF`. -/
def partialCost {n : ℕ} (cost : Fin n → ℕ) (σ : Fin n → Bool) (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < s), if σ i then cost i else 0

/-- Ripple-carry bit `k` when adding `a` and `b` in binary. -/
def addCarryBit (a b : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
      let c := addCarryBit a b k
      (a.testBit k && b.testBit k) || (xor (a.testBit k) (b.testBit k) && c)

private theorem addCarryBit_spec (a b : ℕ) (k : ℕ) :
    (a + b) % 2 ^ k + 2 ^ k * (if addCarryBit a b k then 1 else 0) =
      a % 2 ^ k + b % 2 ^ k ∧
    (a + b).testBit k = xor (xor (a.testBit k) (b.testBit k)) (addCarryBit a b k) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.mod_one, addCarryBit, Bool.false_eq_true, ↓reduceIte, mul_zero,
      add_zero, true_and]
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [Nat.add_mod, ha, hb]
  | succ k ih =>
    have hbit : ∀ m : ℕ, m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * (if m.testBit k then 1 else 0) := by
      intro m
      have h1 : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) := by
        rw [pow_succ, Nat.mod_mul]
      have h2 : (if m.testBit k then 1 else 0) = (m / 2 ^ k) % 2 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hm : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1 := by omega
        rcases hm with hm0 | hm1
        · simp [hm0]
        · simp [hm1]
      rw [h1, h2]
    have hcar : (a + b) % 2 ^ (k + 1) + 2 ^ (k + 1) * (if addCarryBit a b (k + 1) then 1 else 0) =
        a % 2 ^ (k + 1) + b % 2 ^ (k + 1) := by
      have hcb : addCarryBit a b (k + 1) =
          ((a.testBit k && b.testBit k) ||
            (xor (a.testBit k) (b.testBit k) && addCarryBit a b k)) := rfl
      rw [hbit (a + b), hbit a, hbit b, ih.2, hcb]
      have harith := fullAdder_arith (a.testBit k) (b.testBit k) (addCarryBit a b k)
      have hscale :
          2 ^ k * (if xor (xor (a.testBit k) (b.testBit k)) (addCarryBit a b k) then 1 else 0) +
          2 ^ (k + 1) *
            (if (a.testBit k && b.testBit k) ||
                (xor (a.testBit k) (b.testBit k) && addCarryBit a b k) then 1 else 0) =
          2 ^ k * (if a.testBit k then 1 else 0) +
          2 ^ k * (if b.testBit k then 1 else 0) +
          2 ^ k * (if addCarryBit a b k then 1 else 0) := by
        have hmul := congrArg (fun t ↦ 2 ^ k * t) harith
        simp only [pow_succ']
        linarith
      have hih1 := ih.1
      omega
    refine ⟨hcar, ?_⟩
    have hdivEq : (a + b) / 2 ^ (k + 1) =
        a / 2 ^ (k + 1) + b / 2 ^ (k + 1) + (if addCarryBit a b (k + 1) then 1 else 0) := by
      have hpos : 0 < 2 ^ (k + 1) := by positivity
      have hda := Nat.div_add_mod a (2 ^ (k + 1))
      have hdb := Nat.div_add_mod b (2 ^ (k + 1))
      have hdab := Nat.div_add_mod (a + b) (2 ^ (k + 1))
      have hmul : 2 ^ (k + 1) * ((a + b) / 2 ^ (k + 1)) =
          2 ^ (k + 1) * (a / 2 ^ (k + 1) + b / 2 ^ (k + 1) +
            (if addCarryBit a b (k + 1) then 1 else 0)) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left hpos hmul
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, hdivEq]
    have ha : (a / 2 ^ (k + 1)) % 2 = 0 ∨ (a / 2 ^ (k + 1)) % 2 = 1 := by omega
    have hb : (b / 2 ^ (k + 1)) % 2 = 0 ∨ (b / 2 ^ (k + 1)) % 2 = 1 := by omega
    cases addCarryBit a b (k + 1) <;>
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [Nat.add_mod, ha, hb]

/-- Canonical extension of a Boolean assignment `σ : Fin n → Bool` to all `CostVar n B` wires of
the binary cost circuit `costCircuitCNF cost B`. -/
def extendCostAssignment {n : ℕ} (cost : Fin n → ℕ) (B : ℕ) (σ : Fin n → Bool) :
    CostVar n B → Bool
  | CostVar.input i => σ i
  | CostVar.acc step k => (partialCost cost σ step.1).testBit k.1
  | CostVar.carry step k =>
      addCarryBit (partialCost cost σ step.1) (if σ step then cost step else 0) k.1
  | CostVar.termBit step k => if (cost step).testBit k.1 then σ step else false
  | CostVar.xorMid step k =>
      xor ((partialCost cost σ step.1).testBit k.1)
        (if (cost step).testBit k.1 then σ step else false)
  | CostVar.and1 step k =>
      (partialCost cost σ step.1).testBit k.1 &&
        (if (cost step).testBit k.1 then σ step else false)
  | CostVar.and2 step k =>
      xor ((partialCost cost σ step.1).testBit k.1)
        (if (cost step).testBit k.1 then σ step else false) &&
      addCarryBit (partialCost cost σ step.1) (if σ step then cost step else 0) k.1

/-- Completeness of the binary cost-circuit CNF `C₂`: every assignment `σ : Fin n → Bool`
extends via `extendCostAssignment` to a satisfying assignment of `costCircuitCNF cost B`. -/
theorem costCircuitCNF_complete {n B : ℕ} (cost : Fin n → ℕ) (σ : Fin n → Bool) :
    (costCircuitCNF cost B).eval (extendCostAssignment cost B σ) = true := by
  simp only [costCircuitCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
  refine ⟨⟨fun k _ ↦ ?_, fun step _ ↦ ?_⟩, fun step _ k _ ↦ ?_⟩
  · apply (eval_constGateClause_iff _ _ _).2
    have h0 : partialCost cost σ 0 = 0 := by
      simp [partialCost]
    simp [extendCostAssignment, h0]
  · apply (eval_constGateClause_iff _ _ _).2
    simp [extendCostAssignment, addCarryBit]
  · simp only [fullAdderStepCNF, CNF.eval_append, Bool.and_eq_true]
    have htermBit :
        (if (cost step).testBit k.1 then σ step else false) =
          (if σ step then cost step else 0).testBit k.1 := by
      cases σ step <;> simp
    have hpsucc : partialCost cost σ (step.1 + 1) =
        partialCost cost σ step.1 + (if σ step then cost step else 0) := by
      have hfilt :
          (Finset.univ.filter fun i : Fin n ↦ i.1 < step.1 + 1) =
            insert step (Finset.univ.filter fun i : Fin n ↦ i.1 < step.1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          by_cases hEq : i.1 = step.1
          · exact Or.inl (Fin.ext hEq)
          · exact Or.inr (by omega)
        · rintro (rfl | hi) <;> omega
      have hnot : step ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < step.1) := by simp
      simp only [partialCost, hfilt, Finset.sum_insert hnot, add_comm]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · split_ifs with hbit
      · apply (eval_eqGateClauses_iff _ _ _).2
        simp [extendCostAssignment, hbit]
      · apply (eval_constGateClause_iff _ _ _).2
        simp [extendCostAssignment, hbit]
    · exact (eval_xorGateClauses_iff _ _ _ _).2 rfl
    · apply (eval_xorGateClauses_iff _ _ _ _).2
      simp only [extendCostAssignment, Fin.val_succ, Fin.val_castSucc, hpsucc, htermBit]
      exact (addCarryBit_spec (partialCost cost σ step.1)
        (if σ step then cost step else 0) k.1).2
    · exact (eval_andGateClauses_iff _ _ _ _).2 rfl
    · exact (eval_andGateClauses_iff _ _ _ _).2 rfl
    · apply (eval_orGateClauses_iff _ _ _ _).2
      simp only [extendCostAssignment, Fin.val_succ, addCarryBit, htermBit]

/-- **Main Mincost SAT Cost-Hiding Equivalence (`main.tex:656-678`)**: When
`∑ i, inst.cost i < 2^B`, combining `inst.formula` with the binary cost circuit
`costCircuitCNF inst.cost B` yields a CNF `C₃ = mincostHiddenCNF inst B` whose satisfying
assignments correspond to satisfying assignments of `inst.formula` with identical costs under
`evalBinaryOutputCost`, preserving exact optimality. -/
theorem mincostHiddenCNF_equiv {n B : ℕ} (inst : MincostSAT n)
    (hbound : (∑ i : Fin n, inst.cost i) < 2 ^ B) :
    ((mincostHiddenCNF inst B).Satisfiable ↔ inst.formula.Satisfiable) ∧
    (∀ τ : CostVar n B → Bool, (mincostHiddenCNF inst B).eval τ = true →
      inst.formula.eval (fun i ↦ τ (CostVar.input i)) = true ∧
        evalBinaryOutputCost τ = evalCost inst.cost (fun i ↦ τ (CostVar.input i))) ∧
    (∀ σ : Fin n → Bool, IsOptimalMincost inst σ ↔
      (mincostHiddenCNF inst B).eval (extendCostAssignment inst.cost B σ) = true ∧
        ∀ τ : CostVar n B → Bool, (mincostHiddenCNF inst B).eval τ = true →
          evalBinaryOutputCost (extendCostAssignment inst.cost B σ) ≤
            evalBinaryOutputCost τ) := by
  have hsound : ∀ τ : CostVar n B → Bool, (mincostHiddenCNF inst B).eval τ = true →
      inst.formula.eval (fun i ↦ τ (CostVar.input i)) = true ∧
        evalBinaryOutputCost τ = evalCost inst.cost (fun i ↦ τ (CostVar.input i)) := by
    intro τ hτ
    simp only [mincostHiddenCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel] at hτ
    exact ⟨hτ.1, costCircuitCNF_sound inst.cost hbound hτ.2⟩
  have hcomp : ∀ σ : Fin n → Bool, inst.formula.eval σ = true →
      (mincostHiddenCNF inst B).eval (extendCostAssignment inst.cost B σ) = true := by
    intro σ hσ
    simp only [mincostHiddenCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel]
    exact ⟨hσ, costCircuitCNF_complete inst.cost σ⟩
  refine ⟨?_, hsound, ?_⟩
  · constructor
    · rintro ⟨τ, hτ⟩
      exact ⟨_, (hsound τ hτ).1⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨_, hcomp σ hσ⟩
  · intro σ
    constructor
    · rintro ⟨hσ, hmin⟩
      have hext := hcomp σ hσ
      refine ⟨hext, fun τ hτ ↦ ?_⟩
      have ⟨hτsat, hτcost⟩ := hsound τ hτ
      have hextCost := (hsound _ hext).2
      rw [hτcost, hextCost]
      exact hmin _ hτsat
    · rintro ⟨hext, hmin⟩
      have ⟨hσsat, hextCost⟩ := hsound _ hext
      refine ⟨hσsat, fun τ hτ ↦ ?_⟩
      have hextτ := hcomp τ hτ
      have hle := hmin _ hextτ
      have hτcost := (hsound _ hextτ).2
      rw [hextCost, hτcost] at hle
      exact hle

/-! ### Formalization Notes on Equation (2) (`main.tex:666-676`) -/

/-- Counterexample showing that the output bit-width `B` of the cost circuit must bound the total
cost `∑ i, c_i < 2^B`, not merely each individual coefficient `c_i < 2^β` (`main.tex:666-668`):
for `n = 2` and `c₀ = c₁ = 1 < 2¹`, the total cost `2` cannot be represented by any `1`-bit
output vector. -/
theorem counterexample_mincost_bitwidth_overflow :
    let cost : Fin 2 → ℕ := fun _ ↦ 1
    (∀ i : Fin 2, cost i < 2 ^ 1) ∧
      ∀ b : Fin 1 → Bool, bitsToNat b ≠ evalCost cost (fun _ ↦ true) := by
  intro cost
  refine ⟨fun _ ↦ by norm_num [cost], fun b ↦ ?_⟩
  have h1 : bitsToNat b ≤ 1 := by
    simp only [bitsToNat, Fin.sum_univ_one, Fin.val_zero, pow_zero]
    cases b 0 <;> norm_num
  have h2 : evalCost cost (fun _ ↦ true) = 2 := by
    simp [evalCost, cost]
  omega

/-- Counterexample showing the off-by-one exponent in Equation (2) (`main.tex:675`):
the literal sum `2^β b₁ + 2^(β-1) b₂ + ... + 2^1 b_β` (`∑ k : Fin β, 2^(β - k) b_k`) is always
even and therefore cannot represent any odd cost such as `1`. -/
theorem counterexample_mincost_eq2_parity (β : ℕ) (b : Fin β → Bool) :
    (∑ k : Fin β, if b k then 2 ^ (β - k.1) else 0) ≠ 1 := by
  have heven : 2 ∣ ∑ k : Fin β, if b k then 2 ^ (β - k.1) else 0 := by
    refine Finset.dvd_sum fun k _ ↦ ?_
    split_ifs
    · have hpos : 1 ≤ β - k.1 := by omega
      exact dvd_pow_self 2 (by omega)
    · exact dvd_zero 2
  intro h1
  rw [h1] at heven
  norm_num at heven

/-! ## Section 3.5: Randomizing MAX3SAT (`main.tex:681-721`) -/

/-- Number of clauses satisfied by assignment `σ` in a 3SAT instance `φ`. -/
def satClauseCount {n m : ℕ} (φ : ThreeSAT n m) (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ (φ i).toClause.eval σ = true).card

/-- Complementary identity connecting `satClauseCount` and `Cslib.Logic.PL.CNF.countUnsat`:
`satClauseCount φ σ + φ.toCNF.countUnsat σ = m`. -/
theorem satClauseCount_add_countUnsat {n m : ℕ} (φ : ThreeSAT n m) (σ : Fin n → Bool) :
    satClauseCount φ σ + φ.toCNF.countUnsat σ = m := by
  have hunsat : φ.toCNF.countUnsat σ =
      (Finset.univ.filter fun i : Fin m ↦ (φ i).toClause.eval σ = false).card := by
    rw [CNF.countUnsat, ThreeSAT.toCNF_eq_ofFn]
    have hlist : (List.ofFn fun i : Fin m ↦ (φ i).toClause).countP (fun c ↦ !c.eval σ) =
        ((List.finRange m).filter fun i : Fin m ↦ !((φ i).toClause.eval σ)).length := by
      rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
      rfl
    rw [hlist]
    have hnodup : ((List.finRange m).filter fun i : Fin m ↦ !((φ i).toClause.eval σ)).Nodup :=
      (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp
  rw [satClauseCount, hunsat]
  have hpart : (Finset.univ.filter fun i : Fin m ↦ (φ i).toClause.eval σ = true).card +
      (Finset.univ.filter fun i : Fin m ↦ ¬ ((φ i).toClause.eval σ = true)).card =
      (Finset.univ : Finset (Fin m)).card :=
    Finset.card_filter_add_card_filter_not _
  have heq : (Finset.univ.filter fun i : Fin m ↦ (φ i).toClause.eval σ = false) =
      (Finset.univ.filter fun i : Fin m ↦ ¬ ((φ i).toClause.eval σ = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
  rw [heq, hpart, Finset.card_univ, Fintype.card_fin]

/-- Four clauses encoding `y_i ↔ (l_{i,1} ∨ l_{i,2} ∨ l_{i,3})` (Equation (3), `main.tex:688`). -/
def clauseIndicatorClauses {n m : ℕ} (i : Fin m) (c : ThreeClause n) : CNF (Fin n ⊕ Fin m) :=
  [[(Sum.inr i, true), (Sum.inl (c 0).1, !(c 0).2)],
   [(Sum.inr i, true), (Sum.inl (c 1).1, !(c 1).2)],
   [(Sum.inr i, true), (Sum.inl (c 2).1, !(c 2).2)],
   [(Sum.inr i, false), (Sum.inl (c 0).1, (c 0).2),
    (Sum.inl (c 1).1, (c 1).2), (Sum.inl (c 2).1, (c 2).2)]]

/-- Clause-indicator CNF encoding `⋀_{i=1}^m (y_i ↔ C_i)` for MAX3SAT (`main.tex:683-695`,
corrected by omitting the extra copy of the original CNF). -/
def max3SATIndicatorCNF {n m : ℕ} (φ : ThreeSAT n m) : CNF (Fin n ⊕ Fin m) :=
  (List.finRange m).flatMap fun i ↦ clauseIndicatorClauses i (φ i)

private theorem eval_clauseIndicatorClauses_iff {n m : ℕ} (i : Fin m) (c : ThreeClause n)
    (σ : Fin n → Bool) (y : Fin m → Bool) :
    (clauseIndicatorClauses i c).eval (Sum.elim σ y) = true ↔
      y i = c.toClause.eval σ := by
  have hneg : ∀ l : Literal (Fin n),
      (σ l.1 == !l.2) = !(Literal.eval σ l) := by
    rintro ⟨v, b⟩
    rw [Literal.eval_mk]
    cases σ v <;> cases b <;> rfl
  have hpos : ∀ l : Literal (Fin n),
      (σ l.1 == l.2) = Literal.eval σ l := fun l ↦ (Literal.eval_mk σ l.1 l.2).symm
  rw [ThreeClause.eval_toClause]
  simp only [clauseIndicatorClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Sum.elim_inl, Sum.elim_inr, hneg, hpos]
  cases y i <;> cases Literal.eval σ (c 0) <;>
    cases Literal.eval σ (c 1) <;> cases Literal.eval σ (c 2) <;> decide

/-- Exact characterization of satisfying assignments of `max3SATIndicatorCNF φ`: every `σ` extends
uniquely to `y i = (φ i).toClause.eval σ`. -/
theorem eval_max3SATIndicatorCNF_iff {n m : ℕ} (φ : ThreeSAT n m)
    (σ : Fin n → Bool) (y : Fin m → Bool) :
    (max3SATIndicatorCNF φ).eval (Sum.elim σ y) = true ↔
      ∀ i : Fin m, y i = (φ i).toClause.eval σ := by
  simp only [max3SATIndicatorCNF, CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h i
    exact (eval_clauseIndicatorClauses_iff i (φ i) σ y).1 (h i (List.mem_finRange i))
  · intro h i _
    exact (eval_clauseIndicatorClauses_iff i (φ i) σ y).2 (h i)

/-- **Exact MAX3SAT-to-Mincost-SAT Reduction (`main.tex:683-717`)**:
1. `max3SATIndicatorCNF φ` is always satisfiable (set `y i = (φ i).toClause.eval σ`).
2. On every satisfying assignment `(σ, y)` of `max3SATIndicatorCNF φ`,
   `∑_{i=1}^m y_i = satClauseCount φ σ`, `∑_{i=1}^m (-y_i) = -satClauseCount φ σ`, and
   `∑_{i=1}^m (1 - y_i) = φ.toCNF.countUnsat σ`.
3. Maximizing `satClauseCount φ σ` over `σ` is equivalent to minimizing `-∑ y_i`
   (and to minimizing the nonnegative Mincost SAT cost `∑ (1 - y_i)`) over satisfying
   assignments of `max3SATIndicatorCNF φ` (and its 3CNF conversion via `CNF.to3CNF`). -/
theorem max3SAT_to_mincost_reduction {n m : ℕ} (φ : ThreeSAT n m) :
    (∀ σ : Fin n → Bool,
      (max3SATIndicatorCNF φ).eval (Sum.elim σ fun i ↦ (φ i).toClause.eval σ) = true) ∧
    (∀ (σ : Fin n → Bool) (y : Fin m → Bool),
      (max3SATIndicatorCNF φ).eval (Sum.elim σ y) = true →
      (∑ i : Fin m, (if y i then (1 : ℤ) else 0)) = (satClauseCount φ σ : ℤ) ∧
      (∑ i : Fin m, (if y i then (-1 : ℤ) else 0)) = -(satClauseCount φ σ : ℤ) ∧
      (∑ i : Fin m, (if y i then 0 else 1)) = φ.toCNF.countUnsat σ) ∧
    (∀ σ : Fin n → Bool,
      (∀ τ : Fin n → Bool, satClauseCount φ τ ≤ satClauseCount φ σ) ↔
      ∀ (τ : Fin n → Bool) (y : Fin m → Bool),
        (max3SATIndicatorCNF φ).eval (Sum.elim τ y) = true →
        (∑ i : Fin m, (if (φ i).toClause.eval σ then (-1 : ℤ) else 0)) ≤
          (∑ i : Fin m, (if y i then (-1 : ℤ) else 0))) := by
  have hsums : ∀ (σ : Fin n → Bool) (y : Fin m → Bool),
      (max3SATIndicatorCNF φ).eval (Sum.elim σ y) = true →
      (∑ i : Fin m, (if y i then (1 : ℤ) else 0)) = (satClauseCount φ σ : ℤ) ∧
      (∑ i : Fin m, (if y i then (-1 : ℤ) else 0)) = -(satClauseCount φ σ : ℤ) ∧
      (∑ i : Fin m, (if y i then 0 else 1)) = φ.toCNF.countUnsat σ := by
    intro σ y hsat
    have hy := (eval_max3SATIndicatorCNF_iff φ σ y).1 hsat
    have hpos : (∑ i : Fin m, (if y i then (1 : ℤ) else 0)) = (satClauseCount φ σ : ℤ) := by
      rw [satClauseCount, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hy i]
    have hneg : (∑ i : Fin m, (if y i then (-1 : ℤ) else 0)) = -(satClauseCount φ σ : ℤ) := by
      rw [← hpos, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases y i <;> simp
    have huns : (∑ i : Fin m, (if y i then 0 else 1)) = φ.toCNF.countUnsat σ := by
      have htot := satClauseCount_add_countUnsat φ σ
      have hadd : (∑ i : Fin m, (if y i then 1 else 0)) +
          (∑ i : Fin m, (if y i then 0 else 1)) = m := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ i : Fin m, (if y i then 1 else 0) + (if y i then 0 else 1) = 1 := fun i ↦ by
          cases y i <;> simp
        simp [h1]
      have hsatNat : (∑ i : Fin m, (if y i then 1 else 0)) = satClauseCount φ σ := by
        rw [satClauseCount, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hy i]
      omega
    exact ⟨hpos, hneg, huns⟩
  refine ⟨fun σ ↦ (eval_max3SATIndicatorCNF_iff φ σ _).2 (fun _ ↦ rfl), hsums, ?_⟩
  intro σ
  have hσsat : (max3SATIndicatorCNF φ).eval (Sum.elim σ fun i ↦ (φ i).toClause.eval σ) = true :=
    (eval_max3SATIndicatorCNF_iff φ σ _).2 (fun _ ↦ rfl)
  have hσneg := (hsums σ _ hσsat).2.1
  constructor
  · intro hopt τ y hτy
    have hτneg := (hsums τ y hτy).2.1
    rw [hσneg, hτneg]
    have hle := hopt τ
    omega
  · intro hmin τ
    have hτsat : (max3SATIndicatorCNF φ).eval (Sum.elim τ fun i ↦ (φ i).toClause.eval τ) = true :=
      (eval_max3SATIndicatorCNF_iff φ τ _).2 (fun _ ↦ rfl)
    have hle := hmin τ _ hτsat
    have hτneg := (hsums τ _ hτsat).2.1
    rw [hσneg, hτneg] at hle
    omega

/-- 3CNF conversion of `max3SATIndicatorCNF` via `Cslib.Logic.PL.CNF.to3CNF` preserves
satisfiability, clause arity `≤ 3`, and the MAX3SAT indicator sum. -/
theorem max3SAT_to3CNF_correct {n m : ℕ} (φ : ThreeSAT n m) :
    (∀ c ∈ (max3SATIndicatorCNF φ).to3CNF, c.length ≤ 3) ∧
    (∀ τ : (Fin n ⊕ Fin m) ⊕ (ℕ × ℕ) → Bool,
      (max3SATIndicatorCNF φ).to3CNF.eval τ = true →
      (∑ i : Fin m, (if τ (Sum.inl (Sum.inr i)) then (1 : ℤ) else 0)) =
        (satClauseCount φ (fun j ↦ τ (Sum.inl (Sum.inl j))) : ℤ)) := by
  refine ⟨fun c hc ↦ CNF.length_le_three_of_mem_to3CNF hc, fun τ hτ ↦ ?_⟩
  have horig := CNF.eval_comp_inl_of_eval_to3CNF hτ
  have heq : (τ ∘ Sum.inl) =
      Sum.elim (fun j ↦ τ (Sum.inl (Sum.inl j))) (fun i ↦ τ (Sum.inl (Sum.inr i))) := by
    funext x
    cases x <;> rfl
  rw [heq] at horig
  exact ((max3SAT_to_mincost_reduction φ).2.1 _ _ horig).1

/-! ### Formalization Note on `main.tex:692` (Conjoining the Original CNF in MAX3SAT) -/

/-- Simple 1-variable, 2-clause unsatisfiable 3SAT instance
`(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)`. -/
def unsat3SATExample : ThreeSAT 1 2
  | ⟨0, _⟩ => fun _ ↦ (⟨0, by omega⟩, true)
  | ⟨1, _⟩ => fun _ ↦ (⟨0, by omega⟩, false)

/-- Counterexample showing the discrepancy at `main.tex:692-694`: for `unsat3SATExample`, the
true MAX3SAT optimum is `1` satisfied clause, yet conjoining `unsat3SATExample.toCNF` with
`max3SATIndicatorCNF unsat3SATExample` (as literally written in `main.tex:692`) produces an
unsatisfiable CNF. -/
theorem counterexample_max3sat_conjoined_original :
    (∀ σ : Fin 1 → Bool, satClauseCount unsat3SATExample σ = 1) ∧
      ¬ (unsat3SATExample.toCNF.relabel Sum.inl ++
          max3SATIndicatorCNF unsat3SATExample).Satisfiable := by
  refine ⟨fun σ ↦ ?_, ?_⟩
  · cases h0 : σ 0
    · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
          (unsat3SATExample i).toClause.eval σ = true) = {1} := by
        ext i
        fin_cases i <;>
          simp [ThreeClause.eval_toClause, unsat3SATExample, h0]
      simp [satClauseCount, hfilt]
    · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
          (unsat3SATExample i).toClause.eval σ = true) = {0} := by
        ext i
        fin_cases i <;>
          simp [ThreeClause.eval_toClause, unsat3SATExample, h0]
      simp [satClauseCount, hfilt]
  · rintro ⟨τ, hτ⟩
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel] at hτ
    have hsat := (ThreeSAT.eval_toCNF_eq_true_iff unsat3SATExample (τ ∘ Sum.inl)).1 hτ.1
    have h0 := (ThreeClause.eval_toClause_eq_true_iff _ _).1 (hsat 0)
    have h1 := (ThreeClause.eval_toClause_eq_true_iff _ _).1 (hsat 1)
    rcases h0 with ⟨k0, hk0⟩
    rcases h1 with ⟨k1, hk1⟩
    simp only [unsat3SATExample, Literal.eval_mk, Function.comp_apply] at hk0 hk1
    have h0' : τ (Sum.inl 0) = true := by simpa using hk0
    have h1' : τ (Sum.inl 0) = false := by simpa using hk1
    rw [h0'] at h1'
    exact Bool.noConfusion h1'

end Papers.arxiv_2505_16137

end
