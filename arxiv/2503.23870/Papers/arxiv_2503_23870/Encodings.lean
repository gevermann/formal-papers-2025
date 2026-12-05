module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hojer Key, "A SAT-centered XAI method for
   Deep Learning based Video Understanding", arXiv:2503.23870, https://arxiv.org/abs/2503.23870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.CarrySave
public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2503_23870.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logical Encodings of Discretized Neural Network Operations

This module formalizes the neural network discretization, arithmetic/activation CNF encodings, and
circuit encoding faithfulness from Section 3.2.1 (`main.tex:196-213`), Section 4.1.2
(`main.tex:328-337`), and Section 4.1.4 (`main.tex:394`) of Hojer Key, *A SAT-centered XAI method
for Deep Learning based Video Understanding* (`arXiv:2503.23870`):

- Continuous neuron computation `a_j^(l) = f(∑_i w_{ij}^(l) a_i^(l-1) + b_j^(l))`, uniform `n`-bit
  quantization on `[-R, R]`, and explicit discretization error bounds for Lipschitz activations
  including ReLU.
- Exact 3-clause CNF encoding of the simplified binary threshold neuron
  `(x₁ ∧ x₂) ↔ y` (`main.tex:210`) and proof of `IsFaithfulEncoding`.
- Full-adder and `n`-bit ripple-carry addition CNF encodings (`main.tex:332`), reusing
  `Cslib.Circuits.Boolean.maj3` and `toNat_xor_add_two_mul_toNat_maj3`.
- `n`-bit bitwise shift-and-add multiplication CNF encoding (`main.tex:332`) with exact soundness
  and completeness (zero overflow in `2 * n` output bits).
- Sign-bit ReLU CNF encoding (`main.tex:334`) with exact two's-complement `BitVec.toInt` identity
  `max 0 z` via `Cslib.BitString.equivBitVec`.
- Faithful `LogicalEncoding` construction for arbitrary multi-output Boolean circuits via
  `Cslib.Circuits.Boolean.tseitinCNF`.

## Main definitions

- `Papers.arxiv_2503_23870.neuronEval`
- `Papers.arxiv_2503_23870.reluReal`
- `Papers.arxiv_2503_23870.uniformQuantize`
- `Papers.arxiv_2503_23870.thresholdNeuronEval`
- `Papers.arxiv_2503_23870.thresholdNeuronCNF`
- `Papers.arxiv_2503_23870.thresholdNeuronEncoding`
- `Papers.arxiv_2503_23870.fullAdderCNF`
- `Papers.arxiv_2503_23870.rippleAdderCNF`
- `Papers.arxiv_2503_23870.bitMulCNF`
- `Papers.arxiv_2503_23870.reluCNF`
- `Papers.arxiv_2503_23870.circuitLogicalEncoding`

## Main results

- `Papers.arxiv_2503_23870.abs_sub_uniformQuantize_le`
- `Papers.arxiv_2503_23870.neuronEval_discretization_error`
- `Papers.arxiv_2503_23870.eval_thresholdNeuronCNF_iff`
- `Papers.arxiv_2503_23870.isFaithfulEncoding_thresholdNeuron`
- `Papers.arxiv_2503_23870.rippleAdderCNF_arith`
- `Papers.arxiv_2503_23870.bitMulCNF_sound`
- `Papers.arxiv_2503_23870.bitMulCNF_complete`
- `Papers.arxiv_2503_23870.reluCNF_toInt_eq_max`
- `Papers.arxiv_2503_23870.isFaithfulEncoding_circuit`
-/

public section

namespace Papers.arxiv_2503_23870

open Cslib
open Cslib.Logic.PL
open Cslib.Circuits
open Cslib.Circuits.Boolean

/-! ### Continuous Neuron Evaluation & Discretization Bounds (§3.2.1, §4.1.4) -/

/-- Neuron activation computation `a_j^(l) = f(∑_i w_{ij}^(l) a_i^(l-1) + b_j^(l))`
(`main.tex:203-206`). -/
def neuronEval {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (w a : ι → ℝ) (b : ℝ) : ℝ :=
  f (∑ i : ι, w i * a i + b)

/-- Real-valued ReLU activation `max(0, t)` (`main.tex:208`, `main.tex:334`). -/
def reluReal (t : ℝ) : ℝ :=
  max 0 t

/-- `reluReal` is 1-Lipschitz on `ℝ`. -/
theorem lipschitzWith_reluReal : LipschitzWith 1 reluReal :=
  LipschitzWith.id.const_max 0

/-- Step size `2R / (2^n - 1)` for uniform `n`-bit quantization on `[-R, R]` (`main.tex:200`). -/
noncomputable def uniformQuantStep (R : ℝ) (n : ℕ) : ℝ :=
  (2 * R) / ((2 ^ n - 1 : ℕ) : ℝ)

/-- Nearest `n`-bit quantization code in `{0, …, 2^n - 1}` for `x` on `[-R, R]`. -/
noncomputable def uniformQuantCode (R : ℝ) (n : ℕ) (x : ℝ) : ℕ :=
  min (2 ^ n - 1) (Nat.floor ((x + R) / uniformQuantStep R n + 1 / 2))

/-- The quantization code always fits strictly inside `2 ^ n`. -/
theorem uniformQuantCode_lt {R : ℝ} {n : ℕ} (x : ℝ) :
    uniformQuantCode R n x < 2 ^ n := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hle : uniformQuantCode R n x ≤ 2 ^ n - 1 := Nat.min_le_left _ _
  omega

/-- Reconstruct a real value in `[-R, R]` from its `n`-bit quantization code `k`. -/
noncomputable def uniformDequantize (R : ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  -R + (k : ℝ) * uniformQuantStep R n

/-- Uniform `n`-bit quantization of `x` on `[-R, R]` (`main.tex:200`). -/
noncomputable def uniformQuantize (R : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  uniformDequantize R n (uniformQuantCode R n x)

/-- Quantizing any `x` with `n ≥ 1` and `0 < R` lands inside `[-R, R]`. -/
theorem abs_uniformQuantize_le {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |uniformQuantize R n x| ≤ R := by
  have hNpos : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
    have h2 : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast (show 0 < 2 ^ n - 1 by omega)
  have hstep_pos : 0 < uniformQuantStep R n := by
    unfold uniformQuantStep
    positivity
  have hk_le : (uniformQuantCode R n x : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.min_le_left (2 ^ n - 1) _
  have hk_nonneg : (0 : ℝ) ≤ (uniformQuantCode R n x : ℝ) := Nat.cast_nonneg _
  have hprod_le : (uniformQuantCode R n x : ℝ) * uniformQuantStep R n ≤ 2 * R := by
    calc
      (uniformQuantCode R n x : ℝ) * uniformQuantStep R n
          ≤ ((2 ^ n - 1 : ℕ) : ℝ) * uniformQuantStep R n :=
        mul_le_mul_of_nonneg_right hk_le hstep_pos.le
      _ = 2 * R := by
        unfold uniformQuantStep
        exact mul_div_cancel₀ (2 * R) hNpos.ne'
  have hprod_nonneg : 0 ≤ (uniformQuantCode R n x : ℝ) * uniformQuantStep R n :=
    mul_nonneg hk_nonneg hstep_pos.le
  rw [abs_le]
  unfold uniformQuantize uniformDequantize
  constructor <;> linarith

/-- Uniform `n`-bit quantization on `[-R, R]` approximates every `x ∈ [-R, R]` within half a step
`R / (2^n - 1)` (`main.tex:200`, `main.tex:394`). -/
theorem abs_sub_uniformQuantize_le {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-R) R) :
    |uniformQuantize R n x - x| ≤ R / ((2 ^ n - 1 : ℕ) : ℝ) := by
  set N : ℕ := 2 ^ n - 1
  have hNposNat : 0 < N := by
    have h2 : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
  have hstep_pos : 0 < uniformQuantStep R n := by
    unfold uniformQuantStep
    positivity
  set t : ℝ := (x + R) / uniformQuantStep R n
  have ht_nonneg : 0 ≤ t := by
    have : 0 ≤ x + R := by linarith [hx.1]
    exact div_nonneg this hstep_pos.le
  have ht_le_N : t ≤ (N : ℝ) := by
    have hle : x + R ≤ 2 * R := by linarith [hx.2]
    calc
      t = (x + R) / uniformQuantStep R n := rfl
      _ ≤ (2 * R) / uniformQuantStep R n := div_le_div_of_nonneg_right hle hstep_pos.le
      _ = (N : ℝ) := by
        unfold uniformQuantStep
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by linarith : (2 * R) ≠ 0)]
  set q : ℕ := Nat.floor (t + 1 / 2)
  set k : ℕ := min N q
  have hq_le : (q : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
  have hlt_q : t + 1 / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one (t + 1 / 2)
  have hk_abs : |(k : ℝ) - t| ≤ 1 / 2 := by
    rw [abs_le]
    by_cases hqN : q ≤ N
    · have hk : k = q := Nat.min_eq_right hqN
      rw [hk]
      constructor <;> linarith
    · have hk : k = N := Nat.min_eq_left (Nat.le_of_not_le hqN)
      have hNq : (N : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_le hqN)
      rw [hk]
      constructor <;> linarith
  have hdiff : uniformQuantize R n x - x = ((k : ℝ) - t) * uniformQuantStep R n := by
    unfold uniformQuantize uniformDequantize uniformQuantCode
    have ht_mul : t * uniformQuantStep R n = x + R := div_mul_cancel₀ (x + R) hstep_pos.ne'
    change -R + (k : ℝ) * uniformQuantStep R n - x = ((k : ℝ) - t) * uniformQuantStep R n
    linarith
  rw [hdiff, abs_mul, abs_of_pos hstep_pos]
  calc
    |(k : ℝ) - t| * uniformQuantStep R n ≤ (1 / 2) * uniformQuantStep R n :=
      mul_le_mul_of_nonneg_right hk_abs hstep_pos.le
    _ = R / (N : ℝ) := by
      unfold uniformQuantStep
      ring

/-- Discretization error bound for a single neuron layer with a `K`-Lipschitz activation function
`f` (`main.tex:203-206`, `main.tex:394`). -/
theorem neuronEval_discretization_error {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {w w' a a' : ι → ℝ} {b b' : ℝ}
    {Mw Ma εw εa εb : ℝ}
    (hMw : ∀ i, |w i| ≤ Mw) (hMa : ∀ i, |a' i| ≤ Ma)
    (hεw : ∀ i, |w i - w' i| ≤ εw) (hεa : ∀ i, |a i - a' i| ≤ εa)
    (hεb : |b - b'| ≤ εb) :
    |neuronEval f w a b - neuronEval f w' a' b'| ≤
      (K : ℝ) * ((Fintype.card ι : ℝ) * (Mw * εa + Ma * εw) + εb) := by
  have hdist := hf.dist_le_mul (∑ i : ι, w i * a i + b) (∑ i : ι, w' i * a' i + b')
  rw [Real.dist_eq, Real.dist_eq] at hdist
  have hsum :
      |(∑ i : ι, w i * a i + b) - (∑ i : ι, w' i * a' i + b')| ≤
        (Fintype.card ι : ℝ) * (Mw * εa + Ma * εw) + εb := by
    have hrew :
        (∑ i : ι, w i * a i + b) - (∑ i : ι, w' i * a' i + b') =
          (∑ i : ι, (w i * a i - w' i * a' i)) + (b - b') := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hrew]
    have hterm : ∀ i : ι, |w i * a i - w' i * a' i| ≤ Mw * εa + Ma * εw := by
      intro i
      have hsplit : w i * a i - w' i * a' i = w i * (a i - a' i) + (w i - w' i) * a' i := by ring
      rw [hsplit]
      have h1 : |w i * (a i - a' i)| ≤ Mw * εa := by
        rw [abs_mul]
        exact mul_le_mul (hMw i) (hεa i) (abs_nonneg _) (le_trans (abs_nonneg _) (hMw i))
      have h2 : |(w i - w' i) * a' i| ≤ Ma * εw := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hMa i) (hεw i) (abs_nonneg _) (le_trans (abs_nonneg _) (hMa i))
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hsum_le :
        |∑ i : ι, (w i * a i - w' i * a' i)| ≤ (Fintype.card ι : ℝ) * (Mw * εa + Ma * εw) := by
      calc
        |∑ i : ι, (w i * a i - w' i * a' i)|
            ≤ ∑ i : ι, |w i * a i - w' i * a' i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, (Mw * εa + Ma * εw) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (Fintype.card ι : ℝ) * (Mw * εa + Ma * εw) := by
          simp
          ring
    exact le_trans (abs_add_le _ _) (add_le_add hsum_le hεb)
  exact le_trans hdist (mul_le_mul_of_nonneg_left hsum K.coe_nonneg)

/-- Specialization of `neuronEval_discretization_error` to the ReLU activation function. -/
theorem reluNeuron_discretization_error {ι : Type*} [Fintype ι] {w w' a a' : ι → ℝ} {b b' : ℝ}
    {Mw Ma εw εa εb : ℝ}
    (hMw : ∀ i, |w i| ≤ Mw) (hMa : ∀ i, |a' i| ≤ Ma)
    (hεw : ∀ i, |w i - w' i| ≤ εw) (hεa : ∀ i, |a i - a' i| ≤ εa)
    (hεb : |b - b'| ≤ εb) :
    |neuronEval reluReal w a b - neuronEval reluReal w' a' b'| ≤
      (Fintype.card ι : ℝ) * (Mw * εa + Ma * εw) + εb := by
  simpa using neuronEval_discretization_error lipschitzWith_reluReal hMw hMa hεw hεa hεb

/-! ### Simplified Binary Threshold Neuron CNF Encoding (§3.2.1, `main.tex:210`) -/

/-- Simplified binary threshold neuron from Section 3.2.1 (`main.tex:210`): weights `w₁ = w₂ = 1`,
bias `b = 0`, threshold activation outputting `true` iff `x₁ + x₂ ≥ 2`. -/
def thresholdNeuronEval (x₁ x₂ : Bool) : Bool :=
  decide (2 ≤ x₁.toNat + x₂.toNat)

/-- The threshold-2 binary neuron computes logical conjunction `x₁ && x₂` (`main.tex:210`). -/
@[simp] theorem thresholdNeuronEval_eq_and (x₁ x₂ : Bool) :
    thresholdNeuronEval x₁ x₂ = (x₁ && x₂) := by
  cases x₁ <;> cases x₂ <;> rfl

/-- Exact 3-clause CNF encoding `(¬x₁ ∨ ¬x₂ ∨ y) ∧ (x₁ ∨ ¬y) ∧ (x₂ ∨ ¬y)` of `(x₁ ∧ x₂) ↔ y`
from Section 3.2.1 (`main.tex:210`). -/
def thresholdNeuronCNF {V : Type*} (x₁ x₂ y : V) : CNF V :=
  [ [(x₁, false), (x₂, false), (y, true)],
    [(x₁, true), (y, false)],
    [(x₂, true), (y, false)] ]

/-- Exact semantic equivalence of the 3-clause binary threshold neuron CNF (`main.tex:210`). -/
theorem eval_thresholdNeuronCNF_iff {V : Type*} (x₁ x₂ y : V) (σ : V → Bool) :
    (thresholdNeuronCNF x₁ x₂ y).eval σ = true ↔
      σ y = thresholdNeuronEval (σ x₁) (σ x₂) := by
  unfold thresholdNeuronCNF
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    Bool.or_false, Bool.and_true, thresholdNeuronEval_eq_and]
  cases σ x₁ <;> cases σ x₂ <;> cases σ y <;> decide

/-- `LogicalEncoding` instance for the simplified binary threshold neuron (`main.tex:210`) over
3 Boolean variables (`0 ↦ x₁`, `1 ↦ x₂`, `2 ↦ y`). -/
def thresholdNeuronEncoding : LogicalEncoding (Fin 3) (Fin 2) Unit Bool where
  modelCNF := thresholdNeuronCNF 0 1 2
  featVar i := i.castSucc
  outVar _ := 2
  outBits := [()]
  classBits c _ := c

/-- The binary threshold neuron CNF encoding is faithful to `thresholdNeuronEval`. -/
theorem isFaithfulEncoding_thresholdNeuron :
    IsFaithfulEncoding thresholdNeuronEncoding
      (fun v ↦ thresholdNeuronEval (v 0) (v 1)) where
  sound σ hσ := by
    have hy : σ 2 = thresholdNeuronEval (σ 0) (σ 1) :=
      (eval_thresholdNeuronCNF_iff 0 1 2 σ).mp hσ
    rw [LogicalEncoding.eval_outputEqCNF_eq_true_iff]
    intro o _
    simpa [thresholdNeuronEncoding] using hy
  complete v := by
    refine ⟨fun i ↦ match i with
      | ⟨0, _⟩ => v 0
      | ⟨1, _⟩ => v 1
      | ⟨2, _⟩ => thresholdNeuronEval (v 0) (v 1), ?_, ?_⟩
    · rw [thresholdNeuronEncoding, eval_thresholdNeuronCNF_iff]
    · intro f
      fin_cases f <;> rfl
  classBits_inj c₁ c₂ h := by
    exact h () (List.mem_singleton_self ())

/-! ### Full Adder & `n`-Bit Ripple-Carry Addition CNF (§4.1.2, `main.tex:332`) -/

/-- 8-clause CNF encoding of the full-adder sum bit `s ↔ ((a ⊕ b) ⊕ cin)`. -/
def fullAdderSumCNF {V : Type*} (a b cin s : V) : CNF V :=
  [ [(a, true), (b, true), (cin, true), (s, false)],
    [(a, true), (b, true), (cin, false), (s, true)],
    [(a, true), (b, false), (cin, true), (s, true)],
    [(a, true), (b, false), (cin, false), (s, false)],
    [(a, false), (b, true), (cin, true), (s, true)],
    [(a, false), (b, true), (cin, false), (s, false)],
    [(a, false), (b, false), (cin, true), (s, false)],
    [(a, false), (b, false), (cin, false), (s, true)] ]

/-- 6-clause CNF encoding of the full-adder carry-out bit `cout ↔ maj3 a b cin`. -/
def fullAdderCarryCNF {V : Type*} (a b cin cout : V) : CNF V :=
  [ [(a, false), (b, false), (cout, true)],
    [(a, false), (cin, false), (cout, true)],
    [(b, false), (cin, false), (cout, true)],
    [(a, true), (b, true), (cout, false)],
    [(a, true), (cin, true), (cout, false)],
    [(b, true), (cin, true), (cout, false)] ]

/-- Full-adder CNF clauses relating input bits `a`, `b`, carry-in `cin`, sum bit `s`, and
carry-out `cout` (`main.tex:332`). -/
def fullAdderCNF {V : Type*} (a b cin s cout : V) : CNF V :=
  fullAdderSumCNF a b cin s ++ fullAdderCarryCNF a b cin cout

/-- Exact Boolean characterization of `fullAdderCNF`. -/
theorem eval_fullAdderCNF_iff {V : Type*} (a b cin s cout : V) (σ : V → Bool) :
    (fullAdderCNF a b cin s cout).eval σ = true ↔
      σ s = ((σ a ^^ σ b) ^^ σ cin) ∧ σ cout = maj3 (σ a) (σ b) (σ cin) := by
  unfold fullAdderCNF fullAdderSumCNF fullAdderCarryCNF maj3
  simp only [CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.and_true]
  cases σ a <;> cases σ b <;> cases σ cin <;> cases σ s <;> cases σ cout <;> decide

/-- Arithmetic soundness of `fullAdderCNF`: `s + 2 * cout = a + b + cin` (via
`Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3`). -/
theorem fullAdderCNF_arith {V : Type*} {a b cin s cout : V} {σ : V → Bool}
    (h : (fullAdderCNF a b cin s cout).eval σ = true) :
    (σ s).toNat + 2 * (σ cout).toNat = (σ a).toNat + (σ b).toNat + (σ cin).toNat := by
  obtain ⟨hs, hc⟩ := (eval_fullAdderCNF_iff a b cin s cout σ).mp h
  rw [hs, hc]
  exact toNat_xor_add_two_mul_toNat_maj3 (σ a) (σ b) (σ cin)

/-- `n`-bit ripple-carry adder CNF encoding `a + b = s + 2^n * carry_n` (`main.tex:332`). -/
def rippleAdderCNF {V : Type*} (n : ℕ) (a b s : Fin n → V) (c : Fin (n + 1) → V) : CNF V :=
  litClause (c 0) false ::
    (List.finRange n).flatMap fun i ↦ fullAdderCNF (a i) (b i) (c i.castSucc) (s i) (c i.succ)

/-- Exact evaluation characterization of `rippleAdderCNF`. -/
theorem eval_rippleAdderCNF_iff {V : Type*} (n : ℕ) (a b s : Fin n → V) (c : Fin (n + 1) → V)
    (σ : V → Bool) :
    (rippleAdderCNF n a b s c).eval σ = true ↔
      σ (c 0) = false ∧
        ∀ i : Fin n,
          σ (s i) = ((σ (a i) ^^ σ (b i)) ^^ σ (c i.castSucc)) ∧
            σ (c i.succ) = maj3 (σ (a i)) (σ (b i)) (σ (c i.castSucc)) := by
  unfold rippleAdderCNF
  simp only [CNF.eval_cons, eval_litClause, Bool.and_eq_true, beq_iff_eq,
    CNF.eval_flatMap_eq_true_iff, List.mem_finRange, forall_true_left, eval_fullAdderCNF_iff]

/-- Arithmetic soundness of `rippleAdderCNF`: any satisfying assignment satisfies
`s + 2^n * c_n = a + b` under `Cslib.BitString.equivFin`. -/
theorem rippleAdderCNF_arith {V : Type*} (n : ℕ) (a b s : Fin n → V) (c : Fin (n + 1) → V)
    {σ : V → Bool} (h : (rippleAdderCNF n a b s c).eval σ = true) :
    (BitString.equivFin n (σ ∘ s) : ℕ) + 2 ^ n * (σ (c (Fin.last n))).toNat =
      (BitString.equivFin n (σ ∘ a) : ℕ) + (BitString.equivFin n (σ ∘ b) : ℕ) := by
  obtain ⟨hc0, hsteps⟩ := (eval_rippleAdderCNF_iff n a b s c σ).mp h
  induction n with
  | zero =>
    simp only [Fin.last_zero, hc0, Bool.toNat_false, mul_zero, add_zero]
    simp
  | succ m ih =>
    have hc0' : σ (c (Fin.castSucc 0)) = false := hc0
    have hsteps' : ∀ i : Fin m,
        σ (s i.castSucc) = ((σ (a i.castSucc) ^^ σ (b i.castSucc)) ^^ σ (c i.castSucc.castSucc)) ∧
          σ (c i.castSucc.succ) =
            maj3 (σ (a i.castSucc)) (σ (b i.castSucc)) (σ (c i.castSucc.castSucc)) :=
      fun i ↦ hsteps i.castSucc
    have hih := ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
      (fun i ↦ s i.castSucc) (fun i ↦ c i.castSucc)
      ((eval_rippleAdderCNF_iff m _ _ _ _ σ).mpr ⟨hc0', hsteps'⟩) hc0' hsteps'
    have hlast := hsteps (Fin.last m)
    have hfa :
        (σ (s (Fin.last m))).toNat + 2 * (σ (c (Fin.last m).succ)).toNat =
          (σ (a (Fin.last m))).toNat + (σ (b (Fin.last m))).toNat +
            (σ (c (Fin.last m).castSucc)).toNat := by
      rw [hlast.1, hlast.2]
      exact toNat_xor_add_two_mul_toNat_maj3 _ _ _
    rw [BitString.val_equivFin_succ (σ ∘ s), BitString.val_equivFin_succ (σ ∘ a),
      BitString.val_equivFin_succ (σ ∘ b)]
    have hinit_s : Fin.init (σ ∘ s) = σ ∘ (fun i : Fin m ↦ s i.castSucc) := rfl
    have hinit_a : Fin.init (σ ∘ a) = σ ∘ (fun i : Fin m ↦ a i.castSucc) := rfl
    have hinit_b : Fin.init (σ ∘ b) = σ ∘ (fun i : Fin m ↦ b i.castSucc) := rfl
    rw [hinit_s, hinit_a, hinit_b]
    change (BitString.equivFin m (σ ∘ fun i ↦ s i.castSucc) : ℕ) +
        (σ (s (Fin.last m))).toNat * 2 ^ m + 2 ^ (m + 1) * (σ (c (Fin.last m).succ)).toNat =
      (BitString.equivFin m (σ ∘ fun i ↦ a i.castSucc) : ℕ) +
        (σ (a (Fin.last m))).toNat * 2 ^ m +
      ((BitString.equivFin m (σ ∘ fun i ↦ b i.castSucc) : ℕ) +
        (σ (b (Fin.last m))).toNat * 2 ^ m)
    have hmul :
        (σ (s (Fin.last m))).toNat * 2 ^ m + 2 ^ (m + 1) * (σ (c (Fin.last m).succ)).toNat =
          (σ (a (Fin.last m))).toNat * 2 ^ m + (σ (b (Fin.last m))).toNat * 2 ^ m +
            2 ^ m * (σ (c (Fin.last m).castSucc)).toNat := by
      have hscaled := congrArg (· * 2 ^ m) hfa
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow]
      linarith [hscaled, show 2 * 2 ^ m * (σ (c (Fin.last m).succ)).toNat =
        2 * (σ (c (Fin.last m).succ)).toNat * 2 ^ m by ring,
        show 2 ^ m * (σ (c (Fin.last m).castSucc)).toNat =
        (σ (c (Fin.last m).castSucc)).toNat * 2 ^ m by ring,
        show ((σ (s (Fin.last m))).toNat + 2 * (σ (c (Fin.last m).succ)).toNat) * 2 ^ m =
          (σ (s (Fin.last m))).toNat * 2 ^ m + 2 * (σ (c (Fin.last m).succ)).toNat * 2 ^ m by ring,
        show ((σ (a (Fin.last m))).toNat + (σ (b (Fin.last m))).toNat +
          (σ (c (Fin.last m).castSucc)).toNat) * 2 ^ m =
          (σ (a (Fin.last m))).toNat * 2 ^ m + (σ (b (Fin.last m))).toNat * 2 ^ m +
          (σ (c (Fin.last m).castSucc)).toNat * 2 ^ m by ring]
    have hcast : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
    rw [hcast] at hmul
    linarith

/-- Recursive carry bit of an `n`-bit ripple-carry adder on inputs `x` and `y`. -/
def rippleCarry (n : ℕ) (x y : BitString n) : Fin (n + 1) → Bool :=
  Fin.induction false (fun i prev ↦ maj3 (x i) (y i) prev)

/-- Recursive sum bit of an `n`-bit ripple-carry adder on inputs `x` and `y`. -/
def rippleSum (n : ℕ) (x y : BitString n) (i : Fin n) : Bool :=
  (x i ^^ y i) ^^ rippleCarry n x y i.castSucc

/-- `rippleCarry` starts at `false`. -/
@[simp] theorem rippleCarry_zero (n : ℕ) (x y : BitString n) :
    rippleCarry n x y 0 = false := by
  simp [rippleCarry]

/-- `rippleCarry` recurrence at `i.succ`. -/
@[simp] theorem rippleCarry_succ (n : ℕ) (x y : BitString n) (i : Fin n) :
    rippleCarry n x y i.succ = maj3 (x i) (y i) (rippleCarry n x y i.castSucc) := by
  simp [rippleCarry]

/-- Disjoint variable space for an `n`-bit ripple-carry adder. -/
inductive RippleVar (n : ℕ) where
  /-- First summand bit `a_i`. -/
  | aVar : Fin n → RippleVar n
  /-- Second summand bit `b_i`. -/
  | bVar : Fin n → RippleVar n
  /-- Output sum bit `s_i`. -/
  | sVar : Fin n → RippleVar n
  /-- Carry bit `c_i`. -/
  | cVar : Fin (n + 1) → RippleVar n
  deriving DecidableEq

/-- Canonical `n`-bit ripple-carry adder CNF over `RippleVar n`. -/
def rippleAdderCanonicalCNF (n : ℕ) : CNF (RippleVar n) :=
  rippleAdderCNF n RippleVar.aVar RippleVar.bVar RippleVar.sVar RippleVar.cVar

/-- Completeness of `rippleAdderCanonicalCNF`: every pair of `n`-bit inputs extends to a
satisfying assignment of the ripple-carry adder CNF. -/
theorem rippleAdderCanonicalCNF_complete (n : ℕ) (x y : BitString n) :
    ∃ σ : RippleVar n → Bool,
      (rippleAdderCanonicalCNF n).eval σ = true ∧
        (∀ i, σ (RippleVar.aVar i) = x i) ∧
        (∀ i, σ (RippleVar.bVar i) = y i) := by
  refine ⟨fun v ↦ match v with
    | .aVar i => x i
    | .bVar i => y i
    | .sVar i => rippleSum n x y i
    | .cVar i => rippleCarry n x y i, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [rippleAdderCanonicalCNF, eval_rippleAdderCNF_iff]
  refine ⟨rippleCarry_zero n x y, fun i ↦ ⟨rfl, rippleCarry_succ n x y i⟩⟩

/-! ### `n`-Bit Shift-and-Add Multiplication CNF (§4.1.2, `main.tex:332`) -/

/-- Disjoint variable space for an `n`-bit shift-and-add binary multiplier producing a `2 * n`-bit
product (`main.tex:332`). -/
inductive MulVar (n : ℕ) where
  /-- First `n`-bit operand `x`. -/
  | xVar : Fin n → MulVar n
  /-- Second `n`-bit operand `w`. -/
  | wVar : Fin n → MulVar n
  /-- Shifted partial product bit `(i, k)` representing `(x_{k-i} ∧ w_i)` if `i ≤ k < i + n`. -/
  | ppVar : Fin n → Fin (2 * n) → MulVar n
  /-- Running sum accumulator after `r` partial products (`0 ≤ r ≤ n`). -/
  | accVar : Fin (n + 1) → Fin (2 * n) → MulVar n
  /-- Ripple-carry bits used when adding row `i` into accumulator `accVar i`. -/
  | carryVar : Fin n → Fin (2 * n + 1) → MulVar n
  deriving DecidableEq

/-- CNF clauses for row `i` of shifted partial products: bit `k` is `x_{k-i} ∧ w_i` when
`i ≤ k < i + n`, and `false` otherwise (`main.tex:332`). -/
def partialProductRowCNF (n : ℕ) (i : Fin n) : CNF (MulVar n) :=
  (List.finRange (2 * n)).flatMap fun k ↦
    if h : i.val ≤ k.val ∧ k.val - i.val < n then
      thresholdNeuronCNF (MulVar.xVar ⟨k.val - i.val, h.2⟩) (MulVar.wVar i) (MulVar.ppVar i k)
    else
      [litClause (MulVar.ppVar i k) false]

/-- Complete `n`-bit shift-and-add multiplication CNF encoding (`main.tex:332`):
initializes accumulator row 0 to `0`, encodes each shifted partial-product row via bitwise AND
clauses, and accumulates all `n` rows via `2n`-bit ripple-carry adders. -/
def bitMulCNF (n : ℕ) : CNF (MulVar n) :=
  ((List.finRange (2 * n)).map fun k ↦ litClause (MulVar.accVar 0 k) false) ++
  ((List.finRange n).flatMap fun i ↦ partialProductRowCNF n i) ++
  ((List.finRange n).flatMap fun i ↦
    rippleAdderCNF (2 * n) (MulVar.accVar i.castSucc) (MulVar.ppVar i)
      (MulVar.accVar i.succ) (MulVar.carryVar i))

private theorem partialProductRow_val (n : ℕ) (i : Fin n) {σ : MulVar n → Bool}
    (hrow : (partialProductRowCNF n i).eval σ = true) :
    (BitString.equivFin (2 * n) (σ ∘ MulVar.ppVar i) : ℕ) =
      (σ (MulVar.wVar i)).toNat * 2 ^ i.val * (BitString.equivFin n (σ ∘ MulVar.xVar) : ℕ) := by
  have hbit : ∀ k : Fin (2 * n),
      σ (MulVar.ppVar i k) =
        if h : i.val ≤ k.val ∧ k.val - i.val < n then
          (σ (MulVar.xVar ⟨k.val - i.val, h.2⟩) && σ (MulVar.wVar i))
        else false := by
    intro k
    have hk := (CNF.eval_flatMap_eq_true_iff σ (List.finRange (2 * n)) _).mp hrow k
      (List.mem_finRange k)
    by_cases h : i.val ≤ k.val ∧ k.val - i.val < n
    · rw [dite_eq_left_of_eq_true (eq_true h)] at hk ⊢
      simpa [eval_thresholdNeuronCNF_iff, thresholdNeuronEval_eq_and] using hk
    · rw [dite_eq_right_of_eq_false (eq_false h)] at hk ⊢
      simpa [CNF.eval_cons, eval_litClause] using hk
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, Finset.mul_sum]
  symm
  refine Finset.sum_of_injOn (fun j : Fin n ↦ (⟨i.val + j.val, by omega⟩ : Fin (2 * n)))
    ?_ ?_ ?_ ?_
  · intro j₁ _ j₂ _ heq
    have hv : i.val + j₁.val = i.val + j₂.val := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j _
    exact Finset.mem_univ _
  · intro k _ hkmem
    have hnot : ¬ (i.val ≤ k.val ∧ k.val - i.val < n) := by
      rintro ⟨hle, hlt⟩
      apply hkmem
      refine ⟨⟨k.val - i.val, hlt⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    change ((σ (MulVar.ppVar i k)).toNat * 2 ^ (k : ℕ)) = 0
    rw [hbit k, dite_eq_right_of_eq_false (eq_false hnot)]
    simp
  · intro j _
    change (σ (MulVar.wVar i)).toNat * 2 ^ i.val * ((σ (MulVar.xVar j)).toNat * 2 ^ j.val) =
      (σ (MulVar.ppVar i ⟨i.val + j.val, by omega⟩)).toNat * 2 ^ (i.val + j.val)
    have hcond : i.val ≤ i.val + j.val ∧ (i.val + j.val) - i.val < n := ⟨by omega, by omega⟩
    rw [hbit ⟨i.val + j.val, by omega⟩, dite_eq_left_of_eq_true (eq_true hcond)]
    have hidx : (⟨(i.val + j.val) - i.val, hcond.2⟩ : Fin n) = j :=
      Fin.ext (Nat.add_sub_cancel_left i.val j.val)
    rw [hidx, pow_add]
    cases σ (MulVar.wVar i) <;> cases σ (MulVar.xVar j) <;> simp

private theorem sum_prefix_mul_lt (n r : ℕ) (hr : r ≤ n) (x w : BitString n) :
    (∑ i : Fin r, (w ⟨i.val, by omega⟩).toNat * 2 ^ i.val) * (BitString.equivFin n x : ℕ) <
      2 ^ (2 * n) := by
  have hx : (BitString.equivFin n x : ℕ) < 2 ^ n := (BitString.equivFin n x).isLt
  have hw : ∑ i : Fin r, (w ⟨i.val, by omega⟩).toNat * 2 ^ i.val < 2 ^ r := by
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have ihm := ih (by omega)
      have hlast : (w ⟨m, by omega⟩).toNat * 2 ^ m ≤ 2 ^ m := by
        cases w ⟨m, by omega⟩ <;> simp
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
  have hw' : ∑ i : Fin r, (w ⟨i.val, by omega⟩).toNat * 2 ^ i.val < 2 ^ n :=
    lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) hr)
  calc
    (∑ i : Fin r, (w ⟨i.val, by omega⟩).toNat * 2 ^ i.val) * (BitString.equivFin n x : ℕ)
        < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' hw' hx
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

/-- Exact arithmetic soundness of the `n`-bit shift-and-add multiplier CNF (`main.tex:332`):
every satisfying assignment produces `acc_n = x * w` in `2 * n` bits with zero overflow. -/
theorem bitMulCNF_sound (n : ℕ) {σ : MulVar n → Bool} (h : (bitMulCNF n).eval σ = true) :
    (BitString.equivFin (2 * n) (σ ∘ MulVar.accVar (Fin.last n)) : ℕ) =
      (BitString.equivFin n (σ ∘ MulVar.xVar) : ℕ) *
        (BitString.equivFin n (σ ∘ MulVar.wVar) : ℕ) := by
  unfold bitMulCNF at h
  simp only [CNF.eval_append, Bool.and_eq_true] at h
  obtain ⟨⟨hinit, hpp⟩, hadd⟩ := h
  have hacc0 : (BitString.equivFin (2 * n) (σ ∘ MulVar.accVar 0) : ℕ) = 0 := by
    rw [BitString.val_equivFin_eq_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := (CNF.eval_map_eq_true_iff σ (List.finRange (2 * n)) _).mp hinit k
      (List.mem_finRange k)
    have hkf : σ (MulVar.accVar 0 k) = false := by simpa [eval_litClause] using hk
    simp [hkf]
  have hinv : ∀ r : Fin (n + 1),
      (BitString.equivFin (2 * n) (σ ∘ MulVar.accVar r) : ℕ) =
        (∑ i : Fin r.val, (σ (MulVar.wVar ⟨i.val, by omega⟩)).toNat * 2 ^ i.val) *
          (BitString.equivFin n (σ ∘ MulVar.xVar) : ℕ) := by
    intro r
    induction r using Fin.induction with
    | zero =>
      have hzero :
          (∑ i : Fin (0 : Fin (n + 1)).val,
            (σ (MulVar.wVar ⟨i.val, by omega⟩)).toNat * 2 ^ i.val) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_lt_zero i.val i.isLt)
      rw [hzero, zero_mul]
      exact hacc0
    | succ i ih =>
      have hrow_sat : (partialProductRowCNF n i).eval σ = true :=
        (CNF.eval_flatMap_eq_true_iff σ (List.finRange n) _).mp hpp i (List.mem_finRange i)
      have hrow := partialProductRow_val n i hrow_sat
      have hadd_sat :
          (rippleAdderCNF (2 * n) (MulVar.accVar i.castSucc) (MulVar.ppVar i)
            (MulVar.accVar i.succ) (MulVar.carryVar i)).eval σ = true :=
        (CNF.eval_flatMap_eq_true_iff σ (List.finRange n) _).mp hadd i (List.mem_finRange i)
      have harith := rippleAdderCNF_arith (2 * n) _ _ _ _ hadd_sat
      have hsum_eq :
          (BitString.equivFin (2 * n) (σ ∘ MulVar.accVar i.castSucc) : ℕ) +
            (BitString.equivFin (2 * n) (σ ∘ MulVar.ppVar i) : ℕ) =
          (∑ j : Fin (i.val + 1),
            (σ (MulVar.wVar ⟨j.val, by omega⟩)).toNat * 2 ^ j.val) *
            (BitString.equivFin n (σ ∘ MulVar.xVar) : ℕ) := by
        rw [ih, hrow, Fin.sum_univ_castSucc, add_mul]
        rfl
      have hlt :
          (BitString.equivFin (2 * n) (σ ∘ MulVar.accVar i.castSucc) : ℕ) +
            (BitString.equivFin (2 * n) (σ ∘ MulVar.ppVar i) : ℕ) < 2 ^ (2 * n) := by
        rw [hsum_eq]
        exact sum_prefix_mul_lt n (i.val + 1) (by omega)
          (σ ∘ MulVar.xVar) (σ ∘ MulVar.wVar)
      have hcarry_false : (σ (MulVar.carryVar i (Fin.last (2 * n)))).toNat = 0 := by
        by_contra hne
        have h1 : 1 ≤ (σ (MulVar.carryVar i (Fin.last (2 * n)))).toNat := by omega
        have hge : 2 ^ (2 * n) ≤ 2 ^ (2 * n) * (σ (MulVar.carryVar i (Fin.last (2 * n)))).toNat :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hcarry_false, mul_zero, add_zero] at harith
      rw [harith, hsum_eq]
      rfl
  rw [hinv (Fin.last n), mul_comm]
  congr 1
  rw [BitString.val_equivFin_eq_sum]
  rfl

/-- Concrete partial-product bitstring for row `i` of `x * w`. -/
private def mulPPBits (n : ℕ) (x w : BitString n) (i : Fin n) (k : Fin (2 * n)) : Bool :=
  if h : i.val ≤ k.val ∧ k.val - i.val < n then x ⟨k.val - i.val, h.2⟩ && w i else false

/-- Concrete running accumulator bitstring after `r` rows of `x * w`. -/
private def mulAccBits (n : ℕ) (x w : BitString n) : Fin (n + 1) → BitString (2 * n) :=
  Fin.induction (fun _ ↦ false)
    (fun i prev ↦ rippleSum (2 * n) prev (mulPPBits n x w i))

/-- Completeness of `bitMulCNF`: for any `n`-bit inputs `x` and `w`, there exists a satisfying
assignment of the multiplier CNF matching `x` and `w`. -/
theorem bitMulCNF_complete (n : ℕ) (x w : BitString n) :
    ∃ σ : MulVar n → Bool,
      (bitMulCNF n).eval σ = true ∧
        (∀ i, σ (MulVar.xVar i) = x i) ∧
        (∀ i, σ (MulVar.wVar i) = w i) := by
  let σ : MulVar n → Bool := fun v ↦ match v with
    | .xVar i => x i
    | .wVar i => w i
    | .ppVar i k => mulPPBits n x w i k
    | .accVar r k => mulAccBits n x w r k
    | .carryVar i k => rippleCarry (2 * n) (mulAccBits n x w i.castSucc) (mulPPBits n x w i) k
  refine ⟨σ, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  unfold bitMulCNF
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    CNF.eval_flatMap_eq_true_iff, List.mem_finRange, forall_true_left]
  refine ⟨⟨fun k ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · simp [σ, mulAccBits, eval_litClause]
  · unfold partialProductRowCNF
    rw [CNF.eval_flatMap_eq_true_iff]
    intro k _
    by_cases h : i.val ≤ k.val ∧ k.val - i.val < n
    · rw [dite_eq_left_of_eq_true (eq_true h), eval_thresholdNeuronCNF_iff,
        thresholdNeuronEval_eq_and]
      simp [σ, mulPPBits, h]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      simp [σ, mulPPBits, h, eval_litClause]
  · rw [eval_rippleAdderCNF_iff]
    refine ⟨rippleCarry_zero (2 * n) _ _, fun k ↦ ?_⟩
    exact ⟨by simp [σ, mulAccBits, rippleSum], rippleCarry_succ (2 * n) _ _ k⟩

/-! ### Sign-Bit ReLU CNF Encoding (§4.1.2, `main.tex:334`) -/

/-- 3-clause CNF encoding of a single ReLU bit `y ↔ (¬sign ∧ z)`: forces `y = false` when
`sign = true` (negative) and `y = z` when `sign = false` (nonnegative) (`main.tex:334`). -/
def reluBitCNF {V : Type*} (sign z y : V) : CNF V :=
  [ [(sign, true), (z, false), (y, true)],
    [(sign, false), (y, false)],
    [(z, true), (y, false)] ]

/-- Exact Boolean characterization of `reluBitCNF`. -/
theorem eval_reluBitCNF_iff {V : Type*} (sign z y : V) (σ : V → Bool) :
    (reluBitCNF sign z y).eval σ = true ↔ σ y = (!(σ sign) && σ z) := by
  unfold reluBitCNF
  simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    Bool.or_false, Bool.and_true]
  cases σ sign <;> cases σ z <;> cases σ y <;> decide

/-- `n`-bit sign-bit ReLU CNF encoding (`main.tex:334`): checks the sign bit (MSB `n - 1`) of
`z`; if negative (`true`), all output bits `y` are `false` (0); otherwise `y = z`. -/
def reluCNF {V : Type*} {n : ℕ} (hn : 0 < n) (z y : Fin n → V) : CNF V :=
  (List.finRange n).flatMap fun i ↦ reluBitCNF (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (z i) (y i)

/-- Bitwise evaluation characterization of `reluCNF`. -/
theorem eval_reluCNF_iff {V : Type*} {n : ℕ} (hn : 0 < n) (z y : Fin n → V) (σ : V → Bool) :
    (reluCNF hn z y).eval σ = true ↔
      ∀ i : Fin n, σ (y i) = (!(σ (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) && σ (z i)) := by
  unfold reluCNF
  simp [CNF.eval_flatMap_eq_true_iff, eval_reluBitCNF_iff]

/-- Exact signed two's-complement semantics of `reluCNF` (`main.tex:334`): under
`Cslib.BitString.equivBitVec`, `(equivBitVec (σ ∘ y)).toInt = max 0 (equivBitVec (σ ∘ z)).toInt`. -/
theorem reluCNF_toInt_eq_max {V : Type*} {n : ℕ} (hn : 0 < n) (z y : Fin n → V) {σ : V → Bool}
    (h : (reluCNF hn z y).eval σ = true) :
    (BitString.equivBitVec (σ ∘ y)).toInt = max 0 (BitString.equivBitVec (σ ∘ z)).toInt := by
  have hbits := (eval_reluCNF_iff hn z y σ).mp h
  set bz : BitVec n := BitString.equivBitVec (σ ∘ z)
  set byv : BitVec n := BitString.equivBitVec (σ ∘ y)
  have hmsb : bz.msb = σ (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
    rw [BitVec.msb_eq_getLsbD_last]
    exact BitString.getLsbD_equivBitVec (σ ∘ z) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hsub : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsub, pow_succ, mul_comm]
  cases hsign : σ (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
  · have hEq : byv = bz := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitString.getLsbD_equivBitVec (σ ∘ y) ⟨i, hi⟩,
        BitString.getLsbD_equivBitVec (σ ∘ z) ⟨i, hi⟩]
      simpa [hsign] using hbits ⟨i, hi⟩
    have hnonneg : 0 ≤ bz.toInt := by
      have hmsb' : bz.msb = false := hmsb.trans hsign
      rw [BitVec.msb_eq_decide] at hmsb'
      have hlt : bz.toNat < 2 ^ (n - 1) := Nat.lt_of_not_le (of_decide_eq_false hmsb')
      rw [BitVec.toInt]
      split_ifs <;> omega
    rw [hEq, max_eq_right hnonneg]
  · have hEq : byv = 0#n := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitString.getLsbD_equivBitVec (σ ∘ y) ⟨i, hi⟩, BitVec.getLsbD_zero]
      simpa [hsign] using hbits ⟨i, hi⟩
    have hneg : bz.toInt < 0 := by
      have hmsb' : bz.msb = true := hmsb.trans hsign
      rw [BitVec.msb_eq_decide] at hmsb'
      have hge : 2 ^ (n - 1) ≤ bz.toNat := of_decide_eq_true hmsb'
      have hlt : bz.toNat < 2 ^ n := bz.isLt
      rw [BitVec.toInt]
      split_ifs <;> omega
    rw [hEq, BitVec.toInt_zero, max_eq_left (le_of_lt hneg)]

/-- Disjoint variable space for an `n`-bit ReLU gate. -/
inductive ReluVar (n : ℕ) where
  /-- Input bit variable `z_i`. -/
  | inVar : Fin n → ReluVar n
  /-- Output bit variable `y_i`. -/
  | outVar : Fin n → ReluVar n
  deriving DecidableEq

/-- Completeness of `reluCNF`: every signed `n`-bit input extends to a satisfying assignment. -/
theorem reluCNF_complete {n : ℕ} (hn : 0 < n) (x : BitString n) :
    ∃ σ : ReluVar n → Bool,
      (reluCNF hn ReluVar.inVar ReluVar.outVar).eval σ = true ∧
        ∀ i, σ (ReluVar.inVar i) = x i := by
  refine ⟨fun v ↦ match v with
    | .inVar i => x i
    | .outVar i => !(x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) && x i, ?_, fun _ ↦ rfl⟩
  rw [eval_reluCNF_iff]
  intro i
  rfl

/-! ### General Boolean Circuit Encoding via `CslibFrontier` Tseitin CNF -/

/-- Canonical `LogicalEncoding` of any multi-output Boolean circuit
`c : Cslib.Circuits.Circuit signature n k` via `Cslib.Circuits.Boolean.tseitinCNF`. -/
def circuitLogicalEncoding {n k : ℕ} (c : Circuit signature n k) :
    LogicalEncoding ℕ (Fin n) (Fin k) (BitString k) where
  modelCNF := tseitinCNF n c.code.1
  featVar i := i.val
  outVar j := (c.outputs j).toNat
  outBits := List.finRange k
  classBits bits j := bits j

/-- `circuitLogicalEncoding c` is faithful to the Boolean circuit classifier
`c.eval interpretation : BitString n → BitString k`, reusing
`CslibFrontier.Computability.Circuit.Boolean.Tseitin.eval_tseitinCNF_eq_true_iff_evalCode`. -/
theorem isFaithfulEncoding_circuit {n k : ℕ} (c : Circuit signature n k) :
    IsFaithfulEncoding (circuitLogicalEncoding c) (c.eval interpretation) := by
  have hcode := (Circuit.isSome_ofCode_iff (n := n) (m := k) (code := c.code)).1
    (by simp [Circuit.ofCode_code])
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    rw [LogicalEncoding.eval_outputEqCNF_eq_true_iff]
    intro j _
    have hlt : (c.outputs j).toNat < n + c.code.1.length := by
      have := hcode.2.2 (c.outputs j).toNat (by simp [Circuit.code])
      simpa [Circuit.code] using this
    have hwire := (eval_tseitinCNF_eq_true_iff_evalCode hcode.1 σ).1 hσ (c.outputs j).toNat hlt
    have heval := Circuit.eval_eq_evalOutput c (fun i : Fin n ↦ σ i.val) j
    change σ (c.outputs j).toNat = c.eval interpretation (fun i : Fin n ↦ σ i.val) j
    rw [heval, evalOutput]
    exact hwire
  · intro v
    let σ : ℕ → Bool := fun w ↦
      (evalCode interpretation false (List.ofFn v) c.code.1).getD w false
    have hσin : ∀ i : Fin n, σ i.val = v i := by
      intro i
      obtain ⟨r, hr⟩ := prefix_evalCode interpretation false (List.ofFn v) c.code.1
      dsimp only [σ]
      rw [← hr, List.getD_append _ _ _ _ (by simp [i.isLt]),
        List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
    refine ⟨σ, ?_, hσin⟩
    rw [circuitLogicalEncoding, eval_tseitinCNF_eq_true_iff_evalCode hcode.1]
    have hofFn : (List.ofFn fun i : Fin n ↦ σ i.val) = List.ofFn v := by
      congr 1
      funext i
      exact hσin i
    rw [hofFn]
    intro _ _
    rfl
  · intro c₁ c₂ h
    funext j
    exact h j (List.mem_finRange j)

end Papers.arxiv_2503_23870
