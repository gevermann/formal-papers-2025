module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import Papers.arxiv_2509_15691.Basic
public import Papers.arxiv_2509_15691.ConvolutionReduction
public import Papers.arxiv_2509_15691.DeCasteljauCircuit
public import Mathlib.Data.Nat.Factorial.Basic

import Papers.arxiv_2509_15691.DegreeExtension
import Papers.arxiv_2509_15691.SharedSubdivisionCircuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Circuits for Incremental Degree Extensions and Polynomial-Multiplication Reduction

Formalization under standard Lean axioms of the straight-line arithmetic circuits for
incremental degree extensions with precomputed weights, the `5 * d + 7`-gate degree-`+1`
incremental circuit, and the polynomial-multiplication complexity reduction from Sections 3 and 4 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), building on
`Papers/arxiv_2509_15691/DegreeExtension.lean` and
`Papers/arxiv_2509_15691/SharedSubdivisionCircuit.lean` (end-to-end degree-`+m` incremental and
combined fast-subdivision circuits are formalized in
`Papers/arxiv_2509_15691/IncrementalExtensionCircuit.lean`):

1. **Precomputed-weight degree-`+1` and degree-`+m` update circuits (Remark 3.4, Corollary 3.5)**:
   `degreeOneExtensionCircuit`, `degreeOneExtensionCircuit_size`,
   `degreeOneExtensionCircuit_eval` (`5 * d` gates);
   `degreeMExtensionCircuit`, `degreeMExtensionCircuit_size_le`,
   `degreeMExtensionCircuit_eval_apply`, `degreeMExtensionCircuit_eval` (`≤ 4 * d * m ^ 2` gates).
2. **End-to-end incremental degree-`+1` circuit without precomputed weight oracles**:
   `degreeOneIncrementalCircuit`, `degreeOneIncrementalCircuit_size`,
   `degreeOneIncrementalCircuit_eval` (`5 * d + 7` gates).
3. **Reduction to polynomial multiplication (Corollary 3.2)**:
   `bezierSubdivision_reduces_to_polyMul`.

## Main declarations

- `Papers.arxiv_2509_15691.degreeOneExtensionCircuit`,
  `Papers.arxiv_2509_15691.degreeOneExtensionCircuit_size`,
  `Papers.arxiv_2509_15691.degreeOneExtensionCircuit_eval`
- `Papers.arxiv_2509_15691.degreeOneIncrementalCircuit`,
  `Papers.arxiv_2509_15691.degreeOneIncrementalCircuit_size`,
  `Papers.arxiv_2509_15691.degreeOneIncrementalCircuit_eval`
- `Papers.arxiv_2509_15691.degreeMExtensionCircuit`,
  `Papers.arxiv_2509_15691.degreeMExtensionCircuit_size_le`,
  `Papers.arxiv_2509_15691.degreeMExtensionCircuit_eval_apply`,
  `Papers.arxiv_2509_15691.degreeMExtensionCircuit_eval`
- `Papers.arxiv_2509_15691.bezierSubdivision_reduces_to_polyMul`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 3, Corollary 3.2:
  `bezierSubdivision_reduces_to_polyMul`.
- Section 3, Remark 3.4:
  `degreeOneExtensionCircuit`, `degreeOneIncrementalCircuit`.
- Section 3, Corollary 3.5:
  `degreeMExtensionCircuit`.
-/

public section

namespace Papers.arxiv_2509_15691

open NumericalAnalysis

/-! ### Degree-`+1` Update Circuits -/

private def degreeOneScalarUpdateCircuit : ArithmeticCircuit ℝ (Fin 3 ⊕ Fin 3) Unit where
  size := 5
  gates
    | ⟨0, _⟩ => ⟨.mul, .input (.inr 0), .input (.inl 0)⟩
    | ⟨1, _⟩ => ⟨.mul, .input (.inr 2), .input (.inl 2)⟩
    | ⟨2, _⟩ => ⟨.mul, .input (.inr 1), .input (.inl 1)⟩
    | ⟨3, _⟩ => ⟨.add, .gate ⟨0, Nat.zero_lt_succ 2⟩, .gate ⟨1, Nat.one_lt_succ_succ 1⟩⟩
    | ⟨4, _⟩ =>
      ⟨.add, .gate ⟨3, Nat.lt_succ_self 3⟩, .gate ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩⟩
  outputs _ := .gate ⟨4, Nat.lt_succ_self 4⟩

/-- `d`-dimensional `O(d)`-gate real arithmetic circuit (`5 * d` gates) updating all `d`
coordinates of the new control point `V_{n+1} ∈ ℝ^d` when a degree-`n` Bézier curve is extended
by one control point `W_{n+1}`. -/
def degreeOneExtensionCircuit (d : ℕ) :
    ArithmeticCircuit ℝ (Fin 3 ⊕ (Fin d × Fin 3)) (Fin d) :=
  (ArithmeticCircuit.finPi d fun j : Fin d ↦
    degreeOneScalarUpdateCircuit.mapInput
      (fun q : Fin 3 ⊕ Fin 3 ↦ match q with
        | .inl idx => .inl idx
        | .inr idx => .inr (j, idx))).reindexOutput
    (fun j : Fin d ↦ (j, ()))

/-- Exact gate count `5 * d` (`O(d)`) of `degreeOneExtensionCircuit d`. -/
@[simp, grind =]
theorem degreeOneExtensionCircuit_size (d : ℕ) :
    (degreeOneExtensionCircuit d).size = 5 * d := by
  dsimp only [degreeOneExtensionCircuit]
  rw [ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.finPi_size]
  simp only [ArithmeticCircuit.mapInput_size]
  change (∑ _ : Fin d, 5) = 5 * d
  simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact evaluation of `degreeOneExtensionCircuit d` recovering `(V_{n+1})_j` in `5 * d` gates
from the precomputed degree-`n` `γ^s_{n+1}` outputs. -/
theorem degreeOneExtensionCircuit_eval {d n : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + 2) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (degreeOneExtensionCircuit d).eval
      (fun x ↦ match x with
        | .inl 0 => (1 - c) ^ (n + 1)
        | .inl 1 => c ^ (n + 1)
        | .inl 2 => s⁻¹ ^ (n + 1) * ((n + 1).factorial : ℝ)
        | .inr (j', 0) => W 0 j'
        | .inr (j', 1) => W (Fin.last (n + 1)) j'
        | .inr (j', 2) =>
            scaledGamma n s c
              (fun i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j' else 0) (n + 1))
      j =
      (leftSubdivisionControlPoints (n + 1) c W (Fin.last (n + 1))) j := by
  dsimp only [degreeOneExtensionCircuit]
  rw [ArithmeticCircuit.eval_reindexOutput, ArithmeticCircuit.eval_finPi,
    ArithmeticCircuit.eval_mapInput, ArithmeticCircuit.eval_def]
  simp only [degreeOneScalarUpdateCircuit, ArithmeticCircuit.wireVal_gate]
  rw [ArithmeticCircuit.gateVal_eq]
  simp only [ArithmeticGate.evalVal_mk, ArithmeticOp.eval_add, ArithmeticWire.evalVal_gate]
  rw [ArithmeticCircuit.gateVal_eq, ArithmeticCircuit.gateVal_eq]
  simp only [ArithmeticGate.evalVal_mk, ArithmeticOp.eval_add, ArithmeticOp.eval_mul,
    ArithmeticWire.evalVal_input, ArithmeticWire.evalVal_gate]
  rw [ArithmeticCircuit.gateVal_eq, ArithmeticCircuit.gateVal_eq]
  simp only [ArithmeticGate.evalVal_mk, ArithmeticOp.eval_mul, ArithmeticWire.evalVal_input]
  rw [leftSubdivisionControlPoints_succ_last n hs c W j]
  ring

private def prefixDegOneStepCircuit (n : ℕ) :
    ArithmeticCircuit ℝ ((Unit ⊕ Unit) ⊕ Fin 3) (Fin 3) where
  size := 7
  gates
    | ⟨0, _⟩ => ⟨.sub, .const 1, .input (.inl (.inl ()))⟩
    | ⟨1, _⟩ => ⟨.mul, .input (.inr 0), .input (.inr 2)⟩
    | ⟨2, _⟩ => ⟨.mul, .gate ⟨1, Nat.one_lt_two⟩, .input (.inl (.inl ()))⟩
    | ⟨3, _⟩ => ⟨.mul, .input (.inr 1), .input (.inr 2)⟩
    | ⟨4, _⟩ => ⟨.mul, .gate ⟨3, Nat.lt_succ_self 3⟩, .gate ⟨0, Nat.zero_lt_succ 3⟩⟩
    | ⟨5, _⟩ => ⟨.mul, .const ((n + 1 : ℕ) : ℝ), .input (.inr 2)⟩
    | ⟨6, _⟩ => ⟨.div, .gate ⟨5, Nat.lt_succ_self 5⟩, .input (.inl (.inr ()))⟩
  outputs
    | ⟨0, _⟩ => .gate ⟨4, by decide⟩
    | ⟨1, _⟩ => .gate ⟨2, by decide⟩
    | ⟨2, _⟩ => .gate ⟨6, by decide⟩

private lemma prefixDegOneStepCircuit_eval (n : ℕ) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    let env : (Unit ⊕ Unit) ⊕ Fin 3 → ℝ := fun x ↦ match x with
      | .inl (.inl ()) => c
      | .inl (.inr ()) => s
      | .inr 0 => s ^ n * c ^ n / (n.factorial : ℝ)
      | .inr 1 => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
      | .inr 2 => (n.factorial : ℝ) / s ^ n
    (prefixDegOneStepCircuit n).eval env 0 = (1 - c) ^ (n + 1) ∧
      (prefixDegOneStepCircuit n).eval env 1 = c ^ (n + 1) ∧
      (prefixDegOneStepCircuit n).eval env 2 = s⁻¹ ^ (n + 1) * ((n + 1).factorial : ℝ) := by
  intro env
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsn : s ^ n ≠ 0 := pow_ne_zero n hs
  have g0 : (prefixDegOneStepCircuit n).gateVal env ⟨0, by change 0 < 7; decide⟩ = 1 - c := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]; rfl
  have g1 : (prefixDegOneStepCircuit n).gateVal env ⟨1, by change 1 < 7; decide⟩ = c ^ n := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change (s ^ n * c ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) / s ^ n) = c ^ n
    field_simp
  have g2 :
      (prefixDegOneStepCircuit n).gateVal env ⟨2, by change 2 < 7; decide⟩ = c ^ (n + 1) := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change (prefixDegOneStepCircuit n).gateVal env ⟨1, by change 1 < 7; decide⟩ * c = _
    rw [g1, pow_succ]
  have g3 :
      (prefixDegOneStepCircuit n).gateVal env ⟨3, by change 3 < 7; decide⟩ = (1 - c) ^ n := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change (s ^ n * (1 - c) ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) / s ^ n) = _
    field_simp
  have g4 : (prefixDegOneStepCircuit n).gateVal env ⟨4, by change 4 < 7; decide⟩ =
      (1 - c) ^ (n + 1) := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change (prefixDegOneStepCircuit n).gateVal env ⟨3, by change 3 < 7; decide⟩ *
        (prefixDegOneStepCircuit n).gateVal env ⟨0, by change 0 < 7; decide⟩ = _
    rw [g3, g0, pow_succ]
  have g5 : (prefixDegOneStepCircuit n).gateVal env ⟨5, by change 5 < 7; decide⟩ =
      ((n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) / s ^ n) := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]; rfl
  have g6 : (prefixDegOneStepCircuit n).gateVal env ⟨6, by change 6 < 7; decide⟩ =
      s⁻¹ ^ (n + 1) * ((n + 1).factorial : ℝ) := by
    rw [ArithmeticCircuit.gateVal_eq_wireVal]
    change (prefixDegOneStepCircuit n).gateVal env ⟨5, by change 5 < 7; decide⟩ / s = _
    rw [g5, Nat.factorial_succ, Nat.cast_mul, inv_pow, pow_succ]
    field_simp [hs, hsn]
  refine ⟨?_, ?_, ?_⟩
  · rw [ArithmeticCircuit.eval_def]
    change (prefixDegOneStepCircuit n).wireVal env le_rfl
      (.gate ⟨4, by change 4 < 7; decide⟩) = _
    rw [ArithmeticCircuit.wireVal_gate]; exact g4
  · rw [ArithmeticCircuit.eval_def]
    change (prefixDegOneStepCircuit n).wireVal env le_rfl
      (.gate ⟨2, by change 2 < 7; decide⟩) = _
    rw [ArithmeticCircuit.wireVal_gate]; exact g2
  · rw [ArithmeticCircuit.eval_def]
    change (prefixDegOneStepCircuit n).wireVal env le_rfl
      (.gate ⟨6, by change 6 < 7; decide⟩) = _
    rw [ArithmeticCircuit.wireVal_gate]; exact g6

/-- End-to-end `O(d)`-gate incremental degree-`+1` circuit (`5 * d + 7` gates) computing
`V_{n+1} ∈ ℝ^d` directly from `(c, s)`, the degree-`n` prefix triple `(a_n, b_n, f_n)`, and
per-coordinate `(W_0 j, W_{n+1} j, γ^s_{n+1})`, without precomputed Bernstein or factorial
oracles. -/
def degreeOneIncrementalCircuit (d n : ℕ) :
    ArithmeticCircuit ℝ (((Unit ⊕ Unit) ⊕ Fin 3) ⊕ (Fin d × Fin 3)) (Fin d) :=
  (degreeOneExtensionCircuit d).comp
    (((prefixDegOneStepCircuit n).mapInput Sum.inl).prod
      ((ArithmeticCircuit.id ℝ (Fin d × Fin 3)).mapInput Sum.inr))

/-- Exact gate count `5 * d + 7` (`O(d)`) of `degreeOneIncrementalCircuit d n`. -/
@[simp, grind =]
theorem degreeOneIncrementalCircuit_size (d n : ℕ) :
    (degreeOneIncrementalCircuit d n).size = 5 * d + 7 := by
  dsimp only [degreeOneIncrementalCircuit]
  rw [ArithmeticCircuit.comp_size, ArithmeticCircuit.prod_size,
    ArithmeticCircuit.mapInput_size, ArithmeticCircuit.mapInput_size,
    ArithmeticCircuit.id_size, degreeOneExtensionCircuit_size]
  change 7 + 0 + 5 * d = 5 * d + 7
  omega

/-- Exact evaluation of `degreeOneIncrementalCircuit d n` recovering `(V_{n+1})_j` in `5 * d + 7`
gates from `(c, s)`, `(a_n, b_n, f_n)`, and `(W_0 j, W_{n+1} j, γ^s_{n+1})`. -/
theorem degreeOneIncrementalCircuit_eval {d n : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + 2) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (degreeOneIncrementalCircuit d n).eval
      (fun x ↦ match x with
        | .inl (.inl (.inl ())) => c
        | .inl (.inl (.inr ())) => s
        | .inl (.inr 0) => s ^ n * c ^ n / (n.factorial : ℝ)
        | .inl (.inr 1) => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
        | .inl (.inr 2) => (n.factorial : ℝ) / s ^ n
        | .inr (j', 0) => W 0 j'
        | .inr (j', 1) => W (Fin.last (n + 1)) j'
        | .inr (j', 2) =>
            scaledGamma n s c
              (fun i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j' else 0) (n + 1))
      j =
      (leftSubdivisionControlPoints (n + 1) c W (Fin.last (n + 1))) j := by
  let env : (((Unit ⊕ Unit) ⊕ Fin 3) ⊕ (Fin d × Fin 3)) → ℝ := fun x ↦ match x with
    | .inl (.inl (.inl ())) => c
    | .inl (.inl (.inr ())) => s
    | .inl (.inr 0) => s ^ n * c ^ n / (n.factorial : ℝ)
    | .inl (.inr 1) => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
    | .inl (.inr 2) => (n.factorial : ℝ) / s ^ n
    | .inr (j', 0) => W 0 j'
    | .inr (j', 1) => W (Fin.last (n + 1)) j'
    | .inr (j', 2) =>
        scaledGamma n s c
          (fun i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j' else 0) (n + 1)
  have hstep := prefixDegOneStepCircuit_eval n c hs
  have hsub : (fun x : (Unit ⊕ Unit) ⊕ Fin 3 ↦ env (.inl x)) =
      fun x ↦ match x with
        | .inl (.inl ()) => c
        | .inl (.inr ()) => s
        | .inr 0 => s ^ n * c ^ n / (n.factorial : ℝ)
        | .inr 1 => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
        | .inr 2 => (n.factorial : ℝ) / s ^ n := by
    ext x; rcases x with (u | u) | k
    · cases u; rfl
    · cases u; rfl
    · fin_cases k <;> rfl
  dsimp only [degreeOneIncrementalCircuit]
  rw [ArithmeticCircuit.eval_comp]
  have henv :
      (((prefixDegOneStepCircuit n).mapInput Sum.inl).prod
        ((ArithmeticCircuit.id ℝ (Fin d × Fin 3)).mapInput Sum.inr)).eval env =
      fun x ↦ match x with
        | .inl 0 => (1 - c) ^ (n + 1)
        | .inl 1 => c ^ (n + 1)
        | .inl 2 => s⁻¹ ^ (n + 1) * ((n + 1).factorial : ℝ)
        | .inr (j', 0) => W 0 j'
        | .inr (j', 1) => W (Fin.last (n + 1)) j'
        | .inr (j', 2) =>
            scaledGamma n s c
              (fun i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j' else 0) (n + 1) := by
    ext x; rcases x with k | ⟨j', q⟩
    · rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput,
        ArithmeticCircuit.eval_congr_env _ (fun y ↦ congrFun hsub y)]
      fin_cases k
      · exact hstep.1
      · exact hstep.2.1
      · exact hstep.2.2
    · rw [ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_mapInput,
        ArithmeticCircuit.eval_id]
      fin_cases q <;> rfl
  rw [ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun henv x)]
  exact degreeOneExtensionCircuit_eval c hs W j

/-! ### Degree-`+m` Update Circuits -/

private def degreeRScalarUpdateGate (r : ℕ) :
    (idx : Fin (4 * r)) →
      ArithmeticGate ℝ (Unit ⊕ (Fin (2 * r) × (Unit ⊕ Unit))) idx.val
  | ⟨k, _hk⟩ =>
    if hj : k / 2 < 2 * r then
      if hmod : k % 2 = 0 then
        ⟨.mul, .input (.inr (⟨k / 2, hj⟩, .inl ())), .input (.inr (⟨k / 2, hj⟩, .inr ()))⟩
      else
        if hk2 : k / 2 = 0 then
          have h0 : 0 < k := by omega
          ⟨.add, .input (.inl ()), .gate ⟨0, h0⟩⟩
        else
          have h1 : 2 * (k / 2 - 1) + 1 < k := by omega
          have h2 : 2 * (k / 2) < k := by omega
          ⟨.add, .gate ⟨2 * (k / 2 - 1) + 1, h1⟩, .gate ⟨2 * (k / 2), h2⟩⟩
    else ⟨.add, .const 0, .const 0⟩

private def degreeRScalarUpdateCircuit (r : ℕ) :
    ArithmeticCircuit ℝ (Unit ⊕ (Fin (2 * r) × (Unit ⊕ Unit))) Unit where
  size := 4 * r
  gates := degreeRScalarUpdateGate r
  outputs _ :=
    if h : 0 < 4 * r then .gate ⟨4 * r - 1, Nat.sub_lt h Nat.one_pos⟩ else .input (.inl ())

private lemma degreeRScalarUpdateCircuit_size (r : ℕ) :
    (degreeRScalarUpdateCircuit r).size = 4 * r := rfl

private lemma degreeRScalarUpdateCircuit_gate_even {r j : ℕ} (hj : j < 2 * r)
    (env : Unit ⊕ (Fin (2 * r) × (Unit ⊕ Unit)) → ℝ) :
    (degreeRScalarUpdateCircuit r).gateVal env
        ⟨2 * j, by rw [degreeRScalarUpdateCircuit_size]; omega⟩ =
      env (.inr (⟨j, hj⟩, .inl ())) * env (.inr (⟨j, hj⟩, .inr ())) := by
  rw [ArithmeticCircuit.gateVal_eq]
  change (degreeRScalarUpdateGate r ⟨2 * j, _⟩).evalVal env _ = _
  dsimp only [degreeRScalarUpdateGate]
  have hdiv : (2 * j) / 2 = j := Nat.mul_div_right j (by omega)
  have hmod : (2 * j) % 2 = 0 := Nat.mul_mod_right 2 j
  simp only [hdiv, hmod, hj, ↓reduceDIte]
  rfl

private lemma degreeRScalarUpdateCircuit_gate_odd {r j : ℕ} (hj : j < 2 * r)
    (env : Unit ⊕ (Fin (2 * r) × (Unit ⊕ Unit)) → ℝ) :
    (degreeRScalarUpdateCircuit r).gateVal env
        ⟨2 * j + 1, by rw [degreeRScalarUpdateCircuit_size]; omega⟩ =
      env (.inl ()) + ∑ i ∈ Finset.range (j + 1),
        if hi : i < 2 * r then env (.inr (⟨i, hi⟩, .inl ())) * env (.inr (⟨i, hi⟩, .inr ()))
        else 0 := by
  induction j with
  | zero =>
    rw [ArithmeticCircuit.gateVal_eq]
    change (degreeRScalarUpdateGate r ⟨1, _⟩).evalVal env _ = _
    dsimp only [degreeRScalarUpdateGate]
    simp only [show (1 : ℕ) / 2 = 0 by omega, show (1 : ℕ) % 2 = 1 by omega, hj, ↓reduceDIte,
      one_ne_zero]
    have h0 := degreeRScalarUpdateCircuit_gate_even hj env
    simp only [ArithmeticGate.evalVal_mk, ArithmeticOp.eval_add, ArithmeticWire.evalVal_input,
      ArithmeticWire.evalVal_gate]
    rw [h0, Finset.sum_range_one, dite_eq_left hj]
  | succ j ih =>
    rw [ArithmeticCircuit.gateVal_eq]
    change (degreeRScalarUpdateGate r ⟨2 * (j + 1) + 1, _⟩).evalVal env _ = _
    dsimp only [degreeRScalarUpdateGate]
    simp only [show (2 * (j + 1) + 1) / 2 = j + 1 by omega,
      show (2 * (j + 1) + 1) % 2 = 1 by omega, hj, ↓reduceDIte, one_ne_zero,
      Nat.add_eq_zero_iff, and_false, Nat.add_sub_cancel]
    simp only [ArithmeticGate.evalVal_mk, ArithmeticOp.eval_add, ArithmeticWire.evalVal_gate]
    rw [ih (by omega), degreeRScalarUpdateCircuit_gate_even hj env,
      Finset.sum_range_succ (n := j + 1), Finset.sum_range_succ (n := j),
      dite_eq_left (by omega : j < 2 * r), dite_eq_left hj]
    ring

private lemma degreeRScalarUpdateCircuit_eval (r : ℕ)
    (env : Unit ⊕ (Fin (2 * r) × (Unit ⊕ Unit)) → ℝ) :
    (degreeRScalarUpdateCircuit r).eval env () =
      env (.inl ()) + ∑ j : Fin (2 * r), env (.inr (j, .inl ())) * env (.inr (j, .inr ())) := by
  cases r with
  | zero =>
    rw [ArithmeticCircuit.eval_def]
    dsimp only [degreeRScalarUpdateCircuit]
    simp
  | succ r' =>
    have hpos : 0 < 4 * (r' + 1) := by omega
    rw [ArithmeticCircuit.eval_def]
    change (degreeRScalarUpdateCircuit (r' + 1)).wireVal env le_rfl
      ((degreeRScalarUpdateCircuit (r' + 1)).outputs ()) = _
    dsimp only [degreeRScalarUpdateCircuit]
    simp only [hpos, ↓reduceDIte, ArithmeticCircuit.wireVal_gate]
    have hlast : 4 * (r' + 1) - 1 = 2 * (2 * r' + 1) + 1 := by omega
    have hfin :
        (⟨4 * (r' + 1) - 1, by rw [degreeRScalarUpdateCircuit_size]; omega⟩ :
          Fin (degreeRScalarUpdateCircuit (r' + 1)).size) =
        ⟨2 * (2 * r' + 1) + 1, by rw [degreeRScalarUpdateCircuit_size]; omega⟩ :=
      Fin.ext hlast
    change (degreeRScalarUpdateCircuit (r' + 1)).gateVal env
      ⟨4 * (r' + 1) - 1, by rw [degreeRScalarUpdateCircuit_size]; omega⟩ = _
    rw [hfin, degreeRScalarUpdateCircuit_gate_odd (r := r' + 1) (j := 2 * r' + 1) (by omega) env,
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left (by omega : j.val < 2 * (r' + 1))]
    simp only [Fin.eta]

/-- `O(d m^2)`-gate real arithmetic circuit computing the `m` incremental left subdivision control
points `V_{n+1}, …, V_{n+m} ∈ ℝ^d` (`1 ≤ m ≤ n`) from the precomputed degree-`n` scaled convolution
outputs `γ^s_{n+r}` and Bernstein boundary weights. -/
def degreeMExtensionCircuit (d m : ℕ) :
    ArithmeticCircuit ℝ
      (Fin m × (Fin d × (Unit ⊕ (Fin (2 * (m + 1)) × (Unit ⊕ Unit))))) (Fin m × Fin d) :=
  (ArithmeticCircuit.finPi m fun r : Fin m ↦
    ArithmeticCircuit.finPi d fun j : Fin d ↦
      (degreeRScalarUpdateCircuit (r.val + 1)).mapInput
        (fun (q : Unit ⊕ (Fin (2 * (r.val + 1)) × (Unit ⊕ Unit))) ↦
          match q with
          | .inl () => (r, (j, .inl ()))
          | .inr (idx, side) => (r, (j, .inr (⟨idx.val, by omega⟩, side))))).reindexOutput
    (fun p : Fin m × Fin d ↦ (p.1, (p.2, ())))

/-- Exact gate count bound `(degreeMExtensionCircuit d m).size ≤ 4 * d * m ^ 2` (`O(d m^2)`). -/
theorem degreeMExtensionCircuit_size_le (d m : ℕ) :
    (degreeMExtensionCircuit d m).size ≤ 4 * d * m ^ 2 := by
  dsimp only [degreeMExtensionCircuit]
  rw [ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.finPi_size]
  simp only [ArithmeticCircuit.finPi_size, ArithmeticCircuit.mapInput_size,
    degreeRScalarUpdateCircuit_size]
  calc
    (∑ r : Fin m, ∑ _j : Fin d, 4 * (r.val + 1))
      ≤ ∑ _r : Fin m, 4 * d * m := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hr : r.val + 1 ≤ m := r.isLt
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        nlinarith
    _ = m * (4 * d * m) := by simp
    _ = 4 * d * m ^ 2 := by ring

/-- Pointwise evaluation formula for `degreeMExtensionCircuit d m` on an arbitrary input
assignment `env`. -/
theorem degreeMExtensionCircuit_eval_apply (d m : ℕ)
    (env : Fin m × (Fin d × (Unit ⊕ (Fin (2 * (m + 1)) × (Unit ⊕ Unit)))) → ℝ)
    (r : Fin m) (j : Fin d) :
    (degreeMExtensionCircuit d m).eval env (r, j) =
      env (r, (j, .inl ())) +
        ∑ idx : Fin (2 * (r.val + 1)),
          env (r, (j, .inr (⟨idx.val, by omega⟩, .inl ()))) *
            env (r, (j, .inr (⟨idx.val, by omega⟩, .inr ()))) := by
  dsimp only [degreeMExtensionCircuit]
  rw [ArithmeticCircuit.eval_reindexOutput, ArithmeticCircuit.eval_finPi,
    ArithmeticCircuit.eval_finPi, ArithmeticCircuit.eval_mapInput,
    degreeRScalarUpdateCircuit_eval]

/-- Exact evaluation of `degreeMExtensionCircuit d m` recovering all `m` extended control points
`V_{n+1}, …, V_{n+m} ∈ ℝ^d` for `1 ≤ m ≤ n` in `O(d m^2)` operations. -/
theorem degreeMExtensionCircuit_eval {d n m : ℕ} (hmn : m ≤ n) (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + m + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin m) (j : Fin d) :
    let wtrunc : Fin d → ℕ → ℝ := fun j' i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j' else 0
    let wext : Fin d → ℕ → ℝ := fun j' i ↦ if hi : i < n + m + 1 then W ⟨i, hi⟩ j' else 0
    (degreeMExtensionCircuit d m).eval
      (fun p ↦
        let r' := p.1
        let rr' := r'.val + 1
        let j' := p.2.1
        match p.2.2 with
        | .inl () =>
            s⁻¹ ^ (n + rr') * ((n + rr').factorial : ℝ) * scaledGamma n s c (wtrunc j') (n + rr')
        | .inr (idx, .inl ()) =>
            if idx.val < rr' then bernsteinBasis (n + rr') idx.val c
            else bernsteinBasis (n + rr') (n + 1 + (idx.val - rr')) c
        | .inr (idx, .inr ()) =>
            if idx.val < rr' then wext j' idx.val
            else wext j' (n + 1 + (idx.val - rr')))
      (r, j) =
      (leftSubdivisionControlPoints (n + m) c W ⟨n + (r.val + 1), by omega⟩) j := by
  intro wtrunc wext
  set rr := r.val + 1
  rw [degreeMExtensionCircuit_eval_apply, leftSubdivisionControlPoints_coord_eq,
    scalarLeftControlPoint_add_r_eq (by omega : 1 ≤ rr) (by omega : rr ≤ n) hs c (wext j)]
  dsimp only
  have hgamma : scaledGamma n s c (wtrunc j) (n + rr) = scaledGamma n s c (wext j) (n + rr) := by
    rw [scaledGamma_apply, scaledGamma_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hin : i ≤ n
    · have hi1 : i < n + 1 := Nat.lt_succ_of_le hin
      have hi2 : i < n + m + 1 := by omega
      simp only [scaledAlpha_apply, unscaledAlpha_of_le hin, wtrunc, wext, hi1, hi2, ↓reduceDIte]
    · simp [scaledAlpha_apply, unscaledAlpha_of_gt (Nat.lt_of_not_ge hin)]
  have hsplit_fin :
      (∑ idx : Fin (2 * rr),
        (if idx.val < rr then bernsteinBasis (n + rr) idx.val c
          else bernsteinBasis (n + rr) (n + 1 + (idx.val - rr)) c) *
        (if idx.val < rr then wext j idx.val
          else wext j (n + 1 + (idx.val - rr)))) =
      (∑ i ∈ Finset.range rr, bernsteinBasis (n + rr) i c * wext j i) +
        (∑ i ∈ Finset.Icc (n + 1) (n + rr), bernsteinBasis (n + rr) i c * wext j i) := by
    rw [Fin.sum_univ_eq_sum_range (fun idx ↦
        (if idx < rr then bernsteinBasis (n + rr) idx c
          else bernsteinBasis (n + rr) (n + 1 + (idx - rr)) c) *
        (if idx < rr then wext j idx else wext j (n + 1 + (idx - rr)))),
      ← Finset.sum_range_add_sum_Ico _ (by omega : rr ≤ 2 * rr)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
    · have hbij :
          (∑ x ∈ Finset.Ico rr (2 * rr),
            (if x < rr then bernsteinBasis (n + rr) x c
              else bernsteinBasis (n + rr) (n + 1 + (x - rr)) c) *
            (if x < rr then wext j x else wext j (n + 1 + (x - rr)))) =
          ∑ x ∈ Finset.Ico rr (2 * rr),
            bernsteinBasis (n + rr) (n + 1 + (x - rr)) c * wext j (n + 1 + (x - rr)) := by
        refine Finset.sum_congr rfl fun x hx ↦ by
          simp [not_lt.mpr (Finset.mem_Ico.mp hx).1]
      rw [hbij]
      refine Finset.sum_bij (fun x _ ↦ n + 1 + (x - rr))
        (fun x hx ↦ by obtain ⟨h1, h2⟩ :=
          Finset.mem_Ico.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hx₁
          obtain ⟨h2, _⟩ := Finset.mem_Ico.mp hx₂; omega)
        (fun y hy ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hy
          exact ⟨y - (n + 1) + rr, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
  rw [hgamma, hsplit_fin]
  ring

/-! ### Reduction to Polynomial Multiplication (Corollary in Section 3) -/

private def mulPairRealCircuit : ArithmeticCircuit ℝ (Unit ⊕ Unit) Unit where
  size := 1
  gates _ := ⟨.mul, .input (.inl ()), .input (.inr ())⟩
  outputs _ := .gate ⟨0, Nat.zero_lt_one⟩

/-- Complexity reduction (Corollary 3.2): given any real degree-`n`
polynomial multiplication circuit `M` (such as `NumericalAnalysis.polyMulRealCircuit n`), degree-`n`
`d`-dimensional Bézier curve subdivision is computed by an explicit real circuit of size
`d * M.size + (20 * n + 10) * d + 66 * n + 33` (`O(d · size(M) + d n)`). -/
theorem bezierSubdivision_reduces_to_polyMul (d n : ℕ)
    (M : ArithmeticCircuit ℝ (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (2 * n + 1)))
    (hM : ∀ (a b : Fin (n + 1) → ℝ) (r : Fin (2 * n + 1)),
      M.eval (Sum.elim a b) r =
        ∑ i ∈ Finset.range (r.val + 1),
          (if hi : i < n + 1 then a ⟨i, hi⟩ else 0) *
            (if hj : r.val - i < n + 1 then b ⟨r.val - i, hj⟩ else 0)) :
    ∃ C : ArithmeticCircuit ℝ (Unit ⊕ (Fin (n + 1) × Fin d)) (Fin (n + 1) × Fin d),
      C.size ≤ d * M.size + (20 * n + 10) * d + 66 * n + 33 ∧
      ∀ (c : ℝ) (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d),
        C.eval (deCasteljauEnv c W) (k, j) = (leftSubdivisionControlPoints n c W k) j := by
  let prefixReal := (subdivisionPrefixCircuit n).toReal
  let coordCircuit :
      ArithmeticCircuit ℝ ((Fin (n + 1) × Fin 3) ⊕ (Fin (n + 1) × Fin d)) (Fin d × Fin (n + 1)) :=
    ArithmeticCircuit.finPi d fun j : Fin d ↦
      let makeAlpha :
          ArithmeticCircuit ℝ ((Fin (n + 1) × Fin 3) ⊕ (Fin (n + 1) × Fin d)) (Fin (n + 1)) :=
        (ArithmeticCircuit.finPi (n + 1) fun i : Fin (n + 1) ↦
          mulPairRealCircuit.mapInput
            (fun q : Unit ⊕ Unit ↦ match q with
              | .inl () => .inr (i, j)
              | .inr () => .inl (i, 0))).reindexOutput (fun i : Fin (n + 1) ↦ (i, ()))
      let makeBeta :
          ArithmeticCircuit ℝ ((Fin (n + 1) × Fin 3) ⊕ (Fin (n + 1) × Fin d)) (Fin (n + 1)) :=
        ArithmeticCircuit.wireMap ℝ ((Fin (n + 1) × Fin 3) ⊕ (Fin (n + 1) × Fin d))
          (Fin (n + 1)) (fun i ↦ .inr (.inl (i, 1)))
      let conv := M.comp (makeAlpha.prod makeBeta)
      let scaleOut :
          ArithmeticCircuit ℝ
            (((Fin (n + 1) × Fin 3) ⊕ (Fin (n + 1) × Fin d)) ⊕ Fin (2 * n + 1)) (Fin (n + 1)) :=
        (ArithmeticCircuit.finPi (n + 1) fun i : Fin (n + 1) ↦
          mulPairRealCircuit.mapInput
            (fun q : Unit ⊕ Unit ↦ match q with
              | .inl () => .inl (.inl (i, 2))
              | .inr () => .inr ⟨i.val, by omega⟩)).reindexOutput
          (fun i : Fin (n + 1) ↦ (i, ()))
      scaleOut.comp
        ((ArithmeticCircuit.id ℝ ((Fin (n + 1) × Fin 3) ⊕ (Fin (n + 1) × Fin d))).prod conv)
  let preStage :
      ArithmeticCircuit ℝ (Unit ⊕ (Fin (n + 1) × Fin d))
        ((Fin (n + 1) × Fin 3) ⊕ (Fin (n + 1) × Fin d)) :=
    (prefixReal.comp
      (ArithmeticCircuit.wireMap ℝ (Unit ⊕ (Fin (n + 1) × Fin d)) (Unit ⊕ Unit)
        (fun x ↦ match x with | .inl () => .inr (.inl ()) | .inr () => .inl 1))).prod
      (ArithmeticCircuit.wireMap ℝ
        (Unit ⊕ (Fin (n + 1) × Fin d)) (Fin (n + 1) × Fin d) (fun p ↦ .inr (.inr p)))
  refine ⟨(coordCircuit.comp preStage).reindexOutput Prod.swap, ?_, ?_⟩
  · dsimp only [coordCircuit, preStage, prefixReal, mulPairRealCircuit]
    rw [ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.comp_size,
      ArithmeticCircuit.finPi_size, ArithmeticCircuit.prod_size, ArithmeticCircuit.comp_size,
      ArithmeticCircuit.toReal_size, subdivisionPrefixCircuit_size,
      ArithmeticCircuit.wireMap_size, ArithmeticCircuit.wireMap_size]
    simp only [ArithmeticCircuit.comp_size, ArithmeticCircuit.prod_size, ArithmeticCircuit.id_size,
      ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.finPi_size,
      ArithmeticCircuit.mapInput_size, ArithmeticCircuit.wireMap_size, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : 0 + 11 * (3 + 6 * n) + 0 + d * (0 + ((n + 1) * 1 + 0 + M.size) + (n + 1) * 1) =
        d * M.size + (2 * n + 2) * d + 66 * n + 33 := by ring
    have h2 : (2 * n + 2) * d ≤ (20 * n + 10) * d := Nat.mul_le_mul_right d (by omega)
    omega
  · intro c W k j
    have hmul :
        ∀ e : Unit ⊕ Unit → ℝ, mulPairRealCircuit.eval e () = e (.inl ()) * e (.inr ()) := by
      intro e; rw [ArithmeticCircuit.eval_def]
      simp only [mulPairRealCircuit, ArithmeticCircuit.wireVal_gate]
      rw [ArithmeticCircuit.gateVal_eq]
      simp only [ArithmeticGate.evalVal_mk, ArithmeticOp.eval_mul, ArithmeticWire.evalVal_input]
    dsimp only [coordCircuit, preStage, prefixReal, Prod.swap]
    rw [ArithmeticCircuit.eval_reindexOutput, ArithmeticCircuit.eval_comp,
      ArithmeticCircuit.eval_finPi, ArithmeticCircuit.eval_comp,
      ArithmeticCircuit.eval_reindexOutput, ArithmeticCircuit.eval_finPi,
      ArithmeticCircuit.eval_mapInput, hmul]
    simp only [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_prod_inr,
      ArithmeticCircuit.eval_id, ArithmeticCircuit.eval_comp, ArithmeticCircuit.eval_wireMap,
      ArithmeticCircuit.eval_toReal, Prod.fst_swap, Prod.snd_swap]
    have hfun :
        (fun a : Unit ⊕ Unit ↦
          ((Sum.elim (fun c ↦ c) (deCasteljauEnv c W)
            (match a with | .inl () => .inr (.inl ()) | .inr () => .inl 1) : ℝ) : ℂ)) =
        fun x : Unit ⊕ Unit ↦ Sum.elim (fun _ ↦ (c : ℂ)) (fun _ ↦ (1 : ℂ)) x := by
      ext (⟨⟩ | ⟨⟩) <;> simp [deCasteljauEnv_inl]
    have hpref0 :
        (((subdivisionPrefixCircuit n).eval
          (fun a : Unit ⊕ Unit ↦
            ((Sum.elim (fun c ↦ c) (deCasteljauEnv c W)
              (match a with | .inl () => .inr (.inl ()) | .inr () => .inl 1) : ℝ) : ℂ))
          (k, 2)).re) = (k.val.factorial : ℝ) := by
      obtain ⟨_, _, h2⟩ := subdivisionPrefixCircuit_eval n (c : ℂ) (1 : ℂ) one_ne_zero k
      rw [hfun]; simpa using congrArg Complex.re h2
    have hprod_elim : ∀ {α β₁ β₂ : Type}
        (C₁ : ArithmeticCircuit ℝ α β₁) (C₂ : ArithmeticCircuit ℝ α β₂) (e : α → ℝ),
        (C₁.prod C₂).eval e = Sum.elim (C₁.eval e) (C₂.eval e) := by
      intro α β₁ β₂ C₁ C₂ e; ext (b₁ | b₂) <;> simp
    rw [hpref0, hprod_elim, hM, leftSubdivisionControlPoints_coord_eq,
      scalarLeftControlPoint_eq_factorial_mul_gamma (Nat.lt_succ_iff.mp k.isLt),
      unscaledGamma_apply]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < n + 1 := by have := Finset.mem_range.mp hi; have := k.isLt; omega
    have hki : k.val - i < n + 1 := by omega
    rw [hprod_elim]
    simp only [hik, hki, ↓reduceDIte, ArithmeticCircuit.eval_reindexOutput,
      ArithmeticCircuit.eval_finPi, ArithmeticCircuit.eval_mapInput, ArithmeticCircuit.eval_comp,
      ArithmeticCircuit.eval_wireMap, ArithmeticCircuit.eval_toReal, hmul, Sum.elim_inl,
      Sum.elim_inr, deCasteljauEnv_inr]
    have halpha_pref :
        (((subdivisionPrefixCircuit n).eval
          (fun a : Unit ⊕ Unit ↦
            ((Sum.elim (fun c ↦ c) (deCasteljauEnv c W)
              (match a with | .inl () => .inr (.inl ()) | .inr () => .inl 1) : ℝ) : ℂ))
          (⟨i, hik⟩, 0)).re) = c ^ i / (i.factorial : ℝ) := by
      obtain ⟨h0, _, _⟩ := subdivisionPrefixCircuit_eval n (c : ℂ) (1 : ℂ) one_ne_zero ⟨i, hik⟩
      rw [hfun]; simpa [← Complex.ofReal_pow] using congrArg Complex.re h0
    have hbeta_pref :
        (((subdivisionPrefixCircuit n).eval
          (fun a : Unit ⊕ Unit ↦
            ((Sum.elim (fun c ↦ c) (deCasteljauEnv c W)
              (match a with | .inl () => .inr (.inl ()) | .inr () => .inl 1) : ℝ) : ℂ))
          (⟨k.val - i, hki⟩, 1)).re) = (1 - c) ^ (k.val - i) / ((k.val - i).factorial : ℝ) := by
      obtain ⟨_, h1, _⟩ :=
        subdivisionPrefixCircuit_eval n (c : ℂ) (1 : ℂ) one_ne_zero ⟨k.val - i, hki⟩
      rw [hfun]
      simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow] using
        congrArg Complex.re h1
    rw [halpha_pref, hbeta_pref, unscaledAlpha_of_le (Nat.lt_succ_iff.mp hik),
      unscaledBeta_of_le (Nat.lt_succ_iff.mp hki), dite_eq_left hik]
    ring

end Papers.arxiv_2509_15691
