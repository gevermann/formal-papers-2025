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
public import Papers.arxiv_2509_15691.FastSubdivision
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import PaperLib.NumericalAnalysis.FastFourier.Radix2FFT
import Papers.arxiv_2509_15691.BatchChannelCircuit
import Papers.arxiv_2509_15691.DegreeExtension
import Papers.arxiv_2509_15691.DegreeExtensionCircuits
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Incremental Degree-`+m` and Combined Fast Subdivision Circuits

Formalization under standard Lean axioms of the end-to-end incremental degree-`+m` arithmetic
circuit and the combined `O(d (n log n + m^2))` Bézier curve subdivision circuit without
precomputed weight oracles from Sections 3 and 4 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):

1. **End-to-end incremental degree-`+m` circuit (`O(d m^2)` gates)**:
   `degreeMIncrementalCircuit`, `degreeMIncrementalCircuit_size_le`,
   `degreeMIncrementalCircuit_size_bound`, `degreeMIncrementalCircuit_eval`.
2. **Combined fast subdivision with degree-`+m` extension (`O(d (n log n + m^2))` gates)**:
   `fastSubdivisionWithDegreeExtensionCircuit`, `fastSubdivisionWithDegreeExtensionCircuit_size`,
   `fastSubdivisionWithDegreeExtensionCircuit_eval`,
   `fastSubdivisionWithDegreeExtensionCircuit_size_bound`.

## Main declarations

- `Papers.arxiv_2509_15691.degreeMIncrementalCircuit`,
  `Papers.arxiv_2509_15691.degreeMIncrementalCircuit_size_le`,
  `Papers.arxiv_2509_15691.degreeMIncrementalCircuit_size_bound`,
  `Papers.arxiv_2509_15691.degreeMIncrementalCircuit_eval`
- `Papers.arxiv_2509_15691.fastSubdivisionWithDegreeExtensionCircuit`,
  `Papers.arxiv_2509_15691.fastSubdivisionWithDegreeExtensionCircuit_size`,
  `Papers.arxiv_2509_15691.fastSubdivisionWithDegreeExtensionCircuit_eval`,
  `Papers.arxiv_2509_15691.fastSubdivisionWithDegreeExtensionCircuit_size_bound`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 3, Corollary 3.5:
  `degreeMIncrementalCircuit`, `fastSubdivisionWithDegreeExtensionCircuit`.
-/

public section

namespace Papers.arxiv_2509_15691

open NumericalAnalysis

/-! ### End-to-End Incremental Degree-`+m` and Combined Fast Subdivision Circuits -/

private def powSeqCircuit (m : ℕ) : ArithmeticCircuit ℝ Unit (Fin (m + 1)) where
  size := m
  gates k := ⟨.mul, if h0 : k.val = 0 then .const 1 else .gate ⟨k.val - 1, by omega⟩, .input ()⟩
  outputs i := if h0 : i.val = 0 then .const 1 else .gate ⟨i.val - 1, by omega⟩

private lemma powSeqCircuit_eval (m : ℕ) (x : ℝ) (i : Fin (m + 1)) :
    (powSeqCircuit m).eval (fun _ ↦ x) i = x ^ i.val := by
  have hgate : ∀ (k : ℕ) (hk : k < m),
      (powSeqCircuit m).gateVal (fun _ ↦ x) ⟨k, hk⟩ = x ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro hk; rw [ArithmeticCircuit.gateVal_eq_wireVal]
      have hg : (powSeqCircuit m).gates ⟨0, hk⟩ = ⟨.mul, .const 1, .input ()⟩ := rfl
      rw [hg, ArithmeticOp.eval_mul, ArithmeticCircuit.wireVal_const,
        ArithmeticCircuit.wireVal_input, one_mul, pow_one]
    | succ k ih =>
      intro hk; rw [ArithmeticCircuit.gateVal_eq_wireVal]
      have hk' : k < (powSeqCircuit m).size := by change k < m; omega
      have hg : (powSeqCircuit m).gates ⟨k + 1, hk⟩ =
          ⟨.mul, .gate ⟨k, Nat.lt_succ_self k⟩, .input ()⟩ := by dsimp [powSeqCircuit]
      rw [hg, ArithmeticOp.eval_mul, ArithmeticCircuit.wireVal_gate,
        ArithmeticCircuit.wireVal_input]
      change (powSeqCircuit m).gateVal (fun _ ↦ x) ⟨k, hk'⟩ * x = _
      rw [ih hk', ← pow_succ]
  cases hk0 : i.val with
  | zero =>
    rw [ArithmeticCircuit.eval_def]
    have hout : (powSeqCircuit m).outputs i = .const 1 := by
      dsimp [powSeqCircuit]; exact dite_eq_left hk0
    rw [hout, ArithmeticCircuit.wireVal_const, pow_zero]
  | succ k =>
    have hk : k < m := by have := i.isLt; omega
    rw [ArithmeticCircuit.eval_def]
    have hout : (powSeqCircuit m).outputs i = .gate ⟨k, hk⟩ := by
      dsimp [powSeqCircuit]; rw [dite_eq_right (by omega : i.val ≠ 0)]
      exact congrArg ArithmeticWire.gate (Fin.ext (by dsimp; omega))
    rw [hout, ArithmeticCircuit.wireVal_gate]; exact hgate k hk

private def oneSubInputCircuit : ArithmeticCircuit ℝ ((Unit ⊕ Unit) ⊕ Fin 3) Unit where
  size := 1
  gates _ := ⟨.sub, .const 1, .input (.inl (.inl ()))⟩
  outputs _ := .gate ⟨0, Nat.zero_lt_one⟩

private def powCNPairCircuit : ArithmeticCircuit ℝ ((Unit ⊕ Unit) ⊕ Fin 3) (Unit ⊕ Unit) where
  size := 2
  gates
    | ⟨0, _⟩ => ⟨.mul, .input (.inr 0), .input (.inr 2)⟩
    | ⟨1, _⟩ => ⟨.mul, .input (.inr 1), .input (.inr 2)⟩
  outputs
    | .inl () => .gate ⟨0, by decide⟩
    | .inr () => .gate ⟨1, by decide⟩

private def fStepRecurrenceCircuit (n m : ℕ) :
    ArithmeticCircuit ℝ ((Unit ⊕ Unit) ⊕ Fin 3) (Fin (m + 1)) where
  size := 2 * m
  gates g :=
    let k : ℕ := g.val / 2
    if hr : g.val % 2 = 0 then
      ⟨.mul, if h0 : k = 0 then .input (.inr 2) else .gate ⟨2 * (k - 1) + 1, by omega⟩,
        .const ((n + k + 1 : ℕ) : ℝ)⟩
    else ⟨.div, .gate ⟨2 * k, by omega⟩, .input (.inl (.inr ()))⟩
  outputs i := if h0 : i.val = 0 then .input (.inr 2) else .gate ⟨2 * (i.val - 1) + 1, by omega⟩

private lemma fStepRecurrenceCircuit_eval (n m : ℕ) (c : ℝ) {s : ℝ} (hs : s ≠ 0) (i : Fin (m + 1)) :
    let env : (Unit ⊕ Unit) ⊕ Fin 3 → ℝ := fun x ↦ match x with
      | .inl (.inl ()) => c
      | .inl (.inr ()) => s
      | .inr 0 => s ^ n * c ^ n / (n.factorial : ℝ)
      | .inr 1 => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
      | .inr 2 => (n.factorial : ℝ) / s ^ n
    (fStepRecurrenceCircuit n m).eval env i = ((n + i.val).factorial : ℝ) / s ^ (n + i.val) := by
  intro env
  have hgate_even : ∀ {k : ℕ} (hk : k < m),
      (fStepRecurrenceCircuit n m).gateVal env ⟨2 * k, by change 2 * k < 2 * m; omega⟩ =
        (if k = 0 then env (.inr 2) else
          (fStepRecurrenceCircuit n m).gateVal env
            ⟨2 * (k - 1) + 1, by change 2 * (k - 1) + 1 < 2 * m; omega⟩) *
          ((n + k + 1 : ℕ) : ℝ) := by
    intro k hk; rw [ArithmeticCircuit.gateVal_eq_wireVal]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hg0 : (fStepRecurrenceCircuit n m).gates ⟨2 * 0, by change 2 * 0 < 2 * m; omega⟩ =
          ⟨.mul, .input (.inr 2), .const ((n + 0 + 1 : ℕ) : ℝ)⟩ := by
        dsimp only [fStepRecurrenceCircuit]; simp
      rw [hg0, ArithmeticOp.eval_mul, ArithmeticCircuit.wireVal_input,
        ArithmeticCircuit.wireVal_const, ite_eq_left rfl]
    · have hg0 : (fStepRecurrenceCircuit n m).gates ⟨2 * k, by change 2 * k < 2 * m; omega⟩ =
          ⟨.mul, .gate ⟨2 * (k - 1) + 1, by change 2 * (k - 1) + 1 < 2 * k; omega⟩,
            .const ((n + k + 1 : ℕ) : ℝ)⟩ := by
        dsimp only [fStepRecurrenceCircuit]
        simp [Nat.mul_mod_right, Nat.mul_div_cancel_left k Nat.zero_lt_two, hk0]
      rw [hg0, ArithmeticOp.eval_mul, ArithmeticCircuit.wireVal_gate,
        ArithmeticCircuit.wireVal_const, ite_eq_right hk0]
  have hgate_odd : ∀ {k : ℕ} (hk : k < m),
      (fStepRecurrenceCircuit n m).gateVal env
          ⟨2 * k + 1, by change 2 * k + 1 < 2 * m; omega⟩ =
        (fStepRecurrenceCircuit n m).gateVal env
            ⟨2 * k, by change 2 * k < 2 * m; omega⟩ / env (.inl (.inr ())) := by
    intro k hk; rw [ArithmeticCircuit.gateVal_eq_wireVal]
    have hg1 : (fStepRecurrenceCircuit n m).gates
          ⟨2 * k + 1, by change 2 * k + 1 < 2 * m; omega⟩ =
        ⟨.div, .gate ⟨2 * k, Nat.lt_succ_self (2 * k)⟩, .input (.inl (.inr ()))⟩ := by
      dsimp only [fStepRecurrenceCircuit]
      simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rw [hg1, ArithmeticOp.eval_div, ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.wireVal_input]
  have hall : ∀ (k : ℕ) (hk : k < m + 1),
      (fStepRecurrenceCircuit n m).eval env ⟨k, hk⟩ = ((n + k).factorial : ℝ) / s ^ (n + k) := by
    intro k; induction k with
    | zero =>
      intro hk; rw [ArithmeticCircuit.eval_def]
      have hout : (fStepRecurrenceCircuit n m).outputs ⟨0, hk⟩ = .input (.inr 2) := rfl
      rw [hout, ArithmeticCircuit.wireVal_input]; rfl
    | succ k ih =>
      intro hk; have hkm : k < m := Nat.succ_lt_succ_iff.mp hk
      have hodd : (fStepRecurrenceCircuit n m).gateVal env
            ⟨2 * k + 1, by change 2 * k + 1 < 2 * m; omega⟩ =
          ((n + (k + 1)).factorial : ℝ) / s ^ (n + (k + 1)) := by
        rw [hgate_odd hkm, hgate_even hkm]
        have hprev : (if k = 0 then env (.inr 2) else
            (fStepRecurrenceCircuit n m).gateVal env
              ⟨2 * (k - 1) + 1, by change 2 * (k - 1) + 1 < 2 * m; omega⟩) =
            ((n + k).factorial : ℝ) / s ^ (n + k) := by
          rcases eq_or_ne k 0 with rfl | hk0
          · rw [ite_eq_left rfl]; rfl
          · rw [ite_eq_right hk0]
            have hih := ih (Nat.lt_succ_of_lt hkm); rw [ArithmeticCircuit.eval_def] at hih
            have hout : (fStepRecurrenceCircuit n m).outputs ⟨k, Nat.lt_succ_of_lt hkm⟩ =
                .gate ⟨2 * (k - 1) + 1, by change 2 * (k - 1) + 1 < 2 * m; omega⟩ := by
              dsimp [fStepRecurrenceCircuit]; rw [dite_eq_right hk0]
            rw [hout, ArithmeticCircuit.wireVal_gate] at hih; exact hih
        rw [hprev]
        have hsnk : s ^ (n + k) ≠ 0 := pow_ne_zero (n + k) hs
        have hfac : ((n + (k + 1)).factorial : ℝ) =
            ((n + k + 1 : ℕ) : ℝ) * ((n + k).factorial : ℝ) := by
          rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        have hpow : s ^ (n + (k + 1)) = s ^ (n + k) * s := by
          rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ]
        change (((n + k).factorial : ℝ) / s ^ (n + k) * ((n + k + 1 : ℕ) : ℝ)) / s = _
        rw [hfac, hpow]; field_simp [hs, hsnk]
      rw [ArithmeticCircuit.eval_def]
      have hout : (fStepRecurrenceCircuit n m).outputs ⟨k + 1, hk⟩ =
          .gate ⟨2 * k + 1, by change 2 * k + 1 < 2 * m; omega⟩ := by
        dsimp [fStepRecurrenceCircuit]
      rw [hout, ArithmeticCircuit.wireVal_gate]; exact hodd
  exact hall i.val i.isLt

private def degMPrecomputeCircuit (n m : ℕ) :
    ArithmeticCircuit ℝ ((Unit ⊕ Unit) ⊕ Fin 3)
      (((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit)) ⊕ Fin (m + 1)) :=
  let powC := (powSeqCircuit m).mapInput (fun _ : Unit ↦ Sum.inl (Sum.inl ()))
  let powOneSubC := (powSeqCircuit m).comp oneSubInputCircuit
  ((powC.prod powOneSubC).prod powCNPairCircuit).prod (fStepRecurrenceCircuit n m)

private lemma degMPrecomputeCircuit_size (n m : ℕ) :
    (degMPrecomputeCircuit n m).size = 4 * m + 3 := by
  dsimp only [degMPrecomputeCircuit]
  rw [ArithmeticCircuit.prod_size, ArithmeticCircuit.prod_size, ArithmeticCircuit.prod_size,
    ArithmeticCircuit.mapInput_size, ArithmeticCircuit.comp_size]
  change (m + (1 + m) + 2) + 2 * m = 4 * m + 3; omega

private lemma degMPrecomputeCircuit_eval (n m : ℕ) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    let env : (Unit ⊕ Unit) ⊕ Fin 3 → ℝ := fun x ↦ match x with
      | .inl (.inl ()) => c
      | .inl (.inr ()) => s
      | .inr 0 => s ^ n * c ^ n / (n.factorial : ℝ)
      | .inr 1 => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
      | .inr 2 => (n.factorial : ℝ) / s ^ n
    (∀ i : Fin (m + 1), (degMPrecomputeCircuit n m).eval env (.inl (.inl (.inl i))) = c ^ i.val) ∧
    (∀ i : Fin (m + 1),
      (degMPrecomputeCircuit n m).eval env (.inl (.inl (.inr i))) = (1 - c) ^ i.val) ∧
    (degMPrecomputeCircuit n m).eval env (.inl (.inr (.inl ()))) = c ^ n ∧
    (degMPrecomputeCircuit n m).eval env (.inl (.inr (.inr ()))) = (1 - c) ^ n ∧
    (∀ k : Fin (m + 1),
      (degMPrecomputeCircuit n m).eval env (.inr k) =
        ((n + k.val).factorial : ℝ) / s ^ (n + k.val)) := by
  intro env
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsn : s ^ n ≠ 0 := pow_ne_zero n hs
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, fun k ↦ ?_⟩
  · dsimp only [degMPrecomputeCircuit]
    rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_prod_inl,
      ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput]
    exact powSeqCircuit_eval m c i
  · dsimp only [degMPrecomputeCircuit]
    rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_prod_inl,
      ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_comp]
    have hone : (fun _ : Unit ↦ oneSubInputCircuit.eval env ()) = fun _ ↦ 1 - c := by
      ext ⟨⟩; rw [ArithmeticCircuit.eval_def]
      change oneSubInputCircuit.wireVal env le_rfl (.gate ⟨0, Nat.zero_lt_one⟩) = 1 - c
      rw [ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.gateVal_eq_wireVal]; rfl
    rw [ArithmeticCircuit.eval_congr_env _ (fun u ↦ congrFun hone u)]
    exact powSeqCircuit_eval m (1 - c) i
  · dsimp only [degMPrecomputeCircuit]
    rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_prod_inr,
      ArithmeticCircuit.eval_def]
    change powCNPairCircuit.wireVal env le_rfl (.gate ⟨0, by decide⟩) = c ^ n
    rw [ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.gateVal_eq_wireVal]
    change (s ^ n * c ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) / s ^ n) = c ^ n; field_simp
  · dsimp only [degMPrecomputeCircuit]
    rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_prod_inr,
      ArithmeticCircuit.eval_def]
    change powCNPairCircuit.wireVal env le_rfl (.gate ⟨1, by decide⟩) = (1 - c) ^ n
    rw [ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.gateVal_eq_wireVal]
    change (s ^ n * (1 - c) ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) / s ^ n) = (1 - c) ^ n
    field_simp
  · dsimp only [degMPrecomputeCircuit]
    rw [ArithmeticCircuit.eval_prod_inr]; exact fStepRecurrenceCircuit_eval n m c hs k

private def mul3ConstCircuit (K : ℝ) : ArithmeticCircuit ℝ (Fin 3) Unit where
  size := 3
  gates
    | ⟨0, _⟩ => ⟨.mul, .const K, .input 0⟩
    | ⟨1, _⟩ => ⟨.mul, .gate ⟨0, Nat.zero_lt_one⟩, .input 1⟩
    | ⟨2, _⟩ => ⟨.mul, .gate ⟨1, Nat.one_lt_two⟩, .input 2⟩
  outputs _ := .gate ⟨2, Nat.lt_succ_self 2⟩

private lemma mul3ConstCircuit_eval (K : ℝ) (x : Fin 3 → ℝ) :
    (mul3ConstCircuit K).eval x () = K * x 0 * x 1 * x 2 := by
  rw [ArithmeticCircuit.eval_def]
  change (mul3ConstCircuit K).wireVal x le_rfl (.gate ⟨2, Nat.lt_succ_self 2⟩) = _
  rw [ArithmeticCircuit.wireVal_gate, ArithmeticCircuit.gateVal_eq_wireVal]
  change (mul3ConstCircuit K).gateVal x ⟨1, Nat.one_lt_succ_succ 1⟩ * x 2 = _
  rw [ArithmeticCircuit.gateVal_eq_wireVal]
  change ((mul3ConstCircuit K).gateVal x ⟨0, Nat.zero_lt_succ 2⟩ * x 1) * x 2 = _
  rw [ArithmeticCircuit.gateVal_eq_wireVal]; rfl

private def boundaryCellCircuit (n m : ℕ) (r : Fin m) (idx : Fin (2 * m)) :
    ArithmeticCircuit ℝ ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit)) Unit :=
  let rr := r.val + 1
  if hlt : idx.val < rr then
    (mul3ConstCircuit (((n + rr).choose idx.val : ℕ) : ℝ)).mapInput fun k : Fin 3 ↦
      match k with
      | 0 => .inl (.inl ⟨min m idx.val, by omega⟩)
      | 1 => .inr (.inr ())
      | 2 => .inl (.inr ⟨min m (rr - idx.val), by omega⟩)
  else
    (mul3ConstCircuit
        (((n + rr).choose (n + 1 + (idx.val - rr)) : ℕ) : ℝ)).mapInput fun k : Fin 3 ↦
      match k with
      | 0 => .inr (.inl ())
      | 1 => .inl (.inl ⟨min m (idx.val - rr + 1), by omega⟩)
      | 2 => .inl (.inr ⟨min m (rr - (idx.val - rr + 1)), by omega⟩)

private lemma boundaryCellCircuit_size (n m : ℕ) (r : Fin m) (idx : Fin (2 * m)) :
    (boundaryCellCircuit n m r idx).size = 3 := by
  dsimp only [boundaryCellCircuit]; split_ifs <;> rfl

private def boundaryBernsteinCircuit (n m : ℕ) :
    ArithmeticCircuit ℝ ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit)) (Fin m × Fin (2 * m)) :=
  (ArithmeticCircuit.finPi m fun r : Fin m ↦
    ArithmeticCircuit.finPi (2 * m) fun idx : Fin (2 * m) ↦
      boundaryCellCircuit n m r idx).reindexOutput
    (fun (r, idx) ↦ (r, (idx, ())))

private lemma boundaryBernsteinCircuit_size (n m : ℕ) :
    (boundaryBernsteinCircuit n m).size = 6 * m ^ 2 := by
  dsimp only [boundaryBernsteinCircuit]
  rw [ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.finPi_size]
  simp only [ArithmeticCircuit.finPi_size, boundaryCellCircuit_size, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma boundaryBernsteinCircuit_eval (n m : ℕ) (c : ℝ)
    (r : Fin m) (idx : Fin (2 * m)) (hidx : idx.val < 2 * (r.val + 1)) :
    let env : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit) → ℝ := fun x ↦ match x with
      | .inl (.inl i) => c ^ i.val
      | .inl (.inr i) => (1 - c) ^ i.val
      | .inr (.inl ()) => c ^ n
      | .inr (.inr ()) => (1 - c) ^ n
    (boundaryBernsteinCircuit n m).eval env (r, idx) =
      if idx.val < r.val + 1 then bernsteinBasis (n + (r.val + 1)) idx.val c
      else bernsteinBasis (n + (r.val + 1)) (n + 1 + (idx.val - (r.val + 1))) c := by
  intro env; dsimp only [boundaryBernsteinCircuit]
  rw [ArithmeticCircuit.eval_reindexOutput, ArithmeticCircuit.eval_finPi,
    ArithmeticCircuit.eval_finPi]
  dsimp only [boundaryCellCircuit]; set rr := r.val + 1; have hrr : rr ≤ m := r.isLt
  by_cases hlt : idx.val < rr
  · rw [dite_eq_left hlt, ite_eq_left hlt, ArithmeticCircuit.eval_mapInput,
      mul3ConstCircuit_eval, bernsteinBasis_apply]
    have hmin1 : min m idx.val = idx.val := Nat.min_eq_right (by omega)
    have hmin2 : min m (rr - idx.val) = rr - idx.val := Nat.min_eq_right (by omega)
    have hpow : (1 - c) ^ (n + rr - idx.val) = (1 - c) ^ n * (1 - c) ^ (rr - idx.val) := by
      rw [← pow_add, show n + (rr - idx.val) = n + rr - idx.val by omega]
    dsimp only [env]; rw [hmin1, hmin2, hpow]; ring
  · rw [dite_eq_right hlt, ite_eq_right hlt, ArithmeticCircuit.eval_mapInput,
      mul3ConstCircuit_eval, bernsteinBasis_apply]
    have hmin1 : min m (idx.val - rr + 1) = idx.val - rr + 1 := Nat.min_eq_right (by omega)
    have hmin2 : min m (rr - (idx.val - rr + 1)) = rr - (idx.val - rr + 1) :=
      Nat.min_eq_right (by omega)
    have hpowc : c ^ (n + 1 + (idx.val - rr)) = c ^ n * c ^ (idx.val - rr + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow1c : (1 - c) ^ (n + rr - (n + 1 + (idx.val - rr))) =
        (1 - c) ^ (rr - (idx.val - rr + 1)) := by congr 1; omega
    dsimp only [env]; rw [hmin1, hmin2, hpowc, hpow1c]; ring

/-- End-to-end `O(d m^2)`-gate incremental degree-`+m` circuit computing `V_{n+1}, …, V_{n+m}`
from `(c, s)`, the degree-`n` prefix triple `(a_n, b_n, f_n)`, the higher-order convolution
outputs `γ^s_{n+1..n+m}`, and the control points `W_0, …, W_{n+m}`, computing all powers,
factorial rescaling multipliers, and `O(m^2)` boundary Bernstein weights internally without
precomputed weight oracles. -/
noncomputable def degreeMIncrementalCircuit (d n m : ℕ) :
    ArithmeticCircuit ℝ
      (((Unit ⊕ Unit) ⊕ Fin 3) ⊕ ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d)))
      (Fin m × Fin d) :=
  let stage1 :=
    ((degMPrecomputeCircuit n m).mapInput Sum.inl).prod
      ((ArithmeticCircuit.id ℝ
        ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d))).mapInput Sum.inr)
  let stage2B := (boundaryBernsteinCircuit n m).mapInput (fun x ↦ Sum.inl (.inl x))
  let stage2Gamma : ArithmeticCircuit ℝ
      ((((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit)) ⊕ Fin (m + 1)) ⊕
        ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d))) (Fin d × Fin m) :=
    gateLayer fun (j, r) ↦
      ⟨.mul, .input (.inl (.inr ⟨r.val + 1, by omega⟩)), .input (.inr (.inl (j, r)))⟩
  let stage2W := ArithmeticCircuit.wireMap ℝ
    ((((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit)) ⊕ Fin (m + 1)) ⊕
      ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d)))
    (Fin (n + m + 1) × Fin d) (fun p ↦ .inr (.inr (.inr p)))
  let stage2 := stage2B.prod (stage2Gamma.prod stage2W)
  let stage3 := (degreeMExtensionCircuit d m).mapInput
    (fun q : Fin m × (Fin d × (Unit ⊕ (Fin (2 * (m + 1)) × (Unit ⊕ Unit)))) ↦
      match q with
      | (r, (j, .inl ())) => .inr (.inl (j, r))
      | (r, (j, .inr (idx, .inl ()))) =>
          .inl (r, ⟨if idx.val < 2 * m then idx.val else 0,
            by have := r.isLt; split_ifs <;> omega⟩)
      | (r, (j, .inr (idx, .inr ()))) =>
          let i : ℕ :=
            if idx.val < r.val + 1 then idx.val
            else min (n + m) (n + 1 + (idx.val - (r.val + 1)))
          .inr (.inr (⟨i, by dsimp [i]; have := r.isLt; split_ifs <;> omega⟩, j)))
  stage3.comp (stage2.comp stage1)

/-- Explicit gate-count bound for `degreeMIncrementalCircuit d n m`:
`≤ 4 * d * m ^ 2 + d * m + 6 * m ^ 2 + 4 * m + 3`. -/
theorem degreeMIncrementalCircuit_size_le (d n m : ℕ) :
    (degreeMIncrementalCircuit d n m).size ≤
      4 * d * m ^ 2 + d * m + 6 * m ^ 2 + 4 * m + 3 := by
  dsimp only [degreeMIncrementalCircuit]
  simp only [ArithmeticCircuit.comp_size, ArithmeticCircuit.prod_size,
    ArithmeticCircuit.mapInput_size, ArithmeticCircuit.id_size, ArithmeticCircuit.wireMap_size,
    degMPrecomputeCircuit_size, boundaryBernsteinCircuit_size, gateLayer_size, Fintype.card_prod,
    Fintype.card_fin]
  have hm := degreeMExtensionCircuit_size_le d m; omega

/-- Simplified `O(d m^2)` gate-count bound for `degreeMIncrementalCircuit d n m` when `1 ≤ d`
and `1 ≤ m`. -/
theorem degreeMIncrementalCircuit_size_bound {d n m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (degreeMIncrementalCircuit d n m).size ≤ 18 * d * m ^ 2 := by
  have hdm : d * m ≤ d * m ^ 2 := by
    calc d * m = d * (m * 1) := by ring
      _ ≤ d * (m * m) := Nat.mul_le_mul_left d (Nat.mul_le_mul_left m hm)
      _ = d * m ^ 2 := by ring
  have hm2 : m ^ 2 ≤ d * m ^ 2 := by
    calc m ^ 2 = 1 * m ^ 2 := (one_mul _).symm
      _ ≤ d * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hd
  have hm1 : m ≤ d * m ^ 2 := le_trans (by nlinarith) hm2
  have h1le : 1 ≤ d * m ^ 2 := le_trans hm hm1
  have h3le : 3 ≤ 3 * (d * m ^ 2) := by simpa using Nat.mul_le_mul_left 3 h1le
  calc
    (degreeMIncrementalCircuit d n m).size
      ≤ 4 * d * m ^ 2 + d * m + 6 * m ^ 2 + 4 * m + 3 := degreeMIncrementalCircuit_size_le d n m
    _ ≤ 4 * d * m ^ 2 + d * m ^ 2 + 6 * (d * m ^ 2) + 4 * (d * m ^ 2) + 3 * (d * m ^ 2) := by
        gcongr
    _ = 18 * d * m ^ 2 := by ring

/-- Exact evaluation of `degreeMIncrementalCircuit d n m` recovering all `m` extended control
points `V_{n+1}, …, V_{n+m}` for `m ≤ n` and `s ≠ 0`. -/
theorem degreeMIncrementalCircuit_eval {d n m : ℕ} (hmn : m ≤ n) (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + m + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin m) (j : Fin d) :
    let wtrunc : Fin d → ℕ → ℝ := fun j' i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j' else 0
    (degreeMIncrementalCircuit d n m).eval
      (fun x ↦ match x with
        | .inl (.inl (.inl ())) => c
        | .inl (.inl (.inr ())) => s
        | .inl (.inr 0) => s ^ n * c ^ n / (n.factorial : ℝ)
        | .inl (.inr 1) => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
        | .inl (.inr 2) => (n.factorial : ℝ) / s ^ n
        | .inr (.inl (j', q)) => scaledGamma n s c (wtrunc j') (n + q.val + 1)
        | .inr (.inr (i, j')) => W i j')
      (r, j) =
      (leftSubdivisionControlPoints (n + m) c W ⟨n + (r.val + 1), by omega⟩) j := by
  intro wtrunc
  let env : (((Unit ⊕ Unit) ⊕ Fin 3) ⊕ ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d))) → ℝ :=
    fun x ↦ match x with
      | .inl (.inl (.inl ())) => c
      | .inl (.inl (.inr ())) => s
      | .inl (.inr 0) => s ^ n * c ^ n / (n.factorial : ℝ)
      | .inl (.inr 1) => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
      | .inl (.inr 2) => (n.factorial : ℝ) / s ^ n
      | .inr (.inl (j', q)) => scaledGamma n s c (wtrunc j') (n + q.val + 1)
      | .inr (.inr (i, j')) => W i j'
  let subEnv : (Unit ⊕ Unit) ⊕ Fin 3 → ℝ := fun x ↦ match x with
    | .inl (.inl ()) => c
    | .inl (.inr ()) => s
    | .inr 0 => s ^ n * c ^ n / (n.factorial : ℝ)
    | .inr 1 => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
    | .inr 2 => (n.factorial : ℝ) / s ^ n
  have hsub : (fun x : (Unit ⊕ Unit) ⊕ Fin 3 ↦ env (.inl x)) = subEnv := by
    ext x; rcases x with (u | u) | k <;> [cases u; cases u; fin_cases k] <;> rfl
  obtain ⟨hpC, hp1C, hpCn, hp1Cn, hpf⟩ := degMPrecomputeCircuit_eval n m c hs
  let wext : Fin d → ℕ → ℝ := fun j' i ↦ if hi : i < n + m + 1 then W ⟨i, hi⟩ j' else 0
  let stage1 :=
    ((degMPrecomputeCircuit n m).mapInput Sum.inl).prod
      ((ArithmeticCircuit.id ℝ
        ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d))).mapInput Sum.inr)
  let stage1Out := stage1.eval env
  have hs1_bern :
      (fun x : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit) ↦ stage1Out (.inl (.inl x))) =
      fun x ↦ match x with
        | .inl (.inl i) => c ^ i.val
        | .inl (.inr i) => (1 - c) ^ i.val
        | .inr (.inl ()) => c ^ n
        | .inr (.inr ()) => (1 - c) ^ n := by
    ext x; dsimp only [stage1Out, stage1]
    rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput,
      ArithmeticCircuit.eval_congr_env _ (fun y ↦ congrFun hsub y)]
    rcases x with (i | i) | (u | u)
    · exact hpC i
    · exact hp1C i
    · cases u; exact hpCn
    · cases u; exact hp1Cn
  have hs1_f : ∀ k : Fin (m + 1),
      stage1Out (.inl (.inr k)) = ((n + k.val).factorial : ℝ) / s ^ (n + k.val) := by
    intro k; dsimp only [stage1Out, stage1]
    rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput,
      ArithmeticCircuit.eval_congr_env _ (fun y ↦ congrFun hsub y)]
    exact hpf k
  have hs1_gamma : ∀ j' q,
      stage1Out (.inr (.inl (j', q))) = scaledGamma n s c (wtrunc j') (n + q.val + 1) :=
    fun _ _ ↦ rfl
  have hs1_W : ∀ i j', stage1Out (.inr (.inr (i, j'))) = W i j' := fun _ _ ↦ rfl
  dsimp only [degreeMIncrementalCircuit]
  rw [ArithmeticCircuit.eval_comp, ArithmeticCircuit.eval_mapInput,
    degreeMExtensionCircuit_eval_apply]
  have hdm := degreeMExtensionCircuit_eval hmn c hs W r j
  dsimp only at hdm; rw [degreeMExtensionCircuit_eval_apply] at hdm; rw [← hdm]
  let α2 := (((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit)) ⊕ Fin (m + 1)) ⊕
    ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d))
  let stage2B := (boundaryBernsteinCircuit n m).mapInput
    (fun x : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Unit ⊕ Unit) ↦ (Sum.inl (.inl x) : α2))
  let stage2Gamma : ArithmeticCircuit ℝ α2 (Fin d × Fin m) := gateLayer fun (j', r') ↦
    ⟨.mul, .input (.inl (.inr ⟨r'.val + 1, by omega⟩)), .input (.inr (.inl (j', r')))⟩
  let stage2W :=
    ArithmeticCircuit.wireMap ℝ α2 (Fin (n + m + 1) × Fin d) (fun p ↦ .inr (.inr (.inr p)))
  let stage2 := stage2B.prod (stage2Gamma.prod stage2W)
  have hev_l :
      (stage2.comp stage1).eval env (.inr (.inl (j, r))) =
        s⁻¹ ^ (n + (r.val + 1)) * ((n + (r.val + 1)).factorial : ℝ) *
          scaledGamma n s c (wtrunc j) (n + (r.val + 1)) := by
    rw [ArithmeticCircuit.eval_comp]; dsimp only [stage2, stage2Gamma]
    rw [ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_prod_inl, gateLayer_eval]
    change stage1Out (.inl (.inr ⟨r.val + 1, by omega⟩)) * stage1Out (.inr (.inl (j, r))) = _
    rw [hs1_f ⟨r.val + 1, by omega⟩, hs1_gamma, inv_pow, div_eq_inv_mul, mul_assoc]
    dsimp only; ring
  change (stage2.comp stage1).eval env (.inr (.inl (j, r))) + _ = _
  rw [hev_l]; congr 1; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hidx2 : idx.val < 2 * (r.val + 1) := idx.isLt
  have hlt2m : idx.val < 2 * m := by have := r.isLt; omega
  have hfin : (⟨if idx.val < 2 * m then idx.val else 0,
      by have := r.isLt; split_ifs; omega⟩ : Fin (2 * m)) = ⟨idx.val, hlt2m⟩ :=
    Fin.ext (ite_eq_left hlt2m)
  have hside1 :
      (stage2.comp stage1).eval env
          (.inl (r, ⟨if idx.val < 2 * m then idx.val else 0,
            by have := r.isLt; split_ifs; omega⟩)) =
        if idx.val < r.val + 1 then bernsteinBasis (n + (r.val + 1)) idx.val c
        else bernsteinBasis (n + (r.val + 1)) (n + 1 + (idx.val - (r.val + 1))) c := by
    rw [ArithmeticCircuit.eval_comp]; dsimp only [stage2, stage2B]
    rw [ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_mapInput,
      ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun hs1_bern x),
      hfin, boundaryBernsteinCircuit_eval n m c r ⟨idx.val, hlt2m⟩ hidx2]
  have hside2 :
      (stage2.comp stage1).eval env
          (.inr (.inr (⟨if idx.val < r.val + 1 then idx.val
            else min (n + m) (n + 1 + (idx.val - (r.val + 1))),
            by have := r.isLt; split_ifs <;> omega⟩, j))) =
        if idx.val < r.val + 1 then wext j idx.val
        else wext j (n + 1 + (idx.val - (r.val + 1))) := by
    rw [ArithmeticCircuit.eval_comp]; dsimp only [stage2, stage2W]
    rw [ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_prod_inr,
      ArithmeticCircuit.eval_wireMap]
    change stage1Out (.inr (.inr _)) = _; rw [hs1_W]
    by_cases hlt : idx.val < r.val + 1
    · have hlt_nm : idx.val < n + m + 1 := by have := r.isLt; omega
      simp only [hlt, ↓reduceIte, wext, dite_eq_left hlt_nm]
    · have hle_nm : n + 1 + (idx.val - (r.val + 1)) ≤ n + m := by have := r.isLt; omega
      have hmin : min (n + m) (n + 1 + (idx.val - (r.val + 1))) =
          n + 1 + (idx.val - (r.val + 1)) := Nat.min_eq_right hle_nm
      have hlt_nm : n + 1 + (idx.val - (r.val + 1)) < n + m + 1 := by omega
      simp only [hlt, ↓reduceIte, hmin, wext, dite_eq_left hlt_nm]
  change (stage2.comp stage1).eval env _ * (stage2.comp stage1).eval env _ = _
  rw [hside1, hside2]

/-- Combined `O(d (n log n + m^2))` straight-line real arithmetic circuit taking only `(c, s)` and
the full control-point sequence `W : Fin (n + m + 1) → EuclideanSpace ℝ (Fin d)`, computing
`V_0, …, V_n` and `(a_n, b_n, f_n, γ^s_{n+1..n+m})` via a single shared-FFT pass and then
computing `V_{n+1}, …, V_{n+m}` via `degreeMIncrementalCircuit d n m`. -/
noncomputable def fastSubdivisionWithDegreeExtensionCircuit (d n m : ℕ) (hmn : m ≤ n) :
    ArithmeticCircuit ℝ ((Unit ⊕ Unit) ⊕ (Fin (n + m + 1) × Fin d)) (Fin (n + m + 1) × Fin d) :=
  let batchIn : ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + m + 1) × Fin d)) ((Unit ⊕ Unit) ⊕ (Fin d × Fin (n + 1))) :=
    ArithmeticCircuit.wireMap ℝ _ _ fun x ↦ match x with
      | .inl u => .inr (.inl u)
      | .inr (j, i) => .inr (.inr (⟨i.val, by omega⟩, j))
  let batchOut := ((batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).toReal).comp batchIn
  let stage1 := (ArithmeticCircuit.id ℝ
    ((Unit ⊕ Unit) ⊕ (Fin (n + m + 1) × Fin d))).prod batchOut
  let lowOut := ArithmeticCircuit.wireMap ℝ
    (((Unit ⊕ Unit) ⊕ (Fin (n + m + 1) × Fin d)) ⊕
      ((Fin d × (Fin (n + 1) ⊕ Fin m)) ⊕ Fin 3))
    (Fin (n + 1) × Fin d) (fun (k, j) ↦ .inr (.inr (.inl (j, .inl k))))
  let highOut := (degreeMIncrementalCircuit d n m).mapInput
    (fun x : ((Unit ⊕ Unit) ⊕ Fin 3) ⊕ ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d)) ↦
      match x with
      | .inl (.inl u) => .inl (.inl u)
      | .inl (.inr q) => .inr (.inr q)
      | .inr (.inl (j, q)) => .inr (.inl (j, .inr q))
      | .inr (.inr p) => .inl (.inr p))
  (lowOut.prod highOut).comp stage1 |>.reindexOutput fun (k, j) ↦
    if hk : k.val < n + 1 then .inl (⟨k.val, hk⟩, j)
    else .inr (⟨k.val - (n + 1), by omega⟩, j)

/-- Exact gate count of `fastSubdivisionWithDegreeExtensionCircuit d n m hmn`. -/
theorem fastSubdivisionWithDegreeExtensionCircuit_size (d n m : ℕ) (hmn : m ≤ n) :
    (fastSubdivisionWithDegreeExtensionCircuit d n m hmn).size =
      11 * (batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).size +
        (degreeMIncrementalCircuit d n m).size := by
  dsimp only [fastSubdivisionWithDegreeExtensionCircuit]
  rw [ArithmeticCircuit.reindexOutput_size, ArithmeticCircuit.comp_size,
    ArithmeticCircuit.prod_size, ArithmeticCircuit.prod_size, ArithmeticCircuit.id_size,
    ArithmeticCircuit.comp_size, ArithmeticCircuit.wireMap_size, ArithmeticCircuit.toReal_size,
    ArithmeticCircuit.wireMap_size, ArithmeticCircuit.mapInput_size]
  omega

/-- Exact evaluation of `fastSubdivisionWithDegreeExtensionCircuit d n m hmn` recovering all
`n + m + 1` left subdivision control points `V_0, …, V_{n+m}` for `m ≤ n` and `s ≠ 0` from
`(c, s)` and `W` alone. -/
theorem fastSubdivisionWithDegreeExtensionCircuit_eval {d n m : ℕ} (hmn : m ≤ n) (c : ℝ)
    {s : ℝ} (hs : s ≠ 0) (W : Fin (n + m + 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin (n + m + 1)) (j : Fin d) :
    (fastSubdivisionWithDegreeExtensionCircuit d n m hmn).eval
        (fastSubdivisionScaledEnv c s W) (k, j) =
      (leftSubdivisionControlPoints (n + m) c W k) j := by
  let env := fastSubdivisionScaledEnv c s W
  let wtrunc : Fin d → ℕ → ℝ := fun j' i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j' else 0
  let cenv : (Unit ⊕ Unit) ⊕ (Fin d × Fin (n + 1)) → ℂ :=
    Sum.elim (Sum.elim (fun _ ↦ (c : ℂ)) (fun _ ↦ (s : ℂ)))
      (fun p ↦ (wtrunc p.1 p.2.val : ℂ))
  have hbatch_env :
      (fun x : (Unit ⊕ Unit) ⊕ (Fin d × Fin (n + 1)) ↦
        (((ArithmeticCircuit.wireMap ℝ ((Unit ⊕ Unit) ⊕ (Fin (n + m + 1) × Fin d))
            ((Unit ⊕ Unit) ⊕ (Fin d × Fin (n + 1)))
            (fun x ↦ match x with
              | .inl u => .inr (.inl u)
              | .inr (j', i) => .inr (.inr (⟨i.val, by omega⟩, j')))).eval env x : ℝ) : ℂ)) =
        cenv := by
    ext x; rcases x with (u | u) | ⟨j', i⟩
    · cases u; rfl
    · cases u; rfl
    · simp only [ArithmeticCircuit.eval_wireMap, Sum.elim_inr, env,
        fastSubdivisionScaledEnv_inr, cenv, wtrunc, dite_eq_left i.isLt]
  have hbeval := batchSubdivisionWithGammaAndPrefixComplexCircuit_eval (K := d) hmn c hs wtrunc
  let batchOut := ((batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).toReal).comp
    (ArithmeticCircuit.wireMap ℝ ((Unit ⊕ Unit) ⊕ (Fin (n + m + 1) × Fin d))
      ((Unit ⊕ Unit) ⊕ (Fin d × Fin (n + 1)))
      (fun x ↦ match x with
        | .inl u => .inr (.inl u)
        | .inr (j', i) => .inr (.inr (⟨i.val, by omega⟩, j'))))
  have hbo : ∀ (out : (Fin d × (Fin (n + 1) ⊕ Fin m)) ⊕ Fin 3) (y : ℝ),
      (batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).eval cenv out = (y : ℂ) →
      batchOut.eval env out = y := by
    intro out y hy; dsimp only [batchOut]; rw [ArithmeticCircuit.eval_comp]
    refine ArithmeticCircuit.eval_toReal_of_eq_ofReal _ _ _ ?_
    rw [ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun hbatch_env x)]; exact hy
  dsimp only [fastSubdivisionWithDegreeExtensionCircuit]
  rw [ArithmeticCircuit.eval_reindexOutput, ArithmeticCircuit.eval_comp]
  by_cases hk : k.val < n + 1
  · rw [dite_eq_left hk, ArithmeticCircuit.eval_prod_inl, ArithmeticCircuit.eval_wireMap,
      Sum.elim_inr, ArithmeticCircuit.eval_prod_inr,
      hbo _ _ (hbeval.1 j ⟨k.val, hk⟩), leftSubdivisionControlPoints_coord_eq]
    refine scalarLeftControlPoint_eq_of_eqOn k.val c fun i hik ↦ ?_
    have hi1 : i < n + 1 := Nat.lt_of_le_of_lt hik hk
    simp only [wtrunc, hi1, ↓reduceDIte]
    have hi2 : i < n + m + 1 := by omega
    simp [hi2]
  · rw [dite_eq_right hk, ArithmeticCircuit.eval_prod_inr, ArithmeticCircuit.eval_mapInput]
    let r : Fin m := ⟨k.val - (n + 1), by omega⟩
    have hrk : (⟨n + (r.val + 1), by omega⟩ : Fin (n + m + 1)) = k :=
      Fin.ext (by dsimp [r]; omega)
    have hdeg_env :
        (fun x : ((Unit ⊕ Unit) ⊕ Fin 3) ⊕ ((Fin d × Fin m) ⊕ (Fin (n + m + 1) × Fin d)) ↦
          ((ArithmeticCircuit.id ℝ
              ((Unit ⊕ Unit) ⊕ (Fin (n + m + 1) × Fin d))).prod batchOut).eval env
            (match x with
              | .inl (.inl u) => .inl (.inl u)
              | .inl (.inr q) => .inr (.inr q)
              | .inr (.inl (j', q)) => .inr (.inl (j', .inr q))
              | .inr (.inr p) => .inl (.inr p))) =
        fun x ↦ match x with
          | .inl (.inl (.inl ())) => c
          | .inl (.inl (.inr ())) => s
          | .inl (.inr 0) => s ^ n * c ^ n / (n.factorial : ℝ)
          | .inl (.inr 1) => s ^ n * (1 - c) ^ n / (n.factorial : ℝ)
          | .inl (.inr 2) => (n.factorial : ℝ) / s ^ n
          | .inr (.inl (j', q)) => scaledGamma n s c (wtrunc j') (n + q.val + 1)
          | .inr (.inr (i, j')) => W i j' := by
      ext x; rcases x with ((u | u) | q) | (⟨j', q⟩ | ⟨i, j'⟩)
      · cases u; rfl
      · cases u; rfl
      · fin_cases q
        · rw [ArithmeticCircuit.eval_prod_inr]
          exact hbo _ _ (by simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
            ← Complex.ofReal_natCast] using hbeval.2.2.1)
        · rw [ArithmeticCircuit.eval_prod_inr]
          exact hbo _ _ (by simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_natCast] using
            hbeval.2.2.2.1)
        · rw [ArithmeticCircuit.eval_prod_inr]
          exact hbo _ _ (by simpa [← Complex.ofReal_pow, ← Complex.ofReal_div,
            ← Complex.ofReal_natCast] using hbeval.2.2.2.2)
      · rw [ArithmeticCircuit.eval_prod_inr]; exact hbo _ _ (hbeval.2.1 j' q)
      · rfl
    rw [ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun hdeg_env x)]
    change (degreeMIncrementalCircuit d n m).eval _ (r, j) = _
    rw [degreeMIncrementalCircuit_eval hmn c hs W r j, hrk]

/-- Explicit `O(d (n log n + m^2))` total gate-complexity bound for
`fastSubdivisionWithDegreeExtensionCircuit d n m hmn` valid for all `1 ≤ d`, `2 ≤ n`, and
`1 ≤ m ≤ n`. -/
theorem fastSubdivisionWithDegreeExtensionCircuit_size_bound :
    ∃ C > 0, ∀ d n m : ℕ, 1 ≤ d → 2 ≤ n → 1 ≤ m → (hmn : m ≤ n) →
      ((fastSubdivisionWithDegreeExtensionCircuit d n m hmn).size : ℝ) ≤
        C * (d : ℝ) * ((n : ℝ) * Real.log (n : ℝ) + (m : ℝ) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨10032 / Real.log 2 + 18, by positivity, fun d n m hd hn hm hmn ↦ ?_⟩
  set k := fftPolyMulOrder n
  have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
  have hk_lt : 2 * n + 1 < 2 ^ k := lt_two_pow_fftPolyMulOrder n
  have hpref_le : 3 + 6 * n ≤ 6 * 2 ^ k := by omega
  have hfft_le : (fftRadix2 k (stdRootOfUnity (2 ^ k))).size ≤ 3 * k * 2 ^ k :=
    fftRadix2_size_le k _
  have hconv_le : (cyclicConvWithHatCircuit k).size ≤ (6 * k + 2) * 2 ^ k :=
    cyclicConvWithHatCircuit_size k
  have hchan_le : 2 * (n + 1) + (cyclicConvWithHatCircuit k).size ≤ 10 * k * 2 ^ k := by
    calc 2 * (n + 1) + (cyclicConvWithHatCircuit k).size
        ≤ 2 * 2 ^ k + (6 * k + 2) * 2 ^ k := by gcongr; omega
      _ = (6 * k + 4) * 2 ^ k := by ring
      _ ≤ (6 * k + 4 * k) * 2 ^ k := by gcongr; omega
      _ = 10 * k * 2 ^ k := by ring
  have h9 : 9 * k * 2 ^ k ≤ d * (9 * k * 2 ^ k) :=
    calc 9 * k * 2 ^ k = 1 * (9 * k * 2 ^ k) := (one_mul _).symm
      _ ≤ d * (9 * k * 2 ^ k) := Nat.mul_le_mul_right _ hd
  have hcomplex :
      (batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).size ≤ 19 * d * k * 2 ^ k := by
    rw [batchSubdivisionWithGammaAndPrefixComplexCircuit_size]
    calc (3 + 6 * n) + (fftRadix2 k (stdRootOfUnity (2 ^ k))).size +
          d * (2 * (n + 1) + (cyclicConvWithHatCircuit k).size)
        ≤ 6 * 2 ^ k + 3 * k * 2 ^ k + d * (10 * k * 2 ^ k) := by gcongr
      _ ≤ 6 * (k * 2 ^ k) + 3 * k * 2 ^ k + d * (10 * k * 2 ^ k) := by
        gcongr; exact Nat.le_mul_of_pos_left _ hk1
      _ = 9 * k * 2 ^ k + d * (10 * k * 2 ^ k) := by ring
      _ ≤ d * (9 * k * 2 ^ k) + d * (10 * k * 2 ^ k) := Nat.add_le_add_right h9 _
      _ = 19 * d * k * 2 ^ k := by ring
  have hbatch :
      11 * (batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).size ≤
        209 * d * k * 2 ^ k := by
    calc 11 * (batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).size
        ≤ 11 * (19 * d * k * 2 ^ k) := Nat.mul_le_mul_left 11 hcomplex
      _ = 209 * d * k * 2 ^ k := by ring
  have h2pow_real : (2 : ℝ) ^ k ≤ 4 * ((n : ℝ) + 2) := by
    exact_mod_cast le_of_lt (lt_of_lt_of_le (two_pow_fftPolyMulOrder_lt n) (by omega))
  have hk_real : (k : ℝ) ≤ (3 / Real.log 2) * Real.log ((n : ℝ) + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log (4 * ((n : ℝ) + 2)) :=
      Real.log_le_log (by positivity) h2pow_real
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 from by norm_num, Real.log_pow]; norm_num
    have hlog_le : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlin : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by linarith
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h1; simpa using h1
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogn2_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hk2_real : (k : ℝ) * (2 : ℝ) ^ k ≤ (48 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) := by
    calc (k : ℝ) * (2 : ℝ) ^ k
        ≤ ((3 / Real.log 2) * Real.log ((n : ℝ) + 2)) * (4 * ((n : ℝ) + 2)) := by gcongr
      _ = (12 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring
      _ ≤ (12 / Real.log 2) * (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) := by gcongr
      _ = (48 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) := by ring
  have hbatch_real :
      ((11 * (batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).size : ℕ) : ℝ) ≤
        (10032 / Real.log 2) * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    have hcast :
        ((11 * (batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).size : ℕ) : ℝ) ≤
          209 * (d : ℝ) * ((k : ℝ) * (2 : ℝ) ^ k) := by
      exact_mod_cast (by simpa [mul_assoc] using hbatch)
    calc ((11 * (batchSubdivisionWithGammaAndPrefixComplexCircuit d n m hmn).size : ℕ) : ℝ)
        ≤ 209 * (d : ℝ) * ((k : ℝ) * (2 : ℝ) ^ k) := hcast
      _ ≤ 209 * (d : ℝ) * ((48 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ)) := by gcongr
      _ = (10032 / Real.log 2) * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by ring
  have hinc_real : ((degreeMIncrementalCircuit d n m).size : ℝ) ≤ 18 * (d : ℝ) * (m : ℝ) ^ 2 := by
    exact_mod_cast degreeMIncrementalCircuit_size_bound hd hm
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hrem :
      0 ≤ 18 * ((d : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) +
        (10032 / Real.log 2) * ((d : ℝ) * (m : ℝ) ^ 2) :=
    add_nonneg
      (mul_nonneg (by positivity)
        (mul_nonneg hd_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogn_nonneg)))
      (mul_nonneg (by positivity) (mul_nonneg hd_nonneg (sq_nonneg _)))
  rw [fastSubdivisionWithDegreeExtensionCircuit_size, Nat.cast_add]
  linarith [hbatch_real, hinc_real, hrem]

end Papers.arxiv_2509_15691
