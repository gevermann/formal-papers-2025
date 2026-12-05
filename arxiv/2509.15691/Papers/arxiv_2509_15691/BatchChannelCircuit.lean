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

public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import PaperLib.NumericalAnalysis.FastFourier.Radix2FFT
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Channel Scaled FFT Subdivision Circuit

Formalization under standard Lean axioms of the shared-FFT multi-channel scaled Bernstein
subdivision arithmetic circuit and logarithmic gate-complexity helpers for
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), factored out for
reuse across endpoint derivatives (Section 5.1), rational Bézier curves (Section 5.2), and
rectangular polynomial and rational Bézier surfaces (Section 5.3).

## Main declarations

- `Papers.arxiv_2509_15691.gateLayer`, `Papers.arxiv_2509_15691.gateLayer_size`,
  `Papers.arxiv_2509_15691.wireVal_zero`, `Papers.arxiv_2509_15691.gateLayer_eval`:
  single-layer parallel gate combinator and zero-depth wire evaluation.
- `Papers.arxiv_2509_15691.batchScaledChannelCircuit`,
  `Papers.arxiv_2509_15691.batchScaledChannelCircuit_eval`,
  `Papers.arxiv_2509_15691.batchScaledChannelCircuit_size_bound_all`:
  `K`-channel scaled FFT circuit computing $\sum_{i=0}^k B_i^k(c)\, w_{\ell, i}$ across all
  `ℓ : Fin K` and `k : Fin (n + 1)` using a single shared radix-2 FFT in `O(K n log n)` gates.
- `Papers.arxiv_2509_15691.linear_le_mul_log`,
  `Papers.arxiv_2509_15691.log_bound_two_le`,
  `Papers.arxiv_2509_15691.isBigO_dnlogn_of_bound`,
  `Papers.arxiv_2509_15691.isBigO_dmnlogn_of_bound`:
  elementary `n log n` gate-complexity bounds and `Asymptotics.IsBigO` conversion helpers.

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Algorithm 4.1 (`FastSubdivisionBC-L`), Remark 3.3, Remark 5.1, and Sections 5.1–5.3:
  `gateLayer`, `batchScaledChannelCircuit`, `batchScaledChannelCircuit_eval`, and
  `batchScaledChannelCircuit_size_bound_all`.
-/

public section

namespace Papers.arxiv_2509_15691

/-! ### Parallel Gate Layer -/

/-- Single-layer straight-line arithmetic circuit applying `gateOf b` in parallel for each
`b : β`. -/
@[expose]
noncomputable def gateLayer {α β : Type*} [Fintype β]
    (gateOf : β → NumericalAnalysis.ArithmeticGate ℝ α 0) :
    NumericalAnalysis.ArithmeticCircuit ℝ α β :=
  let e := Fintype.equivFin β
  { size := Fintype.card β
    gates k := (gateOf (e.symm k)).castLE (Nat.zero_le k.val)
    outputs b := .gate (e b) }

/-- Gate count of `gateLayer gateOf` equals `Fintype.card β`. -/
theorem gateLayer_size {α β : Type*} [Fintype β]
    (gateOf : β → NumericalAnalysis.ArithmeticGate ℝ α 0) :
    (gateLayer gateOf).size = Fintype.card β :=
  rfl

/-- Evaluating a zero-depth wire inside any circuit `C` reduces to `ArithmeticWire.evalVal`. -/
theorem wireVal_zero {K α β : Type*} [Field K]
    (C : NumericalAnalysis.ArithmeticCircuit K α β) (env : α → K)
    (h0 : 0 ≤ C.size) (w : NumericalAnalysis.ArithmeticWire K α 0) :
    C.wireVal env h0 w = w.evalVal env Fin.elim0 := by
  cases w with
  | const c => rfl
  | input x => rfl
  | gate j => exact Fin.elim0 j

/-- Exact evaluation of `gateLayer gateOf` at output index `b : β`. -/
theorem gateLayer_eval {α β : Type*} [Fintype β]
    (gateOf : β → NumericalAnalysis.ArithmeticGate ℝ α 0)
    (env : α → ℝ) (b : β) :
    (gateLayer gateOf).eval env b =
      (gateOf b).op.eval
        ((gateOf b).lhs.evalVal env Fin.elim0)
        ((gateOf b).rhs.evalVal env Fin.elim0) := by
  dsimp only [gateLayer]
  rw [NumericalAnalysis.ArithmeticCircuit.eval_def,
    NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
    NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
  simp only [NumericalAnalysis.ArithmeticGate.castLE_op,
    NumericalAnalysis.ArithmeticGate.castLE_lhs,
    NumericalAnalysis.ArithmeticGate.castLE_rhs,
    NumericalAnalysis.ArithmeticCircuit.wireVal_castLE,
    Fin.eta, Equiv.symm_apply_apply, wireVal_zero]

/-! ### Scaled Prefix Recurrence Circuit -/

private def stepRecurrenceCircuit {α : Type*} (n : ℕ)
    (numWire denWire : Fin n → NumericalAnalysis.ArithmeticWire ℝ α 0) :
    NumericalAnalysis.ArithmeticCircuit ℝ α (Fin (n + 1)) where
  size := 2 * n
  gates g :=
    let i : ℕ := g.val / 2
    if hr : g.val % 2 = 0 then
      have hi : i < n := Nat.div_lt_of_lt_mul (by omega)
      ⟨.mul,
        if h0 : i = 0 then .const 1 else .gate ⟨2 * (i - 1) + 1, by omega⟩,
        (numWire ⟨i, hi⟩).castLE (Nat.zero_le g.val)⟩
    else
      have hi : i < n := Nat.div_lt_of_lt_mul (by omega)
      ⟨.div, .gate ⟨2 * i, by omega⟩, (denWire ⟨i, hi⟩).castLE (Nat.zero_le g.val)⟩
  outputs i :=
    if h0 : i.val = 0 then .const 1 else .gate ⟨2 * (i.val - 1) + 1, by omega⟩

private theorem stepRecurrenceCircuit_size {α : Type*} (n : ℕ)
    (numWire denWire : Fin n → NumericalAnalysis.ArithmeticWire ℝ α 0) :
    (stepRecurrenceCircuit n numWire denWire).size = 2 * n :=
  rfl

private theorem stepRecurrenceCircuit_gate_even {α : Type*} (n : ℕ)
    (numWire denWire : Fin n → NumericalAnalysis.ArithmeticWire ℝ α 0)
    (env : α → ℝ) (m : ℕ) (hm : m < n) :
    (stepRecurrenceCircuit n numWire denWire).gateVal env
        ⟨2 * m, Nat.mul_lt_mul_of_pos_left hm (by decide)⟩ =
      (if m = 0 then (1 : ℝ) else
        (stepRecurrenceCircuit n numWire denWire).gateVal env
          ⟨2 * (m - 1) + 1, Nat.lt_of_lt_of_eq (by omega : 2 * (m - 1) + 1 < 2 * n) rfl⟩) *
        (numWire ⟨m, hm⟩).evalVal env Fin.elim0 := by
  dsimp only [stepRecurrenceCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
  dsimp only
  rw [dite_eq_left (by omega : (2 * m) % 2 = 0)]
  simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
    NumericalAnalysis.ArithmeticCircuit.wireVal_castLE, wireVal_zero]
  have hdiv : (⟨(2 * m) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = ⟨m, hm⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hdiv]
  congr 1
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [dite_eq_left (by omega : (2 * 0) / 2 = 0),
      NumericalAnalysis.ArithmeticCircuit.wireVal_const, ite_eq_left rfl]
  · rw [dite_eq_right (by omega : (2 * m) / 2 ≠ 0),
      NumericalAnalysis.ArithmeticCircuit.wireVal_gate, ite_eq_right hm0]
    exact congrArg _ (Fin.ext (by dsimp only; omega))

private theorem stepRecurrenceCircuit_gate_odd {α : Type*} (n : ℕ)
    (numWire denWire : Fin n → NumericalAnalysis.ArithmeticWire ℝ α 0)
    (env : α → ℝ) (m : ℕ) (hm : m < n) :
    (stepRecurrenceCircuit n numWire denWire).gateVal env
        ⟨2 * m + 1, Nat.lt_of_lt_of_eq (by omega : 2 * m + 1 < 2 * n) rfl⟩ =
      (stepRecurrenceCircuit n numWire denWire).gateVal env
          ⟨2 * m, Nat.mul_lt_mul_of_pos_left hm (by decide)⟩ /
        (denWire ⟨m, hm⟩).evalVal env Fin.elim0 := by
  dsimp only [stepRecurrenceCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
  dsimp only
  rw [dite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0)]
  simp only [NumericalAnalysis.ArithmeticOp.eval_div,
    NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
    NumericalAnalysis.ArithmeticCircuit.wireVal_castLE, wireVal_zero]
  have hidx1 : (⟨2 * ((2 * m + 1) / 2), by omega⟩ : Fin (2 * n)) = ⟨2 * m, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hidx2 : (⟨(2 * m + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = ⟨m, hm⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hidx1, hidx2]

private theorem stepRecurrenceCircuit_eval {α : Type*} (n : ℕ)
    (numWire denWire : Fin n → NumericalAnalysis.ArithmeticWire ℝ α 0)
    (env : α → ℝ) (u : ℕ → ℝ) (hu0 : u 0 = 1)
    (hustep : ∀ (m : ℕ) (hm : m < n),
      u (m + 1) = (u m * (numWire ⟨m, hm⟩).evalVal env Fin.elim0) /
        (denWire ⟨m, hm⟩).evalVal env Fin.elim0)
    (i : Fin (n + 1)) :
    (stepRecurrenceCircuit n numWire denWire).eval env i = u i.val := by
  have hall : ∀ (m : ℕ) (hm : m < n + 1),
      (stepRecurrenceCircuit n numWire denWire).eval env ⟨m, hm⟩ = u m := by
    intro m
    induction m with
    | zero =>
      intro hm
      dsimp only [stepRecurrenceCircuit]
      rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
      dsimp only
      rw [dite_eq_left rfl, NumericalAnalysis.ArithmeticCircuit.wireVal_const, hu0]
    | succ m ih =>
      intro hm
      have hmn : m < n := Nat.succ_lt_succ_iff.mp hm
      have hlt2m1 : 2 * m + 1 < 2 * n := by omega
      have hgate_odd :
          (stepRecurrenceCircuit n numWire denWire).gateVal env ⟨2 * m + 1, hlt2m1⟩ =
            u (m + 1) := by
        rw [stepRecurrenceCircuit_gate_odd n numWire denWire env m hmn,
          stepRecurrenceCircuit_gate_even n numWire denWire env m hmn]
        have hprev :
            (if m = 0 then (1 : ℝ) else
              (stepRecurrenceCircuit n numWire denWire).gateVal env
                ⟨2 * (m - 1) + 1,
                  Nat.lt_of_lt_of_eq (by omega : 2 * (m - 1) + 1 < 2 * n) rfl⟩) = u m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · rw [ite_eq_left rfl, hu0]
          · rw [ite_eq_right hm0]
            have hih := ih (Nat.lt_succ_of_lt hmn)
            dsimp only [stepRecurrenceCircuit] at hih
            rw [NumericalAnalysis.ArithmeticCircuit.eval_def] at hih
            dsimp only at hih
            rw [dite_eq_right hm0, NumericalAnalysis.ArithmeticCircuit.wireVal_gate] at hih
            exact hih
        rw [hprev]
        exact (hustep m hmn).symm
      dsimp only [stepRecurrenceCircuit]
      rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
      dsimp only
      rw [dite_eq_right (Nat.succ_ne_zero m), NumericalAnalysis.ArithmeticCircuit.wireVal_gate]
      exact (congrArg _ (Fin.ext (by dsimp only; omega))).trans hgate_odd
  exact hall i.val i.isLt

private def mulPairGate : NumericalAnalysis.ArithmeticCircuit ℝ (Unit ⊕ Unit) Unit where
  size := 1
  gates _ := ⟨.mul, .input (.inr ()), .input (.inl ())⟩
  outputs _ := .gate ⟨0, Nat.zero_lt_succ 0⟩

private theorem mulPairGate_eval (c s : ℝ) :
    mulPairGate.eval (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) () = s * c := by
  rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
  change mulPairGate.wireVal (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) le_rfl
    (.gate ⟨0, Nat.zero_lt_succ 0⟩) = _
  rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
    NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
  rfl

private def mulOneSubPairGate : NumericalAnalysis.ArithmeticCircuit ℝ (Unit ⊕ Unit) Unit where
  size := 2
  gates k :=
    if h0 : k.val = 0 then ⟨.sub, .const 1, .input (.inl ())⟩
    else ⟨.mul, .input (.inr ()), .gate ⟨0, by omega⟩⟩
  outputs _ := .gate ⟨1, Nat.lt_succ_self 1⟩

private theorem mulOneSubPairGate_eval (c s : ℝ) :
    mulOneSubPairGate.eval (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) () = s * (1 - c) := by
  rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
  change mulOneSubPairGate.wireVal (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) le_rfl
    (.gate ⟨1, Nat.lt_succ_self 1⟩) = _
  rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
    NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
  change s * mulOneSubPairGate.gateVal (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) ⟨0, by decide⟩ = _
  rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
  rfl

private def scaledPrefixCircuit (n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ (Unit ⊕ Unit)
      (Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (n + 1))) :=
  let mulSeq : NumericalAnalysis.ArithmeticCircuit ℝ Unit (Fin (n + 1)) :=
    stepRecurrenceCircuit n (fun _ ↦ .input ()) (fun i ↦ .const ((i.val + 1 : ℕ) : ℝ))
  let circF := (stepRecurrenceCircuit n
    (fun k ↦ .const ((k.val + 1 : ℕ) : ℝ))
    (fun _ ↦ .input ())).mapInput (fun _ : Unit ↦ Sum.inr ())
  (mulSeq.comp mulPairGate).prod ((mulSeq.comp mulOneSubPairGate).prod circF)

private theorem scaledPrefixCircuit_size (n : ℕ) :
    (scaledPrefixCircuit n).size = 6 * n + 3 := by
  rw [scaledPrefixCircuit, NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.prod_size, NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.mapInput_size, stepRecurrenceCircuit_size,
    stepRecurrenceCircuit_size]
  change 1 + 2 * n + (2 + 2 * n + 2 * n) = 6 * n + 3
  ring

private theorem mulSeq_eval (n : ℕ) (x : ℝ) (i : Fin (n + 1)) :
    (stepRecurrenceCircuit n (fun _ ↦ .input ())
      (fun m ↦ .const ((m.val + 1 : ℕ) : ℝ))).eval (fun _ ↦ x) i =
      x ^ i.val / (i.val.factorial : ℝ) := by
  refine stepRecurrenceCircuit_eval n _ _ (fun _ ↦ x) (fun m ↦ x ^ m / (m.factorial : ℝ))
    (by simp) (fun m _ ↦ ?_) i
  simp only [NumericalAnalysis.ArithmeticWire.evalVal_input,
    NumericalAnalysis.ArithmeticWire.evalVal_const, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm1]

private theorem scaledPrefixCircuit_eval_a (n : ℕ) (c s : ℝ) (i : Fin (n + 1)) :
    (scaledPrefixCircuit n).eval (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) (.inl i) =
      (s * c) ^ i.val / (i.val.factorial : ℝ) := by
  rw [scaledPrefixCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
    NumericalAnalysis.ArithmeticCircuit.eval_comp,
    NumericalAnalysis.ArithmeticCircuit.eval_congr_env _
      (fun u ↦ congrFun (funext fun _ ↦ mulPairGate_eval c s) u)]
  exact mulSeq_eval n (s * c) i

private theorem scaledPrefixCircuit_eval_b (n : ℕ) (c s : ℝ) (j : Fin (n + 1)) :
    (scaledPrefixCircuit n).eval (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) (.inr (.inl j)) =
      (s * (1 - c)) ^ j.val / (j.val.factorial : ℝ) := by
  rw [scaledPrefixCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
    NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
    NumericalAnalysis.ArithmeticCircuit.eval_comp,
    NumericalAnalysis.ArithmeticCircuit.eval_congr_env _
      (fun u ↦ congrFun (funext fun _ ↦ mulOneSubPairGate_eval c s) u)]
  exact mulSeq_eval n (s * (1 - c)) j

private theorem scaledPrefixCircuit_eval_f (n : ℕ) (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (k : Fin (n + 1)) :
    (scaledPrefixCircuit n).eval (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) (.inr (.inr k)) =
      (k.val.factorial : ℝ) / s ^ k.val := by
  rw [scaledPrefixCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
    NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
    NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
  refine stepRecurrenceCircuit_eval n _ _ (fun _ ↦ s)
    (fun m ↦ (m.factorial : ℝ) / s ^ m) (by simp) (fun m _ ↦ ?_) k
  simp only [NumericalAnalysis.ArithmeticWire.evalVal_const,
    NumericalAnalysis.ArithmeticWire.evalVal_input, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hs]

/-! ### Shared-FFT Multi-Channel Convolution Circuit -/

private theorem zeroPad_cyclicConv_eq_sum (n N : ℕ) (h2nN : 2 * n + 1 < N)
    (a b : Fin (n + 1) → ℂ) (r : Fin (n + 1)) :
    (∑ u : Fin N,
      (if hu : u.val < n + 1 then a ⟨u.val, hu⟩ else 0) *
      (if hv : ((r.val + N - u.val) % N) < n + 1 then
        b ⟨(r.val + N - u.val) % N, hv⟩ else 0)) =
      ∑ i : Fin (r.val + 1),
        a ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp r.isLt))⟩ *
        b ⟨r.val - i.val, Nat.lt_succ_of_le (by omega)⟩ := by
  let f : Fin N → ℂ := fun u ↦
    (if hu : u.val < n + 1 then a ⟨u.val, hu⟩ else 0) *
    (if hv : ((r.val + N - u.val) % N) < n + 1 then
      b ⟨(r.val + N - u.val) % N, hv⟩ else 0)
  change ∑ u : Fin N, f u = _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun u ↦ u.val < r.val + 1)]
  have hzero :
      (∑ u ∈ (Finset.univ : Finset (Fin N)).filter (fun u ↦ ¬ (u.val < r.val + 1)), f u) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hur : ¬ (u.val < r.val + 1) := (Finset.mem_filter.mp hu).2
    have hmod : (r.val + N - u.val) % N = r.val + N - u.val := Nat.mod_eq_of_lt (by omega)
    dsimp only [f]
    rw [hmod]
    by_cases hun : u.val < n + 1
    · rw [dite_eq_right (by omega : ¬ (r.val + N - u.val < n + 1)), mul_zero]
    · rw [dite_eq_right hun, zero_mul]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij
    (f := fun i : Fin (r.val + 1) ↦
      a ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
        (Nat.lt_succ_iff.mp r.isLt))⟩ *
      b ⟨r.val - i.val, Nat.lt_succ_of_le (by omega)⟩)
    (g := f) (fun i _ ↦ ⟨i.val, by omega⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun a1 _ a2 _ h ↦ Fin.ext (by simpa using Fin.ext_iff.mp h))
    (fun u hu ↦ ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ ?_)
  dsimp only [f]
  have hmod : (r.val + N - i.val) % N = r.val - i.val := by
    rw [show r.val + N - i.val = (r.val - i.val) + N from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hlt1 : i.val < n + 1 := by omega
  have hlt2 : r.val - i.val < n + 1 := by omega
  rw [dite_eq_left hlt1, hmod, dite_eq_left hlt2]

private noncomputable def sharedChannelConv (K n : ℕ) (ℓ : Fin K) :
    NumericalAnalysis.ArithmeticCircuit ℂ
      (Fin (2 ^ NumericalAnalysis.fftPolyMulOrder n) ⊕ (Fin K × Fin (n + 1))) (Fin (n + 1)) :=
  let M := NumericalAnalysis.fftPolyMulOrder n
  let padA := (NumericalAnalysis.zeroPadCircuit n (2 ^ M)).mapInput
    (fun i : Fin (n + 1) ↦ (Sum.inr (ℓ, i) : Fin (2 ^ M) ⊕ (Fin K × Fin (n + 1))))
  let bHat := (NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin (2 ^ M))).mapInput
    (Sum.inl : Fin (2 ^ M) → Fin (2 ^ M) ⊕ (Fin K × Fin (n + 1)))
  let trunc := NumericalAnalysis.truncCircuit (2 ^ M) (n + 1)
    (by have hlt : 2 * n + 1 < 2 ^ M := NumericalAnalysis.lt_two_pow_fftPolyMulOrder n; omega)
  trunc.comp ((NumericalAnalysis.cyclicConvWithHatCircuit M).comp (padA.prod bHat))

private noncomputable def sharedScaledConvComplexCircuit (K n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℂ
      (Fin (n + 1) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1)) :=
  let M := NumericalAnalysis.fftPolyMulOrder n
  let fftB := (NumericalAnalysis.fftRadix2 M (NumericalAnalysis.stdRootOfUnity (2 ^ M))).comp
    ((NumericalAnalysis.zeroPadCircuit n (2 ^ M)).mapInput Sum.inl)
  let passInputs := NumericalAnalysis.ArithmeticCircuit.wireMap ℂ
    (Fin (n + 1) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1)) (fun p ↦ .inr (.inr p))
  (NumericalAnalysis.ArithmeticCircuit.finPi K (sharedChannelConv K n)).comp (fftB.prod passInputs)

private theorem sharedScaledConvComplexCircuit_size_le (K n : ℕ) (hK : 1 ≤ K) :
    (sharedScaledConvComplexCircuit K n).size ≤
      11 * K * NumericalAnalysis.fftPolyMulOrder n *
        2 ^ NumericalAnalysis.fftPolyMulOrder n := by
  set M := NumericalAnalysis.fftPolyMulOrder n
  have hchan : ∀ ℓ : Fin K, (sharedChannelConv K n ℓ).size ≤ (6 * M + 2) * 2 ^ M := fun ℓ ↦ by
    simp only [sharedChannelConv, NumericalAnalysis.ArithmeticCircuit.comp_size,
      NumericalAnalysis.ArithmeticCircuit.prod_size,
      NumericalAnalysis.ArithmeticCircuit.mapInput_size, NumericalAnalysis.zeroPadCircuit_size,
      NumericalAnalysis.ArithmeticCircuit.id_size, NumericalAnalysis.truncCircuit_size,
      zero_add, add_zero]
    exact NumericalAnalysis.cyclicConvWithHatCircuit_size M
  have hsum : (∑ ℓ : Fin K, (sharedChannelConv K n ℓ).size) ≤ K * ((6 * M + 2) * 2 ^ M) :=
    (Finset.sum_le_sum fun ℓ _ ↦ hchan ℓ).trans (by simp)
  have hfft : (NumericalAnalysis.fftRadix2 M (NumericalAnalysis.stdRootOfUnity (2 ^ M))).size ≤
      3 * M * 2 ^ M := NumericalAnalysis.fftRadix2_size_le M _
  have hlt : 2 * n + 1 < 2 ^ M := NumericalAnalysis.lt_two_pow_fftPolyMulOrder n
  have hM1 : 1 ≤ M := Nat.clog_pos (by norm_num) (by omega)
  have hfftK : 3 * M * 2 ^ M ≤ K * (3 * M * 2 ^ M) :=
    calc 3 * M * 2 ^ M = 1 * (3 * M * 2 ^ M) := by ring
      _ ≤ K * (3 * M * 2 ^ M) := by gcongr
  rw [sharedScaledConvComplexCircuit, NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.prod_size, NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.mapInput_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size, NumericalAnalysis.zeroPadCircuit_size,
    zero_add, add_zero, NumericalAnalysis.ArithmeticCircuit.finPi_size]
  calc
    (NumericalAnalysis.fftRadix2 M (NumericalAnalysis.stdRootOfUnity (2 ^ M))).size +
        ∑ ℓ : Fin K, (sharedChannelConv K n ℓ).size
      ≤ 3 * M * 2 ^ M + K * ((6 * M + 2) * 2 ^ M) := Nat.add_le_add hfft hsum
    _ ≤ K * (3 * M * 2 ^ M) + K * ((6 * M + 2) * 2 ^ M) := Nat.add_le_add_right hfftK _
    _ = K * (9 * M + 2) * 2 ^ M := by ring
    _ ≤ K * (11 * M) * 2 ^ M := by gcongr; omega
    _ = 11 * K * M * 2 ^ M := by ring

private theorem sharedScaledConvComplexCircuit_eval (K n : ℕ)
    (b : Fin (n + 1) → ℂ) (aVec : Fin K → Fin (n + 1) → ℂ)
    (ℓ : Fin K) (k : Fin (n + 1)) :
    (sharedScaledConvComplexCircuit K n).eval
        (Sum.elim b (fun p : Fin K × Fin (n + 1) ↦ aVec p.1 p.2)) (ℓ, k) =
      ∑ i : Fin (k.val + 1),
        aVec ℓ ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩ *
        b ⟨k.val - i.val, Nat.lt_succ_of_le (by omega)⟩ := by
  set M := NumericalAnalysis.fftPolyMulOrder n
  let env : Fin (n + 1) ⊕ (Fin K × Fin (n + 1)) → ℂ :=
    Sum.elim b (fun p : Fin K × Fin (n + 1) ↦ aVec p.1 p.2)
  let padBVec : Fin (2 ^ M) → ℂ := (NumericalAnalysis.zeroPadCircuit n (2 ^ M)).eval b
  let bHatVec : Fin (2 ^ M) → ℂ :=
    (NumericalAnalysis.fftRadix2 M (NumericalAnalysis.stdRootOfUnity (2 ^ M))).eval padBVec
  rw [sharedScaledConvComplexCircuit, NumericalAnalysis.ArithmeticCircuit.eval_comp]
  have hprep :
      (((NumericalAnalysis.fftRadix2 M (NumericalAnalysis.stdRootOfUnity (2 ^ M))).comp
          ((NumericalAnalysis.zeroPadCircuit n (2 ^ M)).mapInput Sum.inl)).prod
        (NumericalAnalysis.ArithmeticCircuit.wireMap ℂ
          (Fin (n + 1) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1))
          (fun p ↦ .inr (.inr p)))).eval env =
        Sum.elim bHatVec (fun p : Fin K × Fin (n + 1) ↦ aVec p.1 p.2) := by
    ext (u | p)
    · simp only [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_comp, Sum.elim_inl, bHatVec, padBVec]
      congr 1; ext x; simp [env]
    · simp [env]
  rw [hprep, NumericalAnalysis.ArithmeticCircuit.eval_finPi, sharedChannelConv,
    NumericalAnalysis.ArithmeticCircuit.eval_comp, NumericalAnalysis.truncCircuit_eval,
    NumericalAnalysis.ArithmeticCircuit.eval_comp]
  have hpair :
      (((NumericalAnalysis.zeroPadCircuit n (2 ^ M)).mapInput
          (fun i : Fin (n + 1) ↦ (Sum.inr (ℓ, i) : Fin (2 ^ M) ⊕ (Fin K × Fin (n + 1))))).prod
        ((NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin (2 ^ M))).mapInput Sum.inl)).eval
          (Sum.elim bHatVec (fun p : Fin K × Fin (n + 1) ↦ aVec p.1 p.2)) =
        Sum.elim ((NumericalAnalysis.zeroPadCircuit n (2 ^ M)).eval (aVec ℓ)) bHatVec := by
    ext (u | u) <;> simp
  rw [hpair, NumericalAnalysis.cyclicConvWithHatCircuit_eval]
  simp_rw [padBVec, NumericalAnalysis.zeroPadCircuit_eval]
  exact zeroPad_cyclicConv_eq_sum n (2 ^ M)
    (NumericalAnalysis.lt_two_pow_fftPolyMulOrder n) (aVec ℓ) b k

private noncomputable def sharedScaledConvRealCircuit (K n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Fin (n + 1) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1)) :=
  (sharedScaledConvComplexCircuit K n).toReal

private theorem sharedScaledConvRealCircuit_size_le (K n : ℕ) (hK : 1 ≤ K) :
    (sharedScaledConvRealCircuit K n).size ≤
      121 * K * NumericalAnalysis.fftPolyMulOrder n *
        2 ^ NumericalAnalysis.fftPolyMulOrder n := by
  rw [sharedScaledConvRealCircuit, NumericalAnalysis.ArithmeticCircuit.toReal_size]
  calc 11 * (sharedScaledConvComplexCircuit K n).size
      ≤ 11 * (11 * K * NumericalAnalysis.fftPolyMulOrder n *
          2 ^ NumericalAnalysis.fftPolyMulOrder n) :=
        Nat.mul_le_mul_left 11 (sharedScaledConvComplexCircuit_size_le K n hK)
    _ = 121 * K * NumericalAnalysis.fftPolyMulOrder n *
          2 ^ NumericalAnalysis.fftPolyMulOrder n := by ring

private theorem sharedScaledConvRealCircuit_eval (K n : ℕ)
    (b : Fin (n + 1) → ℝ) (aVec : Fin K → Fin (n + 1) → ℝ)
    (ℓ : Fin K) (k : Fin (n + 1)) :
    (sharedScaledConvRealCircuit K n).eval
        (Sum.elim b (fun p : Fin K × Fin (n + 1) ↦ aVec p.1 p.2)) (ℓ, k) =
      ∑ i : Fin (k.val + 1),
        aVec ℓ ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩ *
        b ⟨k.val - i.val, Nat.lt_succ_of_le (by omega)⟩ := by
  rw [sharedScaledConvRealCircuit, NumericalAnalysis.ArithmeticCircuit.eval_toReal]
  let bC : Fin (n + 1) → ℂ := fun j ↦ (b j : ℂ)
  let aVecC : Fin K → Fin (n + 1) → ℂ := fun ℓ' i ↦ (aVec ℓ' i : ℂ)
  have henv :
      (fun x : Fin (n + 1) ⊕ (Fin K × Fin (n + 1)) ↦
        ((Sum.elim b (fun p : Fin K × Fin (n + 1) ↦ aVec p.1 p.2) x : ℝ) : ℂ)) =
        Sum.elim bC (fun p : Fin K × Fin (n + 1) ↦ aVecC p.1 p.2) := by
    ext x; rcases x with j | p <;> rfl
  rw [NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun henv x),
    sharedScaledConvComplexCircuit_eval, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [aVecC, bC]

/-! ### Multi-Channel Scaled Subdivision Circuit -/

private noncomputable def batchMulInStage (K n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (n + 1))) ⊕ (Fin K × Fin (n + 1)))
      (Fin (n + 1) ⊕ (Fin (n + 1) ⊕ (Fin K × Fin (n + 1)))) :=
  let passF := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    ((Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (n + 1))) ⊕ (Fin K × Fin (n + 1)))
    (Fin (n + 1)) (fun k ↦ .inr (.inl (.inr (.inr k))))
  let passB := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    ((Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (n + 1))) ⊕ (Fin K × Fin (n + 1)))
    (Fin (n + 1)) (fun j ↦ .inr (.inl (.inr (.inl j))))
  let mulA : NumericalAnalysis.ArithmeticCircuit ℝ
      ((Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (n + 1))) ⊕ (Fin K × Fin (n + 1)))
      (Fin K × Fin (n + 1)) :=
    gateLayer fun p ↦ ⟨.mul, .input (.inl (.inl p.2)), .input (.inr p)⟩
  passF.prod (passB.prod mulA)

private noncomputable def batchScaledChannelCore (K n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1)) :=
  let pref := ((scaledPrefixCircuit n).mapInput Sum.inl).prod
    ((NumericalAnalysis.ArithmeticCircuit.id ℝ (Fin K × Fin (n + 1))).mapInput Sum.inr)
  let conv := ((NumericalAnalysis.ArithmeticCircuit.id ℝ (Fin (n + 1))).mapInput Sum.inl).prod
    ((sharedScaledConvRealCircuit K n).mapInput Sum.inr)
  let post : NumericalAnalysis.ArithmeticCircuit ℝ
      (Fin (n + 1) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1)) :=
    gateLayer fun p ↦ ⟨.mul, .input (.inl p.2), .input (.inr p)⟩
  post.comp (conv.comp ((batchMulInStage K n).comp pref))

private theorem batchScaledChannelCore_size (K n : ℕ) :
    (batchScaledChannelCore K n).size =
      (6 * n + 3) + 2 * K * (n + 1) + (sharedScaledConvRealCircuit K n).size := by
  simp only [batchScaledChannelCore, batchMulInStage,
    NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.mapInput_size,
    NumericalAnalysis.ArithmeticCircuit.id_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size,
    scaledPrefixCircuit_size, gateLayer_size, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Scaled FFT-based `K`-channel arithmetic circuit computing
$\sum_{i=0}^k B_i^k(c)\, w_{\ell, i}$ for all `ℓ : Fin K` and `k : Fin (n + 1)` using a single
shared radix-2 FFT of the `b^s` vector. -/
noncomputable def batchScaledChannelCircuit (K n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1)) :=
  match K with
  | 0 =>
    { size := 0
      gates := fun k ↦ Fin.elim0 k
      outputs := fun p ↦ Fin.elim0 p.1 }
  | K' + 1 => batchScaledChannelCore (K' + 1) n

private theorem batchScaledChannelCore_eval (K n : ℕ) (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (w : Fin K → Fin (n + 1) → ℝ) (ℓ : Fin K) (k : Fin (n + 1)) :
    (batchScaledChannelCore K n).eval
        (Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) (fun p : Fin K × Fin (n + 1) ↦ w p.1 p.2))
        (ℓ, k) =
      ∑ i : Fin (k.val + 1),
        NumericalAnalysis.bezierBasis k.val i.val c * w ℓ ⟨i.val, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp k.isLt))⟩ := by
  let env : (Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1)) → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) (fun p : Fin K × Fin (n + 1) ↦ w p.1 p.2)
  let a : Fin (n + 1) → ℝ := fun i ↦ (s * c) ^ i.val / (i.val.factorial : ℝ)
  let b : Fin (n + 1) → ℝ := fun j ↦ (s * (1 - c)) ^ j.val / (j.val.factorial : ℝ)
  let f : Fin (n + 1) → ℝ := fun r ↦ (r.val.factorial : ℝ) / s ^ r.val
  let pref := ((scaledPrefixCircuit n).mapInput Sum.inl).prod
    ((NumericalAnalysis.ArithmeticCircuit.id ℝ (Fin K × Fin (n + 1))).mapInput Sum.inr)
  have hpref :
      pref.eval env =
        Sum.elim (Sum.elim a (Sum.elim b f)) (fun p : Fin K × Fin (n + 1) ↦ w p.1 p.2) := by
    ext ((i | j | r) | p)
    · simp [pref, env, scaledPrefixCircuit_eval_a, a]
    · simp [pref, env, scaledPrefixCircuit_eval_b, b]
    · simp [pref, env, scaledPrefixCircuit_eval_f _ _ hs, f]
    · rfl
  let aVec : Fin K → Fin (n + 1) → ℝ := fun ℓ' i ↦ a i * w ℓ' i
  have hmulIn :
      ((batchMulInStage K n).comp pref).eval env =
        Sum.elim f (Sum.elim b (fun p : Fin K × Fin (n + 1) ↦ aVec p.1 p.2)) := by
    ext (r | j | p)
    · simp [NumericalAnalysis.ArithmeticCircuit.eval_comp, hpref, batchMulInStage]
    · simp [NumericalAnalysis.ArithmeticCircuit.eval_comp, hpref, batchMulInStage]
    · simp [NumericalAnalysis.ArithmeticCircuit.eval_comp, hpref, batchMulInStage,
        gateLayer_eval, aVec]
  let convOut : Fin K × Fin (n + 1) → ℝ := fun p ↦
    ∑ i : Fin (p.2.val + 1),
      aVec p.1 ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
        (Nat.lt_succ_iff.mp p.2.isLt))⟩ *
      b ⟨p.2.val - i.val, Nat.lt_succ_of_le (by omega)⟩
  let conv := ((NumericalAnalysis.ArithmeticCircuit.id ℝ (Fin (n + 1))).mapInput Sum.inl).prod
    ((sharedScaledConvRealCircuit K n).mapInput Sum.inr)
  have hconv : (conv.comp ((batchMulInStage K n).comp pref)).eval env = Sum.elim f convOut := by
    ext (r | p)
    · simp [NumericalAnalysis.ArithmeticCircuit.eval_comp, hmulIn, conv]
    · rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, hmulIn,
        NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
        NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
      exact sharedScaledConvRealCircuit_eval K n b aVec p.1 p.2
  change (batchScaledChannelCore K n).eval env (ℓ, k) = _
  rw [batchScaledChannelCore, NumericalAnalysis.ArithmeticCircuit.eval_comp, hconv, gateLayer_eval]
  change f k * convOut (ℓ, k) = _
  dsimp only [convOut, aVec, a, b, f]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hile : i.val ≤ k.val := Nat.lt_succ_iff.mp i.isLt
  have hch : (k.val.choose i.val : ℝ) =
      (k.val.factorial : ℝ) / ((i.val.factorial : ℝ) * ((k.val - i.val).factorial : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by rw [← Nat.choose_mul_factorial_mul_factorial hile]; ring :
      k.val.choose i.val * (i.val.factorial * (k.val - i.val).factorial) = k.val.factorial)
  have hspow : s ^ i.val * s ^ (k.val - i.val) = s ^ k.val := by
    rw [← pow_add, Nat.add_sub_of_le hile]
  rw [NumericalAnalysis.bezierBasis_apply, hch, mul_pow, mul_pow]
  have hsi : (i.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)
  have hski : ((k.val - i.val).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k.val - i.val))
  have hsk : s ^ k.val ≠ 0 := pow_ne_zero k.val hs
  field_simp [hs, hsi, hski, hsk]
  rw [← hspow]
  ring

/-- Exact evaluation of `batchScaledChannelCircuit K n` for any `c : ℝ`, `s ≠ 0`, and `w`. -/
theorem batchScaledChannelCircuit_eval (K n : ℕ) (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (w : Fin K → Fin (n + 1) → ℝ) (ℓ : Fin K) (k : Fin (n + 1)) :
    (batchScaledChannelCircuit K n).eval
        (Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) (fun p : Fin K × Fin (n + 1) ↦ w p.1 p.2))
        (ℓ, k) =
      ∑ i : Fin (k.val + 1),
        NumericalAnalysis.bezierBasis k.val i.val c * w ℓ ⟨i.val, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp k.isLt))⟩ := by
  cases K with
  | zero => exact Fin.elim0 ℓ
  | succ K' => exact batchScaledChannelCore_eval (K' + 1) n c hs w ℓ k

/-! ### Gate Complexity Bounds and Asymptotic Helpers -/

/-- Elementary linear-to-log bound
`(n : ℝ) + 2 ≤ (1 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)`. -/
theorem linear_le_mul_log (n : ℕ) :
    (n : ℝ) + 2 ≤ (1 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h1 : 1 ≤ Real.log ((n : ℝ) + 2) / Real.log 2 := (one_le_div hlog2).mpr hlog_le
  calc (n : ℝ) + 2 = ((n : ℝ) + 2) * 1 := by ring
    _ ≤ ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2) / Real.log 2) := by gcongr
    _ = (1 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring

/-- Converts an `O((n + 2) log (n + 2))` bound on all `n : ℕ` into an `O(n log n)` bound on
`2 ≤ n`. -/
theorem log_bound_two_le (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hall : ∀ n : ℕ, f n ≤ C * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) :
    ∀ n : ℕ, 2 ≤ n → f n ≤ (4 * C) * (n : ℝ) * Real.log (n : ℝ) := by
  intro n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlin : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by linarith
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h1
    simpa using h1
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogn2_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  calc f n ≤ C * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := hall n
    _ ≤ C * (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) := by gcongr
    _ = (4 * C) * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Explicit `O(K (n + 2) log (n + 2))` gate-count bound for `batchScaledChannelCircuit K n`. -/
theorem batchScaledChannelCircuit_size_bound_all :
    ∃ C > 0, ∀ K n : ℕ,
      ((batchScaledChannelCircuit K n).size : ℝ) ≤
        C * (K : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1460 / Real.log 2, by positivity, fun K n ↦ ?_⟩
  cases K with
  | zero => simp [batchScaledChannelCircuit]
  | succ K' =>
    set K := K' + 1
    have hK1 : 1 ≤ K := Nat.succ_pos K'
    set M := NumericalAnalysis.fftPolyMulOrder n
    have hconv : (sharedScaledConvRealCircuit K n).size ≤ 121 * K * M * 2 ^ M :=
      sharedScaledConvRealCircuit_size_le K n hK1
    have hsize_real :
        ((batchScaledChannelCircuit K n).size : ℝ) ≤
          8 * (K : ℝ) * ((n : ℝ) + 2) + 121 * (K : ℝ) * (M : ℝ) * (2 : ℝ) ^ M := by
      have hnat1 : 6 * n + 3 ≤ 6 * K * (n + 2) :=
        calc 6 * n + 3 ≤ 6 * (n + 2) := by omega
          _ ≤ K * (6 * (n + 2)) := Nat.le_mul_of_pos_left _ hK1
          _ = 6 * K * (n + 2) := by ring
      have hnat2 : 2 * K * (n + 1) ≤ 2 * K * (n + 2) := by gcongr; omega
      have hnat : (batchScaledChannelCircuit K n).size ≤ 8 * K * (n + 2) + 121 * K * M * 2 ^ M := by
        change (batchScaledChannelCore K n).size ≤ _
        rw [batchScaledChannelCore_size]
        calc (6 * n + 3) + 2 * K * (n + 1) + (sharedScaledConvRealCircuit K n).size
            ≤ 6 * K * (n + 2) + 2 * K * (n + 2) + 121 * K * M * 2 ^ M := by omega
          _ = 8 * K * (n + 2) + 121 * K * M * 2 ^ M := by ring
      exact_mod_cast hnat
    have h2pow_real : (2 : ℝ) ^ M ≤ 4 * ((n : ℝ) + 2) := by
      exact_mod_cast le_of_lt
        (lt_of_lt_of_le (NumericalAnalysis.two_pow_fftPolyMulOrder_lt n) (by omega))
    have hlog_le : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hM_real : (M : ℝ) ≤ (3 / Real.log 2) * Real.log ((n : ℝ) + 2) := by
      have h1 : Real.log ((2 : ℝ) ^ M) ≤ Real.log (4 * ((n : ℝ) + 2)) :=
        Real.log_le_log (by positivity) h2pow_real
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        simp [show (4 : ℝ) = (2 : ℝ) ^ 2 from by norm_num]
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hlogn_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc
      ((batchScaledChannelCircuit K n).size : ℝ)
        ≤ 8 * (K : ℝ) * ((n : ℝ) + 2) + 121 * (K : ℝ) * (M : ℝ) * (2 : ℝ) ^ M := hsize_real
      _ ≤ 8 * (K : ℝ) * ((1 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) +
            121 * (K : ℝ) * ((3 / Real.log 2) * Real.log ((n : ℝ) + 2)) *
              (4 * ((n : ℝ) + 2)) := by
          gcongr
          exact linear_le_mul_log n
      _ = (1460 / Real.log 2) * (K : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring

/-- Converts an explicit `O(d n log n)` gate-count bound for `2 ≤ n` into an
`Asymptotics.IsBigO Filter.atTop` statement. -/
theorem isBigO_dnlogn_of_bound (d : ℕ) (f : ℕ → ℕ)
    (hf : ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      (f n : ℝ) ≤ C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (f n : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : (0 : ℝ) ≤ (f n : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith)) (Real.log_nonneg (by linarith))
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, ← mul_assoc, ← mul_assoc]
  simpa [mul_assoc] using hbound n hn

/-- Converts an explicit `O(d (m + 1) n log n)` gate-count bound for `2 ≤ n` into an
`Asymptotics.IsBigO Filter.atTop` statement. -/
theorem isBigO_dmnlogn_of_bound (d m : ℕ) (f : ℕ → ℕ)
    (hf : ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      (f n : ℝ) ≤ C * (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (f n : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) := by
  have hcast : ((d * (m + 1) : ℕ) : ℝ) = (d : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
  obtain ⟨C, hC, hbound⟩ := hf
  simpa [hcast] using isBigO_dnlogn_of_bound (d * (m + 1)) f
    ⟨C, hC, fun n hn ↦ by simpa [hcast, mul_assoc] using hbound n hn⟩

end Papers.arxiv_2509_15691
