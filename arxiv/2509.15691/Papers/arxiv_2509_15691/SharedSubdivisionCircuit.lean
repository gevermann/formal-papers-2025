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
public import PaperLib.NumericalAnalysis.FastFourier.Radix2FFT
public import Papers.arxiv_2509_15691.Basic
public import Papers.arxiv_2509_15691.ConvolutionReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Shared-FFT Multi-Channel and Prefix Subdivision Circuits

Formalization under standard Lean axioms of the prefix recurrence and shared-FFT multi-channel
straight-line arithmetic circuits for polynomial Bézier curve subdivision from Sections 3 and 4 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), building on
the polynomial-convolution identities in `Papers/arxiv_2509_15691/ConvolutionReduction.lean`:

1. **Generic circuit iterator and prefix recurrence**:
   `iterTableCircuit`, `prefixInitCircuit`, `prefixStepCircuit`,
   `subdivisionPrefixCircuit`, `subdivisionPrefixCircuit_size`, `subdivisionPrefixCircuit_eval`.
2. **Shared-FFT multi-channel complex subdivision circuits**:
   `channelSubdivisionWithGammaCircuit`, `channelSubdivisionWithGammaCircuit_size`,
   `channelSubdivisionWithGammaCircuit_eval`,
   `batchSubdivisionWithGammaAndPrefixComplexCircuit`,
   `batchSubdivisionWithGammaAndPrefixComplexCircuit_size`,
   `batchSubdivisionWithGammaAndPrefixComplexCircuit_eval`,
   `batchSubdivisionWithGammaComplexCircuit`, `batchSubdivisionWithGammaComplexCircuit_size`,
   `batchSubdivisionWithGammaComplexCircuit_eval`.

## Main declarations

- `Papers.arxiv_2509_15691.iterTableCircuit`,
  `Papers.arxiv_2509_15691.prefixInitCircuit`,
  `Papers.arxiv_2509_15691.prefixStepCircuit`,
  `Papers.arxiv_2509_15691.subdivisionPrefixCircuit`,
  `Papers.arxiv_2509_15691.subdivisionPrefixCircuit_size`,
  `Papers.arxiv_2509_15691.subdivisionPrefixCircuit_eval`
- `Papers.arxiv_2509_15691.channelSubdivisionWithGammaCircuit`,
  `Papers.arxiv_2509_15691.channelSubdivisionWithGammaCircuit_size`,
  `Papers.arxiv_2509_15691.channelSubdivisionWithGammaCircuit_eval`,
  `Papers.arxiv_2509_15691.batchSubdivisionWithGammaAndPrefixComplexCircuit`,
  `Papers.arxiv_2509_15691.batchSubdivisionWithGammaAndPrefixComplexCircuit_size`,
  `Papers.arxiv_2509_15691.batchSubdivisionWithGammaAndPrefixComplexCircuit_eval`,
  `Papers.arxiv_2509_15691.batchSubdivisionWithGammaComplexCircuit`,
  `Papers.arxiv_2509_15691.batchSubdivisionWithGammaComplexCircuit_size`,
  `Papers.arxiv_2509_15691.batchSubdivisionWithGammaComplexCircuit_eval`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Sections 3–4, Remark 3.3, Remark 3.4, Algorithm 4.1 (`FastSubdivisionBC-L`), and Section 5.3,
  Remark 5.1:
  the prefix recurrence circuits (`prefixInitCircuit`, `prefixStepCircuit`,
  `subdivisionPrefixCircuit`) and shared-FFT multi-channel convolution circuits
  (`channelSubdivisionWithGammaCircuit`, `batchSubdivisionWithGammaAndPrefixComplexCircuit`,
  `batchSubdivisionWithGammaComplexCircuit`).
-/

@[expose] public section

namespace Papers.arxiv_2509_15691

/-! ### Generic Circuit Iterator -/

/-- Generic circuit iterator starting from `init` and applying `step k` for `k = 0, ..., m - 1`,
collecting all states `(0, y₀), ..., (m, yₘ)`. -/
def iterTableCircuit {K α β : Type*}
    (init : NumericalAnalysis.ArithmeticCircuit K α β)
    (step : ℕ → NumericalAnalysis.ArithmeticCircuit K (α ⊕ β) β) :
    (m : ℕ) → NumericalAnalysis.ArithmeticCircuit K α (Fin (m + 1) × β)
  | 0 => init.reindexOutput (fun (_, b) ↦ b)
  | m + 1 =>
    let idPrev := (NumericalAnalysis.ArithmeticCircuit.id K (Fin (m + 1) × β)).mapInput Sum.inr
    let stepLast := (step m).mapInput (Sum.map (fun a ↦ a) (fun b ↦ (Fin.last m, b)))
    let combine := (idPrev.prod stepLast).reindexOutput
      (fun (i, b) ↦ Fin.lastCases (.inr b) (fun j ↦ .inl (j, b)) i)
    combine.comp ((NumericalAnalysis.ArithmeticCircuit.id K α).prod (iterTableCircuit init step m))

private theorem iterTableCircuit_size {K α β : Type*}
    (init : NumericalAnalysis.ArithmeticCircuit K α β)
    (step : ℕ → NumericalAnalysis.ArithmeticCircuit K (α ⊕ β) β) (m : ℕ) :
    (iterTableCircuit init step m).size = init.size + ∑ k : Fin m, (step k).size := by
  induction m with
  | zero => simp [iterTableCircuit]
  | succ m ih =>
    change (0 + (iterTableCircuit init step m).size) + (0 + (step m).size) = _
    rw [ih, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; omega

private theorem iterTableCircuit_size_const {K α β : Type*}
    (init : NumericalAnalysis.ArithmeticCircuit K α β)
    (step : ℕ → NumericalAnalysis.ArithmeticCircuit K (α ⊕ β) β)
    (s : ℕ) (hs : ∀ k, (step k).size = s) (m : ℕ) :
    (iterTableCircuit init step m).size = init.size + m * s := by
  rw [iterTableCircuit_size]; simp [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private theorem iterTableCircuit_eval {K α β : Type*} [Field K]
    (init : NumericalAnalysis.ArithmeticCircuit K α β)
    (step : ℕ → NumericalAnalysis.ArithmeticCircuit K (α ⊕ β) β)
    (spec : ℕ → (α → K) → (β → K)) (env : α → K)
    (hinit : ∀ b : β, init.eval env b = spec 0 env b)
    (hstep : ∀ (k : ℕ) (b : β),
      (step k).eval (Sum.elim env (spec k env)) b = spec (k + 1) env b)
    (m : ℕ) (i : Fin (m + 1)) (b : β) :
    (iterTableCircuit init step m).eval env (i, b) = spec i.val env b := by
  induction m generalizing b with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [iterTableCircuit, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput]; exact hinit b
  | succ m ih =>
    let mid :=
      ((NumericalAnalysis.ArithmeticCircuit.id K α).prod (iterTableCircuit init step m)).eval env
    have hmid : mid = Sum.elim env ((iterTableCircuit init step m).eval env) := by
      ext (a | p) <;> simp [mid]
    induction i using Fin.lastCases with
    | cast j =>
      dsimp only [iterTableCircuit]
      rw [NumericalAnalysis.ArithmeticCircuit.eval_comp,
        NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput, Fin.lastCases_castSucc,
        NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_mapInput,
        NumericalAnalysis.ArithmeticCircuit.eval_id]
      exact (congrFun hmid (.inr (j, b))).trans (ih j b)
    | last =>
      dsimp only [iterTableCircuit]
      rw [NumericalAnalysis.ArithmeticCircuit.eval_comp,
        NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput, Fin.lastCases_last,
        NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
        NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
      have hsub : (fun x : α ⊕ β ↦ mid (Sum.map (fun a ↦ a) (fun b' ↦ (Fin.last m, b')) x)) =
          Sum.elim env (spec m env) := by
        ext (a | b')
        · exact congrFun hmid (.inl a)
        · exact (congrFun hmid (.inr (Fin.last m, b'))).trans (ih (Fin.last m) b')
      rw [NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun hsub x),
        Fin.val_last]
      exact hstep m b

/-! ### Shared-FFT Multi-Channel and Prefix Circuits -/

/-- Three-gate complex initialization circuit mapping `(c, s)` to `(s, s * c, s * (1 - c))`. -/
def prefixInitCircuit : NumericalAnalysis.ArithmeticCircuit ℂ (Unit ⊕ Unit) (Fin 3) where
  size := 3
  gates k :=
    if h0 : k.val = 0 then ⟨.sub, .const 1, .input (.inl ())⟩
    else if h1 : k.val = 1 then ⟨.mul, .input (.inr ()), .input (.inl ())⟩
    else ⟨.mul, .input (.inr ()), .gate ⟨0, by omega⟩⟩
  outputs r :=
    if r.val = 0 then .input (.inr ())
    else if r.val = 1 then .gate ⟨1, by decide⟩
    else .gate ⟨2, by decide⟩

private theorem prefixInitCircuit_eval (c s : ℂ) :
    prefixInitCircuit.eval (Sum.elim (fun _ ↦ c) (fun _ ↦ s)) = ![s, s * c, s * (1 - c)] := by
  let env : Unit ⊕ Unit → ℂ := Sum.elim (fun _ ↦ c) (fun _ ↦ s)
  have g0 : prefixInitCircuit.gateVal env ⟨0, by decide⟩ = 1 - c := by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]; rfl
  ext r; fin_cases r
  · rfl
  · rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
    change prefixInitCircuit.wireVal env le_rfl (.gate ⟨1, by decide⟩) = _
    rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
      NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]; rfl
  · rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
    change prefixInitCircuit.wireVal env le_rfl (.gate ⟨2, by decide⟩) = _
    rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
      NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
    change s * prefixInitCircuit.gateVal env ⟨0, by decide⟩ = _; rw [g0]; rfl

/-- Six-gate recurrence step advancing `(a_m, b_m, f_m)` to `(a_{m+1}, b_{m+1}, f_{m+1})`. -/
def prefixStepCircuit (m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℂ (Fin 3 ⊕ Fin 3) (Fin 3) where
  size := 6
  gates k :=
    if h0 : k.val = 0 then ⟨.mul, .input (.inr 0), .input (.inl 1)⟩
    else if h1 : k.val = 1 then ⟨.div, .gate ⟨0, by omega⟩, .const ((m + 1 : ℕ) : ℂ)⟩
    else if h2 : k.val = 2 then ⟨.mul, .input (.inr 1), .input (.inl 2)⟩
    else if h3 : k.val = 3 then ⟨.div, .gate ⟨2, by omega⟩, .const ((m + 1 : ℕ) : ℂ)⟩
    else if h4 : k.val = 4 then ⟨.mul, .input (.inr 2), .const ((m + 1 : ℕ) : ℂ)⟩
    else ⟨.div, .gate ⟨4, by omega⟩, .input (.inl 0)⟩
  outputs r :=
    if r.val = 0 then .gate ⟨1, by decide⟩
    else if r.val = 1 then .gate ⟨3, by decide⟩
    else .gate ⟨5, by decide⟩

private theorem prefixStepCircuit_eval (m : ℕ) (base prev : Fin 3 → ℂ) :
    let env := Sum.elim base prev
    (prefixStepCircuit m).eval env 0 = (prev 0 * base 1) / ((m + 1 : ℕ) : ℂ) ∧
      (prefixStepCircuit m).eval env 1 = (prev 1 * base 2) / ((m + 1 : ℕ) : ℂ) ∧
      (prefixStepCircuit m).eval env 2 = (prev 2 * ((m + 1 : ℕ) : ℂ)) / base 0 := by
  intro env
  have g0 : (prefixStepCircuit m).gateVal env ⟨0, Nat.zero_lt_succ 5⟩ = prev 0 * base 1 := by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]; rfl
  have g2 : (prefixStepCircuit m).gateVal env ⟨2, by change 2 < 6; decide⟩ = prev 1 * base 2 := by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]; rfl
  have g4 : (prefixStepCircuit m).gateVal env ⟨4, by change 4 < 6; decide⟩ =
      prev 2 * ((m + 1 : ℕ) : ℂ) := by
    rw [NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
    change (prefixStepCircuit m).wireVal env le_rfl (.gate ⟨1, by change 1 < 6; decide⟩) = _
    rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
      NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
    change (prefixStepCircuit m).gateVal env ⟨0, Nat.zero_lt_succ 5⟩ / ((m + 1 : ℕ) : ℂ) = _
    rw [g0]
  · rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
    change (prefixStepCircuit m).wireVal env le_rfl (.gate ⟨3, by change 3 < 6; decide⟩) = _
    rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
      NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
    change (prefixStepCircuit m).gateVal env ⟨2, by change 2 < 6; decide⟩ / ((m + 1 : ℕ) : ℂ) = _
    rw [g2]
  · rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
    change (prefixStepCircuit m).wireVal env le_rfl (.gate ⟨5, by change 5 < 6; decide⟩) = _
    rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
      NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
    change (prefixStepCircuit m).gateVal env ⟨4, by change 4 < 6; decide⟩ / base 0 = _; rw [g4]

/-- Complex prefix circuit of size `3 + 6 * n` computing `(a_i, b_i, f_i)` from `(c, s)`. -/
def subdivisionPrefixCircuit (n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℂ (Unit ⊕ Unit) (Fin (n + 1) × Fin 3) :=
  (iterTableCircuit
    (NumericalAnalysis.ArithmeticCircuit.wireMap ℂ (Fin 3) (Fin 3) (fun _ ↦ .inl 1))
    prefixStepCircuit n).comp prefixInitCircuit

/-- Exact gate count `3 + 6 * n` of `subdivisionPrefixCircuit n`. -/
theorem subdivisionPrefixCircuit_size (n : ℕ) :
    (subdivisionPrefixCircuit n).size = 3 + 6 * n := by
  rw [subdivisionPrefixCircuit, NumericalAnalysis.ArithmeticCircuit.comp_size,
    iterTableCircuit_size_const _ _ 6 (fun _ ↦ rfl) n]
  change 3 + (0 + n * 6) = 3 + 6 * n; ring

/-- Exact evaluation of `subdivisionPrefixCircuit n` at `(c, s)` for `s ≠ 0`. -/
theorem subdivisionPrefixCircuit_eval (n : ℕ) (c s : ℂ) (hs : s ≠ 0)
    (i : Fin (n + 1)) :
    let env : Unit ⊕ Unit → ℂ := Sum.elim (fun _ ↦ c) (fun _ ↦ s)
    (subdivisionPrefixCircuit n).eval env (i, 0) = s ^ i.val * c ^ i.val / (i.val.factorial : ℂ) ∧
      (subdivisionPrefixCircuit n).eval env (i, 1) =
        s ^ i.val * (1 - c) ^ i.val / (i.val.factorial : ℂ) ∧
      (subdivisionPrefixCircuit n).eval env (i, 2) = (i.val.factorial : ℂ) / s ^ i.val := by
  intro env
  let spec : ℕ → (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun k base r ↦
    match r with
    | ⟨0, _⟩ => base 1 ^ k / (k.factorial : ℂ)
    | ⟨1, _⟩ => base 2 ^ k / (k.factorial : ℂ)
    | ⟨2, _⟩ => (k.factorial : ℂ) / base 0 ^ k
  have hiter := iterTableCircuit_eval
    (NumericalAnalysis.ArithmeticCircuit.wireMap ℂ (Fin 3) (Fin 3) (fun _ ↦ .inl 1))
    prefixStepCircuit spec ![s, s * c, s * (1 - c)]
    (fun r ↦ by fin_cases r <;> simp [spec])
    (fun k r ↦ by
      obtain ⟨h0, h1, h2⟩ := prefixStepCircuit_eval k ![s, s * c, s * (1 - c)]
        (spec k ![s, s * c, s * (1 - c)])
      have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hsucc_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hs0 : (![s, s * c, s * (1 - c)] : Fin 3 → ℂ) 0 ≠ 0 := hs
      fin_cases r <;> dsimp
      · rw [h0]; dsimp only [spec]; rw [hfac, pow_succ]; field_simp
      · rw [h1]; dsimp only [spec]; rw [hfac, pow_succ]; field_simp
      · rw [h2]; dsimp only [spec]; rw [hfac, pow_succ]; field_simp)
    n i
  have hcomp : ∀ r : Fin 3,
      (subdivisionPrefixCircuit n).eval env (i, r) =
        (iterTableCircuit
          (NumericalAnalysis.ArithmeticCircuit.wireMap ℂ (Fin 3) (Fin 3) (fun _ ↦ .inl 1))
          prefixStepCircuit n).eval ![s, s * c, s * (1 - c)] (i, r) := fun r ↦ by
    rw [subdivisionPrefixCircuit, NumericalAnalysis.ArithmeticCircuit.eval_comp,
      prefixInitCircuit_eval c s]
  refine ⟨?_, ?_, ?_⟩
  · simpa [spec, mul_pow] using (hcomp 0).trans (hiter 0)
  · simpa [spec, mul_pow] using (hcomp 1).trans (hiter 1)
  · simpa [spec] using (hcomp 2).trans (hiter 2)

private theorem zeroPad_conv_sum {n N : ℕ} (h2nN : 2 * n + 1 < N) (u v : Fin (n + 1) → ℂ)
    {r : ℕ} (hr : r < 2 * n + 1) :
    (∑ i : Fin N,
      (NumericalAnalysis.zeroPadCircuit n N).eval u i *
      (NumericalAnalysis.zeroPadCircuit n N).eval v
        ⟨(r + N - i.val) % N, Nat.mod_lt _ (by omega)⟩) =
      ∑ i ∈ Finset.range (r + 1),
        (if hi : i ≤ n then u ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r - i ≤ n then v ⟨r - i, Nat.lt_succ_of_le hj⟩ else 0) := by
  simp_rw [NumericalAnalysis.zeroPadCircuit_eval]
  have hterm : ∀ i : Fin N,
      (if hi : i.val < n + 1 then u ⟨i.val, hi⟩ else 0) *
      (if hj : (r + N - i.val) % N < n + 1 then
        v ⟨(r + N - i.val) % N, hj⟩ else 0) =
      if i.val < r + 1 then
        (if hi : i.val ≤ n then u ⟨i.val, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r - i.val ≤ n then v ⟨r - i.val, Nat.lt_succ_of_le hj⟩ else 0)
      else 0 := by
    intro i
    by_cases hir : i.val < r + 1
    · have hmod : (r + N - i.val) % N = r - i.val := by
        rw [show r + N - i.val = (r - i.val) + N from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp_rw [hmod]; split_ifs <;> first | rfl | omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hir h)), Nat.mod_eq_of_lt (by omega)]
      by_cases hin : i.val < n + 1
      · have hnot : ¬ (r + N - i.val < n + 1) := by omega
        rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), mul_zero]
      · rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hin h)), zero_mul]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ if i < r + 1 then
      (if hi : i ≤ n then u ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
      (if hj : r - i ≤ n then v ⟨r - i, Nat.lt_succ_of_le hj⟩ else 0) else 0) N,
    ← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ N)]
  have h1 : (∑ i ∈ Finset.range (r + 1), if i < r + 1 then
      (if hi : i ≤ n then u ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
      (if hj : r - i ≤ n then v ⟨r - i, Nat.lt_succ_of_le hj⟩ else 0) else 0) =
      ∑ i ∈ Finset.range (r + 1),
        (if hi : i ≤ n then u ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
        (if hj : r - i ≤ n then v ⟨r - i, Nat.lt_succ_of_le hj⟩ else 0) :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
  have h2 : (∑ i ∈ Finset.Ico (r + 1) N, if i < r + 1 then
      (if hi : i ≤ n then u ⟨i, Nat.lt_succ_of_le hi⟩ else 0) *
      (if hj : r - i ≤ n then v ⟨r - i, Nat.lt_succ_of_le hj⟩ else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := (Finset.mem_Ico.mp hi).1; omega)
  rw [h1, h2, add_zero]

/-- Single-channel complex subdivision circuit reusing the precomputed radix-2 FFT `bHat` and
exposing both the `n + 1` scaled outputs `(f_r * γ^s_r)` and `m` raw higher-order convolution
coefficients `γ^s_{n + 1 + q}` (`m ≤ n`). -/
noncomputable def channelSubdivisionWithGammaCircuit (n m : ℕ) (hmn : m ≤ n) :
    NumericalAnalysis.ArithmeticCircuit ℂ
      ((Fin (n + 1) × Fin 3) ⊕ (Fin (2 ^ NumericalAnalysis.fftPolyMulOrder n) ⊕ Fin (n + 1)))
      (Fin (n + 1) ⊕ Fin m) :=
  let k := NumericalAnalysis.fftPolyMulOrder n
  have hk_lt : 2 * n + 1 < 2 ^ k := NumericalAnalysis.lt_two_pow_fftPolyMulOrder n
  have hnm_le : n + m + 1 ≤ 2 ^ k := by omega
  let wHat := (NumericalAnalysis.pointwiseMulCircuit (n + 1)).mapInput
    (Sum.elim (fun i ↦ .inl (i, 0)) (fun i ↦ .inr (.inr i)))
  let wPad := (NumericalAnalysis.zeroPadCircuit n (2 ^ k)).comp wHat
  let bHatPass := (NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin (2 ^ k))).mapInput
    (fun idx ↦ .inr (.inl idx))
  let conv := (NumericalAnalysis.cyclicConvWithHatCircuit k).comp (wPad.prod bHatPass)
  let convTrunc := (NumericalAnalysis.truncCircuit (2 ^ k) (n + m + 1) hnm_le).comp conv
  let fPass := (NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin (n + 1))).mapInput
    (fun i ↦ .inl (i, 2))
  let both := fPass.prod convTrunc
  let lowMul := (NumericalAnalysis.pointwiseMulCircuit (n + 1)).mapInput
    (Sum.map (fun r : Fin (n + 1) ↦ r) (fun r : Fin (n + 1) ↦ ⟨r.val, by omega⟩))
  let highPass := (NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin m)).mapInput
    (fun q : Fin m ↦ Sum.inr (⟨n + q.val + 1, by omega⟩ : Fin (n + m + 1)))
  (lowMul.prod highPass).comp both

/-- Exact gate count of `channelSubdivisionWithGammaCircuit n m hmn`. -/
theorem channelSubdivisionWithGammaCircuit_size (n m : ℕ) (hmn : m ≤ n) :
    (channelSubdivisionWithGammaCircuit n m hmn).size =
      2 * (n + 1) +
        (NumericalAnalysis.cyclicConvWithHatCircuit
          (NumericalAnalysis.fftPolyMulOrder n)).size := by
  dsimp only [channelSubdivisionWithGammaCircuit]
  simp only [NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.mapInput_size,
    NumericalAnalysis.ArithmeticCircuit.id_size, NumericalAnalysis.pointwiseMulCircuit_size,
    NumericalAnalysis.zeroPadCircuit_size, NumericalAnalysis.truncCircuit_size]
  ring

/-- Exact evaluation of `channelSubdivisionWithGammaCircuit n m hmn` for `s ≠ 0` and `m ≤ n`. -/
theorem channelSubdivisionWithGammaCircuit_eval {n m : ℕ} (hmn : m ≤ n)
    (c : ℝ) {s : ℝ} (hs : s ≠ 0) (w : ℕ → ℝ) :
    let k := NumericalAnalysis.fftPolyMulOrder n
    let aC : Fin (n + 1) → ℂ :=
      fun i ↦ (s : ℂ) ^ i.val * (c : ℂ) ^ i.val / (i.val.factorial : ℂ)
    let bC : Fin (n + 1) → ℂ :=
      fun j ↦ (s : ℂ) ^ j.val * (1 - (c : ℂ)) ^ j.val / (j.val.factorial : ℂ)
    let fC : Fin (n + 1) → ℂ := fun i ↦ (i.val.factorial : ℂ) / (s : ℂ) ^ i.val
    let bHat := (NumericalAnalysis.fftRadix2 k (NumericalAnalysis.stdRootOfUnity (2 ^ k))).eval
      ((NumericalAnalysis.zeroPadCircuit n (2 ^ k)).eval bC)
    let chEnv : (Fin (n + 1) × Fin 3) ⊕ (Fin (2 ^ k) ⊕ Fin (n + 1)) → ℂ :=
      Sum.elim (fun (i, q) ↦ if q.val = 0 then aC i else if q.val = 1 then bC i else fC i)
        (Sum.elim bHat (fun i : Fin (n + 1) ↦ (w i.val : ℂ)))
    (∀ r : Fin (n + 1),
      (channelSubdivisionWithGammaCircuit n m hmn).eval chEnv (.inl r) =
        ((scalarLeftControlPoint r.val c w : ℝ) : ℂ)) ∧
    (∀ q : Fin m,
      (channelSubdivisionWithGammaCircuit n m hmn).eval chEnv (.inr q) =
        ((scaledGamma n s c w (n + q.val + 1) : ℝ) : ℂ)) := by
  intro k aC bC fC bHat chEnv
  have hk_lt : 2 * n + 1 < 2 ^ k := NumericalAnalysis.lt_two_pow_fftPolyMulOrder n
  have hnm_le : n + m + 1 ≤ 2 ^ k := by omega
  let uC : Fin (n + 1) → ℂ := fun i ↦ aC i * (w i.val : ℂ)
  let wHat : NumericalAnalysis.ArithmeticCircuit ℂ
      ((Fin (n + 1) × Fin 3) ⊕ (Fin (2 ^ k) ⊕ Fin (n + 1))) (Fin (n + 1)) :=
    (NumericalAnalysis.pointwiseMulCircuit (n + 1)).mapInput
      (Sum.elim (fun i ↦ .inl (i, 0)) (fun i ↦ .inr (.inr i)))
  have huHat : wHat.eval chEnv = uC := by
    ext i; rw [NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
    have hp : (fun z : Fin (n + 1) ⊕ Fin (n + 1) ↦
        chEnv (Sum.elim (fun j : Fin (n + 1) ↦ Sum.inl (j, (0 : Fin 3)))
          (fun j : Fin (n + 1) ↦ Sum.inr (Sum.inr j)) z)) =
        Sum.elim aC (fun i ↦ (w i.val : ℂ)) := by ext (j | j) <;> rfl
    rw [NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun z ↦ congrFun hp z),
      NumericalAnalysis.pointwiseMulCircuit_eval]
  let conv := (NumericalAnalysis.cyclicConvWithHatCircuit k).comp
    (((NumericalAnalysis.zeroPadCircuit n (2 ^ k)).comp wHat).prod
      ((NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin (2 ^ k))).mapInput
        (fun idx ↦ .inr (.inl idx))))
  have hconv_gamma : ∀ r' : ℕ, (hr' : r' < 2 * n + 1) →
      conv.eval chEnv ⟨r', lt_trans hr' hk_lt⟩ = ((scaledGamma n s c w r' : ℝ) : ℂ) := by
    intro r' hr'; rw [NumericalAnalysis.ArithmeticCircuit.eval_comp]
    have hprod : (((NumericalAnalysis.zeroPadCircuit n (2 ^ k)).comp wHat).prod
        ((NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin (2 ^ k))).mapInput
          (fun idx ↦ .inr (.inl idx)))).eval chEnv =
        Sum.elim ((NumericalAnalysis.zeroPadCircuit n (2 ^ k)).eval uC) bHat := by
      ext (idx | idx)
      · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
          NumericalAnalysis.ArithmeticCircuit.eval_comp, huHat]; rfl
      · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
          NumericalAnalysis.ArithmeticCircuit.eval_mapInput,
          NumericalAnalysis.ArithmeticCircuit.eval_id]; rfl
    rw [hprod, NumericalAnalysis.cyclicConvWithHatCircuit_eval,
      zeroPad_conv_sum hk_lt uC bC hr', scaledGamma_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hin : i ≤ n <;> by_cases hrin : r' - i ≤ n
    · rw [dite_eq_left hin, dite_eq_left hrin, scaledAlpha_apply, scaledBeta_apply,
        unscaledAlpha_of_le hin c w, unscaledBeta_of_le hrin c]
      simp only [uC, aC, bC, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]; ring
    · rw [dite_eq_right hrin, mul_zero, scaledBeta_apply, unscaledBeta_of_gt (by omega) c,
        mul_zero, mul_zero, Complex.ofReal_zero]
    · rw [dite_eq_right hin, zero_mul, scaledAlpha_apply,
        unscaledAlpha_of_gt (by omega) c w, mul_zero, zero_mul, Complex.ofReal_zero]
    · rw [dite_eq_right hin, zero_mul, scaledAlpha_apply,
        unscaledAlpha_of_gt (by omega) c w, mul_zero, zero_mul, Complex.ofReal_zero]
  let convTrunc := (NumericalAnalysis.truncCircuit (2 ^ k) (n + m + 1) hnm_le).comp conv
  let fPass : NumericalAnalysis.ArithmeticCircuit ℂ
      ((Fin (n + 1) × Fin 3) ⊕ (Fin (2 ^ k) ⊕ Fin (n + 1))) (Fin (n + 1)) :=
    (NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin (n + 1))).mapInput (fun i ↦ .inl (i, 2))
  let both := fPass.prod convTrunc
  have hboth : both.eval chEnv = Sum.elim fC (fun idx : Fin (n + m + 1) ↦
      conv.eval chEnv ⟨idx.val, lt_of_lt_of_le idx.isLt hnm_le⟩) := by
    ext (i | idx)
    · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_mapInput,
        NumericalAnalysis.ArithmeticCircuit.eval_id]; rfl
    · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
        NumericalAnalysis.ArithmeticCircuit.eval_comp, NumericalAnalysis.truncCircuit_eval]; rfl
  refine ⟨fun r ↦ ?_, fun q ↦ ?_⟩
  · dsimp only [channelSubdivisionWithGammaCircuit]
    rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, hboth,
      NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
      NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
    have hp : (fun z : Fin (n + 1) ⊕ Fin (n + 1) ↦
        Sum.elim fC (fun idx : Fin (n + m + 1) ↦
          conv.eval chEnv ⟨idx.val, lt_of_lt_of_le idx.isLt hnm_le⟩)
          (Sum.map (fun r' : Fin (n + 1) ↦ r')
            (fun r' : Fin (n + 1) ↦ (⟨r'.val, by omega⟩ : Fin (n + m + 1))) z)) =
        Sum.elim fC (fun r' : Fin (n + 1) ↦
          conv.eval chEnv ⟨r'.val, lt_trans (by omega) hk_lt⟩) := by ext (r' | r') <;> rfl
    rw [NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun z ↦ congrFun hp z),
      NumericalAnalysis.pointwiseMulCircuit_eval, hconv_gamma r.val (by omega),
      scalarLeftControlPoint_eq_inv_pow_mul_factorial_mul_scaledGamma hs
        (Nat.lt_succ_iff.mp r.isLt) c w]
    simp only [fC, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_natCast]; ring
  · dsimp only [channelSubdivisionWithGammaCircuit]
    rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, hboth,
      NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
      NumericalAnalysis.ArithmeticCircuit.eval_mapInput,
      NumericalAnalysis.ArithmeticCircuit.eval_id]
    exact hconv_gamma (n + q.val + 1) (by omega)

/-- Complex multi-channel subdivision circuit executing `subdivisionPrefixCircuit` and the
radix-2 FFT of `b` once, sharing them across `K` channels, and also exposing the final prefix
triple `(a_n, b_n, f_n)` (`0` extra gates). -/
noncomputable def batchSubdivisionWithGammaAndPrefixComplexCircuit (K n m : ℕ) (hmn : m ≤ n) :
    NumericalAnalysis.ArithmeticCircuit ℂ
      ((Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1)))
      ((Fin K × (Fin (n + 1) ⊕ Fin m)) ⊕ Fin 3) :=
  let k := NumericalAnalysis.fftPolyMulOrder n
  let pref := (subdivisionPrefixCircuit n).mapInput
    (Sum.inl : Unit ⊕ Unit → (Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1)))
  let shared1 := pref.prod
    ((NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin K × Fin (n + 1))).mapInput Sum.inr)
  let bFFTCircuit :=
    ((NumericalAnalysis.fftRadix2 k (NumericalAnalysis.stdRootOfUnity (2 ^ k))).comp
      (NumericalAnalysis.zeroPadCircuit n (2 ^ k))).mapInput (fun j ↦ .inl (j, 1))
  let shared2 :=
    ((NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin (n + 1) × Fin 3)).mapInput Sum.inl).prod
      (bFFTCircuit.prod
        ((NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin K × Fin (n + 1))).mapInput Sum.inr))
  let channels :=
    NumericalAnalysis.ArithmeticCircuit.finPi K (fun ch : Fin K ↦
      (channelSubdivisionWithGammaCircuit n m hmn).mapInput
        (Sum.map (fun x ↦ x) (Sum.map (fun x ↦ x) (fun i ↦ (ch, i)))))
  let prefLast := (NumericalAnalysis.ArithmeticCircuit.id ℂ (Fin 3)).mapInput
    (fun q : Fin 3 ↦ Sum.inl (Fin.last n, q))
  (channels.prod prefLast).comp (shared2.comp shared1)

/-- Exact gate count of `batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn`. -/
theorem batchSubdivisionWithGammaAndPrefixComplexCircuit_size (K n m : ℕ) (hmn : m ≤ n) :
    (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).size =
      (3 + 6 * n) +
        (NumericalAnalysis.fftRadix2 (NumericalAnalysis.fftPolyMulOrder n)
          (NumericalAnalysis.stdRootOfUnity (2 ^ NumericalAnalysis.fftPolyMulOrder n))).size +
        K * (2 * (n + 1) +
          (NumericalAnalysis.cyclicConvWithHatCircuit
            (NumericalAnalysis.fftPolyMulOrder n)).size) := by
  dsimp only [batchSubdivisionWithGammaAndPrefixComplexCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.finPi_size]
  simp only [NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.mapInput_size,
    NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.id_size, NumericalAnalysis.zeroPadCircuit_size,
    subdivisionPrefixCircuit_size, channelSubdivisionWithGammaCircuit_size,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Exact evaluation of `batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn` for `s ≠ 0`
and `m ≤ n`. -/
theorem batchSubdivisionWithGammaAndPrefixComplexCircuit_eval
    {K n m : ℕ} (hmn : m ≤ n) (c : ℝ) {s : ℝ} (hs : s ≠ 0) (w : Fin K → ℕ → ℝ) :
    let cenv : (Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1)) → ℂ :=
      Sum.elim (Sum.elim (fun _ ↦ (c : ℂ)) (fun _ ↦ (s : ℂ)))
        (fun p ↦ (w p.1 p.2.val : ℂ))
    (∀ (ch : Fin K) (r : Fin (n + 1)),
      (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).eval cenv
        (.inl (ch, .inl r)) = ((scalarLeftControlPoint r.val c (w ch) : ℝ) : ℂ)) ∧
    (∀ (ch : Fin K) (q : Fin m),
      (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).eval cenv
        (.inl (ch, .inr q)) = ((scaledGamma n s c (w ch) (n + q.val + 1) : ℝ) : ℂ)) ∧
    (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).eval cenv (.inr 0) =
      (s : ℂ) ^ n * (c : ℂ) ^ n / (n.factorial : ℂ) ∧
    (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).eval cenv (.inr 1) =
      (s : ℂ) ^ n * (1 - (c : ℂ)) ^ n / (n.factorial : ℂ) ∧
    (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).eval cenv (.inr 2) =
      (n.factorial : ℂ) / (s : ℂ) ^ n := by
  intro cenv
  let k := NumericalAnalysis.fftPolyMulOrder n
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  let aC : Fin (n + 1) → ℂ := fun i ↦ (s : ℂ) ^ i.val * (c : ℂ) ^ i.val / (i.val.factorial : ℂ)
  let bC : Fin (n + 1) → ℂ :=
    fun j ↦ (s : ℂ) ^ j.val * (1 - (c : ℂ)) ^ j.val / (j.val.factorial : ℂ)
  let fC : Fin (n + 1) → ℂ := fun i ↦ (i.val.factorial : ℂ) / (s : ℂ) ^ i.val
  let bHat := (NumericalAnalysis.fftRadix2 k (NumericalAnalysis.stdRootOfUnity (2 ^ k))).eval
    ((NumericalAnalysis.zeroPadCircuit n (2 ^ k)).eval bC)
  have hpref :
      (subdivisionPrefixCircuit n).eval (fun u : Unit ⊕ Unit ↦ cenv (.inl u)) =
        fun (i, q) ↦ if q.val = 0 then aC i else if q.val = 1 then bC i else fC i := by
    ext ⟨i, q⟩
    have hinl : (fun u : Unit ⊕ Unit ↦ cenv (.inl u)) =
        Sum.elim (fun _ ↦ (c : ℂ)) (fun _ ↦ (s : ℂ)) := by ext (⟨⟩ | ⟨⟩) <;> rfl
    rw [NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun u ↦ congrFun hinl u)]
    obtain ⟨h0, h1, h2⟩ := subdivisionPrefixCircuit_eval n (c : ℂ) (s : ℂ) hsC i
    fin_cases q <;> assumption
  have hch_eq : ∀ ch out,
      (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).eval cenv (.inl (ch, out)) =
        (channelSubdivisionWithGammaCircuit n m hmn).eval
          (Sum.elim (fun (i, q) ↦ if q.val = 0 then aC i else if q.val = 1 then bC i else fC i)
            (Sum.elim bHat (fun i : Fin (n + 1) ↦ (w ch i.val : ℂ)))) out := by
    intro ch out; dsimp only [batchSubdivisionWithGammaAndPrefixComplexCircuit]
    rw [NumericalAnalysis.ArithmeticCircuit.eval_comp,
      NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
      NumericalAnalysis.ArithmeticCircuit.eval_finPi,
      NumericalAnalysis.ArithmeticCircuit.eval_mapInput]
    refine NumericalAnalysis.ArithmeticCircuit.eval_congr_env
      (channelSubdivisionWithGammaCircuit n m hmn) (fun x ↦ ?_) out
    rcases x with ⟨i, q⟩ | (idx | i)
    · simp [NumericalAnalysis.ArithmeticCircuit.eval_comp, hpref]
    · simp only [Sum.map_inr, Sum.map_inl, NumericalAnalysis.ArithmeticCircuit.eval_comp,
        NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
        NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_mapInput, hpref]; rfl
    · simp [NumericalAnalysis.ArithmeticCircuit.eval_comp, cenv]
  have hprefix_out : ∀ q : Fin 3,
      (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).eval cenv (.inr q) =
        if q.val = 0 then aC (Fin.last n) else if q.val = 1 then bC (Fin.last n)
        else fC (Fin.last n) := by
    intro q; dsimp only [batchSubdivisionWithGammaAndPrefixComplexCircuit]
    rw [NumericalAnalysis.ArithmeticCircuit.eval_comp,
      NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
      NumericalAnalysis.ArithmeticCircuit.eval_mapInput,
      NumericalAnalysis.ArithmeticCircuit.eval_id,
      NumericalAnalysis.ArithmeticCircuit.eval_comp,
      NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
      NumericalAnalysis.ArithmeticCircuit.eval_mapInput,
      NumericalAnalysis.ArithmeticCircuit.eval_id,
      NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
      NumericalAnalysis.ArithmeticCircuit.eval_mapInput, hpref]
  refine ⟨fun ch r ↦ ?_, fun ch q ↦ ?_, ?_, ?_, ?_⟩
  · rw [hch_eq ch (.inl r)]; exact (channelSubdivisionWithGammaCircuit_eval hmn c hs (w ch)).1 r
  · rw [hch_eq ch (.inr q)]; exact (channelSubdivisionWithGammaCircuit_eval hmn c hs (w ch)).2 q
  · simpa [aC] using hprefix_out 0
  · simpa [bC] using hprefix_out 1
  · simpa [fC] using hprefix_out 2

/-- Complex multi-channel subdivision circuit executing `subdivisionPrefixCircuit` and the
radix-2 FFT of `b` once and sharing them across `K` channel convolution circuits (`m ≤ n`). -/
noncomputable def batchSubdivisionWithGammaComplexCircuit (K n m : ℕ) (hmn : m ≤ n) :
    NumericalAnalysis.ArithmeticCircuit ℂ
      ((Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1))) (Fin K × (Fin (n + 1) ⊕ Fin m)) :=
  (batchSubdivisionWithGammaAndPrefixComplexCircuit K n m hmn).reindexOutput Sum.inl

/-- Exact gate count of `batchSubdivisionWithGammaComplexCircuit K n m hmn`. -/
theorem batchSubdivisionWithGammaComplexCircuit_size (K n m : ℕ) (hmn : m ≤ n) :
    (batchSubdivisionWithGammaComplexCircuit K n m hmn).size =
      (3 + 6 * n) +
        (NumericalAnalysis.fftRadix2 (NumericalAnalysis.fftPolyMulOrder n)
          (NumericalAnalysis.stdRootOfUnity (2 ^ NumericalAnalysis.fftPolyMulOrder n))).size +
        K * (2 * (n + 1) +
          (NumericalAnalysis.cyclicConvWithHatCircuit
            (NumericalAnalysis.fftPolyMulOrder n)).size) :=
  batchSubdivisionWithGammaAndPrefixComplexCircuit_size K n m hmn

/-- Exact evaluation of `batchSubdivisionWithGammaComplexCircuit K n m hmn` for `s ≠ 0` and
`m ≤ n`. -/
theorem batchSubdivisionWithGammaComplexCircuit_eval {K n m : ℕ} (hmn : m ≤ n)
    (c : ℝ) {s : ℝ} (hs : s ≠ 0) (w : Fin K → ℕ → ℝ) (ch : Fin K) :
    let cenv : (Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1)) → ℂ :=
      Sum.elim (Sum.elim (fun _ ↦ (c : ℂ)) (fun _ ↦ (s : ℂ)))
        (fun p ↦ (w p.1 p.2.val : ℂ))
    (∀ r : Fin (n + 1),
      (batchSubdivisionWithGammaComplexCircuit K n m hmn).eval cenv (ch, .inl r) =
        ((scalarLeftControlPoint r.val c (w ch) : ℝ) : ℂ)) ∧
    (∀ q : Fin m,
      (batchSubdivisionWithGammaComplexCircuit K n m hmn).eval cenv (ch, .inr q) =
        ((scaledGamma n s c (w ch) (n + q.val + 1) : ℝ) : ℂ)) := by
  intro cenv
  refine ⟨fun r ↦ ?_, fun q ↦ ?_⟩
  · rw [batchSubdivisionWithGammaComplexCircuit,
      NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput]
    exact (batchSubdivisionWithGammaAndPrefixComplexCircuit_eval hmn c hs w).1 ch r
  · rw [batchSubdivisionWithGammaComplexCircuit,
      NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput]
    exact (batchSubdivisionWithGammaAndPrefixComplexCircuit_eval hmn c hs w).2.1 ch q

end Papers.arxiv_2509_15691
