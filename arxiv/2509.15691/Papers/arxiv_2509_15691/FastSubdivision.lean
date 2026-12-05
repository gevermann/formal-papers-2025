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
public import Papers.arxiv_2509_15691.DeCasteljauCircuit
public import Papers.arxiv_2509_15691.SharedSubdivisionCircuit
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast FFT-Based Subdivision of Polynomial Bézier Curves

Formalization under standard Lean axioms of the straight-line arithmetic circuits and
`O(d n log n)` gate complexity for polynomial Bézier curve subdivision from Sections 3 and 4 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), building on
`Papers/arxiv_2509_15691/ConvolutionReduction.lean`,
`Papers/arxiv_2509_15691/DeCasteljauCircuit.lean`, and
`Papers/arxiv_2509_15691/SharedSubdivisionCircuit.lean` (re-exported via `public import`):

1. **Prefix recurrence and shared-FFT multi-channel circuits** (re-exported from
   `Papers.arxiv_2509_15691.SharedSubdivisionCircuit`):
   `iterTableCircuit`, `prefixInitCircuit`, `prefixStepCircuit`,
   `subdivisionPrefixCircuit`, `subdivisionPrefixCircuit_size`, `subdivisionPrefixCircuit_eval`,
   `channelSubdivisionWithGammaCircuit`, `channelSubdivisionWithGammaCircuit_size`,
   `channelSubdivisionWithGammaCircuit_eval`,
   `batchSubdivisionWithGammaAndPrefixComplexCircuit`,
   `batchSubdivisionWithGammaAndPrefixComplexCircuit_size`,
   `batchSubdivisionWithGammaAndPrefixComplexCircuit_eval`,
   `batchSubdivisionWithGammaComplexCircuit`, `batchSubdivisionWithGammaComplexCircuit_size`,
   `batchSubdivisionWithGammaComplexCircuit_eval`.
2. **Multi-channel scaled subdivision circuits**:
   `batchScaledSubdivisionComplexCircuit`, `batchScaledSubdivisionCircuit`,
   `batchScaledSubdivisionCircuit_size_zero`, `batchScaledSubdivisionCircuit_size_succ`,
   `batchScaledSubdivisionEnv`, `batchScaledSubdivisionEnv_inl_inl`,
   `batchScaledSubdivisionEnv_inl_inr`, `batchScaledSubdivisionEnv_inr`,
   `batchScaledSubdivisionCircuit_eval`, `batchScaledSubdivisionCircuit_size_le`,
   `batchScaledSubdivisionCircuit_size_bound_all`, `batchScaledSubdivisionCircuit_size_bound`.
3. **Scaled and unscaled `O(d n log n)` left-segment Bézier subdivision circuits (Algorithm 4.1)**:
   `fastSubdivisionScaledEnv`, `fastSubdivisionScaledEnv_inl_inl`,
   `fastSubdivisionScaledEnv_inl_inr`, `fastSubdivisionScaledEnv_inr`,
   `fastSubdivisionScaledCircuit`, `fastSubdivisionScaledCircuit_def`,
   `fastSubdivisionScaledCircuit_size`, `fastSubdivisionScaledCircuit_eval`,
   `fastSubdivisionScaledCircuit_size_bound_all`, `fastSubdivisionScaledCircuit_size_bound`,
   `fastSubdivisionScaledCircuit_isBigO`,
   `fastSubdivisionUnscaledCircuit`, `fastSubdivisionUnscaledCircuit_size`,
   `fastSubdivisionUnscaledCircuit_eval`, `fastSubdivisionUnscaledCircuit_size_bound_all`,
   `fastSubdivisionUnscaledCircuit_size_bound`, `fastSubdivisionUnscaledCircuit_isBigO`,
   `fastBezierSubdivision_exists`.
4. **Scaled and unscaled `O(d n log n)` both-segments Bézier subdivision circuits (Algorithm 4.2,
   Remark 4.2)**:
   `fastBothSubdivisionScaledCircuit`, `fastBothSubdivisionScaledCircuit_size_zero`,
   `fastBothSubdivisionScaledCircuit_size_succ`, `fastBothSubdivisionScaledCircuit_eval_left`,
   `fastBothSubdivisionScaledCircuit_eval_right`, `fastBothSubdivisionScaledCircuit_size_le`,
   `fastBothSubdivisionScaledCircuit_size_bound_all`,
   `fastBothSubdivisionScaledCircuit_size_bound`, `fastBothSubdivisionScaledCircuit_isBigO`,
   `fastBothSubdivisionUnscaledCircuit`, `fastBothSubdivisionUnscaledCircuit_size`,
   `fastBothSubdivisionUnscaledCircuit_eval_left`,
   `fastBothSubdivisionUnscaledCircuit_eval_right`,
   `fastBothSubdivisionUnscaledCircuit_size_bound_all`,
   `fastBothSubdivisionUnscaledCircuit_size_bound`, `fastBothSubdivisionUnscaledCircuit_isBigO`,
   `fastBezierBothSubdivision_exists`.

## Main declarations

- `Papers.arxiv_2509_15691.batchScaledSubdivisionCircuit`,
  `Papers.arxiv_2509_15691.batchScaledSubdivisionCircuit_eval`,
  `Papers.arxiv_2509_15691.batchScaledSubdivisionCircuit_size_bound`
- `Papers.arxiv_2509_15691.fastSubdivisionScaledCircuit`,
  `Papers.arxiv_2509_15691.fastSubdivisionScaledCircuit_eval`,
  `Papers.arxiv_2509_15691.fastSubdivisionScaledCircuit_isBigO`,
  `Papers.arxiv_2509_15691.fastSubdivisionUnscaledCircuit`,
  `Papers.arxiv_2509_15691.fastSubdivisionUnscaledCircuit_eval`,
  `Papers.arxiv_2509_15691.fastSubdivisionUnscaledCircuit_isBigO`,
  `Papers.arxiv_2509_15691.fastBezierSubdivision_exists`
- `Papers.arxiv_2509_15691.fastBothSubdivisionScaledCircuit`,
  `Papers.arxiv_2509_15691.fastBothSubdivisionScaledCircuit_eval_left`,
  `Papers.arxiv_2509_15691.fastBothSubdivisionScaledCircuit_eval_right`,
  `Papers.arxiv_2509_15691.fastBothSubdivisionScaledCircuit_isBigO`,
  `Papers.arxiv_2509_15691.fastBothSubdivisionUnscaledCircuit`,
  `Papers.arxiv_2509_15691.fastBothSubdivisionUnscaledCircuit_eval_left`,
  `Papers.arxiv_2509_15691.fastBothSubdivisionUnscaledCircuit_eval_right`,
  `Papers.arxiv_2509_15691.fastBothSubdivisionUnscaledCircuit_isBigO`,
  `Papers.arxiv_2509_15691.fastBezierBothSubdivision_exists`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Problem 2.1, Theorem 3.1, Section 3, Remark 3.3, Section 4, Algorithm 4.1 (`FastSubdivisionBC-L`):
  multi-channel scaled subdivision circuits (`batchScaledSubdivisionCircuit`) and `O(d n log n)`
  left-subdivision circuits (`fastSubdivisionScaledCircuit`, `fastSubdivisionUnscaledCircuit`,
  `fastBezierSubdivision_exists`), building on `SharedSubdivisionCircuit`.
- Algorithm 4.2 (`FastSubdivisionBC-BOTH`), Remark 4.2:
  `O(d n log n)` both-segments subdivision circuits (`fastBothSubdivisionScaledCircuit`,
  `fastBothSubdivisionUnscaledCircuit`, `fastBezierBothSubdivision_exists`).
-/

@[expose] public section

namespace Papers.arxiv_2509_15691

/-- Complex multi-channel subdivision circuit for `K` channels and degree `n`. -/
noncomputable def batchScaledSubdivisionComplexCircuit (K n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℂ
      ((Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1)) :=
  (batchSubdivisionWithGammaComplexCircuit K n 0 (Nat.zero_le n)).reindexOutput
    (fun p : Fin K × Fin (n + 1) ↦ (p.1, .inl p.2))

/-- Multi-channel real straight-line arithmetic circuit computing
`scalarLeftControlPoint r.val c (w ch)` for all `K` channels `ch : Fin K` and degrees
`r : Fin (n + 1)` using a single shared radix-2 FFT for $b_n^s(x)$ (`0` gates when `K = 0`). -/
noncomputable def batchScaledSubdivisionCircuit :
    (K n : ℕ) →
      NumericalAnalysis.ArithmeticCircuit ℝ
        ((Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1))) (Fin K × Fin (n + 1))
  | 0, _ => { size := 0, gates := fun k ↦ Fin.elim0 k, outputs := fun p ↦ Fin.elim0 p.1 }
  | K + 1, n => (batchScaledSubdivisionComplexCircuit (K + 1) n).toReal

/-- Gate count of `batchScaledSubdivisionCircuit 0 n` is `0`. -/
@[simp, grind =]
theorem batchScaledSubdivisionCircuit_size_zero (n : ℕ) :
    (batchScaledSubdivisionCircuit 0 n).size = 0 := rfl

/-- Gate count of `batchScaledSubdivisionCircuit (K + 1) n` is
`11 * (batchScaledSubdivisionComplexCircuit (K + 1) n).size`. -/
theorem batchScaledSubdivisionCircuit_size_succ (K n : ℕ) :
    (batchScaledSubdivisionCircuit (K + 1) n).size =
      11 * (batchScaledSubdivisionComplexCircuit (K + 1) n).size := rfl

/-- Input wire assignment encoding `(c, s)` and `K` scalar control-point sequences
`w : Fin K → ℕ → ℝ` for `batchScaledSubdivisionCircuit`. -/
def batchScaledSubdivisionEnv {K n : ℕ} (c s : ℝ) (w : Fin K → ℕ → ℝ) :
    (Unit ⊕ Unit) ⊕ (Fin K × Fin (n + 1)) → ℝ
  | .inl (.inl ()) => c
  | .inl (.inr ()) => s
  | .inr (ch, i) => w ch i.val

/-- Evaluation of `batchScaledSubdivisionEnv` at `.inl (.inl ())` returns `c`. -/
@[simp, grind =]
theorem batchScaledSubdivisionEnv_inl_inl {K n : ℕ} (c s : ℝ) (w : Fin K → ℕ → ℝ) :
    batchScaledSubdivisionEnv (n := n) c s w (.inl (.inl ())) = c := rfl

/-- Evaluation of `batchScaledSubdivisionEnv` at `.inl (.inr ())` returns `s`. -/
@[simp, grind =]
theorem batchScaledSubdivisionEnv_inl_inr {K n : ℕ} (c s : ℝ) (w : Fin K → ℕ → ℝ) :
    batchScaledSubdivisionEnv (n := n) c s w (.inl (.inr ())) = s := rfl

/-- Evaluation of `batchScaledSubdivisionEnv` at `.inr (ch, i)` returns `w ch i.val`. -/
@[simp, grind =]
theorem batchScaledSubdivisionEnv_inr {K n : ℕ} (c s : ℝ) (w : Fin K → ℕ → ℝ)
    (ch : Fin K) (i : Fin (n + 1)) :
    batchScaledSubdivisionEnv (n := n) c s w (.inr (ch, i)) = w ch i.val := rfl

/-- Exact evaluation of `batchScaledSubdivisionCircuit K n` for all `c : ℝ`, `s ≠ 0`,
`w : Fin K → ℕ → ℝ`, `ch : Fin K`, and `r : Fin (n + 1)`. -/
theorem batchScaledSubdivisionCircuit_eval {K n : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (w : Fin K → ℕ → ℝ) (ch : Fin K) (r : Fin (n + 1)) :
    (batchScaledSubdivisionCircuit K n).eval (batchScaledSubdivisionEnv (n := n) c s w) (ch, r) =
      scalarLeftControlPoint r.val c (w ch) := by
  cases K with
  | zero => exact Fin.elim0 ch
  | succ K' =>
    rw [batchScaledSubdivisionCircuit]
    refine NumericalAnalysis.ArithmeticCircuit.eval_toReal_of_eq_ofReal
      (batchScaledSubdivisionComplexCircuit (K' + 1) n)
      (batchScaledSubdivisionEnv (n := n) c s w) (ch, r) ?_
    rw [batchScaledSubdivisionComplexCircuit,
      NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput]
    have henv :
        (fun x : (Unit ⊕ Unit) ⊕ (Fin (K' + 1) × Fin (n + 1)) ↦
          (batchScaledSubdivisionEnv (n := n) c s w x : ℂ)) =
          Sum.elim (Sum.elim (fun _ ↦ (c : ℂ)) (fun _ ↦ (s : ℂ)))
            (fun p ↦ (w p.1 p.2.val : ℂ)) := by
      ext x; rcases x with (u | u) | ⟨ch', i⟩
      · cases u; rfl
      · cases u; rfl
      · rfl
    rw [NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun henv x)]
    exact (batchSubdivisionWithGammaComplexCircuit_eval (Nat.zero_le n) c hs w ch).1 r

private theorem batchWithGamma_size_le (K' n m : ℕ) (hmn : m ≤ n) :
    11 * (batchSubdivisionWithGammaAndPrefixComplexCircuit (K' + 1) n m hmn).size ≤
      209 * (K' + 1) * NumericalAnalysis.fftPolyMulOrder n *
        2 ^ NumericalAnalysis.fftPolyMulOrder n := by
  set k := NumericalAnalysis.fftPolyMulOrder n
  have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
  have hk_lt : 2 * n + 1 < 2 ^ k := NumericalAnalysis.lt_two_pow_fftPolyMulOrder n
  have hpref_le : 3 + 6 * n ≤ 6 * 2 ^ k := by
    cases n with
    | zero => have := Nat.two_pow_pos k; omega
    | succ m' => omega
  have hfft_le :
      (NumericalAnalysis.fftRadix2 k (NumericalAnalysis.stdRootOfUnity (2 ^ k))).size ≤
        3 * k * 2 ^ k := NumericalAnalysis.fftRadix2_size_le k _
  have hconv_le : (NumericalAnalysis.cyclicConvWithHatCircuit k).size ≤ (6 * k + 2) * 2 ^ k :=
    NumericalAnalysis.cyclicConvWithHatCircuit_size k
  have hchan_le :
      2 * (n + 1) + (NumericalAnalysis.cyclicConvWithHatCircuit k).size ≤ 10 * k * 2 ^ k := by
    calc
      2 * (n + 1) + (NumericalAnalysis.cyclicConvWithHatCircuit k).size
        ≤ 2 * 2 ^ k + (6 * k + 2) * 2 ^ k := by gcongr; omega
      _ = (6 * k + 4) * 2 ^ k := by ring
      _ ≤ (6 * k + 4 * k) * 2 ^ k := by gcongr; omega
      _ = 10 * k * 2 ^ k := by ring
  have h9 : 9 * k * 2 ^ k ≤ (K' + 1) * (9 * k * 2 ^ k) :=
    calc
      9 * k * 2 ^ k = 1 * (9 * k * 2 ^ k) := (one_mul _).symm
      _ ≤ (K' + 1) * (9 * k * 2 ^ k) := Nat.mul_le_mul_right _ (Nat.succ_pos K')
  have hcomplex :
      (batchSubdivisionWithGammaAndPrefixComplexCircuit (K' + 1) n m hmn).size ≤
        19 * (K' + 1) * k * 2 ^ k := by
    rw [batchSubdivisionWithGammaAndPrefixComplexCircuit_size]
    calc
      (3 + 6 * n) +
          (NumericalAnalysis.fftRadix2 k (NumericalAnalysis.stdRootOfUnity (2 ^ k))).size +
          (K' + 1) * (2 * (n + 1) + (NumericalAnalysis.cyclicConvWithHatCircuit k).size)
        ≤ 6 * 2 ^ k + 3 * k * 2 ^ k + (K' + 1) * (10 * k * 2 ^ k) := by gcongr
      _ ≤ 6 * (k * 2 ^ k) + 3 * k * 2 ^ k + (K' + 1) * (10 * k * 2 ^ k) := by
        gcongr; exact Nat.le_mul_of_pos_left _ hk1
      _ = 9 * k * 2 ^ k + (K' + 1) * (10 * k * 2 ^ k) := by ring
      _ ≤ (K' + 1) * (9 * k * 2 ^ k) + (K' + 1) * (10 * k * 2 ^ k) := Nat.add_le_add_right h9 _
      _ = 19 * (K' + 1) * k * 2 ^ k := by ring
  calc
    11 * (batchSubdivisionWithGammaAndPrefixComplexCircuit (K' + 1) n m hmn).size
      ≤ 11 * (19 * (K' + 1) * k * 2 ^ k) := Nat.mul_le_mul_left 11 hcomplex
    _ = 209 * (K' + 1) * k * 2 ^ k := by ring

/-- Exact `O(K * fftPolyMulOrder n * 2 ^ fftPolyMulOrder n)` gate-count bound for
`batchScaledSubdivisionCircuit K n`. -/
theorem batchScaledSubdivisionCircuit_size_le (K n : ℕ) :
    (batchScaledSubdivisionCircuit K n).size ≤
      209 * K * NumericalAnalysis.fftPolyMulOrder n * 2 ^ NumericalAnalysis.fftPolyMulOrder n := by
  cases K with
  | zero => simp
  | succ K' => exact batchWithGamma_size_le K' n 0 (Nat.zero_le n)

private theorem clog_two_pow_bounds (n : ℕ) :
    (NumericalAnalysis.fftPolyMulOrder n : ℝ) * (2 : ℝ) ^ NumericalAnalysis.fftPolyMulOrder n ≤
      (12 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ∧
    (2 ≤ n →
      (NumericalAnalysis.fftPolyMulOrder n : ℝ) * (2 : ℝ) ^ NumericalAnalysis.fftPolyMulOrder n ≤
        (48 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set k := NumericalAnalysis.fftPolyMulOrder n
  have h2pow_real : (2 : ℝ) ^ k ≤ 4 * ((n : ℝ) + 2) := by
    exact_mod_cast le_of_lt (lt_of_lt_of_le (NumericalAnalysis.two_pow_fftPolyMulOrder_lt n)
      (by omega))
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
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlogn2_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hall : (k : ℝ) * (2 : ℝ) ^ k ≤
      (12 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    calc
      (k : ℝ) * (2 : ℝ) ^ k
        ≤ ((3 / Real.log 2) * Real.log ((n : ℝ) + 2)) * (4 * ((n : ℝ) + 2)) := by gcongr
      _ = (12 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring
  refine ⟨hall, fun hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlin : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by linarith
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h1; simpa using h1
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  calc
    (k : ℝ) * (2 : ℝ) ^ k ≤ (12 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := hall
    _ ≤ (12 / Real.log 2) * (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) := by gcongr
    _ = (48 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) := by ring

private theorem circuit_size_log_bounds (A : ℕ) (hA : 0 < A) (f : ℕ → ℕ → ℕ)
    (hf : ∀ K n : ℕ,
      f K n ≤ A * K * NumericalAnalysis.fftPolyMulOrder n *
        2 ^ NumericalAnalysis.fftPolyMulOrder n) :
    (∃ C > 0, ∀ K n : ℕ,
      (f K n : ℝ) ≤ C * (K : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ∧
    (∃ C > 0, ∀ K n : ℕ, 2 ≤ n →
      (f K n : ℝ) ≤ C * (K : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hcast : ∀ K n : ℕ, (f K n : ℝ) ≤ (A : ℝ) * (K : ℝ) *
      ((NumericalAnalysis.fftPolyMulOrder n : ℝ) *
        (2 : ℝ) ^ NumericalAnalysis.fftPolyMulOrder n) := fun K n ↦ by
    have hnat : f K n ≤ A * K * (NumericalAnalysis.fftPolyMulOrder n *
        2 ^ NumericalAnalysis.fftPolyMulOrder n) := by
      simpa [mul_assoc] using hf K n
    exact_mod_cast hnat
  refine ⟨⟨12 * (A : ℝ) / Real.log 2, by positivity, fun K n ↦ ?_⟩,
    ⟨48 * (A : ℝ) / Real.log 2, by positivity, fun K n hn ↦ ?_⟩⟩
  · calc
      (f K n : ℝ) ≤ (A : ℝ) * (K : ℝ) *
          ((NumericalAnalysis.fftPolyMulOrder n : ℝ) *
            (2 : ℝ) ^ NumericalAnalysis.fftPolyMulOrder n) := hcast K n
      _ ≤ (A : ℝ) * (K : ℝ) * ((12 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (clog_two_pow_bounds n).1 (by positivity)
      _ = (12 * (A : ℝ) / Real.log 2) * (K : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
          ring
  · calc
      (f K n : ℝ) ≤ (A : ℝ) * (K : ℝ) *
          ((NumericalAnalysis.fftPolyMulOrder n : ℝ) *
            (2 : ℝ) ^ NumericalAnalysis.fftPolyMulOrder n) := hcast K n
      _ ≤ (A : ℝ) * (K : ℝ) * ((48 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left ((clog_two_pow_bounds n).2 hn) (by positivity)
      _ = (48 * (A : ℝ) / Real.log 2) * (K : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Explicit `O(K (n + 2) log (n + 2))` circuit size bound for `batchScaledSubdivisionCircuit K n`
valid for all `K n : ℕ`. -/
theorem batchScaledSubdivisionCircuit_size_bound_all :
    ∃ C > 0, ∀ K n : ℕ,
      ((batchScaledSubdivisionCircuit K n).size : ℝ) ≤
        C * (K : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
  (circuit_size_log_bounds 209 (by decide) _ batchScaledSubdivisionCircuit_size_le).1

/-- Explicit `O(K n log n)` circuit size bound for `batchScaledSubdivisionCircuit K n` valid for
all `K : ℕ` and `n ≥ 2`. -/
theorem batchScaledSubdivisionCircuit_size_bound :
    ∃ C > 0, ∀ K n : ℕ, 2 ≤ n →
      ((batchScaledSubdivisionCircuit K n).size : ℝ) ≤
        C * (K : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
  (circuit_size_log_bounds 209 (by decide) _ batchScaledSubdivisionCircuit_size_le).2

/-- Input wire assignment encoding subdivision parameter `c : ℝ`, scaling factor `s : ℝ`, and
control points `W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)` for `fastSubdivisionScaledCircuit`. -/
def fastSubdivisionScaledEnv {d n : ℕ} (c s : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    (Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin d) → ℝ
  | .inl (.inl ()) => c
  | .inl (.inr ()) => s
  | .inr (i, j) => W i j

/-- Evaluation of `fastSubdivisionScaledEnv` at `.inl (.inl ())` returns `c`. -/
@[simp, grind =]
theorem fastSubdivisionScaledEnv_inl_inl {d n : ℕ} (c s : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    fastSubdivisionScaledEnv c s W (.inl (.inl ())) = c := rfl

/-- Evaluation of `fastSubdivisionScaledEnv` at `.inl (.inr ())` returns `s`. -/
@[simp, grind =]
theorem fastSubdivisionScaledEnv_inl_inr {d n : ℕ} (c s : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    fastSubdivisionScaledEnv c s W (.inl (.inr ())) = s := rfl

/-- Evaluation of `fastSubdivisionScaledEnv` at `.inr (i, j)` returns `W i j`. -/
@[simp, grind =]
theorem fastSubdivisionScaledEnv_inr {d n : ℕ} (c s : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (n + 1)) (j : Fin d) :
    fastSubdivisionScaledEnv c s W (.inr (i, j)) = W i j := rfl

/-- Scaled FFT-based real arithmetic circuit (`FastSubdivisionBC-L`) computing all left
subdivision control points `leftSubdivisionControlPoints n c W` of a degree-`n` Bézier curve in
`ℝ^d` in `O(d n log n)` gates. -/
noncomputable def fastSubdivisionScaledCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin d)) (Fin (n + 1) × Fin d) :=
  ((batchScaledSubdivisionCircuit d n).mapInput (Sum.map (fun x ↦ x) Prod.swap)).reindexOutput
    Prod.swap

/-- Definitional unfolding of `fastSubdivisionScaledCircuit`. -/
theorem fastSubdivisionScaledCircuit_def (d n : ℕ) :
    fastSubdivisionScaledCircuit d n =
      ((batchScaledSubdivisionCircuit d n).mapInput (Sum.map (fun x ↦ x) Prod.swap)).reindexOutput
        Prod.swap := rfl

/-- `fastSubdivisionScaledCircuit d n` has the same gate count as
`batchScaledSubdivisionCircuit d n`. -/
@[simp, grind =]
theorem fastSubdivisionScaledCircuit_size (d n : ℕ) :
    (fastSubdivisionScaledCircuit d n).size = (batchScaledSubdivisionCircuit d n).size := rfl

/-- Exact evaluation of `fastSubdivisionScaledCircuit d n` for any `c : ℝ`, `s ≠ 0`, and control
points `W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem fastSubdivisionScaledCircuit_eval {d n : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (fastSubdivisionScaledCircuit d n).eval (fastSubdivisionScaledEnv c s W) (k, j) =
      (leftSubdivisionControlPoints n c W k) j := by
  let w : Fin d → ℕ → ℝ := fun j' i ↦ if hi : i < n + 1 then W ⟨i, hi⟩ j' else 0
  have henv :
      (fun x : (Unit ⊕ Unit) ⊕ (Fin d × Fin (n + 1)) ↦
        fastSubdivisionScaledEnv c s W (Sum.map (fun y ↦ y) Prod.swap x)) =
        batchScaledSubdivisionEnv (n := n) c s w := by
    ext x; rcases x with (⟨⟩ | ⟨⟩) | ⟨j', i⟩
    · rfl
    · rfl
    · simp only [Sum.map_inr, Prod.swap_prod_mk, fastSubdivisionScaledEnv_inr,
        batchScaledSubdivisionEnv_inr, w, dite_eq_left i.isLt]
  rw [fastSubdivisionScaledCircuit_def, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
    NumericalAnalysis.ArithmeticCircuit.eval_mapInput,
    NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun x ↦ congrFun henv x)]
  change (batchScaledSubdivisionCircuit d n).eval
    (batchScaledSubdivisionEnv (n := n) c s w) (j, k) = (leftSubdivisionControlPoints n c W k) j
  rw [batchScaledSubdivisionCircuit_eval c hs w j k,
    leftSubdivisionControlPoints_coord_eq n c W k j]

/-- Explicit `O(d (n + 2) log (n + 2))` circuit size bound for `fastSubdivisionScaledCircuit d n`
valid for all `d n : ℕ`. -/
theorem fastSubdivisionScaledCircuit_size_bound_all :
    ∃ C > 0, ∀ d n : ℕ,
      ((fastSubdivisionScaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
  batchScaledSubdivisionCircuit_size_bound_all

/-- Explicit `O(d n log n)` circuit size bound for `fastSubdivisionScaledCircuit d n` valid for all
`d : ℕ` and `n ≥ 2`. -/
theorem fastSubdivisionScaledCircuit_size_bound :
    ∃ C > 0, ∀ d n : ℕ, 2 ≤ n →
      ((fastSubdivisionScaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
  batchScaledSubdivisionCircuit_size_bound

private theorem isBigO_nlogn_of_bound (f : ℕ → ℕ → ℕ)
    (hf : ∃ C > 0, ∀ d n : ℕ, 2 ≤ n →
      (f d n : ℝ) ≤ C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (f d n : ℝ)) (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : (0 : ℝ) ≤ (f d n : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith)) (Real.log_nonneg (by linarith))
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, ← mul_assoc, ← mul_assoc]
  simpa [mul_assoc] using hbound d n hn

/-- Asymptotic `O(d n log n)` gate complexity of `fastSubdivisionScaledCircuit d n` for every
dimension `d : ℕ`. -/
theorem fastSubdivisionScaledCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((fastSubdivisionScaledCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
  isBigO_nlogn_of_bound (fun d n ↦ (fastSubdivisionScaledCircuit d n).size)
    fastSubdivisionScaledCircuit_size_bound d

/-- Unscaled FFT-based real arithmetic circuit (specializing `s = 1`) computing all left
subdivision control points `leftSubdivisionControlPoints n c W` of a degree-`n` Bézier curve in
`ℝ^d` in `O(d n log n)` gates. -/
noncomputable def fastSubdivisionUnscaledCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d)) (Fin (n + 1) × Fin d) :=
  (fastSubdivisionScaledCircuit d n).comp
    (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d)) ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin d))
      (fun x ↦ match x with
        | .inl (.inl ()) => .inr (.inl ())
        | .inl (.inr ()) => .inl 1
        | .inr p => .inr (.inr p)))

/-- `fastSubdivisionUnscaledCircuit d n` has the same gate count as
`fastSubdivisionScaledCircuit d n`. -/
@[simp, grind =]
theorem fastSubdivisionUnscaledCircuit_size (d n : ℕ) :
    (fastSubdivisionUnscaledCircuit d n).size = (fastSubdivisionScaledCircuit d n).size := by
  dsimp only [fastSubdivisionUnscaledCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size, zero_add]

private theorem unscaledWireMap_eval {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d)) ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin d))
      (fun x ↦ match x with
        | .inl (.inl ()) => .inr (.inl ())
        | .inl (.inr ()) => .inl 1
        | .inr p => .inr (.inr p))).eval (deCasteljauEnv c W) =
      fastSubdivisionScaledEnv c 1 W := by
  ext x; rcases x with (u | u) | ⟨i, j'⟩
  · cases u; rfl
  · cases u; rfl
  · rfl

/-- Exact evaluation of `fastSubdivisionUnscaledCircuit d n` on `deCasteljauEnv c W` for any
`c : ℝ` and control points `W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem fastSubdivisionUnscaledCircuit_eval {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (fastSubdivisionUnscaledCircuit d n).eval (deCasteljauEnv c W) (k, j) =
      (leftSubdivisionControlPoints n c W k) j := by
  dsimp only [fastSubdivisionUnscaledCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, unscaledWireMap_eval]
  exact fastSubdivisionScaledCircuit_eval c one_ne_zero W k j

/-- Explicit `O(d (n + 2) log (n + 2))` circuit size bound for `fastSubdivisionUnscaledCircuit d n`
valid for all `d n : ℕ`. -/
theorem fastSubdivisionUnscaledCircuit_size_bound_all :
    ∃ C > 0, ∀ d n : ℕ,
      ((fastSubdivisionUnscaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
  (circuit_size_log_bounds 209 (by decide) (fun d n ↦ (fastSubdivisionUnscaledCircuit d n).size)
    (fun d n ↦ by simpa using batchScaledSubdivisionCircuit_size_le d n)).1

/-- Explicit `O(d n log n)` circuit size bound for `fastSubdivisionUnscaledCircuit d n` valid for
all `d : ℕ` and `n ≥ 2`. -/
theorem fastSubdivisionUnscaledCircuit_size_bound :
    ∃ C > 0, ∀ d n : ℕ, 2 ≤ n →
      ((fastSubdivisionUnscaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
  (circuit_size_log_bounds 209 (by decide) (fun d n ↦ (fastSubdivisionUnscaledCircuit d n).size)
    (fun d n ↦ by simpa using batchScaledSubdivisionCircuit_size_le d n)).2

/-- Asymptotic `O(d n log n)` gate complexity of `fastSubdivisionUnscaledCircuit d n` for every
dimension `d : ℕ`. -/
theorem fastSubdivisionUnscaledCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((fastSubdivisionUnscaledCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
  isBigO_nlogn_of_bound (fun d n ↦ (fastSubdivisionUnscaledCircuit d n).size)
    fastSubdivisionUnscaledCircuit_size_bound d

/-- Existence of `O(d n log n)` straight-line arithmetic circuits solving the polynomial Bézier
curve subdivision problem for every ambient dimension `d : ℕ`. -/
theorem fastBezierSubdivision_exists (d : ℕ) :
    ∃ C : (n : ℕ) →
        NumericalAnalysis.ArithmeticCircuit ℝ
          (Unit ⊕ (Fin (n + 1) × Fin d)) (Fin (n + 1) × Fin d),
      (∀ (n : ℕ) (c : ℝ) (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
        (k : Fin (n + 1)) (j : Fin d),
        (C n).eval (deCasteljauEnv c W) (k, j) = (leftSubdivisionControlPoints n c W k) j) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ ((C n).size : ℝ))
        (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
  ⟨fastSubdivisionUnscaledCircuit d,
    fun _ c W k j ↦ fastSubdivisionUnscaledCircuit_eval c W k j,
    fastSubdivisionUnscaledCircuit_isBigO d⟩

/-! ### Both-Segments FFT Subdivision Circuits (Algorithm 4.2, Remark 4.2) -/

private theorem oneSubGate_eval {α : Type*} (env : (Unit ⊕ Unit) ⊕ α → ℝ) :
    ({ size := 1
       gates := fun _ ↦ ⟨.sub, .const 1, .input (.inl (.inl ()))⟩
       outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ } :
      NumericalAnalysis.ArithmeticCircuit ℝ ((Unit ⊕ Unit) ⊕ α) Unit).eval env () =
      1 - env (.inl (.inl ())) := by
  let C : NumericalAnalysis.ArithmeticCircuit ℝ ((Unit ⊕ Unit) ⊕ α) Unit :=
    { size := 1
      gates := fun _ ↦ ⟨.sub, .const 1, .input (.inl (.inl ()))⟩
      outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ }
  change C.eval env () = _
  rw [NumericalAnalysis.ArithmeticCircuit.eval_def]
  change C.wireVal env le_rfl (.gate ⟨0, Nat.zero_lt_one⟩) = _
  rw [NumericalAnalysis.ArithmeticCircuit.wireVal_gate,
    NumericalAnalysis.ArithmeticCircuit.gateVal_eq_wireVal]
  rfl

/-- Scaled FFT-based real arithmetic circuit (`FastSubdivisionBC-BOTH`, Algorithm 4.2) computing
both left and right subdivision control points `leftSubdivisionControlPoints n c W` (`.inl`) and
`rightSubdivisionControlPoints n c W` (`.inr`) of a degree-`n` Bézier curve in `ℝ^d` in
`O(d n log n)` gates (`0` gates when `d = 0`). -/
noncomputable def fastBothSubdivisionScaledCircuit :
    (d n : ℕ) →
      NumericalAnalysis.ArithmeticCircuit ℝ
        ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin d))
        ((Fin (n + 1) × Fin d) ⊕ (Fin (n + 1) × Fin d))
  | 0, _ =>
    { size := 0
      gates := fun k ↦ Fin.elim0 k
      outputs := fun p ↦ p.elim (fun q ↦ Fin.elim0 q.2) (fun q ↦ Fin.elim0 q.2) }
  | d + 1, n =>
    let oneSubC :
        NumericalAnalysis.ArithmeticCircuit ℝ
          ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (d + 1))) Unit :=
      { size := 1
        gates := fun _ ↦ ⟨.sub, .const 1, .input (.inl (.inl ()))⟩
        outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ }
    let sWire := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (d + 1))) Unit (fun _ ↦ .inr (.inl (.inr ())))
    let revW := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (d + 1))) (Fin (n + 1) × Fin (d + 1))
      (fun p ↦ .inr (.inr (⟨n - p.1.val, by omega⟩, p.2)))
    let rightBranch :=
      ((fastSubdivisionScaledCircuit (d + 1) n).comp ((oneSubC.prod sWire).prod revW)).reindexOutput
        (fun p ↦ (⟨n - p.1.val, by omega⟩, p.2))
    (fastSubdivisionScaledCircuit (d + 1) n).prod rightBranch

/-- Gate count of `fastBothSubdivisionScaledCircuit 0 n` is `0`. -/
@[simp, grind =]
theorem fastBothSubdivisionScaledCircuit_size_zero (n : ℕ) :
    (fastBothSubdivisionScaledCircuit 0 n).size = 0 := rfl

/-- Exact gate count of `fastBothSubdivisionScaledCircuit (d + 1) n`. -/
theorem fastBothSubdivisionScaledCircuit_size_succ (d n : ℕ) :
    (fastBothSubdivisionScaledCircuit (d + 1) n).size =
      2 * (fastSubdivisionScaledCircuit (d + 1) n).size + 1 := by
  dsimp only [fastBothSubdivisionScaledCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.reindexOutput_size,
    NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size]
  change (fastSubdivisionScaledCircuit (d + 1) n).size +
    (1 + 0 + 0 + (fastSubdivisionScaledCircuit (d + 1) n).size) = _
  ring

/-- Exact left-segment evaluation of `fastBothSubdivisionScaledCircuit d n` for any `c : ℝ`,
`s ≠ 0`, and control points `W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem fastBothSubdivisionScaledCircuit_eval_left {d n : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (fastBothSubdivisionScaledCircuit d n).eval (fastSubdivisionScaledEnv c s W) (.inl (k, j)) =
      (leftSubdivisionControlPoints n c W k) j := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d' =>
    dsimp only [fastBothSubdivisionScaledCircuit]
    rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl]
    exact fastSubdivisionScaledCircuit_eval c hs W k j

/-- Exact right-segment evaluation of `fastBothSubdivisionScaledCircuit d n` for any `c : ℝ`,
`s ≠ 0`, and control points `W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem fastBothSubdivisionScaledCircuit_eval_right {d n : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (fastBothSubdivisionScaledCircuit d n).eval (fastSubdivisionScaledEnv c s W) (.inr (k, j)) =
      (rightSubdivisionControlPoints n c W k) j := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d' =>
    dsimp only [fastBothSubdivisionScaledCircuit]
    rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
      NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput,
      NumericalAnalysis.ArithmeticCircuit.eval_comp]
    have hpre :
        ((({ size := 1
             gates := fun _ ↦ ⟨.sub, .const 1, .input (.inl (.inl ()))⟩
             outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ } :
            NumericalAnalysis.ArithmeticCircuit ℝ
              ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (d' + 1))) Unit).prod
          (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
            ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (d' + 1))) Unit
            (fun _ ↦ .inr (.inl (.inr ()))))).prod
          (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
            ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (d' + 1))) (Fin (n + 1) × Fin (d' + 1))
            (fun p ↦ .inr (.inr (⟨n - p.1.val, by omega⟩, p.2))))).eval
          (fastSubdivisionScaledEnv c s W) =
        fastSubdivisionScaledEnv (1 - c) s (fun i ↦ W ⟨n - i.val, by omega⟩) := by
      ext x
      rcases x with (⟨⟩ | ⟨⟩) | ⟨i, j'⟩
      · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
          NumericalAnalysis.ArithmeticCircuit.eval_prod_inl, oneSubGate_eval]
        rfl
      · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
          NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
          NumericalAnalysis.ArithmeticCircuit.eval_wireMap]
        rfl
      · rw [NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
          NumericalAnalysis.ArithmeticCircuit.eval_wireMap]
        rfl
    rw [hpre, fastSubdivisionScaledCircuit_eval (1 - c) hs (fun i ↦ W ⟨n - i.val, by omega⟩)
      ⟨n - k.val, by omega⟩ j, rightSubdivisionControlPoints_eq_leftSubdivision_rev n c W k]

/-- Exact `O(d * fftPolyMulOrder n * 2 ^ fftPolyMulOrder n)` gate-count bound for
`fastBothSubdivisionScaledCircuit d n`. -/
theorem fastBothSubdivisionScaledCircuit_size_le (d n : ℕ) :
    (fastBothSubdivisionScaledCircuit d n).size ≤
      419 * d * NumericalAnalysis.fftPolyMulOrder n *
        2 ^ NumericalAnalysis.fftPolyMulOrder n := by
  cases d with
  | zero => simp
  | succ d' =>
    rw [fastBothSubdivisionScaledCircuit_size_succ, fastSubdivisionScaledCircuit_size]
    set k := NumericalAnalysis.fftPolyMulOrder n
    have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
    have h1 : 1 ≤ (d' + 1) * k * 2 ^ k :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d') hk1) (Nat.two_pow_pos k)
    have hle : (batchScaledSubdivisionCircuit (d' + 1) n).size ≤
        209 * (d' + 1) * k * 2 ^ k :=
      batchScaledSubdivisionCircuit_size_le (d' + 1) n
    calc
      2 * (batchScaledSubdivisionCircuit (d' + 1) n).size + 1
        ≤ 2 * (209 * (d' + 1) * k * 2 ^ k) + (d' + 1) * k * 2 ^ k :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hle) h1
      _ = 419 * (d' + 1) * k * 2 ^ k := by ring

/-- Explicit `O(d (n + 2) log (n + 2))` circuit size bound for
`fastBothSubdivisionScaledCircuit d n` valid for all `d n : ℕ`. -/
theorem fastBothSubdivisionScaledCircuit_size_bound_all :
    ∃ C > 0, ∀ d n : ℕ,
      ((fastBothSubdivisionScaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
  (circuit_size_log_bounds 419 (by decide) _ fastBothSubdivisionScaledCircuit_size_le).1

/-- Explicit `O(d n log n)` circuit size bound for `fastBothSubdivisionScaledCircuit d n` valid
for all `d : ℕ` and `n ≥ 2`. -/
theorem fastBothSubdivisionScaledCircuit_size_bound :
    ∃ C > 0, ∀ d n : ℕ, 2 ≤ n →
      ((fastBothSubdivisionScaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
  (circuit_size_log_bounds 419 (by decide) _ fastBothSubdivisionScaledCircuit_size_le).2

/-- Asymptotic `O(d n log n)` gate complexity of `fastBothSubdivisionScaledCircuit d n` for every
dimension `d : ℕ`. -/
theorem fastBothSubdivisionScaledCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((fastBothSubdivisionScaledCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
  isBigO_nlogn_of_bound (fun d n ↦ (fastBothSubdivisionScaledCircuit d n).size)
    fastBothSubdivisionScaledCircuit_size_bound d

/-- Unscaled FFT-based real arithmetic circuit (specializing `s = 1`) computing both left and
right subdivision control points of a degree-`n` Bézier curve in `ℝ^d` in `O(d n log n)` gates. -/
noncomputable def fastBothSubdivisionUnscaledCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d))
      ((Fin (n + 1) × Fin d) ⊕ (Fin (n + 1) × Fin d)) :=
  (fastBothSubdivisionScaledCircuit d n).comp
    (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d)) ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin d))
      (fun x ↦ match x with
        | .inl (.inl ()) => .inr (.inl ())
        | .inl (.inr ()) => .inl 1
        | .inr p => .inr (.inr p)))

/-- `fastBothSubdivisionUnscaledCircuit d n` has the same gate count as
`fastBothSubdivisionScaledCircuit d n`. -/
@[simp, grind =]
theorem fastBothSubdivisionUnscaledCircuit_size (d n : ℕ) :
    (fastBothSubdivisionUnscaledCircuit d n).size =
      (fastBothSubdivisionScaledCircuit d n).size := by
  dsimp only [fastBothSubdivisionUnscaledCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size, zero_add]

/-- Exact left-segment evaluation of `fastBothSubdivisionUnscaledCircuit d n` on
`deCasteljauEnv c W`. -/
theorem fastBothSubdivisionUnscaledCircuit_eval_left {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (fastBothSubdivisionUnscaledCircuit d n).eval (deCasteljauEnv c W) (.inl (k, j)) =
      (leftSubdivisionControlPoints n c W k) j := by
  dsimp only [fastBothSubdivisionUnscaledCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, unscaledWireMap_eval]
  exact fastBothSubdivisionScaledCircuit_eval_left c one_ne_zero W k j

/-- Exact right-segment evaluation of `fastBothSubdivisionUnscaledCircuit d n` on
`deCasteljauEnv c W`. -/
theorem fastBothSubdivisionUnscaledCircuit_eval_right {d n : ℕ} (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) (j : Fin d) :
    (fastBothSubdivisionUnscaledCircuit d n).eval (deCasteljauEnv c W) (.inr (k, j)) =
      (rightSubdivisionControlPoints n c W k) j := by
  dsimp only [fastBothSubdivisionUnscaledCircuit]
  rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, unscaledWireMap_eval]
  exact fastBothSubdivisionScaledCircuit_eval_right c one_ne_zero W k j

/-- Explicit `O(d (n + 2) log (n + 2))` circuit size bound for
`fastBothSubdivisionUnscaledCircuit d n` valid for all `d n : ℕ`. -/
theorem fastBothSubdivisionUnscaledCircuit_size_bound_all :
    ∃ C > 0, ∀ d n : ℕ,
      ((fastBothSubdivisionUnscaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
  (circuit_size_log_bounds 419 (by decide)
    (fun d n ↦ (fastBothSubdivisionUnscaledCircuit d n).size)
    (fun d n ↦ by simpa using fastBothSubdivisionScaledCircuit_size_le d n)).1

/-- Explicit `O(d n log n)` circuit size bound for `fastBothSubdivisionUnscaledCircuit d n` valid
for all `d : ℕ` and `n ≥ 2`. -/
theorem fastBothSubdivisionUnscaledCircuit_size_bound :
    ∃ C > 0, ∀ d n : ℕ, 2 ≤ n →
      ((fastBothSubdivisionUnscaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
  (circuit_size_log_bounds 419 (by decide)
    (fun d n ↦ (fastBothSubdivisionUnscaledCircuit d n).size)
    (fun d n ↦ by simpa using fastBothSubdivisionScaledCircuit_size_le d n)).2

/-- Asymptotic `O(d n log n)` gate complexity of `fastBothSubdivisionUnscaledCircuit d n` for
every dimension `d : ℕ`. -/
theorem fastBothSubdivisionUnscaledCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((fastBothSubdivisionUnscaledCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
  isBigO_nlogn_of_bound (fun d n ↦ (fastBothSubdivisionUnscaledCircuit d n).size)
    fastBothSubdivisionUnscaledCircuit_size_bound d

/-- Existence of `O(d n log n)` straight-line arithmetic circuits computing both left and right
subdivision control points of a polynomial Bézier curve for every ambient dimension `d : ℕ`
(Algorithm 4.2, Remark 4.2). -/
theorem fastBezierBothSubdivision_exists (d : ℕ) :
    ∃ C : (n : ℕ) →
        NumericalAnalysis.ArithmeticCircuit ℝ
          (Unit ⊕ (Fin (n + 1) × Fin d))
          ((Fin (n + 1) × Fin d) ⊕ (Fin (n + 1) × Fin d)),
      (∀ (n : ℕ) (c : ℝ) (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
        (k : Fin (n + 1)) (j : Fin d),
        (C n).eval (deCasteljauEnv c W) (.inl (k, j)) =
          (leftSubdivisionControlPoints n c W k) j ∧
        (C n).eval (deCasteljauEnv c W) (.inr (k, j)) =
          (rightSubdivisionControlPoints n c W k) j) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ ((C n).size : ℝ))
        (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
  ⟨fastBothSubdivisionUnscaledCircuit d,
    fun _ c W k j ↦
      ⟨fastBothSubdivisionUnscaledCircuit_eval_left c W k j,
       fastBothSubdivisionUnscaledCircuit_eval_right c W k j⟩,
    fastBothSubdivisionUnscaledCircuit_isBigO d⟩

end Papers.arxiv_2509_15691
