module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Numerical Considerations
   in Weighted Model Counting", arXiv:2508.06264 (v1), https://arxiv.org/abs/2508.06264v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Data.EReal.Basic

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Error, Decimal Precision, and Interval Bounds (`arXiv:2508.06264v1`)

This module formalizes Section 3 of Randal E. Bryant,
*Numerical Considerations in Weighted Model Counting* (`arXiv:2508.06264v1`), together with the
rounded-midpoint enclosure and interval digit-precision guarantee referenced in Section 1 (line
312) and Section 5.2 (`\label{sect:interval}`, lines 1279–1286), under standard Lean axioms:

1. **Zero-exact relative approximation error** (`approxError`):
   equals $|\hat{v} - v| / |v|$ when $v \neq 0$, $0$ when $\hat{v} = v = 0$, and $1$ when $v = 0$
   and $\hat{v} \neq 0$, together with sign preservation when error is strictly below $1$,
   two-sided multiplicative sandwich bounds for nonnegative operands, and compatibility with
   `FloatingPoint.IsFloatRound`.
2. **Extended-real decimal precision** (`decimalPrecision`):
   valued in `EReal`, returning $\top$ (`+∞`) iff $\hat{v} = v$ and
   $\max(0, -\log_{10} \delta[\hat{v}, v])$ otherwise, with antitonicity in `approxError`.
3. **Floating-point encoding, rounding & format precision bounds** (`isBinaryFloat_iff_leftPoint`,
   `IsValidRounding`, `isValidRounding_rnBinade`, `decimalPrecision_rnBinade_ge`,
   `table1_roundoff_and_precision`, `table1_roundoff_and_precision_sharp`,
   `exists_rnBinade64_decimalPrecision_lt_19_27`): equates `FloatingPoint.IsBinaryFloat p` to
   $(-1)^s \cdot f \cdot 2^e$
   with $p$-bit left-point fraction $0 \le f \le 1 - 2^{-p}$, links `FloatingPoint.rnBinade p`
   and `FloatingPoint.unitRoundoff p` to `approxError` and `decimalPrecision`, proves rational
   logarithm enclosures, verifies columns 3–4 of `\label{tab:precision}` for
   $p \in \{53, 64, 128, 256\}$ with tight two-sided enclosures, and exhibits a concrete positive
   rational witness showing `decimalPrecision (rnBinade 64 q) q < 19.27`.
4. **Interval approximation error and decimal precision** (`intervalApproxError`,
   `intervalDecimalPrecision`):
   proves the repaired error bound away from non-singleton zero-containing intervals, the
   unconditional clamped bound $\min(\delta[\hat{v}, v], 1) \le \delta(I)$, a concrete
   floating-point counterexample to the unguarded inequality when $0 \in I$ and $v^- < v^+$,
   unconditional soundness of `intervalDecimalPrecision`, and rounded-midpoint enclosure
   `I.mem (rnBinade p I.mid)`.

## Main declarations

- `Papers.arxiv_2508_06264.approxError`, `Papers.arxiv_2508_06264.approxError_self`,
  `Papers.arxiv_2508_06264.approxError_eq_zero_iff`,
  `Papers.arxiv_2508_06264.zero_iff_of_approxError_lt_one`,
  `Papers.arxiv_2508_06264.approxError_le_iff_of_nonneg`,
  `Papers.arxiv_2508_06264.approxError_le_of_isFloatRound`.
- `Papers.arxiv_2508_06264.decimalPrecision`,
  `Papers.arxiv_2508_06264.decimalPrecision_eq_top_iff`,
  `Papers.arxiv_2508_06264.le_decimalPrecision_of_approxError_le`,
  `Papers.arxiv_2508_06264.decimalPrecision_antitone_approxError`.
- `Papers.arxiv_2508_06264.isBinaryFloat_iff_leftPoint`,
  `Papers.arxiv_2508_06264.IsValidRounding`,
  `Papers.arxiv_2508_06264.isValidRounding_rnBinade`,
  `Papers.arxiv_2508_06264.approxError_rnBinade_le_unitRoundoff`,
  `Papers.arxiv_2508_06264.decimalPrecision_rnBinade_ge`,
  `Papers.arxiv_2508_06264.logb_ten_two_gt`, `Papers.arxiv_2508_06264.logb_ten_two_lt`,
  `Papers.arxiv_2508_06264.logb_ten_seven_gt`, `Papers.arxiv_2508_06264.logb_ten_seven_lt`,
  `Papers.arxiv_2508_06264.logb_two_seven_lt`,
  `Papers.arxiv_2508_06264.table1_roundoff_and_precision`,
  `Papers.arxiv_2508_06264.table1_roundoff_and_precision_sharp`,
  `Papers.arxiv_2508_06264.exists_rnBinade64_decimalPrecision_lt_19_27`.
- `Papers.arxiv_2508_06264.intervalApproxError`,
  `Papers.arxiv_2508_06264.intervalDecimalPrecision`,
  `Papers.arxiv_2508_06264.approxError_le_intervalApproxError_of_not_mem_zero_or_eq`,
  `Papers.arxiv_2508_06264.min_approxError_one_le_intervalApproxError`,
  `Papers.arxiv_2508_06264.exists_mem_interval_approxError_gt`,
  `Papers.arxiv_2508_06264.intervalDecimalPrecision_le_decimalPrecision`,
  `Papers.arxiv_2508_06264.mem_rnBinade_mid_of_isBinaryFloat`,
  `Papers.arxiv_2508_06264.intervalDecimalPrecision_le_decimalPrecision_rnBinade_mid`.

## Source correspondence

From `wmc-arxiv.tex` (`arXiv:2508.06264v1`):
- Section 3 (`\label{sect:background:numbers}`, lines 479–490 &
  627–632): `approxError`, `approxError_zero_left`, `approxError_eq_zero_iff`,
  `approxError_le_iff_of_nonneg`, `approxError_le_of_isFloatRound`.
- Section 3 (`\label{eqn:digitprecision}`, lines 492–496): `decimalPrecision`,
  `decimalPrecision_eq_top_iff`, `decimalPrecision_antitone_approxError`.
- Section 3 (`\label{eqn:floating-point}`, lines 498–589):
  `isBinaryFloat_iff_leftPoint`, `IsValidRounding`, `isValidRounding_rnBinade`,
  `approxError_rnBinade_le_unitRoundoff`, `decimalPrecision_rnBinade_ge`,
  `table1_roundoff_and_precision`, `table1_roundoff_and_precision_sharp`,
  `exists_rnBinade64_decimalPrecision_lt_19_27`.
- Section 1 (line 312), Section 3 (`\label{eqn:interval:error}`, lines 591–605), and Section 5.2
  (line 1285):
  `intervalApproxError`, `intervalDecimalPrecision`,
  `approxError_le_intervalApproxError_of_not_mem_zero_or_eq`,
  `min_approxError_one_le_intervalApproxError`, `exists_mem_interval_approxError_gt`,
  `intervalDecimalPrecision_le_decimalPrecision`, `mem_rnBinade_mid_of_isBinaryFloat`,
  `intervalDecimalPrecision_le_decimalPrecision_rnBinade_mid`.

## Formalization notes

1. In `arXiv:2508.06264v1`, Section 3 (lines 599–600, immediately following
   `\label{eqn:interval:error}`), the prose states that for any $\hat{v}, v \in \llbracket v^-, v^+
   \rrbracket$, $\delta[\hat{v}, v] \le \delta(\llbracket v^-, v^+ \rrbracket)$. When $0 \in
   \llbracket v^-, v^+ \rrbracket$ and $v^- < v^+$, `\label{eqn:interval:error}` sets
   $\delta(\llbracket v^-, v^+ \rrbracket) = 1$, whereas $\delta[\hat{v}, v] = |\hat{v} - v| / |v|$
   is unbounded as a nonzero $v \in \llbracket v^-, v^+ \rrbracket$ approaches $0$: for every
   precision $p \ge 1$, the floating-point interval $I = \llbracket 0, 1 \rrbracket$ with rounded
   midpoint $\hat{v} = \mathrm{rnBinade}_p(I.\mathrm{mid}) = 1 / 2$ and rational $v = 1 / 8 \in I$
   satisfies $\delta(I) = 1 < 3 = \delta[\hat{v}, v]$ (`exists_mem_interval_approxError_gt`). The
   raw bound holds whenever $0 \notin I$ or $v^- = v^+$
   (`approxError_le_intervalApproxError_of_not_mem_zero_or_eq`), the clamped bound
   $\min(\delta[\hat{v}, v], 1) \le \delta(I)$ holds unconditionally
   (`min_approxError_one_le_intervalApproxError`), and because $-\log_{10} x \le 0$ for all
   $x \ge 1$, the interval digit-precision guarantee $\Delta(I) \le \Delta(\hat{v}, v)$ holds
   unconditionally for all intervals $I$, including those containing $0$
   (`intervalDecimalPrecision_le_decimalPrecision`).
2. In `arXiv:2508.06264v1`, Section 3 (`\label{tab:precision}`, lines 564–567), Table 1 displays
   entries rounded to two decimal places under column headers labeled `Upper` $\varepsilon$ and
   `Lower` $\Delta(\mathrm{Rnd}(v), v)$ for $p \in \{53, 64, 128, 256\}$. Three of the printed
   values lie slightly past the strict one-sided bound direction: $2^{-53} > 1.11 \times 10^{-16}$,
   $2^{-64} > 5.42 \times 10^{-20}$, and $64 \log_{10} 2 < 19.27$
   (`table1_roundoff_and_precision_sharp`). Moreover, for $p = 64$, the positive rational
   $q = 1 + 2^{-64}$ rounds to $1$ under `rnBinade 64` and achieves
   $\Delta(\mathrm{rnBinade}_{64}(q), q) < 19.27$ (`exists_rnBinade64_decimalPrecision_lt_19_27`).
   The conservative directed bounds (`< 1.12 × 10⁻¹⁶`, `< 5.43 × 10⁻²⁰`, `≥ 19.26`) are proved in
   `table1_roundoff_and_precision`.
-/

public section

namespace Papers.arxiv_2508_06264

open FloatingPoint NumericalAnalysis

/-- Scoped decidability of `RealInterval.mem` via endpoint inequalities on `ℝ`. -/
noncomputable scoped instance instDecidableRealIntervalMem (I : RealInterval) (x : ℝ) :
    Decidable (I.mem x) :=
  decidable_of_iff (I.lo ≤ x ∧ x ≤ I.hi) (RealInterval.mem_def I x).symm

/-! ### Zero-exact relative approximation error -/

/-- Zero-exact relative approximation error $\delta[\hat{v}, v]$: equals $|\hat{v} - v| / |v|$ when
$v \neq 0$, $0$ when $\hat{v} = v = 0$, and $1$ when $v = 0$ and $\hat{v} \neq 0$. -/
noncomputable def approxError (vHat v : ℝ) : ℝ :=
  if v ≠ 0 then |vHat - v| / |v| else if vHat = 0 then 0 else 1

/-- Definitional expansion of `approxError`. -/
theorem approxError_def (vHat v : ℝ) :
    approxError vHat v = if v ≠ 0 then |vHat - v| / |v| else if vHat = 0 then 0 else 1 := by
  rfl

/-- For nonzero target `v`, `approxError vHat v` reduces to the relative error
`|vHat - v| / |v|`. -/
theorem approxError_of_ne_zero {vHat v : ℝ} (hv : v ≠ 0) :
    approxError vHat v = |vHat - v| / |v| := by
  simp [approxError_def, hv]

/-- Exact self-approximation has zero `approxError`. -/
@[simp, grind =] theorem approxError_self (v : ℝ) : approxError v v = 0 := by
  by_cases hv : v = 0 <;> simp [approxError_def, hv]

/-- Approximating `0` by any nonzero `vHat` has `approxError` equal to `1`. -/
theorem approxError_zero_right_of_ne_zero {vHat : ℝ} (hvHat : vHat ≠ 0) :
    approxError vHat 0 = 1 := by
  simp [approxError_def, hvHat]

/-- Approximating any nonzero `v` by `0` has `approxError` equal to `1`. -/
theorem approxError_zero_left {v : ℝ} (hv : v ≠ 0) : approxError 0 v = 1 := by
  rw [approxError_of_ne_zero hv, zero_sub, abs_neg, div_self (abs_ne_zero.mpr hv)]

/-- `approxError` is nonnegative for all real arguments. -/
theorem approxError_nonneg (vHat v : ℝ) : 0 ≤ approxError vHat v := by
  rw [approxError_def]
  split_ifs <;> positivity

/-- `approxError vHat v` vanishes if and only if `vHat = v`. -/
theorem approxError_eq_zero_iff {vHat v : ℝ} : approxError vHat v = 0 ↔ vHat = v := by
  constructor
  · intro h
    rw [approxError_def] at h
    split_ifs at h with hv hvHat
    · exact sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right
        (abs_ne_zero.mpr hv)))
    · push Not at hv
      rw [hvHat, hv]
    · norm_num at h
  · rintro rfl
    exact approxError_self vHat

/-- `approxError` is invariant under simultaneous negation of both arguments. -/
theorem approxError_neg (vHat v : ℝ) : approxError (-vHat) (-v) = approxError vHat v := by
  by_cases hv : v = 0
  · subst hv
    by_cases hvHat : vHat = 0 <;> simp [approxError_def, hvHat]
  · rw [approxError_of_ne_zero (neg_ne_zero.mpr hv), approxError_of_ne_zero hv, abs_neg,
      show -vHat - -v = -(vHat - v) by ring, abs_neg]

/-- Whenever `approxError vHat v < 1`, `vHat` vanishes if and only if `v` vanishes. -/
theorem zero_iff_of_approxError_lt_one {vHat v : ℝ} (h : approxError vHat v < 1) :
    vHat = 0 ↔ v = 0 := by
  constructor
  · rintro rfl
    by_contra hv
    linarith [approxError_zero_left hv]
  · rintro rfl
    by_contra hvHat
    linarith [approxError_zero_right_of_ne_zero hvHat]

/-- If `0 < v` and `approxError vHat v < 1`, then `0 < vHat`. -/
theorem pos_of_approxError_lt_one {vHat v : ℝ} (hv : 0 < v) (h : approxError vHat v < 1) :
    0 < vHat := by
  rw [approxError_of_ne_zero hv.ne', abs_of_pos hv, div_lt_one hv, abs_lt] at h
  linarith

/-- If `0 ≤ v` and `approxError vHat v < 1`, then `0 ≤ vHat`. -/
theorem nonneg_of_approxError_lt_one {vHat v : ℝ} (hv : 0 ≤ v) (h : approxError vHat v < 1) :
    0 ≤ vHat := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · exact le_of_eq ((zero_iff_of_approxError_lt_one h).mpr rfl).symm
  · exact (pos_of_approxError_lt_one hv_pos h).le

/-- Two-sided multiplicative characterization of `approxError vHat v ≤ B` for nonnegative `v`,
nonnegative `B`, and zero-equivalence `v = 0 ↔ vHat = 0`. -/
theorem approxError_le_iff_of_nonneg {vHat v B : ℝ} (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hz : v = 0 ↔ vHat = 0) :
    approxError vHat v ≤ B ↔ (1 - B) * v ≤ vHat ∧ vHat ≤ (1 + B) * v := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · rw [hz.mp rfl, approxError_self]
    simp [hB]
  · rw [approxError_of_ne_zero hv_pos.ne', abs_of_pos hv_pos, div_le_iff₀ hv_pos, abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Multiplicative sandwich bounds around a strictly positive target `v` imply
`approxError vHat v ≤ B`. -/
theorem approxError_le_of_bounds_pos {vHat v B : ℝ} (hv : 0 < v) (hlo : (1 - B) * v ≤ vHat)
    (hhi : vHat ≤ (1 + B) * v) :
    approxError vHat v ≤ B := by
  rw [approxError_of_ne_zero hv.ne', abs_of_pos hv, div_le_iff₀ hv, abs_le]
  constructor <;> linarith

/-- Standard relative rounding `IsFloatRound ε v vHat` implies `approxError vHat v ≤ ε`. -/
theorem approxError_le_of_isFloatRound {ε v vHat : ℝ} (h : IsFloatRound ε v vHat) :
    approxError vHat v ≤ ε := by
  obtain ⟨δ, hδ, rfl⟩ := (isFloatRound_iff ε v vHat).mp h
  by_cases hv : v = 0
  · subst hv
    simpa using le_trans (abs_nonneg δ) hδ
  · rw [approxError_of_ne_zero hv, show v * (1 + δ) - v = δ * v by ring, abs_mul,
      mul_div_cancel_right₀ _ (abs_ne_zero.mpr hv)]
    exact hδ

/-! ### Extended-real decimal precision -/

/-- Extended-real decimal digit precision $\Delta(\hat{v}, v) \in [0, +\infty]$: equals `⊤`
when `approxError vHat v = 0`, and `max 0 (-Real.logb 10 (approxError vHat v))` otherwise. -/
noncomputable def decimalPrecision (vHat v : ℝ) : EReal :=
  if approxError vHat v = 0 then ⊤
  else ((max 0 (-Real.logb 10 (approxError vHat v)) : ℝ) : EReal)

/-- Definitional expansion of `decimalPrecision`. -/
theorem decimalPrecision_def (vHat v : ℝ) :
    decimalPrecision vHat v =
      if approxError vHat v = 0 then ⊤
      else ((max 0 (-Real.logb 10 (approxError vHat v)) : ℝ) : EReal) := by
  rfl

/-- Exact self-approximation has infinite (`⊤`) decimal precision. -/
@[simp, grind =] theorem decimalPrecision_self (v : ℝ) : decimalPrecision v v = ⊤ := by
  simp [decimalPrecision_def]

/-- `decimalPrecision vHat v = ⊤` if and only if `vHat = v`. -/
theorem decimalPrecision_eq_top_iff {vHat v : ℝ} :
    decimalPrecision vHat v = ⊤ ↔ vHat = v := by
  rw [decimalPrecision_def]
  split_ifs with h
  · simp [approxError_eq_zero_iff.mp h]
  · simp [approxError_eq_zero_iff.not.mp h]

/-- For distinct `vHat ≠ v`, `decimalPrecision vHat v` equals the coerced real value
`max 0 (-Real.logb 10 (approxError vHat v))`. -/
theorem decimalPrecision_of_ne {vHat v : ℝ} (hne : vHat ≠ v) :
    decimalPrecision vHat v = ((max 0 (-Real.logb 10 (approxError vHat v)) : ℝ) : EReal) := by
  have herr : approxError vHat v ≠ 0 := mt approxError_eq_zero_iff.mp hne
  simp [decimalPrecision_def, herr]

/-- `decimalPrecision` is nonnegative in `EReal` for all arguments. -/
theorem zero_le_decimalPrecision (vHat v : ℝ) : (0 : EReal) ≤ decimalPrecision vHat v := by
  rw [decimalPrecision_def]
  split_ifs
  · exact le_top
  · exact_mod_cast le_max_left 0 (-Real.logb 10 (approxError vHat v))

/-- Whenever `1 ≤ approxError vHat v`, `decimalPrecision vHat v = 0`. -/
theorem decimalPrecision_eq_zero_of_one_le {vHat v : ℝ} (h : 1 ≤ approxError vHat v) :
    decimalPrecision vHat v = 0 := by
  have hne : approxError vHat v ≠ 0 := by linarith
  have hlog : 0 ≤ Real.logb 10 (approxError vHat v) := Real.logb_nonneg (by norm_num) h
  rw [decimalPrecision_def, ite_eq_right hne, max_eq_left (by linarith), EReal.coe_zero]

/-- Approximating any nonzero target `v` by `0` yields `0` decimal digits of precision. -/
theorem decimalPrecision_zero_left {v : ℝ} (hv : v ≠ 0) : decimalPrecision 0 v = 0 :=
  decimalPrecision_eq_zero_of_one_le (approxError_zero_left hv).ge

/-- Clamped logarithmic lower bound on `decimalPrecision` from an upper bound `0 < B` on
`approxError`. -/
theorem max_zero_le_decimalPrecision_of_approxError_le {vHat v B : ℝ} (hB : 0 < B)
    (h : approxError vHat v ≤ B) :
    ((max 0 (-Real.logb 10 B) : ℝ) : EReal) ≤ decimalPrecision vHat v := by
  rw [decimalPrecision_def]
  split_ifs with hz
  · exact le_top
  · have hpos : 0 < approxError vHat v :=
      lt_of_le_of_ne (approxError_nonneg vHat v) (Ne.symm hz)
    have hlog : Real.logb 10 (approxError vHat v) ≤ Real.logb 10 B :=
      (Real.logb_le_logb (by norm_num) hpos hB).mpr h
    exact EReal.coe_le_coe (max_le_max_left 0 (neg_le_neg hlog))

/-- Unclamped logarithmic lower bound `(-Real.logb 10 B : EReal) ≤ decimalPrecision vHat v` from
`0 < B` and `approxError vHat v ≤ B`. -/
theorem le_decimalPrecision_of_approxError_le {vHat v B : ℝ} (hB : 0 < B)
    (h : approxError vHat v ≤ B) :
    ((-Real.logb 10 B : ℝ) : EReal) ≤ decimalPrecision vHat v :=
  le_trans (EReal.coe_le_coe (le_max_right 0 (-Real.logb 10 B)))
    (max_zero_le_decimalPrecision_of_approxError_le hB h)

/-- `decimalPrecision` is antitone with respect to `approxError`. -/
theorem decimalPrecision_antitone_approxError {vHat₁ v₁ vHat₂ v₂ : ℝ}
    (h : approxError vHat₁ v₁ ≤ approxError vHat₂ v₂) :
    decimalPrecision vHat₂ v₂ ≤ decimalPrecision vHat₁ v₁ := by
  by_cases hz₂ : approxError vHat₂ v₂ = 0
  · have hz₁ : approxError vHat₁ v₁ = 0 :=
      le_antisymm (hz₂ ▸ h) (approxError_nonneg vHat₁ v₁)
    rw [decimalPrecision_def, decimalPrecision_def, ite_eq_left hz₂, ite_eq_left hz₁]
  · have hpos₂ : 0 < approxError vHat₂ v₂ :=
      lt_of_le_of_ne (approxError_nonneg vHat₂ v₂) (Ne.symm hz₂)
    rw [decimalPrecision_of_ne (mt approxError_eq_zero_iff.mpr hz₂)]
    exact max_zero_le_decimalPrecision_of_approxError_le hpos₂ h

/-! ### Floating-point rounding model, `rnBinade` precision, and format bounds -/

/-- Equivalence between `IsBinaryFloat p v` (`1 ≤ p`) and the left-binary-point representation
$v = (-1)^s \cdot (k \cdot 2^{-p}) \cdot 2^e$ with sign bit $s \in \{0, 1\}$, $p$-bit fraction
numerator $0 \le k \le 2^p - 1$ ($0 \le f \le 1 - 2^{-p}$), and exponent $e \in \mathbb{Z}$. -/
theorem isBinaryFloat_iff_leftPoint {p : ℕ} (hp : 1 ≤ p) (v : ℝ) :
    IsBinaryFloat p v ↔
      ∃ (s k : ℕ) (e : ℤ), s ≤ 1 ∧ k ≤ 2 ^ p - 1 ∧
        v = (-1 : ℝ) ^ s * ((k : ℝ) * (2 : ℝ) ^ (-(p : ℤ))) * (2 : ℝ) ^ e := by
  constructor
  · intro hv
    rcases (isBinaryFloat_iff p v).mp hv with rfl | ⟨e₀, m, hm_lo, hm_hi, rfl⟩
    · exact ⟨0, 0, 0, by omega, by omega, by simp⟩
    · refine ⟨if 0 ≤ m then 0 else 1, m.natAbs, e₀ + 1, by split_ifs <;> omega, by omega, ?_⟩
      have hm_eq : (-1 : ℝ) ^ (if 0 ≤ m then 0 else 1) * (m.natAbs : ℝ) = (m : ℝ) := by
        by_cases hm0 : 0 ≤ m
        · have h1 : (m.natAbs : ℤ) = m := by omega
          rw [ite_eq_left hm0, pow_zero, one_mul, ← Int.cast_natCast, h1]
        · have h1 : (m.natAbs : ℤ) = -m := by omega
          rw [ite_eq_right hm0, pow_one, ← Int.cast_natCast, h1, Int.cast_neg]; ring
      calc (m : ℝ) * (2 : ℝ) ^ (e₀ + 1 - (p : ℤ))
          = ((-1 : ℝ) ^ (if 0 ≤ m then 0 else 1) * (m.natAbs : ℝ)) *
              ((2 : ℝ) ^ (-(p : ℤ)) * (2 : ℝ) ^ (e₀ + 1)) := by
            rw [hm_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
        _ = (-1 : ℝ) ^ (if 0 ≤ m then 0 else 1) *
              ((m.natAbs : ℝ) * (2 : ℝ) ^ (-(p : ℤ))) * (2 : ℝ) ^ (e₀ + 1) := by ring
  · rintro ⟨s, k, e, hs, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [isBinaryFloat_zero]
    · have hk_lt : k < 2 ^ p := lt_of_le_of_lt hk (Nat.sub_lt (Nat.two_pow_pos p) zero_lt_one)
      set lg := Nat.log 2 k
      have hlg_lt : lg < p := Nat.log_lt_of_lt_pow hk_pos.ne' hk_lt
      set d := p - 1 - lg
      set k' := k * 2 ^ d
      have hk'_lo : 2 ^ (p - 1) ≤ k' := by
        have h1 : 2 ^ lg * 2 ^ d ≤ k * 2 ^ d :=
          Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hk_pos.ne')
        rwa [← Nat.pow_add, show lg + d = p - 1 by omega] at h1
      have hk'_hi : k' < 2 ^ p := by
        have h2 : k * 2 ^ d < 2 ^ (lg + 1) * 2 ^ d :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by omega) k) (Nat.two_pow_pos d)
        rwa [← Nat.pow_add, show lg + 1 + d = p by omega] at h2
      set m : ℤ := if s = 0 then (k' : ℤ) else -(k' : ℤ)
      have hm_abs : m.natAbs = k' := by dsimp [m]; split_ifs <;> simp
      refine (isBinaryFloat_iff p _).mpr (Or.inr ⟨e - (d : ℤ) - 1, m,
        by rw [hm_abs]; exact hk'_lo, by rw [hm_abs]; exact hk'_hi, ?_⟩)
      have hs_cases : s = 0 ∨ s = 1 := by omega
      have hm_cast : (m : ℝ) = (-1 : ℝ) ^ s * (k : ℝ) * (2 : ℝ) ^ d := by
        rcases hs_cases with rfl | rfl <;> simp [m, k']
      rw [hm_cast, ← zpow_natCast (2 : ℝ) d, mul_assoc ((-1 : ℝ) ^ s * (k : ℝ)),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      calc (-1 : ℝ) ^ s * ((k : ℝ) * (2 : ℝ) ^ (-(p : ℤ))) * (2 : ℝ) ^ e
          = ((-1 : ℝ) ^ s * (k : ℝ)) * ((2 : ℝ) ^ (-(p : ℤ)) * (2 : ℝ) ^ e) := by ring
        _ = ((-1 : ℝ) ^ s * (k : ℝ)) * (2 : ℝ) ^ ((d : ℤ) + (e - (d : ℤ) - 1 + 1 - (p : ℤ))) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring

/-- Uniform zero-exact relative rounding bound `∀ v, approxError (rnd v) v ≤ ε` for a rounding
operator `rnd : ℝ → ℝ` with unit-roundoff parameter `ε`. -/
def IsValidRounding (ε : ℝ) (rnd : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, approxError (rnd v) v ≤ ε

/-- Definitional expansion of `IsValidRounding`. -/
theorem isValidRounding_def (ε : ℝ) (rnd : ℝ → ℝ) :
    IsValidRounding ε rnd = (∀ v : ℝ, approxError (rnd v) v ≤ ε) := by
  rfl

/-- Characterization of `IsValidRounding`. -/
@[simp, grind =] theorem isValidRounding_iff (ε : ℝ) (rnd : ℝ → ℝ) :
    IsValidRounding ε rnd ↔ ∀ v : ℝ, approxError (rnd v) v ≤ ε := by
  rfl

/-- Any rounding operator satisfying `IsValidRounding ε rnd` has `0 ≤ ε`. -/
theorem IsValidRounding.eps_nonneg {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd) :
    0 ≤ ε :=
  le_trans (approxError_nonneg (rnd 0) 0) (hrnd 0)

/-- Any rounding operator with `IsValidRounding ε rnd` and `ε < 1` preserves `0` exactly. -/
theorem IsValidRounding.rnd_zero {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd)
    (hε : ε < 1) : rnd 0 = 0 :=
  (zero_iff_of_approxError_lt_one (lt_of_le_of_lt (hrnd 0) hε)).mpr rfl

/-- Under `IsValidRounding ε rnd` and `ε < 1`, `rnd v = 0` holds if and only if `v = 0`. -/
theorem IsValidRounding.rnd_eq_zero_iff {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd)
    (hε : ε < 1) {v : ℝ} : rnd v = 0 ↔ v = 0 :=
  zero_iff_of_approxError_lt_one (lt_of_le_of_lt (hrnd v) hε)

/-- Under `IsValidRounding ε rnd` and `ε < 1`, rounding preserves nonnegativity. -/
theorem IsValidRounding.rnd_nonneg {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd)
    (hε : ε < 1) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ rnd v :=
  nonneg_of_approxError_lt_one hv (lt_of_le_of_lt (hrnd v) hε)

/-- Under `IsValidRounding ε rnd` and `ε < 1`, rounding preserves strict positivity. -/
theorem IsValidRounding.rnd_pos {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd)
    (hε : ε < 1) {v : ℝ} (hv : 0 < v) : 0 < rnd v :=
  pos_of_approxError_lt_one hv (lt_of_le_of_lt (hrnd v) hε)

/-- Under `IsValidRounding ε rnd` and `ε < 1`, any nonnegative `v` satisfies
`(1 - ε) * v ≤ rnd v ∧ rnd v ≤ (1 + ε) * v`. -/
theorem IsValidRounding.bounds_of_nonneg {ε : ℝ} {rnd : ℝ → ℝ} (hrnd : IsValidRounding ε rnd)
    (hε : ε < 1) {v : ℝ} (hv : 0 ≤ v) :
    (1 - ε) * v ≤ rnd v ∧ rnd v ≤ (1 + ε) * v :=
  (approxError_le_iff_of_nonneg hv hrnd.eps_nonneg (hrnd.rnd_eq_zero_iff hε).symm).mp (hrnd v)

/-- For precision `1 ≤ p`, the binary unit roundoff `unitRoundoff p = 2 ^ (-p)` is strictly less
than `1`. -/
theorem unitRoundoff_lt_one {p : ℕ} (hp : 1 ≤ p) : unitRoundoff p < 1 :=
  lt_of_le_of_lt (unitRoundoff_le_half hp) (by norm_num)

/-- IEEE-754 round-to-nearest-even `rnBinade p` has `approxError` at most `unitRoundoff p`. -/
theorem approxError_rnBinade_le_unitRoundoff (p : ℕ) (v : ℝ) :
    approxError (rnBinade p v) v ≤ unitRoundoff p :=
  approxError_le_of_isFloatRound (isFloatRound_rnBinade p v)

/-- IEEE-754 round-to-nearest-even `rnBinade p` satisfies `IsValidRounding (unitRoundoff p)`. -/
theorem isValidRounding_rnBinade (p : ℕ) :
    IsValidRounding (unitRoundoff p) (rnBinade p) :=
  fun v ↦ approxError_rnBinade_le_unitRoundoff p v

/-- Rounding `v` to precision `p` via `rnBinade p` achieves decimal digit precision at least
`p * log₁₀ 2`. -/
theorem decimalPrecision_rnBinade_ge (p : ℕ) (v : ℝ) :
    (((p : ℝ) * Real.logb 10 2 : ℝ) : EReal) ≤ decimalPrecision (rnBinade p v) v := by
  have hlog : -Real.logb 10 (unitRoundoff p) = (p : ℝ) * Real.logb 10 2 := by
    rw [unitRoundoff_def, zpow_neg, zpow_natCast, Real.logb_inv, Real.logb_pow, neg_neg]
  rw [← hlog]
  exact le_decimalPrecision_of_approxError_le (unitRoundoff_pos p)
    (approxError_rnBinade_le_unitRoundoff p v)

private lemma div_lt_logb_of_pow_lt {b x : ℝ} {m n : ℕ} (hb : 1 < b) (hx : 0 < x)
    (hn : 0 < n) (hpow : b ^ m < x ^ n) :
    (m : ℝ) / (n : ℝ) < Real.logb b x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_lt_iff₀ hn_pos, mul_comm, ← Real.logb_pow,
    Real.lt_logb_iff_rpow_lt hb (pow_pos hx n), Real.rpow_natCast]
  exact hpow

private lemma logb_lt_div_of_pow_lt {b x : ℝ} {m n : ℕ} (hb : 1 < b) (hx : 0 < x)
    (hn : 0 < n) (hpow : x ^ n < b ^ m) :
    Real.logb b x < (m : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [lt_div_iff₀ hn_pos, mul_comm, ← Real.logb_pow,
    Real.logb_lt_iff_lt_rpow hb (pow_pos hx n), Real.rpow_natCast]
  exact hpow

/-- Rational lower bound `59 / 196 < log₁₀ 2` (from `10 ^ 59 < 2 ^ 196`). -/
theorem logb_ten_two_gt : (59 : ℝ) / 196 < Real.logb 10 2 :=
  div_lt_logb_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Rational upper bound `log₁₀ 2 < 28 / 93` (from `2 ^ 93 < 10 ^ 28`). -/
theorem logb_ten_two_lt : Real.logb 10 2 < (28 : ℝ) / 93 :=
  logb_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Rational lower bound `60 / 71 < log₁₀ 7` (from `10 ^ 60 < 7 ^ 71`). -/
theorem logb_ten_seven_gt : (60 : ℝ) / 71 < Real.logb 10 7 :=
  div_lt_logb_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Rational upper bound `log₁₀ 7 < 71 / 84` (from `7 ^ 84 < 10 ^ 71`). -/
theorem logb_ten_seven_lt : Real.logb 10 7 < (71 : ℝ) / 84 :=
  logb_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Rational upper bound `log₂ 7 < 2.9` (from `7 ^ 10 < 2 ^ 29`). -/
theorem logb_two_seven_lt : Real.logb 2 7 < (2.9 : ℝ) := by
  rw [show (2.9 : ℝ) = (29 : ℝ) / 10 by norm_num]
  exact logb_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma decimalPrecision_rnBinade_ge_of_le (p : ℕ) (v : ℝ) {d : ℝ}
    (hd : d ≤ (p : ℝ) * (59 / 196)) :
    (d : EReal) ≤ decimalPrecision (rnBinade p v) v := by
  refine le_trans (EReal.coe_le_coe ?_) (decimalPrecision_rnBinade_ge p v)
  have hlog := logb_ten_two_gt
  nlinarith

/-- Numerical unit-roundoff upper bounds and decimal-precision lower bounds for floating-point
significand sizes `p ∈ {53, 64, 128, 256}`. -/
theorem table1_roundoff_and_precision (v : ℝ) :
    unitRoundoff 53 < (1.12 : ℝ) * 10 ^ (-16 : ℤ) ∧
    unitRoundoff 64 < (5.43 : ℝ) * 10 ^ (-20 : ℤ) ∧
    unitRoundoff 128 < (2.94 : ℝ) * 10 ^ (-39 : ℤ) ∧
    unitRoundoff 256 < (8.64 : ℝ) * 10 ^ (-78 : ℤ) ∧
    ((15.95 : ℝ) : EReal) ≤ decimalPrecision (rnBinade 53 v) v ∧
    ((19.26 : ℝ) : EReal) ≤ decimalPrecision (rnBinade 64 v) v ∧
    ((38.53 : ℝ) : EReal) ≤ decimalPrecision (rnBinade 128 v) v ∧
    ((77.06 : ℝ) : EReal) ≤ decimalPrecision (rnBinade 256 v) v := by
  have hu128 : unitRoundoff 128 < (2.939 : ℝ) * 10 ^ (-39 : ℤ) := by
    rw [unitRoundoff_def]; norm_num
  have hu256 : unitRoundoff 256 < (8.64 : ℝ) * 10 ^ (-78 : ℤ) := by
    have hsq : unitRoundoff 256 = unitRoundoff 128 ^ 2 := by
      rw [unitRoundoff_def, unitRoundoff_def, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [hsq]
    calc unitRoundoff 128 ^ 2
        < ((2.939 : ℝ) * 10 ^ (-39 : ℤ)) ^ 2 :=
          pow_lt_pow_left₀ hu128 (unitRoundoff_pos 128).le (by norm_num)
      _ < (8.64 : ℝ) * 10 ^ (-78 : ℤ) := by norm_num
  refine ⟨by rw [unitRoundoff_def]; norm_num, by rw [unitRoundoff_def]; norm_num,
    lt_trans hu128 (by norm_num), hu256,
    decimalPrecision_rnBinade_ge_of_le 53 v (by norm_num),
    decimalPrecision_rnBinade_ge_of_le 64 v (by norm_num),
    decimalPrecision_rnBinade_ge_of_le 128 v (by norm_num),
    decimalPrecision_rnBinade_ge_of_le 256 v (by norm_num)⟩

private lemma logb_ten_two_lt_sharp : Real.logb 10 2 < (87 : ℝ) / 289 := by
  refine logb_lt_div_of_pow_lt (by norm_num) (by norm_num) (by norm_num) ?_
  rw [show (2 : ℝ) ^ 289 = (2 : ℝ) ^ 196 * (2 : ℝ) ^ 93 by rw [← pow_add]]
  norm_num

/-- Tight two-sided enclosures for the binary unit roundoffs `unitRoundoff p` and baseline decimal
precisions `p * log₁₀ 2` at significand widths `p ∈ {53, 64, 128, 256}`. -/
theorem table1_roundoff_and_precision_sharp :
    ((1.11 : ℝ) * 10 ^ (-16 : ℤ) < unitRoundoff 53 ∧
      unitRoundoff 53 < (1.12 : ℝ) * 10 ^ (-16 : ℤ)) ∧
    ((5.42 : ℝ) * 10 ^ (-20 : ℤ) < unitRoundoff 64 ∧
      unitRoundoff 64 < (5.43 : ℝ) * 10 ^ (-20 : ℤ)) ∧
    ((2.93 : ℝ) * 10 ^ (-39 : ℤ) < unitRoundoff 128 ∧
      unitRoundoff 128 < (2.94 : ℝ) * 10 ^ (-39 : ℤ)) ∧
    ((8.63 : ℝ) * 10 ^ (-78 : ℤ) < unitRoundoff 256 ∧
      unitRoundoff 256 < (8.64 : ℝ) * 10 ^ (-78 : ℤ)) ∧
    ((15.95 : ℝ) < 53 * Real.logb 10 2 ∧ 53 * Real.logb 10 2 < 15.96) ∧
    ((19.26 : ℝ) < 64 * Real.logb 10 2 ∧ 64 * Real.logb 10 2 < 19.27) ∧
    ((38.53 : ℝ) < 128 * Real.logb 10 2 ∧ 128 * Real.logb 10 2 < 38.54) ∧
    ((77.06 : ℝ) < 256 * Real.logb 10 2 ∧ 256 * Real.logb 10 2 < 77.07) := by
  have hu128_lo : (2.9387 : ℝ) * 10 ^ (-39 : ℤ) < unitRoundoff 128 := by
    rw [unitRoundoff_def]; norm_num
  have hu128_hi : unitRoundoff 128 < (2.939 : ℝ) * 10 ^ (-39 : ℤ) := by
    rw [unitRoundoff_def]; norm_num
  have hsq : unitRoundoff 256 = unitRoundoff 128 ^ 2 := by
    rw [unitRoundoff_def, unitRoundoff_def, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hu256_lo : (8.63 : ℝ) * 10 ^ (-78 : ℤ) < unitRoundoff 256 := by
    rw [hsq]
    calc (8.63 : ℝ) * 10 ^ (-78 : ℤ)
        < ((2.9387 : ℝ) * 10 ^ (-39 : ℤ)) ^ 2 := by norm_num
      _ < unitRoundoff 128 ^ 2 :=
          pow_lt_pow_left₀ hu128_lo (by positivity) (by norm_num)
  have hu256_hi : unitRoundoff 256 < (8.64 : ℝ) * 10 ^ (-78 : ℤ) := by
    rw [hsq]
    calc unitRoundoff 128 ^ 2
        < ((2.939 : ℝ) * 10 ^ (-39 : ℤ)) ^ 2 :=
          pow_lt_pow_left₀ hu128_hi (unitRoundoff_pos 128).le (by norm_num)
      _ < (8.64 : ℝ) * 10 ^ (-78 : ℤ) := by norm_num
  have hlog_lo := logb_ten_two_gt
  have hlog_hi := logb_ten_two_lt_sharp
  refine ⟨⟨by rw [unitRoundoff_def]; norm_num, by rw [unitRoundoff_def]; norm_num⟩,
    ⟨by rw [unitRoundoff_def]; norm_num, by rw [unitRoundoff_def]; norm_num⟩,
    ⟨lt_trans (by norm_num) hu128_lo, lt_trans hu128_hi (by norm_num)⟩,
    ⟨hu256_lo, hu256_hi⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Concrete positive rational witness showing that `64`-bit round-to-nearest-even can yield
decimal precision strictly below `19.27`: `q = 1 + 2 ^ (-64)` rounds to `1` under `rnBinade 64`
with `decimalPrecision 1 q = log₁₀ (2 ^ 64 + 1) < 19.27`. -/
theorem exists_rnBinade64_decimalPrecision_lt_19_27 :
    ∃ q : ℚ, 0 < q ∧
      decimalPrecision (rnBinade 64 (q : ℝ)) (q : ℝ) < ((19.27 : ℝ) : EReal) := by
  let q : ℚ := 1 + (2 : ℚ) ^ (-64 : ℤ)
  have hq_pos : (0 : ℚ) < q := by norm_num [q]
  have hq_eq : (q : ℝ) = 1 + unitRoundoff 64 := by
    rw [unitRoundoff_def]
    simp [q]
  have hrnd : rnBinade 64 (q : ℝ) = 1 := by
    rw [hq_eq]
    exact rnBinade_one_add_eq_one_of_le (by norm_num) (unitRoundoff_pos 64).le le_rfl
  have hne : rnBinade 64 (q : ℝ) ≠ (q : ℝ) := by
    rw [hrnd, hq_eq]
    linarith [unitRoundoff_pos 64]
  have herr : approxError (rnBinade 64 (q : ℝ)) (q : ℝ) = ((2 : ℝ) ^ 64 + 1)⁻¹ := by
    have hq_pos_r : (0 : ℝ) < 1 + unitRoundoff 64 := by linarith [unitRoundoff_pos 64]
    rw [hrnd, hq_eq, approxError_of_ne_zero hq_pos_r.ne',
      show 1 - (1 + unitRoundoff 64) = -unitRoundoff 64 by ring, abs_neg,
      abs_of_pos (unitRoundoff_pos 64), abs_of_pos hq_pos_r, unitRoundoff_def, zpow_neg,
      zpow_natCast]
    field_simp
  have hlog_lt : Real.logb 10 ((2 : ℝ) ^ 64 + 1) < (289 : ℝ) / 15 := by
    refine logb_lt_div_of_pow_lt (by norm_num) (by positivity) (by norm_num) ?_
    calc ((2 : ℝ) ^ 64 + 1) ^ 15
        < ((1845 : ℝ) * 10 ^ 16) ^ 15 :=
          pow_lt_pow_left₀ (by norm_num) (by positivity) (by norm_num)
      _ = (1845 : ℝ) ^ 15 * (10 : ℝ) ^ 240 := by ring
      _ < (10 : ℝ) ^ 49 * (10 : ℝ) ^ 240 :=
          mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (10 : ℝ) ^ 289 := by rw [← pow_add]
  refine ⟨q, hq_pos, ?_⟩
  rw [decimalPrecision_of_ne hne, herr, Real.logb_inv, neg_neg]
  exact EReal.coe_lt_coe_iff.mpr (max_lt (by norm_num) (lt_trans hlog_lt (by norm_num)))

/-! ### Interval approximation error and decimal precision -/

/-- Interval approximation error $\delta(\llbracket v^-, v^+ \rrbracket)$: equals
$(v^+ - v^-) / \min(|v^-|, |v^+|)$ when $0 \notin I$, $0$ when $v^- = v^+ = 0$, and $1$ when
$0 \in I$ and $v^- < v^+$. -/
noncomputable def intervalApproxError (I : RealInterval) : ℝ :=
  if ¬ I.mem 0 then (I.hi - I.lo) / min |I.lo| |I.hi|
  else if I.lo = 0 ∧ I.hi = 0 then 0 else 1

/-- Definitional expansion of `intervalApproxError`. -/
theorem intervalApproxError_def (I : RealInterval) :
    intervalApproxError I =
      if ¬ I.mem 0 then (I.hi - I.lo) / min |I.lo| |I.hi|
      else if I.lo = 0 ∧ I.hi = 0 then 0 else 1 := by
  rfl

/-- Evaluation of `intervalApproxError I` when `0 ∉ I`. -/
theorem intervalApproxError_of_not_mem_zero {I : RealInterval} (h0 : ¬ I.mem 0) :
    intervalApproxError I = (I.hi - I.lo) / min |I.lo| |I.hi| := by
  simp [intervalApproxError_def, h0]

/-- Every singleton interval `[x, x]` has zero `intervalApproxError`. -/
@[simp, grind =] theorem intervalApproxError_singleton (x : ℝ) :
    intervalApproxError (RealInterval.singleton x) = 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [intervalApproxError_def]
  · have h0 : ¬ (RealInterval.singleton x).mem 0 := by
      simp [Ne.symm hx]
    rw [intervalApproxError_of_not_mem_zero h0, RealInterval.singleton_lo,
      RealInterval.singleton_hi, sub_self, zero_div]

/-- The zero singleton interval `[0, 0]` has `intervalApproxError` equal to `0`. -/
theorem intervalApproxError_zero_singleton :
    intervalApproxError (RealInterval.singleton 0) = 0 :=
  intervalApproxError_singleton 0

/-- Any non-degenerate interval `I` containing `0` (`I.lo < I.hi`) has
`intervalApproxError I = 1`. -/
theorem intervalApproxError_of_mem_zero_of_lt {I : RealInterval} (h0 : I.mem 0)
    (hlt : I.lo < I.hi) : intervalApproxError I = 1 := by
  have hne : ¬ (I.lo = 0 ∧ I.hi = 0) := fun ⟨h1, h2⟩ ↦ by linarith
  rw [intervalApproxError_def, ite_eq_right (not_not.mpr h0), ite_eq_right hne]

private lemma pos_or_neg_of_not_mem_zero {I : RealInterval} (h0 : ¬ I.mem 0) :
    0 < I.lo ∨ I.hi < 0 := by
  rw [RealInterval.mem_def, not_and_or, not_le, not_le] at h0
  exact h0

private lemma pos_min_abs_of_not_mem_zero {I : RealInterval} (h0 : ¬ I.mem 0) :
    0 < min |I.lo| |I.hi| := by
  rcases pos_or_neg_of_not_mem_zero h0 with hpos | hneg
  · exact lt_min (abs_pos.mpr hpos.ne') (abs_pos.mpr (lt_of_lt_of_le hpos I.le).ne')
  · exact lt_min (abs_pos.mpr (lt_of_le_of_lt I.le hneg).ne) (abs_pos.mpr hneg.ne)

private lemma min_abs_le_abs_of_not_mem_zero {I : RealInterval} (h0 : ¬ I.mem 0)
    {v : ℝ} (hv : I.mem v) :
    min |I.lo| |I.hi| ≤ |v| := by
  obtain ⟨hv_lo, hv_hi⟩ := (RealInterval.mem_def I v).mp hv
  rcases pos_or_neg_of_not_mem_zero h0 with hpos | hneg
  · calc min |I.lo| |I.hi| ≤ |I.lo| := min_le_left _ _
      _ = I.lo := abs_of_pos hpos
      _ ≤ v := hv_lo
      _ = |v| := (abs_of_pos (lt_of_lt_of_le hpos hv_lo)).symm
  · calc min |I.lo| |I.hi| ≤ |I.hi| := min_le_right _ _
      _ = -I.hi := abs_of_neg hneg
      _ ≤ -v := neg_le_neg hv_hi
      _ = |v| := (abs_of_neg (lt_of_le_of_lt hv_hi hneg)).symm

/-- `intervalApproxError I` is nonnegative for every closed interval `I`. -/
theorem intervalApproxError_nonneg (I : RealInterval) : 0 ≤ intervalApproxError I := by
  rw [intervalApproxError_def]
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (sub_nonneg.mpr I.le) (le_min (abs_nonneg _) (abs_nonneg _))

/-- `intervalApproxError I = 0` if and only if `I` is a tight singleton (`I.lo = I.hi`). -/
theorem intervalApproxError_eq_zero_iff {I : RealInterval} :
    intervalApproxError I = 0 ↔ I.lo = I.hi := by
  constructor
  · intro h
    by_cases h0 : I.mem 0
    · by_cases hlt : I.lo < I.hi
      · linarith [intervalApproxError_of_mem_zero_of_lt h0 hlt]
      · exact le_antisymm I.le (not_lt.mp hlt)
    · rw [intervalApproxError_of_not_mem_zero h0, div_eq_zero_iff] at h
      have hsub : I.hi - I.lo = 0 := h.resolve_right (pos_min_abs_of_not_mem_zero h0).ne'
      linarith
  · intro heq
    have hsing : I = RealInterval.singleton I.lo := by ext <;> simp [heq]
    rw [hsing, intervalApproxError_singleton]

/-- Extended-real decimal digit precision of a closed interval `I`: equals `⊤` when
`intervalApproxError I = 0`, and `max 0 (-Real.logb 10 (intervalApproxError I))` otherwise. -/
noncomputable def intervalDecimalPrecision (I : RealInterval) : EReal :=
  if intervalApproxError I = 0 then ⊤
  else ((max 0 (-Real.logb 10 (intervalApproxError I)) : ℝ) : EReal)

/-- Definitional expansion of `intervalDecimalPrecision`. -/
theorem intervalDecimalPrecision_def (I : RealInterval) :
    intervalDecimalPrecision I =
      if intervalApproxError I = 0 then ⊤
      else ((max 0 (-Real.logb 10 (intervalApproxError I)) : ℝ) : EReal) := by
  rfl

/-- `intervalDecimalPrecision I = ⊤` if and only if `I` is tight (`I.lo = I.hi`). -/
theorem intervalDecimalPrecision_eq_top_iff {I : RealInterval} :
    intervalDecimalPrecision I = ⊤ ↔ I.lo = I.hi := by
  rw [intervalDecimalPrecision_def]
  split_ifs with h
  · simp [intervalApproxError_eq_zero_iff.mp h]
  · simp [intervalApproxError_eq_zero_iff.not.mp h]

/-- `intervalDecimalPrecision I` is nonnegative in `EReal` for every interval `I`. -/
theorem zero_le_intervalDecimalPrecision (I : RealInterval) :
    (0 : EReal) ≤ intervalDecimalPrecision I := by
  rw [intervalDecimalPrecision_def]
  split_ifs
  · exact le_top
  · exact_mod_cast le_max_left 0 (-Real.logb 10 (intervalApproxError I))

/-- **Repaired interval approximation-error bound**: whenever `0 ∉ I` or `I.lo = I.hi`, any
`vHat, v ∈ I` satisfy `approxError vHat v ≤ intervalApproxError I`. -/
theorem approxError_le_intervalApproxError_of_not_mem_zero_or_eq {I : RealInterval}
    (hI : ¬ I.mem 0 ∨ I.lo = I.hi) {vHat v : ℝ} (hvHat : I.mem vHat) (hv : I.mem v) :
    approxError vHat v ≤ intervalApproxError I := by
  obtain ⟨hvHat_lo, hvHat_hi⟩ := (RealInterval.mem_def I vHat).mp hvHat
  obtain ⟨hv_lo, hv_hi⟩ := (RealInterval.mem_def I v).mp hv
  rcases hI with h0 | heq
  · have hmin_pos : 0 < min |I.lo| |I.hi| := pos_min_abs_of_not_mem_zero h0
    have hmin_le : min |I.lo| |I.hi| ≤ |v| := min_abs_le_abs_of_not_mem_zero h0 hv
    have hv_ne : v ≠ 0 := abs_pos.mp (lt_of_lt_of_le hmin_pos hmin_le)
    have hdiff : |vHat - v| ≤ I.hi - I.lo := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [approxError_of_ne_zero hv_ne, intervalApproxError_of_not_mem_zero h0]
    calc |vHat - v| / |v|
        ≤ (I.hi - I.lo) / |v| := div_le_div_of_nonneg_right hdiff (abs_nonneg v)
      _ ≤ (I.hi - I.lo) / min |I.lo| |I.hi| :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr I.le) hmin_pos hmin_le
  · have hv_eq : vHat = v := by linarith
    rw [hv_eq, approxError_self]
    exact intervalApproxError_nonneg I

/-- **Unconditional clamped interval error bound**: for every closed interval `I` and all
`vHat, v ∈ I`, `min (approxError vHat v) 1 ≤ intervalApproxError I`. -/
theorem min_approxError_one_le_intervalApproxError {I : RealInterval} {vHat v : ℝ}
    (hvHat : I.mem vHat) (hv : I.mem v) :
    min (approxError vHat v) 1 ≤ intervalApproxError I := by
  by_cases h0 : I.mem 0
  · by_cases heq : I.lo = I.hi
    · exact le_trans (min_le_left _ _)
        (approxError_le_intervalApproxError_of_not_mem_zero_or_eq (Or.inr heq) hvHat hv)
    · rw [intervalApproxError_of_mem_zero_of_lt h0 (lt_of_le_of_ne I.le heq)]
      exact min_le_right _ _
  · exact le_trans (min_le_left _ _)
      (approxError_le_intervalApproxError_of_not_mem_zero_or_eq (Or.inl h0) hvHat hv)

/-- **Counterexample to the unguarded zero-containing interval error inequality**: for every
precision `1 ≤ p`, the binary floating-point interval `I = [0, 1]` with rounded midpoint
`vHat = rnBinade p I.mid = 1 / 2` and rational target `v = 1 / 8 ∈ I` satisfies
`intervalApproxError I = 1 < 3 = approxError vHat v`. -/
theorem exists_mem_interval_approxError_gt {p : ℕ} (hp : 1 ≤ p) :
    ∃ (I : RealInterval) (q : ℚ),
      IsBinaryFloat p I.lo ∧ IsBinaryFloat p I.hi ∧
      I.mem (rnBinade p I.mid) ∧ I.mem (q : ℝ) ∧
      intervalApproxError I = 1 ∧
      approxError (rnBinade p I.mid) (q : ℝ) = 3 ∧
      intervalApproxError I < approxError (rnBinade p I.mid) (q : ℝ) := by
  let I : RealInterval := ⟨0, 1, by norm_num⟩
  have hmid : rnBinade p I.mid = 1 / 2 := by
    rw [RealInterval.mid_def, show ((0 : ℝ) + 1) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      rnBinade_zpow_two hp (-1)]
    norm_num
  have hI : intervalApproxError I = 1 :=
    intervalApproxError_of_mem_zero_of_lt (by rw [RealInterval.mem_mk]; norm_num)
      (by change (0 : ℝ) < 1; norm_num)
  have herr : approxError (rnBinade p I.mid) (((1 / 8 : ℚ) : ℝ)) = 3 := by
    rw [hmid, approxError_of_ne_zero (by norm_num)]
    norm_num
  refine ⟨I, (1 / 8 : ℚ), isBinaryFloat_zero p, isBinaryFloat_one hp, ?_, ?_, hI, herr, ?_⟩
  · rw [hmid, RealInterval.mem_mk]; norm_num
  · rw [RealInterval.mem_mk]; norm_num
  · rw [hI, herr]; norm_num

/-- **Unconditional interval decimal-precision soundness**: for every closed interval `I` and all
`vHat, v ∈ I` (including intervals containing `0`),
`intervalDecimalPrecision I ≤ decimalPrecision vHat v`. -/
theorem intervalDecimalPrecision_le_decimalPrecision {I : RealInterval} {vHat v : ℝ}
    (hvHat : I.mem vHat) (hv : I.mem v) :
    intervalDecimalPrecision I ≤ decimalPrecision vHat v := by
  by_cases h1 : 1 ≤ intervalApproxError I
  · have hne : intervalApproxError I ≠ 0 := by linarith
    have hlog : 0 ≤ Real.logb 10 (intervalApproxError I) := Real.logb_nonneg (by norm_num) h1
    rw [intervalDecimalPrecision_def, ite_eq_right hne, max_eq_left (by linarith), EReal.coe_zero]
    exact zero_le_decimalPrecision vHat v
  · push Not at h1
    have hmin := min_approxError_one_le_intervalApproxError hvHat hv
    have herr_le : approxError vHat v ≤ intervalApproxError I := by
      rcases le_total (approxError vHat v) 1 with hle | hge
      · rwa [min_eq_left hle] at hmin
      · rw [min_eq_right hge] at hmin
        linarith
    by_cases hz : intervalApproxError I = 0
    · have hv_eq : approxError vHat v = 0 :=
        le_antisymm (hz ▸ herr_le) (approxError_nonneg vHat v)
      rw [decimalPrecision_def, ite_eq_left hv_eq]
      exact le_top
    · have hpos : 0 < intervalApproxError I :=
        lt_of_le_of_ne (intervalApproxError_nonneg I) (Ne.symm hz)
      rw [intervalDecimalPrecision_def, ite_eq_right hz]
      exact max_zero_le_decimalPrecision_of_approxError_le hpos herr_le

/-- **Rounded midpoint enclosure**: if `1 ≤ p` and the endpoints `I.lo` and `I.hi` belong to the
radix-2 precision-`p` floating-point grid, then `rnBinade p I.mid` belongs to `I`. -/
theorem mem_rnBinade_mid_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {I : RealInterval}
    (hlo : IsBinaryFloat p I.lo) (hhi : IsBinaryFloat p I.hi) :
    I.mem (rnBinade p I.mid) := by
  have hmid_lo : I.lo ≤ I.mid := by rw [RealInterval.mid_def]; linarith [I.le]
  have hmid_hi : I.mid ≤ I.hi := by rw [RealInterval.mid_def]; linarith [I.le]
  rw [RealInterval.mem_def]
  refine ⟨?_, ?_⟩
  · calc I.lo = rnBinade p I.lo := (rnBinade_eq_self_of_isBinaryFloat hp hlo).symm
      _ ≤ rnBinade p I.mid := rnBinade_mono hp hmid_lo
  · calc rnBinade p I.mid ≤ rnBinade p I.hi := rnBinade_mono hp hmid_hi
      _ = I.hi := rnBinade_eq_self_of_isBinaryFloat hp hhi

/-- **Rounded midpoint decimal-precision guarantee**: for any floating-point interval `I` with
precision-`p` endpoints (`1 ≤ p`) and any enclosed true value `v ∈ I`,
`intervalDecimalPrecision I ≤ decimalPrecision (rnBinade p I.mid) v`. -/
theorem intervalDecimalPrecision_le_decimalPrecision_rnBinade_mid {p : ℕ} (hp : 1 ≤ p)
    {I : RealInterval} (hlo : IsBinaryFloat p I.lo) (hhi : IsBinaryFloat p I.hi)
    {v : ℝ} (hv : I.mem v) :
    intervalDecimalPrecision I ≤ decimalPrecision (rnBinade p I.mid) v :=
  intervalDecimalPrecision_le_decimalPrecision (mem_rnBinade_mid_of_isBinaryFloat hp hlo hhi) hv

end Papers.arxiv_2508_06264
