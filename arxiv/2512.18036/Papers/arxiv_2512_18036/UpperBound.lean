module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Weyers, N. V. Vinodchandran, "Fast
   Rational Search via Stern-Brocot Tree", arXiv:2512.18036 (v1),
   https://arxiv.org/abs/2512.18036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2512_18036.Algorithm

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Cost Analysis and the $2.5849 \log_2 n$ Upper Bound for Compressed Stern–Brocot Search

This module formalizes the real base-2 logarithm bridges for the query cost function
$G(x) = 2\lfloor\log_2 x\rfloor + 1$, the warm-up 1-segment ($3.1547 \log_2 n$) and 2-segment
($2.7024 \log_2 n$) upper bounds, and the 4-segment inductive analysis establishing Theorem 1
($\frac{16}{\log_2 73} \log_2 n \le 2.5849 \log_2 n$) for compressed Stern–Brocot search over every
rational $\alpha \in (0, 1)$ from Sections 3.0 and 3.2 of Connor Weyers and N. V. Vinodchandran,
*Fast Rational Search via Stern-Brocot Tree* (`arXiv:2512.18036v1`).

## Main declarations

- `Papers.arxiv_2512_18036.natLog_two_le_logb`,
  `Papers.arxiv_2512_18036.logb_lt_natLog_two_add_one`,
  `Papers.arxiv_2512_18036.floor_logb_two_eq_natLog`,
  `Papers.arxiv_2512_18036.queryCost_eq_two_mul_floor_logb_add_one`,
  `Papers.arxiv_2512_18036.queryCost_le_two_mul_logb_add_one`:
  real base-2 logarithm bounds bridging $G(x) = 2\lfloor\log_2 x\rfloor + 1$ with `Real.logb 2`.
- `Papers.arxiv_2512_18036.claim_two_query_bound`,
  `Papers.arxiv_2512_18036.rationalSearchTrace`,
  `Papers.arxiv_2512_18036.rationalSearch_trace_spec`:
  denominator-pair update with Claim 2 query count and compressed path execution trace.
- `Papers.arxiv_2512_18036.oneSegConst`, `Papers.arxiv_2512_18036.oneSegApproxConst`,
  `Papers.arxiv_2512_18036.oneSegConst_le_approx`,
  `Papers.arxiv_2512_18036.oneSeg_queryCost_le`,
  `Papers.arxiv_2512_18036.warmup_pathQueryCost_le`,
  `Papers.arxiv_2512_18036.warmup_pathQueryCost_le_approx`,
  `Papers.arxiv_2512_18036.warmup_rat_search_bound_rat`:
  warm-up 1-segment upper bound $\frac{5}{\log_2 3} \log_2 n \le 3.1547 \log_2 n$ along compressed
  paths and for `runRationalSearch` across all $\alpha \in (0, 1)$.
- `Papers.arxiv_2512_18036.twoSegConst`, `Papers.arxiv_2512_18036.twoSegApproxConst`,
  `Papers.arxiv_2512_18036.twoSegConst_le_approx`,
  `Papers.arxiv_2512_18036.twoSeg_queryCost_le`:
  2-segment growth bound and step inequality with constant $\frac{10}{\log_2 13} \le 2.7024$.
- `Papers.arxiv_2512_18036.fourSegConst`, `Papers.arxiv_2512_18036.ratSearchApproxConst`,
  `Papers.arxiv_2512_18036.fourSegConst_le_approx`,
  `Papers.arxiv_2512_18036.segDen_four_step_expansion`,
  `Papers.arxiv_2512_18036.segDen_div_four_step_eq`,
  `Papers.arxiv_2512_18036.fourStepGrowth`,
  `Papers.arxiv_2512_18036.segDen_div_four_step_ge_fourStepGrowth`,
  `Papers.arxiv_2512_18036.four_step_queryCost_le`,
  `Papers.arxiv_2512_18036.base_case_one`, `Papers.arxiv_2512_18036.base_case_two`,
  `Papers.arxiv_2512_18036.base_case_three`, `Papers.arxiv_2512_18036.base_case_four`,
  `Papers.arxiv_2512_18036.pathQueryCost_le_fourSegConst_mul_logb`,
  `Papers.arxiv_2512_18036.pathQueryCost_le_approx_mul_logb`,
  `Papers.arxiv_2512_18036.theorem_one_rat_search_bound`,
  `Papers.arxiv_2512_18036.theorem_one_rat_search_bound_rat`,
  `Papers.arxiv_2512_18036.theorem_one_rat_search_early_bound_rat`,
  `Papers.arxiv_2512_18036.theorem_one_nonvacuity_witness`:
  4-segment recurrence expansion, Equations (2)–(5), base cases $l \in \{1, 2, 3, 4\}$, and
  Theorem 1 proving that Compressed Stern–Brocot Tree Search (`runRationalSearch` and
  `runRationalSearchEarly`) finds any $\alpha \in (0, 1)$ of denominator at most $n$ in at most
  $\frac{16}{\log_2 73} \log_2 n \le 2.5849 \log_2 n$ queries.

## Source correspondence

- Section 3.0 & Claim 2 (`algorithm.tex` lines 9–67, 111–116): `natLog_two_le_logb`,
  `logb_lt_natLog_two_add_one`, `floor_logb_two_eq_natLog`,
  `queryCost_eq_two_mul_floor_logb_add_one`, `queryCost_le_two_mul_logb_add_one`,
  `claim_two_query_bound`, `rationalSearchTrace`, `rationalSearch_trace_spec`.
- Section 3.2 Warm-up (`algorithm.tex` lines 118–142): `oneSegConst`, `oneSegApproxConst`,
  `oneSegConst_le_approx`, `oneSeg_queryCost_le`, `oneSeg_ratio_at_four`,
  `warmup_pathQueryCost_le`, `warmup_pathQueryCost_le_approx`, `warmup_rat_search_bound_rat`.
- Section 3.2 Two-segment bound (`algorithm.tex` line 143): `twoSegConst`, `twoSegApproxConst`,
  `twoSegConst_le_approx`, `twoSeg_segDen_div_ge`, `twoSeg_queryCost_le`,
  `twoSeg_ratio_at_four_four`.
- Section 3.2 Four-segment analysis & Theorem 1 (`algorithm.tex` lines 97–100, 146–401):
  `fourSegConst`, `ratSearchApproxConst`, `fourSegConst_lt_approx`, `fourSegConst_le_approx`,
  `segDen_four_step_expansion`, `segDen_div_four_step_eq`, `fourStepGrowth`,
  `segDen_div_four_step_ge_fourStepGrowth`, `fourStepGrowth_extremal`, `four_step_queryCost_le`,
  `base_case_one`, `base_case_two`, `base_case_three`, `base_case_four`,
  `pathQueryCost_le_fourSegConst_mul_logb`, `pathQueryCost_le_approx_mul_logb`,
  `theorem_one_rat_search_bound`, `theorem_one_rat_search_bound_rat`,
  `theorem_one_rat_search_early_bound_rat`, `theorem_one_nonvacuity_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_18036

/-! ### Part 1: Real Base-2 Logarithm Bridges for $G(x) = 2\lfloor\log_2 x\rfloor + 1$ -/

/-- For $x \ge 1$, the natural base-2 logarithm `Nat.log 2 x` is at most the real base-2 logarithm
`Real.logb 2 x`. -/
theorem natLog_two_le_logb {x : ℕ} (hx : 1 ≤ x) :
    (Nat.log 2 x : ℝ) ≤ Real.logb 2 (x : ℝ) := by
  have hpow : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hpow_real : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by exact_mod_cast hpow
  have hlog_pow : Real.logb 2 ((2 : ℝ) ^ Nat.log 2 x) = (Nat.log 2 x : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [← hlog_pow]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real

/-- For $x \ge 1$, the real base-2 logarithm `Real.logb 2 x` is strictly less than
`Nat.log 2 x + 1`. -/
theorem logb_lt_natLog_two_add_one {x : ℕ} (hx : 1 ≤ x) :
    Real.logb 2 (x : ℝ) < (Nat.log 2 x : ℝ) + 1 := by
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hlt_real : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 x + 1) := by exact_mod_cast hlt
  have hlog_pow : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 x + 1)) = (Nat.log 2 x : ℝ) + 1 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one]
  rw [← hlog_pow]
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast ( Nat.lt_of_lt_of_le Nat.zero_lt_one hx )
  exact (Real.logb_lt_logb_iff (by norm_num) hx_pos (by positivity)).mpr hlt_real

/-- For $x \ge 1$, the integer floor $\lfloor\log_2 x\rfloor$ coincides with `Nat.log 2 x`. -/
theorem floor_logb_two_eq_natLog {x : ℕ} (hx : 1 ≤ x) :
    ⌊Real.logb 2 (x : ℝ)⌋ = (Nat.log 2 x : ℤ) := by
  rw [Int.floor_eq_iff]
  exact ⟨by exact_mod_cast natLog_two_le_logb hx,
    by exact_mod_cast logb_lt_natLog_two_add_one hx⟩

/-- For $x \ge 1$, `queryCost x` equals $2\lfloor\log_2 x\rfloor + 1$ over `ℝ`. -/
theorem queryCost_eq_two_mul_floor_logb_add_one {x : ℕ} (hx : 1 ≤ x) :
    (queryCost x : ℝ) = 2 * (⌊Real.logb 2 (x : ℝ)⌋ : ℝ) + 1 := by
  rw [floor_logb_two_eq_natLog hx, queryCost_def]
  push_cast
  ring

/-- For $x \ge 1$, `(queryCost x : ℝ) ≤ 2 * Real.logb 2 x + 1`. -/
theorem queryCost_le_two_mul_logb_add_one {x : ℕ} (hx : 1 ≤ x) :
    (queryCost x : ℝ) ≤ 2 * Real.logb 2 (x : ℝ) + 1 := by
  have hlog := natLog_two_le_logb hx
  rw [queryCost_def]
  push_cast
  linarith

/-! ### Part 2: Claim 2 Denominator-Pair Update and Compressed Search Trace -/

/-- Given the previous denominator pair $(d_{i-1}, m_{i-1}) = \mathrm{segDenPair}\, xs$, locating a
segment of length $x_i$ updates the denominator pair to
$(d_i, m_i) = (d_{i-1} + x_i m_{i-1}, d_{i-1} + (x_i - 1) m_{i-1})$ using
$\mathrm{expSearchQueries}\, x_i + \mathrm{binSearchQueries}\, x_i = \mathrm{queryCost}\, x_i$
queries (matching the operational execution in `claim_two_expSearch_binSearch`). -/
theorem claim_two_query_bound (xs : List ℕ) (x : ℕ) :
    expSearchQueries x + binSearchQueries x = queryCost x ∧
      segDenPair (xs ++ [x]) =
        (segDen xs + x * prevSegDen xs, segDen xs + (x - 1) * prevSegDen xs) ∧
      pathQueryCost (xs ++ [x]) = pathQueryCost xs + queryCost x := by
  refine ⟨expSearchQueries_add_binSearchQueries x, ?_, pathQueryCost_concat xs x⟩
  rw [Prod.ext_iff, ← segDen_def, ← prevSegDen_def, segDen_concat, prevSegDen_concat]
  exact ⟨rfl, rfl⟩

/-- Execution trace of compressed Stern–Brocot rational search along a compressed segment path `xs`,
recording the terminal bracket-direction state, the output rational, and the total query count. -/
def rationalSearchTrace (xs : List ℕ) : (SBBracket × Direction) × ℚ × ℕ :=
  (traverseCompressed xs, evalCompressedRat xs, pathQueryCost xs)

/-- Definitional formula for `rationalSearchTrace`. -/
theorem rationalSearchTrace_def (xs : List ℕ) :
    rationalSearchTrace xs =
      (traverseCompressed xs, evalCompressedRat xs, pathQueryCost xs) := by
  rfl

/-- Full specification of compressed Stern–Brocot search along any nonempty valid compressed path
`xs`: starting from `(SBBracket.unit, Direction.left)`, the algorithm advances through `xs` via
`compressedStep`, outputs the target rational `evalCompressedRat xs ∈ (0, 1)` in lowest terms with
numerator `segNum xs` and denominator `segDen xs`, and performs `pathQueryCost xs` total queries. -/
theorem rationalSearch_trace_spec {xs : List ℕ} (hxs : ValidCompressedPath xs) (hne : xs ≠ []) :
    (rationalSearchTrace xs).1 = xs.foldl compressedStep (SBBracket.unit, Direction.left) ∧
      (rationalSearchTrace xs).2.1 = (segNum xs : ℚ) / (segDen xs : ℚ) ∧
      0 < (rationalSearchTrace xs).2.1 ∧
      (rationalSearchTrace xs).2.1 < 1 ∧
      (rationalSearchTrace xs).2.1.num = segNum xs ∧
      (rationalSearchTrace xs).2.1.den = segDen xs ∧
      (rationalSearchTrace xs).2.2 =
        (xs.map (fun x ↦ expSearchQueries x + binSearchQueries x)).sum := by
  have hxs' : ∀ y ∈ xs, 1 ≤ y := validCompressedPath_iff.mp hxs
  have hmem := evalCompressedRat_mem_Ioo hxs' hne
  refine ⟨traverseCompressed_def xs, evalCompressedRat_eq_segNum_div_segDen hxs', hmem.1, hmem.2,
    evalCompressedRat_num hxs', evalCompressedRat_den hxs', ?_⟩
  simp [rationalSearchTrace, pathQueryCost_def]

/-! ### Part 3: Helper Inequality for Powers of Two -/

/-- For any natural numbers $b$ and $c$,
$2^{\lfloor(b + c)/2\rfloor} + 2^{\lceil(b + c)/2\rceil} \le 2^b + 2^c$. -/
private theorem two_pow_add_two_pow_ge (b c : ℕ) :
    2 ^ ((b + c) / 2) + 2 ^ ((b + c) - (b + c) / 2) ≤ 2 ^ b + 2 ^ c := by
  set r := (b + c) / 2
  set s := (b + c) - r
  have hrs : r + s = b + c := Nat.add_sub_of_le (Nat.div_le_self (b + c) 2)
  have hnonneg : (0 : ℤ) ≤ ((2 : ℤ) ^ b - (2 : ℤ) ^ r) * ((2 : ℤ) ^ b - (2 : ℤ) ^ s) := by
    rcases ( by omega : b ≤ r ∨ r + 1 ≤ b ) with hbr | hrb
    · have hbs : b ≤ s := by omega
      have h1 : (2 : ℤ) ^ b ≤ (2 : ℤ) ^ r := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hbr
      have h2 : (2 : ℤ) ^ b ≤ (2 : ℤ) ^ s := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hbs
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hrs1 : s ≤ r + 1 := by omega
      have h1 : (2 : ℤ) ^ r ≤ (2 : ℤ) ^ b := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ b)
      have h2 : (2 : ℤ) ^ s ≤ (2 : ℤ) ^ b := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ b)
      exact mul_nonneg (by linarith) (by linarith)
  have hprod : (2 : ℤ) ^ r * (2 : ℤ) ^ s = (2 : ℤ) ^ b * (2 : ℤ) ^ c := by
    rw [← pow_add, ← pow_add, hrs]
  have hmul :
      ((2 : ℤ) ^ b - (2 : ℤ) ^ r) * ((2 : ℤ) ^ b - (2 : ℤ) ^ s) =
        (2 : ℤ) ^ b * (((2 : ℤ) ^ b + (2 : ℤ) ^ c) - ((2 : ℤ) ^ r + (2 : ℤ) ^ s)) := by
    calc
      ((2 : ℤ) ^ b - (2 : ℤ) ^ r) * ((2 : ℤ) ^ b - (2 : ℤ) ^ s) =
          (2 : ℤ) ^ b * (2 : ℤ) ^ b - (2 : ℤ) ^ b * ((2 : ℤ) ^ r + (2 : ℤ) ^ s) +
            (2 : ℤ) ^ r * (2 : ℤ) ^ s := by
        ring
      _ = (2 : ℤ) ^ b * (2 : ℤ) ^ b - (2 : ℤ) ^ b * ((2 : ℤ) ^ r + (2 : ℤ) ^ s) +
            (2 : ℤ) ^ b * (2 : ℤ) ^ c := by
        rw [hprod]
      _ = (2 : ℤ) ^ b * (((2 : ℤ) ^ b + (2 : ℤ) ^ c) - ((2 : ℤ) ^ r + (2 : ℤ) ^ s)) := by
        ring
  rw [hmul] at hnonneg
  have hb_pos : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
  have hsub : (0 : ℤ) ≤ ((2 : ℤ) ^ b + (2 : ℤ) ^ c) - ((2 : ℤ) ^ r + (2 : ℤ) ^ s) :=
    nonneg_of_mul_nonneg_right hnonneg hb_pos
  have hle_int : (2 : ℤ) ^ r + (2 : ℤ) ^ s ≤ (2 : ℤ) ^ b + (2 : ℤ) ^ c := by linarith
  exact_mod_cast hle_int

/-! ### Part 4: Warm-up 1-Segment Upper Bound ($\frac{5}{\log_2 3} \log_2 n \le 3.1547 \log_2 n$) -/

/-- Exact warm-up 1-segment constant $C_1 = 5 / \log_2 3$. -/
noncomputable def oneSegConst : ℝ :=
  5 / Real.logb 2 3

/-- Definitional formula for `oneSegConst`. -/
theorem oneSegConst_def : oneSegConst = 5 / Real.logb 2 3 := by
  rfl

/-- Decimal upper approximation $3.1547 = 31547 / 10000$ to `oneSegConst`. -/
noncomputable def oneSegApproxConst : ℝ :=
  31547 / 10000

/-- Definitional formula for `oneSegApproxConst`. -/
theorem oneSegApproxConst_def : oneSegApproxConst = 31547 / 10000 := by
  rfl

private theorem logb_two_three_pos : 0 < Real.logb 2 3 :=
  Real.logb_pos (by norm_num) (by norm_num)

/-- `oneSegConst` is strictly positive. -/
theorem oneSegConst_pos : 0 < oneSegConst := by
  rw [oneSegConst_def]
  exact div_pos (by norm_num) logb_two_three_pos

/-- Numerical bound $5 / \log_2 3 < 3.1547$, proved via $2^{569} < 3^{359}$. -/
theorem oneSegConst_lt_approx : oneSegConst < oneSegApproxConst := by
  rw [oneSegConst_def, oneSegApproxConst_def, div_lt_iff₀ logb_two_three_pos]
  have hpow : (2 : ℝ) ^ 169 * ((2 : ℝ) ^ 200) ^ 2 < (3 : ℝ) ^ 159 * (3 : ℝ) ^ 200 := by
    norm_num
  have hlog :
      Real.logb 2 ((2 : ℝ) ^ 169 * ((2 : ℝ) ^ 200) ^ 2) <
        Real.logb 2 ((3 : ℝ) ^ 159 * (3 : ℝ) ^ 200) :=
    (Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)).mpr hpow
  have h2 : Real.logb 2 ((2 : ℝ) ^ 169 * ((2 : ℝ) ^ 200) ^ 2) = 569 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h3 : Real.logb 2 ((3 : ℝ) ^ 159 * (3 : ℝ) ^ 200) = 359 * Real.logb 2 3 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
    ring
  rw [h2, h3] at hlog
  linarith

/-- Non-strict numerical bound $5 / \log_2 3 \le 3.1547$. -/
theorem oneSegConst_le_approx : oneSegConst ≤ oneSegApproxConst :=
  le_of_lt oneSegConst_lt_approx

private theorem warmup_pow_le_four_add (m : ℕ) :
    32 * 3 ^ (2 * (m + 4) + 1) ≤ (2 ^ (m + 4)) ^ 5 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      32 * 3 ^ (2 * (m + 1 + 4) + 1) = 9 * (32 * 3 ^ (2 * (m + 4) + 1)) := by ring
      _ ≤ 9 * (2 ^ (m + 4)) ^ 5 := Nat.mul_le_mul_left 9 ih
      _ ≤ 32 * (2 ^ (m + 4)) ^ 5 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 ^ (m + 1 + 4)) ^ 5 := by ring

private theorem warmup_pow_ineq (k : ℕ) :
    32 * 3 ^ (2 * k + 1) ≤ (2 + 2 ^ k) ^ 5 := by
  rcases lt_or_ge k 4 with hk | hk
  · interval_cases k <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (warmup_pow_le_four_add m).trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) 5)

/-- Single-segment warm-up inequality: for all $x \ge 1$,
$G(x) \le \frac{5}{\log_2 3} \log_2(1 + x / 2)$. -/
theorem oneSeg_queryCost_le {x : ℕ} (hx : 1 ≤ x) :
    (queryCost x : ℝ) ≤ oneSegConst * Real.logb 2 (1 + (x : ℝ) / 2) := by
  set k := Nat.log 2 x
  have hk_pow : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hk_real : (2 : ℝ) ^ k ≤ (x : ℝ) := by exact_mod_cast hk_pow
  have hineq_nat : 32 * 3 ^ (2 * k + 1) ≤ (2 + 2 ^ k) ^ 5 := warmup_pow_ineq k
  have hineq_real : (32 : ℝ) * (3 : ℝ) ^ (2 * k + 1) ≤ (2 + (2 : ℝ) ^ k) ^ 5 := by
    exact_mod_cast hineq_nat
  have hpow_le : (3 : ℝ) ^ (2 * k + 1) ≤ (1 + (x : ℝ) / 2) ^ 5 := by
    have hstep1 : (3 : ℝ) ^ (2 * k + 1) ≤ ((2 + (2 : ℝ) ^ k) / 2) ^ 5 := by
      rw [div_pow]
      linarith
    have hstep2 : ((2 + (2 : ℝ) ^ k) / 2) ^ 5 ≤ (1 + (x : ℝ) / 2) ^ 5 := by
      gcongr
      linarith
    exact hstep1.trans hstep2
  have hlog :
      Real.logb 2 ((3 : ℝ) ^ (2 * k + 1)) ≤ Real.logb 2 ((1 + (x : ℝ) / 2) ^ 5) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
  rw [Real.logb_pow, Real.logb_pow] at hlog
  rw [oneSegConst_def, queryCost_def, div_mul_eq_mul_div, le_div_iff₀ logb_two_three_pos]
  exact_mod_cast hlog

/-- At the extremal segment length $x = 4$, the warm-up step inequality holds with equality:
$G(4) = 5 = \frac{5}{\log_2 3} \log_2(1 + 4 / 2)$. -/
theorem oneSeg_ratio_at_four :
    (queryCost 4 : ℝ) = oneSegConst * Real.logb 2 (1 + (4 : ℝ) / 2) := by
  rw [queryCost_four, oneSegConst_def, show (1 : ℝ) + 4 / 2 = 3 by norm_num,
    div_mul_cancel₀ _ (ne_of_gt logb_two_three_pos)]
  norm_num

/-- Single-segment denominator ratio lower bound: for any valid compressed path `xs` and segment
$x$, $1 + x / 2 \le d_l / d_{l-1}$. -/
theorem one_add_half_le_segDen_div {xs : List ℕ} (hxs : ValidCompressedPath xs) (x : ℕ) :
    1 + (x : ℝ) / 2 ≤ (segDen (xs ++ [x]) : ℝ) / (segDen xs : ℝ) := by
  have hd_pos : (0 : ℝ) < (segDen xs : ℝ) := Nat.cast_pos.mpr (segDen_pos xs)
  have hm_div : (1 : ℝ) / 2 ≤ (prevSegDen xs : ℝ) / (segDen xs : ℝ) :=
    one_half_le_prevSegDen_div_segDen_real (validCompressedPath_iff.mp hxs)
  have hsplit :
      (segDen (xs ++ [x]) : ℝ) / (segDen xs : ℝ) =
        1 + (x : ℝ) * ((prevSegDen xs : ℝ) / (segDen xs : ℝ)) := by
    rw [segDen_concat]
    push_cast
    rw [add_div, div_self (ne_of_gt hd_pos), mul_div_assoc]
  rw [hsplit]
  have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  nlinarith

/-- Warm-up 1-segment path query bound with the exact constant $C_1 = 5 / \log_2 3$: for any valid
compressed path `xs`, $\sum_{i=1}^l G(x_i) \le \frac{5}{\log_2 3} \log_2 d_l$. -/
theorem warmup_pathQueryCost_le {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    (pathQueryCost xs : ℝ) ≤ oneSegConst * Real.logb 2 (segDen xs : ℝ) := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton init x ih =>
    have hxs' : ∀ y ∈ init ++ [x], 1 ≤ y := validCompressedPath_iff.mp hxs
    have hinit : ValidCompressedPath init :=
      validCompressedPath_iff.mpr (fun y hy ↦ hxs' y (List.mem_append_left [x] hy))
    have hx : 1 ≤ x := hxs' x (by simp)
    have hstep := oneSeg_queryCost_le hx
    have hratio := one_add_half_le_segDen_div hinit x
    have hd_init_pos : (0 : ℝ) < (segDen init : ℝ) := Nat.cast_pos.mpr (segDen_pos init)
    have hd_next_pos : (0 : ℝ) < (segDen (init ++ [x]) : ℝ) :=
      Nat.cast_pos.mpr (segDen_pos (init ++ [x]))
    have hlog_ratio :
        Real.logb 2 (1 + (x : ℝ) / 2) ≤
          Real.logb 2 ((segDen (init ++ [x]) : ℝ) / (segDen init : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio
    have hlog_div :
        Real.logb 2 ((segDen (init ++ [x]) : ℝ) / (segDen init : ℝ)) =
          Real.logb 2 (segDen (init ++ [x]) : ℝ) - Real.logb 2 (segDen init : ℝ) :=
      Real.logb_div (ne_of_gt hd_next_pos) (ne_of_gt hd_init_pos)
    rw [pathQueryCost_concat, Nat.cast_add]
    have hC_pos : 0 ≤ oneSegConst := le_of_lt oneSegConst_pos
    have hmul :
        oneSegConst * Real.logb 2 (1 + (x : ℝ) / 2) ≤
          oneSegConst *
            (Real.logb 2 (segDen (init ++ [x]) : ℝ) - Real.logb 2 (segDen init : ℝ)) := by
      rw [← hlog_div]
      exact mul_le_mul_of_nonneg_left hlog_ratio hC_pos
    linarith [ih hinit]

/-- Warm-up 1-segment path query bound with decimal constant $3.1547$: for any valid compressed
path `xs`, $\sum_{i=1}^l G(x_i) \le 3.1547 \log_2 d_l$. -/
theorem warmup_pathQueryCost_le_approx {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    (pathQueryCost xs : ℝ) ≤ oneSegApproxConst * Real.logb 2 (segDen xs : ℝ) := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (segDen xs : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_segDen xs)
  exact (warmup_pathQueryCost_le hxs).trans
    (mul_le_mul_of_nonneg_right oneSegConst_le_approx hlog_nonneg)

/-- Warm-up 1-segment oracle query bound for Compressed Stern–Brocot Tree Search: for every
rational $\alpha \in (0, 1)$ and any bounds $n, \mathrm{segFuel}, \mathrm{expFuel} \ge
\alpha.\mathrm{den}$, `runRationalSearch (ratOracle α) segFuel expFuel` outputs $\alpha$ using at
most $\frac{5}{\log_2 3} \log_2 n \le 3.1547 \log_2 n$ comparison queries. -/
theorem warmup_rat_search_bound_rat {α : ℚ} (h0 : 0 < α) (h1 : α < 1)
    {n segFuel expFuel : ℕ} (hn : α.den ≤ n) (hseg : α.den ≤ segFuel) (hexp : α.den ≤ expFuel) :
    ∃ q : ℕ,
      runRationalSearch (ratOracle α) segFuel expFuel = some (α, q) ∧
      (q : ℝ) ≤ (5 / Real.logb 2 3) * Real.logb 2 (n : ℝ) ∧
      (q : ℝ) ≤ (31547 / 10000) * Real.logb 2 (n : ℝ) := by
  set xs := compressedPathOfRat α h0 h1
  have hxs : ValidCompressedPath xs := validCompressedPath_compressedPathOfRat h0 h1
  have hden : segDen xs = α.den := segDen_compressedPathOfRat h0 h1
  have hdn : segDen xs ≤ n := hden ▸ hn
  have hlog_le : Real.logb 2 (segDen xs : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (segDen_pos xs))
      (by exact_mod_cast hdn)
  have hexact : (pathQueryCost xs : ℝ) ≤ (5 / Real.logb 2 3) * Real.logb 2 (n : ℝ) := by
    rw [← oneSegConst_def]
    exact (warmup_pathQueryCost_le hxs).trans
      (mul_le_mul_of_nonneg_left hlog_le (le_of_lt oneSegConst_pos))
  have happrox : (pathQueryCost xs : ℝ) ≤ (31547 / 10000) * Real.logb 2 (n : ℝ) := by
    rw [← oneSegApproxConst_def]
    exact (warmup_pathQueryCost_le_approx hxs).trans
      (mul_le_mul_of_nonneg_left hlog_le (by rw [oneSegApproxConst_def]; norm_num))
  exact ⟨pathQueryCost xs, runRationalSearch_of_mem_Ioo h0 h1 hseg hexp, hexact, happrox⟩

/-! ### Part 5: Two-Segment Upper Bound ($\frac{10}{\log_2 13} \log_2 n \le 2.7024 \log_2 n$) -/

/-- Exact 2-segment constant $C_2 = 10 / \log_2 13$. -/
noncomputable def twoSegConst : ℝ :=
  10 / Real.logb 2 13

/-- Definitional formula for `twoSegConst`. -/
theorem twoSegConst_def : twoSegConst = 10 / Real.logb 2 13 := by
  rfl

/-- Decimal upper approximation $2.7024 = 27024 / 10000$ to `twoSegConst`. -/
noncomputable def twoSegApproxConst : ℝ :=
  27024 / 10000

/-- Definitional formula for `twoSegApproxConst`. -/
theorem twoSegApproxConst_def : twoSegApproxConst = 27024 / 10000 := by
  rfl

private theorem logb_two_thirteen_pos : 0 < Real.logb 2 13 :=
  Real.logb_pos (by norm_num) (by norm_num)

/-- `twoSegConst` is strictly positive. -/
theorem twoSegConst_pos : 0 < twoSegConst := by
  rw [twoSegConst_def]
  exact div_pos (by norm_num) logb_two_thirteen_pos

/-- Numerical bound $10 / \log_2 13 < 2.7024$, proved via $2^{877} < 13^{237}$. -/
theorem twoSegConst_lt_approx : twoSegConst < twoSegApproxConst := by
  rw [twoSegConst_def, twoSegApproxConst_def, div_lt_iff₀ logb_two_thirteen_pos]
  have hpow : (2 : ℝ) ^ 77 * ((2 : ℝ) ^ 200) ^ 4 < (13 : ℝ) ^ 37 * (13 : ℝ) ^ 200 := by
    norm_num
  have hlog :
      Real.logb 2 ((2 : ℝ) ^ 77 * ((2 : ℝ) ^ 200) ^ 4) <
        Real.logb 2 ((13 : ℝ) ^ 37 * (13 : ℝ) ^ 200) :=
    (Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)).mpr hpow
  have h2 : Real.logb 2 ((2 : ℝ) ^ 77 * ((2 : ℝ) ^ 200) ^ 4) = 877 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h13 : Real.logb 2 ((13 : ℝ) ^ 37 * (13 : ℝ) ^ 200) = 237 * Real.logb 2 13 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
    ring
  rw [h2, h13] at hlog
  linarith

/-- Non-strict numerical bound $10 / \log_2 13 \le 2.7024$. -/
theorem twoSegConst_le_approx : twoSegConst ≤ twoSegApproxConst :=
  le_of_lt twoSegConst_lt_approx

/-- Two-segment denominator growth inequality: for any valid compressed path `xs` and segments
$x_1 \ge 1$ and $x_2$,
$1 + (x_1 + x_2 + x_1 x_2) / 2 \le d_l / d_{l-2}$. -/
theorem twoSeg_segDen_div_ge {xs : List ℕ} (hxs : ValidCompressedPath xs) {x₁ : ℕ}
    (hx₁ : 1 ≤ x₁) (x₂ : ℕ) :
    1 + ((x₁ : ℝ) + x₂ + x₁ * x₂) / 2 ≤
      (segDen (xs ++ [x₁, x₂]) : ℝ) / (segDen xs : ℝ) := by
  have hd_pos : (0 : ℝ) < (segDen xs : ℝ) := Nat.cast_pos.mpr (segDen_pos xs)
  have hm_div : (1 : ℝ) / 2 ≤ (prevSegDen xs : ℝ) / (segDen xs : ℝ) :=
    one_half_le_prevSegDen_div_segDen_real (validCompressedPath_iff.mp hxs)
  have hexp :
      (segDen (xs ++ [x₁, x₂]) : ℝ) =
        (1 + (x₂ : ℝ)) * (segDen xs : ℝ) +
          ((x₁ : ℝ) + ((x₁ : ℝ) - 1) * (x₂ : ℝ)) * (prevSegDen xs : ℝ) := by
    have hassoc : xs ++ [x₁, x₂] = (xs ++ [x₁]) ++ [x₂] := by simp
    rw [hassoc, segDen_concat, segDen_concat, prevSegDen_concat]
    push_cast
    rw [Nat.cast_sub hx₁, Nat.cast_one]
    ring
  have hsplit :
      (segDen (xs ++ [x₁, x₂]) : ℝ) / (segDen xs : ℝ) =
        (1 + (x₂ : ℝ)) +
          ((x₁ : ℝ) + ((x₁ : ℝ) - 1) * (x₂ : ℝ)) * ((prevSegDen xs : ℝ) / (segDen xs : ℝ)) := by
    rw [hexp, add_div, mul_div_cancel_right₀ _ (ne_of_gt hd_pos), mul_div_assoc]
  rw [hsplit]
  have hx₁_real : (1 : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx₁
  have hx₂_nonneg : (0 : ℝ) ≤ (x₂ : ℝ) := Nat.cast_nonneg x₂
  have hcoeff_nonneg : 0 ≤ (x₁ : ℝ) + ((x₁ : ℝ) - 1) * (x₂ : ℝ) := by nlinarith
  nlinarith

private theorem twoSeg_pow_le_seven_add (m : ℕ) :
    32 * 13 ^ (m + 7 + 1) ≤ (2 ^ (m + 7)) ^ 5 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      32 * 13 ^ (m + 1 + 7 + 1) = 13 * (32 * 13 ^ (m + 7 + 1)) := by ring
      _ ≤ 13 * (2 ^ (m + 7)) ^ 5 := Nat.mul_le_mul_left 13 ih
      _ ≤ 32 * (2 ^ (m + 7)) ^ 5 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 ^ (m + 1 + 7)) ^ 5 := by ring

private theorem twoSeg_pow_ineq (K : ℕ) :
    32 * 13 ^ (K + 1) ≤ (2 + (2 ^ (K / 2) + 2 ^ (K - K / 2)) + 2 ^ K) ^ 5 := by
  rcases lt_or_ge K 7 with hK | hK
  · interval_cases K <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
    exact (twoSeg_pow_le_seven_add m).trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) 5)

/-- Two-segment step inequality: for all $x_1, x_2 \ge 1$,
$G(x_1) + G(x_2) \le \frac{10}{\log_2 13} \log_2(1 + (x_1 + x_2 + x_1 x_2) / 2)$. -/
theorem twoSeg_queryCost_le {x₁ x₂ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) :
    (queryCost x₁ + queryCost x₂ : ℝ) ≤
      twoSegConst * Real.logb 2 (1 + ((x₁ : ℝ) + x₂ + x₁ * x₂) / 2) := by
  set k₁ := Nat.log 2 x₁
  set k₂ := Nat.log 2 x₂
  set K := k₁ + k₂
  have hk₁ : 2 ^ k₁ ≤ x₁ := Nat.pow_log_le_self 2 (by omega)
  have hk₂ : 2 ^ k₂ ≤ x₂ := Nat.pow_log_le_self 2 (by omega)
  have hsum : 2 ^ (K / 2) + 2 ^ (K - K / 2) ≤ x₁ + x₂ :=
    (two_pow_add_two_pow_ge k₁ k₂).trans (Nat.add_le_add hk₁ hk₂)
  have hprod : 2 ^ K ≤ x₁ * x₂ := by
    rw [pow_add]
    exact Nat.mul_le_mul hk₁ hk₂
  have hbase_nat :
      2 + (2 ^ (K / 2) + 2 ^ (K - K / 2)) + 2 ^ K ≤ 2 + x₁ + x₂ + x₁ * x₂ := by
    omega
  have hpow_nat : 32 * 13 ^ (K + 1) ≤ (2 + x₁ + x₂ + x₁ * x₂) ^ 5 :=
    (twoSeg_pow_ineq K).trans (Nat.pow_le_pow_left hbase_nat 5)
  have hpow_real : (32 : ℝ) * (13 : ℝ) ^ (K + 1) ≤ (2 + (x₁ : ℝ) + x₂ + x₁ * x₂) ^ 5 := by
    exact_mod_cast hpow_nat
  have hstep : (13 : ℝ) ^ (K + 1) ≤ (1 + ((x₁ : ℝ) + x₂ + x₁ * x₂) / 2) ^ 5 := by
    have hdiv :
        1 + ((x₁ : ℝ) + x₂ + x₁ * x₂) / 2 = (2 + (x₁ : ℝ) + x₂ + x₁ * x₂) / 2 := by
      ring
    rw [hdiv, div_pow]
    linarith
  have hlog :
      Real.logb 2 ((13 : ℝ) ^ (K + 1)) ≤
        Real.logb 2 ((1 + ((x₁ : ℝ) + x₂ + x₁ * x₂) / 2) ^ 5) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hstep
  rw [Real.logb_pow, Real.logb_pow] at hlog
  rw [twoSegConst_def, queryCost_def, queryCost_def, div_mul_eq_mul_div,
    le_div_iff₀ logb_two_thirteen_pos]
  have hcost : ((2 * k₁ + 1 : ℕ) : ℝ) + ((2 * k₂ + 1 : ℕ) : ℝ) = 2 * ((K + 1 : ℕ) : ℝ) := by
    push_cast [K]
    ring
  rw [hcost]
  linarith

/-- Extremal equality for the 2-segment step bound at $(x_1, x_2) = (4, 4)$. -/
theorem twoSeg_ratio_at_four_four :
    (queryCost 4 + queryCost 4 : ℝ) =
      twoSegConst * Real.logb 2 (1 + ((4 : ℝ) + 4 + 4 * 4) / 2) := by
  rw [queryCost_four, twoSegConst_def,
    show (1 : ℝ) + (4 + 4 + 4 * 4) / 2 = 13 by norm_num,
    div_mul_cancel₀ _ (ne_of_gt logb_two_thirteen_pos)]
  norm_num

/-! ### Part 6: Four-Segment Inductive Analysis and Theorem 1 ($\frac{16}{\log_2 73} \le 2.5849$) -/

/-- Exact 4-segment query constant $C = 16 / \log_2 73$. -/
noncomputable def fourSegConst : ℝ :=
  16 / Real.logb 2 73

/-- Definitional formula for `fourSegConst`. -/
theorem fourSegConst_def : fourSegConst = 16 / Real.logb 2 73 := by
  rfl

/-- Decimal upper-bound constant $2.5849 = 25849 / 10000$ from the main theorem. -/
noncomputable def ratSearchApproxConst : ℝ :=
  25849 / 10000

/-- Definitional formula for `ratSearchApproxConst`. -/
theorem ratSearchApproxConst_def : ratSearchApproxConst = 25849 / 10000 := by
  rfl

private theorem logb_two_seventyThree_pos : 0 < Real.logb 2 73 :=
  Real.logb_pos (by norm_num) (by norm_num)

/-- `fourSegConst` is strictly positive. -/
theorem fourSegConst_pos : 0 < fourSegConst := by
  rw [fourSegConst_def]
  exact div_pos (by norm_num) logb_two_seventyThree_pos

/-- Strict numerical bound $16 / \log_2 73 < 2.5849$, proved via $2^{1337} < 73^{216}$. -/
theorem fourSegConst_lt_approx : fourSegConst < ratSearchApproxConst := by
  rw [fourSegConst_def, ratSearchApproxConst_def, div_lt_iff₀ logb_two_seventyThree_pos]
  have hpow : (2 : ℝ) ^ 137 * ((2 : ℝ) ^ 200) ^ 6 < (73 : ℝ) ^ 16 * (73 : ℝ) ^ 200 := by
    norm_num
  have hlog :
      Real.logb 2 ((2 : ℝ) ^ 137 * ((2 : ℝ) ^ 200) ^ 6) <
        Real.logb 2 ((73 : ℝ) ^ 16 * (73 : ℝ) ^ 200) :=
    (Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)).mpr hpow
  have h2 : Real.logb 2 ((2 : ℝ) ^ 137 * ((2 : ℝ) ^ 200) ^ 6) = 1337 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h73 : Real.logb 2 ((73 : ℝ) ^ 16 * (73 : ℝ) ^ 200) = 216 * Real.logb 2 73 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
    ring
  rw [h2, h73] at hlog
  linarith

/-- Non-strict numerical bound $16 / \log_2 73 \le 2.5849$. -/
theorem fourSegConst_le_approx : fourSegConst ≤ ratSearchApproxConst :=
  le_of_lt fourSegConst_lt_approx

/-- Four-step denominator expansion expressing $d_l = \mathrm{segDen}(\mathrm{init} \mathbin{+\!\!+}
[x_1, x_2, x_3, x_4])$ in terms of $d_{l-4} = \mathrm{segDen}\,\mathrm{init}$ and
$m_{l-4} = \mathrm{prevSegDen}\,\mathrm{init}$ when $x_1, x_2, x_3 \ge 1$. -/
theorem segDen_four_step_expansion (init : List ℕ) {x₁ x₂ x₃ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂)
    (hx₃ : 1 ≤ x₃) (x₄ : ℕ) :
    (segDen (init ++ [x₁, x₂, x₃, x₄]) : ℤ) =
      ((segDen init : ℤ) + (x₁ : ℤ) * (prevSegDen init : ℤ)) *
          (1 + (x₃ : ℤ) + (x₄ : ℤ) * (x₃ : ℤ)) +
        ((segDen init : ℤ) + ((x₁ : ℤ) - 1) * (prevSegDen init : ℤ)) *
          ((x₂ : ℤ) + (x₃ : ℤ) * (x₂ : ℤ) + (x₄ : ℤ) * (x₃ : ℤ) * (x₂ : ℤ) -
            (x₃ : ℤ) - (x₄ : ℤ) * (x₃ : ℤ) + (x₄ : ℤ)) := by
  have hassoc : init ++ [x₁, x₂, x₃, x₄] = (((init ++ [x₁]) ++ [x₂]) ++ [x₃]) ++ [x₄] := by
    simp
  rw [hassoc]
  simp only [segDen_concat, prevSegDen_concat]
  zify [hx₁, hx₂, hx₃]
  ring

/-- Four-step denominator ratio identity over `ℝ` expressing
$d_l / d_{l-4}$ in terms of $m_{l-4} / d_{l-4}$ and $(x_1, x_2, x_3, x_4)$ for
$x_1, x_2, x_3 \ge 1$. -/
theorem segDen_div_four_step_eq (init : List ℕ) {x₁ x₂ x₃ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂)
    (hx₃ : 1 ≤ x₃) (x₄ : ℕ) :
    (segDen (init ++ [x₁, x₂, x₃, x₄]) : ℝ) / (segDen init : ℝ) =
      (1 + (x₁ : ℝ) * ((prevSegDen init : ℝ) / (segDen init : ℝ))) *
          (1 + (x₃ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ)) +
        (1 + ((x₁ : ℝ) - 1) * ((prevSegDen init : ℝ) / (segDen init : ℝ))) *
          ((x₂ : ℝ) + (x₃ : ℝ) * (x₂ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ) * (x₂ : ℝ) -
            (x₃ : ℝ) - (x₄ : ℝ) * (x₃ : ℝ) + (x₄ : ℝ)) := by
  have hd_pos : (0 : ℝ) < (segDen init : ℝ) := Nat.cast_pos.mpr (segDen_pos init)
  have hexp_int := segDen_four_step_expansion init hx₁ hx₂ hx₃ x₄
  have hexp_real :
      (segDen (init ++ [x₁, x₂, x₃, x₄]) : ℝ) =
        ((segDen init : ℝ) + (x₁ : ℝ) * (prevSegDen init : ℝ)) *
            (1 + (x₃ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ)) +
          ((segDen init : ℝ) + ((x₁ : ℝ) - 1) * (prevSegDen init : ℝ)) *
            ((x₂ : ℝ) + (x₃ : ℝ) * (x₂ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ) * (x₂ : ℝ) -
              (x₃ : ℝ) - (x₄ : ℝ) * (x₃ : ℝ) + (x₄ : ℝ)) := by
    exact_mod_cast hexp_int
  rw [hexp_real]
  have hd_ne : (segDen init : ℝ) ≠ 0 := ne_of_gt hd_pos
  field_simp [hd_ne]

/-- Four-segment denominator growth factor
$$1 + \frac{x_4 + x_3 + x_2 + x_1 + x_4 x_3 + x_3 x_2 + x_2 x_1 + x_4 x_1 +
x_4 x_3 x_2 + x_3 x_2 x_1 + x_4 x_3 x_2 x_1}{2}$$
obtained by substituting $m_{l-4} / d_{l-4} \ge 1 / 2$ into $d_l / d_{l-4}$. -/
noncomputable def fourStepGrowth (x₁ x₂ x₃ x₄ : ℕ) : ℝ :=
  1 + ((x₄ : ℝ) + x₃ + x₂ + x₁ + x₄ * x₃ + x₃ * x₂ + x₂ * x₁ + x₄ * x₁ +
    x₄ * x₃ * x₂ + x₃ * x₂ * x₁ + x₄ * x₃ * x₂ * x₁) / 2

/-- Definitional formula for `fourStepGrowth`. -/
theorem fourStepGrowth_def (x₁ x₂ x₃ x₄ : ℕ) :
    fourStepGrowth x₁ x₂ x₃ x₄ =
      1 + ((x₄ : ℝ) + x₃ + x₂ + x₁ + x₄ * x₃ + x₃ * x₂ + x₂ * x₁ + x₄ * x₁ +
        x₄ * x₃ * x₂ + x₃ * x₂ * x₁ + x₄ * x₃ * x₂ * x₁) / 2 := by
  rfl

/-- Algebraic identity showing that `fourStepGrowth x₁ x₂ x₃ x₄` equals the right-hand side of
`segDen_div_four_step_eq` evaluated at $m_{l-4} / d_{l-4} = 1 / 2$. -/
theorem fourStepGrowth_eq_subst_half (x₁ x₂ x₃ x₄ : ℕ) :
    fourStepGrowth x₁ x₂ x₃ x₄ =
      (1 + (x₁ : ℝ) / 2) * (1 + (x₃ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ)) +
        (1 + ((x₁ : ℝ) - 1) / 2) *
          ((x₂ : ℝ) + (x₃ : ℝ) * (x₂ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ) * (x₂ : ℝ) -
            (x₃ : ℝ) - (x₄ : ℝ) * (x₃ : ℝ) + (x₄ : ℝ)) := by
  rw [fourStepGrowth_def]
  ring

/-- Four-step denominator ratio lower bound: for any valid compressed path `init` and segments
$x_1, x_2, x_3 \ge 1$ and $x_4$,
$\mathrm{fourStepGrowth}\, x_1\, x_2\, x_3\, x_4 \le
\mathrm{segDen}(\mathrm{init} \mathbin{+\!\!+} [x_1, x_2, x_3, x_4]) /
\mathrm{segDen}\,\mathrm{init}$. -/
theorem segDen_div_four_step_ge_fourStepGrowth {init : List ℕ} (hinit : ValidCompressedPath init)
    {x₁ x₂ x₃ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃) (x₄ : ℕ) :
    fourStepGrowth x₁ x₂ x₃ x₄ ≤
      (segDen (init ++ [x₁, x₂, x₃, x₄]) : ℝ) / (segDen init : ℝ) := by
  rw [segDen_div_four_step_eq init hx₁ hx₂ hx₃ x₄, fourStepGrowth_eq_subst_half]
  have hm_div : (1 : ℝ) / 2 ≤ (prevSegDen init : ℝ) / (segDen init : ℝ) :=
    one_half_le_prevSegDen_div_segDen_real (validCompressedPath_iff.mp hinit)
  have hx₁_real : (1 : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx₁
  have hx₂_real : (1 : ℝ) ≤ (x₂ : ℝ) := by exact_mod_cast hx₂
  have hx₃_real : (1 : ℝ) ≤ (x₃ : ℝ) := by exact_mod_cast hx₃
  have hx₄_nonneg : (0 : ℝ) ≤ (x₄ : ℝ) := Nat.cast_nonneg x₄
  have hfac1_nonneg : 0 ≤ (x₁ : ℝ) * (1 + (x₃ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ)) := by positivity
  have hfac2_eq :
      (x₂ : ℝ) + (x₃ : ℝ) * (x₂ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ) * (x₂ : ℝ) -
          (x₃ : ℝ) - (x₄ : ℝ) * (x₃ : ℝ) + (x₄ : ℝ) =
        (x₂ : ℝ) + ((x₂ : ℝ) - 1) * (x₃ : ℝ) * (1 + (x₄ : ℝ)) + (x₄ : ℝ) := by
    ring
  have hfac2_nonneg :
      0 ≤ ((x₁ : ℝ) - 1) *
        ((x₂ : ℝ) + (x₃ : ℝ) * (x₂ : ℝ) + (x₄ : ℝ) * (x₃ : ℝ) * (x₂ : ℝ) -
          (x₃ : ℝ) - (x₄ : ℝ) * (x₃ : ℝ) + (x₄ : ℝ)) := by
    rw [hfac2_eq]
    have h1 : 0 ≤ (x₁ : ℝ) - 1 := by linarith
    have h2 : 0 ≤ (x₂ : ℝ) - 1 := by linarith
    positivity
  nlinarith

/-- Extremal 4-segment witness $(x_1, x_2, x_3, x_4) = (4, 2, 2, 4)$ where `fourStepGrowth`
evaluates to $73$, the total query cost is $5 + 3 + 3 + 5 = 16$, and the 4-segment step inequality
holds with equality for $C = 16 / \log_2 73$. -/
theorem fourStepGrowth_extremal :
    fourStepGrowth 4 2 2 4 = 73 ∧
      queryCost 4 + queryCost 2 + queryCost 2 + queryCost 4 = 16 ∧
      ((queryCost 4 + queryCost 2 + queryCost 2 + queryCost 4 : ℕ) : ℝ) =
        fourSegConst * Real.logb 2 (fourStepGrowth 4 2 2 4) := by
  have hfg : fourStepGrowth 4 2 2 4 = 73 := by
    rw [fourStepGrowth_def]
    norm_num
  have hqc : queryCost 4 + queryCost 2 + queryCost 2 + queryCost 4 = 16 := by
    simp
  refine ⟨hfg, hqc, ?_⟩
  rw [hfg, hqc, fourSegConst_def, div_mul_cancel₀ _ (ne_of_gt logb_two_seventyThree_pos)]
  norm_num

/-- Two-variable lower envelope of `2 * fourStepGrowth (2^k₁) (2^k₂) (2^k₃) (2^k₄)` indexed by
$K = k_1 + k_2 + k_3 + k_4$ and $a = k_2 + k_3$. -/
private def fourStepLower (K a : ℕ) : ℕ :=
  2 + (2 ^ (a / 2) + 2 ^ (a - a / 2)) + (2 ^ (K / 2) + 2 ^ (K - K / 2)) +
    2 ^ a + 2 ^ (K - a) +
    (2 ^ ((K - a) / 2) + 2 ^ ((K - a) - (K - a) / 2)) * (1 + 2 ^ a) + 2 ^ K

private theorem fourStepLower_le_two_mul_growth (k₁ k₂ k₃ k₄ : ℕ) :
    (fourStepLower (k₁ + k₂ + k₃ + k₄) (k₂ + k₃) : ℝ) ≤
      2 * fourStepGrowth (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (2 ^ k₄) := by
  set a := k₂ + k₃
  set b := k₁ + k₄
  set K := k₁ + k₂ + k₃ + k₄
  have hKa : K - a = b := by omega
  have h1 : 2 ^ (a / 2) + 2 ^ (a - a / 2) ≤ 2 ^ k₂ + 2 ^ k₃ :=
    two_pow_add_two_pow_ge k₂ k₃
  have h2 : 2 ^ (K / 2) + 2 ^ (K - K / 2) ≤ 2 ^ (k₁ + k₂) + 2 ^ (k₃ + k₄) := by
    have hKeq : k₁ + k₂ + (k₃ + k₄) = K := by omega
    simpa [hKeq] using two_pow_add_two_pow_ge (k₁ + k₂) (k₃ + k₄)
  have h3 : 2 ^ (b / 2) + 2 ^ (b - b / 2) ≤ 2 ^ k₁ + 2 ^ k₄ :=
    two_pow_add_two_pow_ge k₁ k₄
  have h3_mul :
      (2 ^ (b / 2) + 2 ^ (b - b / 2)) * (1 + 2 ^ a) ≤ (2 ^ k₁ + 2 ^ k₄) * (1 + 2 ^ a) :=
    Nat.mul_le_mul_right (1 + 2 ^ a) h3
  have hnat :
      fourStepLower K a ≤
        2 + (2 ^ k₂ + 2 ^ k₃) + (2 ^ (k₁ + k₂) + 2 ^ (k₃ + k₄)) +
          2 ^ a + 2 ^ b + (2 ^ k₁ + 2 ^ k₄) * (1 + 2 ^ a) + 2 ^ K := by
    dsimp only [fourStepLower]
    rw [hKa]
    omega
  have hreal :
      (fourStepLower K a : ℝ) ≤
        ((2 + (2 ^ k₂ + 2 ^ k₃) + (2 ^ (k₁ + k₂) + 2 ^ (k₃ + k₄)) +
          2 ^ a + 2 ^ b + (2 ^ k₁ + 2 ^ k₄) * (1 + 2 ^ a) + 2 ^ K : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hident :
      ((2 + (2 ^ k₂ + 2 ^ k₃) + (2 ^ (k₁ + k₂) + 2 ^ (k₃ + k₄)) +
          2 ^ a + 2 ^ b + (2 ^ k₁ + 2 ^ k₄) * (1 + 2 ^ a) + 2 ^ K : ℕ) : ℝ) =
        2 * fourStepGrowth (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (2 ^ k₄) := by
    rw [fourStepGrowth_def]
    dsimp only [a, b, K]
    push_cast [pow_add]
    ring
  rwa [hident] at hreal

private theorem fourStep_finite_check :
    ∀ K < 12, ∀ a ≤ K, 256 * 73 ^ (K + 2) ≤ (fourStepLower K a) ^ 8 := by
  decide

private theorem fourStep_pow_le_twelve_add (m : ℕ) :
    256 * 73 ^ (m + 12 + 2) ≤ (2 ^ (m + 12)) ^ 8 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      256 * 73 ^ (m + 1 + 12 + 2) = 73 * (256 * 73 ^ (m + 12 + 2)) := by ring
      _ ≤ 73 * (2 ^ (m + 12)) ^ 8 := Nat.mul_le_mul_left 73 ih
      _ ≤ 256 * (2 ^ (m + 12)) ^ 8 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 ^ (m + 1 + 12)) ^ 8 := by ring

private theorem fourStep_pow_ineq (K a : ℕ) (ha : a ≤ K) :
    256 * 73 ^ (K + 2) ≤ (fourStepLower K a) ^ 8 := by
  rcases lt_or_ge K 12 with hK | hK
  · exact fourStep_finite_check K hK a ha
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
    have hle : 2 ^ (m + 12) ≤ fourStepLower (m + 12) a := by
      dsimp only [fourStepLower]
      exact Nat.le_add_left _ _
    exact (fourStep_pow_le_twelve_add m).trans (Nat.pow_le_pow_left hle 8)

/-- Monotonicity of `fourStepGrowth` in all four arguments. -/
theorem fourStepGrowth_mono {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℕ}
    (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) (h₃ : x₃ ≤ y₃) (h₄ : x₄ ≤ y₄) :
    fourStepGrowth x₁ x₂ x₃ x₄ ≤ fourStepGrowth y₁ y₂ y₃ y₄ := by
  rw [fourStepGrowth_def, fourStepGrowth_def]
  have h₁' : (x₁ : ℝ) ≤ (y₁ : ℝ) := by exact_mod_cast h₁
  have h₂' : (x₂ : ℝ) ≤ (y₂ : ℝ) := by exact_mod_cast h₂
  have h₃' : (x₃ : ℝ) ≤ (y₃ : ℝ) := by exact_mod_cast h₃
  have h₄' : (x₄ : ℝ) ≤ (y₄ : ℝ) := by exact_mod_cast h₄
  gcongr

/-- Four-segment step inequality: for all $x_1, x_2, x_3, x_4 \ge 1$,
$$G(x_1) + G(x_2) + G(x_3) + G(x_4) \le \frac{16}{\log_2 73}
\log_2(\mathrm{fourStepGrowth}\, x_1\, x_2\, x_3\, x_4).$$ -/
theorem four_step_queryCost_le {x₁ x₂ x₃ x₄ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃)
    (hx₄ : 1 ≤ x₄) :
    ((queryCost x₁ + queryCost x₂ + queryCost x₃ + queryCost x₄ : ℕ) : ℝ) ≤
      fourSegConst * Real.logb 2 (fourStepGrowth x₁ x₂ x₃ x₄) := by
  set k₁ := Nat.log 2 x₁
  set k₂ := Nat.log 2 x₂
  set k₃ := Nat.log 2 x₃
  set k₄ := Nat.log 2 x₄
  set K := k₁ + k₂ + k₃ + k₄
  set a := k₂ + k₃
  have hk₁ : 2 ^ k₁ ≤ x₁ := Nat.pow_log_le_self 2 (by omega)
  have hk₂ : 2 ^ k₂ ≤ x₂ := Nat.pow_log_le_self 2 (by omega)
  have hk₃ : 2 ^ k₃ ≤ x₃ := Nat.pow_log_le_self 2 (by omega)
  have hk₄ : 2 ^ k₄ ≤ x₄ := Nat.pow_log_le_self 2 (by omega)
  have hmono :
      fourStepGrowth (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (2 ^ k₄) ≤ fourStepGrowth x₁ x₂ x₃ x₄ :=
    fourStepGrowth_mono hk₁ hk₂ hk₃ hk₄
  have hlow : (fourStepLower K a : ℝ) ≤ 2 * fourStepGrowth x₁ x₂ x₃ x₄ :=
    (fourStepLower_le_two_mul_growth k₁ k₂ k₃ k₄).trans (by linarith)
  have ha : a ≤ K := by omega
  have hpow_nat : 256 * 73 ^ (K + 2) ≤ (fourStepLower K a) ^ 8 := fourStep_pow_ineq K a ha
  have hpow_real : (256 : ℝ) * (73 : ℝ) ^ (K + 2) ≤ (fourStepLower K a : ℝ) ^ 8 := by
    exact_mod_cast hpow_nat
  have hlow_pow : (fourStepLower K a : ℝ) ^ 8 ≤ (2 * fourStepGrowth x₁ x₂ x₃ x₄) ^ 8 := by
    gcongr
  have hstep : (73 : ℝ) ^ (K + 2) ≤ (fourStepGrowth x₁ x₂ x₃ x₄) ^ 8 := by
    have hmul : (256 : ℝ) * (73 : ℝ) ^ (K + 2) ≤ (2 * fourStepGrowth x₁ x₂ x₃ x₄) ^ 8 :=
      hpow_real.trans hlow_pow
    rw [mul_pow] at hmul
    linarith
  have hfg_pos : 0 < fourStepGrowth x₁ x₂ x₃ x₄ := by
    rw [fourStepGrowth_def]
    positivity
  have hlog :
      Real.logb 2 ((73 : ℝ) ^ (K + 2)) ≤ Real.logb 2 ((fourStepGrowth x₁ x₂ x₃ x₄) ^ 8) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hstep
  rw [Real.logb_pow, Real.logb_pow] at hlog
  push_cast at hlog
  rw [fourSegConst_def, div_mul_eq_mul_div, le_div_iff₀ logb_two_seventyThree_pos]
  have hcost :
      ((queryCost x₁ + queryCost x₂ + queryCost x₃ + queryCost x₄ : ℕ) : ℝ) =
        2 * ((K + 2 : ℕ) : ℝ) := by
    simp only [queryCost_def, K]
    push_cast
    ring
  rw [hcost]
  push_cast
  linarith

/-! ### Base Cases $l = 1, 2, 3, 4$ and Main Inductive Theorem -/

private theorem base_one_pow_le_two_add (m : ℕ) :
    73 ^ (2 * (m + 2) + 1) ≤ (2 ^ (m + 2)) ^ 16 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      73 ^ (2 * (m + 1 + 2) + 1) = 73 ^ 2 * 73 ^ (2 * (m + 2) + 1) := by ring
      _ ≤ 73 ^ 2 * (2 ^ (m + 2)) ^ 16 := Nat.mul_le_mul_left (73 ^ 2) ih
      _ ≤ 2 ^ 16 * (2 ^ (m + 2)) ^ 16 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 ^ (m + 1 + 2)) ^ 16 := by ring

private theorem base_one_pow_ineq (k : ℕ) :
    73 ^ (2 * k + 1) ≤ (2 ^ k + 1) ^ 16 := by
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (base_one_pow_le_two_add m).trans (Nat.pow_le_pow_left (Nat.le_add_right _ 1) 16)

/-- Base case $l = 1$: for $x_1 \ge 1$,
$G(x_1) \le \frac{16}{\log_2 73} \log_2 d_1 \le 2.5849 \log_2 d_1$ where $d_1 = x_1 + 1$. -/
theorem base_case_one {x₁ : ℕ} (hx₁ : 1 ≤ x₁) :
    (pathQueryCost [x₁] : ℝ) ≤ fourSegConst * Real.logb 2 (segDen [x₁] : ℝ) ∧
      (pathQueryCost [x₁] : ℝ) ≤ ratSearchApproxConst * Real.logb 2 (segDen [x₁] : ℝ) := by
  have hexact : (pathQueryCost [x₁] : ℝ) ≤ fourSegConst * Real.logb 2 (segDen [x₁] : ℝ) := by
    set k := Nat.log 2 x₁
    have hk : 2 ^ k ≤ x₁ := Nat.pow_log_le_self 2 (by omega)
    have hpow_nat : 73 ^ (2 * k + 1) ≤ (segDen [x₁]) ^ 16 := by
      rw [segDen_singleton]
      exact (base_one_pow_ineq k).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 16)
    have hpow_real : (73 : ℝ) ^ (2 * k + 1) ≤ (segDen [x₁] : ℝ) ^ 16 := by
      exact_mod_cast hpow_nat
    have hlog :
        Real.logb 2 ((73 : ℝ) ^ (2 * k + 1)) ≤ Real.logb 2 ((segDen [x₁] : ℝ) ^ 16) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real
    rw [Real.logb_pow, Real.logb_pow] at hlog
    rw [pathQueryCost_singleton, queryCost_def, fourSegConst_def, div_mul_eq_mul_div,
      le_div_iff₀ logb_two_seventyThree_pos]
    exact_mod_cast hlog
  have hlog_nonneg : 0 ≤ Real.logb 2 (segDen [x₁] : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_segDen [x₁])
  exact ⟨hexact, hexact.trans (mul_le_mul_of_nonneg_right fourSegConst_le_approx hlog_nonneg)⟩

private theorem base_two_pow_le_four_add (m : ℕ) :
    73 ^ (m + 4 + 1) ≤ (2 ^ (m + 4)) ^ 8 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      73 ^ (m + 1 + 4 + 1) = 73 * 73 ^ (m + 4 + 1) := by ring
      _ ≤ 73 * (2 ^ (m + 4)) ^ 8 := Nat.mul_le_mul_left 73 ih
      _ ≤ 256 * (2 ^ (m + 4)) ^ 8 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 ^ (m + 1 + 4)) ^ 8 := by ring

private theorem base_two_pow_ineq (K : ℕ) :
    73 ^ (K + 1) ≤ (2 ^ K + 2) ^ 8 := by
  rcases lt_or_ge K 4 with hK | hK
  · interval_cases K <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
    exact (base_two_pow_le_four_add m).trans (Nat.pow_le_pow_left (Nat.le_add_right _ 2) 8)

/-- Base case $l = 2$: for $x_1, x_2 \ge 1$,
$G(x_1) + G(x_2) \le \frac{16}{\log_2 73} \log_2 d_2 \le 2.5849 \log_2 d_2$ where
$d_2 = x_1 x_2 + x_1 + 1$. -/
theorem base_case_two {x₁ x₂ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) :
    (pathQueryCost [x₁, x₂] : ℝ) ≤ fourSegConst * Real.logb 2 (segDen [x₁, x₂] : ℝ) ∧
      (pathQueryCost [x₁, x₂] : ℝ) ≤ ratSearchApproxConst * Real.logb 2 (segDen [x₁, x₂] : ℝ) := by
  have hexact :
      (pathQueryCost [x₁, x₂] : ℝ) ≤ fourSegConst * Real.logb 2 (segDen [x₁, x₂] : ℝ) := by
    set k₁ := Nat.log 2 x₁
    set k₂ := Nat.log 2 x₂
    set K := k₁ + k₂
    have hk₁ : 2 ^ k₁ ≤ x₁ := Nat.pow_log_le_self 2 (by omega)
    have hk₂ : 2 ^ k₂ ≤ x₂ := Nat.pow_log_le_self 2 (by omega)
    have hprod : 2 ^ K ≤ x₁ * x₂ := by
      rw [pow_add]
      exact Nat.mul_le_mul hk₁ hk₂
    have hd₂ : 2 ^ K + 2 ≤ segDen [x₁, x₂] := by
      rw [segDen_pair hx₁]
      omega
    have hpow_nat : 73 ^ (K + 1) ≤ (segDen [x₁, x₂]) ^ 8 :=
      (base_two_pow_ineq K).trans (Nat.pow_le_pow_left hd₂ 8)
    have hpow_real : (73 : ℝ) ^ (K + 1) ≤ (segDen [x₁, x₂] : ℝ) ^ 8 := by
      exact_mod_cast hpow_nat
    have hlog :
        Real.logb 2 ((73 : ℝ) ^ (K + 1)) ≤ Real.logb 2 ((segDen [x₁, x₂] : ℝ) ^ 8) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real
    rw [Real.logb_pow, Real.logb_pow] at hlog
    push_cast at hlog
    rw [pathQueryCost_pair, queryCost_def, queryCost_def, fourSegConst_def, div_mul_eq_mul_div,
      le_div_iff₀ logb_two_seventyThree_pos]
    have hcost : ((2 * k₁ + 1 + (2 * k₂ + 1) : ℕ) : ℝ) = 2 * ((K + 1 : ℕ) : ℝ) := by
      push_cast [K]
      ring
    rw [hcost]
    push_cast
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (segDen [x₁, x₂] : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_segDen [x₁, x₂])
  exact ⟨hexact, hexact.trans (mul_le_mul_of_nonneg_right fourSegConst_le_approx hlog_nonneg)⟩

private theorem base_three_pow_le_six_add (m : ℕ) :
    73 ^ (2 * (m + 6) + 3) ≤ (2 ^ (m + 6)) ^ 16 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      73 ^ (2 * (m + 1 + 6) + 3) = 73 ^ 2 * 73 ^ (2 * (m + 6) + 3) := by ring
      _ ≤ 73 ^ 2 * (2 ^ (m + 6)) ^ 16 := Nat.mul_le_mul_left (73 ^ 2) ih
      _ ≤ 2 ^ 16 * (2 ^ (m + 6)) ^ 16 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 ^ (m + 1 + 6)) ^ 16 := by ring

private theorem base_three_pow_ineq (K : ℕ) :
    73 ^ (2 * K + 3) ≤ (2 ^ K + (2 ^ (K / 2) + 2 ^ (K - K / 2)) + 2) ^ 16 := by
  rcases lt_or_ge K 6 with hK | hK
  · interval_cases K <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
    have hle :
        2 ^ (m + 6) ≤ 2 ^ (m + 6) + (2 ^ ((m + 6) / 2) + 2 ^ ((m + 6) - (m + 6) / 2)) + 2 :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ 2)
    exact (base_three_pow_le_six_add m).trans (Nat.pow_le_pow_left hle 16)

/-- Base case $l = 3$: for $x_1, x_2, x_3 \ge 1$,
$G(x_1) + G(x_2) + G(x_3) \le \frac{16}{\log_2 73} \log_2 d_3 \le 2.5849 \log_2 d_3$ where
$d_3 = x_1 x_2 x_3 + x_1 x_2 + x_1 + x_3 + 1$. -/
theorem base_case_three {x₁ x₂ x₃ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃) :
    (pathQueryCost [x₁, x₂, x₃] : ℝ) ≤
        fourSegConst * Real.logb 2 (segDen [x₁, x₂, x₃] : ℝ) ∧
      (pathQueryCost [x₁, x₂, x₃] : ℝ) ≤
        ratSearchApproxConst * Real.logb 2 (segDen [x₁, x₂, x₃] : ℝ) := by
  have hexact :
      (pathQueryCost [x₁, x₂, x₃] : ℝ) ≤
        fourSegConst * Real.logb 2 (segDen [x₁, x₂, x₃] : ℝ) := by
    set k₁ := Nat.log 2 x₁
    set k₂ := Nat.log 2 x₂
    set k₃ := Nat.log 2 x₃
    set K := k₁ + k₂ + k₃
    have hk₁ : 2 ^ k₁ ≤ x₁ := Nat.pow_log_le_self 2 (by omega)
    have hk₂ : 2 ^ k₂ ≤ x₂ := Nat.pow_log_le_self 2 (by omega)
    have hk₃ : 2 ^ k₃ ≤ x₃ := Nat.pow_log_le_self 2 (by omega)
    have h12 : 2 ^ (k₁ + k₂) ≤ x₁ * x₂ := by
      rw [pow_add]
      exact Nat.mul_le_mul hk₁ hk₂
    have h123 : 2 ^ K ≤ x₁ * x₂ * x₃ := by
      dsimp only [K]
      rw [pow_add]
      exact Nat.mul_le_mul h12 hk₃
    have hsum : 2 ^ (K / 2) + 2 ^ (K - K / 2) ≤ x₁ * x₂ + x₃ :=
      (two_pow_add_two_pow_ge (k₁ + k₂) k₃).trans (Nat.add_le_add h12 hk₃)
    have hd₃ : 2 ^ K + (2 ^ (K / 2) + 2 ^ (K - K / 2)) + 2 ≤ segDen [x₁, x₂, x₃] := by
      rw [segDen_triple hx₁ hx₂]
      omega
    have hpow_nat : 73 ^ (2 * K + 3) ≤ (segDen [x₁, x₂, x₃]) ^ 16 :=
      (base_three_pow_ineq K).trans (Nat.pow_le_pow_left hd₃ 16)
    have hpow_real : (73 : ℝ) ^ (2 * K + 3) ≤ (segDen [x₁, x₂, x₃] : ℝ) ^ 16 := by
      exact_mod_cast hpow_nat
    have hlog :
        Real.logb 2 ((73 : ℝ) ^ (2 * K + 3)) ≤
          Real.logb 2 ((segDen [x₁, x₂, x₃] : ℝ) ^ 16) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real
    rw [Real.logb_pow, Real.logb_pow] at hlog
    rw [pathQueryCost_triple, queryCost_def, queryCost_def, queryCost_def, fourSegConst_def,
      div_mul_eq_mul_div, le_div_iff₀ logb_two_seventyThree_pos]
    have hcost :
        ((2 * k₁ + 1 + (2 * k₂ + 1) + (2 * k₃ + 1) : ℕ) : ℝ) = ((2 * K + 3 : ℕ) : ℝ) := by
      push_cast [K]
      ring
    rw [hcost]
    exact_mod_cast hlog
  have hlog_nonneg : 0 ≤ Real.logb 2 (segDen [x₁, x₂, x₃] : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_segDen [x₁, x₂, x₃])
  exact ⟨hexact, hexact.trans (mul_le_mul_of_nonneg_right fourSegConst_le_approx hlog_nonneg)⟩

/-- Base case $l = 4$: for $x_1, x_2, x_3, x_4 \ge 1$,
$G(x_1) + G(x_2) + G(x_3) + G(x_4) \le \frac{16}{\log_2 73} \log_2 d_4 \le 2.5849 \log_2 d_4$. -/
theorem base_case_four {x₁ x₂ x₃ x₄ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃)
    (hx₄ : 1 ≤ x₄) :
    (pathQueryCost [x₁, x₂, x₃, x₄] : ℝ) ≤
        fourSegConst * Real.logb 2 (segDen [x₁, x₂, x₃, x₄] : ℝ) ∧
      (pathQueryCost [x₁, x₂, x₃, x₄] : ℝ) ≤
        ratSearchApproxConst * Real.logb 2 (segDen [x₁, x₂, x₃, x₄] : ℝ) := by
  have hexact :
      (pathQueryCost [x₁, x₂, x₃, x₄] : ℝ) ≤
        fourSegConst * Real.logb 2 (segDen [x₁, x₂, x₃, x₄] : ℝ) := by
    have hstep := four_step_queryCost_le hx₁ hx₂ hx₃ hx₄
    have hnil : ValidCompressedPath [] := by simp
    have hgrowth := segDen_div_four_step_ge_fourStepGrowth hnil hx₁ hx₂ hx₃ x₄
    simp only [List.nil_append, segDen_nil, Nat.cast_one, div_one] at hgrowth
    have hfg_pos : 0 < fourStepGrowth x₁ x₂ x₃ x₄ := by
      rw [fourStepGrowth_def]
      positivity
    have hlog :
        Real.logb 2 (fourStepGrowth x₁ x₂ x₃ x₄) ≤
          Real.logb 2 (segDen [x₁, x₂, x₃, x₄] : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hfg_pos hgrowth
    rw [pathQueryCost_quad]
    exact hstep.trans (mul_le_mul_of_nonneg_left hlog (le_of_lt fourSegConst_pos))
  have hlog_nonneg : 0 ≤ Real.logb 2 (segDen [x₁, x₂, x₃, x₄] : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_segDen [x₁, x₂, x₃, x₄])
  exact ⟨hexact, hexact.trans (mul_le_mul_of_nonneg_right fourSegConst_le_approx hlog_nonneg)⟩

private theorem pathQueryCost_le_fourSegConst_aux :
    ∀ (n : ℕ) (xs : List ℕ), xs.length = n → ValidCompressedPath xs →
      (pathQueryCost xs : ℝ) ≤ fourSegConst * Real.logb 2 (segDen xs : ℝ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen hxs
    have hxs' : ∀ y ∈ xs, 1 ≤ y := validCompressedPath_iff.mp hxs
    rcases xs.eq_nil_or_concat with rfl | ⟨xs₁, x₄, rfl⟩
    · simp
    · rw [List.concat_eq_append] at hlen hxs' ⊢
      rcases xs₁.eq_nil_or_concat with rfl | ⟨xs₂, x₃, rfl⟩
      · exact (base_case_one (hxs' x₄ (by simp))).1
      · rw [List.concat_eq_append] at hlen hxs' ⊢
        rcases xs₂.eq_nil_or_concat with rfl | ⟨xs₃, x₂, rfl⟩
        · exact (base_case_two (hxs' x₃ (by simp)) (hxs' x₄ (by simp))).1
        · rw [List.concat_eq_append] at hlen hxs' ⊢
          rcases xs₃.eq_nil_or_concat with rfl | ⟨init, x₁, rfl⟩
          · exact (base_case_three (hxs' x₂ (by simp)) (hxs' x₃ (by simp)) (hxs' x₄ (by simp))).1
          · rw [List.concat_eq_append] at hlen hxs' ⊢
            have hassoc :
                init ++ [x₁] ++ [x₂] ++ [x₃] ++ [x₄] = init ++ [x₁, x₂, x₃, x₄] := by
              simp [List.append_assoc]
            rw [hassoc] at hlen hxs' ⊢
            have hinit : ValidCompressedPath init :=
              validCompressedPath_iff.mpr
                (fun y hy ↦ hxs' y (List.mem_append_left [x₁, x₂, x₃, x₄] hy))
            have hx₁ : 1 ≤ x₁ := hxs' x₁ (by simp)
            have hx₂ : 1 ≤ x₂ := hxs' x₂ (by simp)
            have hx₃ : 1 ≤ x₃ := hxs' x₃ (by simp)
            have hx₄ : 1 ≤ x₄ := hxs' x₄ (by simp)
            have hlen_lt : init.length < n := by
              rw [← hlen, List.length_append]
              simp
            have ih_init := ih init.length hlen_lt init rfl hinit
            have hstep := four_step_queryCost_le hx₁ hx₂ hx₃ hx₄
            have hgrowth := segDen_div_four_step_ge_fourStepGrowth hinit hx₁ hx₂ hx₃ x₄
            have hfg_pos : 0 < fourStepGrowth x₁ x₂ x₃ x₄ := by
              rw [fourStepGrowth_def]
              positivity
            have hd_init_pos : (0 : ℝ) < (segDen init : ℝ) :=
              Nat.cast_pos.mpr (segDen_pos init)
            have hd_next_pos : (0 : ℝ) < (segDen (init ++ [x₁, x₂, x₃, x₄]) : ℝ) :=
              Nat.cast_pos.mpr (segDen_pos (init ++ [x₁, x₂, x₃, x₄]))
            have hlog_growth :
                Real.logb 2 (fourStepGrowth x₁ x₂ x₃ x₄) ≤
                  Real.logb 2 ((segDen (init ++ [x₁, x₂, x₃, x₄]) : ℝ) / (segDen init : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) hfg_pos hgrowth
            have hlog_div :
                Real.logb 2 ((segDen (init ++ [x₁, x₂, x₃, x₄]) : ℝ) / (segDen init : ℝ)) =
                  Real.logb 2 (segDen (init ++ [x₁, x₂, x₃, x₄]) : ℝ) -
                    Real.logb 2 (segDen init : ℝ) :=
              Real.logb_div (ne_of_gt hd_next_pos) (ne_of_gt hd_init_pos)
            have hmul :
                fourSegConst * Real.logb 2 (fourStepGrowth x₁ x₂ x₃ x₄) ≤
                  fourSegConst *
                    (Real.logb 2 (segDen (init ++ [x₁, x₂, x₃, x₄]) : ℝ) -
                      Real.logb 2 (segDen init : ℝ)) := by
              rw [← hlog_div]
              exact mul_le_mul_of_nonneg_left hlog_growth (le_of_lt fourSegConst_pos)
            rw [pathQueryCost_append, pathQueryCost_quad, Nat.cast_add]
            linarith

/-- Exact 4-segment upper bound for all valid compressed paths `xs`:
$$\sum_{i=1}^l G(x_i) \le \frac{16}{\log_2 73} \log_2 d_l.$$ -/
theorem pathQueryCost_le_fourSegConst_mul_logb {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    (pathQueryCost xs : ℝ) ≤ fourSegConst * Real.logb 2 (segDen xs : ℝ) :=
  pathQueryCost_le_fourSegConst_aux xs.length xs rfl hxs

/-- Decimal 4-segment upper bound for all valid compressed paths `xs`:
$$\sum_{i=1}^l G(x_i) \le 2.5849 \log_2 d_l.$$ -/
theorem pathQueryCost_le_approx_mul_logb {xs : List ℕ} (hxs : ValidCompressedPath xs) :
    (pathQueryCost xs : ℝ) ≤ ratSearchApproxConst * Real.logb 2 (segDen xs : ℝ) := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (segDen xs : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_segDen xs)
  exact (pathQueryCost_le_fourSegConst_mul_logb hxs).trans
    (mul_le_mul_of_nonneg_right fourSegConst_le_approx hlog_nonneg)

/-- Main upper bound theorem for Compressed Stern–Brocot Tree Search: for any nonempty valid
compressed path `xs` representing a rational $\alpha = \mathrm{evalCompressedRat}\, xs \in (0, 1)$
and any denominator bound $n \ge d_l = \alpha.\mathrm{den}$, the algorithm outputs $\alpha$ using at
most $\frac{16}{\log_2 73} \log_2 n \le 2.5849 \log_2 n$ comparison queries. -/
theorem theorem_one_rat_search_bound {xs : List ℕ} (hxs : ValidCompressedPath xs) (hne : xs ≠ [])
    {n : ℕ} (hn : (evalCompressedRat xs).den ≤ n) :
    0 < evalCompressedRat xs ∧
      evalCompressedRat xs < 1 ∧
      (evalCompressedRat xs).den = segDen xs ∧
      (pathQueryCost xs : ℝ) ≤ (16 / Real.logb 2 73) * Real.logb 2 (n : ℝ) ∧
      (pathQueryCost xs : ℝ) ≤ (25849 / 10000) * Real.logb 2 (n : ℝ) := by
  have hxs' : ∀ y ∈ xs, 1 ≤ y := validCompressedPath_iff.mp hxs
  have hmem := evalCompressedRat_mem_Ioo hxs' hne
  have hden : (evalCompressedRat xs).den = segDen xs := evalCompressedRat_den hxs'
  have hdn : segDen xs ≤ n := hden ▸ hn
  have hlog_le : Real.logb 2 (segDen xs : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (segDen_pos xs))
      (by exact_mod_cast hdn)
  have hexact : (pathQueryCost xs : ℝ) ≤ (16 / Real.logb 2 73) * Real.logb 2 (n : ℝ) := by
    rw [← fourSegConst_def]
    exact (pathQueryCost_le_fourSegConst_mul_logb hxs).trans
      (mul_le_mul_of_nonneg_left hlog_le (le_of_lt fourSegConst_pos))
  have happrox : (pathQueryCost xs : ℝ) ≤ (25849 / 10000) * Real.logb 2 (n : ℝ) := by
    rw [← ratSearchApproxConst_def]
    exact (pathQueryCost_le_approx_mul_logb hxs).trans
      (mul_le_mul_of_nonneg_left hlog_le (by rw [ratSearchApproxConst_def]; norm_num))
  exact ⟨hmem.1, hmem.2, hden, hexact, happrox⟩

/-- Main upper bound theorem for Compressed Stern–Brocot Tree Search quantified over every
rational $\alpha \in (0, 1)$: for any $n, \mathrm{segFuel}, \mathrm{expFuel} \ge
\alpha.\mathrm{den}$,
executing `runRationalSearch (ratOracle α) segFuel expFuel` outputs $\alpha$ using at most
$\frac{16}{\log_2 73} \log_2 n \le 2.5849 \log_2 n$ comparison queries. -/
theorem theorem_one_rat_search_bound_rat {α : ℚ} (h0 : 0 < α) (h1 : α < 1)
    {n segFuel expFuel : ℕ} (hn : α.den ≤ n) (hseg : α.den ≤ segFuel) (hexp : α.den ≤ expFuel) :
    ∃ q : ℕ,
      runRationalSearch (ratOracle α) segFuel expFuel = some (α, q) ∧
      (q : ℝ) ≤ (16 / Real.logb 2 73) * Real.logb 2 (n : ℝ) ∧
      (q : ℝ) ≤ (25849 / 10000) * Real.logb 2 (n : ℝ) := by
  set xs := compressedPathOfRat α h0 h1
  have hxs : ValidCompressedPath xs := validCompressedPath_compressedPathOfRat h0 h1
  have hne : xs ≠ [] := compressedPathOfRat_ne_nil h0 h1
  have heval : evalCompressedRat xs = α := evalCompressedRat_compressedPathOfRat h0 h1
  have hb := theorem_one_rat_search_bound hxs hne (heval.symm ▸ hn)
  exact ⟨pathQueryCost xs, runRationalSearch_of_mem_Ioo h0 h1 hseg hexp,
    hb.2.2.2.1, hb.2.2.2.2⟩

/-- Main upper bound theorem for early-termination Compressed Stern–Brocot Tree Search quantified
over every rational $\alpha \in (0, 1)$: for any $n, \mathrm{segFuel}, \mathrm{expFuel} \ge
\alpha.\mathrm{den}$, executing `runRationalSearchEarly (ratOracle α) segFuel expFuel` outputs
$\alpha$ using at most $\frac{16}{\log_2 73} \log_2 n \le 2.5849 \log_2 n$ comparison queries. -/
theorem theorem_one_rat_search_early_bound_rat {α : ℚ} (h0 : 0 < α) (h1 : α < 1)
    {n segFuel expFuel : ℕ} (hn : α.den ≤ n) (hseg : α.den ≤ segFuel) (hexp : α.den ≤ expFuel) :
    ∃ q : ℕ,
      runRationalSearchEarly (ratOracle α) segFuel expFuel = some (α, q) ∧
      (q : ℝ) ≤ (16 / Real.logb 2 73) * Real.logb 2 (n : ℝ) ∧
      (q : ℝ) ≤ (25849 / 10000) * Real.logb 2 (n : ℝ) := by
  obtain ⟨q, hrun, hq_le⟩ := runRationalSearchEarly_of_mem_Ioo h0 h1 hseg hexp
  set xs := compressedPathOfRat α h0 h1
  have hxs : ValidCompressedPath xs := validCompressedPath_compressedPathOfRat h0 h1
  have hne : xs ≠ [] := compressedPathOfRat_ne_nil h0 h1
  have heval : evalCompressedRat xs = α := evalCompressedRat_compressedPathOfRat h0 h1
  have hb := theorem_one_rat_search_bound hxs hne (heval.symm ▸ hn)
  have hq_real : (q : ℝ) ≤ (pathQueryCost xs : ℝ) := by exact_mod_cast hq_le
  exact ⟨q, hrun, hq_real.trans hb.2.2.2.1, hq_real.trans hb.2.2.2.2⟩

/-- Concrete non-vacuity witness at $\alpha = 9 / 14$ with $n = 14$ (whose compressed path is
`[1, 1, 1, 3]` with total query cost $1 + 1 + 1 + 3 = 6$), confirming joint satisfiability of
the main theorem hypotheses and exact oracle execution bounds. -/
theorem theorem_one_nonvacuity_witness :
    0 < (9 / 14 : ℚ) ∧
      (9 / 14 : ℚ) < 1 ∧
      (9 / 14 : ℚ).den = 14 ∧
      runRationalSearch (ratOracle (9 / 14)) 14 14 = some (9 / 14, 6) ∧
      (6 : ℝ) ≤ (16 / Real.logb 2 73) * Real.logb 2 14 ∧
      (6 : ℝ) ≤ (25849 / 10000) * Real.logb 2 14 ∧
      ∃ q : ℕ,
        runRationalSearchEarly (ratOracle (9 / 14)) 14 14 = some (9 / 14, q) ∧
        (q : ℝ) ≤ (16 / Real.logb 2 73) * Real.logb 2 14 ∧
        (q : ℝ) ≤ (25849 / 10000) * Real.logb 2 14 := by
  have h0 : 0 < (9 / 14 : ℚ) := by norm_num
  have h1 : (9 / 14 : ℚ) < 1 := by norm_num
  have hden : (9 / 14 : ℚ).den = 14 := by norm_num
  have hxs : ValidCompressedPath [1, 1, 1, 3] := validCompressedPath_iff.mpr (by decide)
  have hrun_cf :=
    runRationalSearch_evalCompressedRat (xs := [1, 1, 1, 3]) (segFuel := 14) (expFuel := 14)
      hxs (by decide) (by decide) (by decide)
  have heval : evalCompressedRat [1, 1, 1, 3] = 9 / 14 := example_nine_fourteenths_cf.1
  have hcost : pathQueryCost [1, 1, 1, 3] = 6 := by
    rw [pathQueryCost_quad]
    simp only [queryCost_def]
    decide
  have hrun : runRationalSearch (ratOracle (9 / 14)) 14 14 = some (9 / 14, 6) := by
    simpa [heval, hcost] using hrun_cf
  obtain ⟨q₀, hrun₀, hexact, happrox⟩ :=
    theorem_one_rat_search_bound_rat h0 h1 (n := 14) (segFuel := 14) (expFuel := 14)
      (by omega) (by omega) (by omega)
  have hq_eq : q₀ = 6 := by
    rw [hrun] at hrun₀
    exact (Prod.mk.inj (Option.some.inj hrun₀)).2.symm
  subst hq_eq
  exact ⟨h0, h1, hden, hrun, by simpa using hexact, by simpa using happrox,
    theorem_one_rat_search_early_bound_rat h0 h1 (n := 14) (segFuel := 14) (expFuel := 14)
      (by omega) (by omega) (by omega)⟩

end Papers.arxiv_2512_18036

