module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad Benomar, Vianney Perchet, "On
   Tradeoffs in Learning-Augmented Algorithms", arXiv:2501.12770,
   https://arxiv.org/abs/2501.12770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Papers.arxiv_2501_12770.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Pareto-Optimal Line Search and Brittleness

Formalization of Section 2.1 of Ziyad Benomar and Vianney Perchet,
*On Tradeoffs in Learning-Augmented Algorithms* (`arXiv:2501.12770`, `main.tex:177-250`).

## Main definitions

* `Papers.arxiv_2501_12770.LineSearchStrategy`: deterministic alternating-ray line search
  strategy (`main.tex:178`).
* `Papers.arxiv_2501_12770.LineSearchStrategy.cost`: exact operational distance traveled before
  reaching target `x`.
* `Papers.arxiv_2501_12770.paretoLineSearchStrategy`,
  `Papers.arxiv_2501_12770.paretoLineSearchCost`: Pareto-optimal line search algorithm `A^{LS}_b`
  of Angelopoulos et al. (`main.tex:180-188`).
* `Papers.arxiv_2501_12770.lineSearchShift`: integer shift `j = ⌈ln(x / y) / (2 ln b)⌉` from
  Lemma 2.1 (`\label{lem:wc-po-os}`, `main.tex:194`).

## Main results

* `Papers.arxiv_2501_12770.paretoLineSearchCost_pos_eq` &
  `Papers.arxiv_2501_12770.paretoLineSearchCost_bounds`: exact identity and two-sided bound of
  Lemma 2.1 (`\label{lem:wc-po-os}`, `main.tex:193-227`).
* `Papers.arxiv_2501_12770.paretoLineSearchCost_residual_isBigO` &
  `Papers.arxiv_2501_12770.paretoLineSearchCost_residual_not_isLittleO`: sharp `O(1 / x)` repair
  and disproof of the literal `o(1 / x)` error term in Lemma 2.1 (`main.tex:197`).
* `Papers.arxiv_2501_12770.paretoLineSearch_brittle`: Proposition 2.2
  (`\label{prop:AOS-brittle}`, `main.tex:231-236`).
-/

public section

namespace Papers.arxiv_2501_12770

open Filter

/-- A deterministic iterative strategy for the line search (cow-path) problem (`main.tex:178`):
an initial search direction `s₀ ∈ {-1, 1}` (encoded by `initDirPos : Bool`) and a sequence of
turn points `d_i` (`i ∈ ℕ`). -/
@[ext]
structure LineSearchStrategy where
  /-- `true` represents initial direction `+1`, `false` represents `-1`. -/
  initDirPos : Bool
  /-- Distance `d_i` traveled from the origin during iteration `i`. -/
  turnPoint : ℕ → ℝ

/-- Initial direction `s₀ ∈ {-1, 1}` of a line search strategy. -/
def LineSearchStrategy.initSign (s : LineSearchStrategy) : ℝ :=
  if s.initDirPos then 1 else -1

/-- Search direction `(-1)^i * s₀ ∈ {-1, 1}` explored during iteration `i` (`main.tex:178`). -/
def LineSearchStrategy.dir (s : LineSearchStrategy) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * s.initSign

/-- Predicate expressing that strategy `s` reaches target `x` during iteration `i`:
`x` lies on the explored ray `s.dir i` and `|x| ≤ d_i`. -/
def LineSearchStrategy.reaches (s : LineSearchStrategy) (x : ℝ) (i : ℕ) : Prop :=
  0 < s.dir i * x ∧ |x| ≤ s.turnPoint i

/-- Total distance traveled by strategy `s` to find target `x` (`main.tex:178`): if `N` is the
first iteration reaching `x`, the searcher travels `2 * d_i` for each `i < N` plus `|x|` during
iteration `N` (totalized to `0` if `x` is never reached). -/
noncomputable def LineSearchStrategy.cost (s : LineSearchStrategy) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ i, s.reaches x i then
    |x| + 2 * ∑ i ∈ Finset.range (Nat.find h), s.turnPoint i
  else
    0

/-- If `N` is the least iteration at which `s` reaches `x`, then `s.cost x` equals
`|x| + 2 * ∑_{i < N} d_i`. -/
theorem LineSearchStrategy.cost_eq_of_first_reach {s : LineSearchStrategy} {x : ℝ} {N : ℕ}
    (hreach : s.reaches x N) (hmin : ∀ i < N, ¬ s.reaches x i) :
    s.cost x = |x| + 2 * ∑ i ∈ Finset.range N, s.turnPoint i := by
  classical
  unfold LineSearchStrategy.cost
  have hex : ∃ i, s.reaches x i := ⟨N, hreach⟩
  simp only [hex, ↓reduceDIte]
  have hfind : Nat.find hex = N := (Nat.find_eq_iff hex).2 ⟨hreach, hmin⟩
  rw [hfind]

/-- Canonical index `k_y = ⌈ln |y| / ln b⌉₊ ∈ ℕ` for the Pareto-optimal line search algorithm
`A^{LS}_b` (`main.tex:187`), satisfying `b^{k_y - 2} < |y| ≤ b^{k_y}` whenever `|y| ≥ 1`. -/
noncomputable def paretoLineSearchIndex (b y : ℝ) : ℕ :=
  Nat.ceil (Real.log |y| / Real.log b)

/-- Normalization factor `γ_y = b^{k_y} / |y| ≥ 1` (`main.tex:187`; `1` when `y = 0`). -/
noncomputable def paretoLineSearchGamma (b y : ℝ) : ℝ :=
  if y = 0 then 1 else b ^ paretoLineSearchIndex b y / |y|

/-- The Pareto-optimal line search strategy `A^{LS}_b` of Angelopoulos et al. (`main.tex:187`):
initial direction `(-1)^{k_y} * sign(y)` and turn points `d_i = b^i / γ_y` (defaulting to
standard `b`-doubling with `s₀ = 1`, `γ = 1` when `y = 0`). -/
noncomputable def paretoLineSearchStrategy (b y : ℝ) : LineSearchStrategy where
  initDirPos := by
    classical
    exact if y = 0 then true else decide (Even (paretoLineSearchIndex b y) ↔ 0 < y)
  turnPoint i := b ^ i / paretoLineSearchGamma b y

/-- Distance traveled by the Pareto-optimal algorithm `A^{LS}_b(x, y)` to find target `x` given
prediction `y` (`main.tex:181-188`). -/
noncomputable def paretoLineSearchCost (b x y : ℝ) : ℝ :=
  (paretoLineSearchStrategy b y).cost x

/-- Integer shift `j = ⌈ln(x / y) / (2 ln b)⌉ ∈ ℤ` from Lemma 2.1 (`\label{lem:wc-po-os}`,
`main.tex:194`). -/
noncomputable def lineSearchShift (b x y : ℝ) : ℤ :=
  Int.ceil (Real.log (x / y) / (2 * Real.log b))

private lemma paretoLineSearchIndex_spec {b y : ℝ} (hb : 2 ≤ b) (hy : y ≠ 0) :
    |y| ≤ b ^ paretoLineSearchIndex b y ∧
    (1 ≤ |y| → b ^ paretoLineSearchIndex b y < b * |y|) := by
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have hy_pos : 0 < |y| := abs_pos.2 hy
  unfold paretoLineSearchIndex
  set k := Nat.ceil (Real.log |y| / Real.log b)
  constructor
  · by_cases h1 : |y| ≤ 1
    · exact le_trans h1 (one_le_pow₀ hb1.le)
    · push Not at h1
      have hle : Real.log |y| / Real.log b ≤ (k : ℝ) := Nat.le_ceil _
      have hlog : Real.log |y| ≤ (k : ℝ) * Real.log b := (div_le_iff₀ hlogb).1 hle
      rw [← Real.log_pow] at hlog
      exact (Real.log_le_log_iff hy_pos (pow_pos hb0 k)).1 hlog
  · intro hy1
    rcases hy1.eq_or_lt with hEq | hGt
    · have hk0 : k = 0 := by
        dsimp only [k]
        rw [← hEq, Real.log_one, zero_div]
        simp
      rw [hk0, pow_zero, ← hEq, mul_one]
      exact hb1
    · have hpos_ratio : 0 < Real.log |y| / Real.log b := div_pos (Real.log_pos hGt) hlogb
      have hlt : (k : ℝ) - 1 < Real.log |y| / Real.log b := by
        have h2 : (k : ℝ) < Real.log |y| / Real.log b + 1 := Nat.ceil_lt_add_one hpos_ratio.le
        linarith
      have hlog : ((k : ℝ) - 1) * Real.log b < Real.log |y| := (lt_div_iff₀ hlogb).1 hlt
      have hlog' : Real.log (b ^ k) < Real.log (b * |y|) := by
        rw [Real.log_pow, Real.log_mul hb0.ne' hy_pos.ne']
        linarith
      exact (Real.log_lt_log_iff (pow_pos hb0 k) (mul_pos hb0 hy_pos)).1 hlog'

/-- Bounds on `γ_y`: `1 ≤ γ_y` for all `y : ℝ`, and `γ_y < b` whenever `|y| ≥ 1`. -/
theorem paretoLineSearchGamma_bounds {b y : ℝ} (hb : 2 ≤ b) :
    1 ≤ paretoLineSearchGamma b y ∧ (1 ≤ |y| → paretoLineSearchGamma b y < b) := by
  unfold paretoLineSearchGamma
  by_cases hy : y = 0
  · rw [ite_eq_left hy]
    refine ⟨le_rfl, fun h ↦ by simp [hy] at h; linarith⟩
  · rw [ite_eq_right hy]
    have hy_pos : 0 < |y| := abs_pos.2 hy
    obtain ⟨hle, hlt⟩ := paretoLineSearchIndex_spec hb hy
    refine ⟨(one_le_div hy_pos).2 hle, fun hy1 ↦ ?_⟩
    rw [div_lt_iff₀ hy_pos]
    exact hlt hy1

/-- At iteration `k_y`, the Pareto-optimal algorithm reaches prediction `y` (`main.tex:187`). -/
theorem paretoLineSearchStrategy_hits_prediction {b y : ℝ} (hb : 2 ≤ b) (hy : y ≠ 0) :
    (paretoLineSearchStrategy b y).turnPoint (paretoLineSearchIndex b y) = |y| ∧
    0 < (paretoLineSearchStrategy b y).dir (paretoLineSearchIndex b y) * y := by
  have hb0 : 0 < b := by linarith
  have hy_pos : 0 < |y| := abs_pos.2 hy
  constructor
  · simp only [paretoLineSearchStrategy, paretoLineSearchGamma, ite_eq_right hy]
    field_simp [(pow_pos hb0 _).ne', hy_pos.ne']
  · simp only [LineSearchStrategy.dir, LineSearchStrategy.initSign, paretoLineSearchStrategy,
      ite_eq_right hy]
    set k := paretoLineSearchIndex b y
    by_cases hypos : 0 < y
    · by_cases hev : Even k
      · simp [hev, hypos, hev.neg_one_pow]
      · have hodd : Odd k := Nat.not_even_iff_odd.1 hev
        simp [hev, hypos, hodd.neg_one_pow]
    · push Not at hypos
      have hyneg : y < 0 := lt_of_le_of_ne hypos hy
      by_cases hev : Even k
      · simp [hev, not_lt.2 hypos, hev.neg_one_pow, hyneg]
      · have hodd : Odd k := Nat.not_even_iff_odd.1 hev
        simp [hev, not_lt.2 hypos, hodd.neg_one_pow, hyneg]

private lemma paretoLineSearchStrategy_dir_pos {b y : ℝ} (hy : 0 < y) (i : ℕ) :
    (paretoLineSearchStrategy b y).dir i = (-1 : ℝ) ^ (i + paretoLineSearchIndex b y) := by
  simp only [LineSearchStrategy.dir, LineSearchStrategy.initSign, paretoLineSearchStrategy,
    ite_eq_right hy.ne']
  set k := paretoLineSearchIndex b y
  rw [pow_add]
  by_cases hev : Even k
  · simp [hev, hy, hev.neg_one_pow]
  · have hodd : Odd k := Nat.not_even_iff_odd.1 hev
    simp [hev, hy, hodd.neg_one_pow]

private lemma paretoLineSearchStrategy_dir_neg {b y : ℝ} (hy : y < 0) (i : ℕ) :
    (paretoLineSearchStrategy b y).dir i = -((-1 : ℝ) ^ (i + paretoLineSearchIndex b y)) := by
  simp only [LineSearchStrategy.dir, LineSearchStrategy.initSign, paretoLineSearchStrategy,
    ite_eq_right hy.ne]
  set k := paretoLineSearchIndex b y
  rw [pow_add]
  by_cases hev : Even k
  · simp [hev, not_lt.2 hy.le, hev.neg_one_pow]
  · have hodd : Odd k := Nat.not_even_iff_odd.1 hev
    simp [hev, not_lt.2 hy.le, hodd.neg_one_pow]

/-- Bounds on `j = lineSearchShift b x y` from Lemma 2.1 (`\label{lem:wc-po-os}`,
`main.tex:194`): `1 ≤ (y / x) * b ^ (2 * j) < b ^ 2`. -/
theorem lineSearchShift_bounds {b x y : ℝ} (hb : 2 ≤ b) (hx : 0 < x) (hy : 0 < y) :
    1 ≤ (y / x) * b ^ (2 * lineSearchShift b x y) ∧
    (y / x) * b ^ (2 * lineSearchShift b x y) < b ^ 2 := by
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have h2logb : 0 < 2 * Real.log b := by linarith
  set j := lineSearchShift b x y
  have hle : Real.log (x / y) / (2 * Real.log b) ≤ (j : ℝ) := Int.le_ceil _
  have hlt : (j : ℝ) - 1 < Real.log (x / y) / (2 * Real.log b) := by
    have : (j : ℝ) < Real.log (x / y) / (2 * Real.log b) + 1 :=
      Int.ceil_lt_add_one (Real.log (x / y) / (2 * Real.log b))
    linarith
  have hlog_ub : Real.log (x / y) ≤ Real.log (b ^ (2 * j)) := by
    rw [Real.log_zpow]
    have := (div_le_iff₀ h2logb).1 hle
    push_cast
    linarith
  have hlog_lb : Real.log (b ^ (2 * j - 2)) < Real.log (x / y) := by
    rw [Real.log_zpow]
    have := (lt_div_iff₀ h2logb).1 hlt
    push_cast
    linarith
  have hxy_le : x / y ≤ b ^ (2 * j) :=
    (Real.log_le_log_iff (div_pos hx hy) (zpow_pos hb0 _)).1 hlog_ub
  have hxy_gt : b ^ (2 * j - 2) < x / y :=
    (Real.log_lt_log_iff (zpow_pos hb0 _) (div_pos hx hy)).1 hlog_lb
  constructor
  · have := mul_le_mul_of_nonneg_left hxy_le (div_nonneg hy.le hx.le)
    have hcancel : (y / x) * (x / y) = 1 := by field_simp [hx.ne', hy.ne']
    linarith
  · have hmul := mul_lt_mul_of_pos_left hxy_gt (div_pos hy hx)
    have hcancel : (y / x) * (x / y) = 1 := by field_simp [hx.ne', hy.ne']
    rw [hcancel] at hmul
    have hzpow : b ^ (2 * j) = b ^ (2 * j - 2) * b ^ (2 : ℤ) := by
      rw [← zpow_add₀ hb0.ne']
      congr 1; ring
    rw [hzpow, ← mul_assoc]
    have h1 := mul_lt_mul_of_pos_right hmul (zpow_pos hb0 (2 : ℤ))
    simpa [zpow_ofNat] using h1

/-- If `x ≤ y`, then the integer shift `j = lineSearchShift b x y` satisfies `j ≤ 0`. -/
theorem lineSearchShift_le_zero_of_le {b x y : ℝ} (hb : 2 ≤ b) (hx : 0 < x) (hxy : x ≤ y) :
    lineSearchShift b x y ≤ 0 := by
  have hb1 : 1 < b := by linarith
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  unfold lineSearchShift
  rw [Int.ceil_le, Int.cast_zero]
  exact div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (div_nonneg hx.le hy.le) ((div_le_one hy).2 hxy))
    (by linarith [Real.log_pos hb1])

/-- If `y ∈ (x / b ^ 2, x)`, then the integer shift `j = lineSearchShift b x y` equals `1`. -/
theorem lineSearchShift_eq_one_of_Ioo {b x y : ℝ} (hb : 2 ≤ b) (hx : 0 < x)
    (hlo : x / b ^ 2 < y) (hhi : y < x) :
    lineSearchShift b x y = 1 := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  have hy : 0 < y := lt_trans (div_pos hx (by positivity)) hlo
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have h2logb : 0 < 2 * Real.log b := by linarith
  unfold lineSearchShift
  apply Int.ceil_eq_iff.2
  constructor
  · simp only [Int.cast_one, sub_self]
    exact div_pos (Real.log_pos ((one_lt_div hy).2 hhi)) h2logb
  · rw [Int.cast_one, div_le_one h2logb]
    have hxy_lt : x / y < b ^ 2 := (div_lt_iff₀ hy).2 (by
      have := (div_lt_iff₀ (by positivity : 0 < b ^ 2)).1 hlo; linarith)
    have hlog_lt : Real.log (x / y) < Real.log (b ^ 2) :=
      (Real.log_lt_log_iff (div_pos hx hy) (by positivity)).2 hxy_lt
    rw [Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith

/-- Exact identity from the proof of Lemma 2.1 (`\label{lem:wc-po-os}`, `main.tex:219`):
for `b ≥ 2`, `x ≥ 1`, `y > 0`, and `j = ⌈ln(x / y) / (2 ln b)⌉`,
`A^{LS}_b(x, y) / x = 1 + (2 * b^2 / (b - 1)) * (b^{2(j - 1)} * (y / x) - 1 / (γ_y * b^2 * x))`.
-/
theorem paretoLineSearchCost_pos_eq {b x y : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) (hy : 0 < y) :
    paretoLineSearchCost b x y / x =
      1 + (2 * b ^ 2 / (b - 1)) *
        (b ^ (2 * (lineSearchShift b x y - 1)) * (y / x) -
          1 / (paretoLineSearchGamma b y * b ^ 2 * x)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  have hx0 : 0 < x := by linarith
  set k := paretoLineSearchIndex b y
  set γ := paretoLineSearchGamma b y
  set j := lineSearchShift b x y
  have hγ_ge1 : 1 ≤ γ := (paretoLineSearchGamma_bounds hb).1
  have hγ_pos : 0 < γ := lt_of_lt_of_le one_pos hγ_ge1
  have hy_eq : b ^ (k : ℤ) / γ = y := by
    have := (paretoLineSearchStrategy_hits_prediction hb hy.ne').1
    simpa [paretoLineSearchStrategy, zpow_natCast, abs_of_pos hy] using this
  obtain ⟨hjb1, hjb2⟩ := lineSearchShift_bounds hb hx0 hy
  have hx_le : x ≤ b ^ ((k : ℤ) + 2 * j) / γ := by
    rw [zpow_add₀ hb0.ne', mul_div_right_comm, hy_eq]
    have h := mul_le_mul_of_nonneg_left hjb1 hx0.le
    have hcancel : x * ((y / x) * b ^ (2 * j)) = y * b ^ (2 * j) := by field_simp [hx0.ne']
    linarith
  have hx_gt : b ^ ((k : ℤ) + 2 * j - 2) / γ < x := by
    have hz : b ^ ((k : ℤ) + 2 * j - 2) = b ^ (k : ℤ) * b ^ (2 * j) / b ^ (2 : ℤ) := by
      rw [← zpow_add₀ hb0.ne', ← zpow_sub₀ hb0.ne']
    rw [hz, div_right_comm, mul_div_right_comm, hy_eq]
    have hmul := mul_lt_mul_of_pos_left hjb2 hx0
    have hcancel : x * ((y / x) * b ^ (2 * j)) = y * b ^ (2 * j) := by field_simp [hx0.ne']
    rw [hcancel] at hmul
    rw [div_lt_iff₀ (zpow_pos hb0 (2 : ℤ))]
    have hb2z : b ^ (2 : ℤ) = b ^ 2 := by norm_cast
    rw [hb2z]
    linarith
  have hN_nonneg : 0 ≤ (k : ℤ) + 2 * j := by
    by_contra hneg
    push Not at hneg
    have hlt1 : b ^ ((k : ℤ) + 2 * j) < 1 := zpow_lt_one_of_neg₀ hb1 hneg
    have hge1 : 1 ≤ b ^ ((k : ℤ) + 2 * j) := by
      have := (le_div_iff₀ hγ_pos).1 hx_le
      nlinarith
    linarith
  set N : ℕ := ((k : ℤ) + 2 * j).toNat
  have hN_cast : (N : ℤ) = (k : ℤ) + 2 * j := Int.toNat_of_nonneg hN_nonneg
  have hN_even : Even (N + k) := by
    refine ⟨((k : ℤ) + j).toNat, ?_⟩
    have hkj : 0 ≤ (k : ℤ) + j := by omega
    omega
  have hreach : (paretoLineSearchStrategy b y).reaches x N := by
    constructor
    · rw [paretoLineSearchStrategy_dir_pos hy N, hN_even.neg_one_pow, one_mul]
      exact hx0
    · rw [abs_of_pos hx0]
      change x ≤ b ^ N / γ
      rw [← zpow_natCast b N, hN_cast]
      exact hx_le
  have hmin : ∀ i < N, ¬ (paretoLineSearchStrategy b y).reaches x i := by
    intro i hi hri
    by_cases hev : Even (i + k)
    · have hi_le : (i : ℤ) ≤ (k : ℤ) + 2 * j - 2 := by
        obtain ⟨m₁, hm₁⟩ := hev
        obtain ⟨m₂, hm₂⟩ := hN_even
        omega
      have hpow : b ^ (i : ℤ) ≤ b ^ ((k : ℤ) + 2 * j - 2) := zpow_le_zpow_right₀ hb1.le hi_le
      have htp : (paretoLineSearchStrategy b y).turnPoint i < x := by
        change b ^ i / γ < x
        rw [← zpow_natCast b i]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hpow hγ_pos.le) hx_gt
      have hge := hri.2
      rw [abs_of_pos hx0] at hge
      linarith
    · have hodd : Odd (i + k) := Nat.not_even_iff_odd.1 hev
      have hdir := hri.1
      rw [paretoLineSearchStrategy_dir_pos hy i, hodd.neg_one_pow] at hdir
      linarith
  have hcost : paretoLineSearchCost b x y = x + 2 * ∑ i ∈ Finset.range N, (b ^ i / γ) := by
    unfold paretoLineSearchCost
    rw [LineSearchStrategy.cost_eq_of_first_reach hreach hmin, abs_of_pos hx0]
    rfl
  have hsum : ∑ i ∈ Finset.range N, (b ^ i / γ) = (b ^ N - 1) / ((b - 1) * γ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, geom_sum_eq hb1.ne']
    rw [mul_inv, ← mul_assoc]
  have hbN_eq : b ^ N / γ = b ^ (2 * j) * y := by
    rw [← zpow_natCast b N, hN_cast, zpow_add₀ hb0.ne', mul_div_right_comm, hy_eq, mul_comm]
  have hb2j : b ^ (2 * j) = b ^ 2 * b ^ (2 * (j - 1)) := by
    have : (2 : ℤ) * j = (2 : ℤ) + 2 * (j - 1) := by ring
    rw [this, zpow_add₀ hb0.ne']
    norm_cast
  rw [hcost, hsum]
  have hbN_div : (b ^ N - 1) / ((b - 1) * γ) = (b ^ (2 * j) * y - 1 / γ) / (b - 1) := by
    rw [← hbN_eq]
    field_simp [hγ_pos.ne', (show b - 1 ≠ 0 by linarith)]
  rw [hbN_div, hb2j]
  field_simp [hx0.ne', hb0.ne', hγ_pos.ne', (show b - 1 ≠ 0 by linarith)]

/-- Two-sided bound from Lemma 2.1 (`\label{lem:wc-po-os}`, `main.tex:223-225`):
for `b ≥ 2`, `x ≥ 1`, `y > 0`, and `j = ⌈ln(x / y) / (2 ln b)⌉`, `A^{LS}_b(x, y) / x` lies
between `1 + (2b^2 / (b - 1)) * (b^{2(j - 1)} * (y / x) - 1 / (b^2 * x))` and
`1 + (2b^2 / (b - 1)) * (b^{2(j - 1)} * (y / x))`. -/
theorem paretoLineSearchCost_bounds {b x y : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) (hy : 0 < y) :
    1 + (2 * b ^ 2 / (b - 1)) *
        (b ^ (2 * (lineSearchShift b x y - 1)) * (y / x) - 1 / (b ^ 2 * x)) ≤
      paretoLineSearchCost b x y / x ∧
    paretoLineSearchCost b x y / x ≤
      1 + (2 * b ^ 2 / (b - 1)) * (b ^ (2 * (lineSearchShift b x y - 1)) * (y / x)) := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hγ_ge1 : 1 ≤ paretoLineSearchGamma b y := (paretoLineSearchGamma_bounds hb).1
  have hcoeff : 0 ≤ 2 * b ^ 2 / (b - 1) := div_nonneg (by positivity) (by linarith)
  rw [paretoLineSearchCost_pos_eq hb hx hy]
  constructor
  · have hden : b ^ 2 * x ≤ paretoLineSearchGamma b y * b ^ 2 * x := by
      have := mul_le_mul_of_nonneg_right hγ_ge1 (show 0 ≤ b ^ 2 * x by positivity)
      linarith
    have h1 : 1 / (paretoLineSearchGamma b y * b ^ 2 * x) ≤ 1 / (b ^ 2 * x) :=
      one_div_le_one_div_of_le (by positivity) hden
    nlinarith
  · have hγ_pos : 0 < paretoLineSearchGamma b y := lt_of_lt_of_le one_pos hγ_ge1
    have h2 : 0 ≤ 1 / (paretoLineSearchGamma b y * b ^ 2 * x) := by positivity
    nlinarith

/-- Sharp asymptotic repair of Lemma 2.1 (`\label{lem:wc-po-os}`, `main.tex:197`):
the residual between the leading term `1 + (2b^2 / (b - 1)) * b^{2(j - 1)} * (y / x)` and
`A^{LS}_b(x, y) / x` is `O(1 / x)` as `x → ∞` (for any positive prediction sequence `y x > 0`). -/
theorem paretoLineSearchCost_residual_isBigO {b : ℝ} (hb : 2 ≤ b) (y : ℝ → ℝ)
    (hy : ∀ᶠ x in atTop, 0 < y x) :
    (fun x ↦ (1 + (2 * b ^ 2 / (b - 1)) *
          (b ^ (2 * (lineSearchShift b x (y x) - 1)) * (y x / x))) -
        paretoLineSearchCost b x (y x) / x) =O[atTop] (fun x ↦ 1 / x) := by
  refine Asymptotics.IsBigO.of_bound (2 / (b - 1)) ?_
  filter_upwards [hy, eventually_ge_atTop (1 : ℝ)] with x hyx hx1
  obtain ⟨hlb, hub⟩ := paretoLineSearchCost_bounds hb hx1 hyx
  have hdiff_nn : 0 ≤ (1 + (2 * b ^ 2 / (b - 1)) *
      (b ^ (2 * (lineSearchShift b x (y x) - 1)) * (y x / x))) -
      paretoLineSearchCost b x (y x) / x := by linarith
  have hdiff_ub : (1 + (2 * b ^ 2 / (b - 1)) *
      (b ^ (2 * (lineSearchShift b x (y x) - 1)) * (y x / x))) -
      paretoLineSearchCost b x (y x) / x ≤ (2 / (b - 1)) * (1 / x) := by
    have heq : (2 * b ^ 2 / (b - 1)) * (1 / (b ^ 2 * x)) = (2 / (b - 1)) * (1 / x) := by
      field_simp [(show b ≠ 0 by linarith), (show b - 1 ≠ 0 by linarith), (show x ≠ 0 by linarith)]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdiff_nn,
    abs_of_nonneg (one_div_nonneg.2 (by linarith))]
  exact hdiff_ub

/-- Disproof of the literal `o(1 / x)` error term in Lemma 2.1 (`\label{lem:wc-po-os}`,
`main.tex:197`): for every `b ≥ 2` and any prediction `y x ≥ 1` (in particular constant `y = 1`),
the subtracted residual equals `2 / ((b - 1) * γ_y * x) > 2 / ((b - 1) * b * x)`, so it is
`Θ(1 / x)` and never `o(1 / x)` as `x → ∞`. -/
theorem paretoLineSearchCost_residual_not_isLittleO {b : ℝ} (hb : 2 ≤ b) (y : ℝ → ℝ)
    (hy : ∀ᶠ x in atTop, 1 ≤ y x) :
    ¬ ((fun x ↦ (1 + (2 * b ^ 2 / (b - 1)) *
          (b ^ (2 * (lineSearchShift b x (y x) - 1)) * (y x / x))) -
        paretoLineSearchCost b x (y x) / x) =o[atTop] (fun x ↦ 1 / x)) := by
  intro ho
  have hc_pos : 0 < 1 / ((b - 1) * b) := by
    have : 0 < (b - 1) * b := by nlinarith
    exact div_pos one_pos this
  have hbound := ho.bound hc_pos
  have hev : ∀ᶠ (x : ℝ) in atTop, False := by
    filter_upwards [hbound, hy, eventually_ge_atTop (1 : ℝ)] with x hbx hyx hx1
    have hy0 : 0 < y x := by linarith
    have heq := paretoLineSearchCost_pos_eq hb hx1 hy0
    have hγ_lt : paretoLineSearchGamma b (y x) < b :=
      (paretoLineSearchGamma_bounds hb).2 (by rw [abs_of_pos hy0]; exact hyx)
    have hγ_pos : 0 < paretoLineSearchGamma b (y x) :=
      lt_of_lt_of_le one_pos (paretoLineSearchGamma_bounds hb).1
    have hres : (1 + (2 * b ^ 2 / (b - 1)) *
          (b ^ (2 * (lineSearchShift b x (y x) - 1)) * (y x / x))) -
        paretoLineSearchCost b x (y x) / x =
        2 / ((b - 1) * paretoLineSearchGamma b (y x) * x) := by
      rw [heq]
      field_simp [(show b ≠ 0 by linarith), (show b - 1 ≠ 0 by linarith),
        hγ_pos.ne', (show x ≠ 0 by linarith)]
      ring
    have hb0 : 0 < b := by linarith
    have hb1_pos : 0 < b - 1 := by linarith
    have hx0 : 0 < x := by linarith
    have hden1 : 0 < (b - 1) * b * x := mul_pos (mul_pos hb1_pos hb0) hx0
    have hden2 : 0 < (b - 1) * paretoLineSearchGamma b (y x) * x :=
      mul_pos (mul_pos hb1_pos hγ_pos) hx0
    rw [hres, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by norm_num) hden2.le),
      abs_of_nonneg (one_div_nonneg.2 hx0.le)] at hbx
    have hgt : 1 / ((b - 1) * b) * (1 / x) <
        2 / ((b - 1) * paretoLineSearchGamma b (y x) * x) := by
      rw [one_div_mul_one_div, div_lt_div_iff₀ hden1 hden2]
      have hmul : (b - 1) * paretoLineSearchGamma b (y x) * x < (b - 1) * b * x :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hγ_lt hb1_pos) hx0
      linarith
    linarith
  obtain ⟨x, hx⟩ := hev.exists
  exact hx

/-- Non-vacuity witness for `paretoLineSearchCost_residual_not_isLittleO` at `b = 2`, `y ≡ 1`. -/
theorem paretoLineSearchCost_residual_not_isLittleO_witness :
    ¬ ((fun x ↦ (1 + (2 * (2 : ℝ) ^ 2 / (2 - 1)) *
          ((2 : ℝ) ^ (2 * (lineSearchShift 2 x 1 - 1)) * (1 / x))) -
        paretoLineSearchCost 2 x 1 / x) =o[atTop] (fun x ↦ 1 / x)) :=
  paretoLineSearchCost_residual_not_isLittleO le_rfl (fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦ le_rfl)

private noncomputable def lineSearchShiftNeg (b x y : ℝ) : ℤ :=
  Int.ceil ((Real.log (x / (-y)) - Real.log b) / (2 * Real.log b))

private lemma paretoLineSearchCost_neg_eq {b x y : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) (hy : y < 0) :
    paretoLineSearchCost b x y =
      x + (2 / (b - 1)) *
        (b ^ (2 * lineSearchShiftNeg b x y + 1) * (-y) - 1 / paretoLineSearchGamma b y) ∧
    paretoLineSearchCost b x y / x ≤ 1 + 2 * b ^ 2 / (b - 1) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hny : 0 < -y := neg_pos.2 hy
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have h2logb : 0 < 2 * Real.log b := by linarith
  set k := paretoLineSearchIndex b y
  set γ := paretoLineSearchGamma b y
  set j := lineSearchShiftNeg b x y
  have hγ_ge1 : 1 ≤ γ := (paretoLineSearchGamma_bounds hb).1
  have hγ_pos : 0 < γ := lt_of_lt_of_le one_pos hγ_ge1
  have hy_eq : b ^ (k : ℤ) / γ = -y := by
    have := (paretoLineSearchStrategy_hits_prediction hb hy.ne).1
    simpa [paretoLineSearchStrategy, zpow_natCast, abs_of_neg hy] using this
  have hle : (Real.log (x / (-y)) - Real.log b) / (2 * Real.log b) ≤ (j : ℝ) := Int.le_ceil _
  have hlt : (j : ℝ) - 1 < (Real.log (x / (-y)) - Real.log b) / (2 * Real.log b) := by
    have : (j : ℝ) < (Real.log (x / (-y)) - Real.log b) / (2 * Real.log b) + 1 :=
      Int.ceil_lt_add_one ((Real.log (x / (-y)) - Real.log b) / (2 * Real.log b))
    linarith
  have hlog_ub : Real.log (x / (-y)) ≤ Real.log (b ^ (2 * j + 1)) := by
    rw [Real.log_zpow]
    have := (div_le_iff₀ h2logb).1 hle
    push_cast
    linarith
  have hlog_lb : Real.log (b ^ (2 * j - 1)) < Real.log (x / (-y)) := by
    rw [Real.log_zpow]
    have := (lt_div_iff₀ h2logb).1 hlt
    push_cast
    linarith
  have hxy_le : x / (-y) ≤ b ^ (2 * j + 1) :=
    (Real.log_le_log_iff (div_pos hx0 hny) (zpow_pos hb0 _)).1 hlog_ub
  have hxy_gt : b ^ (2 * j - 1) < x / (-y) :=
    (Real.log_lt_log_iff (zpow_pos hb0 _) (div_pos hx0 hny)).1 hlog_lb
  have hx_le : x ≤ b ^ ((k : ℤ) + 2 * j + 1) / γ := by
    have hz : (k : ℤ) + 2 * j + 1 = (k : ℤ) + (2 * j + 1) := by ring
    rw [hz, zpow_add₀ hb0.ne', mul_div_right_comm, hy_eq]
    have := (div_le_iff₀ hny).1 hxy_le
    linarith
  have hx_gt : b ^ ((k : ℤ) + 2 * j - 1) / γ < x := by
    have hz : (k : ℤ) + 2 * j - 1 = (k : ℤ) + (2 * j - 1) := by ring
    rw [hz, zpow_add₀ hb0.ne', mul_div_right_comm, hy_eq]
    have := (lt_div_iff₀ hny).1 hxy_gt
    linarith
  have hN_nonneg : 0 ≤ (k : ℤ) + 2 * j + 1 := by
    by_contra hneg
    push Not at hneg
    have hlt1 : b ^ ((k : ℤ) + 2 * j + 1) < 1 := zpow_lt_one_of_neg₀ hb1 hneg
    have hge1 : 1 ≤ b ^ ((k : ℤ) + 2 * j + 1) := by
      have := (le_div_iff₀ hγ_pos).1 hx_le
      nlinarith
    linarith
  set N : ℕ := ((k : ℤ) + 2 * j + 1).toNat
  have hN_cast : (N : ℤ) = (k : ℤ) + 2 * j + 1 := Int.toNat_of_nonneg hN_nonneg
  have hN_odd : Odd (N + k) := by
    refine ⟨((k : ℤ) + j).toNat, ?_⟩
    have hkj : 0 ≤ (k : ℤ) + j := by omega
    omega
  have hreach : (paretoLineSearchStrategy b y).reaches x N := by
    constructor
    · rw [paretoLineSearchStrategy_dir_neg hy N, hN_odd.neg_one_pow, neg_neg, one_mul]
      exact hx0
    · rw [abs_of_pos hx0]
      change x ≤ b ^ N / γ
      rw [← zpow_natCast b N, hN_cast]
      exact hx_le
  have hmin : ∀ i < N, ¬ (paretoLineSearchStrategy b y).reaches x i := by
    intro i hi hri
    by_cases hodd : Odd (i + k)
    · have hi_le : (i : ℤ) ≤ (k : ℤ) + 2 * j - 1 := by
        obtain ⟨m₁, hm₁⟩ := hodd
        obtain ⟨m₂, hm₂⟩ := hN_odd
        omega
      have hpow : b ^ (i : ℤ) ≤ b ^ ((k : ℤ) + 2 * j - 1) := zpow_le_zpow_right₀ hb1.le hi_le
      have htp : (paretoLineSearchStrategy b y).turnPoint i < x := by
        change b ^ i / γ < x
        rw [← zpow_natCast b i]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hpow hγ_pos.le) hx_gt
      have hge := hri.2
      rw [abs_of_pos hx0] at hge
      linarith
    · have hev : Even (i + k) := Nat.not_odd_iff_even.1 hodd
      have hdir := hri.1
      rw [paretoLineSearchStrategy_dir_neg hy i, hev.neg_one_pow] at hdir
      linarith
  have hcost : paretoLineSearchCost b x y =
      x + (2 / (b - 1)) * (b ^ (2 * j + 1) * (-y) - 1 / γ) := by
    unfold paretoLineSearchCost
    rw [LineSearchStrategy.cost_eq_of_first_reach hreach hmin, abs_of_pos hx0]
    change x + 2 * ∑ i ∈ Finset.range N, (b ^ i / γ) = _
    have hsum : ∑ i ∈ Finset.range N, (b ^ i / γ) = (b ^ N - 1) / ((b - 1) * γ) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, geom_sum_eq hb1.ne']
      rw [mul_inv, ← mul_assoc]
    rw [hsum]
    have hbN_eq : b ^ N / γ = b ^ (2 * j + 1) * (-y) := by
      have hz : (k : ℤ) + 2 * j + 1 = (k : ℤ) + (2 * j + 1) := by ring
      rw [← zpow_natCast b N, hN_cast, hz, zpow_add₀ hb0.ne', mul_div_right_comm, hy_eq, mul_comm]
    have hsub : (b ^ N - 1) / ((b - 1) * γ) = (b ^ (2 * j + 1) * (-y) - 1 / γ) / (b - 1) := by
      rw [← hbN_eq]
      field_simp [hγ_pos.ne', (show b - 1 ≠ 0 by linarith)]
    rw [hsub]
    ring
  refine ⟨hcost, ?_⟩
  rw [hcost, div_le_iff₀ hx0]
  have hbound : b ^ (2 * j + 1) * (-y) ≤ b ^ 2 * x := by
    have hz : b ^ (2 * j + 1) = b ^ (2 * j - 1) * b ^ (2 : ℤ) := by
      rw [← zpow_add₀ hb0.ne']; congr 1; ring
    rw [hz]
    have h1 : b ^ (2 * j - 1) * (-y) < x := (lt_div_iff₀ hny).1 hxy_gt
    have h2 : b ^ (2 : ℤ) = b ^ 2 := by norm_cast
    rw [h2]
    nlinarith [show 0 < b ^ 2 by positivity]
  have hγ_inv : 0 ≤ 1 / γ := by positivity
  have hcoeff : 0 ≤ 2 / (b - 1) := div_nonneg (by norm_num) (by linarith)
  have h1 : (2 / (b - 1)) * (b ^ (2 * j + 1) * (-y) - 1 / γ) ≤ (2 / (b - 1)) * (b ^ 2 * x) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoeff
  have h2 : x + (2 / (b - 1)) * (b ^ 2 * x) = (1 + 2 * b ^ 2 / (b - 1)) * x := by ring
  linarith

private lemma paretoLineSearchCost_zero_robust {b x : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ |x|) :
    paretoLineSearchCost b x 0 / |x| ≤ 1 + 2 * b ^ 2 / (b - 1) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  have hx_pos : 0 < |x| := by linarith
  have hstrat_tp : ∀ i, (paretoLineSearchStrategy b 0).turnPoint i = b ^ i := by
    intro i; simp [paretoLineSearchStrategy, paretoLineSearchGamma]
  have hstrat_dir : ∀ i, (paretoLineSearchStrategy b 0).dir i = (-1 : ℝ) ^ i := by
    intro i; simp [LineSearchStrategy.dir, LineSearchStrategy.initSign, paretoLineSearchStrategy]
  have hex : ∃ i, (paretoLineSearchStrategy b 0).reaches x i := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt |x| hb1
    by_cases hxp : 0 < x
    · refine ⟨2 * m, ?_, ?_⟩
      · rw [hstrat_dir, pow_mul, neg_one_sq, one_pow, one_mul]; exact hxp
      · rw [hstrat_tp]; exact le_trans hm.le (pow_le_pow_right₀ hb1.le (by omega))
    · push Not at hxp
      have hxn : x < 0 := lt_of_le_of_ne hxp (by intro h; simp [h] at hx; linarith)
      refine ⟨2 * m + 1, ?_, ?_⟩
      · rw [hstrat_dir, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; linarith
      · rw [hstrat_tp]; exact le_trans hm.le (pow_le_pow_right₀ hb1.le (by omega))
  classical
  set N := Nat.find hex
  have hN_reach : (paretoLineSearchStrategy b 0).reaches x N := Nat.find_spec hex
  have hN_min : ∀ i < N, ¬ (paretoLineSearchStrategy b 0).reaches x i :=
    fun i hi ↦ Nat.find_min hex hi
  have hcost : paretoLineSearchCost b x 0 = |x| + 2 * ((b ^ N - 1) / (b - 1)) := by
    unfold paretoLineSearchCost
    rw [LineSearchStrategy.cost_eq_of_first_reach hN_reach hN_min]
    simp only [hstrat_tp, geom_sum_eq hb1.ne']
  rw [hcost, div_le_iff₀ hx_pos]
  by_cases hN2 : N < 2
  · have hpow : b ^ N ≤ b := by
      have hN1 : N ≤ 1 := by omega
      simpa using pow_le_pow_right₀ hb1.le hN1
    have h1 : 2 * ((b ^ N - 1) / (b - 1)) ≤ 2 * b ^ 2 / (b - 1) * |x| := by
      have hsub : b ^ N - 1 ≤ b ^ 2 * |x| := by nlinarith
      have := div_le_div_of_nonneg_right hsub (show 0 ≤ b - 1 by linarith)
      have hrhs : 2 * (b ^ 2 * |x| / (b - 1)) = 2 * b ^ 2 / (b - 1) * |x| := by ring
      linarith
    linarith
  · push Not at hN2
    have hdir_same : (paretoLineSearchStrategy b 0).dir (N - 2) =
        (paretoLineSearchStrategy b 0).dir N := by
      rw [hstrat_dir, hstrat_dir]
      have : N = (N - 2) + 2 := by omega
      conv_rhs => rw [this, pow_add, neg_one_sq, mul_one]
    have hnot : ¬ (paretoLineSearchStrategy b 0).reaches x (N - 2) := hN_min (N - 2) (by omega)
    have hdir_pos : 0 < (paretoLineSearchStrategy b 0).dir (N - 2) * x := by
      rw [hdir_same]; exact hN_reach.1
    have hlt : b ^ (N - 2) < |x| := by
      by_contra hle; push Not at hle
      exact hnot ⟨hdir_pos, by rw [hstrat_tp]; exact hle⟩
    have hpow : b ^ N < b ^ 2 * |x| := by
      have : N = (N - 2) + 2 := by omega
      rw [this, pow_add]
      nlinarith [show 0 < b ^ 2 by positivity]
    have h1 : 2 * ((b ^ N - 1) / (b - 1)) ≤ 2 * b ^ 2 / (b - 1) * |x| := by
      have := div_le_div_of_nonneg_right (show b ^ N - 1 ≤ b ^ 2 * |x| by linarith)
        (show 0 ≤ b - 1 by linarith)
      have hrhs : 2 * (b ^ 2 * |x| / (b - 1)) = 2 * b ^ 2 / (b - 1) * |x| := by ring
      linarith
    linarith

/-- Symmetry of `A^{LS}_b`: negating both target and prediction leaves the traveled distance
unchanged for nonzero `y`. -/
theorem paretoLineSearchCost_neg_neg {b x y : ℝ} (hy : y ≠ 0) :
    paretoLineSearchCost b (-x) (-y) = paretoLineSearchCost b x y := by
  have hk : paretoLineSearchIndex b (-y) = paretoLineSearchIndex b y := by
    simp [paretoLineSearchIndex]
  have hγ : paretoLineSearchGamma b (-y) = paretoLineSearchGamma b y := by
    simp [paretoLineSearchGamma, hk, hy]
  have htp : ∀ i, (paretoLineSearchStrategy b (-y)).turnPoint i =
      (paretoLineSearchStrategy b y).turnPoint i := by
    intro i; simp [paretoLineSearchStrategy, hγ]
  have hdir : ∀ i, (paretoLineSearchStrategy b (-y)).dir i =
      -(paretoLineSearchStrategy b y).dir i := by
    intro i
    rcases lt_or_gt_of_ne hy with hyn | hyp
    · rw [paretoLineSearchStrategy_dir_pos (neg_pos.2 hyn),
        paretoLineSearchStrategy_dir_neg hyn, hk, neg_neg]
    · rw [paretoLineSearchStrategy_dir_neg (neg_lt_zero.2 hyp),
        paretoLineSearchStrategy_dir_pos hyp, hk]
  have hreach : ∀ i, (paretoLineSearchStrategy b (-y)).reaches (-x) i ↔
      (paretoLineSearchStrategy b y).reaches x i := by
    intro i
    simp only [LineSearchStrategy.reaches, hdir, htp, neg_mul_neg, abs_neg]
  classical
  unfold paretoLineSearchCost LineSearchStrategy.cost
  have hex : (∃ i, (paretoLineSearchStrategy b (-y)).reaches (-x) i) ↔
      (∃ i, (paretoLineSearchStrategy b y).reaches x i) := exists_congr hreach
  by_cases h : ∃ i, (paretoLineSearchStrategy b y).reaches x i
  · have h' : ∃ i, (paretoLineSearchStrategy b (-y)).reaches (-x) i := hex.2 h
    simp only [h', h, ↓reduceDIte, abs_neg]
    have hfind : Nat.find h' = Nat.find h := by
      apply (Nat.find_eq_iff h').2
      exact ⟨(hreach _).2 (Nat.find_spec h), fun i hi hri ↦ Nat.find_min h hi ((hreach i).1 hri)⟩
    rw [hfind]
    simp [htp]
  · have h' : ¬ ∃ i, (paretoLineSearchStrategy b (-y)).reaches (-x) i := mt hex.1 h
    simp only [h', h, ↓reduceDIte]

private lemma paretoLineSearchCost_robustness_pos_pos {b x y : ℝ}
    (hb : 2 ≤ b) (hx : 1 ≤ x) (hy : 0 < y) :
    paretoLineSearchCost b x y / x ≤ 1 + 2 * b ^ 2 / (b - 1) := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hpos := (paretoLineSearchCost_bounds hb hx hy).2
  obtain ⟨_, hjb2⟩ := lineSearchShift_bounds hb hx0 hy
  have hz : b ^ (2 * lineSearchShift b x y) =
      b ^ 2 * b ^ (2 * (lineSearchShift b x y - 1)) := by
    have : (2 : ℤ) * lineSearchShift b x y =
        (2 : ℤ) + 2 * (lineSearchShift b x y - 1) := by ring
    rw [this, zpow_add₀ hb0.ne']; norm_cast
  rw [hz] at hjb2
  have hstep : b ^ (2 * (lineSearchShift b x y - 1)) * (y / x) ≤ 1 := by
    have hlt : b ^ 2 * (b ^ (2 * (lineSearchShift b x y - 1)) * (y / x)) < b ^ 2 * 1 := by
      linarith
    nlinarith [show 0 < b ^ 2 by positivity]
  have hcoeff : 0 ≤ 2 * b ^ 2 / (b - 1) := div_nonneg (by positivity) (by linarith)
  nlinarith

/-- Global robustness of `A^{LS}_b` (`main.tex:184`): for all `b ≥ 2`, `|x| ≥ 1`, and `y : ℝ`,
`A^{LS}_b(x, y) / |x| ≤ 1 + 2 * b ^ 2 / (b - 1)`. -/
theorem paretoLineSearchCost_robustness {b x y : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ |x|) :
    paretoLineSearchCost b x y / |x| ≤ 1 + 2 * b ^ 2 / (b - 1) := by
  by_cases hy0 : y = 0
  · subst hy0; exact paretoLineSearchCost_zero_robust hb hx
  · rcases lt_or_gt_of_ne (show x ≠ 0 by intro h; simp [h] at hx; linarith) with hxn | hxp
    · rw [← paretoLineSearchCost_neg_neg hy0, ← abs_neg x]
      have hnx : 1 ≤ -x := by rwa [abs_of_neg hxn] at hx
      rw [abs_of_pos (by linarith : 0 < -x)]
      rcases lt_or_gt_of_ne hy0 with hyn | hyp
      · exact paretoLineSearchCost_robustness_pos_pos hb hnx (neg_pos.2 hyn)
      · exact (paretoLineSearchCost_neg_eq hb hnx (neg_lt_zero.2 hyp)).2
    · have hx1 : 1 ≤ x := by rwa [abs_of_pos hxp] at hx
      rw [abs_of_pos hxp]
      rcases lt_or_gt_of_ne hy0 with hyn | hyp
      · exact (paretoLineSearchCost_neg_eq hb hx1 hyn).2
      · exact paretoLineSearchCost_robustness_pos_pos hb hx1 hyp

/-- Consistency of `A^{LS}_b` (`main.tex:183`): for all `b ≥ 2` and `|x| ≥ 1`,
`A^{LS}_b(x, x) / |x| ≤ (b + 1) / (b - 1)`. -/
theorem paretoLineSearchCost_consistency {b x : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ |x|) :
    paretoLineSearchCost b x x / |x| ≤ (b + 1) / (b - 1) := by
  have hxne : x ≠ 0 := by intro h; simp [h] at hx; linarith
  have hsimp : 1 + (2 * b ^ 2 / (b - 1)) * (b ^ (2 * ((0 : ℤ) - 1)) * 1) = (b + 1) / (b - 1) := by
    have hb0 : b ≠ 0 := by linarith
    have hb1 : b - 1 ≠ 0 := by linarith
    have hz : b ^ (2 * ((0 : ℤ) - 1)) = (b ^ 2)⁻¹ := by
      rw [show (2 : ℤ) * (0 - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
    rw [hz, mul_one]
    field_simp [hb0, hb1]
    ring
  rcases lt_or_gt_of_ne hxne with hxn | hxp
  · rw [← paretoLineSearchCost_neg_neg hxne, ← abs_neg x]
    have hnx : 1 ≤ -x := by rwa [abs_of_neg hxn] at hx
    rw [abs_of_pos (by linarith : 0 < -x)]
    have hub := (paretoLineSearchCost_bounds hb hnx (by linarith : 0 < -x)).2
    have hj : lineSearchShift b (-x) (-x) = 0 := by
      simp [lineSearchShift, div_self (show -x ≠ 0 by linarith)]
    rw [hj, div_self (show -x ≠ 0 by linarith)] at hub
    linarith
  · have hx1 : 1 ≤ x := by rwa [abs_of_pos hxp] at hx
    rw [abs_of_pos hxp]
    have hub := (paretoLineSearchCost_bounds hb hx1 hxp).2
    have hj : lineSearchShift b x x = 0 := by
      simp [lineSearchShift, div_self hxne]
    rw [hj, div_self hxne] at hub
    linarith

/-- Nonnegativity of `A^{LS}_b(x, y)` for `b ≥ 2`. -/
theorem paretoLineSearchCost_nonneg {b x y : ℝ} (hb : 2 ≤ b) :
    0 ≤ paretoLineSearchCost b x y := by
  classical
  unfold paretoLineSearchCost LineSearchStrategy.cost
  split_ifs with hex
  · refine add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_))
    change 0 ≤ b ^ i / paretoLineSearchGamma b y
    have hγ : 0 < paretoLineSearchGamma b y :=
      lt_of_lt_of_le one_pos (paretoLineSearchGamma_bounds hb).1
    exact div_nonneg (pow_nonneg (by linarith) i) hγ.le
  · exact le_rfl

/-- Borel measurability of `y ↦ A^{LS}_b(x, y)` for `b ≥ 2` and `x ≥ 1`. -/
theorem measurable_paretoLineSearchCost {b x : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) :
    Measurable (fun y : ℝ ↦ paretoLineSearchCost b x y) := by
  have hx0 : 0 < x := by linarith
  have hmeas_abs : Measurable (fun y : ℝ ↦ |y|) := continuous_abs.measurable
  have hmeas_idx : Measurable (fun y : ℝ ↦ paretoLineSearchIndex b y) :=
    Nat.measurable_ceil.comp ((Real.measurable_log.comp hmeas_abs).div_const _)
  have hmeas_gamma : Measurable (fun y : ℝ ↦ paretoLineSearchGamma b y) := by
    unfold paretoLineSearchGamma
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact ((measurable_of_countable fun n : ℕ ↦ b ^ n).comp hmeas_idx).div hmeas_abs
  have hmeas_shift : Measurable (fun y : ℝ ↦ lineSearchShift b x y) := by
    unfold lineSearchShift
    exact Int.measurable_ceil.comp
      ((Real.measurable_log.comp (measurable_const.div measurable_id)).div_const _)
  have hmeas_shiftNeg : Measurable (fun y : ℝ ↦ lineSearchShiftNeg b x y) := by
    unfold lineSearchShiftNeg
    exact Int.measurable_ceil.comp
      (((Real.measurable_log.comp (measurable_const.div measurable_neg)).sub
        measurable_const).div_const _)
  have hmeas_pos : Measurable (fun y : ℝ ↦
      x * (1 + (2 * b ^ 2 / (b - 1)) *
        (b ^ (2 * (lineSearchShift b x y - 1)) * (y / x) -
          1 / (paretoLineSearchGamma b y * b ^ 2 * x)))) := by
    have hz : Measurable (fun y : ℝ ↦ b ^ (2 * (lineSearchShift b x y - 1))) :=
      (measurable_of_countable fun z : ℤ ↦ b ^ z).comp
        ((hmeas_shift.sub measurable_const).const_mul 2)
    have h1 : Measurable (fun y : ℝ ↦ b ^ (2 * (lineSearchShift b x y - 1)) * (y / x)) :=
      hz.mul (measurable_id.div_const x)
    have h2 : Measurable (fun y : ℝ ↦ 1 / (paretoLineSearchGamma b y * b ^ 2 * x)) :=
      measurable_const.div ((hmeas_gamma.mul_const _).mul_const _)
    exact measurable_const.mul (measurable_const.add (measurable_const.mul (h1.sub h2)))
  have hmeas_neg : Measurable (fun y : ℝ ↦
      x + (2 / (b - 1)) *
        (b ^ (2 * lineSearchShiftNeg b x y + 1) * (-y) - 1 / paretoLineSearchGamma b y)) := by
    have hz : Measurable (fun y : ℝ ↦ b ^ (2 * lineSearchShiftNeg b x y + 1)) :=
      (measurable_of_countable fun z : ℤ ↦ b ^ z).comp
        ((hmeas_shiftNeg.const_mul 2).add measurable_const)
    exact measurable_const.add
      (measurable_const.mul ((hz.mul measurable_neg).sub (measurable_const.div hmeas_gamma)))
  have heq : (fun y : ℝ ↦ paretoLineSearchCost b x y) =
      fun y ↦ if 0 < y then
        x * (1 + (2 * b ^ 2 / (b - 1)) *
          (b ^ (2 * (lineSearchShift b x y - 1)) * (y / x) -
            1 / (paretoLineSearchGamma b y * b ^ 2 * x)))
      else if y < 0 then
        x + (2 / (b - 1)) *
          (b ^ (2 * lineSearchShiftNeg b x y + 1) * (-y) - 1 / paretoLineSearchGamma b y)
      else
        paretoLineSearchCost b x 0 := by
    ext y
    split_ifs with h1 h2
    · rw [← paretoLineSearchCost_pos_eq hb hx h1, mul_div_cancel₀ _ hx0.ne']
    · exact (paretoLineSearchCost_neg_eq hb hx h2).1
    · push Not at h1 h2
      have hy0 : y = 0 := le_antisymm h1 h2
      rw [hy0]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi hmeas_pos
    (Measurable.ite measurableSet_Iio hmeas_neg measurable_const)

/-- Proposition 2.2 (`\label{prop:AOS-brittle}`, `main.tex:231-236`): for every `b ≥ 2` and
`ε > 0`, `sup_{x, y : |x| ≥ 1 ∧ |x - y| ≤ ε * x} A^{LS}_b(x, y) / |x| = 1 + 2 * b^2 / (b - 1)`.
-/
theorem paretoLineSearch_brittle {b ε : ℝ} (hb : 2 ≤ b) (hε : 0 < ε) :
    sSup {v : ℝ | ∃ x y, 1 ≤ |x| ∧ |x - y| ≤ ε * x ∧ v = paretoLineSearchCost b x y / |x|} =
      1 + 2 * b ^ 2 / (b - 1) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  set S : Set ℝ :=
    {v : ℝ | ∃ x y, 1 ≤ |x| ∧ |x - y| ≤ ε * x ∧ v = paretoLineSearchCost b x y / |x|}
  have hne : S.Nonempty := by
    refine ⟨paretoLineSearchCost b 1 1 / |(1 : ℝ)|, 1, 1, by norm_num, by simp [hε.le], rfl⟩
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt hne
  · rintro v ⟨x, y, hx, _, rfl⟩
    exact paretoLineSearchCost_robustness hb hx
  · intro w hw
    set gap : ℝ := (1 + 2 * b ^ 2 / (b - 1)) - w
    have hgap : 0 < gap := sub_pos.2 hw
    set x : ℝ := max 1 (8 / ((b - 1) * gap))
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx0 : 0 < x := by linarith
    have hx_big : 2 / ((b - 1) * x) < gap / 2 := by
      have hx_ge : 8 / ((b - 1) * gap) ≤ x := le_max_right _ _
      have h1 : 8 ≤ (b - 1) * gap * x := by
        have := (div_le_iff₀ (mul_pos (by linarith : 0 < b - 1) hgap)).1 hx_ge
        linarith
      rw [div_lt_iff₀ (mul_pos (by linarith : 0 < b - 1) hx0)]
      linarith
    set δ : ℝ := min (min (ε / 2) (1 / 2)) ((b - 1) * gap / (8 * b ^ 2))
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε) (by norm_num))
      (div_pos (mul_pos (by linarith) hgap) (by positivity))
    have hδ_le_ε : δ ≤ ε := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith))
    have hδ_le_half : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_small : (2 * b ^ 2 / (b - 1)) * δ < gap / 2 := by
      have hle : δ ≤ (b - 1) * gap / (8 * b ^ 2) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle
        (div_nonneg (by positivity : 0 ≤ 2 * b ^ 2) (by linarith : 0 ≤ b - 1))
      have hsimp : (2 * b ^ 2 / (b - 1)) * ((b - 1) * gap / (8 * b ^ 2)) = gap / 4 := by
        field_simp [(show b ≠ 0 by linarith), (show b - 1 ≠ 0 by linarith)]
        ring
      linarith
    set y : ℝ := (1 - δ) * x
    have hy0 : 0 < y := mul_pos (by linarith) hx0
    have hy_lt_x : y < x := by dsimp only [y]; nlinarith
    have hy_gt : x / b ^ 2 < y := by
      rw [div_lt_iff₀ (by positivity : 0 < b ^ 2)]
      dsimp only [y]
      have h1 : 1 < (1 - δ) * b ^ 2 := by nlinarith
      have := mul_lt_mul_of_pos_right h1 hx0
      linarith
    have hj : lineSearchShift b x y = 1 := lineSearchShift_eq_one_of_Ioo hb hx0 hy_gt hy_lt_x
    have hlb := (paretoLineSearchCost_bounds hb hx1 hy0).1
    rw [hj] at hlb
    have hlb' : 1 + (2 * b ^ 2 / (b - 1)) * (1 - δ) - 2 / ((b - 1) * x) ≤
        paretoLineSearchCost b x y / x := by
      have hyx : y / x = 1 - δ := by dsimp only [y]; field_simp [hx0.ne']
      have hz0 : b ^ (2 * ((1 : ℤ) - 1)) = 1 := by simp
      rw [hz0, one_mul, hyx] at hlb
      have halg : 1 + 2 * b ^ 2 / (b - 1) * (1 - δ - 1 / (b ^ 2 * x)) =
          1 + 2 * b ^ 2 / (b - 1) * (1 - δ) - 2 / ((b - 1) * x) := by
        field_simp [hb0.ne', (show b - 1 ≠ 0 by linarith), hx0.ne']
        ring
      linarith
    have herr : |x - y| ≤ ε * x := by
      have : x - y = δ * x := by dsimp only [y]; ring
      rw [this, abs_of_pos (mul_pos hδ_pos hx0)]
      exact mul_le_mul_of_nonneg_right hδ_le_ε hx0.le
    refine ⟨paretoLineSearchCost b x y / |x|, ⟨x, y, by rw [abs_of_pos hx0]; exact hx1, herr, rfl⟩,
      ?_⟩
    rw [abs_of_pos hx0]
    have : 1 + 2 * b ^ 2 / (b - 1) * (1 - δ) =
        (1 + 2 * b ^ 2 / (b - 1)) - (2 * b ^ 2 / (b - 1)) * δ := by ring
    linarith

/-- Proposition 2.2 phrased directly via `IsBrittle`. -/
theorem paretoLineSearch_isBrittle {b : ℝ} (hb : 2 ≤ b) :
    IsBrittle (fun x ↦ 1 ≤ |x|) (fun _ ↦ True) (paretoLineSearchCost b) (fun x ↦ |x|)
      (1 + 2 * b ^ 2 / (b - 1)) :=
  isBrittle_iff.2 fun _ hε ↦ by
    simpa only [true_and] using paretoLineSearch_brittle hb hε

end Papers.arxiv_2501_12770
