module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Ramponi, Sergio Scarlatti,
   "Credit risk for large portfolios of green and brown loans: extending the ASRF model",
   arXiv:2506.12510 (v1), https://arxiv.org/abs/2506.12510. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_12510.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ZetaValues

/-!
# Power-Law Exposure Granularity and Asymptotics of the Herfindahl–Hirschman Index

This module establishes monotone integral comparison bounds for finite power-law sums
$\sum_{i=1}^N i^{-b}$, derives the exact asymptotic scaling rates and limits of the
Herfindahl–Hirschman concentration index `powerLawHHI N a` for normalized power-law credit
exposures $u_i \propto i^{-a}$ as $N \to \infty$, and evaluates the exact limiting benchmark at
$a = 2$.

## Main declarations

* `Papers.arxiv_2506_12510.integral_rpow_neg_of_lt_one`,
  `Papers.arxiv_2506_12510.integral_rpow_neg_of_one_lt`,
  `Papers.arxiv_2506_12510.integral_rpow_neg_of_ne_one`: closed-form evaluation of
  $\int_1^N x^{-b}\,dx$ for $b \ne 1$.
* `Papers.arxiv_2506_12510.integral_add_rpow_inv_le_sum_Icc_of_nonneg`,
  `Papers.arxiv_2506_12510.sum_Icc_rpow_inv_le_one_add_integral_of_nonneg`,
  `Papers.arxiv_2506_12510.one_add_integral_le_sum_Icc_rpow_inv_of_nonpos`,
  `Papers.arxiv_2506_12510.sum_Icc_rpow_inv_le_rpow_inv_add_integral_of_nonpos`: two-sided
  monotone integral comparison bounds for $\sum_{i=1}^N i^{-b}$.
* `Papers.arxiv_2506_12510.tendsto_sum_Icc_rpow_inv_div_of_lt_one`,
  `Papers.arxiv_2506_12510.tendsto_powerLawNorm_div_of_lt_one`,
  `Papers.arxiv_2506_12510.tendsto_sum_Icc_rpow_inv_of_one_lt`: exact leading asymptotics of
  $\sum_{i=1}^N i^{-b}$ for $b < 1$ and $p$-series convergence for $b > 1$.
* `Papers.arxiv_2506_12510.tendsto_mul_powerLawHHI_of_lt_half`,
  `Papers.arxiv_2506_12510.isBigO_powerLawHHI_of_lt_half`,
  `Papers.arxiv_2506_12510.tendsto_rpow_mul_powerLawHHI_of_half_lt_of_lt_one`,
  `Papers.arxiv_2506_12510.isBigO_powerLawHHI_of_half_lt_of_lt_one`: $O(N^{-1})$ and
  $O(N^{-2(1-a)})$ scaling rates of `powerLawHHI N a` for $a < 1/2$ and $1/2 < a < 1$.
* `Papers.arxiv_2506_12510.tendsto_powerLawHHI_zero_of_le_one`,
  `Papers.arxiv_2506_12510.tendsto_powerLawHHI_of_one_lt`,
  `Papers.arxiv_2506_12510.powerLawHHI_limit_pos_of_one_lt`,
  `Papers.arxiv_2506_12510.isBigO_powerLawHHI_one_of_one_lt`: sharp asymptotic limit of
  `powerLawHHI N a` across all $a \in \mathbb{R}$, vanishing iff $a \le 1$ and converging to
  $\zeta(2a) / \zeta(a)^2 > 0$ for $a > 1$.
* `Papers.arxiv_2506_12510.tendsto_powerLawHHI_two`,
  `Papers.arxiv_2506_12510.powerLawHHI_two_limit_counterexample`: closed-form limit
  $\lim_{N \to \infty} \mathrm{HHI}_N(2) = 2/5$ refuting the heuristic integral ratio
  $(a - 1)^2 / (2a - 1) = 1/3$ at $a = 2$.

## Source correspondence

* `arXiv:2506.12510v1` (`green_skewVas_LHP_v1_GEN_2025.tex`),
  Section 2 (lines 410–436, label `asyInteg` and display equation (10)).

## Formalization Notes

* In `arXiv:2506.12510v1`, display equation (10) (line 434) writes $(a - 1)^2 / (2a - 1)$ for
  $\lim_{N \to \infty} \mathrm{HHI}_N(a)$ in the regime $a > 1$ by substituting the continuous
  integral $\int_1^\infty x^{-b}\,dx = 1 / (b - 1)$ directly for the convergent discrete series
  $\sum_{i=1}^\infty i^{-b} = \zeta(b)$. Because $\sum_{i=1}^N i^{-b} \to \zeta(b)$ rather than
  $1 / (b - 1)$ when $b > 1$, the true limit for $a > 1$ is $\zeta(2a) / \zeta(a)^2$
  (`tendsto_powerLawHHI_of_one_lt`); at $a = 2$, `powerLawHHI N 2` converges to
  $(\pi^4 / 90) / (\pi^2 / 6)^2 = 2 / 5 \ne 1 / 3$ (`powerLawHHI_two_limit_counterexample`). In
  addition, vanishing granularity $\lim_{N \to \infty} \mathrm{HHI}_N(a) = 0$ holds at the
  boundary values $a = 1/2$ and $a = 1$ as well as on $(-\infty, 1/2) \cup (1/2, 1)$
  (`tendsto_powerLawHHI_zero_of_le_one`).
-/

public section

namespace Papers.arxiv_2506_12510

open Filter Topology MeasureTheory Asymptotics

/-! ### Closed-Form Integral Evaluation and Monotone Sum–Integral Comparisons -/

/-- Exact evaluation $\int_1^N x^{-b}\,dx = (N^{1-b} - 1) / (1 - b)$ for $N \ge 1$ and $b < 1$. -/
theorem integral_rpow_neg_of_lt_one {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : b < 1) :
    (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-b)) = ((N : ℝ) ^ (1 - b) - 1) / (1 - b) := by
  have hN' : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
    rw [Set.uIcc_of_le hN']
    intro hmem
    linarith [hmem.1]
  have hb' : -b ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hb', h0⟩)]
  have hexp : -b + 1 = 1 - b := by ring
  rw [hexp, Real.one_rpow]

/-- Exact evaluation $\int_1^N x^{-b}\,dx = (1 - N^{1-b}) / (b - 1)$ for $N \ge 1$ and $b > 1$. -/
theorem integral_rpow_neg_of_one_lt {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 1 < b) :
    (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-b)) = (1 - (N : ℝ) ^ (1 - b)) / (b - 1) := by
  have hN' : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
    rw [Set.uIcc_of_le hN']
    intro hmem
    linarith [hmem.1]
  have hb' : -b ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hb', h0⟩)]
  have hexp : -b + 1 = 1 - b := by ring
  rw [hexp, Real.one_rpow]
  have hne : b - 1 ≠ 0 := sub_ne_zero.mpr hb.ne'
  have hne' : 1 - b ≠ 0 := sub_ne_zero.mpr hb.ne
  field_simp
  ring

/-- Piecewise closed-form evaluation of $\int_1^N x^{-b}\,dx$ for $N \ge 1$ and $b \ne 1$. -/
theorem integral_rpow_neg_of_ne_one {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : b ≠ 1) :
    (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-b)) =
      if b < 1 then ((N : ℝ) ^ (1 - b) - 1) / (1 - b)
      else (1 - (N : ℝ) ^ (1 - b)) / (b - 1) := by
  split_ifs with hlt
  · exact integral_rpow_neg_of_lt_one hN hlt
  · exact integral_rpow_neg_of_one_lt hN (lt_of_le_of_ne (not_lt.mp hlt) hb.symm)

private lemma antitoneOn_rpow_neg_Icc {N : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    AntitoneOn (fun x : ℝ ↦ x ^ (-b)) (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) := by
  intro x hx y _ hxy
  dsimp only
  have hx0 : 0 < x := by simp only [Nat.cast_one] at hx; linarith [hx.1]
  rw [Real.rpow_neg hx0.le, Real.rpow_neg (hx0.le.trans hxy)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 b) (Real.rpow_le_rpow hx0.le hxy hb)

private lemma monotoneOn_rpow_neg_Icc {N : ℕ} {b : ℝ} (hb : b ≤ 0) :
    MonotoneOn (fun x : ℝ ↦ x ^ (-b)) (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := by simp only [Nat.cast_one] at hx; linarith [hx.1]
  exact Real.rpow_le_rpow hx0 hxy (neg_nonneg.mpr hb)

private lemma sum_Icc_eq_sum_Ico_add_last {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 N, f i) = (∑ i ∈ Finset.Ico 1 N, f i) + f N := by
  rw [← Finset.sum_Ico_add_eq_sum_Icc hN]

private lemma sum_Icc_eq_first_add_sum_Ico_succ {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 N, f i) = f 1 + ∑ i ∈ Finset.Ico 1 N, f (i + 1) := by
  have hbij : (∑ i ∈ Finset.Ico 1 N, f (i + 1)) = ∑ k ∈ Finset.Ioc 1 N, f k := by
    refine Finset.sum_nbij (fun i ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hiN⟩
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij; dsimp only at hij; omega
    · intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hk1, hkN⟩
      exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
  have hins : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hbij, hins, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Ioc 1 N)]

private lemma rpow_neg_eq_rpow_inv_of_nonneg {x : ℝ} (hx : 0 ≤ x) (b : ℝ) :
    x ^ (-b) = (x ^ b)⁻¹ :=
  Real.rpow_neg hx b

/-- Monotone integral lower bound $N^{-b} + \int_1^N x^{-b}\,dx \le \sum_{i=1}^N i^{-b}$ for
$N \ge 1$ and $b \ge 0$. -/
theorem integral_add_rpow_inv_le_sum_Icc_of_nonneg {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    ((N : ℝ) ^ b)⁻¹ + (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-b)) ≤
      ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ b)⁻¹ := by
  have hle := AntitoneOn.integral_le_sum_Ico hN (antitoneOn_rpow_neg_Icc (N := N) hb)
  simp only [Nat.cast_one] at hle
  have hsum : (∑ x ∈ Finset.Ico 1 N, (x : ℝ) ^ (-b)) =
      ∑ i ∈ Finset.Ico 1 N, ((i : ℝ) ^ b)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ rpow_neg_eq_rpow_inv_of_nonneg (Nat.cast_nonneg i) b
  rw [hsum] at hle
  rw [sum_Icc_eq_sum_Ico_add_last hN]
  linarith

/-- Integral lower bound $\int_1^N x^{-b}\,dx \le \sum_{i=1}^N i^{-b}$ for $N \ge 1$ and
$b \ge 0$. -/
theorem integral_le_sum_Icc_rpow_inv_of_nonneg {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-b)) ≤ ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ b)⁻¹ := by
  have hpos : 0 ≤ ((N : ℝ) ^ b)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg N) b)
  linarith [integral_add_rpow_inv_le_sum_Icc_of_nonneg hN hb]

/-- Monotone integral upper bound $\sum_{i=1}^N i^{-b} \le 1 + \int_1^N x^{-b}\,dx$ for $N \ge 1$
and $b \ge 0$. -/
theorem sum_Icc_rpow_inv_le_one_add_integral_of_nonneg {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    (∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ b)⁻¹) ≤
      1 + ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-b) := by
  have hle := AntitoneOn.sum_le_integral_Ico hN (antitoneOn_rpow_neg_Icc (N := N) hb)
  simp only [Nat.cast_one] at hle
  have hsum : (∑ i ∈ Finset.Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (-b)) =
      ∑ i ∈ Finset.Ico 1 N, (((i + 1 : ℕ) : ℝ) ^ b)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ rpow_neg_eq_rpow_inv_of_nonneg (Nat.cast_nonneg (i + 1)) b
  rw [hsum] at hle
  rw [sum_Icc_eq_first_add_sum_Ico_succ hN]
  simp only [Nat.cast_one, Real.one_rpow, inv_one]
  linarith

/-- Monotone integral lower bound $1 + \int_1^N x^{-b}\,dx \le \sum_{i=1}^N i^{-b}$ for $N \ge 1$
and $b \le 0$. -/
theorem one_add_integral_le_sum_Icc_rpow_inv_of_nonpos {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : b ≤ 0) :
    1 + (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-b)) ≤
      ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ b)⁻¹ := by
  have hle := MonotoneOn.integral_le_sum_Ico hN (monotoneOn_rpow_neg_Icc (N := N) hb)
  simp only [Nat.cast_one] at hle
  have hsum : (∑ i ∈ Finset.Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (-b)) =
      ∑ i ∈ Finset.Ico 1 N, (((i + 1 : ℕ) : ℝ) ^ b)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ rpow_neg_eq_rpow_inv_of_nonneg (Nat.cast_nonneg (i + 1)) b
  rw [hsum] at hle
  rw [sum_Icc_eq_first_add_sum_Ico_succ hN]
  simp only [Nat.cast_one, Real.one_rpow, inv_one]
  linarith

/-- Monotone integral upper bound $\sum_{i=1}^N i^{-b} \le N^{-b} + \int_1^N x^{-b}\,dx$ for
$N \ge 1$ and $b \le 0$. -/
theorem sum_Icc_rpow_inv_le_rpow_inv_add_integral_of_nonpos {N : ℕ} (hN : 1 ≤ N) {b : ℝ}
    (hb : b ≤ 0) :
    (∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ b)⁻¹) ≤
      ((N : ℝ) ^ b)⁻¹ + ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-b) := by
  have hle := MonotoneOn.sum_le_integral_Ico hN (monotoneOn_rpow_neg_Icc (N := N) hb)
  simp only [Nat.cast_one] at hle
  have hsum : (∑ x ∈ Finset.Ico 1 N, (x : ℝ) ^ (-b)) =
      ∑ i ∈ Finset.Ico 1 N, ((i : ℝ) ^ b)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ rpow_neg_eq_rpow_inv_of_nonneg (Nat.cast_nonneg i) b
  rw [hsum] at hle
  rw [sum_Icc_eq_sum_Ico_add_last hN]
  linarith

/-! ### Asymptotics of Finite Power-Law Sums -/

private lemma tendsto_nat_rpow_neg_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private lemma tendsto_one_add_integral_div {b : ℝ} (hb : b < 1) :
    Tendsto (fun N : ℕ ↦
      (1 + (((N : ℝ) ^ (1 - b) - 1) / (1 - b))) / ((N : ℝ) ^ (1 - b) / (1 - b)))
      atTop (𝓝 1) := by
  have hbpos : 0 < 1 - b := sub_pos.mpr hb
  have hlim : Tendsto (fun N : ℕ ↦ 1 - b * (N : ℝ) ^ (-(1 - b))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_nat_rpow_neg_zero hbpos).const_mul b)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNrpow : (N : ℝ) ^ (1 - b) ≠ 0 := (Real.rpow_pos_of_pos hN0 (1 - b)).ne'
  have hbne : 1 - b ≠ 0 := hbpos.ne'
  rw [Real.rpow_neg hN0.le]
  field_simp
  ring

private lemma tendsto_rpow_inv_add_integral_div {b : ℝ} (hb : b < 1) :
    Tendsto (fun N : ℕ ↦
      (((N : ℝ) ^ b)⁻¹ + (((N : ℝ) ^ (1 - b) - 1) / (1 - b))) / ((N : ℝ) ^ (1 - b) / (1 - b)))
      atTop (𝓝 1) := by
  have hbpos : 0 < 1 - b := sub_pos.mpr hb
  have h1 : Tendsto (fun N : ℕ ↦ (1 - b) * ((N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul (1 - b)
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - b))) atTop (𝓝 0) :=
    tendsto_nat_rpow_neg_zero hbpos
  have hlim : Tendsto (fun N : ℕ ↦ 1 + (1 - b) * ((N : ℝ))⁻¹ - (N : ℝ) ^ (-(1 - b)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add h1).sub h2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hN0.ne'
  have hNrpow : (N : ℝ) ^ (1 - b) ≠ 0 := (Real.rpow_pos_of_pos hN0 (1 - b)).ne'
  have hNbrpow : (N : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos hN0 b).ne'
  have hbne : 1 - b ≠ 0 := hbpos.ne'
  have hmul : (N : ℝ) * (N : ℝ) ^ (-b) = (N : ℝ) ^ (1 - b) := by
    calc (N : ℝ) * (N : ℝ) ^ (-b)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-b) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (1 + (-b)) := (Real.rpow_add hN0 _ _).symm
      _ = (N : ℝ) ^ (1 - b) := by rw [← sub_eq_add_neg]
  rw [Real.rpow_neg hN0.le, ← Real.rpow_neg hN0.le b]
  field_simp
  linear_combination -(1 - b) * hmul

/-- Exact leading asymptotic $(\sum_{i=1}^N i^{-b}) / (N^{1-b} / (1 - b)) \to 1$ as $N \to \infty$
for every exponent $b < 1$. -/
theorem tendsto_sum_Icc_rpow_inv_div_of_lt_one {b : ℝ} (hb : b < 1) :
    Tendsto
      (fun N : ℕ ↦ (∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ b)⁻¹) / ((N : ℝ) ^ (1 - b) / (1 - b)))
      atTop (𝓝 1) := by
  have hbpos : 0 < 1 - b := sub_pos.mpr hb
  rcases le_total 0 b with hb0 | hb0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_rpow_inv_add_integral_div hb) (tendsto_one_add_integral_div hb) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hden : 0 ≤ (N : ℝ) ^ (1 - b) / (1 - b) :=
        div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hbpos.le
      rw [← integral_rpow_neg_of_lt_one hN hb]
      exact div_le_div_of_nonneg_right (integral_add_rpow_inv_le_sum_Icc_of_nonneg hN hb0) hden
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hden : 0 ≤ (N : ℝ) ^ (1 - b) / (1 - b) :=
        div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hbpos.le
      rw [← integral_rpow_neg_of_lt_one hN hb]
      exact div_le_div_of_nonneg_right
        (sum_Icc_rpow_inv_le_one_add_integral_of_nonneg hN hb0) hden
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_one_add_integral_div hb) (tendsto_rpow_inv_add_integral_div hb) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hden : 0 ≤ (N : ℝ) ^ (1 - b) / (1 - b) :=
        div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hbpos.le
      rw [← integral_rpow_neg_of_lt_one hN hb]
      exact div_le_div_of_nonneg_right
        (one_add_integral_le_sum_Icc_rpow_inv_of_nonpos hN hb0) hden
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hden : 0 ≤ (N : ℝ) ^ (1 - b) / (1 - b) :=
        div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hbpos.le
      rw [← integral_rpow_neg_of_lt_one hN hb]
      exact div_le_div_of_nonneg_right
        (sum_Icc_rpow_inv_le_rpow_inv_add_integral_of_nonpos hN hb0) hden

/-- Exact leading asymptotic `powerLawNorm N b / (N^{1-b} / (1 - b)) → 1` as $N \to \infty$ for
$b < 1$. -/
theorem tendsto_powerLawNorm_div_of_lt_one {b : ℝ} (hb : b < 1) :
    Tendsto (fun N : ℕ ↦ powerLawNorm N b / ((N : ℝ) ^ (1 - b) / (1 - b))) atTop (𝓝 1) := by
  simp_rw [powerLawNorm_def]
  exact tendsto_sum_Icc_rpow_inv_div_of_lt_one hb

private lemma sum_Icc_one_eq_sum_range_succ (N : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 N, f i) = ∑ n ∈ Finset.range N, f (n + 1) := by
  refine (Finset.sum_nbij (fun n ↦ n + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro n hn
    have hn' := Finset.mem_range.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m _ n _ hmn; dsimp only at hmn; omega
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩

private lemma summable_succ_rpow_inv {b : ℝ} (hb : 1 < b) :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ b)⁻¹) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hb)

private lemma one_le_tsum_succ_rpow_inv {b : ℝ} (hb : 1 < b) :
    1 ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ b)⁻¹ := by
  have hle := (summable_succ_rpow_inv hb).le_tsum 0 fun k _ ↦
    inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) b)
  simpa using hle

/-- Convergence of $\sum_{i=1}^N i^{-b}$ to $\sum_{n=0}^\infty (n + 1)^{-b}$ for $b > 1$. -/
theorem tendsto_sum_Icc_rpow_inv_of_one_lt {b : ℝ} (hb : 1 < b) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ b)⁻¹) atTop
      (𝓝 (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ b)⁻¹)) := by
  simp_rw [sum_Icc_one_eq_sum_range_succ]
  exact (summable_succ_rpow_inv hb).hasSum.tendsto_sum_nat

/-! ### Asymptotic Rates and Sharp Limits of `powerLawHHI` -/

/-- Exact $O(N^{-1})$ scaling limit $N \cdot \mathrm{HHI}_N(a) \to (1 - a)^2 / (1 - 2a)$ as
$N \to \infty$ when $a < 1/2$. -/
theorem tendsto_mul_powerLawHHI_of_lt_half {a : ℝ} (ha : a < 1 / 2) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * powerLawHHI N a) atTop
      (𝓝 ((1 - a) ^ 2 / (1 - 2 * a))) := by
  have ha1 : a < 1 := by linarith
  have ha2 : 2 * a < 1 := by linarith
  have hnum := tendsto_sum_Icc_rpow_inv_div_of_lt_one ha2
  have hden := (tendsto_powerLawNorm_div_of_lt_one ha1).pow 2
  have hcomb : Tendsto (fun N : ℕ ↦
      ((∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (2 * a))⁻¹) / ((N : ℝ) ^ (1 - 2 * a) / (1 - 2 * a))) /
        (powerLawNorm N a / ((N : ℝ) ^ (1 - a) / (1 - a))) ^ 2 *
        ((1 - a) ^ 2 / (1 - 2 * a))) atTop (𝓝 ((1 - a) ^ 2 / (1 - 2 * a))) := by
    have hdiv := hnum.div hden (by norm_num)
    simpa using hdiv.mul_const ((1 - a) ^ 2 / (1 - 2 * a))
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hN0.ne'
  have h1a : 1 - a ≠ 0 := by linarith
  have h2a : 1 - 2 * a ≠ 0 := by linarith
  have hr1 : (N : ℝ) ^ (1 - a) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  have hr2 : (N : ℝ) ^ (1 - 2 * a) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  have hnorm : powerLawNorm N a ≠ 0 := (powerLawNorm_pos hN a).ne'
  have hpow_eq : ((N : ℝ) ^ (1 - a)) ^ 2 = (N : ℝ) * (N : ℝ) ^ (1 - 2 * a) := by
    calc ((N : ℝ) ^ (1 - a)) ^ 2
        = (N : ℝ) ^ ((1 - a) * 2) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - a)) 2, ← Real.rpow_mul hN0.le]; norm_num
      _ = (N : ℝ) ^ (1 + (1 - 2 * a)) := by congr 1; ring
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - 2 * a) := Real.rpow_add hN0 _ _
      _ = (N : ℝ) * (N : ℝ) ^ (1 - 2 * a) := by rw [Real.rpow_one]
  rw [powerLawHHI_def]
  field_simp
  rw [hpow_eq]
  ring

/-- Granularity decay bound $\mathrm{HHI}_N(a) = O(N^{-1})$ as $N \to \infty$ when $a < 1/2$. -/
theorem isBigO_powerLawHHI_of_lt_half {a : ℝ} (ha : a < 1 / 2) :
    (fun N : ℕ ↦ powerLawHHI N a) =O[atTop] fun N : ℕ ↦ ((N : ℝ))⁻¹ := by
  have hbdd := (tendsto_mul_powerLawHHI_of_lt_half ha).isBigO_one ℝ
  have hmul := (isBigO_refl (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop).mul hbdd
  refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp

/-- Exact $O(N^{-2(1-a)})$ scaling limit
$N^{2(1-a)} \mathrm{HHI}_N(a) \to (1 - a)^2 \sum_{n=0}^\infty (n + 1)^{-2a}$ when
$1/2 < a < 1$. -/
theorem tendsto_rpow_mul_powerLawHHI_of_half_lt_of_lt_one {a : ℝ} (ha₁ : 1 / 2 < a)
    (ha₂ : a < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (2 * (1 - a)) * powerLawHHI N a) atTop
      (𝓝 ((1 - a) ^ 2 * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 * a))⁻¹)) := by
  have h2a : 1 < 2 * a := by linarith
  have hnum := tendsto_sum_Icc_rpow_inv_of_one_lt h2a
  have hden := (tendsto_powerLawNorm_div_of_lt_one ha₂).pow 2
  have hcomb : Tendsto (fun N : ℕ ↦
      ((1 - a) ^ 2 * ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (2 * a))⁻¹) /
        (powerLawNorm N a / ((N : ℝ) ^ (1 - a) / (1 - a))) ^ 2) atTop
      (𝓝 ((1 - a) ^ 2 * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 * a))⁻¹)) := by
    have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := (1 - a) ^ 2) |>.mul hnum)
      hden (by norm_num)
    simpa only [one_pow, div_one, Pi.div_def] using hdiv
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1a : 1 - a ≠ 0 := by linarith
  have hr1 : (N : ℝ) ^ (1 - a) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  have hnorm : powerLawNorm N a ≠ 0 := (powerLawNorm_pos hN a).ne'
  have hpow_eq : ((N : ℝ) ^ (1 - a)) ^ 2 = (N : ℝ) ^ (2 * (1 - a)) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - a)) 2, ← Real.rpow_mul hN0.le]
    congr 1; norm_num; ring
  rw [← hpow_eq, powerLawHHI_def]
  field_simp

/-- Granularity decay bound $\mathrm{HHI}_N(a) = O(N^{-2(1-a)})$ as $N \to \infty$ when
$1/2 < a < 1$. -/
theorem isBigO_powerLawHHI_of_half_lt_of_lt_one {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 1) :
    (fun N : ℕ ↦ powerLawHHI N a) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-(2 * (1 - a))) := by
  have hbdd := (tendsto_rpow_mul_powerLawHHI_of_half_lt_of_lt_one ha₁ ha₂).isBigO_one ℝ
  have hmul := (isBigO_refl (fun N : ℕ ↦ (N : ℝ) ^ (-(2 * (1 - a)))) atTop).mul hbdd
  refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.rpow_neg hN0.le, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hN0 _).ne']

private lemma powerLawHHI_nonneg (N : ℕ) (a : ℝ) : 0 ≤ powerLawHHI N a := by
  rw [← herfindahlIndex_powerLawExposure]
  exact herfindahlIndex_nonneg _

private lemma tendsto_powerLawNorm_atTop_of_le_one {a : ℝ} (ha : a ≤ 1) :
    Tendsto (fun N : ℕ ↦ powerLawNorm N a) atTop atTop := by
  have hharm : Tendsto (fun N : ℕ ↦ powerLawNorm N 1) atTop atTop := by
    have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
    refine h.congr fun N ↦ ?_
    rw [powerLawNorm_def, sum_Icc_one_eq_sum_range_succ]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [one_div]
  refine tendsto_atTop_mono (fun N ↦ ?_) hharm
  simp only [powerLawNorm_def]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hi).1
  have hi0 : 0 < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi1
  exact inv_anti₀ (Real.rpow_pos_of_pos hi0 a) (Real.rpow_le_rpow_of_exponent_le hi1 ha)

/-- For every power-law exponent $a \le 1$ (including $a = 1/2$ and $a = 1$), the concentration
index `powerLawHHI N a` converges to $0$ as $N \to \infty$. -/
theorem tendsto_powerLawHHI_zero_of_le_one {a : ℝ} (ha : a ≤ 1) :
    Tendsto (fun N : ℕ ↦ powerLawHHI N a) atTop (𝓝 0) := by
  rcases lt_trichotomy a (1 / 2) with hlt | rfl | hgt
  · have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hprod := hinv.mul (tendsto_mul_powerLawHHI_of_lt_half hlt)
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    field_simp
  · have hnum_asy : Tendsto (fun N : ℕ ↦ powerLawNorm N (3 / 4) / (4 * (N : ℝ) ^ (1 / 4 : ℝ)))
        atTop (𝓝 1) := by
      have h := tendsto_powerLawNorm_div_of_lt_one (by norm_num : (3 / 4 : ℝ) < 1)
      refine h.congr fun N ↦ ?_
      congr 1; norm_num; ring
    have hden_asy : Tendsto
        (fun N : ℕ ↦ (powerLawNorm N (1 / 2) / (2 * (N : ℝ) ^ (1 / 2 : ℝ))) ^ 2)
        atTop (𝓝 (1 ^ 2)) := by
      refine (Filter.Tendsto.congr (fun N ↦ ?_)
        (tendsto_powerLawNorm_div_of_lt_one (by norm_num : (1 / 2 : ℝ) < 1))).pow 2
      congr 1; norm_num; ring
    have hdecay : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_nat_rpow_neg_zero (by norm_num : (0 : ℝ) < 3 / 4)
    have hupper : Tendsto (fun N : ℕ ↦
        (powerLawNorm N (3 / 4) / (4 * (N : ℝ) ^ (1 / 4 : ℝ))) /
          (powerLawNorm N (1 / 2) / (2 * (N : ℝ) ^ (1 / 2 : ℝ))) ^ 2 *
          (N : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using (hnum_asy.div hden_asy (by norm_num)).mul hdecay
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun N ↦ powerLawHHI_nonneg N (1 / 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum_le : (∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (2 * (1 / 2 : ℝ)))⁻¹) ≤
        powerLawNorm N (3 / 4) := by
      rw [powerLawNorm_def]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hi).1
      have hi0 : 0 < (i : ℝ) := lt_of_lt_of_le zero_lt_one hi1
      exact inv_anti₀ (Real.rpow_pos_of_pos hi0 _)
        (Real.rpow_le_rpow_of_exponent_le hi1 (by norm_num))
    have hnorm : powerLawNorm N (1 / 2) ≠ 0 := (powerLawNorm_pos hN (1 / 2)).ne'
    have hr14 : (N : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
    have hr12 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
    have hr34 : (N : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
    have hpow_id : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 =
        (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN0.le,
        ← Real.rpow_add hN0]
      congr 1; norm_num
    have hgle : powerLawHHI N (1 / 2) ≤
        powerLawNorm N (3 / 4) / (powerLawNorm N (1 / 2)) ^ 2 := by
      rw [powerLawHHI_def]
      exact div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    have hge_eq : powerLawNorm N (3 / 4) / (powerLawNorm N (1 / 2)) ^ 2 =
        (powerLawNorm N (3 / 4) / (4 * (N : ℝ) ^ (1 / 4 : ℝ))) /
          (powerLawNorm N (1 / 2) / (2 * (N : ℝ) ^ (1 / 2 : ℝ))) ^ 2 *
          (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg hN0.le]
      field_simp
      linear_combination -4 * powerLawNorm N (3 / 4) * hpow_id
    exact hge_eq ▸ hgle
  · have h2a : 1 < 2 * a := by linarith
    have hnum := tendsto_sum_Icc_rpow_inv_of_one_lt h2a
    have hden_inv : Tendsto (fun N : ℕ ↦ ((powerLawNorm N a) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (tendsto_powerLawNorm_atTop_of_le_one ha))
    have hprod := hnum.mul hden_inv
    rw [mul_zero] at hprod
    refine hprod.congr fun N ↦ ?_
    rw [powerLawHHI_def, div_eq_mul_inv]

/-- For every power-law exponent $a > 1$, `powerLawHHI N a` converges as $N \to \infty$ to the
strictly positive ratio
$(\sum_{n=0}^\infty (n + 1)^{-2a}) / (\sum_{n=0}^\infty (n + 1)^{-a})^2$. -/
theorem tendsto_powerLawHHI_of_one_lt {a : ℝ} (ha : 1 < a) :
    Tendsto (fun N : ℕ ↦ powerLawHHI N a) atTop
      (𝓝 ((∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 * a))⁻¹) /
        (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ a)⁻¹) ^ 2)) := by
  have h2a : 1 < 2 * a := by linarith
  have hnum := tendsto_sum_Icc_rpow_inv_of_one_lt h2a
  have hden : Tendsto (fun N : ℕ ↦ (powerLawNorm N a) ^ 2) atTop
      (𝓝 ((∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ a)⁻¹) ^ 2)) := by
    simp_rw [powerLawNorm_def]
    exact (tendsto_sum_Icc_rpow_inv_of_one_lt ha).pow 2
  have hden_pos : 0 < (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ a)⁻¹) ^ 2 :=
    sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_tsum_succ_rpow_inv ha))
  simp_rw [powerLawHHI_def]
  exact hnum.div hden hden_pos.ne'

/-- Positivity of the asymptotic concentration limit $\zeta(2a) / \zeta(a)^2$ when $a > 1$. -/
theorem powerLawHHI_limit_pos_of_one_lt {a : ℝ} (ha : 1 < a) :
    0 < (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 * a))⁻¹) /
      (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ a)⁻¹) ^ 2 := by
  have h2a : 1 < 2 * a := by linarith
  exact div_pos (lt_of_lt_of_le zero_lt_one (one_le_tsum_succ_rpow_inv h2a))
    (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_tsum_succ_rpow_inv ha)))

/-- Bounded concentration $\mathrm{HHI}_N(a) = O(1)$ as $N \to \infty$ when $a > 1$. -/
theorem isBigO_powerLawHHI_one_of_one_lt {a : ℝ} (ha : 1 < a) :
    (fun N : ℕ ↦ powerLawHHI N a) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
  (tendsto_powerLawHHI_of_one_lt ha).isBigO_one ℝ

/-! ### Explicit Counterexample at $a = 2$ via Zeta Values -/

private lemma tsum_succ_rpow_two_inv :
    (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) = Real.pi ^ 2 / 6 := by
  have hzeta := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
    (by simpa using hasSum_zeta_two)
  have heq : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) =
      fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    ext n
    rw [Real.rpow_two, one_div]
  rw [heq, hzeta.tsum_eq]
  simp

private lemma tsum_succ_rpow_four_inv :
    (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 * (2 : ℝ)))⁻¹) = Real.pi ^ 4 / 90 := by
  have hzeta := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) 1).mpr
    (by simpa using hasSum_zeta_four)
  have heq : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 * (2 : ℝ)))⁻¹) =
      fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 := by
    ext n
    norm_num [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  rw [heq, hzeta.tsum_eq]
  simp

/-- At $a = 2$, the power-law Herfindahl–Hirschman index `powerLawHHI N 2` converges to
$\zeta(4) / \zeta(2)^2 = 2 / 5$. -/
theorem tendsto_powerLawHHI_two :
    Tendsto (fun N : ℕ ↦ powerLawHHI N 2) atTop (𝓝 (2 / 5 : ℝ)) := by
  have h := tendsto_powerLawHHI_of_one_lt (by norm_num : (1 : ℝ) < 2)
  rw [tsum_succ_rpow_four_inv, tsum_succ_rpow_two_inv] at h
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hval : (Real.pi ^ 4 / 90) / (Real.pi ^ 2 / 6) ^ 2 = (2 / 5 : ℝ) := by
    field_simp
    ring
  rwa [hval] at h

/-- Explicit counterexample at $a = 2 > 1$: `powerLawHHI N 2` converges to $2 / 5$, which differs
from the heuristic integral ratio $(2 - 1)^2 / (2 \cdot 2 - 1) = 1 / 3$. -/
theorem powerLawHHI_two_limit_counterexample :
    (1 : ℝ) < 2 ∧
      Tendsto (fun N : ℕ ↦ powerLawHHI N 2) atTop (𝓝 (2 / 5 : ℝ)) ∧
      (2 / 5 : ℝ) ≠ ((2 : ℝ) - 1) ^ 2 / (2 * (2 : ℝ) - 1) ∧
      ¬ Tendsto (fun N : ℕ ↦ powerLawHHI N 2) atTop
          (𝓝 (((2 : ℝ) - 1) ^ 2 / (2 * (2 : ℝ) - 1))) := by
  refine ⟨by norm_num, tendsto_powerLawHHI_two, by norm_num, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique tendsto_powerLawHHI_two hbad
  norm_num at heq

end Papers.arxiv_2506_12510
