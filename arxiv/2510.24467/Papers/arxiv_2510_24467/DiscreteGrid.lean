module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "The
   Omniscient, yet Lazy, Investor", arXiv:2510.24467 (v1), https://arxiv.org/abs/2510.24467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Interval

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Trading Grid, Profit Identity, and Deterministic Fractal Derivation

This module formalizes Sections 3 and 4 of Stanisław M. S. Halkiewicz,
*The Omniscient, yet Lazy, Investor* (`arXiv:2510.24467v1`), establishing:

1. **Discrete trading grid and compact profit identity**:
   dyadic partitioning of `[0, T]` into `n = 2 ^ m` subintervals of step `Δ = T / 2 ^ m`,
   price increments `Δ c_i = c_{i+1} - c_i`, cumulative laziness cost `L = ∑_{i<n} l_i`,
   mean exploitable return `r̄ = (1 / n) ∑_{i<n} |Δ c_i|`, and the compact identity
   `R = n * (r̄ - s̄) - L`.
2. **Geometric scaling postulate and feasibility region**:
   the Pythagorean scaling relation `(T / 2 ^ m) ^ 2 = h̄_m ^ 2 + W ^ (2 * m) * c_0 ^ 2`,
   its radical solution `Φ(m; T, W, c_0) = √(T ^ 2 / 4 ^ m - W ^ (2 * m) * c_0 ^ 2)`,
   the strict feasibility equivalence `W ^ m * c_0 < T / 2 ^ m ↔ (2 * W) ^ m < T / c_0`,
   and the finite initial segment structure `ℳ = {0, ..., m_max}` when `c_0 < T` and `1 / 2 < W`.
3. **Closed-form profit and deterministic comparative statics**:
   the closed-form dyadic profit `R_m = 2 ^ m * (Φ(m; T, W, c_0) - s̄) - L_m`, strict
   monotonicity in `s̄`, `L_m`, `c_0`, and `W`, exact partial derivatives on the feasible locus,
   and an intended-domain non-vacuity instantiation.

## Main declarations

* `Papers.arxiv_2510_24467.gridStep`, `Papers.arxiv_2510_24467.gridTime`,
  `Papers.arxiv_2510_24467.priceIncrement`, `Papers.arxiv_2510_24467.totalLazinessCost`,
  `Papers.arxiv_2510_24467.meanExploitableReturn`, `Papers.arxiv_2510_24467.realizedProfit`,
  `Papers.arxiv_2510_24467.realizedProfit_eq_compact`, `Papers.arxiv_2510_24467.dyadicProfit`.
* `Papers.arxiv_2510_24467.IsGeometricScaling`, `Papers.arxiv_2510_24467.isFeasibleLevel`,
  `Papers.arxiv_2510_24467.isGeometricScaling_iff_sqrt`,
  `Papers.arxiv_2510_24467.isFeasibleLevel_iff_radicand_pos`,
  `Papers.arxiv_2510_24467.isFeasibleLevel_iff_pow_lt`,
  `Papers.arxiv_2510_24467.feasibleFinset`, `Papers.arxiv_2510_24467.maxFeasibleLevel`,
  `Papers.arxiv_2510_24467.feasibleFinset_eq_Iic_maxFeasibleLevel`.
* `Papers.arxiv_2510_24467.detPhi`, `Papers.arxiv_2510_24467.detProfit`,
  `Papers.arxiv_2510_24467.detProfit_eq_closed_of_isGeometricScaling`,
  `Papers.arxiv_2510_24467.strictAnti_detProfit_sBar`,
  `Papers.arxiv_2510_24467.strictAnti_detProfit_L`,
  `Papers.arxiv_2510_24467.strictAntiOn_detProfit_c0`,
  `Papers.arxiv_2510_24467.strictAntiOn_detProfit_W`,
  `Papers.arxiv_2510_24467.hasDerivAt_detProfit_sBar`,
  `Papers.arxiv_2510_24467.hasDerivAt_detProfit_c0`,
  `Papers.arxiv_2510_24467.hasDerivAt_detProfit_W`.

## Source correspondence

* `for_arxiv.tex` (Section 3 `\label{sec:model}` and Section 4 `\label{sec:deterministic}`):
  * `\label{eq:increment}`, `\label{eq:laziness}`, `\label{eq:Rsum}`, `\label{eq:Rcompact}`,
    `\label{eq:optproblem}`: `priceIncrement`, `totalLazinessCost`, `meanExploitableReturn`,
    `realizedProfit`, `realizedProfit_eq_compact`, `dyadicProfit`.
  * Assumption 1 (`\label{ass:scaling}`), `\label{eq:pyth}`, `\label{eq:hbar}`:
    `IsGeometricScaling`, `isGeometricScaling_iff_sqrt`.
  * Proposition 4.1 (`\label{prop:R-closed}`), `\label{eq:R-closed}`:
    `detProfit_eq_closed_of_isGeometricScaling`.
  * Feasibility remark (`\label{rem:feasible}`): `isFeasibleLevel`,
    `isFeasibleLevel_iff_radicand_pos`, `isFeasibleLevel_iff_pow_lt`, `feasibleFinset`,
    `maxFeasibleLevel`, `feasibleFinset_eq_Iic_maxFeasibleLevel`.
  * Section 4.3 and Section 5.4 comparative statics: `strictAnti_detProfit_sBar`,
    `strictAnti_detProfit_L`, `strictAntiOn_detProfit_c0`, `strictAntiOn_detProfit_W`,
    `hasDerivAt_detProfit_sBar`, `hasDerivAt_detProfit_c0`, `hasDerivAt_detProfit_W`
    (note that `hasDerivAt_detProfit_W` includes the chain-rule factor `m` in
    `∂ R_m / ∂ W = 2 ^ m * (- m * W ^ (2 * m - 1) * c_0 ^ 2 / Φ_m)` omitted at line 710 of
    `for_arxiv.tex`; see `README.md#formalization-notes`).
-/

@[expose] public section

open Finset Real

namespace Papers.arxiv_2510_24467

/-! ### 1. Discrete Trading Grid and Compact Profit Identity -/

section DiscreteGrid

/-- Step size `Δ = T / 2 ^ m` of a uniform dyadic partition of `[0, T]` at resolution `m`. -/
noncomputable def gridStep (T : ℝ) (m : ℕ) : ℝ :=
  T / (2 : ℝ) ^ m

/-- Definitional expansion of `gridStep`. -/
theorem gridStep_def (T : ℝ) (m : ℕ) : gridStep T m = T / (2 : ℝ) ^ m :=
  rfl

/-- At level `0`, `gridStep T 0 = T`. -/
@[simp]
theorem gridStep_zero (T : ℝ) : gridStep T 0 = T := by
  simp [gridStep]

/-- For `0 < T`, the dyadic step size `gridStep T m` is strictly positive. -/
theorem gridStep_pos {T : ℝ} (hT : 0 < T) (m : ℕ) : 0 < gridStep T m :=
  div_pos hT (by positivity)

/-- Grid observation time `t_i = i * (T / 2 ^ m)` for index `i : ℕ` at resolution `m`. -/
noncomputable def gridTime (T : ℝ) (m i : ℕ) : ℝ :=
  (i : ℝ) * gridStep T m

/-- Definitional expansion of `gridTime`. -/
theorem gridTime_def (T : ℝ) (m i : ℕ) : gridTime T m i = (i : ℝ) * gridStep T m :=
  rfl

/-- Successive observation times differ by `gridStep T m`. -/
@[simp]
theorem gridTime_succ_sub (T : ℝ) (m i : ℕ) :
    gridTime T m (i + 1) - gridTime T m i = gridStep T m := by
  simp only [gridTime, Nat.cast_add, Nat.cast_one]
  ring

/-- At index `0`, `gridTime T m 0 = 0`. -/
@[simp]
theorem gridTime_zero (T : ℝ) (m : ℕ) : gridTime T m 0 = 0 := by
  simp [gridTime]

/-- At index `2 ^ m`, `gridTime T m (2 ^ m) = T`. -/
@[simp]
theorem gridTime_two_pow {T : ℝ} (m : ℕ) : gridTime T m (2 ^ m) = T := by
  simp only [gridTime, gridStep, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- Price increment `Δ c_i = c_{i + 1} - c_i` over the `i`-th trading interval. -/
def priceIncrement (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  c (i + 1) - c i

/-- Definitional expansion of `priceIncrement`. -/
theorem priceIncrement_def (c : ℕ → ℝ) (i : ℕ) : priceIncrement c i = c (i + 1) - c i :=
  rfl

/-- Total laziness cost `L = ∑_{i < n} l_i` accumulated over `n` trading periods. -/
def totalLazinessCost (n : ℕ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, l i

/-- Definitional expansion of `totalLazinessCost`. -/
theorem totalLazinessCost_def (n : ℕ) (l : ℕ → ℝ) :
    totalLazinessCost n l = ∑ i ∈ Finset.range n, l i :=
  rfl

/-- Mean exploitable return per trade `r̄ = (1 / n) ∑_{i < n} |Δ c_i|` over `n` periods. -/
noncomputable def meanExploitableReturn (n : ℕ) (Δc : ℕ → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, |Δc i|

/-- Definitional expansion of `meanExploitableReturn`. -/
theorem meanExploitableReturn_def (n : ℕ) (Δc : ℕ → ℝ) :
    meanExploitableReturn n Δc = (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, |Δc i| :=
  rfl

/-- Realized profit `R = ∑_{i < n} (|Δ c_i| - s̄ - l_i)` over `n` trading periods. -/
def realizedProfit (n : ℕ) (Δc : ℕ → ℝ) (sBar : ℝ) (l : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (|Δc i| - sBar - l i)

/-- Definitional expansion of `realizedProfit`. -/
theorem realizedProfit_def (n : ℕ) (Δc : ℕ → ℝ) (sBar : ℝ) (l : ℕ → ℝ) :
    realizedProfit n Δc sBar l = ∑ i ∈ Finset.range n, (|Δc i| - sBar - l i) :=
  rfl

/-- **Compact profit identity**: for any positive number of periods `0 < n`,
`R = n * (r̄ - s̄) - L`. -/
theorem realizedProfit_eq_compact {n : ℕ} (hn : 0 < n) (Δc : ℕ → ℝ) (sBar : ℝ) (l : ℕ → ℝ) :
    realizedProfit n Δc sBar l =
      (n : ℝ) * (meanExploitableReturn n Δc - sBar) - totalLazinessCost n l := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [realizedProfit, meanExploitableReturn, totalLazinessCost,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn_ne]

/-- Dyadic total profit `R_m = 2 ^ m * (r̄_m - s̄) - L_m` at resolution `m : ℕ`. -/
def dyadicProfit (m : ℕ) (rBar : ℕ → ℝ) (sBar : ℝ) (L : ℕ → ℝ) : ℝ :=
  (2 : ℝ) ^ m * (rBar m - sBar) - L m

/-- Definitional expansion of `dyadicProfit`. -/
theorem dyadicProfit_def (m : ℕ) (rBar : ℕ → ℝ) (sBar : ℝ) (L : ℕ → ℝ) :
    dyadicProfit m rBar sBar L = (2 : ℝ) ^ m * (rBar m - sBar) - L m :=
  rfl

end DiscreteGrid

/-! ### 2. Geometric Scaling Postulate and Feasibility Region -/

section GeometricScaling

/-- **Geometric scaling postulate**: across every dyadic resolution `m : ℕ`, the chord length
`T / 2 ^ m`, the mean exploitable move `hBar m`, and the microstructure scale `W ^ m * c0`
satisfy the Pythagorean identity `(T / 2 ^ m) ^ 2 = (hBar m) ^ 2 + W ^ (2 * m) * c0 ^ 2`. -/
def IsGeometricScaling (T W c0 : ℝ) (hBar : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, (T / (2 : ℝ) ^ m) ^ 2 = hBar m ^ 2 + W ^ (2 * m) * c0 ^ 2

/-- Definitional unfolding of `IsGeometricScaling`. -/
theorem isGeometricScaling_def (T W c0 : ℝ) (hBar : ℕ → ℝ) :
    IsGeometricScaling T W c0 hBar ↔
      ∀ m : ℕ, (T / (2 : ℝ) ^ m) ^ 2 = hBar m ^ 2 + W ^ (2 * m) * c0 ^ 2 :=
  Iff.rfl

/-- Apply `IsGeometricScaling` at dyadic level `m`. -/
theorem IsGeometricScaling.apply {T W c0 : ℝ} {hBar : ℕ → ℝ}
    (hscale : IsGeometricScaling T W c0 hBar) (m : ℕ) :
    (T / (2 : ℝ) ^ m) ^ 2 = hBar m ^ 2 + W ^ (2 * m) * c0 ^ 2 :=
  hscale m

/-- Strict feasibility condition at dyadic resolution `m`: the chord `T / 2 ^ m` strictly exceeds
the microstructure scale `W ^ m * c0`. -/
def isFeasibleLevel (T W c0 : ℝ) (m : ℕ) : Prop :=
  W ^ m * c0 < T / (2 : ℝ) ^ m

/-- Definitional unfolding of `isFeasibleLevel`. -/
theorem isFeasibleLevel_def (T W c0 : ℝ) (m : ℕ) :
    isFeasibleLevel T W c0 m ↔ W ^ m * c0 < T / (2 : ℝ) ^ m :=
  Iff.rfl

/-- Radical expression `Φ(m; T, W, c_0) = √(T ^ 2 / 4 ^ m - W ^ (2 * m) * c_0 ^ 2)` for the
exploitable deterministic move at resolution `m`. -/
noncomputable def detPhi (T W c0 : ℝ) (m : ℕ) : ℝ :=
  √(T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2)

/-- Definitional expansion of `detPhi`. -/
theorem detPhi_def (T W c0 : ℝ) (m : ℕ) :
    detPhi T W c0 m = √(T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2) :=
  rfl

private lemma chord_sq_sub_micro_sq (T W c0 : ℝ) (m : ℕ) :
    (T / (2 : ℝ) ^ m) ^ 2 - (W ^ m * c0) ^ 2 = T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 := by
  have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hW : W ^ (2 * m) = (W ^ m) ^ 2 := by
    rw [mul_comm 2 m, pow_mul]
  rw [div_pow, h4, hW]
  ring

/-- Equivalence between strict feasibility `W ^ m * c0 < T / 2 ^ m` and positivity of the
radicand `T ^ 2 / 4 ^ m - W ^ (2 * m) * c0 ^ 2` for positive parameters `T, W, c0 > 0`. -/
theorem isFeasibleLevel_iff_radicand_pos {T W c0 : ℝ} (_hT : 0 < T) (_hW : 0 < W)
    (_hc0 : 0 < c0) (m : ℕ) :
    isFeasibleLevel T W c0 m ↔ 0 < T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 := by
  rw [isFeasibleLevel_def, ← chord_sq_sub_micro_sq, sub_pos]
  have hlhs : 0 ≤ W ^ m * c0 := by positivity
  have hrhs : 0 ≤ T / (2 : ℝ) ^ m := by positivity
  exact ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg hlhs, abs_of_nonneg hrhs]),
    fun h ↦ by
      have habs := sq_lt_sq.mp h
      rwa [abs_of_nonneg hlhs, abs_of_nonneg hrhs] at habs⟩

/-- On the feasible locus, `detPhi T W c0 m` is strictly positive. -/
theorem detPhi_pos_of_isFeasibleLevel {T W c0 : ℝ} (hT : 0 < T) (hW : 0 < W)
    (hc0 : 0 < c0) {m : ℕ} (hm : isFeasibleLevel T W c0 m) :
    0 < detPhi T W c0 m :=
  Real.sqrt_pos.mpr ((isFeasibleLevel_iff_radicand_pos hT hW hc0 m).mp hm)

/-- Algebraic reformulation of strict feasibility: for `c0 > 0`, `W ^ m * c0 < T / 2 ^ m` holds
if and only if `(2 * W) ^ m < T / c0`. -/
theorem isFeasibleLevel_iff_pow_lt {T W c0 : ℝ} (hc0 : 0 < c0) (m : ℕ) :
    isFeasibleLevel T W c0 m ↔ (2 * W) ^ m < T / c0 := by
  rw [isFeasibleLevel_def, lt_div_iff₀ hc0, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
    mul_pow]
  constructor <;> intro h <;> linarith

/-- Equivalence between the Pythagorean scaling identity for `hBar m ≥ 0` and the radical formula
`hBar m = detPhi T W c0 m` with non-negative radicand. -/
theorem isGeometricScaling_iff_sqrt {T W c0 : ℝ} (_hT : 0 < T) (_hW : 0 < W) (_hc0 : 0 < c0)
    {hBar : ℕ → ℝ} (hh : ∀ m, 0 ≤ hBar m) :
    IsGeometricScaling T W c0 hBar ↔
      ∀ m : ℕ, hBar m = detPhi T W c0 m ∧ W ^ m * c0 ≤ T / (2 : ℝ) ^ m := by
  constructor
  · intro hscale m
    have hpyth := hscale m
    have hWsq : (W ^ m * c0) ^ 2 = W ^ (2 * m) * c0 ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm m 2]
    have hrad : T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 = hBar m ^ 2 := by
      rw [← chord_sq_sub_micro_sq, hWsq]
      linarith
    have hnonneg : 0 ≤ T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 := by
      rw [hrad]
      exact sq_nonneg (hBar m)
    refine ⟨?_, ?_⟩
    · rw [detPhi, hrad, Real.sqrt_sq (hh m)]
    · rw [← chord_sq_sub_micro_sq, sub_nonneg] at hnonneg
      have h1 : 0 ≤ W ^ m * c0 := by positivity
      have h2 : 0 ≤ T / (2 : ℝ) ^ m := by positivity
      have habs := sq_le_sq.mp hnonneg
      rwa [abs_of_nonneg h1, abs_of_nonneg h2] at habs
  · intro hsqrt m
    rcases hsqrt m with ⟨heq, hle⟩
    have hnonneg : 0 ≤ T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 := by
      rw [← chord_sq_sub_micro_sq, sub_nonneg]
      have h1 : 0 ≤ W ^ m * c0 := by positivity
      have h2 : 0 ≤ T / (2 : ℝ) ^ m := by positivity
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg h1, abs_of_nonneg h2])
    rw [heq, detPhi, Real.sq_sqrt hnonneg, ← chord_sq_sub_micro_sq]
    ring

/-- Downward closure of the feasible set when `1 / 2 ≤ W`. -/
theorem isFeasibleLevel_of_le {T W c0 : ℝ} (hW : 1 / 2 ≤ W) (hc0 : 0 < c0) {k m : ℕ}
    (hkm : k ≤ m) (hm : isFeasibleLevel T W c0 m) :
    isFeasibleLevel T W c0 k := by
  rw [isFeasibleLevel_iff_pow_lt hc0] at hm ⊢
  have hbase : 1 ≤ 2 * W := by linarith
  exact lt_of_le_of_lt (pow_le_pow_right₀ hbase hkm) hm

/-- Upper bound `N : ℕ` beyond which all dyadic levels fail strict feasibility when `1 / 2 < W`. -/
noncomputable def maxFeasibleBound (T W c0 : ℝ) (hW : 1 / 2 < W) : ℕ := by
  classical
  exact Nat.find (pow_unbounded_of_one_lt (T / c0) (by linarith : 1 < 2 * W))

/-- Any level `m ≥ maxFeasibleBound T W c0 hW` is not strictly feasible. -/
theorem not_isFeasibleLevel_of_maxFeasibleBound_le {T W c0 : ℝ} (hW : 1 / 2 < W)
    (hc0 : 0 < c0) {m : ℕ} (hm : maxFeasibleBound T W c0 hW ≤ m) :
    ¬ isFeasibleLevel T W c0 m := by
  classical
  rw [isFeasibleLevel_iff_pow_lt hc0, not_lt]
  have hN : T / c0 < (2 * W) ^ maxFeasibleBound T W c0 hW :=
    Nat.find_spec (pow_unbounded_of_one_lt (T / c0) (by linarith : 1 < 2 * W))
  have hbase : 1 ≤ 2 * W := by linarith
  exact hN.le.trans (pow_le_pow_right₀ hbase hm)

/-- The finite feasible index set `ℳ = {m ∈ ℕ : W ^ m * c0 < T / 2 ^ m}` when `1 / 2 < W`. -/
noncomputable def feasibleFinset (T W c0 : ℝ) (hW : 1 / 2 < W) : Finset ℕ := by
  classical
  exact (Finset.range (maxFeasibleBound T W c0 hW)).filter (isFeasibleLevel T W c0)

/-- Membership in `feasibleFinset` characterizes strict feasibility `isFeasibleLevel`. -/
@[simp]
theorem mem_feasibleFinset_iff {T W c0 : ℝ} (hW : 1 / 2 < W) (hc0 : 0 < c0) (m : ℕ) :
    m ∈ feasibleFinset T W c0 hW ↔ isFeasibleLevel T W c0 m := by
  classical
  simp only [feasibleFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hm
  by_contra hnot
  exact not_isFeasibleLevel_of_maxFeasibleBound_le hW hc0 (not_lt.mp hnot) hm

/-- When `c0 < T`, level `0` belongs to `feasibleFinset`. -/
theorem zero_mem_feasibleFinset {T W c0 : ℝ} (hW : 1 / 2 < W) (hc0 : 0 < c0)
    (hc0T : c0 < T) :
    0 ∈ feasibleFinset T W c0 hW := by
  rw [mem_feasibleFinset_iff hW hc0, isFeasibleLevel_def]
  simpa using hc0T

/-- When `c0 < T` and `1 / 2 < W`, `feasibleFinset` is nonempty. -/
theorem feasibleFinset_nonempty {T W c0 : ℝ} (hW : 1 / 2 < W) (hc0 : 0 < c0)
    (hc0T : c0 < T) :
    (feasibleFinset T W c0 hW).Nonempty :=
  ⟨0, zero_mem_feasibleFinset hW hc0 hc0T⟩

/-- Largest feasible dyadic level `m_max` when `c0 < T` and `1 / 2 < W`. -/
noncomputable def maxFeasibleLevel (T W c0 : ℝ) (hW : 1 / 2 < W) (hc0 : 0 < c0)
    (hc0T : c0 < T) : ℕ :=
  (feasibleFinset T W c0 hW).max' (feasibleFinset_nonempty hW hc0 hc0T)

/-- `maxFeasibleLevel` is feasible. -/
theorem isFeasibleLevel_maxFeasibleLevel {T W c0 : ℝ} (hW : 1 / 2 < W) (hc0 : 0 < c0)
    (hc0T : c0 < T) :
    isFeasibleLevel T W c0 (maxFeasibleLevel T W c0 hW hc0 hc0T) :=
  (mem_feasibleFinset_iff hW hc0 _).mp
    (Finset.max'_mem _ (feasibleFinset_nonempty hW hc0 hc0T))

/-- Every feasible level is at most `maxFeasibleLevel`. -/
theorem le_maxFeasibleLevel_of_isFeasibleLevel {T W c0 : ℝ} (hW : 1 / 2 < W) (hc0 : 0 < c0)
    (hc0T : c0 < T) {m : ℕ} (hm : isFeasibleLevel T W c0 m) :
    m ≤ maxFeasibleLevel T W c0 hW hc0 hc0T :=
  Finset.le_max' _ m ((mem_feasibleFinset_iff hW hc0 m).mpr hm)

/-- Under `c0 < T` and `1 / 2 < W`, the feasible set equals `{0, 1, ..., m_max}`. -/
theorem feasibleFinset_eq_Iic_maxFeasibleLevel {T W c0 : ℝ} (hW : 1 / 2 < W)
    (hc0 : 0 < c0) (hc0T : c0 < T) :
    feasibleFinset T W c0 hW = Finset.Iic (maxFeasibleLevel T W c0 hW hc0 hc0T) := by
  ext m
  rw [mem_feasibleFinset_iff hW hc0, Finset.mem_Iic]
  exact ⟨le_maxFeasibleLevel_of_isFeasibleLevel hW hc0 hc0T,
    fun hm ↦ isFeasibleLevel_of_le hW.le hc0 hm (isFeasibleLevel_maxFeasibleLevel hW hc0 hc0T)⟩

end GeometricScaling

/-! ### 3. Closed-Form Profit and Deterministic Comparative Statics -/

section DeterministicProfit

/-- Closed-form deterministic profit
`R_m = 2 ^ m * (√(T ^ 2 / 4 ^ m - W ^ (2 * m) * c_0 ^ 2) - s̄) - L_m` at dyadic level `m`. -/
noncomputable def detProfit (T W c0 sBar : ℝ) (L : ℕ → ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m * (detPhi T W c0 m - sBar) - L m

/-- Definitional expansion of `detProfit`. -/
theorem detProfit_def (T W c0 sBar : ℝ) (L : ℕ → ℝ) (m : ℕ) :
    detProfit T W c0 sBar L m = (2 : ℝ) ^ m * (detPhi T W c0 m - sBar) - L m :=
  rfl

/-- **Closed-form profit at dyadic level `m`**: when `rBar m ≥ 0` satisfies the Pythagorean
scaling identity `(T / 2 ^ m) ^ 2 = rBar m ^ 2 + W ^ (2 * m) * c_0 ^ 2` on the feasible set
`W ^ m * c0 < T / 2 ^ m`, the dyadic profit equals
`2 ^ m * (√(T ^ 2 / 4 ^ m - W ^ (2 * m) * c_0 ^ 2) - sBar) - L_m`. -/
theorem detProfit_eq_closed_of_isGeometricScaling {T W c0 sBar : ℝ} (hT : 0 < T) (hW : 0 < W)
    (hc0 : 0 < c0) {rBar L : ℕ → ℝ}
    (hscale : ∀ m : ℕ, isFeasibleLevel T W c0 m →
      (T / (2 : ℝ) ^ m) ^ 2 = rBar m ^ 2 + W ^ (2 * m) * c0 ^ 2)
    (hr : ∀ m : ℕ, isFeasibleLevel T W c0 m → 0 ≤ rBar m)
    {m : ℕ} (hm : isFeasibleLevel T W c0 m) :
    dyadicProfit m rBar sBar L = detProfit T W c0 sBar L m := by
  have hrad_pos : 0 < T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 :=
    (isFeasibleLevel_iff_radicand_pos hT hW hc0 m).mp hm
  have hpyth := hscale m hm
  have hWsq : (W ^ m * c0) ^ 2 = W ^ (2 * m) * c0 ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm m 2]
  have hsq : detPhi T W c0 m ^ 2 = rBar m ^ 2 := by
    rw [detPhi_def, Real.sq_sqrt hrad_pos.le, ← chord_sq_sub_micro_sq, hWsq]
    linarith
  have hrBar : detPhi T W c0 m = rBar m := by
    have hphi_nonneg : 0 ≤ detPhi T W c0 m := Real.sqrt_nonneg _
    have hr_nonneg : 0 ≤ rBar m := hr m hm
    nlinarith
  rw [dyadicProfit_def, detProfit_def, hrBar]

/-- Deterministic profit is strictly decreasing in the per-trade execution spread `s̄`. -/
theorem strictAnti_detProfit_sBar (T W c0 : ℝ) (L : ℕ → ℝ) (m : ℕ) :
    StrictAnti (fun sBar : ℝ ↦ detProfit T W c0 sBar L m) := by
  intro s₁ s₂ hs
  simp only [detProfit_def]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  nlinarith

/-- Deterministic profit is strictly decreasing in the level-`m` laziness cost `L m`. -/
theorem strictAnti_detProfit_L (T W c0 sBar : ℝ) (m : ℕ) :
    StrictAnti (fun Lm : ℝ ↦ detProfit T W c0 sBar (fun _ ↦ Lm) m) := by
  intro L₁ L₂ hL
  simp only [detProfit_def]
  linarith

/-- On the feasible locus `0 < c0` with `W ^ m * c0 < T / 2 ^ m`, deterministic profit is strictly
decreasing in the initial microstructure amplitude `c0`. -/
theorem strictAntiOn_detProfit_c0 {T W sBar : ℝ} (hT : 0 < T) (hW : 0 < W) (L : ℕ → ℝ)
    (m : ℕ) :
    StrictAntiOn (fun c0 : ℝ ↦ detProfit T W c0 sBar L m)
      {c0 : ℝ | 0 < c0 ∧ isFeasibleLevel T W c0 m} := by
  intro c₁ hc₁ c₂ hc₂ hlt
  simp only [detProfit_def, detPhi_def]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hWpow : (0 : ℝ) < W ^ (2 * m) := pow_pos hW (2 * m)
  have hsq : c₁ ^ 2 < c₂ ^ 2 := sq_lt_sq.mpr (by
    rwa [abs_of_pos hc₁.1, abs_of_pos hc₂.1])
  have hrad_pos : 0 < T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c₁ ^ 2 :=
    (isFeasibleLevel_iff_radicand_pos hT hW hc₁.1 m).mp hc₁.2
  have hrad_lt :
      T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c₂ ^ 2 <
        T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c₁ ^ 2 := by
    nlinarith
  have hsqrt : √(T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c₂ ^ 2) <
      √(T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c₁ ^ 2) :=
    Real.sqrt_lt_sqrt (le_of_lt ((isFeasibleLevel_iff_radicand_pos hT hW hc₂.1 m).mp hc₂.2))
      hrad_lt
  nlinarith

/-- For `1 ≤ m`, on the feasible locus `0 < W` with `W ^ m * c0 < T / 2 ^ m`, deterministic
profit is strictly decreasing in the scaling parameter `W`. -/
theorem strictAntiOn_detProfit_W {T c0 sBar : ℝ} (hT : 0 < T) (hc0 : 0 < c0) (L : ℕ → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (fun W : ℝ ↦ detProfit T W c0 sBar L m)
      {W : ℝ | 0 < W ∧ isFeasibleLevel T W c0 m} := by
  intro W₁ hW₁ W₂ hW₂ hlt
  simp only [detProfit_def, detPhi_def]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hc0sq : 0 < c0 ^ 2 := sq_pos_of_pos hc0
  have h2m : 2 * m ≠ 0 := by omega
  have hpow : W₁ ^ (2 * m) < W₂ ^ (2 * m) := pow_lt_pow_left₀ hlt hW₁.1.le h2m
  have hrad_lt :
      T ^ 2 / (4 : ℝ) ^ m - W₂ ^ (2 * m) * c0 ^ 2 <
        T ^ 2 / (4 : ℝ) ^ m - W₁ ^ (2 * m) * c0 ^ 2 := by
    nlinarith
  have hsqrt : √(T ^ 2 / (4 : ℝ) ^ m - W₂ ^ (2 * m) * c0 ^ 2) <
      √(T ^ 2 / (4 : ℝ) ^ m - W₁ ^ (2 * m) * c0 ^ 2) :=
    Real.sqrt_lt_sqrt (le_of_lt ((isFeasibleLevel_iff_radicand_pos hT hW₂.1 hc0 m).mp hW₂.2))
      hrad_lt
  nlinarith

/-- Partial derivative `∂ R_m / ∂ s̄ = - 2 ^ m`. -/
theorem hasDerivAt_detProfit_sBar (T W c0 : ℝ) (L : ℕ → ℝ) (m : ℕ) (sBar : ℝ) :
    HasDerivAt (fun s : ℝ ↦ detProfit T W c0 s L m) (-((2 : ℝ) ^ m)) sBar := by
  have h : (fun s : ℝ ↦ detProfit T W c0 s L m) =
      fun s : ℝ ↦ ((2 : ℝ) ^ m * detPhi T W c0 m - L m) + (-((2 : ℝ) ^ m)) * s := by
    ext s
    simp only [detProfit_def]
    ring
  rw [h]
  simpa using ((hasDerivAt_id sBar).const_mul (-((2 : ℝ) ^ m))).const_add
    ((2 : ℝ) ^ m * detPhi T W c0 m - L m)

/-- Partial derivative `∂ R_m / ∂ c_0 = 2 ^ m * (- W ^ (2 * m) * c_0 / Φ_m)` on the feasible
locus. -/
theorem hasDerivAt_detProfit_c0 {T W c0 sBar : ℝ} (hT : 0 < T) (hW : 0 < W) (hc0 : 0 < c0)
    (L : ℕ → ℝ) {m : ℕ} (hm : isFeasibleLevel T W c0 m) :
    HasDerivAt (fun c : ℝ ↦ detProfit T W c sBar L m)
      ((2 : ℝ) ^ m * (-W ^ (2 * m) * c0 / detPhi T W c0 m)) c0 := by
  have hrad_pos : 0 < T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 :=
    (isFeasibleLevel_iff_radicand_pos hT hW hc0 m).mp hm
  have hinner : HasDerivAt (fun c : ℝ ↦ T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c ^ 2)
      (-W ^ (2 * m) * (2 * c0)) c0 := by
    have hsq : HasDerivAt (fun c : ℝ ↦ c ^ 2) (2 * c0) c0 := by
      simpa using hasDerivAt_pow 2 c0
    convert (hsq.const_mul (W ^ (2 * m))).const_sub (T ^ 2 / (4 : ℝ) ^ m) using 1
    ring
  have hsqrt : HasDerivAt (fun c : ℝ ↦ detPhi T W c m)
      (((1 / 2 : ℝ) * (T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2) ^ ((1 / 2 : ℝ) - 1)) *
        (-W ^ (2 * m) * (2 * c0))) c0 := by
    have hfun : (fun c : ℝ ↦ detPhi T W c m) =
        fun c : ℝ ↦ (T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c ^ 2) ^ ((1 / 2 : ℝ)) := by
      ext c
      simp only [detPhi_def, Real.sqrt_eq_rpow]
    rw [hfun]
    exact (Real.hasDerivAt_rpow_const (Or.inl hrad_pos.ne')).comp c0 hinner
  have hfull : HasDerivAt (fun c : ℝ ↦ detProfit T W c sBar L m)
      ((2 : ℝ) ^ m *
        (((1 / 2 : ℝ) * (T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2) ^ ((1 / 2 : ℝ) - 1)) *
          (-W ^ (2 * m) * (2 * c0)))) c0 := by
    simpa [detProfit_def] using ((hsqrt.sub_const sBar).const_mul ((2 : ℝ) ^ m)).sub_const (L m)
  convert hfull using 1
  have hrpow_eq : (T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2) ^ ((1 / 2 : ℝ) - 1) =
      (detPhi T W c0 m)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hrad_pos.le,
      ← Real.sqrt_eq_rpow, ← detPhi_def]
  rw [hrpow_eq]
  field_simp

/-- Partial derivative `∂ R_m / ∂ W = 2 ^ m * (- m * W ^ (2 * m - 1) * c_0 ^ 2 / Φ_m)` on the
feasible locus. -/
theorem hasDerivAt_detProfit_W {T W c0 sBar : ℝ} (hT : 0 < T) (hW : 0 < W) (hc0 : 0 < c0)
    (L : ℕ → ℝ) {m : ℕ} (hfeas : isFeasibleLevel T W c0 m) :
    HasDerivAt (fun w : ℝ ↦ detProfit T w c0 sBar L m)
      ((2 : ℝ) ^ m * (-(m : ℝ) * W ^ (2 * m - 1) * c0 ^ 2 / detPhi T W c0 m)) W := by
  have hrad_pos : 0 < T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 :=
    (isFeasibleLevel_iff_radicand_pos hT hW hc0 m).mp hfeas
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ (2 * m)) (((2 * m : ℕ) : ℝ) * W ^ (2 * m - 1)) W :=
    hasDerivAt_pow (2 * m) W
  have hinner : HasDerivAt (fun w : ℝ ↦ T ^ 2 / (4 : ℝ) ^ m - w ^ (2 * m) * c0 ^ 2)
      (-(((2 * m : ℕ) : ℝ) * W ^ (2 * m - 1) * c0 ^ 2)) W := by
    convert (hpow.mul_const (c0 ^ 2)).const_sub (T ^ 2 / (4 : ℝ) ^ m) using 1
  have hsqrt : HasDerivAt (fun w : ℝ ↦ detPhi T w c0 m)
      (((1 / 2 : ℝ) * (T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2) ^ ((1 / 2 : ℝ) - 1)) *
        (-(((2 * m : ℕ) : ℝ) * W ^ (2 * m - 1) * c0 ^ 2))) W := by
    have hfun : (fun w : ℝ ↦ detPhi T w c0 m) =
        fun w : ℝ ↦ (T ^ 2 / (4 : ℝ) ^ m - w ^ (2 * m) * c0 ^ 2) ^ ((1 / 2 : ℝ)) := by
      ext w
      simp only [detPhi_def, Real.sqrt_eq_rpow]
    rw [hfun]
    exact (Real.hasDerivAt_rpow_const (Or.inl hrad_pos.ne')).comp W hinner
  have hfull : HasDerivAt (fun w : ℝ ↦ detProfit T w c0 sBar L m)
      ((2 : ℝ) ^ m *
        (((1 / 2 : ℝ) * (T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2) ^ ((1 / 2 : ℝ) - 1)) *
          (-(((2 * m : ℕ) : ℝ) * W ^ (2 * m - 1) * c0 ^ 2)))) W := by
    simpa [detProfit_def] using ((hsqrt.sub_const sBar).const_mul ((2 : ℝ) ^ m)).sub_const (L m)
  convert hfull using 1
  have hrpow_eq : (T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2) ^ ((1 / 2 : ℝ) - 1) =
      (detPhi T W c0 m)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hrad_pos.le,
      ← Real.sqrt_eq_rpow, ← detPhi_def]
  rw [hrpow_eq]
  push_cast
  ring

/-- Intended-domain non-vacuity witness: for `(T, W, c_0) = (1, 2 / 5, 1 / 5)`, the radical
move sequence `r̄_m = detPhi 1 (2 / 5) (1 / 5) m` satisfies `IsGeometricScaling` across all
dyadic levels `m : ℕ`, while for `(T, W, c_0) = (1, 1, 1 / 5)`, the feasible set is
`{0, 1, 2}` (`maxFeasibleLevel = 2`). -/
theorem exists_nondegenerate_geometricScaling_witness :
    (∃ (T W c0 : ℝ) (rBar : ℕ → ℝ),
      0 < T ∧ 0 < W ∧ 0 < c0 ∧ IsGeometricScaling T W c0 rBar ∧ (∀ m, 0 ≤ rBar m)) ∧
    (∃ (T W c0 : ℝ) (hW : 1 / 2 < W) (hc0 : 0 < c0) (hc0T : c0 < T),
      maxFeasibleLevel T W c0 hW hc0 hc0T = 2) := by
  refine ⟨⟨1, 2 / 5, 1 / 5, detPhi 1 (2 / 5) (1 / 5), by norm_num, by norm_num, by norm_num,
    ?_, fun m ↦ Real.sqrt_nonneg _⟩,
    ⟨1, 1, 1 / 5, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · rw [isGeometricScaling_iff_sqrt (T := 1) (W := 2 / 5) (c0 := 1 / 5)
      (hBar := detPhi 1 (2 / 5) (1 / 5))
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ Real.sqrt_nonneg _)]
    intro m
    refine ⟨rfl, ?_⟩
    have hpow : (2 / 5 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hdiv : (1 : ℝ) / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
      rw [one_div, one_div, inv_pow]
    rw [hdiv]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) m]
  · apply Nat.le_antisymm
    · have hnot3 : ¬ isFeasibleLevel (1 : ℝ) 1 (1 / 5) 3 := by
        rw [isFeasibleLevel_def]
        norm_num
      have hle := isFeasibleLevel_maxFeasibleLevel (T := (1 : ℝ)) (W := 1) (c0 := 1 / 5)
        (hW := by norm_num) (hc0 := by norm_num) (hc0T := by norm_num)
      by_contra hgt
      have h3 : isFeasibleLevel (1 : ℝ) 1 (1 / 5) 3 :=
        isFeasibleLevel_of_le (by norm_num) (by norm_num) (Nat.lt_of_not_ge hgt) hle
      exact hnot3 h3
    · apply le_maxFeasibleLevel_of_isFeasibleLevel
      rw [isFeasibleLevel_def]
      norm_num

end DeterministicProfit

end Papers.arxiv_2510_24467
