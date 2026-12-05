/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Jalal Fadili, Dang-Khoa
   Nguyen, "The Iterates of Nesterov's Accelerated Algorithm Converge in The Critical Regimes",
   arXiv:2510.22715, https://arxiv.org/abs/2510.22715. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal

import Mathlib.Analysis.PSeries

/-!
# Critical-Regime Momentum Weights, Ergodic Averaging, and Subquadratic Recurrences

This module develops the scalar momentum-weight theory for accelerated gradient and FISTA
schemes in the critical damping regimes, establishing algebraic recurrences, linear growth,
asymptotic ratios, cumulative and ergodic averaging weights, the weaker subquadratic slack
regime, and convergence of first-order scalar difference equations with divergent step sums.

## Main declarations

* `Papers.arxiv_2510_22715.IsCriticalWeightSeq`, `Papers.arxiv_2510_22715.criticalWeightSeq`:
  critical-regime weight sequences satisfying $t_1 = 1$ and
  $t_{k+1}^2 - t_k^2 = (1 - \theta) t_{k+1} + \theta t_k$ for $0 \le \theta < 1$, together with
  their canonical recursive constructor and uniqueness for $k \ge 1$.
* `Papers.arxiv_2510_22715.IsCriticalWeightSeq.succ_eq`,
  `Papers.arxiv_2510_22715.IsCriticalWeightSeq.linear_lower_bound`,
  `Papers.arxiv_2510_22715.IsCriticalWeightSeq.tendsto_div_succ`: explicit quadratic-root
  formula, linear lower bound $\frac{1 - \theta}{2}(k + 1) \le t_k$, monotonicity, and asymptotic
  ratio $t_k / t_{k+1} \to 1$.
* `Papers.arxiv_2510_22715.nesterovWeightSeq`, `Papers.arxiv_2510_22715.chambolleDossalSeq`,
  `Papers.arxiv_2510_22715.nesterovWeightSeq_succ_eq_tauCeti`,
  `Papers.arxiv_2510_22715.isCriticalWeightSeq_chambolleDossalSeq_three`: classical Nesterov
  ($\theta = 0$) and Chambolle–Dossal ($\alpha = 3$, $\theta = 1/2$) critical instances and
  alignment with `TauCeti.nesterovWeight`.
* `Papers.arxiv_2510_22715.momentumParam`, `Papers.arxiv_2510_22715.cumWeight`,
  `Papers.arxiv_2510_22715.extWeight`, `Papers.arxiv_2510_22715.ergodicWeight`: extrapolation
  parameter $\alpha_k = (t_k - 1) / t_{k+1}$, cumulative weights $s_k = t_k^2 + \theta t_k$,
  $0$-indexed extension $t_0 = \theta$, and normalized simplex weights $\theta_{k,i} = t_i / s_k$.
* `Papers.arxiv_2510_22715.IsSubquadraticWeightSeq`,
  `Papers.arxiv_2510_22715.tendsto_of_sub_smul_recurrence`: subquadratic weight regime
  $t_{k+1}^2 - t_k^2 \le t_{k+1}$, harmonic divergence $\sum_{k=1}^n t_k^{-1} \to +\infty$, and
  convergence $R_k \to D_\star$ from $D_k = R_k + (t_k - 1)(R_k - R_{k-1}) \to D_\star$.

## Source correspondence

Read against `arXiv:2510.22715` (`nesterovcriticalregimes20251030.tex`):

* `\label{algo:FISTA}` (Section 1.2, lines 84–99): `momentumParam`,
  `momentumParam_one_of_eq_one`, `IsCriticalWeightSeq.momentumParam_one`,
  `IsCriticalWeightSeq.momentumParam_nonneg`, `IsCriticalWeightSeq.momentumParam_lt_one`.
* `\eqref{defi:t}` (Section 2.1, lines 107–111): `IsCriticalWeightSeq`, `criticalWeightSeq`,
  `isCriticalWeightSeq_criticalWeightSeq`, `IsCriticalWeightSeq.eq_criticalWeightSeq`.
* `\label{rem:tk}`, `\eqref{nes}`, `\eqref{cd}` (Section 2.1, Remark 1, lines 113–135):
  `nesterovWeightSeq`, `nesterovWeightSeq_eq_criticalWeightSeq_zero`,
  `isCriticalWeightSeq_nesterovWeightSeq`, `nesterovWeightSeq_sq_sub_sq`,
  `nesterovWeightSeq_succ_eq_tauCeti`, `chambolleDossalSeq`, `chambolleDossalSeq_three`,
  `chambolleDossalSeq_three_sq_sub_sq`, `isCriticalWeightSeq_chambolleDossalSeq_three`.
* `\label{lem:t}`, `\label{lem:t_claim1}` (Section 2.1, Lemma 1,
  lines 137–162): `IsCriticalWeightSeq.succ_eq`, `IsCriticalWeightSeq.linear_lower_bound`,
  `IsCriticalWeightSeq.lt_succ`, `IsCriticalWeightSeq.strictMonoOn`,
  `IsCriticalWeightSeq.monotoneOn`, `IsCriticalWeightSeq.one_le`,
  `IsCriticalWeightSeq.tendsto_atTop`, `IsCriticalWeightSeq.tendsto_div_succ`.
* `\eqref{defi:s}`, `\eqref{lem:t_claim2}`, and Remark 2 (Section 2.2, lines 176–266):
  `cumWeight`, `extWeight`, `ergodicWeight`, `IsCriticalWeightSeq.cumWeight_pos`,
  `IsCriticalWeightSeq.cumWeight_succ`, `IsCriticalWeightSeq.strictMonoOn_cumWeight`,
  `IsCriticalWeightSeq.strictMono_cumWeight_succ`, `IsCriticalWeightSeq.tendsto_cumWeight_atTop`,
  `IsCriticalWeightSeq.cumWeight_eq_add_sum`, `IsCriticalWeightSeq.cumWeight_eq_sum_extWeight`,
  `IsCriticalWeightSeq.ergodicWeight_nonneg`, `IsCriticalWeightSeq.sum_ergodicWeight`.
* `\eqref{cond:t}` and Remark 3 (Section 2.2 lines 274–280 and Section 2.3 lines 458–498):
  `IsCriticalWeightSeq.tendsto_momentumParam`, `IsSubquadraticWeightSeq`,
  `IsCriticalWeightSeq.isSubquadraticWeightSeq`, `isSubquadraticWeightSeq_chambolleDossalSeq`,
  `IsSubquadraticWeightSeq.isNesterovWeightSeq_succ`,
  `IsSubquadraticWeightSeq.tendsto_sum_inv_atTop`, `tendsto_of_sub_smul_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_22715

/-! ### Critical-regime momentum weight sequences -/

/-- A sequence `t : ℕ → ℝ` is a *critical-regime momentum weight sequence* with parameter
`θ : ℝ` if `0 ≤ θ < 1`, `0 < t k` for all `k ≥ 1`, `t 1 = 1`, and
`t (k + 1) ^ 2 - t k ^ 2 = (1 - θ) * t (k + 1) + θ * t k` for all `k ≥ 1`. -/
def IsCriticalWeightSeq (θ : ℝ) (t : ℕ → ℝ) : Prop :=
  0 ≤ θ ∧ θ < 1 ∧ (∀ k : ℕ, 1 ≤ k → 0 < t k) ∧ t 1 = 1 ∧
    ∀ k : ℕ, 1 ≤ k → t (k + 1) ^ 2 - t k ^ 2 = (1 - θ) * t (k + 1) + θ * t k

/-- Defining formula for `Papers.arxiv_2510_22715.IsCriticalWeightSeq`. -/
theorem isCriticalWeightSeq_def (θ : ℝ) (t : ℕ → ℝ) :
    IsCriticalWeightSeq θ t =
      (0 ≤ θ ∧ θ < 1 ∧ (∀ k : ℕ, 1 ≤ k → 0 < t k) ∧ t 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k → t (k + 1) ^ 2 - t k ^ 2 = (1 - θ) * t (k + 1) + θ * t k) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2510_22715.IsCriticalWeightSeq`. -/
@[simp, grind =] theorem isCriticalWeightSeq_iff {θ : ℝ} {t : ℕ → ℝ} :
    IsCriticalWeightSeq θ t ↔
      0 ≤ θ ∧ θ < 1 ∧ (∀ k : ℕ, 1 ≤ k → 0 < t k) ∧ t 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k → t (k + 1) ^ 2 - t k ^ 2 = (1 - θ) * t (k + 1) + θ * t k := Iff.rfl

namespace IsCriticalWeightSeq

/-- Parameter nonnegativity `0 ≤ θ`. -/
theorem θ_nonneg {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) : 0 ≤ θ := ht.1

/-- Parameter upper bound `θ < 1`. -/
theorem θ_lt_one {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) : θ < 1 := ht.2.1

/-- Strict positivity `0 < 1 - θ`. -/
theorem one_sub_pos {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) : 0 < 1 - θ :=
  sub_pos.2 ht.θ_lt_one

/-- Strict positivity `0 < t k` for `1 ≤ k`. -/
theorem pos {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    0 < t k := ht.2.2.1 k hk

/-- Nonnegativity `0 ≤ t k` for `1 ≤ k`. -/
theorem nonneg {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ t k := (ht.pos hk).le

/-- Non-vanishing `t k ≠ 0` for `1 ≤ k`. -/
theorem ne_zero {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    t k ≠ 0 := (ht.pos hk).ne'

/-- Normalization `t 1 = 1`. -/
theorem one_eq {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) : t 1 = 1 := ht.2.2.2.1

/-- Exact quadratic difference identity
`t (k + 1) ^ 2 - t k ^ 2 = (1 - θ) * t (k + 1) + θ * t k` for `1 ≤ k`. -/
theorem sq_sub_sq {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    t (k + 1) ^ 2 - t k ^ 2 = (1 - θ) * t (k + 1) + θ * t k := ht.2.2.2.2 k hk

/-- Explicit positive-root recurrence
`t (k + 1) = (1 - θ + √((1 - θ) ^ 2 + 4 * (t k ^ 2 + θ * t k))) / 2` for `1 ≤ k`. -/
theorem succ_eq {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    t (k + 1) = (1 - θ + Real.sqrt ((1 - θ) ^ 2 + 4 * (t k ^ 2 + θ * t k))) / 2 := by
  set r := Real.sqrt ((1 - θ) ^ 2 + 4 * (t k ^ 2 + θ * t k))
  have htk : 0 < t k := ht.pos hk
  have htk1 : 0 < t (k + 1) := ht.pos (by omega)
  have hθ0 : 0 ≤ θ := ht.θ_nonneg
  have h1θ : 0 < 1 - θ := ht.one_sub_pos
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (1 - θ) ^ 2 + 4 * (t k ^ 2 + θ * t k) := Real.sq_sqrt (by positivity)
  have hquad : (2 * t (k + 1) - (1 - θ)) ^ 2 = r ^ 2 := by
    linarith [ht.sq_sub_sq hk]
  have hr_gt : 1 - θ < r := by
    nlinarith
  nlinarith

/-- Linear growth lower bound `(1 - θ) / 2 * ((k : ℝ) + 1) ≤ t k` for every `k ≥ 1`. -/
theorem linear_lower_bound {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ}
    (hk : 1 ≤ k) : (1 - θ) / 2 * ((k : ℝ) + 1) ≤ t k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [ht.one_eq, Nat.cast_one]
      linarith [ht.θ_nonneg]
    | succ n =>
      have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      have ihm := ih hm1
      rw [ht.succ_eq hm1, Nat.cast_add, Nat.cast_one]
      have htm : 0 ≤ t (n + 1) := ht.nonneg hm1
      have hθ0 : 0 ≤ θ := ht.θ_nonneg
      have hsq : (2 * t (n + 1)) ^ 2 ≤
          (1 - θ) ^ 2 + 4 * (t (n + 1) ^ 2 + θ * t (n + 1)) := by nlinarith
      have hsqrt : 2 * t (n + 1) ≤
          Real.sqrt ((1 - θ) ^ 2 + 4 * (t (n + 1) ^ 2 + θ * t (n + 1))) :=
        (Real.le_sqrt (by positivity) (by positivity)).2 hsq
      linarith

/-- Strict one-step growth `t k < t (k + 1)` for every `k ≥ 1`. -/
theorem lt_succ {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    t k < t (k + 1) := by
  have htk : 0 < t k := ht.pos hk
  have htk1 : 0 < t (k + 1) := ht.pos (by omega)
  have h1θ : 0 < 1 - θ := ht.one_sub_pos
  have hθ0 : 0 ≤ θ := ht.θ_nonneg
  nlinarith [ht.sq_sub_sq hk]

/-- Any critical-regime weight sequence is strictly increasing on `{k : ℕ | 1 ≤ k}`. -/
theorem strictMonoOn {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    StrictMonoOn t (Set.Ici 1) := by
  intro m hm n _ hmn
  rw [Set.mem_Ici] at hm
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hmk
    · exact ht.lt_succ hm
    · exact (ih (Set.mem_Ici.2 (by omega)) hmk).trans (ht.lt_succ (by omega))

/-- Any critical-regime weight sequence is monotone nondecreasing on `{k : ℕ | 1 ≤ k}`. -/
theorem monotoneOn {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    MonotoneOn t (Set.Ici 1) := ht.strictMonoOn.monotoneOn

/-- Uniform lower bound `1 ≤ t k` for every `k ≥ 1`. -/
theorem one_le {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ t k :=
  ht.one_eq ▸ ht.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hk) hk

/-- Divergence `t k → +∞` as `k → +∞`. -/
theorem tendsto_atTop {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    Filter.Tendsto t Filter.atTop Filter.atTop := by
  have hc : 0 < (1 - θ) / 2 := div_pos ht.one_sub_pos zero_lt_two
  have hlin : Filter.Tendsto (fun k : ℕ ↦ (1 - θ) / 2 * ((k : ℝ) + 1))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact ht.linear_lower_bound hk

/-- Asymptotic ratio `t k / t (k + 1) → 1` as `k → +∞`. -/
theorem tendsto_div_succ {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    Filter.Tendsto (fun k ↦ t k / t (k + 1)) Filter.atTop (nhds 1) := by
  have hsucc_atTop : Filter.Tendsto (fun k : ℕ ↦ t (k + 1)) Filter.atTop Filter.atTop :=
    ht.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hlow : Filter.Tendsto (fun k : ℕ ↦ 1 - (t (k + 1))⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hsucc_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have htk : 0 < t k := ht.pos hk
    have htk1 : 0 < t (k + 1) := ht.pos (by omega)
    have hlt : t k < t (k + 1) := ht.lt_succ hk
    have hdiff_le : t (k + 1) - t k ≤ 1 := by
      have hsq := ht.sq_sub_sq hk
      have hθ : 0 ≤ θ := ht.θ_nonneg
      nlinarith
    have h1sub : 1 - (t (k + 1))⁻¹ = (t (k + 1) - 1) / t (k + 1) := by
      rw [sub_div, div_self htk1.ne', one_div]
    rw [h1sub]
    exact div_le_div_of_nonneg_right (by linarith) htk1.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (div_le_one (ht.pos (by omega))).2 (ht.lt_succ hk).le

end IsCriticalWeightSeq

/-! ### Canonical critical sequence constructor and Nesterov / Chambolle–Dossal rules -/

/-- The canonical critical-regime weight sequence with parameter `θ`, initialized by `t 0 = θ`
and `t 1 = 1`, and defined recursively for `k + 2` by the positive quadratic root formula. -/
def criticalWeightSeq (θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | 1 => 1
  | k + 2 =>
    (1 - θ + Real.sqrt ((1 - θ) ^ 2 +
      4 * (criticalWeightSeq θ (k + 1) ^ 2 + θ * criticalWeightSeq θ (k + 1)))) / 2

/-- Initial `0`-th term `criticalWeightSeq θ 0 = θ`. -/
@[simp, grind =] theorem criticalWeightSeq_zero (θ : ℝ) : criticalWeightSeq θ 0 = θ := rfl

/-- Initial `1`-st term `criticalWeightSeq θ 1 = 1`. -/
@[simp, grind =] theorem criticalWeightSeq_one (θ : ℝ) : criticalWeightSeq θ 1 = 1 := rfl

/-- Recursive step for `criticalWeightSeq θ (k + 2)`. -/
@[simp, grind =] theorem criticalWeightSeq_add_two (θ : ℝ) (k : ℕ) :
    criticalWeightSeq θ (k + 2) =
      (1 - θ + Real.sqrt ((1 - θ) ^ 2 +
        4 * (criticalWeightSeq θ (k + 1) ^ 2 + θ * criticalWeightSeq θ (k + 1)))) / 2 := rfl

/-- Recursive characterization of `Papers.arxiv_2510_22715.criticalWeightSeq`. -/
theorem criticalWeightSeq_def (θ : ℝ) (k : ℕ) :
    criticalWeightSeq θ k =
      match k with
      | 0 => θ
      | 1 => 1
      | m + 2 =>
        (1 - θ + Real.sqrt ((1 - θ) ^ 2 +
          4 * (criticalWeightSeq θ (m + 1) ^ 2 + θ * criticalWeightSeq θ (m + 1)))) / 2 := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- For every `0 ≤ θ < 1`, `criticalWeightSeq θ` satisfies `IsCriticalWeightSeq θ`. -/
theorem isCriticalWeightSeq_criticalWeightSeq {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    IsCriticalWeightSeq θ (criticalWeightSeq θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < criticalWeightSeq θ k := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp
      | succ n =>
        rw [criticalWeightSeq_add_two]
        have hsqrt : 0 ≤ Real.sqrt ((1 - θ) ^ 2 +
            4 * (criticalWeightSeq θ (n + 1) ^ 2 + θ * criticalWeightSeq θ (n + 1))) :=
          Real.sqrt_nonneg _
        linarith
  refine ⟨hθ₀, hθ₁, hpos, rfl, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 0 ≤ criticalWeightSeq θ (m + 1) := (hpos (m + 1) (by omega)).le
  rw [show m + 1 + 1 = m + 2 from rfl, criticalWeightSeq_add_two]
  set r := Real.sqrt ((1 - θ) ^ 2 +
    4 * (criticalWeightSeq θ (m + 1) ^ 2 + θ * criticalWeightSeq θ (m + 1)))
  have hr : r ^ 2 = (1 - θ) ^ 2 +
      4 * (criticalWeightSeq θ (m + 1) ^ 2 + θ * criticalWeightSeq θ (m + 1)) :=
    Real.sq_sqrt (by positivity)
  linarith [show ((1 - θ + r) / 2) ^ 2 - (1 - θ) * ((1 - θ + r) / 2) =
    (r ^ 2 - (1 - θ) ^ 2) / 4 by ring]

/-- Uniqueness of critical-regime weight sequences for `k ≥ 1`: every solution of
`IsCriticalWeightSeq θ t` agrees with `criticalWeightSeq θ` on `{k : ℕ | 1 ≤ k}`. -/
theorem IsCriticalWeightSeq.eq_criticalWeightSeq {θ : ℝ} {t : ℕ → ℝ}
    (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    t k = criticalWeightSeq θ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ht.one_eq
    | succ n =>
      rw [ht.succ_eq (by omega : 1 ≤ n + 1), ih (by omega : 1 ≤ n + 1), criticalWeightSeq_add_two]

/-- Classical $1$-indexed Nesterov momentum sequence (`θ = 0`), initialized by `t 0 = 0`,
`t 1 = 1`, and `t (k + 2) = (1 + √(1 + 4 * t (k + 1) ^ 2)) / 2`. -/
def nesterovWeightSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => (1 + Real.sqrt (1 + 4 * nesterovWeightSeq (k + 1) ^ 2)) / 2

/-- Initial `0`-th term `nesterovWeightSeq 0 = 0`. -/
@[simp, grind =] theorem nesterovWeightSeq_zero : nesterovWeightSeq 0 = 0 := rfl

/-- Initial `1`-st term `nesterovWeightSeq 1 = 1`. -/
@[simp, grind =] theorem nesterovWeightSeq_one : nesterovWeightSeq 1 = 1 := rfl

/-- Recursive step for `nesterovWeightSeq (k + 2)`. -/
@[simp, grind =] theorem nesterovWeightSeq_add_two (k : ℕ) :
    nesterovWeightSeq (k + 2) = (1 + Real.sqrt (1 + 4 * nesterovWeightSeq (k + 1) ^ 2)) / 2 := rfl

/-- Recursive characterization of `Papers.arxiv_2510_22715.nesterovWeightSeq`. -/
theorem nesterovWeightSeq_def (k : ℕ) :
    nesterovWeightSeq k =
      match k with
      | 0 => 0
      | 1 => 1
      | m + 2 => (1 + Real.sqrt (1 + 4 * nesterovWeightSeq (m + 1) ^ 2)) / 2 := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- The classical Nesterov weight sequence coincides with `criticalWeightSeq 0`. -/
theorem nesterovWeightSeq_eq_criticalWeightSeq_zero :
    nesterovWeightSeq = criticalWeightSeq 0 := by
  funext k
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ n =>
      rw [nesterovWeightSeq_add_two, criticalWeightSeq_add_two, ih]
      simp

/-- The classical Nesterov weight sequence satisfies `IsCriticalWeightSeq 0`. -/
theorem isCriticalWeightSeq_nesterovWeightSeq : IsCriticalWeightSeq 0 nesterovWeightSeq := by
  rw [nesterovWeightSeq_eq_criticalWeightSeq_zero]
  exact isCriticalWeightSeq_criticalWeightSeq le_rfl zero_lt_one

/-- Exact quadratic identity `nesterovWeightSeq (k + 1) ^ 2 - nesterovWeightSeq k ^ 2 =
nesterovWeightSeq (k + 1)` for all `k ≥ 1`. -/
theorem nesterovWeightSeq_sq_sub_sq {k : ℕ} (hk : 1 ≤ k) :
    nesterovWeightSeq (k + 1) ^ 2 - nesterovWeightSeq k ^ 2 = nesterovWeightSeq (k + 1) := by
  have h := isCriticalWeightSeq_nesterovWeightSeq.sq_sub_sq hk
  linarith

/-- Alignment between the $1$-indexed `nesterovWeightSeq` and the $0$-indexed
`TauCeti.nesterovWeight`: `nesterovWeightSeq (k + 1) = TauCeti.nesterovWeight k`. -/
theorem nesterovWeightSeq_succ_eq_tauCeti (k : ℕ) :
    nesterovWeightSeq (k + 1) = TauCeti.nesterovWeight k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [nesterovWeightSeq_add_two, TauCeti.nesterovWeight_succ, ih]

/-- The Chambolle–Dossal weight sequence `t k = 1 + (k - 1) / (α - 1)` parameterized by the
damping constant `α : ℝ`. -/
def chambolleDossalSeq (α : ℝ) (k : ℕ) : ℝ := 1 + ((k : ℝ) - 1) / (α - 1)

/-- Defining formula for `Papers.arxiv_2510_22715.chambolleDossalSeq`. -/
theorem chambolleDossalSeq_def (α : ℝ) (k : ℕ) :
    chambolleDossalSeq α k = 1 + ((k : ℝ) - 1) / (α - 1) := rfl

/-- Normalization `chambolleDossalSeq α 1 = 1` for every `α : ℝ`. -/
@[simp, grind =] theorem chambolleDossalSeq_one (α : ℝ) : chambolleDossalSeq α 1 = 1 := by
  rw [chambolleDossalSeq_def]
  norm_num

/-- At the critical damping parameter `α = 3`, `chambolleDossalSeq 3 k = ((k : ℝ) + 1) / 2`. -/
theorem chambolleDossalSeq_three (k : ℕ) :
    chambolleDossalSeq 3 k = ((k : ℝ) + 1) / 2 := by
  rw [chambolleDossalSeq_def]
  ring

/-- Quadratic difference identity for `chambolleDossalSeq 3`:
`t (k + 1) ^ 2 - t k ^ 2 = (1 / 2) * (t (k + 1) + t k)`. -/
theorem chambolleDossalSeq_three_sq_sub_sq (k : ℕ) :
    chambolleDossalSeq 3 (k + 1) ^ 2 - chambolleDossalSeq 3 k ^ 2 =
      (1 / 2) * (chambolleDossalSeq 3 (k + 1) + chambolleDossalSeq 3 k) := by
  rw [chambolleDossalSeq_three, chambolleDossalSeq_three, Nat.cast_add, Nat.cast_one]
  ring

/-- At the critical parameter `α = 3`, `chambolleDossalSeq 3` satisfies
`IsCriticalWeightSeq (1 / 2)`. -/
theorem isCriticalWeightSeq_chambolleDossalSeq_three :
    IsCriticalWeightSeq (1 / 2) (chambolleDossalSeq 3) := by
  refine ⟨by norm_num, by norm_num, ?_, chambolleDossalSeq_one 3, ?_⟩
  · intro k _
    rw [chambolleDossalSeq_three]
    positivity
  · intro k _
    linarith [chambolleDossalSeq_three_sq_sub_sq k]

/-! ### Momentum extrapolation parameter -/

/-- The inertial extrapolation coefficient `α k = (t k - 1) / t (k + 1)` associated with a
weight sequence `t : ℕ → ℝ`. -/
def momentumParam (t : ℕ → ℝ) (k : ℕ) : ℝ := (t k - 1) / t (k + 1)

/-- Defining formula for `Papers.arxiv_2510_22715.momentumParam`. -/
theorem momentumParam_def (t : ℕ → ℝ) (k : ℕ) :
    momentumParam t k = (t k - 1) / t (k + 1) := rfl

/-- When `t 1 = 1`, the initial extrapolation parameter vanishes: `momentumParam t 1 = 0`. -/
@[simp] theorem momentumParam_one_of_eq_one {t : ℕ → ℝ} (h1 : t 1 = 1) :
    momentumParam t 1 = 0 := by
  rw [momentumParam_def, h1, sub_self, zero_div]

namespace IsCriticalWeightSeq

/-- Initial extrapolation coefficient `momentumParam t 1 = 0`. -/
theorem momentumParam_one {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    momentumParam t 1 = 0 := momentumParam_one_of_eq_one ht.one_eq

/-- Nonnegativity `0 ≤ momentumParam t k` for `1 ≤ k`. -/
theorem momentumParam_nonneg {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ}
    (hk : 1 ≤ k) : 0 ≤ momentumParam t k := by
  rw [momentumParam_def]
  exact div_nonneg (sub_nonneg.2 (ht.one_le hk)) (ht.nonneg (by omega))

/-- Strict upper bound `momentumParam t k < 1` for `1 ≤ k`. -/
theorem momentumParam_lt_one {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ}
    (hk : 1 ≤ k) : momentumParam t k < 1 := by
  rw [momentumParam_def, div_lt_one (ht.pos (by omega))]
  linarith [ht.lt_succ hk]

/-- Asymptotic limit `momentumParam t k → 1` as `k → +∞`. -/
theorem tendsto_momentumParam {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    Filter.Tendsto (momentumParam t) Filter.atTop (nhds 1) := by
  have heq : momentumParam t = fun k ↦ t k / t (k + 1) - (t (k + 1))⁻¹ := by
    funext k
    rw [momentumParam_def, sub_div, one_div]
  rw [heq]
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (t (k + 1))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (ht.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  simpa using ht.tendsto_div_succ.sub hinv

end IsCriticalWeightSeq

/-! ### Cumulative weights and ergodic simplex weights -/

/-- The cumulative weight `s k = t k ^ 2 + θ * t k` normalizing the ergodic representation of
critical-regime iterates. -/
def cumWeight (θ : ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ := t k ^ 2 + θ * t k

/-- Defining formula for `Papers.arxiv_2510_22715.cumWeight`. -/
theorem cumWeight_def (θ : ℝ) (t : ℕ → ℝ) (k : ℕ) :
    cumWeight θ t k = t k ^ 2 + θ * t k := rfl

/-- When `t 1 = 1`, the initial cumulative weight equals `1 + θ`. -/
theorem cumWeight_one_of_eq_one {θ : ℝ} {t : ℕ → ℝ} (h1 : t 1 = 1) :
    cumWeight θ t 1 = 1 + θ := by
  rw [cumWeight_def, h1]
  ring

/-- The $0$-indexed weight extension agreeing with `t` for `k ≥ 1` and setting the $0$-th weight
equal to `θ`. -/
def extWeight (θ : ℝ) (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ
  | k + 1 => t (k + 1)

/-- Initial $0$-th extended weight `extWeight θ t 0 = θ`. -/
@[simp, grind =] theorem extWeight_zero (θ : ℝ) (t : ℕ → ℝ) : extWeight θ t 0 = θ := rfl

/-- Extended weight at positive index `extWeight θ t (k + 1) = t (k + 1)`. -/
@[simp, grind =] theorem extWeight_succ (θ : ℝ) (t : ℕ → ℝ) (k : ℕ) :
    extWeight θ t (k + 1) = t (k + 1) := rfl

/-- Recursive characterization of `Papers.arxiv_2510_22715.extWeight`. -/
theorem extWeight_def (θ : ℝ) (t : ℕ → ℝ) (k : ℕ) :
    extWeight θ t k = Nat.casesOn k θ (fun m ↦ t (m + 1)) := by
  cases k <;> rfl

/-- Agreement `extWeight θ t k = t k` whenever `1 ≤ k`. -/
theorem extWeight_of_one_le {θ : ℝ} {t : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    extWeight θ t k = t k := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- The ergodic averaging coefficient `θ_{k,i} = extWeight θ t i / cumWeight θ t k` for `0 ≤ i ≤ k`
at horizon `k ≥ 1`. -/
def ergodicWeight (θ : ℝ) (t : ℕ → ℝ) (k i : ℕ) : ℝ :=
  extWeight θ t i / cumWeight θ t k

/-- Defining formula for `Papers.arxiv_2510_22715.ergodicWeight`. -/
theorem ergodicWeight_def (θ : ℝ) (t : ℕ → ℝ) (k i : ℕ) :
    ergodicWeight θ t k i = extWeight θ t i / cumWeight θ t k := rfl

namespace IsCriticalWeightSeq

/-- Initial cumulative weight `cumWeight θ t 1 = 1 + θ`. -/
theorem cumWeight_one {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    cumWeight θ t 1 = 1 + θ := cumWeight_one_of_eq_one ht.one_eq

/-- Strict positivity `0 < cumWeight θ t k` for `1 ≤ k`. -/
theorem cumWeight_pos {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    0 < cumWeight θ t k := by
  rw [cumWeight_def]
  nlinarith [ht.pos hk, ht.θ_nonneg]

/-- Additive recurrence `cumWeight θ t (k + 1) = cumWeight θ t k + t (k + 1)` for `1 ≤ k`. -/
theorem cumWeight_succ {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ} (hk : 1 ≤ k) :
    cumWeight θ t (k + 1) = cumWeight θ t k + t (k + 1) := by
  rw [cumWeight_def, cumWeight_def]
  linarith [ht.sq_sub_sq hk]

/-- The cumulative weight sequence `cumWeight θ t` is strictly increasing on `{k : ℕ | 1 ≤ k}`. -/
theorem strictMonoOn_cumWeight {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    StrictMonoOn (cumWeight θ t) (Set.Ici 1) := by
  intro m hm n _ hmn
  rw [Set.mem_Ici] at hm
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hmk
    · rw [ht.cumWeight_succ hm]
      linarith [ht.pos (show 1 ≤ m + 1 by omega)]
    · have hlt : cumWeight θ t k < cumWeight θ t (k + 1) := by
        rw [ht.cumWeight_succ (by omega : 1 ≤ k)]
        linarith [ht.pos (show 1 ≤ k + 1 by omega)]
      exact (ih (Set.mem_Ici.2 (by omega)) hmk).trans hlt

/-- The shifted cumulative weight sequence `n ↦ cumWeight θ t (n + 1)` is strictly increasing on
`ℕ` (for use in Stolz–Cesàro limit arguments). -/
theorem strictMono_cumWeight_succ {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    StrictMono (fun n : ℕ ↦ cumWeight θ t (n + 1)) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [ht.cumWeight_succ (Nat.succ_le_succ (Nat.zero_le n))]
    linarith [ht.pos (show 1 ≤ n + 2 by omega)]

/-- Divergence `cumWeight θ t k → +∞` as `k → +∞`. -/
theorem tendsto_cumWeight_atTop {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) :
    Filter.Tendsto (cumWeight θ t) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ ht.tendsto_atTop
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [cumWeight_def]
  nlinarith [ht.one_le hk, ht.θ_nonneg]

/-- Telescoped formula `cumWeight θ t k = θ + ∑ i ∈ Finset.Icc 1 k, t i` for `1 ≤ k`. -/
theorem cumWeight_eq_add_sum {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ}
    (hk : 1 ≤ k) : cumWeight θ t k = θ + ∑ i ∈ Finset.Icc 1 k, t i := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [ht.cumWeight_one, ht.one_eq, add_comm]
    | succ n =>
      have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      rw [ht.cumWeight_succ hm1, ih hm1, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), add_assoc]

/-- Sum of extended weights `cumWeight θ t k = ∑ i ∈ Finset.range (k + 1), extWeight θ t i` for
`1 ≤ k`. -/
theorem cumWeight_eq_sum_extWeight {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ}
    (hk : 1 ≤ k) : cumWeight θ t k = ∑ i ∈ Finset.range (k + 1), extWeight θ t i := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [ht.cumWeight_one, Finset.sum_range_succ, Finset.sum_range_one, extWeight_zero,
        extWeight_succ, ht.one_eq, add_comm]
    | succ n =>
      have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      rw [Finset.sum_range_succ, extWeight_succ, ht.cumWeight_succ hm1, ih hm1]

/-- Nonnegativity `0 ≤ ergodicWeight θ t k i` for every `k ≥ 1` and `i : ℕ`. -/
theorem ergodicWeight_nonneg {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ}
    (hk : 1 ≤ k) (i : ℕ) : 0 ≤ ergodicWeight θ t k i := by
  rw [ergodicWeight_def]
  refine div_nonneg ?_ (ht.cumWeight_pos hk).le
  cases i with
  | zero => exact ht.θ_nonneg
  | succ m => exact ht.nonneg (Nat.succ_le_succ (Nat.zero_le m))

/-- Simplex normalization `∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i = 1` for `1 ≤ k`. -/
theorem sum_ergodicWeight {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t) {k : ℕ}
    (hk : 1 ≤ k) : ∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i = 1 := by
  simp_rw [ergodicWeight_def, ← Finset.sum_div, ← ht.cumWeight_eq_sum_extWeight hk,
    div_self (ht.cumWeight_pos hk).ne']

end IsCriticalWeightSeq

/-! ### Subquadratic weight regime and linear difference recurrence -/

/-- A sequence `t : ℕ → ℝ` is a *subquadratic momentum weight sequence* if `1 ≤ t k` for all
`k ≥ 1`, `t 1 = 1`, and `t (k + 1) ^ 2 - t k ^ 2 ≤ t (k + 1)` for all `k ≥ 1`. -/
def IsSubquadraticWeightSeq (t : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → 1 ≤ t k) ∧ t 1 = 1 ∧ ∀ k : ℕ, 1 ≤ k → t (k + 1) ^ 2 - t k ^ 2 ≤ t (k + 1)

/-- Defining formula for `Papers.arxiv_2510_22715.IsSubquadraticWeightSeq`. -/
theorem isSubquadraticWeightSeq_def (t : ℕ → ℝ) :
    IsSubquadraticWeightSeq t =
      ((∀ k : ℕ, 1 ≤ k → 1 ≤ t k) ∧ t 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k → t (k + 1) ^ 2 - t k ^ 2 ≤ t (k + 1)) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2510_22715.IsSubquadraticWeightSeq`. -/
@[simp, grind =] theorem isSubquadraticWeightSeq_iff {t : ℕ → ℝ} :
    IsSubquadraticWeightSeq t ↔
      (∀ k : ℕ, 1 ≤ k → 1 ≤ t k) ∧ t 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k → t (k + 1) ^ 2 - t k ^ 2 ≤ t (k + 1) := Iff.rfl

namespace IsSubquadraticWeightSeq

/-- Lower bound `1 ≤ t k` for `1 ≤ k`. -/
theorem one_le {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ t k := hs.1 k hk

/-- Initial weight `t 1 = 1`. -/
theorem one_eq {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) : t 1 = 1 := hs.2.1

/-- Subquadratic slack inequality `t (k + 1) ^ 2 - t k ^ 2 ≤ t (k + 1)` for `1 ≤ k`. -/
theorem sq_sub_sq_le {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) {k : ℕ} (hk : 1 ≤ k) :
    t (k + 1) ^ 2 - t k ^ 2 ≤ t (k + 1) := hs.2.2 k hk

/-- Strict positivity `0 < t k` for `1 ≤ k`. -/
theorem pos {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) {k : ℕ} (hk : 1 ≤ k) :
    0 < t k := zero_lt_one.trans_le (hs.one_le hk)

/-- Nonnegativity `0 ≤ t k` for `1 ≤ k`. -/
theorem nonneg {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ t k := (hs.pos hk).le

/-- Non-vanishing `t k ≠ 0` for `1 ≤ k`. -/
theorem ne_zero {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) {k : ℕ} (hk : 1 ≤ k) :
    t k ≠ 0 := (hs.pos hk).ne'

/-- Nonnegativity `0 ≤ momentumParam t k` for `1 ≤ k`. -/
theorem momentumParam_nonneg {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ momentumParam t k := by
  rw [momentumParam_def]
  exact div_nonneg (sub_nonneg.2 (hs.one_le hk)) (hs.nonneg (by omega))

/-- One-step growth bound `t (k + 1) < t k + 1` for `1 ≤ k`. -/
theorem succ_lt_add_one {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) {k : ℕ} (hk : 1 ≤ k) :
    t (k + 1) < t k + 1 := by
  nlinarith [hs.sq_sub_sq_le hk, hs.pos hk, hs.pos (show 1 ≤ k + 1 by omega)]

/-- Linear upper bound `t k ≤ k` for every `k ≥ 1`. -/
theorem le_nat {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) {k : ℕ} (hk : 1 ≤ k) :
    t k ≤ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [hs.one_eq, Nat.cast_one]
    | succ n =>
      have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      have hstep := (hs.succ_lt_add_one hm1).le
      rw [Nat.cast_add, Nat.cast_one]
      linarith [ih hm1]

/-- Harmonic-comparison divergence `∑ k ∈ Finset.Icc 1 n, (t k)⁻¹ → +∞` as `n → +∞`. -/
theorem tendsto_sum_inv_atTop {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (t k)⁻¹) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) Real.tendsto_sum_range_one_div_nat_succ_atTop
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hle : t (m + 1) ≤ (m : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using hs.le_nat hm1
    have hinv : 1 / ((m : ℝ) + 1) ≤ (t (m + 1))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (hs.pos hm1) hle
    exact add_le_add ih hinv

/-- Shifting a $1$-indexed `IsSubquadraticWeightSeq` by `1` produces a $0$-indexed admissible
Nesterov sequence `TauCeti.IsNesterovWeightSeq (fun k ↦ t (k + 1))`. -/
theorem isNesterovWeightSeq_succ {t : ℕ → ℝ} (hs : IsSubquadraticWeightSeq t) :
    TauCeti.IsNesterovWeightSeq (fun k ↦ t (k + 1)) := by
  rw [TauCeti.isNesterovWeightSeq_iff]
  refine ⟨hs.one_eq, fun k ↦ hs.one_le (Nat.succ_le_succ (Nat.zero_le k)), fun k ↦ ?_⟩
  linarith [hs.sq_sub_sq_le (Nat.succ_le_succ (Nat.zero_le k))]

end IsSubquadraticWeightSeq

/-- Every critical-regime weight sequence satisfies the subquadratic slack condition
`IsSubquadraticWeightSeq`. -/
theorem IsCriticalWeightSeq.isSubquadraticWeightSeq {θ : ℝ} {t : ℕ → ℝ}
    (ht : IsCriticalWeightSeq θ t) : IsSubquadraticWeightSeq t := by
  refine ⟨fun _ hk ↦ ht.one_le hk, ht.one_eq, fun k hk ↦ ?_⟩
  have hle : t k ≤ t (k + 1) := (ht.lt_succ hk).le
  have hθ : 0 ≤ θ := ht.θ_nonneg
  nlinarith [ht.sq_sub_sq hk]

/-- For every damping parameter `α ≥ 3`, the Chambolle–Dossal weight sequence
`chambolleDossalSeq α` satisfies `IsSubquadraticWeightSeq`. -/
theorem isSubquadraticWeightSeq_chambolleDossalSeq {α : ℝ} (hα : 3 ≤ α) :
    IsSubquadraticWeightSeq (chambolleDossalSeq α) := by
  have ha2 : 2 ≤ α - 1 := by linarith
  have ha_pos : 0 < α - 1 := by linarith
  have hone_le : ∀ k : ℕ, 1 ≤ k → 1 ≤ chambolleDossalSeq α k := by
    intro k hk
    rw [chambolleDossalSeq_def]
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
      linarith
    have hdiv : 0 ≤ ((k : ℝ) - 1) / (α - 1) := div_nonneg hk1 ha_pos.le
    linarith
  refine ⟨hone_le, chambolleDossalSeq_one α, fun k hk ↦ ?_⟩
  have hdiff : chambolleDossalSeq α (k + 1) - chambolleDossalSeq α k = 1 / (α - 1) := by
    rw [chambolleDossalSeq_def, chambolleDossalSeq_def, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hstep_le : chambolleDossalSeq α (k + 1) - chambolleDossalSeq α k ≤ 1 / 2 := by
    rw [hdiff]
    exact one_div_le_one_div_of_le zero_lt_two ha2
  have hmono : chambolleDossalSeq α k ≤ chambolleDossalSeq α (k + 1) := by
    have : 0 < 1 / (α - 1) := one_div_pos.2 ha_pos
    linarith
  have hpos1 : 0 ≤ chambolleDossalSeq α (k + 1) :=
    zero_le_one.trans (hone_le (k + 1) (by omega))
  have hpos0 : 0 ≤ chambolleDossalSeq α k := zero_le_one.trans (hone_le k hk)
  have hmul : (chambolleDossalSeq α (k + 1) - chambolleDossalSeq α k) *
      (chambolleDossalSeq α (k + 1) + chambolleDossalSeq α k) ≤
      (1 / 2) * (2 * chambolleDossalSeq α (k + 1)) :=
    mul_le_mul hstep_le (by linarith) (by linarith) (by norm_num)
  linarith

/-- If `1 ≤ t k` for all `k ≥ 1`, the reciprocal weights diverge
`∑ k ∈ Finset.Icc 1 n, (t k)⁻¹ → +∞`, and `D k = R k + (t k - 1) * (R k - R (k - 1))` converges to
`DStar`, then `R` also converges to `DStar`. -/
theorem tendsto_of_sub_smul_recurrence {t R D : ℕ → ℝ} {DStar : ℝ}
    (ht_one : ∀ k : ℕ, 1 ≤ k → 1 ≤ t k)
    (ht_sum : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (t k)⁻¹) Filter.atTop Filter.atTop)
    (hrec : ∀ k : ℕ, 1 ≤ k → D k = R k + (t k - 1) * (R k - R (k - 1)))
    (hD : Filter.Tendsto D Filter.atTop (nhds DStar)) :
    Filter.Tendsto R Filter.atTop (nhds DStar) := by
  rw [Metric.tendsto_atTop] at hD ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hD (ε / 2) (half_pos hε)
  set N : ℕ := max N₀ 1
  let e : ℕ → ℝ := fun k ↦ R k - DStar
  let u : ℕ → ℝ := fun k ↦ max 0 (|e k| - ε / 2)
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦ le_max_left 0 _
  have hu_step : ∀ k : ℕ, N + 1 ≤ k → u k ≤ (1 - (t k)⁻¹) * u (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have htk1 : 1 ≤ t k := ht_one k hk1
    have htk_pos : 0 < t k := zero_lt_one.trans_le htk1
    have hlam_pos : 0 < (t k)⁻¹ := inv_pos.2 htk_pos
    have hlam_le : (t k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htk1
    have h1lam : 0 ≤ 1 - (t k)⁻¹ := sub_nonneg.2 hlam_le
    have hDk : |D k - DStar| ≤ ε / 2 := (hN₀ k (by omega)).le
    have he_eq : e k = (1 - (t k)⁻¹) * e (k - 1) + (t k)⁻¹ * (D k - DStar) := by
      have hr := hrec k hk1
      have hne : t k ≠ 0 := htk_pos.ne'
      dsimp only [e]
      field_simp [hne]
      linarith
    have habs : |e k| ≤ (1 - (t k)⁻¹) * |e (k - 1)| + (t k)⁻¹ * (ε / 2) := by
      rw [he_eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h1lam, abs_of_nonneg hlam_pos.le]
      linarith [mul_le_mul_of_nonneg_left hDk hlam_pos.le]
    have hsub : |e k| - ε / 2 ≤ (1 - (t k)⁻¹) * u (k - 1) := by
      have hle_u : |e (k - 1)| - ε / 2 ≤ u (k - 1) := le_max_right 0 _
      have hmul : (1 - (t k)⁻¹) * (|e (k - 1)| - ε / 2) ≤ (1 - (t k)⁻¹) * u (k - 1) :=
        mul_le_mul_of_nonneg_left hle_u h1lam
      linarith
    exact max_le (mul_nonneg h1lam (hu_nonneg _)) hsub
  have hu_anti : ∀ n : ℕ, N ≤ n →
      u n * ∑ k ∈ Finset.Icc (N + 1) n, (t k)⁻¹ ≤ u N - u n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hn with hNm | hm
      · rw [← hNm]
        simp
      · have hmN : N ≤ m := Nat.le_of_lt_succ hm
        have hstep : u (m + 1) ≤ (1 - (t (m + 1))⁻¹) * u m := by
          simpa using hu_step (m + 1) (by omega)
        have htm1 : 1 ≤ t (m + 1) := ht_one (m + 1) (by omega)
        have hlam_nonneg : 0 ≤ (t (m + 1))⁻¹ := inv_nonneg.2 (zero_le_one.trans htm1)
        have hum_le : u (m + 1) ≤ u m := by nlinarith [hu_nonneg m]
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc (N + 1) m, (t k)⁻¹ :=
          Finset.sum_nonneg fun k hk_mem ↦
            inv_nonneg.2 (zero_le_one.trans (ht_one k (by rw [Finset.mem_Icc] at hk_mem; omega)))
        rw [Finset.sum_Icc_succ_top (by omega : N + 1 ≤ m + 1), mul_add]
        have h1 : u (m + 1) * ∑ k ∈ Finset.Icc (N + 1) m, (t k)⁻¹ ≤ u N - u m :=
          (mul_le_mul_of_nonneg_right hum_le hsum_nonneg).trans (ih hmN)
        have h2 : u (m + 1) * (t (m + 1))⁻¹ ≤ u m - u (m + 1) := by
          simpa using (show u (m + 1) * (t (m + 1))⁻¹ ≤ u m * (t (m + 1))⁻¹ from
            mul_le_mul_of_nonneg_right hum_le hlam_nonneg).trans (by linarith [hstep])
        linarith
  have htail : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (N + 1) n, (t k)⁻¹)
      Filter.atTop Filter.atTop := by
    have hshift : Filter.Tendsto
        (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (t k)⁻¹) - ∑ k ∈ Finset.Icc 1 N, (t k)⁻¹)
        Filter.atTop Filter.atTop :=
      ht_sum.atTop_add tendsto_const_nhds
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hshift
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hsplit : ∑ k ∈ Finset.Icc 1 N, (t k)⁻¹ + ∑ k ∈ Finset.Icc (N + 1) n, (t k)⁻¹ =
        ∑ k ∈ Finset.Icc 1 n, (t k)⁻¹ := by
      have hN1 : 1 ≤ N := le_max_right N₀ 1
      induction n with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hn with hNm | hm
        · rw [← hNm]
          simp
        · have hmN : N ≤ m := Nat.le_of_lt_succ hm
          rw [Finset.sum_Icc_succ_top (by omega : N + 1 ≤ m + 1),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← add_assoc, ih hmN]
    linarith
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop.1 htail (2 * u N / ε + 1)).exists_forall_of_atTop
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans hn
  have hnM : M ≤ n := (le_max_right N M).trans hn
  have hS : 2 * u N / ε + 1 ≤ ∑ k ∈ Finset.Icc (N + 1) n, (t k)⁻¹ := hM n hnM
  have hbound : u n * (2 * u N / ε + 1) ≤ u N := by
    have h1 := mul_le_mul_of_nonneg_left hS (hu_nonneg n)
    have h2 := hu_anti n hnN
    linarith [hu_nonneg n]
  have hun_lt : u n < ε / 2 := by
    have hmul_eps : u n * (2 * u N + ε) ≤ ε * u N := by
      have h := mul_le_mul_of_nonneg_left hbound hε.le
      have heq : ε * (u n * (2 * u N / ε + 1)) = u n * (2 * u N + ε) := by
        field_simp [hε.ne']
      linarith
    by_contra! hge
    have hlow : (ε / 2) * (2 * u N + ε) ≤ u n * (2 * u N + ε) :=
      mul_le_mul_of_nonneg_right hge (by linarith [hu_nonneg N])
    nlinarith [sq_pos_of_pos hε]
  have habs_lt : |e n| - ε / 2 < ε / 2 := (le_max_right 0 _).trans_lt hun_lt
  rw [Real.dist_eq]
  linarith

end Papers.arxiv_2510_22715
