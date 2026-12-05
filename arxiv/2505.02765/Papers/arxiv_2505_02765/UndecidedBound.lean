module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine El-Hayek, Robert Elsässer, Stefan
   Schmid, "An Almost Tight Lower Bound for Plurality Consensus with Undecided State Dynamics in
   the Population Protocol Model", arXiv:2505.02765, https://arxiv.org/abs/2505.02765. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02765.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_02765.Appendix

/-!
# Upper Bound on the Number of Undecided Nodes (Lemma 3.1)

Formalization of Lemma 3.1 of `arXiv:2505.02765`, Section 3:

* `undecidedThreshold n k`: the equilibrium threshold `ũ = n/2 - n/(4k) + 10n/(k-1)²`.
* `undecidedUpperBound n k`: `ũ + (20 * 132 + 1) √(n log n)`.
* `undecided_expected_drift_le`: exact Cauchy–Schwarz drift inequality showing that whenever
  `ũ + √(n log n) < u < ũ + 2641 √(n log n)`, the conditional expectation of `u(t + 1) - u(t)`
  is at most `-√(log n / n)`.
* `undecided_count_upper_bound_all_steps` and `lemma_stableu`: applying the Oliveto–Witt negative
  drift theorem (`Appendix.lean`) to `-u(t)` shows that with probability at least `1 - n⁻⁴`,
  `u(t) ≤ ũ + (20 * 132 + 1) √(n log n)` holds uniformly for all `t ≤ τ ≤ n⁴`.
-/

public section

namespace Papers.arxiv_2505_02765

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Equilibrium threshold `ũ = n / 2 - n / (4k) + 10n / (k - 1)²` from `arXiv:2505.02765`,
Lemma 3.1 (L410). -/
noncomputable def undecidedThreshold (n k : ℕ) : ℝ :=
  (n : ℝ) / 2 - (n : ℝ) / (4 * (k : ℝ)) + 10 * (n : ℝ) / ((k : ℝ) - 1) ^ 2

/-- High-probability upper bound `ũ + (20 * 132 + 1) √(n log n)` on the undecided count
from `arXiv:2505.02765`, Lemma 3.1 (`\label{lem:stableu}`, L374). -/
noncomputable def undecidedUpperBound (n k : ℕ) : ℝ :=
  undecidedThreshold n k + (20 * 132 + 1 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))

/-- Exact expansion of `2 * undecidedUpperBound n k - n` used in the opinion-growth and
pairwise-difference drift bounds. -/
theorem two_mul_undecidedUpperBound_sub_card (n k : ℕ) :
    2 * undecidedUpperBound n k - (n : ℝ) =
      -(n : ℝ) / (2 * (k : ℝ)) + 20 * (n : ℝ) / ((k : ℝ) - 1) ^ 2 +
        2 * (20 * 132 + 1 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  unfold undecidedUpperBound undecidedThreshold
  ring

/-- Identity `√(n * log n) = n * √(log n / n)` for `150 ≤ n`. -/
theorem sqrt_mul_log_eq {n : ℕ} (hn : 150 ≤ n) :
    Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
      (n : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have h1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact Real.log_pos h1
  rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hn_pos.le]
  have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp [hne]
  exact Real.sq_sqrt hn_pos.le

/-- In the Lemma 3.1 regime (`n ≥ 150`, `k ≥ 10`, `2641 √(log n / n) ≤ 1/24`),
`undecidedUpperBound n k ≤ 2n / 3`. -/
theorem undecidedUpperBound_le_twothirds {n k : ℕ} (hn : 150 ≤ n) (hk : 10 ≤ k)
    (hsmall : (20 * 132 + 1 : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 24) :
    undecidedUpperBound n k ≤ 2 / 3 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (10 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk_term : 10 / ((k : ℝ) - 1) ^ 2 ≤ 1 / 8 := by
    have hk9 : (9 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (10 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hsq : (81 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1 : 10 * (n : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ (1 / 8 : ℝ) * (n : ℝ) := by
    rw [mul_comm (10 : ℝ), mul_div_assoc]
    nlinarith
  have h2 : (20 * 132 + 1 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      (1 / 24 : ℝ) * (n : ℝ) := by
    rw [sqrt_mul_log_eq hn]
    have hmul := mul_le_mul_of_nonneg_right hsmall hn_pos.le
    linarith
  have h3 : 0 ≤ (n : ℝ) / (4 * (k : ℝ)) := by positivity
  unfold undecidedUpperBound undecidedThreshold
  linarith

private theorem sq_sum_le_card_mul_sum_sq_fin {k : ℕ} (f : Fin k → ℝ) :
    (∑ i : Fin k, f i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (f i) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  set s := ∑ i : Fin k, f i
  have hnn : 0 ≤ ∑ i : Fin k, ((k : ℝ) * f i - s) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : ∑ i : Fin k, ((k : ℝ) * f i - s) ^ 2 =
      (k : ℝ) * ((k : ℝ) * (∑ i : Fin k, (f i) ^ 2) - s ^ 2) := by
    have hterm (i : Fin k) : ((k : ℝ) * f i - s) ^ 2 =
        (k : ℝ) ^ 2 * (f i) ^ 2 - 2 * (k : ℝ) * s * f i + s ^ 2 := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [s]; ring
  rw [hexp] at hnn
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  nlinarith

/-- Elementary lower bound `5 < Real.log n` for `150 ≤ n`. -/
theorem five_lt_log_of_ge_150 {n : ℕ} (hn : 150 ≤ n) : (5 : ℝ) < Real.log (n : ℝ) := by
  have hexp5 : Real.exp (5 : ℝ) < (150 : ℝ) := by
    have he : Real.exp 1 < (27183 / 10000 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc (Real.exp 1) ^ 5 < (27183 / 10000 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < 150 := by norm_num
  have h150 : (150 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : Real.exp 5 < (n : ℝ) := lt_of_lt_of_le hexp5 h150
  rwa [Real.lt_log_iff_exp_lt (by positivity)]

/-- When `ũ + √(n log n) < u < undecidedUpperBound n k`, the expected one-step change of `u`
is at most `-√(log n / n)`. -/
theorem undecided_expected_drift_le {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 150 ≤ Fintype.card V) {k : ℕ} (hk : 10 ≤ k)
    (hsmall : (20 * 132 + 1 : ℝ) *
      Real.sqrt (Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) ≤ 1 / 24)
    (c : V → Option (Fin k))
    (hu_lo : undecidedThreshold (Fintype.card V) k +
        Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) <
      (undecidedCount c : ℝ))
    (hu_hi : (undecidedCount c : ℝ) < undecidedUpperBound (Fintype.card V) k) :
    ∑' c' : V → Option (Fin k),
        (usdChain V (by omega) k c c').toReal *
          ((undecidedCount c' : ℝ) - (undecidedCount c : ℝ)) ≤
      -Real.sqrt (Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (150 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (10 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (by norm_num) (five_lt_log_of_ge_150 hn)
  rw [undecidedCount_expected_step (by omega) c]
  have hsum_cast : (∑ i : Fin k, (opinionCount c i : ℝ)) + (undecidedCount c : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_opinionCount_add_undecidedCount c
  set u := (undecidedCount c : ℝ)
  have hsum_xi : ∑ i : Fin k, (opinionCount c i : ℝ) = (n : ℝ) - u := by linarith
  have hcs : ((n : ℝ) - u) ^ 2 / (k : ℝ) ≤ ∑ i : Fin k, (opinionCount c i : ℝ) ^ 2 := by
    rw [div_le_iff₀ hk_pos, ← hsum_xi, mul_comm]
    exact sq_sum_le_card_mul_sum_sq_fin (fun i => (opinionCount c i : ℝ))
  have hstep1 :
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (((n : ℝ) - u) ^ 2 - u * ((n : ℝ) - u) -
          ∑ i : Fin k, (opinionCount c i : ℝ) ^ 2) ≤
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (((n : ℝ) - u) ^ 2 - u * ((n : ℝ) - u) -
          ((n : ℝ) - u) ^ 2 / (k : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfac :
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (((n : ℝ) - u) ^ 2 - u * ((n : ℝ) - u) -
          ((n : ℝ) - u) ^ 2 / (k : ℝ)) =
      -(2 * ((n : ℝ) - u) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((2 - 1 / (k : ℝ)) * u - (1 - 1 / (k : ℝ)) * (n : ℝ)) := by
    field_simp [hn_pos.ne', hn1_pos.ne', hk_pos.ne']
    ring
  refine hstep1.trans ?_
  rw [hfac]
  -- Lower bound on n - u ≥ n / 3
  have hsqrt_eq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
      (n : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := sqrt_mul_log_eq hn
  have hu_le_twothirds : u ≤ 2 / 3 * (n : ℝ) :=
    hu_hi.le.trans (undecidedUpperBound_le_twothirds hn hk hsmall)
  have hnu_ge : (n : ℝ) / 3 ≤ (n : ℝ) - u := by linarith
  have hpref_ge : 2 / (3 * (n : ℝ)) ≤ 2 * ((n : ℝ) - u) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h1 : 2 * ((n : ℝ) / 3) ≤ 2 * ((n : ℝ) - u) := by linarith
    have h2 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) * (n : ℝ) := by nlinarith
    calc 2 / (3 * (n : ℝ))
        = (2 * ((n : ℝ) / 3)) / ((n : ℝ) * (n : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ (2 * ((n : ℝ) - u)) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          div_le_div₀ (by linarith) h1 (by positivity) h2
  -- Lower bound on (2 - 1/k) * u - (1 - 1/k) * n ≥ (3/2) * √(n log n)
  have hthresh_ge : ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) * (n : ℝ) ≤ undecidedThreshold n k := by
    unfold undecidedThreshold
    have h2k1 : 0 < 2 * (k : ℝ) - 1 := by linarith
    have hdiff : ((n : ℝ) / 2 - (n : ℝ) / (4 * (k : ℝ))) -
        ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) * (n : ℝ) =
        (n : ℝ) / (4 * (k : ℝ) * (2 * (k : ℝ) - 1)) := by
      field_simp [hk_pos.ne', h2k1.ne']
      ring
    have hpos1 : 0 ≤ (n : ℝ) / (4 * (k : ℝ) * (2 * (k : ℝ) - 1)) := by positivity
    have hpos2 : 0 ≤ 10 * (n : ℝ) / ((k : ℝ) - 1) ^ 2 := by positivity
    linarith
  have hlin_ge : (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      (2 - 1 / (k : ℝ)) * u - (1 - 1 / (k : ℝ)) * (n : ℝ) := by
    have h2k1 : 0 < 2 * (k : ℝ) - 1 := by linarith
    have hident : (2 - 1 / (k : ℝ)) * u - (1 - 1 / (k : ℝ)) * (n : ℝ) =
        (2 - 1 / (k : ℝ)) * (u - ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) * (n : ℝ)) := by
      field_simp [hk_pos.ne', h2k1.ne']
    rw [hident]
    have hcoef : (3 / 2 : ℝ) ≤ 2 - 1 / (k : ℝ) := by
      have hk2 : (2 : ℝ) ≤ k := by
        have : (10 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hinv : 1 / (k : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      linarith
    have hgap : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        u - ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) * (n : ℝ) := by linarith
    exact mul_le_mul hcoef hgap (Real.sqrt_nonneg _) (by linarith)
  have hprod : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
      (2 * ((n : ℝ) - u) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((2 - 1 / (k : ℝ)) * u - (1 - 1 / (k : ℝ)) * (n : ℝ)) := by
    calc Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
        = (2 / (3 * (n : ℝ))) * ((3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
          rw [hsqrt_eq]; field_simp [hn_pos.ne']
      _ ≤ (2 * ((n : ℝ) - u) / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((2 - 1 / (k : ℝ)) * u - (1 - 1 / (k : ℝ)) * (n : ℝ)) :=
          mul_le_mul hpref_ge hlin_ge (by positivity)
            (div_nonneg (by linarith) (by positivity))
  linarith

/-- **Uniform-over-time Lemma 3.1**: for any `τ ≤ n⁴`, `n ≥ 150`, `k ≥ 10` with
`2641 √(log n / n) ≤ 1/24`, and any initial configuration `c₀` with `u(0) = 0`, the probability
that `u(t)` reaches or exceeds `undecidedUpperBound n k` at any step `t ≤ τ` is at most `n⁻⁴`. -/
theorem undecided_count_upper_bound_all_steps {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 150 ≤ Fintype.card V) {k : ℕ} (hk : 10 ≤ k)
    (hsmall : (20 * 132 + 1 : ℝ) *
      Real.sqrt (Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) ≤ 1 / 24)
    (c₀ : V → Option (Fin k)) (hc₀ : undecidedCount c₀ = 0)
    (τ : ℕ) (hτ : τ ≤ Fintype.card V ^ 4) :
    ((usdProcess V (by omega) k c₀ τ).toOuterMeasure
        {h : Fin τ → (V → Option (Fin k)) |
          ∃ (t : ℕ) (ht : t ≤ τ),
            undecidedUpperBound (Fintype.card V) k ≤
              (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ)}).toReal ≤
      (Fintype.card V : ℝ) ^ (-4 : ℤ) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set ε := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  set r := Real.sqrt (5 : ℝ)
  set a := -undecidedUpperBound n k
  set b := -(undecidedThreshold n k + Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ r ^ 2 := by rw [hr_sq]; norm_num
  have hε_lt_r : ε < r := by
    have hlog_lt_n : Real.log (n : ℝ) < (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hdiv_lt : Real.log (n : ℝ) / (n : ℝ) < 5 := by
      have : Real.log (n : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hlog_lt_n
      linarith
    exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
  have hba : b - a = (20 * 132 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    dsimp only [a, b]; unfold undecidedUpperBound; ring
  have hεℓ : ε * (b - a) = 20 * 132 * Real.log (n : ℝ) := by
    rw [hba]
    dsimp only [ε]
    have hmul : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : Real.log (n : ℝ) / (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) =
          (Real.log (n : ℝ)) ^ 2 := by field_simp [hn_pos.ne']
      rw [harg, Real.sqrt_sq hlog_pos.le]
    linarith
  have hratio_eq : ε * (b - a) / (132 * r ^ 2) = 4 * Real.log (n : ℝ) := by
    rw [hεℓ, hr_sq]; ring
  have hscale : r ^ 2 ≤ ε * (b - a) / (132 * Real.log (r / ε)) := by
    have hlog_rε_pos : 0 < Real.log (r / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt_r)
    have hlog_rε_le : Real.log (r / ε) ≤ Real.log (n : ℝ) := by
      have hdiv_le : r / ε ≤ (n : ℝ) := by
        have hn150 : (150 : ℝ) ≤ n := by exact_mod_cast hn
        have hsq_le : (r / ε) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [div_pow, hr_sq, show ε ^ 2 = Real.log (n : ℝ) / (n : ℝ) from
            Real.sq_sqrt (by positivity), div_div_eq_mul_div, div_le_iff₀ hlog_pos]
          nlinarith
        nlinarith [div_nonneg hr_pos.le hε_pos.le]
      exact Real.log_le_log (div_pos hr_pos hε_pos) hdiv_le
    rw [hr_sq, hεℓ, le_div_iff₀ (by positivity)]
    linarith
  have hτ_le : (τ : ℝ) ≤ Real.exp (ε * (b - a) / (132 * r ^ 2)) := by
    rw [hratio_eq]
    have hexp : Real.exp (4 * Real.log (n : ℝ)) = (n : ℝ) ^ 4 := by
      rw [show (4 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 4) by
        rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    rw [hexp]
    exact_mod_cast hτ
  let X : ∀ t : ℕ, (Fin t → (V → Option (Fin k))) → ℝ :=
    fun t h => -(undecidedCount (trajState c₀ t h) : ℝ)
  have hX0 : b ≤ X 0 Fin.elim0 := by
    dsimp only [X, b]
    rw [trajState_zero, hc₀, Nat.cast_zero, neg_zero]
    unfold undecidedThreshold
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h1 : (n : ℝ) / (4 * (k : ℝ)) ≤ (n : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have h2 : 0 ≤ 10 * (n : ℝ) / ((k : ℝ) - 1) ^ 2 := by positivity
    have h3 : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_nonneg _
    linarith
  have hdrift : ∀ t, t < τ → ∀ h ∈ (seqProcess (chainStep (usdChain V (by omega) k) c₀) t).support,
      a < X t h → X t h < b →
        ε ≤ ∑' x : V → Option (Fin k),
          (chainStep (usdChain V (by omega) k) c₀ t h x).toReal *
            (X (t + 1) (Fin.snoc h x) - X t h) := by
    intro t _ h _ ha hb
    dsimp only [X, a, b] at ha hb ⊢
    have hu_lo : undecidedThreshold n k + Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) <
        (undecidedCount (trajState c₀ t h) : ℝ) := by linarith
    have hu_hi : (undecidedCount (trajState c₀ t h) : ℝ) < undecidedUpperBound n k := by linarith
    have hd := undecided_expected_drift_le hn hk hsmall (trajState c₀ t h) hu_lo hu_hi
    have hneg :
        (∑' x : V → Option (Fin k),
          (usdChain V (by omega) k (trajState c₀ t h) x).toReal *
            (-(undecidedCount (trajState c₀ (t + 1) (Fin.snoc h x)) : ℝ) -
              -(undecidedCount (trajState c₀ t h) : ℝ))) =
        -(∑' x : V → Option (Fin k),
          (usdChain V (by omega) k (trajState c₀ t h) x).toReal *
            ((undecidedCount x : ℝ) - (undecidedCount (trajState c₀ t h) : ℝ))) := by
      rw [← tsum_neg]
      refine tsum_congr fun x => ?_
      rw [trajState_snoc]; ring
    rw [chainStep_eq, hneg]
    linarith
  have htail : ∀ t, t < τ → ∀ h ∈ (seqProcess (chainStep (usdChain V (by omega) k) c₀) t).support,
      ∀ j : ℕ,
        ((chainStep (usdChain V (by omega) k) c₀ t h).toOuterMeasure
          {x | (j : ℝ) * r ≤ |X (t + 1) (Fin.snoc h x) - X t h|}).toReal ≤
          Real.exp (-(j : ℝ)) := by
    intro t _ h _ j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [Nat.cast_zero, neg_zero, Real.exp_zero]
      exact toOuterMeasure_toReal_le_one _ _
    · have hdisj : Disjoint
          {x : V → Option (Fin k) | (j : ℝ) * r ≤ |X (t + 1) (Fin.snoc h x) - X t h|}
          (chainStep (usdChain V (by omega) k) c₀ t h).support := by
        rw [Set.disjoint_left]
        intro x hx hsupp
        rw [chainStep_eq] at hsupp
        simp only [Set.mem_ofPred_eq, X, trajState_snoc] at hx
        have habs : |-(undecidedCount x : ℝ) - -(undecidedCount (trajState c₀ t h) : ℝ)| ≤ 2 := by
          have h1 := abs_undecidedCount_sub_le_two (by omega) (trajState c₀ t h) hsupp
          simpa only [neg_sub_neg, abs_sub_comm] using h1
        have hr_gt2 : (2 : ℝ) < r := by
          have : (2 : ℝ) ^ 2 < 5 := by norm_num
          exact lt_of_eq_of_lt (Real.sqrt_sq (by norm_num)).symm
            (Real.sqrt_lt_sqrt (by norm_num) this)
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
      rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr hdisj.symm, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  have how := oliveto_witt_negative_drift_sharp (chainStep (usdChain V (by omega) k) c₀) X
    hε_pos hr_pos hε_lt_r hr1 hscale hX0 τ hτ_le hdrift htail
  have hev : {h : Fin τ → (V → Option (Fin k)) |
        ∃ (t : ℕ) (ht : t ≤ τ),
          undecidedUpperBound n k ≤ (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ)} =
      {h : Fin τ → (V → Option (Fin k)) |
        ∃ (t : ℕ) (ht : t ≤ τ), X t (Fin.take t ht h) ≤ a} := by
    ext h
    simp only [Set.mem_ofPred_eq, X, a, neg_le_neg_iff]
  rw [usdProcess_eq_protocolProcess, protocolProcess_eq_seqProcess, hev]
  refine how.trans ?_
  have h10 : 10 * ε * (b - a) / (132 * r ^ 2) = 40 * Real.log (n : ℝ) := by
    have h1 : 10 * ε * (b - a) / (132 * r ^ 2) = 10 * (ε * (b - a) / (132 * r ^ 2)) := by ring
    rw [h1, hratio_eq]; ring
  rw [h10]
  have h40 : (40 : ℝ) ≤ Real.exp (36 * Real.log (n : ℝ)) := by
    have h1 : (40 : ℝ) ≤ 36 * Real.log (n : ℝ) + 1 := by linarith
    exact h1.trans (by linarith [Real.add_one_le_exp (36 * Real.log (n : ℝ))])
  calc 40 * Real.exp (-(40 * Real.log (n : ℝ)))
      ≤ Real.exp (36 * Real.log (n : ℝ)) * Real.exp (-(40 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right h40 (Real.exp_pos _).le
    _ = Real.exp (-4 * Real.log (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ = (n : ℝ) ^ (-4 : ℤ) := by
        rw [show (-4 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (-4 : ℤ)) by
          rw [Real.log_zpow]; norm_num]
        exact Real.exp_log (zpow_pos hn_pos (-4 : ℤ))

/-- **Lemma 3.1** (`arXiv:2505.02765`):
for any `τ ≤ n⁴` and any initial configuration `c₀` with `u(0) = 0` (under the standing regime
`n ≥ 150`, `k ≥ 10`, `2641 √(log n / n) ≤ 1/24`), with probability at least `1 - n⁻⁴`,
`u(τ) ≤ n/2 - n/(4k) + 10n/(k-1)² + (20 * 132 + 1) √(n log n)`. -/
theorem lemma_stableu {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 150 ≤ Fintype.card V) {k : ℕ} (hk : 10 ≤ k)
    (hsmall : (20 * 132 + 1 : ℝ) *
      Real.sqrt (Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ)) ≤ 1 / 24)
    (c₀ : V → Option (Fin k)) (hc₀ : undecidedCount c₀ = 0)
    (τ : ℕ) (hτ : τ ≤ Fintype.card V ^ 4) :
    1 - (Fintype.card V : ℝ) ^ (-4 : ℤ) ≤
      ((usdProcess V (by omega) k c₀ τ).toOuterMeasure
        {h | (undecidedCount (trajState c₀ τ h) : ℝ) ≤
          undecidedUpperBound (Fintype.card V) k}).toReal := by
  set Good : Set (Fin τ → (V → Option (Fin k))) :=
    {h | (undecidedCount (trajState c₀ τ h) : ℝ) ≤ undecidedUpperBound (Fintype.card V) k}
  have hcompl := toOuterMeasure_toReal_add_compl (usdProcess V (by omega) k c₀ τ) Good
  suffices hbad :
      ((usdProcess V (by omega) k c₀ τ).toOuterMeasure Goodᶜ).toReal ≤
        (Fintype.card V : ℝ) ^ (-4 : ℤ) by linarith
  refine (toOuterMeasure_toReal_mono _ ?_).trans
    (undecided_count_upper_bound_all_steps hn hk hsmall c₀ hc₀ τ hτ)
  intro h hh
  simp only [Set.mem_compl_iff, Good, Set.mem_ofPred_eq, not_le] at hh
  refine ⟨τ, le_rfl, ?_⟩
  have hself : Fin.take τ le_rfl h = h := funext fun _ => rfl
  rw [hself]
  exact hh.le

end Papers.arxiv_2505_02765
