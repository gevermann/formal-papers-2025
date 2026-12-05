module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kateryna Akbash, Ivan Matsak, "On
   asymptotic behavior of almost surely extreme values of independent random variables",
   arXiv:2503.20487, https://arxiv.org/abs/2503.20487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20487/README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2503_20487.Defs
public import Papers.arxiv_2503_20487.LowerAsymptotics
public import Papers.arxiv_2503_20487.RecordHits
public import Papers.arxiv_2503_20487.UpperAsymptotics

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Poisson and Double-Logarithmic Step-Hazard Examples (Section 5, Examples 1–2)

This module formalizes Examples 1 and 2 from Section 5 of K. Akbash and I. Matsak
(`arXiv:2503.20487v1`), under standard Lean axioms:

1. **Poisson distribution (`Po(r)`, $r > 0$)**: strict monotonicity of `stepLogTail Po(r)` on
   `[1, ∞)`, repaired Stirling expansion of `cumLogTail Po(r) n` (`+ r` vs. `- r`, with a
   counterexample showing the `- r` remainder tends to `2 * r ≠ 0`), `stepLogTail` and second-order
   `charLevel` asymptotics, and almost-sure extremal laws (`limsup = 2`, `liminf = -1`, and
   recurrence of `a_n + l` for `l ∈ {-1, 0, 1, 2}`).
2. **Double-logarithmic step hazard (`r(n) = (C + o(1)) * log (log n)`, `0 < C < 1`)**: for
   `m = min {l ≥ 1 : l * C > 1} = ⌊1 / C⌋₊ + 1`, convergence at `j = m`, divergence at `j = m - 1`
   and `liminf = -m` under `(m - 1) * C < 1` (witnessed at `C = 2 / 3`), and a boundary
   counterexample at `C = 1 / 2` (`m = 3`, `(m - 1) * C = 1`) where `liminf = -2 ≠ -3` a.s.

## Main declarations

* `Papers.arxiv_2503_20487.poissonMeasure_singleton_ne_zero`,
  `Papers.arxiv_2503_20487.strictMonoOn_stepLogTail_poissonMeasure`,
  `Papers.arxiv_2503_20487.monotone_stepLogTail_poissonMeasure`,
  `Papers.arxiv_2503_20487.tendsto_cumLogTail_poissonMeasure_stirling`,
  `Papers.arxiv_2503_20487.example1_cumLogTail_sign_counterexample`,
  `Papers.arxiv_2503_20487.example1_stepLogTail_asymptotic`,
  `Papers.arxiv_2503_20487.example1_charLevel_asymptotic`,
  `Papers.arxiv_2503_20487.example1_poisson_extremal_laws`,
  `Papers.arxiv_2503_20487.example1_poisson_concrete_witness`.
* `Papers.arxiv_2503_20487.example2Threshold`,
  `Papers.arxiv_2503_20487.isLeast_example2Threshold`,
  `Papers.arxiv_2503_20487.two_le_example2Threshold`,
  `Papers.arxiv_2503_20487.example2_series_converges`,
  `Papers.arxiv_2503_20487.example2_series_diverges_of_lt_one`,
  `Papers.arxiv_2503_20487.example2_repaired`,
  `Papers.arxiv_2503_20487.example2_repaired_concrete_witness`,
  `Papers.arxiv_2503_20487.example2_boundary_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2503.20487v1`):
  - Section 5, lines 943–983 (Examples 1–2): `tendsto_cumLogTail_poissonMeasure_stirling`,
    `example1_cumLogTail_sign_counterexample`, `example1_stepLogTail_asymptotic`,
    `example1_charLevel_asymptotic`, `example1_poisson_extremal_laws`,
    `example1_poisson_concrete_witness`, `example2Threshold`, `example2_repaired`,
    `example2_repaired_concrete_witness`, `example2_boundary_counterexample`.

## Formalization Notes

* Section 5, Example 1 (line 947 of `arXiv:2503.20487v1`): Stirling expansion of $R(n)$ has
  $+\lambda$ rather than $-\lambda$ (`tendsto_cumLogTail_poissonMeasure_stirling`,
  `example1_cumLogTail_sign_counterexample`).
* Section 5, Example 2 (lines 977–982 of `arXiv:2503.20487v1`): at $(m - 1) C = 1$ ($C = 1 / 2$,
  $m = 3$), the $j = 2$ series can converge and give $\liminf = -2 \ne -3$ a.s.
  (`example2_boundary_counterexample`); adding $(m - 1) C < 1$ gives `example2_repaired`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2503_20487

/-! ### Elementary Iterated-Logarithm and Bertrand Series Helpers -/

section AnalyticHelpers

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
    _ ≤ 2 * 2 := mul_self_le_mul_self (Real.exp_nonneg _) hexp_half
    _ = 4 := by norm_num

private lemma one_lt_log_of_five_le {x : ℝ} (hx : 5 ≤ x) : 1 < Real.log x := by
  have hexp : Real.exp 1 < x := lt_of_le_of_lt exp_one_le_four (by linarith)
  rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by linarith)]

private lemma one_lt_log_nat {m : ℕ} (hm : 5 ≤ m) : 1 < Real.log (m : ℝ) :=
  one_lt_log_of_five_le (Nat.ofNat_le_cast.mpr hm)

private lemma log_sub_log_le_sub {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) :
    Real.log y - Real.log x ≤ y - x := by
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hy : 0 < y := hx.trans_le hxy
  have hle := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hle
  have hsub : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
  linarith [div_le_self (sub_nonneg.mpr hxy) hx1]

private lemma log_le_two_mul_sqrt_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h; linarith

private lemma tendsto_log_div_self_atTop : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    calc Real.log x / x ≤ (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hx.le]
          exact div_le_div_of_nonneg_right (log_le_two_mul_sqrt_pos hx) hx.le
      _ = 2 / Real.sqrt x := by field_simp [hsx.ne']

private lemma tendsto_sq_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
  have h := (((tendsto_log_div_self_atTop.comp Real.tendsto_sqrt_atTop).pow 2).const_mul 4)
  refine (h.congr' ?_).trans (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  dsimp only [Function.comp_def]
  rw [Real.log_sqrt hx.le, div_pow]
  calc 4 * ((Real.log x / 2) ^ 2 / Real.sqrt x ^ 2)
      = (Real.log x) ^ 2 / (Real.sqrt x ^ 2) := by field_simp [hsx.ne']; ring
    _ = (Real.log x) ^ 2 / x := by rw [hsq]

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log2_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_log3_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log2_nat_atTop

private lemma tendsto_div_one_of_sub_div_zero {f g : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ ↦ (f n - g n) / g n) atTop (𝓝 0))
    (hg : ∀ᶠ n : ℕ in atTop, g n ≠ 0) :
    Tendsto (fun n : ℕ ↦ f n / g n) atTop (𝓝 1) := by
  refine ((h.add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_).trans (by norm_num)
  filter_upwards [hg] with n hgn; field_simp [hgn]; ring

private lemma summable_one_div_nat_mul_log_rpow_iff {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ β)) ↔ 1 < β := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ β)
  have hg_nn : 0 ≤ᶠ[atTop] g := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    have hlog := zero_lt_one.trans (one_lt_log_nat hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [g]; positivity
  have hg_anti : ∀ᶠ n in atTop, g (n + 1) ≤ g n := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_n := zero_lt_one.trans (one_lt_log_nat hn)
    have hrpow_le : (Real.log (n : ℝ)) ^ β ≤ (Real.log ((n + 1 : ℕ) : ℝ)) ^ β :=
      Real.rpow_le_rpow hlog_n.le (Real.log_le_log hn_pos (Nat.cast_le.mpr (Nat.le_succ n))) hβ.le
    exact one_div_le_one_div_of_le (mul_pos hn_pos (Real.rpow_pos_of_pos hlog_n β))
      (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ n)) hrpow_le (by positivity) (by positivity))
  rw [← summable_condensed_iff_of_eventually_nonneg hg_nn hg_anti]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < ((Real.log 2) ^ β)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hlog2_pos β)
  have hcongr : (fun k : ℕ ↦ (2 : ℝ) ^ k * g (2 ^ k)) =ᶠ[atTop]
      fun k : ℕ ↦ ((Real.log 2) ^ β)⁻¹ * ((k : ℝ) ^ β)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp only [g]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.mul_rpow hk_pos.le hlog2_pos.le]
    field_simp [pow_ne_zero k two_ne_zero, (Real.rpow_pos_of_pos hlog2_pos β).ne',
      (Real.rpow_pos_of_pos hk_pos β).ne']
  rw [summable_congr_atTop hcongr, summable_mul_left_iff hc_pos.ne', Real.summable_nat_rpow_inv]

end AnalyticHelpers

/-! ### 1. Poisson Distribution: Repaired Stirling Hazard, Quantiles, and Extremal Laws -/

section Example1Poisson

/-- Every atom `{i}` has nonzero mass under `Po(r)` whenever `0 < r`. -/
theorem poissonMeasure_singleton_ne_zero {r : ℝ≥0} (hr : 0 < r) (i : ℕ) : Po(r) {i} ≠ 0 := by
  intro h; have hp := poissonMeasure_real_singleton_pos i hr; simp [measureReal_def, h] at hp

private lemma poissonMeasure_real_Ici_eq_one_sub_sum (r : ℝ≥0) (m : ℕ) :
    Po(r).real (Set.Ici m) = 1 - ∑ i ∈ Finset.range m, Po(r).real {i} := by
  induction m with
  | zero => simp [probReal_univ]
  | succ m ih =>
    have hstep := measureReal_Ici_eq_add_succ Po(r) m
    rw [Finset.sum_range_succ]; linarith

private lemma hasSum_poissonMeasure_tail (r : ℝ≥0) (m : ℕ) :
    HasSum (fun k : ℕ ↦ Po(r).real {k + m}) (Po(r).real (Set.Ici m)) := by
  have h1 : HasSum (fun i : ℕ ↦ Po(r).real {i})
      ((1 - ∑ i ∈ Finset.range m, Po(r).real {i}) + ∑ i ∈ Finset.range m, Po(r).real {i}) := by
    rw [sub_add_cancel]
    simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  rw [poissonMeasure_real_Ici_eq_one_sub_sum]
  exact (hasSum_nat_add_iff m).mpr h1

private lemma poissonMeasure_real_singleton_succ (r : ℝ≥0) (j : ℕ) :
    Po(r).real {j + 1} = Po(r).real {j} * ((r : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, pow_succ,
    Nat.factorial_succ, Nat.cast_mul]
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hjf : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj1, hjf]

/-- Strict monotonicity of the Poisson step log-tail hazard `stepLogTail Po(r)` on `Set.Ici 1`
for every positive rate `0 < r`. -/
theorem strictMonoOn_stepLogTail_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    StrictMonoOn (stepLogTail Po(r)) (Set.Ici 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hpos := poissonMeasure_singleton_ne_zero hr
  have hlt_succ : ∀ m : ℕ, stepLogTail Po(r) (m + 1) < stepLogTail Po(r) (m + 2) := fun m ↦ by
    let p : ℕ → ℝ := fun i ↦ Po(r).real {i}
    let S : ℕ → ℝ := fun i ↦ Po(r).real (Set.Ici i)
    have hS_pos : ∀ i : ℕ, 0 < S i := fun i ↦ measureReal_Ici_pos hpos i
    have hp_pos : ∀ i : ℕ, 0 < p i := fun i ↦ poissonMeasure_real_singleton_pos i hr
    let f : ℕ → ℝ := fun k ↦ p (m + 1) * p (k + (m + 1)) - p m * p (k + (m + 2))
    have hsum : HasSum f (p (m + 1) * S (m + 1) - p m * S (m + 2)) :=
      ((hasSum_poissonMeasure_tail r (m + 1)).mul_left (p (m + 1))).sub
        ((hasSum_poissonMeasure_tail r (m + 2)).mul_left (p m))
    have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by
      have hfac : f k = p m * p (k + (m + 1)) *
          ((r : ℝ) / ((m + 1 : ℕ) : ℝ) - (r : ℝ) / (((k + (m + 1)) + 1 : ℕ) : ℝ)) := by
        dsimp only [f, p]
        rw [show k + (m + 2) = (k + (m + 1)) + 1 by omega, poissonMeasure_real_singleton_succ r m,
          poissonMeasure_real_singleton_succ r (k + (m + 1))]
        ring
      rw [hfac]
      exact mul_pos (mul_pos (hp_pos m) (hp_pos (k + (m + 1))))
        (sub_pos.mpr (div_lt_div_of_pos_left hr_pos (by positivity)
          (by exact_mod_cast (by omega : m + 1 < (k + (m + 1)) + 1))))
    have hdet_pos : 0 < p (m + 1) * S (m + 1) - p m * S (m + 2) :=
      (hf_pos 0).trans_le (le_hasSum hsum 0 fun k _ ↦ (hf_pos k).le)
    have hSm : S m = p m + S (m + 1) := measureReal_Ici_eq_add_succ Po(r) m
    have hSm1 : S (m + 1) = p (m + 1) + S (m + 2) := measureReal_Ici_eq_add_succ Po(r) (m + 1)
    have hsq_id : S (m + 1) * S (m + 1) - S m * S (m + 2) =
        p (m + 1) * S (m + 1) - p m * S (m + 2) := by
      nth_rw 2 [hSm1]; rw [hSm]; ring
    have hdiv_lt : S m / S (m + 1) < S (m + 1) / S (m + 2) :=
      (div_lt_div_iff₀ (hS_pos (m + 1)) (hS_pos (m + 2))).mpr (by linarith)
    have hstep_eq : ∀ j : ℕ, stepLogTail Po(r) (j + 1) = Real.log (S j / S (j + 1)) := fun j ↦ by
      rw [stepLogTail_def, cumLogTail_def, cumLogTail_def, Nat.add_sub_cancel,
        Real.log_div (hS_pos j).ne' (hS_pos (j + 1)).ne']
      ring
    rw [hstep_eq m, hstep_eq (m + 1)]
    exact Real.log_lt_log (div_pos (hS_pos m) (hS_pos (m + 1))) hdiv_lt
  have hstrict : StrictMono (fun m : ℕ ↦ stepLogTail Po(r) (m + 1)) :=
    strictMono_nat_of_lt_succ hlt_succ
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have hlt : stepLogTail Po(r) ((a - 1) + 1) < stepLogTail Po(r) ((b - 1) + 1) :=
    hstrict (by omega)
  rwa [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1] at hlt

/-- Global monotonicity of `stepLogTail Po(r)` on `ℕ` for every positive rate `0 < r`. -/
theorem monotone_stepLogTail_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    Monotone (stepLogTail Po(r)) :=
  (monotone_stepLogTail_iff_monotoneOn (poissonMeasure_singleton_ne_zero hr)).mpr
    (strictMonoOn_stepLogTail_poissonMeasure hr).monotoneOn

private lemma poissonMeasure_tail_bounds {r : ℝ≥0} (hr : 0 < r) {n : ℕ}
    (hn : (r : ℝ) < ((n + 1 : ℕ) : ℝ)) :
    Po(r).real {n} ≤ Po(r).real (Set.Ici n) ∧
      Po(r).real (Set.Ici n) ≤ Po(r).real {n} * (1 - (r : ℝ) / ((n + 1 : ℕ) : ℝ))⁻¹ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  refine ⟨by rw [measureReal_Ici_eq_add_succ Po(r) n]
             linarith [measureReal_nonneg (μ := Po(r)) (s := Set.Ici (n + 1))], ?_⟩
  set q : ℝ := (r : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hq_pos : 0 < q := div_pos hr_pos (by positivity)
  have hq_lt1 : q < 1 := (div_lt_one (by positivity)).mpr hn
  refine hasSum_le (fun k ↦ ?_) (hasSum_poissonMeasure_tail r n)
    ((hasSum_geometric_of_lt_one hq_pos.le hq_lt1).mul_left (Po(r).real {n}))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega, poissonMeasure_real_singleton_succ r (k + n),
      pow_succ, ← mul_assoc]
    exact mul_le_mul ih (div_le_div_of_nonneg_left hr_pos.le (by positivity)
      (by exact_mod_cast (by omega : n + 1 ≤ k + n + 1))) (by positivity) (by positivity)

private lemma tendsto_log_tail_div_singleton_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.log (Po(r).real (Set.Ici n) / Po(r).real {n})) atTop (𝓝 0) := by
  have hupp : Tendsto (fun n : ℕ ↦ (1 - (r : ℝ) / ((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (r : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa only [sub_zero, inv_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).inv₀ (by norm_num)
  have hrat : Tendsto (fun n : ℕ ↦ Po(r).real (Set.Ici n) / Po(r).real {n}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (r : ℝ)] with n hn
      exact (one_le_div (poissonMeasure_real_singleton_pos n hr)).mpr
        (poissonMeasure_tail_bounds hr (hn.trans (by exact_mod_cast Nat.lt_succ_self n))).1
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (r : ℝ)] with n hn
      have hb := (poissonMeasure_tail_bounds hr
        (hn.trans (by exact_mod_cast Nat.lt_succ_self n))).2
      exact (div_le_iff₀ (poissonMeasure_real_singleton_pos n hr)).mpr (by linarith [hb])
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hrat

/-- Repaired Stirling asymptotic expansion of the Poisson cumulative log-tail hazard
`cumLogTail Po(r) n`:
`cumLogTail Po(r) n = (n + 1 / 2) * log n - n * (log r + 1) + (1 / 2) * log (2 * π) + r + o(1)`
(with `+ r` rather than `- r`). -/
theorem tendsto_cumLogTail_poissonMeasure_stirling {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ cumLogTail Po(r) n -
      (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) * (Real.log (r : ℝ) + 1) +
        (1 / 2) * Real.log (2 * Real.pi) + (r : ℝ))) atTop (𝓝 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hpos := poissonMeasure_singleton_ne_zero hr
  have hlog_stirling :
      Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n) - (1 / 2) * Real.log Real.pi)
        atTop (𝓝 0) := by
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hlim : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n)) atTop
        (𝓝 ((1 / 2) * Real.log Real.pi)) := by
      have hval : Real.log (Real.sqrt Real.pi) = (1 / 2) * Real.log Real.pi := by
        rw [Real.log_sqrt Real.pi_pos.le]; ring
      simpa only [Function.comp_def, hval] using
        (Real.continuousAt_log hsqrt_ne).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
    simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := (1 / 2) * Real.log Real.pi))
  refine ((hlog_stirling.sub (tendsto_log_tail_div_singleton_poissonMeasure hr)).congr' ?_).trans
    (by simp)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hS_pos : 0 < Po(r).real (Set.Ici n) := measureReal_Ici_pos hpos n
  have hp_pos : 0 < Po(r).real {n} := poissonMeasure_real_singleton_pos n hr
  have hcum : cumLogTail Po(r) n = -Real.log (Po(r).real {n}) -
      Real.log (Po(r).real (Set.Ici n) / Po(r).real {n}) := by
    rw [cumLogTail_def, Real.log_div hS_pos.ne' hp_pos.ne']; ring
  have hlog_p : -Real.log (Po(r).real {n}) =
      (r : ℝ) - (n : ℝ) * Real.log (r : ℝ) + Real.log ((n ! : ℕ) : ℝ) := by
    rw [poissonMeasure_real_singleton,
      Real.log_div (mul_pos (Real.exp_pos _) (pow_pos hr_pos n)).ne' (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hr_pos n).ne', Real.log_exp, Real.log_pow]
    ring
  have hstir := Stirling.log_stirlingSeq_formula n
  rw [Real.log_mul two_ne_zero hn_pos.ne',
    Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hstir
  rw [hcum, hlog_p, Real.log_mul two_ne_zero Real.pi_pos.ne']
  linarith

/-- Sign-discrepancy witness for `Po(r)` (`0 < r`): the Stirling formula printed with `- r` in place
of `+ r` differs from `cumLogTail Po(r) n` by a sequence converging to `2 * (r : ℝ) ≠ 0`, and hence
does not have `o(1)` remainder. -/
theorem example1_cumLogTail_sign_counterexample {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ cumLogTail Po(r) n -
      (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) * (Real.log (r : ℝ) + 1) +
        (1 / 2) * Real.log (2 * Real.pi) - (r : ℝ))) atTop (𝓝 (2 * (r : ℝ))) ∧
    2 * (r : ℝ) ≠ 0 ∧
    ¬ Tendsto (fun n : ℕ ↦ cumLogTail Po(r) n -
      (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) * (Real.log (r : ℝ) + 1) +
        (1 / 2) * Real.log (2 * Real.pi) - (r : ℝ))) atTop (𝓝 0) := by
  have h2r_ne : 2 * (r : ℝ) ≠ 0 := by linarith [NNReal.coe_pos.mpr hr]
  have hlim : Tendsto (fun n : ℕ ↦ cumLogTail Po(r) n -
      (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) * (Real.log (r : ℝ) + 1) +
        (1 / 2) * Real.log (2 * Real.pi) - (r : ℝ))) atTop (𝓝 (2 * (r : ℝ))) := by
    have hadd := (tendsto_cumLogTail_poissonMeasure_stirling hr).add
      (tendsto_const_nhds (x := 2 * (r : ℝ)))
    rw [zero_add] at hadd
    exact hadd.congr fun _ ↦ by ring
  exact ⟨hlim, h2r_ne, fun h0 ↦ h2r_ne (tendsto_nhds_unique hlim h0)⟩

/-- Step log-tail asymptotic for `Po(r)` (`0 < r`):
`stepLogTail Po(r) n - (log n - log r) → 0`, `|stepLogTail Po(r) n - log n|` is eventually bounded,
and `stepLogTail Po(r)` diverges to `+∞`. -/
theorem example1_stepLogTail_asymptotic {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ stepLogTail Po(r) n - (Real.log (n : ℝ) - Real.log (r : ℝ)))
      atTop (𝓝 0) ∧
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |stepLogTail Po(r) n - Real.log (n : ℝ)| ≤ C) ∧
    Tendsto (stepLogTail Po(r)) atTop atTop := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hpos := poissonMeasure_singleton_ne_zero hr
  have hlog_ratio := tendsto_log_tail_div_singleton_poissonMeasure hr
  have hshift : Tendsto (fun n : ℕ ↦
      stepLogTail Po(r) (n + 1) - (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (r : ℝ)))
        atTop (𝓝 0) := by
    have hdiff := hlog_ratio.sub (hlog_ratio.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    have hSn : 0 < Po(r).real (Set.Ici n) := measureReal_Ici_pos hpos n
    have hSn1 : 0 < Po(r).real (Set.Ici (n + 1)) := measureReal_Ici_pos hpos (n + 1)
    have hpn : 0 < Po(r).real {n} := poissonMeasure_real_singleton_pos n hr
    have hpn1 : 0 < Po(r).real {n + 1} := poissonMeasure_real_singleton_pos (n + 1) hr
    have hlog_pn1 : Real.log (Po(r).real {n + 1}) =
        Real.log (Po(r).real {n}) + Real.log (r : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [poissonMeasure_real_singleton_succ r n,
        Real.log_mul hpn.ne' (div_pos hr_pos (by positivity)).ne',
        Real.log_div hr_pos.ne' (by positivity)]
      ring
    dsimp only [Function.comp_def]
    rw [stepLogTail_def, cumLogTail_def, cumLogTail_def, Nat.add_sub_cancel,
      Real.log_div hSn.ne' hpn.ne', Real.log_div hSn1.ne' hpn1.ne', hlog_pn1]
    ring
  have hlim := (tendsto_add_atTop_iff_nat
    (f := fun n : ℕ ↦ stepLogTail Po(r) n - (Real.log (n : ℝ) - Real.log (r : ℝ))) 1).mp hshift
  refine ⟨hlim, ⟨|Real.log (r : ℝ)| + 1, ?_⟩, ?_⟩
  · filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    have htri := abs_add_le
      (stepLogTail Po(r) n - (Real.log (n : ℝ) - Real.log (r : ℝ))) (-Real.log (r : ℝ))
    rw [abs_neg, show stepLogTail Po(r) n - (Real.log (n : ℝ) - Real.log (r : ℝ)) +
      -Real.log (r : ℝ) = stepLogTail Po(r) n - Real.log (n : ℝ) by ring] at htri
    linarith
  · exact (tendsto_log_nat_atTop.atTop_add
      (hlim.sub (tendsto_const_nhds (x := Real.log (r : ℝ))))).congr fun _ ↦ by ring

/-- Second-order quantile asymptotic for `charLevel Po(r) n` (`0 < r`):
`((charLevel Po(r) n * log (log n) / log n - 1) * log (log n)) - (log (log (log n)) + log r + 1)`
converges to `0` as `n → ∞`. -/
theorem example1_charLevel_asymptotic {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      (((charLevel Po(r) n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) - 1) *
        Real.log (Real.log (n : ℝ))) -
      (Real.log (Real.log (Real.log (n : ℝ))) + Real.log (r : ℝ) + 1)) atTop (𝓝 0) := by
  have hpos := poissonMeasure_singleton_ne_zero hr
  let k : ℕ → ℕ := charLevel Po(r)
  have hk_top : Tendsto k atTop atTop := tendsto_charLevel_atTop hpos
  set c_r : ℝ := Real.log (r : ℝ) + 1
  let R : ℕ → ℝ := cumLogTail Po(r)
  let δ : ℕ → ℝ := fun m ↦ R m / (m : ℝ) - (Real.log (m : ℝ) - c_r)
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    set C₀ : ℝ := (1 / 2) * Real.log (2 * Real.pi) + (r : ℝ)
    have hdiv_m : Tendsto (fun m : ℕ ↦
        (R m - (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) * c_r + C₀)) / (m : ℝ))
          atTop (𝓝 0) :=
      ((tendsto_cumLogTail_poissonMeasure_stirling hr).div_atTop
        tendsto_natCast_atTop_atTop).congr fun m ↦ by dsimp only [R, c_r, C₀]; ring
    have hhalf_log : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (Real.log (m : ℝ) / (m : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_log_div_self_atTop.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2)
    have hconst_m : Tendsto (fun m : ℕ ↦ C₀ / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine ((hdiv_m.add (hhalf_log.add hconst_m)).congr' ?_).trans (by simp)
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
    dsimp only [δ]; field_simp [hm_ne]; ring
  have hstep_div_log :
      Tendsto (fun m : ℕ ↦ stepLogTail Po(r) (m + 1) / Real.log (m : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦
        (stepLogTail Po(r) (m + 1) - (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (r : ℝ))) /
          Real.log (m : ℝ)) atTop (𝓝 0) :=
      (((example1_stepLogTail_asymptotic hr).1).comp (tendsto_add_atTop_nat 1)).div_atTop
        tendsto_log_nat_atTop
    have h2 : Tendsto (fun m : ℕ ↦
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat_atTop) ?_ ?_
      · filter_upwards [eventually_ge_atTop 5] with m hm5
        exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (Nat.cast_le.mpr (Nat.le_succ m)))) (zero_lt_one.trans (one_lt_log_nat hm5)).le
      · filter_upwards [eventually_ge_atTop 5] with m hm5
        have hdiff := log_sub_log_le_sub (Nat.one_le_cast.mpr (by omega))
          (Nat.cast_le (α := ℝ).mpr (Nat.le_succ m))
        have hdiff' : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 := by
          push_cast at hdiff ⊢; linarith
        exact div_le_div_of_nonneg_right hdiff' (zero_lt_one.trans (one_lt_log_nat hm5)).le
    have h3 : Tendsto (fun m : ℕ ↦ Real.log (r : ℝ) / Real.log (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    refine ((((h1.add h2).sub h3).add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_).trans
      (by norm_num)
    filter_upwards [eventually_ge_atTop 5] with m hm5
    have hlog_ne := (zero_lt_one.trans (one_lt_log_nat hm5)).ne'
    field_simp [hlog_ne]; ring
  have hR_div_mlog : Tendsto (fun m : ℕ ↦ R m / ((m : ℝ) * Real.log (m : ℝ))) atTop (𝓝 1) := by
    have h1 := (hδ_zero.sub (tendsto_const_nhds (x := c_r))).div_atTop tendsto_log_nat_atTop
    refine ((h1.add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_).trans (by norm_num)
    filter_upwards [eventually_ge_atTop 5] with m hm5
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hlog_ne := (zero_lt_one.trans (one_lt_log_nat hm5)).ne'
    dsimp only [δ]; field_simp [hm_ne, hlog_ne]; ring
  have hstep_div_R : Tendsto (fun m : ℕ ↦ stepLogTail Po(r) (m + 1) / R m) atTop (𝓝 0) := by
    have hprod := (hstep_div_log.div hR_div_mlog one_ne_zero).div_atTop tendsto_natCast_atTop_atTop
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 5,
      hR_div_mlog.eventually_ne one_ne_zero] with m hm5 hR_ratio_ne
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hlog_ne := (zero_lt_one.trans (one_lt_log_nat hm5)).ne'
    have hRm_ne : R m ≠ 0 := fun h0 ↦ by simp [h0] at hR_ratio_ne
    dsimp only [Pi.div_apply]; field_simp [hm_ne, hlog_ne, hRm_ne]
  have hbounds : ∀ᶠ n : ℕ in atTop,
      R (k n) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) < R (k n) + stepLogTail Po(r) (k n + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    obtain ⟨hlo, hhi⟩ := (charLevel_eq_iff hpos hn1).mp rfl
    have hlo' : R (k n) ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at this
    have hhi' : Real.log (n : ℝ) < R (k n + 1) := by
      have := Real.log_lt_log (Nat.cast_pos.mpr hn1) hhi; rwa [Real.log_exp] at this
    have hstep : R (k n + 1) = R (k n) + stepLogTail Po(r) (k n + 1) := by
      dsimp only [R]; rw [stepLogTail_def, Nat.add_sub_cancel]; ring
    exact ⟨hlo', hstep ▸ hhi'⟩
  have hL1_div_Rk : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / R (k n)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (((tendsto_const_nhds (x := (1 : ℝ))).add (hstep_div_R.comp hk_top)).trans_eq (by simp))
      ?_ ?_
    · filter_upwards [hbounds, hk_top.eventually_ge_atTop 1] with n hn hkn1
      exact (one_le_div (cumLogTail_pos hpos hkn1)).mpr hn.1
    · filter_upwards [hbounds, hk_top.eventually_ge_atTop 1] with n hn hkn1
      have hRk_pos : 0 < R (k n) := cumLogTail_pos hpos hkn1
      calc Real.log (n : ℝ) / R (k n)
          ≤ (R (k n) + stepLogTail Po(r) (k n + 1)) / R (k n) :=
            div_le_div_of_nonneg_right hn.2.le hRk_pos.le
        _ = 1 + stepLogTail Po(r) (k n + 1) / R (k n) := by field_simp [hRk_pos.ne']
  have hklog_div_L1 :
      Tendsto (fun n : ℕ ↦ ((k n : ℝ) * Real.log (k n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    refine ((((hR_div_mlog.comp hk_top).mul hL1_div_Rk).inv₀ (by norm_num)).congr' ?_).trans
      (by norm_num)
    filter_upwards [eventually_ge_atTop 5, hk_top.eventually_ge_atTop 5] with n hn5 hkn5
    have hRk_ne : R (k n) ≠ 0 := (cumLogTail_pos hpos (by omega)).ne'
    have hL1_ne := (zero_lt_one.trans (one_lt_log_nat hn5)).ne'
    have hk_ne : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hlogk_ne := (zero_lt_one.trans (one_lt_log_nat hkn5)).ne'
    dsimp only [Function.comp_def]; field_simp [hRk_ne, hL1_ne, hk_ne, hlogk_ne]
  have hlog_sum_L2 : Tendsto (fun n : ℕ ↦
      Real.log (k n : ℝ) + Real.log (Real.log (k n : ℝ)) - Real.log (Real.log (n : ℝ)))
        atTop (𝓝 0) := by
    have hlog1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hklog_div_L1
    rw [Real.log_one] at hlog1
    refine hlog1.congr' ?_
    filter_upwards [eventually_ge_atTop 5, hk_top.eventually_ge_atTop 5] with n hn5 hkn5
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogk_pos := zero_lt_one.trans (one_lt_log_nat hkn5)
    have hL1_pos := zero_lt_one.trans (one_lt_log_nat hn5)
    dsimp only [Function.comp_def]
    rw [Real.log_div (mul_pos hk_pos hlogk_pos).ne' hL1_pos.ne',
      Real.log_mul hk_pos.ne' hlogk_pos.ne', add_sub_assoc]
  have hlogk_div_L2 :
      Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (Real.log (n : ℝ))) atTop (𝓝 1) := by
    have hsub1 : Tendsto (fun n : ℕ ↦
        1 + Real.log (Real.log (k n : ℝ)) / Real.log (k n : ℝ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_log_div_self_atTop.comp (tendsto_log_nat_atTop.comp hk_top))
    have hprod_lim : Tendsto (fun n : ℕ ↦
        (Real.log (k n : ℝ) * (1 + Real.log (Real.log (k n : ℝ)) / Real.log (k n : ℝ))) /
          Real.log (Real.log (n : ℝ))) atTop (𝓝 1) := by
      refine (((hlog_sum_L2.div_atTop tendsto_log2_nat_atTop).add
        (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_).trans (by norm_num)
      filter_upwards [tendsto_log2_nat_atTop.eventually_gt_atTop 0,
        hk_top.eventually_ge_atTop 5] with n hL2_pos hkn5
      have hlogk_ne := (zero_lt_one.trans (one_lt_log_nat hkn5)).ne'
      field_simp [hL2_pos.ne', hlogk_ne]; ring
    refine ((hprod_lim.div hsub1 one_ne_zero).congr' ?_).trans (by norm_num)
    filter_upwards [tendsto_log2_nat_atTop.eventually_gt_atTop 0,
      hsub1.eventually_ne one_ne_zero] with n hL2_pos hsub_ne
    dsimp only [Pi.div_apply]; field_simp [hL2_pos.ne', hsub_ne]
  have hlog2k_sub_L3 : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (k n : ℝ)) - Real.log (Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) := by
    have hlog1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hlogk_div_L2
    rw [Real.log_one] at hlog1
    refine hlog1.congr' ?_
    filter_upwards [tendsto_log2_nat_atTop.eventually_gt_atTop 0,
      hk_top.eventually_ge_atTop 5] with n hL2_pos hkn5
    have hlogk_pos := zero_lt_one.trans (one_lt_log_nat hkn5)
    dsimp only [Function.comp_def]; rw [Real.log_div hlogk_pos.ne' hL2_pos.ne']
  let u : ℕ → ℝ := fun n ↦ Real.log (k n : ℝ) - c_r + δ (k n)
  let x : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ)) - u n
  have hx_sub : Tendsto (fun n : ℕ ↦ x n - (Real.log (Real.log (Real.log (n : ℝ))) + c_r))
      atTop (𝓝 0) := by
    refine (((hδ_zero.comp hk_top).neg.sub (hlog_sum_L2.sub hlog2k_sub_L3)).congr
      fun n ↦ ?_).trans (by simp)
    dsimp only [x, u, Function.comp_def]; ring
  have hL2_div_u : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / u n) atTop (𝓝 1) := by
    have hx_div : Tendsto (fun n : ℕ ↦ x n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
      have h1 := hx_sub.div_atTop tendsto_log2_nat_atTop
      have h2 := tendsto_log_div_self_atTop.comp tendsto_log2_nat_atTop
      have h3 : Tendsto (fun n : ℕ ↦ c_r / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log2_nat_atTop
      refine (((h1.add h2).add h3).congr' ?_).trans (by simp)
      filter_upwards [tendsto_log2_nat_atTop.eventually_gt_atTop 0] with n hL2_pos
      dsimp only [Function.comp_def]; field_simp [hL2_pos.ne']; ring
    have hu_div : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 1) := by
      refine (((tendsto_const_nhds (x := (1 : ℝ))).sub hx_div).congr' ?_).trans (by simp)
      filter_upwards [tendsto_log2_nat_atTop.eventually_gt_atTop 0] with n hL2_pos
      dsimp only [x]; field_simp [hL2_pos.ne']; ring
    simpa only [inv_one] using (hu_div.inv₀ one_ne_zero).congr' (by
      filter_upwards [tendsto_log2_nat_atTop.eventually_gt_atTop 0,
        hu_div.eventually_ne one_ne_zero] with n hL2_pos hne
      have hun_ne : u n ≠ 0 := fun h0 ↦ by simp [h0] at hne
      field_simp [hL2_pos.ne', hun_ne])
  have hx_sq_div_u : Tendsto (fun n : ℕ ↦ (x n) ^ 2 / u n) atTop (𝓝 0) := by
    have hx_div_L3 : Tendsto (fun n : ℕ ↦ x n / Real.log (Real.log (Real.log (n : ℝ))))
        atTop (𝓝 1) := by
      refine ((((hx_sub.div_atTop tendsto_log3_nat_atTop).add
        (tendsto_const_nhds (x := c_r) |>.div_atTop tendsto_log3_nat_atTop)).add
          (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_).trans (by norm_num)
      filter_upwards [tendsto_log3_nat_atTop.eventually_gt_atTop 0] with n hL3_pos
      field_simp [hL3_pos.ne']; ring
    have hprod := ((hx_div_L3.pow 2).mul
      (tendsto_sq_log_div_self_atTop.comp tendsto_log2_nat_atTop)).mul hL2_div_u
    refine (hprod.congr' ?_).trans (by norm_num)
    filter_upwards [tendsto_log3_nat_atTop.eventually_gt_atTop 0,
      tendsto_log2_nat_atTop.eventually_gt_atTop 0,
      hL2_div_u.eventually_ne one_ne_zero] with n hL3_pos hL2_pos hne
    have hun_ne : u n ≠ 0 := fun h0 ↦ by simp [h0] at hne
    dsimp only [Function.comp_def]; field_simp [hL3_pos.ne', hL2_pos.ne', hun_ne]
  have hθ_term : Tendsto (fun n : ℕ ↦
      ((Real.log (n : ℝ) - R (k n)) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
        (Real.log (Real.log (n : ℝ)) / u n)) atTop (𝓝 0) := by
    have hub : Tendsto (fun n : ℕ ↦
        (stepLogTail Po(r) (k n + 1) / Real.log (k n : ℝ)) *
          (Real.log (k n : ℝ) / Real.log (Real.log (n : ℝ))) *
          ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((hstep_div_log.comp hk_top).mul hlogk_div_L2).mul
          (tendsto_sq_log_div_self_atTop.comp tendsto_log_nat_atTop)
    have hmid := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (by filter_upwards [hbounds, tendsto_log_nat_atTop.eventually_gt_atTop 0,
            tendsto_log2_nat_atTop.eventually_gt_atTop 0] with n hn hL1_pos hL2_pos
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn.1) hL2_pos.le) hL1_pos.le)
      (by filter_upwards [hbounds, tendsto_log_nat_atTop.eventually_gt_atTop 0,
            tendsto_log2_nat_atTop.eventually_gt_atTop 0,
            hk_top.eventually_ge_atTop 5] with n hn hL1_pos hL2_pos hkn5
          have hlogk_ne := (zero_lt_one.trans (one_lt_log_nat hkn5)).ne'
          have hdiff_le : Real.log (n : ℝ) - R (k n) ≤ stepLogTail Po(r) (k n + 1) := by
            linarith [hn.2]
          refine (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdiff_le hL2_pos.le) hL1_pos.le).trans ?_
          exact le_of_eq (by field_simp [hlogk_ne, hL2_pos.ne', hL1_pos.ne']))
    simpa only [zero_mul] using hmid.mul hL2_div_u
  refine (((hx_sub.add hx_sq_div_u).sub hθ_term).congr' ?_).trans (by simp)
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0,
    tendsto_log2_nat_atTop.eventually_gt_atTop 0,
    hL2_div_u.eventually_ne one_ne_zero,
    hk_top.eventually_ge_atTop 1] with n hL1_pos hL2_pos hne hkn1
  have hun_ne : u n ≠ 0 := fun h0 ↦ by simp [h0] at hne
  have hkn_ne : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hkn1).ne'
  have hRk_eq : R (k n) = (k n : ℝ) * u n := by dsimp only [u, δ]; field_simp [hkn_ne]; ring
  dsimp only [x, c_r]; rw [hRk_eq]; field_simp [hL1_pos.ne', hun_ne]; ring

/-- Complete almost-sure extremal description for independent `Po(r)` random variables (`0 < r`):
`limsup (sampleMax ξ n ω - charLevel Po(r) n) = 2` with probability `1`,
`liminf (sampleMax ξ n ω - charLevel Po(r) n) = -1` with probability `1`, and every offset
`l ∈ {-1, 0, 1, 2}` is visited infinitely often by `sampleMax ξ n ω - charLevel Po(r) n` with
probability `1`. -/
theorem example1_poisson_extremal_laws {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {μ : Measure Ω} {r : ℝ≥0} (hr : 0 < r)
    (hξ : IsIIDSample ξ Po(r) μ) :
    μ {ω : Ω | Filter.limsup
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel Po(r) n : ℤ) : ℝ) : EReal))
        atTop = ((2 : ℝ) : EReal)} = 1 ∧
      μ {ω : Ω | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel Po(r) n : ℤ) : ℝ) : EReal))
        atTop = ((-1 : ℝ) : EReal)} = 1 ∧
      ∀ l ∈ ({-1, 0, 1, 2} : Finset ℤ),
        μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
          (sampleMax ξ n ω : ℤ) = (charLevel Po(r) n : ℤ) + l} = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hpos := poissonMeasure_singleton_ne_zero hr
  have hmono := monotone_stepLogTail_poissonMeasure hr
  have htend := (example1_stepLogTail_asymptotic hr).2.2
  obtain ⟨N, hN⟩ :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (r : ℝ))).exists_forall_of_atTop
  have hS_le2 : ∀ m : ℕ, N ≤ m → Po(r).real (Set.Ici m) ≤ 2 * Po(r).real {m} := fun m hmN ↦ by
    have hm_gt : (r : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      linarith [hN m hmN, show (m : ℝ) < ((m + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self m]
    have hq_le : (r : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hN m hmN, show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ m]
    have hinv_le : (1 - (r : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    nlinarith [(poissonMeasure_tail_bounds hr hm_gt).2, poissonMeasure_real_singleton_pos m hr]
  have hexp_ratio : ∀ k : ℕ, N ≤ k →
      ((r : ℝ) / 2) * (1 / ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-stepLogTail Po(r) (k + 1)) ∧
        Real.exp (-stepLogTail Po(r) (k + 1)) ≤ (2 * (r : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) :=
    fun k hkN ↦ by
      have hk_gt : (r : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        linarith [hN k hkN, show (k : ℝ) < ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self k]
      have hlo_k := (poissonMeasure_tail_bounds hr hk_gt).1
      have hlo_k1 := (poissonMeasure_tail_bounds hr
        (hk_gt.trans (by exact_mod_cast Nat.lt_succ_self (k + 1)))).1
      have hexp_eq : Real.exp (-stepLogTail Po(r) (k + 1)) =
          Po(r).real (Set.Ici (k + 1)) / Po(r).real (Set.Ici k) := by
        rw [stepLogTail_def, cumLogTail_def, cumLogTail_def, Nat.add_sub_cancel,
          show -(-Real.log (Po(r).real (Set.Ici (k + 1))) - -Real.log (Po(r).real (Set.Ici k))) =
            Real.log (Po(r).real (Set.Ici (k + 1))) + -Real.log (Po(r).real (Set.Ici k)) by ring,
          Real.exp_add, Real.exp_log (measureReal_Ici_pos hpos (k + 1)), Real.exp_neg,
          Real.exp_log (measureReal_Ici_pos hpos k), div_eq_mul_inv]
      have hpk1 := poissonMeasure_real_singleton_succ r k
      have hSk_pos := measureReal_Ici_pos hpos k
      have hpk_pos := poissonMeasure_real_singleton_pos k hr
      rw [hexp_eq]
      exact ⟨calc ((r : ℝ) / 2) * (1 / ((k + 1 : ℕ) : ℝ))
            = Po(r).real {k + 1} / (2 * Po(r).real {k}) := by rw [hpk1]; field_simp [hpk_pos.ne']
          _ ≤ Po(r).real (Set.Ici (k + 1)) / Po(r).real (Set.Ici k) :=
              div_le_div₀ (by positivity) hlo_k1 hSk_pos (hS_le2 k hkN),
        calc Po(r).real (Set.Ici (k + 1)) / Po(r).real (Set.Ici k)
            ≤ (2 * Po(r).real {k + 1}) / Po(r).real {k} :=
              div_le_div₀ (by positivity) (hS_le2 (k + 1) (by omega)) hpk_pos hlo_k
          _ = (2 * (r : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) := by rw [hpk1]; field_simp [hpk_pos.ne']⟩
  have hsum2 : Summable (fun k : ℕ ↦ Real.exp (-(2 : ℝ) * stepLogTail Po(r) (k + 1))) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun j ↦ ?_)
      (((summable_nat_add_iff (N + 1)).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left (4 * (r : ℝ) ^ 2))
    calc Real.exp (-(2 : ℝ) * stepLogTail Po(r) (j + N + 1))
        = (Real.exp (-stepLogTail Po(r) (j + N + 1))) ^ 2 := by
          rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
      _ ≤ ((2 * (r : ℝ)) * (1 / ((j + N + 1 : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_nonneg _) (hexp_ratio (j + N) (Nat.le_add_left N j)).2 2
      _ = (4 * (r : ℝ) ^ 2) * (1 / ((j + (N + 1) : ℕ) : ℝ) ^ 2) := by
          rw [show j + N + 1 = j + (N + 1) by omega]; ring
  have hdiv1 :
      ¬ Summable (fun k : ℕ ↦ Real.exp (-((2 - 1 : ℕ) : ℝ) * stepLogTail Po(r) (k + 1))) := by
    intro hsum1
    apply mt (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) (N + 1)).mp
      Real.not_summable_one_div_natCast
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      (((summable_nat_add_iff N).mpr hsum1).mul_left (2 / (r : ℝ)))
    have hlo := (hexp_ratio (j + N) (Nat.le_add_left N j)).1
    calc 1 / ((j + (N + 1) : ℕ) : ℝ)
        = (2 / (r : ℝ)) * (((r : ℝ) / 2) * (1 / ((j + N + 1 : ℕ) : ℝ))) := by
          rw [show j + N + 1 = j + (N + 1) by omega]; field_simp [hr_pos.ne']
      _ ≤ (2 / (r : ℝ)) * Real.exp (-((2 - 1 : ℕ) : ℝ) * stepLogTail Po(r) (j + N + 1)) := by
          rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, neg_one_mul]
          exact mul_le_mul_of_nonneg_left hlo (by positivity)
  have hlimsup : μ {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel Po(r) n : ℤ) : ℝ) : EReal))
      atTop = ((2 : ℝ) : EReal)} = 1 := by
    simpa using corollary1_limsup hξ hpos hmono htend (by omega : 1 ≤ 2) hsum2 hdiv1
  have hliminf : μ {ω : Ω | Filter.liminf
      (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel Po(r) n : ℤ) : ℝ) : EReal))
      atTop = ((-1 : ℝ) : EReal)} = 1 :=
    (theoremA_part_ii hξ hpos hmono htend).mpr
      (summable_exp_neg_exp_stepLogTail_of_summable_exp_neg_mul htend hsum2)
  refine ⟨hlimsup, hliminf, fun l hl ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · refine le_antisymm prob_le_one (hliminf ▸ measure_mono fun ω hω ↦ ?_)
    let u : ℕ → ℤ := fun n ↦ (sampleMax ξ n ω : ℤ) - (charLevel Po(r) n : ℤ)
    have hfun : (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel Po(r) n : ℤ) : ℝ) : EReal)) =
        fun n : ℕ ↦ ((u n : ℝ) : EReal) := by ext n; dsimp only [u]; push_cast; rfl
    rw [Set.mem_ofPred_eq, hfun, show ((-1 : ℝ) : EReal) = (((-1 : ℤ) : ℝ) : EReal) by norm_num,
      ereal_liminf_intCast_eq_coe_iff u (-1)] at hω
    exact hω.2.mono fun n hn ↦ by dsimp only [u] at hn; omega
  · exact corollary1_nonneg_hits_int hξ hpos hmono htend (m := 2) hdiv1 le_rfl (by omega)
  · exact corollary1_nonneg_hits_int hξ hpos hmono htend (m := 2) hdiv1 (by omega) (by omega)
  · exact corollary1_nonneg_hits_int hξ hpos hmono htend (m := 2) hdiv1 (by omega) le_rfl

/-- Concrete product-space realization of the Poisson extremal laws on
`(ℕ → ℕ, Measure.infinitePi (Function.const ℕ Po(r)))` for every `0 < r`. -/
theorem example1_poisson_concrete_witness {r : ℝ≥0} (hr : 0 < r) :
    let μ : Measure (ℕ → ℕ) := Measure.infinitePi (Function.const ℕ Po(r))
    let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ IsIIDSample ξ Po(r) μ ∧
      μ {ω : ℕ → ℕ | Filter.limsup
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel Po(r) n : ℤ) : ℝ) : EReal))
          atTop = ((2 : ℝ) : EReal)} = 1 ∧
      μ {ω : ℕ → ℕ | Filter.liminf
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel Po(r) n : ℤ) : ℝ) : EReal))
          atTop = ((-1 : ℝ) : EReal)} = 1 ∧
      ∀ l ∈ ({-1, 0, 1, 2} : Finset ℤ),
        μ {ω : ℕ → ℕ | ∃ᶠ n : ℕ in atTop,
          (sampleMax ξ n ω : ℤ) = (charLevel Po(r) n : ℤ) + l} = 1 := by
  dsimp only
  have hiid : IsIIDSample (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i) Po(r)
      (Measure.infinitePi (Function.const ℕ Po(r))) :=
    isIIDSample_eval_infinitePi Po(r)
  exact ⟨hiid.isProbabilityMeasure_left, hiid, example1_poisson_extremal_laws hr hiid⟩

end Example1Poisson

/-! ### 3. Double-Logarithmic Step Hazard: Repaired Threshold Law and Boundary Counterexample -/

section Example2DoubleLogHazard

/-- Critical integer threshold `m = min {l ≥ 1 : l * C > 1} = ⌊1 / C⌋₊ + 1` for a double-logarithmic
step hazard `r(n) = (C + o(1)) * log (log n)`. -/
noncomputable def example2Threshold (C : ℝ) : ℕ := ⌊1 / C⌋₊ + 1

@[simp, grind =]
theorem example2Threshold_def (C : ℝ) : example2Threshold C = ⌊1 / C⌋₊ + 1 := by rfl

/-- `example2Threshold C` is the least positive integer `l` satisfying `1 < (l : ℝ) * C`. -/
theorem isLeast_example2Threshold {C : ℝ} (hC0 : 0 < C) :
    IsLeast {l : ℕ | 1 ≤ l ∧ 1 < (l : ℝ) * C} (example2Threshold C) := by
  refine ⟨⟨by simp [example2Threshold], ?_⟩, fun l hl ↦ ?_⟩
  · have hlt : 1 / C < (example2Threshold C : ℝ) := by
      rw [example2Threshold_def]; exact_mod_cast Nat.lt_floor_add_one (1 / C)
    exact (div_lt_iff₀ hC0).mp hlt
  · by_contra hnot
    have hle : l ≤ ⌊1 / C⌋₊ := by rw [example2Threshold_def] at hnot; omega
    have hcast : (l : ℝ) ≤ 1 / C :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    linarith [(div_lt_iff₀ hC0).mpr hl.2]

/-- For `0 < C < 1`, the threshold satisfies `2 ≤ example2Threshold C`. -/
theorem two_le_example2Threshold {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    2 ≤ example2Threshold C := by
  rw [example2Threshold_def]
  have h1 : 1 ≤ ⌊1 / C⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
    (by simpa only [Nat.cast_one] using (one_le_div hC0).mpr hC1.le)
  omega

private lemma example2_tendsto_stepLogTail {ν : Measure ℕ} {C : ℝ} (hC0 : 0 < C)
    (hasymp : Tendsto (fun n : ℕ ↦ stepLogTail ν n / Real.log (Real.log (n : ℝ))) atTop (𝓝 C)) :
    Tendsto (stepLogTail ν) atTop atTop := by
  refine (tendsto_log2_nat_atTop.atTop_mul_pos hC0 hasymp).congr' ?_
  filter_upwards [tendsto_log2_nat_atTop.eventually_gt_atTop 0] with n hL2
  field_simp [hL2.ne']

/-- For every `0 < C` and `stepLogTail ν n / log (log n) → C`, the series
`∑_k exp (-exp (m * stepLogTail ν (k + 1)))` at `m = example2Threshold C` converges. -/
theorem example2_series_converges {ν : Measure ℕ} {C : ℝ} (hC0 : 0 < C)
    (hasymp : Tendsto (fun n : ℕ ↦ stepLogTail ν n / Real.log (Real.log (n : ℝ))) atTop (𝓝 C)) :
    Summable (fun k : ℕ ↦
      Real.exp (-Real.exp ((example2Threshold C : ℝ) * stepLogTail ν (k + 1)))) := by
  set m : ℕ := example2Threshold C
  have hmC : 1 < (m : ℝ) * C := (isLeast_example2Threshold hC0).1.2
  set α : ℝ := (1 + (m : ℝ) * C) / 2
  have hα_gt1 : 1 < α := by dsimp only [α]; linarith
  have hα_lt : α < (m : ℝ) * C := by dsimp only [α]; linarith
  have hmr_lim : Tendsto (fun n : ℕ ↦ (m : ℝ) * (stepLogTail ν n / Real.log (Real.log (n : ℝ))))
      atTop (𝓝 ((m : ℝ) * C)) := hasymp.const_mul (m : ℝ)
  have hev : ∀ᶠ n : ℕ in atTop, 5 ≤ n ∧ Real.log 2 ≤ (α - 1) * Real.log (Real.log (n : ℝ)) ∧
      α ≤ (m : ℝ) * (stepLogTail ν n / Real.log (Real.log (n : ℝ))) :=
    (eventually_ge_atTop 5).and <|
      ((tendsto_log2_nat_atTop.const_mul_atTop (by linarith : 0 < α - 1)).eventually_ge_atTop
        (Real.log 2)).and (hmr_lim.eventually (Ici_mem_nhds hα_lt))
  obtain ⟨N, hN⟩ := ((tendsto_add_atTop_nat 1).eventually hev).exists_forall_of_atTop
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun j ↦ ?_)
    ((summable_nat_add_iff (N + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
  set n : ℕ := j + N + 1
  obtain ⟨hn5, hlog2_le, hα_le⟩ := hN (j + N) (Nat.le_add_left N j)
  have hL1_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_nat hn5)
  have hL2_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (one_lt_log_nat hn5)
  have hmr_ge : Real.log (Real.log (n : ℝ)) + Real.log 2 ≤ (m : ℝ) * stepLogTail ν n := by
    have hmul := mul_le_mul_of_nonneg_right hα_le hL2_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hL2_pos.ne'] at hmul
    linarith
  have hexp_ge : 2 * Real.log (n : ℝ) ≤ Real.exp ((m : ℝ) * stepLogTail ν n) := by
    calc 2 * Real.log (n : ℝ)
        = Real.exp (Real.log (Real.log (n : ℝ)) + Real.log 2) := by
          rw [Real.exp_add, Real.exp_log hL1_pos, Real.exp_log two_pos]; ring
      _ ≤ Real.exp ((m : ℝ) * stepLogTail ν n) := Real.exp_le_exp.mpr hmr_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc Real.exp (-Real.exp ((m : ℝ) * stepLogTail ν n))
      ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
    _ = 1 / ((j + (N + 1) : ℕ) : ℝ) ^ 2 := by
        have hidx : j + (N + 1) = n := by omega
        rw [hidx, Real.exp_neg, show 2 * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by
          norm_num, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]

/-- Under the sharp non-boundary condition `((example2Threshold C - 1 : ℕ) : ℝ) * C < 1`, for every
`1 ≤ l ≤ example2Threshold C`, `∑_k exp (-exp ((l - 1) * stepLogTail ν (k + 1)))` diverges. -/
theorem example2_series_diverges_of_lt_one {ν : Measure ℕ} {C : ℝ} (hC0 : 0 < C)
    (hasymp : Tendsto (fun n : ℕ ↦ stepLogTail ν n / Real.log (Real.log (n : ℝ))) atTop (𝓝 C))
    (hlt : ((example2Threshold C - 1 : ℕ) : ℝ) * C < 1)
    {l : ℕ} (hl_le : l ≤ example2Threshold C) :
    ¬ Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) := by
  intro hsum
  have hprod_lt : ((l - 1 : ℕ) : ℝ) * C < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hl_le 1)) hC0.le) hlt
  have hlim : Tendsto (fun n : ℕ ↦
      ((l - 1 : ℕ) : ℝ) * (stepLogTail ν n / Real.log (Real.log (n : ℝ))))
        atTop (𝓝 (((l - 1 : ℕ) : ℝ) * C)) := hasymp.const_mul _
  have hev : ∀ᶠ n : ℕ in atTop, 5 ≤ n ∧
      ((l - 1 : ℕ) : ℝ) * (stepLogTail ν n / Real.log (Real.log (n : ℝ))) ≤ 1 :=
    (eventually_ge_atTop 5).and (hlim.eventually (Iic_mem_nhds hprod_lt))
  obtain ⟨N, hN⟩ := ((tendsto_add_atTop_nat 1).eventually hev).exists_forall_of_atTop
  apply mt (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) (N + 1)).mp
    Real.not_summable_one_div_natCast
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    ((summable_nat_add_iff N).mpr hsum)
  set n : ℕ := j + N + 1
  obtain ⟨hn5, hle1⟩ := hN (j + N) (Nat.le_add_left N j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_nat hn5)
  have hL2_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (one_lt_log_nat hn5)
  have hlr_le : ((l - 1 : ℕ) : ℝ) * stepLogTail ν n ≤ Real.log (Real.log (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hle1 hL2_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hL2_pos.ne', one_mul] at hmul
  have hexp_le : Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν n) ≤ Real.log (n : ℝ) :=
    (Real.exp_le_exp.mpr hlr_le).trans_eq (Real.exp_log hL1_pos)
  calc 1 / ((j + (N + 1) : ℕ) : ℝ)
      = Real.exp (-Real.log (n : ℝ)) := by
        rw [show j + (N + 1) = n by omega, Real.exp_neg, Real.exp_log hn_pos, one_div]
    _ ≤ Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν n)) :=
        Real.exp_le_exp.mpr (neg_le_neg hexp_le)

private lemma liminf_sampleMax_sub_eq_neg_of_conv_div {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {j : ℕ} (hj : 1 ≤ j)
    (hconv : Summable (fun k : ℕ ↦ Real.exp (-Real.exp ((j : ℝ) * stepLogTail ν (k + 1)))))
    (hdiv : ¬ Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((j - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    μ {ω : Ω | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = (-(j : ℝ) : EReal)} = 1 ∧
      μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
        (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (j : ℤ)} = 1 ∧
      μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
        (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - ((j + 1 : ℕ) : ℤ)} = 0 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have h0 : μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - ((j + 1 : ℕ) : ℤ)} = 0 :=
    theorem2_part_ii_convergent hξ hpos hmono htend (by omega : 1 < j + 1)
      (by simpa only [Nat.add_sub_cancel] using hconv)
  have h1 : μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (j : ℤ)} = 1 := by
    rcases eq_or_lt_of_le hj with rfl | hj_gt
    · simpa using
        (theorem2_of_monotoneOn_or_antitoneOn hξ hpos (.inl (hmono.monotoneOn _)) htend).1
    · exact theorem2_part_ii_divergent hξ hpos hmono htend hj_gt hdiv
  let S_good := {ω : Ω | ∃ᶠ n : ℕ in atTop,
      (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (j : ℤ)} \
    {ω : Ω | ∃ᶠ n : ℕ in atTop,
      (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - ((j + 1 : ℕ) : ℤ)}
  have hgood : μ S_good = 1 := by rw [measure_sdiff_null h0, h1]
  have hliminf_mem : ∀ ω ∈ S_good,
      Filter.liminf (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = (-(j : ℝ) : EReal) ∧
      (∃ᶠ n : ℕ in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (j : ℤ)) := by
    rintro ω ⟨hfreq, hnot⟩
    rw [Set.mem_ofPred_eq, not_frequently] at hnot
    let u : ℕ → ℤ := fun n ↦ (sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ)
    have hfun : (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) =
        fun n : ℕ ↦ ((u n : ℝ) : EReal) := by ext n; dsimp only [u]; push_cast; rfl
    have hcoe : (-(j : ℝ) : EReal) = (((-(j : ℤ) : ℤ) : ℝ) : EReal) := by push_cast; rfl
    have hlim : Filter.liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop =
        (((-(j : ℤ) : ℤ) : ℝ) : EReal) :=
      (ereal_liminf_intCast_eq_coe_iff_le u (-(j : ℤ))).mpr
        ⟨hnot.mono fun n hn ↦ by dsimp only [u]; omega,
          hfreq.mono fun n hn ↦ by dsimp only [u]; omega⟩
    have heq_freq := ((ereal_liminf_intCast_eq_coe_iff u (-(j : ℤ))).mp hlim).2
    exact ⟨hfun ▸ hcoe ▸ hlim, heq_freq.mono fun n hn ↦ by dsimp only [u] at hn; omega⟩
  exact ⟨le_antisymm prob_le_one (hgood ▸ measure_mono fun ω hω ↦ (hliminf_mem ω hω).1),
    le_antisymm prob_le_one (hgood ▸ measure_mono fun ω hω ↦ (hliminf_mem ω hω).2), h0⟩

/-- Repaired double-logarithmic step-hazard law: for `0 < C < 1`, `m = example2Threshold C`,
monotone `stepLogTail ν` with `stepLogTail ν n / log (log n) → C`, and the sharp non-boundary
condition `((m - 1 : ℕ) : ℝ) * C < 1`, `liminf (sampleMax ξ n ω - charLevel ν n) = -m` with
probability `1`, `(sampleMax ξ n ω : ℤ) ≤ charLevel ν n - l` infinitely often has probability `1`
for `1 ≤ l ≤ m` and probability `0` for `l = m + 1`, and `(sampleMax ξ n ω : ℤ) = charLevel ν n + l`
infinitely often has probability `1` for every integer `l ≥ -m`. -/
theorem example2_repaired {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω} {C : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1)
    (hξ : IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν))
    (hasymp : Tendsto (fun n : ℕ ↦ stepLogTail ν n / Real.log (Real.log (n : ℝ))) atTop (𝓝 C))
    (hlt : ((example2Threshold C - 1 : ℕ) : ℝ) * C < 1) :
    let m := example2Threshold C
    μ {ω : Ω | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = (-(m : ℝ) : EReal)} = 1 ∧
      (∀ l : ℕ, 1 ≤ l → l ≤ m →
        μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
          (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (l : ℤ)} = 1) ∧
      μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
        (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - ((m + 1 : ℕ) : ℤ)} = 0 ∧
      ∀ l : ℤ, -(m : ℤ) ≤ l →
        μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
          (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1 := by
  dsimp only
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  set m : ℕ := example2Threshold C
  have hm2 : 2 ≤ m := two_le_example2Threshold hC0 hC1
  have htend := example2_tendsto_stepLogTail hC0 hasymp
  obtain ⟨hliminf, hhit_negm, hzero_above⟩ :=
    liminf_sampleMax_sub_eq_neg_of_conv_div hξ hpos hmono htend (by omega : 1 ≤ m)
      (example2_series_converges hC0 hasymp)
      (example2_series_diverges_of_lt_one hC0 hasymp hlt le_rfl)
  have hdiv_lin : ∀ j : ℕ, ¬ Summable (fun k : ℕ ↦ Real.exp (-(j : ℝ) * stepLogTail ν (k + 1))) :=
    fun j hsum_lin ↦ by
      have hsub0 : Tendsto (fun n : ℕ ↦
          (j : ℝ) * (stepLogTail ν n / Real.log (Real.log (n : ℝ))) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using (hasymp.const_mul (j : ℝ)).mul
          (tendsto_log_div_self_atTop.comp tendsto_log_nat_atTop)
      have hev := (eventually_ge_atTop 5).and (hsub0.eventually (Iic_mem_nhds zero_lt_one))
      obtain ⟨N, hN⟩ := ((tendsto_add_atTop_nat 1).eventually hev).exists_forall_of_atTop
      apply mt (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) (N + 1)).mp
        Real.not_summable_one_div_natCast
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
        ((summable_nat_add_iff N).mpr hsum_lin)
      set n : ℕ := i + N + 1
      obtain ⟨hn5, hle1⟩ := hN (i + N) (Nat.le_add_left N i)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL1_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_nat hn5)
      have hL2_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (one_lt_log_nat hn5)
      have hprod_le : (j : ℝ) * stepLogTail ν n ≤ Real.log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hle1 hL1_pos.le
        have hid : (j : ℝ) * (stepLogTail ν n / Real.log (Real.log (n : ℝ))) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
              (j : ℝ) * stepLogTail ν n := by field_simp [hL2_pos.ne', hL1_pos.ne']
        linarith
      calc 1 / ((i + (N + 1) : ℕ) : ℝ)
          = Real.exp (-Real.log (n : ℝ)) := by
            rw [show i + (N + 1) = n by omega, Real.exp_neg, Real.exp_log hn_pos, one_div]
        _ ≤ Real.exp (-(j : ℝ) * stepLogTail ν n) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hliminf, fun l hl1 hlm ↦ ?_, hzero_above, fun l hl ↦ ?_⟩
  · rcases eq_or_lt_of_le hl1 with rfl | hl_gt
    · simpa using
        (theorem2_of_monotoneOn_or_antitoneOn hξ hpos (.inl (hmono.monotoneOn _)) htend).1
    · exact theorem2_part_ii_divergent hξ hpos hmono htend hl_gt
        (example2_series_diverges_of_lt_one hC0 hasymp hlt hlm)
  · by_cases hl0 : 0 ≤ l
    · exact remark3_forall_nonneg_hits_int hξ hpos hmono htend hdiv_lin hl0
    · push Not at hl0
      have hhit0 := remark3_forall_nonneg_hits_int hξ hpos hmono htend hdiv_lin (le_refl (0 : ℤ))
      have hboth : μ ({ω : Ω | ∃ᶠ n : ℕ in atTop,
            (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + 0} ∩
          {ω : Ω | ∃ᶠ n : ℕ in atTop,
            (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (m : ℤ)}) = 1 := by
        have hcompl : μ ({ω : Ω | ∃ᶠ n : ℕ in atTop,
            (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (m : ℤ)}ᶜ) = 0 := by
          have hmeas : MeasurableSet {ω : Ω | ∃ᶠ n : ℕ in atTop,
              (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (m : ℤ)} := by
            let E : ℕ → Set Ω := fun n ↦
              sampleMax ξ n ⁻¹' {k : ℕ | (k : ℤ) = (charLevel ν n : ℤ) - (m : ℤ)}
            have hset : {ω : Ω | ∃ᶠ n : ℕ in atTop,
                (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (m : ℤ)} =
                Filter.limsup E atTop := by
              ext ω; change (∃ᶠ n in atTop, ω ∈ E n) ↔ _; exact mem_limsup_iff_frequently_mem.symm
            rw [hset, limsup_eq_iInf_iSup_of_nat]
            exact .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun _ ↦
              MeasurableSet.of_discrete.preimage (measurable_sampleMax hξ.measurable n)
          rw [prob_compl_eq_one_sub hmeas, hhit_negm, tsub_self]
        rw [← Set.sdiff_compl, measure_sdiff_null hcompl, hhit0]
      have hchar_step : ∀ᶠ n : ℕ in atTop, charLevel ν (n + 1) ≤ charLevel ν n + 1 := by
        obtain ⟨K, hK⟩ := (htend.eventually_ge_atTop (Real.log 2)).exists_forall_of_atTop
        filter_upwards [eventually_ge_atTop 1, (tendsto_charLevel_atTop hpos).eventually_ge_atTop K]
          with n hn1 hkK
        by_contra! hgt
        have hk2_le : charLevel ν n + 2 ≤ charLevel ν (n + 1) := hgt
        have hlo_n1 := ((charLevel_eq_iff hpos (Nat.succ_pos n)).mp rfl).1
        have hhi_n := ((charLevel_eq_iff hpos hn1).mp rfl).2
        have hr_ge : Real.log 2 ≤ stepLogTail ν (charLevel ν n + 2) :=
          (hK K le_rfl).trans (hmono (by omega : K ≤ charLevel ν n + 2))
        have hexp_ge2 : 2 ≤ Real.exp (stepLogTail ν (charLevel ν n + 2)) := by
          simpa only [Real.exp_log two_pos] using Real.exp_le_exp.mpr hr_ge
        have hcum_eq : cumLogTail ν (charLevel ν n + 2) =
            stepLogTail ν (charLevel ν n + 2) + cumLogTail ν (charLevel ν n + 1) := by
          rw [stepLogTail_def, show charLevel ν n + 2 - 1 = charLevel ν n + 1 by omega]; ring
        have hexp_gt : ((n + 1 : ℕ) : ℝ) < Real.exp (cumLogTail ν (charLevel ν n + 2)) := by
          calc ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
            _ < 2 * Real.exp (cumLogTail ν (charLevel ν n + 1)) :=
                mul_lt_mul_of_pos_left hhi_n two_pos
            _ ≤ Real.exp (stepLogTail ν (charLevel ν n + 2)) *
                  Real.exp (cumLogTail ν (charLevel ν n + 1)) :=
                mul_le_mul_of_nonneg_right hexp_ge2 (Real.exp_pos _).le
            _ = Real.exp (cumLogTail ν (charLevel ν n + 2)) := by rw [hcum_eq, Real.exp_add]
        exact (not_le_of_gt hexp_gt)
          ((Real.exp_le_exp.mpr ((strictMono_cumLogTail hpos).monotone hk2_le)).trans hlo_n1)
      obtain ⟨N₀, hN₀⟩ := hchar_step.exists_forall_of_atTop
      refine le_antisymm prob_le_one (hboth ▸ measure_mono fun ω ⟨h0_freq, hm_freq⟩ ↦ ?_)
      rw [Set.mem_ofPred_eq, Filter.frequently_atTop] at h0_freq hm_freq ⊢
      intro N
      obtain ⟨n₁, hn₁N, hu₁⟩ := h0_freq (max N N₀)
      obtain ⟨n₂, hn₁₂, hu₂⟩ := hm_freq n₁
      let u : ℕ → ℤ := fun n ↦ (sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ)
      by_contra! hne
      have hgt : ∀ d : ℕ, d ≤ n₂ - n₁ → l < u (n₁ + d) := fun d ↦ by
        induction d with
        | zero =>
          intro _
          have hne0 : (sampleMax ξ n₁ ω : ℤ) ≠ (charLevel ν n₁ : ℤ) + l :=
            hne n₁ ((le_max_left N N₀).trans hn₁N)
          rw [Nat.add_zero]; dsimp only [u]; omega
        | succ d ih =>
          intro hd
          have hd' : l < u (n₁ + d) := ih (by omega)
          have hstep_a : charLevel ν (n₁ + d + 1) ≤ charLevel ν (n₁ + d) + 1 :=
            hN₀ (n₁ + d) (by have := le_max_right N N₀; omega)
          have hstep_m : sampleMax ξ (n₁ + d) ω ≤ sampleMax ξ (n₁ + d + 1) ω := by
            rw [sampleMax_succ]; exact le_max_left _ _
          have hne1 : (sampleMax ξ (n₁ + d + 1) ω : ℤ) ≠ (charLevel ν (n₁ + d + 1) : ℤ) + l :=
            hne (n₁ + d + 1) (by have := le_max_left N N₀; omega)
          change l < u (n₁ + d + 1)
          dsimp only [u] at hd' ⊢; omega
      have hcontr := hgt (n₂ - n₁) le_rfl
      rw [Nat.add_sub_cancel' hn₁₂] at hcontr
      dsimp only [u] at hcontr; omega

private noncomputable def stepHazardMeasure (C : ℝ) : Measure ℕ :=
  let R : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n,
    (C * Real.log (Real.log ((k + 4 : ℕ) : ℝ)) + 1)
  Measure.sum (fun k : ℕ ↦
    ENNReal.ofReal (Real.exp (-R k) - Real.exp (-R (k + 1))) • Measure.dirac k)

private lemma stepHazardMeasure_props {C : ℝ} (hC0 : 0 < C) :
    IsProbabilityMeasure (stepHazardMeasure C) ∧
      (∀ i : ℕ, stepHazardMeasure C {i} ≠ 0) ∧
      StrictMonoOn (stepLogTail (stepHazardMeasure C)) (Set.Ici 1) ∧
      Monotone (stepLogTail (stepHazardMeasure C)) ∧
      (∀ n : ℕ, 1 ≤ n → stepLogTail (stepHazardMeasure C) n =
        C * Real.log (Real.log ((n + 4 : ℕ) : ℝ)) + 1) ∧
      Tendsto (fun n : ℕ ↦
        stepLogTail (stepHazardMeasure C) n / Real.log (Real.log (n : ℝ))) atTop (𝓝 C) := by
  let r : ℕ → ℝ := fun k ↦ C * Real.log (Real.log ((k + 4 : ℕ) : ℝ)) + 1
  let R : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, r k
  let p : ℕ → ℝ := fun k ↦ Real.exp (-R k) - Real.exp (-R (k + 1))
  have hr_gt1 : ∀ k : ℕ, 1 ≤ k → 1 < r k := fun k hk1 ↦ by
    have hL2 : 0 < Real.log (Real.log ((k + 4 : ℕ) : ℝ)) :=
      Real.log_pos (one_lt_log_nat (by omega))
    dsimp only [r]; linarith [mul_pos hC0 hL2]
  have hR_succ : ∀ k : ℕ, R (k + 1) = R k + r (k + 1) := fun k ↦
    Finset.sum_Icc_succ_top (Nat.succ_pos k) r
  have hR_ge : ∀ n : ℕ, (n : ℝ) ≤ R n := fun n ↦ by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      have hgt := hr_gt1 (n + 1) (Nat.succ_pos n)
      rw [hR_succ n]; push_cast; linarith
  have hp_pos : ∀ k : ℕ, 0 < p k := fun k ↦ by
    have hlt : R k < R (k + 1) := by linarith [hR_succ k, hr_gt1 (k + 1) (Nat.succ_pos k)]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hsum_range : ∀ n : ℕ, ∑ k ∈ Finset.range n, p k = 1 - Real.exp (-R n) := fun n ↦ by
    induction n with
    | zero => simp [R]
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp only [p]; ring
  have hsum1 : HasSum p 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (hp_pos k).le)]
    have hR_top : Tendsto R atTop atTop := tendsto_atTop_mono hR_ge tendsto_natCast_atTop_atTop
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-R n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hR_top)
    simpa only [hsum_range, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
  have hprob : IsProbabilityMeasure (stepHazardMeasure C) :=
    hsum1.isProbabilityMeasure_sum_dirac fun k ↦ (hp_pos k).le
  have hsing_real : ∀ i : ℕ, (stepHazardMeasure C).real {i} = p i := fun i ↦ by
    rw [measureReal_def, stepHazardMeasure, Measure.sum_smul_dirac_singleton,
      ENNReal.toReal_ofReal (hp_pos i).le]
  have hpos : ∀ i : ℕ, stepHazardMeasure C {i} ≠ 0 := fun i h0 ↦ by
    have hp := hp_pos i; rw [← hsing_real i, measureReal_def, h0, ENNReal.toReal_zero] at hp
    exact lt_irrefl 0 hp
  have htail : ∀ n : ℕ, (stepHazardMeasure C).real (Set.Ici n) = Real.exp (-R n) := fun n ↦ by
    induction n with
    | zero => simp [probReal_univ, R]
    | succ n ih =>
      have hstep := measureReal_Ici_eq_add_succ (stepHazardMeasure C) n
      rw [ih, hsing_real n] at hstep; dsimp only [p] at hstep; linarith
  have hcum : ∀ n : ℕ, cumLogTail (stepHazardMeasure C) n = R n := fun n ↦ by
    rw [cumLogTail_def, htail n, Real.log_exp, neg_neg]
  have hstep_eq : ∀ n : ℕ, 1 ≤ n → stepLogTail (stepHazardMeasure C) n = r n := fun n hn1 ↦ by
    rw [stepLogTail_def, hcum n, hcum (n - 1)]
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
    conv_lhs => rw [hn_eq, hR_succ (n - 1), ← hn_eq]
    ring
  have hstrict : StrictMonoOn (stepLogTail (stepHazardMeasure C)) (Set.Ici 1) :=
    fun a ha b hb hab ↦ by
      rw [hstep_eq a ha, hstep_eq b hb]
      have ha1 : 1 ≤ a := ha
      have hL1_lt : Real.log ((a + 4 : ℕ) : ℝ) < Real.log ((b + 4 : ℕ) : ℝ) :=
        Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : a + 4 < b + 4))
      have hL2_lt := Real.log_lt_log (zero_lt_one.trans (one_lt_log_nat (by omega))) hL1_lt
      dsimp only [r]; linarith [mul_lt_mul_of_pos_left hL2_lt hC0]
  have hmono : Monotone (stepLogTail (stepHazardMeasure C)) :=
    (monotone_stepLogTail_iff_monotoneOn hpos).mpr hstrict.monotoneOn
  have hasymp : Tendsto (fun n : ℕ ↦
      stepLogTail (stepHazardMeasure C) n / Real.log (Real.log (n : ℝ))) atTop (𝓝 C) := by
    have hdiff0 : Tendsto (fun n : ℕ ↦
        (Real.log (Real.log ((n + 4 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) /
          Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_log2_nat_atTop) ?_ ?_
      · filter_upwards [eventually_ge_atTop 5] with n hn5
        have hL1_pos := zero_lt_one.trans (one_lt_log_nat hn5)
        have hL2_pos := Real.log_pos (one_lt_log_nat hn5)
        have hle1 := Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (Nat.cast_le.mpr (by omega : n ≤ n + 4))
        exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hL1_pos hle1)) hL2_pos.le
      · filter_upwards [eventually_ge_atTop 5] with n hn5
        have hL2_pos := Real.log_pos (one_lt_log_nat hn5)
        have h1 := log_sub_log_le_sub (Nat.one_le_cast.mpr (by omega : 1 ≤ n))
          (Nat.cast_le (α := ℝ).mpr (by omega : n ≤ n + 4))
        have h2 := log_sub_log_le_sub (one_lt_log_nat hn5).le
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega : n ≤ n + 4)))
        have hcast4 : ((n + 4 : ℕ) : ℝ) - (n : ℝ) = 4 := by push_cast; ring
        exact div_le_div_of_nonneg_right (by linarith) hL2_pos.le
    have hinv0 : Tendsto (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log2_nat_atTop
    have hcomb := ((tendsto_const_nhds (x := C)).add (hdiff0.const_mul C)).add hinv0
    refine (hcomb.congr' ?_).trans (by simp)
    filter_upwards [eventually_ge_atTop 5] with n hn5
    have hL2_ne := (Real.log_pos (one_lt_log_nat hn5)).ne'
    rw [hstep_eq n (by omega)]; dsimp only [r]; field_simp [hL2_ne]; ring
  exact ⟨hprob, hpos, hstrict, hmono, hstep_eq, hasymp⟩

/-- Concrete non-degenerate probability-space witness for the repaired double-logarithmic hazard law
at `C = 2 / 3` (`example2Threshold (2 / 3) = 2`, `(2 - 1) * (2 / 3) = 2 / 3 < 1`). -/
theorem example2_repaired_concrete_witness :
    ∃ (ν : Measure ℕ), IsProbabilityMeasure ν ∧ (∀ i : ℕ, ν {i} ≠ 0) ∧
      StrictMonoOn (stepLogTail ν) (Set.Ici 1) ∧ Monotone (stepLogTail ν) ∧
      Tendsto (fun n : ℕ ↦ stepLogTail ν n / Real.log (Real.log (n : ℝ))) atTop (𝓝 (2 / 3 : ℝ)) ∧
      example2Threshold (2 / 3 : ℝ) = 2 ∧
      ((example2Threshold (2 / 3 : ℝ) - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) < 1 ∧
      let μ : Measure (ℕ → ℕ) := Measure.infinitePi (Function.const ℕ ν)
      let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
      μ {ω : ℕ → ℕ | Filter.liminf
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
          atTop = ((-2 : ℝ) : EReal)} = 1 ∧
        ∀ l : ℤ, -2 ≤ l →
          μ {ω : ℕ → ℕ | ∃ᶠ n : ℕ in atTop,
            (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1 := by
  obtain ⟨hprob, hpos, hstrict, hmono, _, hasymp⟩ :=
    stepHazardMeasure_props (C := 2 / 3) (by norm_num)
  have hm_eq : example2Threshold (2 / 3 : ℝ) = 2 := by
    rw [example2Threshold_def]
    have hfl : ⌊(1 : ℝ) / (2 / 3 : ℝ)⌋₊ = 1 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    omega
  have hlt : ((example2Threshold (2 / 3 : ℝ) - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) < 1 := by
    rw [hm_eq]; norm_num
  have hiid : IsIIDSample (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i) (stepHazardMeasure (2 / 3))
      (Measure.infinitePi (Function.const ℕ (stepHazardMeasure (2 / 3)))) :=
    isIIDSample_eval_infinitePi _
  obtain ⟨hliminf, _, _, hhits⟩ := example2_repaired (by norm_num) (by norm_num) hiid hpos hmono
    hasymp hlt
  refine ⟨stepHazardMeasure (2 / 3), hprob, hpos, hstrict, hmono, hasymp, hm_eq, hlt, ?_, ?_⟩
  · rw [hm_eq, Nat.cast_ofNat] at hliminf; simpa using hliminf
  · intro l hl; exact hhits l (by rw [hm_eq]; exact hl)

/-- Concrete boundary counterexample at `C = 1 / 2` (`m = example2Threshold (1 / 2) = 3`, where
`(m - 1) * C = 1`): there exists a full-support probability measure `ν` on `ℕ` with strictly
increasing `stepLogTail ν` on `Set.Ici 1` and `stepLogTail ν n / log (log n) → 1 / 2` such that
`∑_k exp (-exp (2 * stepLogTail ν (k + 1)))` converges, `liminf (sampleMax ξ n ω - charLevel ν n)`
equals `-2` with probability `1` (and `-3` with probability `0`), and
`sampleMax ξ n ω ≤ charLevel ν n - 3` infinitely often has probability `0`. -/
theorem example2_boundary_counterexample :
    ∃ (ν : Measure ℕ), IsProbabilityMeasure ν ∧ (∀ i : ℕ, ν {i} ≠ 0) ∧
      StrictMonoOn (stepLogTail ν) (Set.Ici 1) ∧ Monotone (stepLogTail ν) ∧
      Tendsto (fun n : ℕ ↦ stepLogTail ν n / Real.log (Real.log (n : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) ∧
      example2Threshold (1 / 2 : ℝ) = 3 ∧
      ((example2Threshold (1 / 2 : ℝ) - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 ∧
      Summable (fun k : ℕ ↦
        Real.exp (-Real.exp (((example2Threshold (1 / 2 : ℝ) - 1 : ℕ) : ℝ) *
          stepLogTail ν (k + 1)))) ∧
      let μ : Measure (ℕ → ℕ) := Measure.infinitePi (Function.const ℕ ν)
      let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
      μ {ω : ℕ → ℕ | Filter.liminf
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
          atTop = ((-2 : ℝ) : EReal)} = 1 ∧
        μ {ω : ℕ → ℕ | Filter.liminf
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
          atTop = ((-3 : ℝ) : EReal)} = 0 ∧
        μ {ω : ℕ → ℕ | ∃ᶠ n : ℕ in atTop,
          (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 3} = 0 ∧
        μ {ω : ℕ → ℕ | ∃ᶠ n : ℕ in atTop,
          (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - 3} = 0 := by
  obtain ⟨hprob, hpos, hstrict, hmono, hstep_eq, hasymp⟩ :=
    stepHazardMeasure_props (C := 1 / 2) (by norm_num)
  set ν : Measure ℕ := stepHazardMeasure (1 / 2)
  have hm_eq : example2Threshold (1 / 2 : ℝ) = 3 := by
    rw [example2Threshold_def]
    have hfl : ⌊(1 : ℝ) / (1 / 2 : ℝ)⌋₊ = 2 := by norm_num
    omega
  have hbdry : ((example2Threshold (1 / 2 : ℝ) - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by
    rw [hm_eq]; norm_num
  have hconv2 : Summable (fun k : ℕ ↦ Real.exp (-Real.exp ((2 : ℝ) * stepLogTail ν (k + 1)))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff 5).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
    have h2r : (2 : ℝ) * stepLogTail ν (k + 1) =
        Real.log (Real.log ((k + 5 : ℕ) : ℝ)) + 2 := by
      rw [hstep_eq (k + 1) (Nat.succ_pos k), show k + 1 + 4 = k + 5 by omega]; ring
    have hL1_pos : 0 < Real.log ((k + 5 : ℕ) : ℝ) :=
      zero_lt_one.trans (one_lt_log_nat (Nat.le_add_left 5 k))
    have hexp2_ge2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    have hexp_ge : 2 * Real.log ((k + 5 : ℕ) : ℝ) ≤ Real.exp ((2 : ℝ) * stepLogTail ν (k + 1)) := by
      rw [h2r, Real.exp_add, Real.exp_log hL1_pos]
      linarith [mul_le_mul_of_nonneg_left hexp2_ge2 hL1_pos.le]
    calc Real.exp (-Real.exp ((2 : ℝ) * stepLogTail ν (k + 1)))
        ≤ Real.exp (-(2 * Real.log ((k + 5 : ℕ) : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
      _ = 1 / ((k + 5 : ℕ) : ℝ) ^ 2 := by
          rw [Real.exp_neg, show 2 * Real.log ((k + 5 : ℕ) : ℝ) =
            ((2 : ℕ) : ℝ) * Real.log ((k + 5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
            Real.exp_log (by positivity), one_div]
  have hdiv1 : ¬ Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((2 - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) := by
    intro hsum1
    obtain ⟨N, hN⟩ :=
      (tendsto_log2_nat_atTop.eventually_ge_atTop (2 : ℝ)).exists_forall_of_atTop
    apply mt (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) (N + 5)).mp
      Real.not_summable_one_div_natCast
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_nat_add_iff N).mpr hsum1)
    set m : ℕ := j + (N + 5)
    have hm_ge : N ≤ m := by omega
    have hL1_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat (by omega))
    have hr_le : ((2 - 1 : ℕ) : ℝ) * stepLogTail ν (j + N + 1) ≤ Real.log (Real.log (m : ℝ)) := by
      rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, one_mul, hstep_eq _ (Nat.succ_pos _),
        show j + N + 1 + 4 = m by omega]
      linarith [hN m hm_ge]
    have hexp_le : Real.exp (((2 - 1 : ℕ) : ℝ) * stepLogTail ν (j + N + 1)) ≤ Real.log (m : ℝ) :=
      (Real.exp_le_exp.mpr hr_le).trans_eq (Real.exp_log hL1_pos)
    calc 1 / (m : ℝ)
        = Real.exp (-Real.log (m : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ ≤ Real.exp (-Real.exp (((2 - 1 : ℕ) : ℝ) * stepLogTail ν (j + N + 1))) :=
          Real.exp_le_exp.mpr (neg_le_neg hexp_le)
  have hiid : IsIIDSample (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i) ν
      (Measure.infinitePi (Function.const ℕ ν)) :=
    isIIDSample_eval_infinitePi ν
  have : IsProbabilityMeasure (Measure.infinitePi (Function.const ℕ ν)) :=
    hiid.isProbabilityMeasure_left
  have htend := example2_tendsto_stepLogTail (by norm_num : (0 : ℝ) < 1 / 2) hasymp
  obtain ⟨hliminf2, _, hle3_zero⟩ :=
    liminf_sampleMax_sub_eq_neg_of_conv_div hiid hpos hmono htend (by omega : 1 ≤ 2) hconv2 hdiv1
  have hliminf2' : Measure.infinitePi (Function.const ℕ ν)
      {ω : ℕ → ℕ | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax (fun i q ↦ q i) n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-2 : ℝ) : EReal)} = 1 := by
    simpa using hliminf2
  have hle3_zero' : Measure.infinitePi (Function.const ℕ ν)
      {ω : ℕ → ℕ | ∃ᶠ n : ℕ in atTop,
        (sampleMax (fun i q ↦ q i) n ω : ℤ) ≤ (charLevel ν n : ℤ) - 3} = 0 := by
    simpa using hle3_zero
  have heq3_zero : Measure.infinitePi (Function.const ℕ ν)
      {ω : ℕ → ℕ | ∃ᶠ n : ℕ in atTop,
        (sampleMax (fun i q ↦ q i) n ω : ℤ) = (charLevel ν n : ℤ) - 3} = 0 :=
    measure_mono_null (fun _ hω ↦ hω.mono fun _ hn ↦ hn.le) hle3_zero'
  have hliminf3_zero : Measure.infinitePi (Function.const ℕ ν)
      {ω : ℕ → ℕ | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax (fun i q ↦ q i) n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-3 : ℝ) : EReal)} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) heq3_zero
    let u : ℕ → ℤ := fun n ↦ (sampleMax (fun i q ↦ q i) n ω : ℤ) - (charLevel ν n : ℤ)
    have hfun : (fun n : ℕ ↦
        (((sampleMax (fun i q ↦ q i) n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) =
          fun n : ℕ ↦ ((u n : ℝ) : EReal) := by ext n; dsimp only [u]; push_cast; rfl
    rw [Set.mem_ofPred_eq, hfun, show ((-3 : ℝ) : EReal) = (((-3 : ℤ) : ℝ) : EReal) by norm_num,
      ereal_liminf_intCast_eq_coe_iff u (-3)] at hω
    exact hω.2.mono fun n hn ↦ by dsimp only [u] at hn; omega
  exact ⟨ν, hprob, hpos, hstrict, hmono, hasymp, hm_eq, hbdry,
    by rw [hm_eq, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]; exact hconv2,
    hliminf2', hliminf3_zero, hle3_zero', heq3_zero⟩

end Example2DoubleLogHazard

end Papers.arxiv_2503_20487
