module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2504_12196.Defs
public import Papers.arxiv_2504_12196.SecondMoment

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 7: Sparse Logarithmic Regime

Formalization of Section 7 and Theorem 1.6 of
Dudek–Frieze–Pegden (*Loose paths in random ordered hypergraphs*, `arXiv:2504.12196`, rev.
2026-04-02), establishing existence of the threshold scale $\ell_0$ (`Claim 7.1`), the
first-moment upper bound (`Section 7.1`), the second-moment lower bound (`Section 7.2`), and
their combination in `sec7_theorem_1_6`.

## Main declarations

- `Papers.arxiv_2504_12196.exists_ell0_eq_one`: Claim 7.1 (`L804–845`), existence of
  `1 ≪ ℓ₀ = O(log n)` solving `(n / ℓ₀)^(r - 1 + 1 / ℓ₀) * p = 1`.
- `Papers.arxiv_2504_12196.sec7_upper_bound`: Section 7.1 (`L847–856`), a.a.s. upper bound
  `maxOrderedLoosePathLength H ≤ C₂ * ℓ₀`.
- `Papers.arxiv_2504_12196.sec7_lower_bound`: Section 7.2 (`L858–894`), a.a.s. lower bound
  `c₁ * ℓ₀ ≤ maxOrderedLoosePathLength H`.
- `Papers.arxiv_2504_12196.sec7_theorem_1_6`: combined Theorem 1.6.

## Source correspondence

- `LongOrderedPaths_rev_4_1_2026.tex`, Section 7 (`\label{sec:7}`, L800–894) and Section 1
  Theorem 1.6 (`\label{thm:main4}`, L255–265):
  - Claim 7.1 (`L804–845`): `exists_ell0_eq_one`.
  - Section 7.1 (`L847–856`): `sec7_upper_bound`.
  - Section 7.2 (`L858–894`): `sec7_lower_bound`.
  - Theorem 1.6 (`L255–265`, `L800–894`): `sec7_theorem_1_6`.

## Formalization Notes

None. (In Section 7.2, `L883`, the sum of `ℓ` geometric terms bounded by `(n^(1/ℓ₀))^a` is
bounded rigorously by `ℓ * n^(ℓ / ℓ₀)` without assuming `n^(1/ℓ₀) ≥ 2`.)
-/

public section

namespace Papers.arxiv_2504_12196

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real
open scoped unitInterval

/-! ### Claim 7.1: Existence of threshold scale `ℓ₀` -/

section Claim71

private lemma eventually_log_le_rpow {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ α := by
  have hlo : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] (fun x : ℝ ↦ x ^ α) :=
    _root_.isLittleO_log_rpow_atTop hα
  filter_upwards [hlo.bound zero_lt_one, Filter.eventually_ge_atTop 1] with x hx hx1
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [one_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hx
  exact hx

private lemma eventually_log_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ c * x := by
  have hlo : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    _root_.isLittleO_log_rpow_atTop zero_lt_one
  filter_upwards [hlo.bound hc, Filter.eventually_ge_atTop 1] with x hx hx1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.rpow_one, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by linarith)] at hx
  exact hx

/-- **Claim 7.1** (`L804–845`): for `3 ≤ r`, `1 ≪ ω ≪ log n`, and
`1 / n^(r - 1 + 1 / ω) ≤ p = O((log n)^(r - 1) / n^(r - 1))`, there exists `ℓ₀ : ℕ → ℝ`
satisfying `1 ≪ ℓ₀ = O(log n)` and eventually
`((n : ℝ) / ℓ₀ n) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) * p n = 1`. -/
theorem exists_ell0_eq_one {r : ℕ} (hr : 3 ≤ r) {ω : ℕ → ℝ}
    (hω_top : Filter.Tendsto ω Filter.atTop Filter.atTop)
    (hω_ll : IsMuchLess ω (fun n ↦ Real.log (n : ℝ))) {p : ℕ → I}
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop,
      1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ω n) ≤ (p n : ℝ))
    (hp_high : (fun n : ℕ ↦ (p n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1))) :
    ∃ ℓ₀ : ℕ → ℝ, Filter.Tendsto ℓ₀ Filter.atTop Filter.atTop ∧
      ℓ₀ =O[Filter.atTop] (fun n ↦ Real.log (n : ℝ)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) / ℓ₀ n) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) * (p n : ℝ) = 1 := by
  have hr1_cast : ((r : ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rcases hp_high.bound with ⟨C, hC⟩
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let d : ℝ := max 2 (C' * Real.exp 1 + 1)
  have hd_ge2 : 2 ≤ d := le_max_left _ _
  have hd_pos : 0 < d := by linarith
  have hd_gt : C' * Real.exp 1 < d := by linarith [le_max_right 2 (C' * Real.exp 1 + 1)]
  have hd_pow_ge : d ≤ d ^ (r - 1) := le_self_pow₀ (by linarith) (by omega)
  have hd_const_lt : C' / d ^ (r - 1) * Real.exp (1 / d) ≤ 1 := by
    have hexp_le : Real.exp (1 / d) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (div_le_one_of_le₀ (by linarith) hd_pos.le)
    have hdiv_le : C' / d ^ (r - 1) ≤ C' / d :=
      div_le_div_of_nonneg_left hC'_pos.le hd_pos hd_pow_ge
    calc C' / d ^ (r - 1) * Real.exp (1 / d)
        ≤ (C' / d) * Real.exp 1 :=
          mul_le_mul hdiv_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (C' * Real.exp 1) / d := by ring
      _ ≤ 1 := (div_le_one hd_pos).mpr hd_gt.le
  let x₁ : ℕ → ℝ := fun n ↦ Real.log (ω n)
  let x₂ : ℕ → ℝ := fun n ↦ d * Real.log (n : ℝ)
  let f : ℕ → ℝ → ℝ := fun n x ↦ ((n : ℝ) / x) ^ ((r : ℝ) - 1 + 1 / x) * (p n : ℝ)
  have hu_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hx₁_top : Filter.Tendsto x₁ Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hω_top
  have hω_le_log : ∀ᶠ n : ℕ in Filter.atTop, ω n ≤ Real.log (n : ℝ) := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ω n / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
      (isMuchLess_iff _ _).mp hω_ll
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_ge_atTop 3] with n hn hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact ((div_lt_one hlog_pos).mp hn).le
  have h_log_omega_half : ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.log (ω n) ≤ ω n := by
    filter_upwards [hω_top.eventually (eventually_log_le_mul (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn
    linarith
  have h_exp_div : ∀ᶠ t : ℝ in Filter.atTop, t ≤ Real.exp t / (2 * t) := by
    have hlo : (fun t : ℝ ↦ t ^ 2) =o[Filter.atTop] Real.exp := Real.isLittleO_pow_exp_atTop
    filter_upwards [hlo.bound (by norm_num : (0 : ℝ) < 1 / 2), Filter.eventually_ge_atTop 1]
      with t ht ht1
    have ht_pos : 0 < t := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg t), Real.norm_of_nonneg (Real.exp_pos t).le] at ht
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h_rlog_le : ∀ᶠ t : ℝ in Filter.atTop, (r : ℝ) * Real.log t ≤ t / 2 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    filter_upwards [eventually_log_le_mul (by positivity : 0 < 1 / (2 * (r : ℝ))),
      Filter.eventually_ge_atTop 1] with t ht _
    calc (r : ℝ) * Real.log t ≤ (r : ℝ) * (1 / (2 * (r : ℝ)) * t) :=
          mul_le_mul_of_nonneg_left ht hr_pos.le
      _ = t / 2 := by field_simp [hr_pos.ne']
  have hex_sol : ∀ᶠ n : ℕ in Filter.atTop, ∃ x ∈ Set.Icc (x₁ n) (x₂ n), f n x = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 3, hp_low, hC,
      hω_top.eventually_ge_atTop (Real.exp 1), hx₁_top.eventually_ge_atTop 1, hω_le_log,
      h_log_omega_half, hu_top.eventually_ge_atTop 2, hu_top.eventually h_exp_div,
      hu_top.eventually h_rlog_le] with
        n hn3 hplow hphigh hωe hx1_ge1 hωlog h2logω hu2 hhexp hrlog
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_gt1 : 1 < Real.log (n : ℝ) := by
      have hexp1 : Real.exp 1 < (n : ℝ) :=
        lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
          (by exact_mod_cast hn3)
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hx1_pos : 0 < x₁ n := by linarith
    have hu_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hx1_le_u : x₁ n ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by linarith [Real.exp_pos 1]) hωlog
    have hu_le_log : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hlog_pos
      linarith
    have hx12 : x₁ n ≤ x₂ n := by
      calc x₁ n ≤ Real.log (Real.log (n : ℝ)) := hx1_le_u
        _ ≤ Real.log (n : ℝ) := hu_le_log
        _ ≤ d * Real.log (n : ℝ) := le_mul_of_one_le_left hlog_pos.le (by linarith)
    have hfx1 : 1 ≤ f n (x₁ n) := by
      have hω_pos : 0 < ω n := by linarith [Real.exp_pos 1]
      have hdiff_lb : 1 / (2 * Real.log (Real.log (n : ℝ))) ≤ 1 / x₁ n - 1 / ω n := by
        have h1 : 1 / ω n ≤ 1 / (2 * x₁ n) :=
          one_div_le_one_div_of_le (by positivity) h2logω
        have h2 : 1 / (2 * x₁ n) = 1 / x₁ n - 1 / (2 * x₁ n) := by ring
        have h3 : 1 / (2 * Real.log (Real.log (n : ℝ))) ≤ 1 / (2 * x₁ n) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have hx1_pow_ub : x₁ n ^ ((r : ℝ) - 1 + 1 / x₁ n) ≤
          (Real.log (Real.log (n : ℝ))) ^ (r : ℝ) := by
        have h1 : x₁ n ^ ((r : ℝ) - 1 + 1 / x₁ n) ≤ x₁ n ^ (r : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1_ge1
          have : 1 / x₁ n ≤ 1 := div_le_one_of_le₀ hx1_ge1 hx1_pos.le
          linarith
        have h2 : x₁ n ^ (r : ℝ) ≤ (Real.log (Real.log (n : ℝ))) ^ (r : ℝ) :=
          Real.rpow_le_rpow hx1_pos.le hx1_le_u (by positivity)
        exact h1.trans h2
      have hbase_ge :
          (n : ℝ) ^ (1 / (2 * Real.log (Real.log (n : ℝ)))) /
              (Real.log (Real.log (n : ℝ))) ^ (r : ℝ) ≤ f n (x₁ n) := by
        have hr1_exp : (n : ℝ) ^ ((r : ℝ) - 1 + 1 / x₁ n) / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ω n) =
            (n : ℝ) ^ (1 / x₁ n - 1 / ω n) := by
          rw [← Real.rpow_sub hn_pos]
          congr 1; ring
        calc (n : ℝ) ^ (1 / (2 * Real.log (Real.log (n : ℝ)))) /
              (Real.log (Real.log (n : ℝ))) ^ (r : ℝ)
            ≤ (n : ℝ) ^ (1 / x₁ n - 1 / ω n) / x₁ n ^ ((r : ℝ) - 1 + 1 / x₁ n) :=
              div_le_div₀ (by positivity)
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 hdiff_lb)
                (by positivity) hx1_pow_ub
          _ = ((n : ℝ) / x₁ n) ^ ((r : ℝ) - 1 + 1 / x₁ n) *
                (1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ω n)) := by
              rw [Real.div_rpow hn_pos.le hx1_pos.le, ← hr1_exp]; ring
          _ ≤ ((n : ℝ) / x₁ n) ^ ((r : ℝ) - 1 + 1 / x₁ n) * (p n : ℝ) :=
              mul_le_mul_of_nonneg_left hplow (by positivity)
      have hexp_ge1 : 1 ≤ (n : ℝ) ^ (1 / (2 * Real.log (Real.log (n : ℝ)))) /
          (Real.log (Real.log (n : ℝ))) ^ (r : ℝ) := by
        have h_eq1 : (n : ℝ) ^ (1 / (2 * Real.log (Real.log (n : ℝ)))) =
            Real.exp (Real.exp (Real.log (Real.log (n : ℝ))) /
              (2 * Real.log (Real.log (n : ℝ)))) := by
          rw [Real.rpow_def_of_pos hn_pos, Real.exp_log hlog_pos]
          congr 1; ring
        have h_eq2 : (Real.log (Real.log (n : ℝ))) ^ (r : ℝ) =
            Real.exp ((r : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) := by
          rw [Real.rpow_def_of_pos hu_pos]; ring_nf
        rw [h_eq1, h_eq2, ← Real.exp_sub, Real.one_le_exp_iff]
        linarith
      exact hexp_ge1.trans hbase_ge
    have hfx2 : f n (x₂ n) ≤ 1 := by
      have hx2_ge2 : 2 ≤ x₂ n := by
        calc (2 : ℝ) = 2 * 1 := by ring
          _ ≤ d * Real.log (n : ℝ) := mul_le_mul hd_ge2 hlog_gt1.le (by norm_num) hd_pos.le
      have hx2_pos : 0 < x₂ n := by linarith
      have hp_ub : (p n : ℝ) ≤ C' * ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) := by
        rw [Real.norm_of_nonneg (p n).2.1, Real.norm_of_nonneg (by positivity)] at hphigh
        exact hphigh.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
      have hsplit : ((n : ℝ) / x₂ n) ^ ((r : ℝ) - 1 + 1 / x₂ n) =
          ((n : ℝ) / x₂ n) ^ (r - 1) * ((n : ℝ) / x₂ n) ^ (1 / x₂ n) := by
        rw [Real.rpow_add (div_pos hn_pos hx2_pos), hr1_cast, Real.rpow_natCast]
      have hmain : ((n : ℝ) / x₂ n) ^ (r - 1) *
          (C' * ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1))) = C' / d ^ (r - 1) := by
        dsimp only [x₂]
        rw [div_pow, mul_pow]
        field_simp [hn_pos.ne', hlog_pos.ne', hd_pos.ne']
      have htail_le : ((n : ℝ) / x₂ n) ^ (1 / x₂ n) ≤ Real.exp (1 / d) := by
        have hbase : (n : ℝ) / x₂ n ≤ (n : ℝ) := div_le_self hn_pos.le (by linarith)
        have hrp := Real.rpow_le_rpow (div_pos hn_pos hx2_pos).le hbase
          (by positivity : 0 ≤ 1 / x₂ n)
        have h_n : (n : ℝ) ^ (1 / x₂ n) = Real.exp (1 / d) := by
          rw [Real.rpow_def_of_pos hn_pos]
          dsimp only [x₂]
          congr 1
          field_simp [hlog_pos.ne', hd_pos.ne']
        exact hrp.trans_eq h_n
      calc f n (x₂ n)
          ≤ ((n : ℝ) / x₂ n) ^ ((r : ℝ) - 1 + 1 / x₂ n) *
              (C' * ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1))) :=
            mul_le_mul_of_nonneg_left hp_ub (by positivity)
        _ = (((n : ℝ) / x₂ n) ^ (r - 1) *
              (C' * ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)))) *
              ((n : ℝ) / x₂ n) ^ (1 / x₂ n) := by rw [hsplit]; ring
        _ = (C' / d ^ (r - 1)) * ((n : ℝ) / x₂ n) ^ (1 / x₂ n) := by rw [hmain]
        _ ≤ (C' / d ^ (r - 1)) * Real.exp (1 / d) :=
            mul_le_mul_of_nonneg_left htail_le (by positivity)
        _ ≤ 1 := hd_const_lt
    have hcont : ContinuousOn (f n) (Set.Icc (x₁ n) (x₂ n)) := by
      have hbase : ContinuousOn (fun x : ℝ ↦ (n : ℝ) / x) (Set.Icc (x₁ n) (x₂ n)) :=
        continuousOn_const.div continuousOn_id (fun x hx ↦ by linarith [hx.1])
      have hexp : ContinuousOn (fun x : ℝ ↦ (r : ℝ) - 1 + 1 / x) (Set.Icc (x₁ n) (x₂ n)) :=
        continuousOn_const.add
          (continuousOn_const.div continuousOn_id (fun x hx ↦ by linarith [hx.1]))
      have hrpow : ContinuousOn (fun x : ℝ ↦ ((n : ℝ) / x) ^ ((r : ℝ) - 1 + 1 / x))
          (Set.Icc (x₁ n) (x₂ n)) :=
        hbase.rpow hexp (fun x hx ↦ Or.inl (div_ne_zero hn_pos.ne' (by linarith [hx.1])))
      exact hrpow.mul continuousOn_const
    exact intermediate_value_Icc' hx12 hcont ⟨hfx2, hfx1⟩
  classical
  let ℓ₀ : ℕ → ℝ := fun n ↦
    if h : ∃ x ∈ Set.Icc (x₁ n) (x₂ n), f n x = 1 then Classical.choose h else x₂ n
  have hℓ₀_spec : ∀ᶠ n : ℕ in Filter.atTop, ℓ₀ n ∈ Set.Icc (x₁ n) (x₂ n) ∧ f n (ℓ₀ n) = 1 := by
    filter_upwards [hex_sol] with n hn
    dsimp only [ℓ₀]
    simp only [hn, ↓reduceDIte]
    exact Classical.choose_spec hn
  refine ⟨ℓ₀, ?_, ?_, hℓ₀_spec.mono fun _ h ↦ h.2⟩
  · exact Filter.tendsto_atTop_mono' Filter.atTop
      (hℓ₀_spec.mono fun _ h ↦ h.1.1) hx₁_top
  · refine Asymptotics.isBigO_iff.mpr ⟨d, ?_⟩
    filter_upwards [hℓ₀_spec, hx₁_top.eventually_ge_atTop 0, Filter.eventually_ge_atTop 1]
      with n ⟨hIcc, _⟩ hx1_nn hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hℓ₀_nn : 0 ≤ ℓ₀ n := hx1_nn.trans hIcc.1
    rw [Real.norm_of_nonneg hℓ₀_nn, Real.norm_of_nonneg hlog_nn]
    exact hIcc.2

end Claim71

/-! ### Section 7.1 upper bound and Section 7.2 lower bound -/

section Section7Bounds

private lemma choose_le_exp_mul_div_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hdesc : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k)
  have hexp : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k)
    rwa [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]] at h2
  have hkpos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos (by exact_mod_cast hk) k
  have hmul : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (Real.exp 1 * (n : ℝ)) ^ k := calc
    (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
    _ = ((k.factorial : ℝ) * (n.choose k : ℝ)) * (Real.exp 1) ^ k := by ring
    _ ≤ (n : ℝ) ^ k * (Real.exp 1) ^ k := mul_le_mul_of_nonneg_right hdesc (by positivity)
    _ = (Real.exp 1 * (n : ℝ)) ^ k := by ring
  rw [div_pow]; exact (le_div_iff₀ hkpos).mpr hmul

private lemma eventually_log_le_rpow_half :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hlo : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    _root_.isLittleO_log_rpow_atTop (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlo.bound zero_lt_one),
    Filter.eventually_ge_atTop 1] with n hn hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rw [one_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hn
  exact hn

/-- **Section 7.1 upper bound** (`L847–856`): given `3 ≤ r`, `ℓ₀ → ∞`, `ℓ₀ = O(log n)`, and
`((n : ℝ) / ℓ₀ n)^((r : ℝ) - 1 + 1 / ℓ₀ n) * p n = 1` eventually, there exists `C₂ > 0` such
that a.a.s. `maxOrderedLoosePathLength H ≤ C₂ * ℓ₀ n`. -/
theorem sec7_upper_bound {r : ℕ} (hr : 3 ≤ r) {p : ℕ → I} {ℓ₀ : ℕ → ℝ}
    (hℓ₀_top : Filter.Tendsto ℓ₀ Filter.atTop Filter.atTop)
    (hℓ₀_O : ℓ₀ =O[Filter.atTop] (fun n ↦ Real.log (n : ℝ)))
    (hℓ₀_eq : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) / ℓ₀ n) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) * (p n : ℝ) = 1) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      HoldsAAS (r := r) p (fun n H ↦ (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * ℓ₀ n) := by
  have hr1_cast : ((r : ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let C₂ : ℝ := 2 * Real.exp 1
  have hC₂_pos : 0 < C₂ := by positivity
  let ℓ : ℕ → ℕ := fun n ↦ ⌈C₂ * ℓ₀ n⌉₊
  have hell_top : Filter.Tendsto ℓ Filter.atTop Filter.atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact Filter.tendsto_atTop_mono' Filter.atTop
      (Filter.Eventually.of_forall fun n ↦ Nat.le_ceil _)
      (Filter.Tendsto.const_mul_atTop hC₂_pos hℓ₀_top)
  rcases hℓ₀_O.bound with ⟨C, hC⟩
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hn_half : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨C₂, hC₂_pos, holdsAAS_of_compl_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp hell_top)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop 2, hℓ₀_top.eventually_ge_atTop 1, hℓ₀_eq, hC,
    eventually_log_le_rpow_half, hn_half.eventually_ge_atTop (2 * ((r : ℝ) - 1) * C')]
    with n hn2 hℓ₀1 heq hC_n hlog_n hn_big
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
  have hℓ₀_pos : 0 < ℓ₀ n := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hC₂_gt1 : 1 ≤ C₂ := by
    have : (2 : ℝ) < C₂ := by
      dsimp [C₂]; linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    linarith
  have hℓ_ge_ℓ₀ : ℓ₀ n ≤ (ℓ n : ℝ) := by
    calc ℓ₀ n = 1 * ℓ₀ n := (one_mul _).symm
      _ ≤ C₂ * ℓ₀ n := mul_le_mul_of_nonneg_right hC₂_gt1 hℓ₀_pos.le
      _ ≤ (ℓ n : ℝ) := Nat.le_ceil _
  have hell_ge1 : 1 ≤ ℓ n := Nat.one_le_cast.mp (hℓ₀1.trans hℓ_ge_ℓ₀)
  have hsub : {ω : EdgeConfig r (Fin n) |
      ¬ ((maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ) ≤ C₂ * ℓ₀ n)} ⊆
      {ω : EdgeConfig r (Fin n) | ℓ n ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, not_le] at hω
    exact Nat.ceil_le.mpr hω.le
  have hmarkov := (measureReal_mono hsub).trans
    (hypergraphMeasure_real_le_maxOrderedLoosePathLength (V := Fin n) (p n) (by omega) hell_ge1)
  rw [Fintype.card_fin] at hmarkov
  refine hmarkov.trans ?_
  set k := ℓ n * (r - 1) + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hch := choose_le_exp_mul_div_pow n hk1
  have hℓ₀_ub : ℓ₀ n ≤ C' * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.norm_of_nonneg hℓ₀_pos.le, Real.norm_of_nonneg hlog_nn] at hC_n
    calc ℓ₀ n ≤ C * Real.log (n : ℝ) := hC_n
      _ ≤ C' * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left C 1) hlog_nn
      _ ≤ C' * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hlog_n hC'_pos.le
  have h_n_ge_base : 2 * ((r : ℝ) - 1) * ℓ₀ n ≤ (n : ℝ) := by
    have h1 : 2 * ((r : ℝ) - 1) * ℓ₀ n ≤ 2 * ((r : ℝ) - 1) * C' * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have : (0 : ℝ) < 2 * ((r : ℝ) - 1) := by positivity
      nlinarith
    have h2 : 2 * ((r : ℝ) - 1) * C' * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hn_big (by positivity : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
      rwa [← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        Real.rpow_one] at hmul
    exact h1.trans h2
  have hk_lb : C₂ * ((r : ℝ) - 1) * ℓ₀ n ≤ (k : ℝ) := by
    have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := hr1_pos.le
    have hceil : C₂ * ℓ₀ n ≤ (ℓ n : ℝ) := Nat.le_ceil _
    dsimp only [k]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hr1_cast]
    nlinarith
  let A : ℝ := (n : ℝ) / (2 * ((r : ℝ) - 1) * ℓ₀ n)
  have hA_ge1 : 1 ≤ A := (one_le_div (by positivity)).mpr h_n_ge_base
  have hA_pos : 0 < A := by linarith
  have hexp_div_le : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ A := by
    have h1 : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤
        Real.exp 1 * (n : ℝ) / (C₂ * ((r : ℝ) - 1) * ℓ₀ n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hk_lb
    refine h1.trans_eq ?_
    dsimp only [A, C₂]
    field_simp [(Real.exp_pos 1).ne']
  have hAk : A ^ k = (A ^ ((r : ℝ) - 1 + 1 / (ℓ n : ℝ))) ^ ℓ n := by
    rw [← Real.rpow_natCast A k, ← Real.rpow_natCast (A ^ _), ← Real.rpow_mul hA_pos.le]
    congr 1
    have hℓ_ne : (ℓ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [k]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hr1_cast]
    field_simp [hℓ_ne]
  have hexp_le : (r : ℝ) - 1 + 1 / (ℓ n : ℝ) ≤ (r : ℝ) - 1 + 1 / ℓ₀ n := by
    linarith [one_div_le_one_div_of_le hℓ₀_pos hℓ_ge_ℓ₀]
  have hAr : A ^ ((r : ℝ) - 1 + 1 / (ℓ n : ℝ)) ≤ A ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) :=
    Real.rpow_le_rpow_of_exponent_le hA_ge1 hexp_le
  have hAr_eq : A ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) * (p n : ℝ) =
      (1 / (2 * ((r : ℝ) - 1))) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) := by
    have hA_eq : A = (1 / (2 * ((r : ℝ) - 1))) * ((n : ℝ) / ℓ₀ n) := by
      dsimp only [A]
      field_simp [hr1_pos.ne', hℓ₀_pos.ne']
    rw [hA_eq, Real.mul_rpow (by positivity) (div_pos hn_pos hℓ₀_pos).le, mul_assoc, heq, mul_one]
  have hbase_half : (1 / (2 * ((r : ℝ) - 1))) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) ≤ 1 / 2 := by
    have hr1_ge2 : (2 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
    have h1 : (1 / (2 * ((r : ℝ) - 1))) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) ≤
        (1 / (2 * ((r : ℝ) - 1))) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by
        rw [div_le_one (by positivity)]; linarith) (by linarith [div_pos one_pos hℓ₀_pos])
    rw [Real.rpow_one] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc (n.choose k : ℝ) * (p n : ℝ) ^ ℓ n
      ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * (p n : ℝ) ^ ℓ n :=
        mul_le_mul_of_nonneg_right hch (pow_nonneg (p n).2.1 _)
    _ ≤ A ^ k * (p n : ℝ) ^ ℓ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hexp_div_le k)
          (pow_nonneg (p n).2.1 _)
    _ = (A ^ ((r : ℝ) - 1 + 1 / (ℓ n : ℝ)) * (p n : ℝ)) ^ ℓ n := by
        rw [hAk, mul_pow]
    _ ≤ (A ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) * (p n : ℝ)) ^ ℓ n :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) (p n).2.1)
          (mul_le_mul_of_nonneg_right hAr (p n).2.1) _
    _ ≤ (1 / 2 : ℝ) ^ ℓ n := by
        rw [hAr_eq]
        exact pow_le_pow_left₀ (by positivity) hbase_half _

private lemma eventually_log_le_rpow_sixth :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
  have hlo : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] (fun x : ℝ ↦ x ^ (1 / 6 : ℝ)) :=
    _root_.isLittleO_log_rpow_atTop (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlo.bound zero_lt_one),
    Filter.eventually_ge_atTop 1] with n hn hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rw [one_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hn
  exact hn

/-- **Section 7.2 lower bound** (`L858–894`): given `3 ≤ r`, `ℓ₀ → ∞`, `ℓ₀ = O(log n)`, and
`((n : ℝ) / ℓ₀ n)^((r : ℝ) - 1 + 1 / ℓ₀ n) * p n = 1` eventually, there exists `c₁ > 0` such
that a.a.s. `c₁ * ℓ₀ n ≤ maxOrderedLoosePathLength H`. -/
theorem sec7_lower_bound {r : ℕ} (hr : 3 ≤ r) {p : ℕ → I} {ℓ₀ : ℕ → ℝ}
    (hℓ₀_top : Filter.Tendsto ℓ₀ Filter.atTop Filter.atTop)
    (hℓ₀_O : ℓ₀ =O[Filter.atTop] (fun n ↦ Real.log (n : ℝ)))
    (hℓ₀_eq : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) / ℓ₀ n) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) * (p n : ℝ) = 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      HoldsAAS (r := r) p (fun n H ↦ c₁ * ℓ₀ n ≤ (maxOrderedLoosePathLength H : ℝ)) := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
  have hr1_cast : ((r : ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let c₁ : ℝ := 1 / (8 * ((r : ℝ) - 1))
  have hc₁_pos : 0 < c₁ := by positivity
  let ℓ : ℕ → ℕ := fun n ↦ ⌊(ℓ₀ n / 4 - 1) / ((r : ℝ) - 1)⌋₊
  rcases hℓ₀_O.bound with ⟨C, hC⟩
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h_inv_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ 2 * C' ^ 3 * ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using h0.const_mul (2 * C' ^ 3)
  have haas_nat : HoldsAAS (r := r) p (fun n H ↦ ℓ n ≤ maxOrderedLoosePathLength H) := by
    refine holdsAAS_of_compl_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h_inv_tendsto
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_)
    have hn_two_thirds : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2, hℓ₀_top.eventually_ge_atTop (4 * (r : ℝ)),
      hℓ₀_eq, hC, eventually_log_le_rpow_sixth,
      hn_two_thirds.eventually_ge_atTop (3 * C' ^ 2)]
      with n hn2 hℓ₀_big heq hC_n hlog_n hn_big
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hℓ₀_pos : 0 < ℓ₀ n := by linarith
    have hℓ₀_ge1 : 1 ≤ ℓ₀ n := by
      have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
    have harg_ge1 : 1 ≤ (ℓ₀ n / 4 - 1) / ((r : ℝ) - 1) := by
      rw [le_div_iff₀ hr1_pos]; linarith
    have hℓ_ge1 : 1 ≤ ℓ n := Nat.floor_pos.mpr harg_ge1
    set s := ℓ n * (r - 1) + 1
    have hs_le_quarter : (s : ℝ) ≤ ℓ₀ n / 4 := by
      have hfl : (ℓ n : ℝ) ≤ (ℓ₀ n / 4 - 1) / ((r : ℝ) - 1) := Nat.floor_le (by linarith)
      dsimp only [s]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hr1_cast]
      calc (ℓ n : ℝ) * ((r : ℝ) - 1) + 1
          ≤ ((ℓ₀ n / 4 - 1) / ((r : ℝ) - 1)) * ((r : ℝ) - 1) + 1 := by
            linarith [mul_le_mul_of_nonneg_right hfl hr1_pos.le]
        _ = ℓ₀ n / 4 := by field_simp [hr1_pos.ne']; ring
    have hℓ_le_ℓ₀ : (ℓ n : ℝ) ≤ ℓ₀ n := by
      have h1 : (ℓ n : ℝ) * ((r : ℝ) - 1) + 1 ≤ ℓ₀ n / 4 := by
        have h := hs_le_quarter
        dsimp only [s] at h
        rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hr1_cast] at h
      have hr1_ge1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
        linarith
      nlinarith
    have hℓ₀_ub : ℓ₀ n ≤ C' * (n : ℝ) ^ (1 / 6 : ℝ) := by
      rw [Real.norm_of_nonneg hℓ₀_pos.le, Real.norm_of_nonneg hlog_nn] at hC_n
      calc ℓ₀ n ≤ C * Real.log (n : ℝ) := hC_n
        _ ≤ C' * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left C 1) hlog_nn
        _ ≤ C' * (n : ℝ) ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hlog_n hC'_pos.le
    have hℓ_ub : (ℓ n : ℝ) ≤ C' * (n : ℝ) ^ (1 / 6 : ℝ) := hℓ_le_ℓ₀.trans hℓ₀_ub
    have hs_ub : (s : ℝ) ≤ C' * (n : ℝ) ^ (1 / 6 : ℝ) := by linarith
    have hn_cond : 3 * ℓ n * s ≤ n := by
      have hreal : (3 : ℝ) * (ℓ n : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
        calc (3 : ℝ) * (ℓ n : ℝ) * (s : ℝ)
            ≤ 3 * (C' * (n : ℝ) ^ (1 / 6 : ℝ)) * (C' * (n : ℝ) ^ (1 / 6 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hℓ_ub (by norm_num)) hs_ub
                (Nat.cast_nonneg _) (by positivity)
          _ = 3 * C' ^ 2 * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
          _ = 3 * C' ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; congr 2; norm_num
          _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right hn_big (by positivity)
          _ = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
      exact_mod_cast hreal
    have hpn_pos : 0 < (p n : ℝ) := by
      by_contra hle
      have h0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
      rw [h0, mul_zero] at heq
      exact zero_ne_one heq
    have htail := hypergraphMeasure_real_not_le_maxOrderedLoosePathLength_le (by omega) hℓ_ge1
      hpn_pos hn_cond
    dsimp only at htail
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have h2s_le_n : 2 * s ≤ n := by nlinarith
    have h2s_le_n_real : (2 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2s_le_n
    have hns_pos : (0 : ℝ) < (n : ℝ) - (s : ℝ) := by linarith
    have h_ratio_base : 2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹ ≤
        (n : ℝ) ^ (1 / ℓ₀ n) := by
      have hfrac : (s : ℝ) / ((n : ℝ) - (s : ℝ)) ≤ ℓ₀ n / (2 * (n : ℝ)) := by
        have h1 : (s : ℝ) / ((n : ℝ) - (s : ℝ)) ≤ 2 * (s : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hns_pos hn_pos]
          nlinarith [h2s_le_n_real, hs_pos]
        have h2 : 2 * (s : ℝ) / (n : ℝ) ≤ ℓ₀ n / (2 * (n : ℝ)) := by
          rw [div_le_div_iff₀ hn_pos (by positivity)]
          nlinarith [hs_le_quarter, hn_pos]
        exact h1.trans h2
      have hpow_le : ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) ≤
          (ℓ₀ n / (n : ℝ)) ^ (r - 1) / (2 : ℝ) ^ (r - 1) := by
        have h1 := pow_le_pow_left₀ (by positivity) hfrac (r - 1)
        refine h1.trans_eq ?_
        rw [div_pow, div_pow, mul_pow]; ring
      have h2_le : (2 : ℝ) / (2 : ℝ) ^ (r - 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℕ) ≤ r - 1 := by omega
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (r - 1) := pow_le_pow_right₀ (by norm_num) this
      have hpinv : (p n : ℝ)⁻¹ = ((n : ℝ) / ℓ₀ n) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) :=
        (eq_inv_of_mul_eq_one_left heq).symm
      have hcancel : (ℓ₀ n / (n : ℝ)) ^ (r - 1) * (p n : ℝ)⁻¹ =
          ((n : ℝ) / ℓ₀ n) ^ (1 / ℓ₀ n) := by
        rw [hpinv, Real.rpow_add (div_pos hn_pos hℓ₀_pos), hr1_cast, Real.rpow_natCast,
          div_pow, div_pow]
        field_simp [hn_pos.ne', hℓ₀_pos.ne']
      have hn_div_le : ((n : ℝ) / ℓ₀ n) ^ (1 / ℓ₀ n) ≤ (n : ℝ) ^ (1 / ℓ₀ n) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hn_pos.le hℓ₀_ge1) (by positivity)
      calc 2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹
          ≤ 2 * ((ℓ₀ n / (n : ℝ)) ^ (r - 1) / (2 : ℝ) ^ (r - 1)) * (p n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
              (by positivity)
        _ = (2 / (2 : ℝ) ^ (r - 1)) * ((ℓ₀ n / (n : ℝ)) ^ (r - 1) * (p n : ℝ)⁻¹) := by ring
        _ ≤ 1 * ((n : ℝ) / ℓ₀ n) ^ (1 / ℓ₀ n) := by
            rw [hcancel]; exact mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ ≤ (n : ℝ) ^ (1 / ℓ₀ n) := by rw [one_mul]; exact hn_div_le
    have h_n_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / ℓ₀ n) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    have h_ell_div_le : (ℓ n : ℝ) / ℓ₀ n ≤ 1 / 8 := by
      have h1 : (ℓ n : ℝ) * ((r : ℝ) - 1) ≤ ℓ₀ n / 4 := by
        have h := hs_le_quarter
        dsimp only [s] at h
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hr1_cast] at h
        linarith
      have h2 : (ℓ n : ℝ) * 2 ≤ ℓ₀ n / 4 := by
        have : (2 : ℝ) ≤ (r : ℝ) - 1 := by
          have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
        nlinarith [show (0 : ℝ) ≤ ℓ n by positivity]
      rw [div_le_iff₀ hℓ₀_pos]; linarith
    have h_sum_le : ∑ a ∈ Finset.Icc 1 (ℓ n),
        (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a ≤
        (ℓ n : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have hterm : ∀ a ∈ Finset.Icc 1 (ℓ n),
          (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a ≤
            (n : ℝ) ^ (1 / 8 : ℝ) := fun a ha ↦ by
        have ha_le : a ≤ ℓ n := (Finset.mem_Icc.mp ha).2
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        calc (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a
            ≤ ((n : ℝ) ^ (1 / ℓ₀ n)) ^ a := pow_le_pow_left₀ (by positivity) h_ratio_base a
          _ ≤ ((n : ℝ) ^ (1 / ℓ₀ n)) ^ ℓ n := pow_le_pow_right₀ h_n_rpow_ge1 ha_le
          _ = (n : ℝ) ^ ((ℓ n : ℝ) / ℓ₀ n) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / ℓ₀ n)), ← Real.rpow_mul hn_pos.le,
                one_div_mul_eq_div]
          _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 h_ell_div_le
      calc ∑ a ∈ Finset.Icc 1 (ℓ n),
            (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a
          ≤ ∑ _a ∈ Finset.Icc 1 (ℓ n), (n : ℝ) ^ (1 / 8 : ℝ) := Finset.sum_le_sum hterm
        _ = (ℓ n : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, show ℓ n + 1 - 1 = ℓ n by omega, nsmul_eq_mul]
    have hpow_alg : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) *
        (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) = ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹ := by
      have h3 : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) *
          (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) = (n : ℝ) := by
        rw [sq, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          ← Real.rpow_add hn_pos,
          show (1 / 6 : ℝ) + 1 / 6 + 1 / 6 + 1 / 8 + 3 / 8 = 1 by norm_num, Real.rpow_one]
      rw [div_eq_iff hn_pos.ne']
      calc ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)
          = ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
              ((n : ℝ) ^ (3 / 8 : ℝ) * ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹) := by
            rw [mul_inv_cancel₀ (by positivity), mul_one]
        _ = (((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
              (n : ℝ) ^ (3 / 8 : ℝ)) * ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹ := by ring
        _ = (n : ℝ) * ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹ := by rw [h3]
        _ = ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹ * (n : ℝ) := mul_comm _ _
    calc (hypergraphMeasure r (Fin n) (p n)).real
          {ω | ¬ ℓ n ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)}
        ≤ (2 * (ℓ n : ℝ) * (s : ℝ) / (n : ℝ)) *
            ∑ a ∈ Finset.Icc 1 (ℓ n),
              (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a := htail
      _ ≤ (2 * (ℓ n : ℝ) * (s : ℝ) / (n : ℝ)) * ((ℓ n : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_le (by positivity)
      _ = 2 * (ℓ n : ℝ) ^ 2 * (s : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) := by ring
      _ ≤ 2 * (C' * (n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (C' * (n : ℝ) ^ (1 / 6 : ℝ)) *
            (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) := by
          gcongr
      _ = 2 * C' ^ 3 * (((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) *
            (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ)) := by ring
      _ = 2 * C' ^ 3 * ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹ := by rw [hpow_alg]
  refine ⟨c₁, hc₁_pos, haas_nat.mono_eventually ?_⟩
  have hℓ₀_ge : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((r : ℝ) - 1) + 1 ≤ c₁ * ℓ₀ n := by
    filter_upwards [hℓ₀_top.eventually_ge_atTop (8 * ((r : ℝ) - 1) * (1 / ((r : ℝ) - 1) + 1))]
      with n hn
    dsimp only [c₁]
    rw [← div_le_iff₀' (by positivity : 0 < 1 / (8 * ((r : ℝ) - 1)))]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hn
  filter_upwards [hℓ₀_ge] with n hn H hle
  have hlt : (ℓ₀ n / 4 - 1) / ((r : ℝ) - 1) - 1 < (ℓ n : ℝ) := by
    dsimp only [ℓ]; linarith [Nat.lt_floor_add_one ((ℓ₀ n / 4 - 1) / ((r : ℝ) - 1))]
  have hsplit : (ℓ₀ n / 4 - 1) / ((r : ℝ) - 1) = 2 * (c₁ * ℓ₀ n) - 1 / ((r : ℝ) - 1) := by
    dsimp only [c₁]; field_simp [hr1_pos.ne']; ring
  have hcast : (ℓ n : ℝ) ≤ (maxOrderedLoosePathLength H : ℝ) := Nat.cast_le.mpr hle
  linarith

end Section7Bounds

/-! ### Theorem 1.6 combined statement -/

section Theorem16

/-- **Theorem 1.6** (`\label{thm:main4}`, `L255–265`, `L800–894`): for `3 ≤ r`, `1 ≪ ω ≪ log n`,
and `1 / n^(r - 1 + 1 / ω) ≤ p = O((log n)^(r - 1) / n^(r - 1))`, there exists
`1 ≪ ℓ₀ = O(log n)` solving `(n / ℓ₀)^(r - 1 + 1 / ℓ₀) * p = 1` such that a.a.s.
`maxOrderedLoosePathLength H = Θ(ℓ₀)`. -/
theorem sec7_theorem_1_6 {r : ℕ} (hr : 3 ≤ r) {ω : ℕ → ℝ}
    (hω_top : Filter.Tendsto ω Filter.atTop Filter.atTop)
    (hω_ll : IsMuchLess ω (fun n ↦ Real.log (n : ℝ))) {p : ℕ → I}
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop,
      1 / (n : ℝ) ^ ((r : ℝ) - 1 + 1 / ω n) ≤ (p n : ℝ))
    (hp_high : (fun n : ℕ ↦ (p n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1))) :
    ∃ ℓ₀ : ℕ → ℝ,
      Filter.Tendsto ℓ₀ Filter.atTop Filter.atTop ∧
      ℓ₀ =O[Filter.atTop] (fun n ↦ Real.log (n : ℝ)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) / ℓ₀ n) ^ ((r : ℝ) - 1 + 1 / ℓ₀ n) * (p n : ℝ) = 1) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        HoldsAAS (r := r) p (fun n H ↦
          c₁ * ℓ₀ n ≤ (maxOrderedLoosePathLength H : ℝ) ∧
            (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * ℓ₀ n) := by
  obtain ⟨ℓ₀, hℓ₀_top, hℓ₀_O, hℓ₀_eq⟩ := exists_ell0_eq_one hr hω_top hω_ll hp_low hp_high
  obtain ⟨C₂, hC₂_pos, h_ub⟩ := sec7_upper_bound hr hℓ₀_top hℓ₀_O hℓ₀_eq
  obtain ⟨c₁, hc₁_pos, h_lb⟩ := sec7_lower_bound hr hℓ₀_top hℓ₀_O hℓ₀_eq
  exact ⟨ℓ₀, hℓ₀_top, hℓ₀_O, hℓ₀_eq, c₁, C₂, hc₁_pos, hC₂_pos, h_lb.and h_ub⟩

end Theorem16

end Papers.arxiv_2504_12196
