module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.AsymptoticNormality
public import Papers.arxiv_2510_07500.StatisticalErrorBound

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Optimal `N^{1/5}` Bin Scaling, Statistical-Error Errata, and Joint Domain Witness

Formalization of the optimal `N^{1/5}` bin-count scaling minimizing the statistical-versus-
quantization error tradeoff (Section 3.2 & Appendix D.2.5), counterexamples documenting three
statement-level errata (`f_JS` α-weight typo, pointwise and `c = 0` omissions in Theorem 3.2, and
the `2/7` exponent typo in `example_paper.tex:L1777`), and a non-degenerate intended-domain
instantiation of `expected_markovGJS_stat_error_le`, all proved under standard Lean axioms.

## Main declarations

* `errata_fJS_alpha_weight_counterexample`: refutes substituting raw `α` for `α / (1 + α)` in the
  GJS generator formula (`α = 2, t = 2`).
* `errata_sta_error_pointwise_counterexample`: refutes the literal pointwise bound in Theorem 3.2
  on positive-measure constant-trajectory events of concrete positive reversible `Fin 2` chains.
* `errata_sta_error_zero_c_counterexample`: refutes Theorem 3.2 when `c = 0` (`π_min ≥ 0 / k`),
  even in expectation under stationary starts on positive irreducible aperiodic reversible chains.
* `optimal_bin_count_scaling`: proves `k* = (2 c₂ / (3 c₁))^{2/5} N^{1/5}` is the unique strict
  global minimizer of `c₁ k^{3/2} N^{-1/2} + c₂ / k` on `(0, ∞)`.
* `errata_optimal_bin_exponent_counterexample`: refutes the literal `(4 c₂ / (3 c₁))^{2/7}`
  prefactor in `example_paper.tex:L1777` at `c₁ = c₂ = N = 1`.
* `exists_theorem42_stat_error_witness`: concrete non-degenerate `Fin 2` chains jointly
  instantiating `expected_markovGJS_stat_error_le`.

## Source correspondence

* `example_paper.tex`:
  - Section 3.2, Theorem 3.2 (`\label{thm:sta-error}`, L445–452) and bin balancing (L457–462).
  - Appendix D.2.3 (`\label{sec:proof-sta-error}`, L1541–1693) and Appendix D.2.5
    (`example_paper.tex:L1777`).
* Raw `α` in place of `w = α / (1 + α)` in `f_JS` becomes negative for `α > 1`
  (`errata_fJS_alpha_weight_counterexample`).
* Theorem 3.2 (`\label{thm:sta-error}`, `example_paper.tex:L449`) omits the outer expectation
  (`errata_sta_error_pointwise_counterexample`) and permits `c = 0` in `π_min ≥ c / k`
  (`errata_sta_error_zero_c_counterexample`).
* `example_paper.tex:L1777` states `(4 c₂ / (3 c₁))^{2/7}` instead of `(2 c₂ / (3 c₁))^{2/5}`
  (`errata_optimal_bin_exponent_counterexample`; repaired in `optimal_bin_count_scaling`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Elementary Rate and Logarithm Helpers -/

section Helpers

private theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 11 / 4 := by
    have hb := (abs_sub_le_iff.mp
      (Real.exp_bound (x := (1 : ℝ)) (by norm_num) (by norm_num : 0 < 4))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hexp2 : Real.exp 2 < 8 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith [Real.exp_pos 1]
  have hpow : Real.exp (2 / 3 : ℝ) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith
  have hexp_lt : Real.exp (2 / 3 : ℝ) < 2 := by
    by_contra! hge
    have h3 : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hge 3
    linarith
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt

private theorem stat_rate_fin2_pow8_le {m : ℕ} (hm : 2 ≤ m) :
    let N : ℕ := m ^ 8
    Real.log (N : ℝ) *
        Real.sqrt ((2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) / (N : ℝ)) +
      ((2 : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (2 : ℝ)) +
      (2 : ℝ) / Real.sqrt (N : ℝ) ≤ 138 / (m : ℝ) := by
  intro N
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN_cast : (N : ℝ) = (m : ℝ) ^ 8 := by simp [N]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_cast]; positivity
  have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) :=
    (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
  have hlogN : Real.log (N : ℝ) ≤ 8 * (m : ℝ) := by
    rw [hN_cast, Real.log_pow]; push_cast; linarith
  have hlog2N : Real.log ((2 : ℝ) * (N : ℝ)) ≤ 9 * (m : ℝ) := by
    have hle : (2 : ℝ) * (N : ℝ) ≤ (m : ℝ) ^ 9 := by
      rw [hN_cast, pow_succ]; nlinarith [pow_nonneg hm_pos.le 8]
    calc Real.log ((2 : ℝ) * (N : ℝ))
        ≤ Real.log ((m : ℝ) ^ 9) := Real.log_le_log (by positivity) hle
      _ = 9 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 9 * (m : ℝ) := by linarith
  have hsqrtN : Real.sqrt (N : ℝ) = (m : ℝ) ^ 4 := by
    rw [hN_cast, show (m : ℝ) ^ 8 = ((m : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hrad : (2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) / (N : ℝ) ≤ (9 / (m : ℝ) ^ 2) ^ 2 := by
    have hnum : (2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) ≤ 72 * (m : ℝ) := by linarith
    have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    calc (2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) / (N : ℝ)
        ≤ 72 * (m : ℝ) / (m : ℝ) ^ 8 :=
          (div_le_div_of_nonneg_right hnum hN_pos.le).trans_eq (by rw [hN_cast])
      _ ≤ 81 / (m : ℝ) ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 8 := by
            rw [show (m : ℝ) ^ 8 = (m : ℝ) ^ 5 * (m : ℝ) ^ 3 by ring]
            nlinarith [pow_nonneg hm_pos.le 5]
          nlinarith [show 72 * (m : ℝ) * (m : ℝ) ^ 4 = 72 * (m : ℝ) ^ 5 by ring]
      _ = (9 / (m : ℝ) ^ 2) ^ 2 := by ring
  have ht1 : Real.log (N : ℝ) *
        Real.sqrt ((2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) / (N : ℝ)) ≤ 72 / (m : ℝ) := by
    have hsq : Real.sqrt ((2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) / (N : ℝ)) ≤
        9 / (m : ℝ) ^ 2 :=
      (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
      rw [hN_cast, Real.log_pow]; positivity
    calc Real.log (N : ℝ) *
          Real.sqrt ((2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) / (N : ℝ))
        ≤ (8 * (m : ℝ)) * (9 / (m : ℝ) ^ 2) :=
          mul_le_mul hlogN hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 72 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  have ht2 : ((2 : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (2 : ℝ)) ≤ 64 / (m : ℝ) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
      rw [hN_cast]
      have h1 : (2 : ℝ) ^ 8 ≤ (m : ℝ) ^ 8 := pow_le_pow_left₀ zero_le_two hm2 8
      linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 8 by norm_num]
    have hlog_le : Real.log (1 + (N : ℝ) / (2 : ℝ)) ≤ 8 * (m : ℝ) :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlogN
    have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    calc ((2 : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (2 : ℝ))
        ≤ ((2 : ℝ) ^ 3 / (m : ℝ) ^ 8) * (8 * (m : ℝ)) :=
          (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by rw [hN_cast])
      _ = 64 / (m : ℝ) ^ 7 := by field_simp [hm_pos.ne']; ring
      _ ≤ 64 / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]
          nlinarith [show (m : ℝ) ^ 7 = (m : ℝ) * (m : ℝ) ^ 6 by ring]
  have ht3 : (2 : ℝ) / Real.sqrt (N : ℝ) ≤ 2 / (m : ℝ) := by
    rw [hsqrtN, div_le_div_iff₀ (by positivity) hm_pos]
    have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith [show (m : ℝ) ^ 4 = (m : ℝ) * (m : ℝ) ^ 3 by ring]
  linarith [show (72 : ℝ) / (m : ℝ) + 64 / (m : ℝ) + 2 / (m : ℝ) = 138 / (m : ℝ) by ring]

private theorem gjsDiv_self_eq_zero {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (α : ℝ) : gjsDiv p p α = 0 := by
  rw [gjsDiv_eq_sum_gjsPerspective]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [gjsPerspective_def]
  rcases eq_or_lt_of_le (hp x) with hx0 | hx_pos
  · simp [← hx0]
  · have hden : gjsWeight α * p x + (1 - gjsWeight α) * p x = p x := by ring
    rw [hden, div_self hx_pos.ne', Real.log_one, mul_zero, mul_zero, add_zero]

private theorem gjsPerspective_half_zero (q : ℝ) (hq : 0 ≤ q) :
    gjsPerspective (1 / 2) 0 q = (1 / 2) * q * Real.log 2 := by
  rw [gjsPerspective_def]
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp
  · have h1 : q / ((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * q) = 2 := by
      field_simp [hq_pos.ne']; ring
    rw [h1]; ring

private theorem gjsDiv_pointmass_unif :
    gjsDiv (fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 =
      (3 / 4 : ℝ) * Real.log (4 / 3) := by
  rw [gjsDiv_eq_sum_gjsPerspective, gjsWeight_apply]
  norm_num [Fin.sum_univ_two, gjsPerspective_def]
  have hlog : Real.log (2 / 3 : ℝ) + Real.log 2 = Real.log (4 / 3 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

end Helpers

/-! ### 2. Statement-Level Errata Counterexamples -/

section ErrataCounterexamples

/-- Counterexample showing that substituting raw `α` for `w = α / (1 + α)` in the GJS generator
formula produces a strictly negative value at `α = 2, t = 2`, whereas the genuine generator
`fJS (gjsWeight 2) 2` is strictly positive. -/
theorem errata_fJS_alpha_weight_counterexample :
    ∃ α > (0 : ℝ), ∃ t > (0 : ℝ),
      α * t * Real.log (t / (α * t + 1 - α)) + (1 - α) * Real.log (1 / (α * t + 1 - α)) < 0 ∧
      0 < fJS (gjsWeight α) t := by
  refine ⟨2, by norm_num, 2, by norm_num, ?_, ?_⟩
  · have h1 : (2 : ℝ) * 2 * Real.log (2 / (2 * 2 + 1 - 2)) +
        (1 - 2) * Real.log (1 / (2 * 2 + 1 - 2)) = Real.log (16 / 27) := by
      norm_num
      rw [show (4 : ℝ) * Real.log (2 / 3) = Real.log ((2 / 3 : ℝ) ^ 4) by
          rw [Real.log_pow]; norm_num,
        ← sub_eq_add_neg, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [h1]; exact Real.log_neg (by norm_num) (by norm_num)
  · rw [fJS_def, gjsWeight_apply]
    have h2 : (2 / (1 + 2 : ℝ)) * 2 * Real.log (2 / (2 / (1 + 2) * 2 + 1 - 2 / (1 + 2))) +
        (1 - 2 / (1 + 2)) * Real.log (1 / (2 / (1 + 2) * 2 + 1 - 2 / (1 + 2))) =
        (1 / 3 : ℝ) * Real.log (3888 / 3125) := by
      have harg1 : (2 : ℝ) / (2 / (1 + 2) * 2 + 1 - 2 / (1 + 2)) = 6 / 5 := by norm_num
      have harg2 : (1 : ℝ) / (2 / (1 + 2) * 2 + 1 - 2 / (1 + 2)) = 3 / 5 := by norm_num
      rw [harg1, harg2]
      have hcomb : (4 : ℝ) * Real.log (6 / 5) + Real.log (3 / 5) = Real.log (3888 / 3125) := by
        rw [show (4 : ℝ) * Real.log (6 / 5) = Real.log ((6 / 5 : ℝ) ^ 4) by
            rw [Real.log_pow]; norm_num,
          ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    rw [h2]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Counterexample showing that the statistical error bound fails pointwise on positive-measure
events for concrete positive irreducible aperiodic reversible `Fin 2` chains: on the event where
both trajectories stay constantly at state `0`, the empirical divergence vanishes while the true
divergence is strictly positive and independent of `N`. -/
theorem errata_sta_error_pointwise_counterexample :
    ∃ (M_P M_Q : Matrix (Fin 2) (Fin 2) ℝ) (π_P π_Q : Fin 2 → ℝ)
      (hP : IsErgodicBoundedChain M_P π_P (2 / 3) 1)
      (hQ : IsErgodicBoundedChain M_Q π_Q (2 / 3) 1),
      M_P.IsIrreducible ∧ M_P.IsAperiodic ∧ IsReversibleMeasure M_P π_P ∧
      M_Q.IsIrreducible ∧ M_Q.IsAperiodic ∧ IsReversibleMeasure M_Q π_Q ∧
      M_P ≠ M_Q ∧
      ∀ C > (0 : ℝ), ∃ N : ℕ, 2 ≤ N ∧ 2 ^ 2 ≤ N ∧
        ∃ A : Set ((ℕ → Fin 2) × (ℕ → Fin 2)),
          MeasurableSet A ∧
          0 < ((markovPathLaw hP.probDist hP.stochastic).prod
                (markovPathLaw hQ.probDist hQ.stochastic)) A ∧
          ∀ p ∈ A,
            C * (Real.log (N : ℝ) *
                  Real.sqrt ((2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) / (N : ℝ)) +
                ((2 : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (2 : ℝ)) +
                (2 : ℝ) / Real.sqrt (N : ℝ)) <
              |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
                  (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) 1
                  (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
                markovGJS M_P M_Q 1 π_Q| := by
  let π_P : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 / 3 else 2 / 3
  let π_Q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hπP_pos : ∀ s : Fin 2, 0 < π_P s := fun s ↦ by fin_cases s <;> norm_num [π_P]
  have hπQ_pos : ∀ s : Fin 2, 0 < π_Q s := fun _ ↦ by norm_num [π_Q]
  have hπP : IsProbDist π_P :=
    isProbDist_iff.mpr ⟨fun s ↦ (hπP_pos s).le, by norm_num [Fin.sum_univ_two, π_P]⟩
  have hπQ : IsProbDist π_Q :=
    isProbDist_iff.mpr ⟨fun s ↦ (hπQ_pos s).le, by norm_num [Fin.sum_univ_two, π_Q]⟩
  obtain ⟨hMP, hrevP, hstatP, hirrP, hapP, htvP⟩ := rankOneChain'_props hπP hπP_pos
  obtain ⟨hMQ, hrevQ, hstatQ, hirrQ, hapQ, htvQ⟩ := rankOneChain'_props hπQ hπQ_pos
  have hP : IsErgodicBoundedChain (rankOneChain' π_P) π_P (2 / 3) 1 :=
    (isErgodicBoundedChain_iff _ _ _ _).mpr ⟨hMP, hπP, hstatP, by norm_num, by norm_num,
      by rw [htvP]; norm_num, fun s ↦ by fin_cases s <;> norm_num [π_P]⟩
  have hQ : IsErgodicBoundedChain (rankOneChain' π_Q) π_Q (2 / 3) 1 :=
    (isErgodicBoundedChain_iff _ _ _ _).mpr ⟨hMQ, hπQ, hstatQ, by norm_num, by norm_num,
      by rw [htvQ]; norm_num, fun s ↦ by fin_cases s <;> norm_num [π_Q]⟩
  have hne : rankOneChain' π_P ≠ rankOneChain' π_Q := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [rankOneChain'_apply, π_P, π_Q] at h0
  have hD_pos : 0 < markovGJS (rankOneChain' π_P) (rankOneChain' π_Q) 1 π_Q := by
    rw [markovGJS_def]
    have hrow : gjsDiv π_P π_Q 1 = (1 / 12 : ℝ) * Real.log (3057647616 / 2573571875) := by
      rw [gjsDiv_eq_sum_gjsPerspective, gjsWeight_apply]
      norm_num [Fin.sum_univ_two, gjsPerspective_def, π_P, π_Q]
      have hcomb :
          (2 : ℝ) * Real.log (4 / 5) + 3 * Real.log (6 / 5) +
            4 * Real.log (8 / 7) + 3 * Real.log (6 / 7) =
          Real.log (3057647616 / 2573571875) := by
        rw [show (2 : ℝ) * Real.log (4 / 5) = Real.log ((4 / 5 : ℝ) ^ 2) by
            rw [Real.log_pow]; norm_num,
          show (3 : ℝ) * Real.log (6 / 5) = Real.log ((6 / 5 : ℝ) ^ 3) by
            rw [Real.log_pow]; norm_num,
          show (4 : ℝ) * Real.log (8 / 7) = Real.log ((8 / 7 : ℝ) ^ 4) by
            rw [Real.log_pow]; norm_num,
          show (3 : ℝ) * Real.log (6 / 7) = Real.log ((6 / 7 : ℝ) ^ 3) by
            rw [Real.log_pow]; norm_num,
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hsum : ∑ s : Fin 2, π_Q s * gjsDiv (rankOneChain' π_P s) (rankOneChain' π_Q s) 1 =
        gjsDiv π_P π_Q 1 := by
      have hrow_eq (s : Fin 2) :
          gjsDiv (rankOneChain' π_P s) (rankOneChain' π_Q s) 1 = gjsDiv π_P π_Q 1 := by
        congr 1 <;> ext a <;> rw [rankOneChain'_apply]
      simp_rw [hrow_eq, ← Finset.sum_mul, hπQ.sum_eq_one, one_mul]
    rw [hsum, hrow]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨rankOneChain' π_P, rankOneChain' π_Q, π_P, π_Q, hP, hQ,
    hirrP, hapP, hrevP, hirrQ, hapQ, hrevQ, hne, fun C hC ↦ ?_⟩
  let D := markovGJS (rankOneChain' π_P) (rankOneChain' π_Q) 1 π_Q
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (138 * C / D)
  let m : ℕ := max 2 m₀
  have hm2 : 2 ≤ m := le_max_left 2 m₀
  have hm_gt : 138 * C / D < (m : ℝ) :=
    hm₀.trans_le (Nat.cast_le.mpr (le_max_right 2 m₀))
  let N : ℕ := m ^ 8
  have hN2 : 2 ≤ N := by have : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left hm2 8; omega
  have hN4 : 2 ^ 2 ≤ N := by have : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left hm2 8; omega
  let E0 : Set (Fin (N + 1) → Fin 2) := {fun _ ↦ 0}
  let A₀ : Set (ℕ → Fin 2) := {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E0}
  have hA₀_ms : MeasurableSet A₀ :=
    (measurable_prefix N) (MeasurableSet.of_discrete (s := E0))
  refine ⟨N, hN2, hN4, A₀ ×ˢ A₀, hA₀_ms.prod hA₀_ms, ?_, ?_⟩
  · rw [Measure.prod_prod]
    have hpos_m {π : Fin 2 → ℝ} (hπ : IsProbDist π) (hM : IsStochasticMatrix (rankOneChain' π))
        (h0 : 0 < π 0) : 0 < (markovPathLaw hπ hM) A₀ := by
      have hreal : (markovPathLaw hπ hM).real A₀ = π 0 * (π 0) ^ N := by
        rw [measureReal_markovPathLaw_prefix hπ hM N E0,
          Finset.sum_eq_single (fun _ : Fin (N + 1) ↦ (0 : Fin 2))
            (fun _ _ hq ↦ Set.indicator_of_notMem hq _)
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp [E0, finitePathWeight_def, rankOneChain'_apply]
      have hpos_r : 0 < (markovPathLaw hπ hM).real A₀ := by rw [hreal]; positivity
      by_contra! hle
      have hz : (markovPathLaw hπ hM) A₀ = 0 := le_antisymm hle bot_le
      rw [Measure.real, hz, ENNReal.toReal_zero] at hpos_r
      linarith
    exact ENNReal.mul_pos (hpos_m hP.probDist hP.stochastic (hπP_pos 0)).ne'
      (hpos_m hQ.probDist hQ.stochastic (hπQ_pos 0)).ne'
  · intro p hp
    have hp1 : (fun i : Fin (N + 1) ↦ p.1 i.1) = fun _ ↦ 0 := hp.1
    have hp2 : (fun i : Fin (N + 1) ↦ p.2 i.1) = fun _ ↦ 0 := hp.2
    have hemp0 :
        markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
          (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) 1
          (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) = 0 := by
      rw [hp1, hp2, markovGJS_def]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [gjsDiv_self_eq_zero (empTransitionMatrix_nonneg _ s), mul_zero]
    rw [hemp0, zero_sub, abs_neg, abs_of_pos hD_pos]
    have hrate := stat_rate_fin2_pow8_le hm2
    have hmul : C * (138 / (m : ℝ)) < D := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h1 : 138 * C < (m : ℝ) * D := (div_lt_iff₀ hD_pos).mp hm_gt
      rw [show C * (138 / (m : ℝ)) = 138 * C / (m : ℝ) by ring, div_lt_iff₀ hm_pos]
      linarith
    exact (mul_le_mul_of_nonneg_left hrate hC.le).trans_lt hmul

/-- Counterexample showing that allowing `c = 0` (`π_min ≥ 0 / k`) invalidates the expected
statistical error bound uniformly across positive irreducible aperiodic reversible `Fin 2` chains
with mixing horizon `1` and stationary starts: for every `C > 0`, choosing `N` large and
`π_P = (1 - ε, ε)` with `ε ≪ 1 / N` keeps the empirical chain from visiting state `1` with
probability `≥ 1 / 2`, producing an `Ω(1)` expected GJS discrepancy. -/
theorem errata_sta_error_zero_c_counterexample :
    ∀ C : ℝ, 0 < C →
      ∃ N : ℕ, 2 ≤ N ∧ 2 ^ 2 ≤ N ∧
        ∃ (M_P M_Q : Matrix (Fin 2) (Fin 2) ℝ) (π_P π_Q : Fin 2 → ℝ)
          (hMP : IsStochasticMatrix M_P) (hMQ : IsStochasticMatrix M_Q)
          (hπP : IsProbDist π_P) (hπQ : IsProbDist π_Q),
          IsStationaryMeasure M_P π_P ∧ M_P.IsIrreducible ∧ M_P.IsAperiodic ∧
          IsReversibleMeasure M_P π_P ∧ (∀ s, 0 < π_P s) ∧ M_P.maxTvDist π_P 1 ≤ 1 / 8 ∧
          IsStationaryMeasure M_Q π_Q ∧ M_Q.IsIrreducible ∧ M_Q.IsAperiodic ∧
          IsReversibleMeasure M_Q π_Q ∧ (∀ s, 0 < π_Q s) ∧ M_Q.maxTvDist π_Q 1 ≤ 1 / 8 ∧
          M_P ≠ M_Q ∧
          C * (Real.log (N : ℝ) *
                Real.sqrt ((2 : ℝ) ^ 3 * Real.log ((2 : ℝ) * (N : ℝ)) / (N : ℝ)) +
              ((2 : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (2 : ℝ)) +
              (2 : ℝ) / Real.sqrt (N : ℝ)) <
            ∫ p : (ℕ → Fin 2) × (ℕ → Fin 2),
              |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
                  (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) 1
                  (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
                markovGJS M_P M_Q 1 π_Q|
              ∂((markovPathLaw hπP hMP).prod (markovPathLaw hπQ hMQ)) := by
  intro C hC
  let π_Q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hπQ_pos : ∀ s : Fin 2, 0 < π_Q s := fun _ ↦ by norm_num [π_Q]
  have hπQ : IsProbDist π_Q :=
    isProbDist_iff.mpr ⟨fun s ↦ (hπQ_pos s).le, by norm_num [Fin.sum_univ_two, π_Q]⟩
  obtain ⟨hMQ, hrevQ, hstatQ, hirrQ, hapQ, htvQ⟩ := rankOneChain'_props hπQ hπQ_pos
  let M_Q := rankOneChain' π_Q
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (27600 * C)
  let m : ℕ := max 35 m₀
  have hm35 : 35 ≤ m := le_max_left 35 m₀
  have hm2 : 2 ≤ m := by omega
  have hm_real : (35 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm35
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_gt : 27600 * C < (m : ℝ) := hm₀.trans_le (Nat.cast_le.mpr (le_max_right 35 m₀))
  let N : ℕ := m ^ 8
  have hN_cast : (N : ℝ) = (m : ℝ) ^ 8 := by simp [N]
  have hN_pos : 0 < N := by positivity
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN2 : 2 ≤ N := by have : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left hm2 8; omega
  have hN4 : 2 ^ 2 ≤ N := by have : 2 ^ 8 ≤ m ^ 8 := Nat.pow_le_pow_left hm2 8; omega
  let ε : ℝ := 1 / (10000 * ((N : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_small : ε ≤ 1 / 10000 := by
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  let π_P : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 - ε else ε
  have hπP_pos : ∀ s : Fin 2, 0 < π_P s := fun s ↦ by
    fin_cases s
    · simpa [π_P] using h1ε_pos
    · simpa [π_P] using hε_pos
  have hπP : IsProbDist π_P :=
    isProbDist_iff.mpr ⟨fun s ↦ (hπP_pos s).le, by simp [Fin.sum_univ_two, π_P]⟩
  obtain ⟨hMP, hrevP, hstatP, hirrP, hapP, htvP⟩ := rankOneChain'_props hπP hπP_pos
  let M_P := rankOneChain' π_P
  have hne : M_P ≠ M_Q := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 1
    simp [M_P, M_Q, rankOneChain'_apply, π_P, π_Q] at h0
    linarith
  refine ⟨N, hN2, hN4, M_P, M_Q, π_P, π_Q, hMP, hMQ, hπP, hπQ,
    hstatP, hirrP, hapP, hrevP, hπP_pos, by rw [htvP]; norm_num,
    hstatQ, hirrQ, hapQ, hrevQ, hπQ_pos, by rw [htvQ]; norm_num, hne, ?_⟩
  let P_P := markovPathLaw hπP hMP
  let P_Q := markovPathLaw hπQ hMQ
  let E_P : Set (Fin (N + 1) → Fin 2) := {fun _ ↦ 0}
  let A_P : Set (ℕ → Fin 2) := {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_P}
  have hAP_ms : MeasurableSet A_P :=
    (measurable_prefix N) (MeasurableSet.of_discrete (s := E_P))
  have hAP_prob : 1 / 2 ≤ P_P.real A_P := by
    have hreal : P_P.real A_P = (1 - ε) ^ (N + 1) := by
      rw [measureReal_markovPathLaw_prefix hπP hMP N E_P,
        Finset.sum_eq_single (fun _ : Fin (N + 1) ↦ (0 : Fin 2))
          (fun _ _ hq ↦ Set.indicator_of_notMem hq _)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [E_P, finitePathWeight_def, rankOneChain'_apply, π_P, pow_succ']
    rw [hreal]
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) (N + 1)
    have hmul : ((N + 1 : ℕ) : ℝ) * ε = 1 / 10000 := by
      dsimp [ε]; push_cast; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
    have hsub : 1 + ((N + 1 : ℕ) : ℝ) * (-ε) = 1 - 1 / 10000 := by linarith
    have hpow_eq : (1 + -ε) ^ (N + 1) = (1 - ε) ^ (N + 1) := by ring
    linarith
  let E_Q : Set (Fin (N + 1) → Fin 2) :=
    {a | |empStateFreq a 1 - 1 / 2| ≤ 1 / 16 ∧
      ∀ s b : Fin 2, |empTransitionMatrix a s b - 1 / 2| ≤ 1 / 400}
  let A_Q : Set (ℕ → Fin 2) := {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_Q}
  have hAQ_ms : MeasurableSet A_Q :=
    (measurable_prefix N) (MeasurableSet.of_discrete (s := E_Q))
  have hAQ_prob : 1 / 2 ≤ P_Q.real A_Q := by
    have hTmix_pos : 0 < M_Q.mixingTime π_Q (1 / 8) :=
      mixingTime_pos_of_two_le (by norm_num) hπQ ⟨1, by rw [htvQ]; norm_num⟩
    have hTmix_le1 : M_Q.mixingTime π_Q (1 / 8) ≤ 1 :=
      Matrix.mixingTime_le_of_le (by rw [htvQ]; norm_num)
    have hTmix_eq1 : M_Q.mixingTime π_Q (1 / 8) = 1 := le_antisymm hTmix_le1 hTmix_pos
    have hnormQ : piNorm π_Q π_Q = 1 := piNorm_self hπQ hπQ_pos
    have hsqrtN : Real.sqrt (N : ℝ) = (m : ℝ) ^ 4 := by
      rw [hN_cast, show (m : ℝ) ^ 8 = ((m : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have htyp_rad : Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) ≤ 1 / 400 := by
      have hlogN : Real.log (N : ℝ) ≤ 8 * (m : ℝ) := by
        rw [hN_cast, Real.log_pow]; push_cast
        linarith [(Real.log_le_sub_one_of_pos hm_pos).trans (by linarith : (m : ℝ) - 1 ≤ m)]
      have hrad : Real.log (N : ℝ) / (N : ℝ) ≤ (3 / (m : ℝ) ^ 2) ^ 2 := by
        calc Real.log (N : ℝ) / (N : ℝ)
            ≤ 8 * (m : ℝ) / (m : ℝ) ^ 8 :=
              (div_le_div_of_nonneg_right hlogN hN_real.le).trans_eq (by rw [hN_cast])
          _ ≤ 9 / (m : ℝ) ^ 4 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
              have h1 : (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 8 := by
                rw [show (m : ℝ) ^ 8 = (m : ℝ) ^ 5 * (m : ℝ) ^ 3 by ring]
                nlinarith [pow_nonneg hm_pos.le 5]
              nlinarith [show 8 * (m : ℝ) * (m : ℝ) ^ 4 = 8 * (m : ℝ) ^ 5 by ring]
          _ = (3 / (m : ℝ) ^ 2) ^ 2 := by ring
      have hsq : Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) ≤ 3 / (m : ℝ) ^ 2 :=
        (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
      exact hsq.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    let B₁ : Set (ℕ → Fin 2) := {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∉ typicalTransitionSet M_Q}
    have hB₁_prob : P_Q.real B₁ ≤ 1 / 4 := by
      have htyp := prob_not_mem_typicalTransitionSet_le (n := N) (by omega) hMQ hπQ hstatQ
        hπQ_pos hπQ ⟨1, by rw [htvQ]; norm_num⟩
      dsimp only at htyp
      rw [hTmix_eq1, max_self, hnormQ] at htyp
      have hterm (s : Fin 2) :
          (1 : ℝ) * Real.exp (-π_Q s * (N : ℝ) / (2176 * ((1 : ℕ) : ℝ))) +
            2 * ((2 : ℕ) : ℝ) * (N : ℝ) ^ (-π_Q s) ≤ 1 / 8 := by
        have hps : π_Q s = 1 / 2 := rfl
        rw [hps, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one]
        have hexp : Real.exp (-(1 / 2 : ℝ) * (N : ℝ) / 2176) ≤ 4352 / (N : ℝ) := by
          rw [show -(1 / 2 : ℝ) * (N : ℝ) / 2176 = -((N : ℝ) / 4352) by ring]
          exact (exp_neg_le_inv (by positivity)).trans_eq (by field_simp [hN_real.ne'])
        have hrpow : (N : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (m : ℝ) ^ 4 := by
          rw [Real.rpow_neg hN_real.le, ← Real.sqrt_eq_rpow, hsqrtN, one_div]
        rw [hrpow]
        have hm4 : (35 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hm_real 4
        have hN_ge : (35 : ℝ) ^ 8 ≤ (N : ℝ) := by
          rw [hN_cast]; exact pow_le_pow_left₀ (by norm_num) hm_real 8
        have hb1 : 4352 / (N : ℝ) ≤ 1 / 16 := by
          rw [div_le_div_iff₀ hN_real (by norm_num)]
          linarith [show (4352 : ℝ) * 16 ≤ 35 ^ 8 by norm_num]
        have hb2 : 2 * (2 : ℝ) * (1 / (m : ℝ) ^ 4) ≤ 1 / 16 := by
          rw [show 2 * (2 : ℝ) * (1 / (m : ℝ) ^ 4) = 4 / (m : ℝ) ^ 4 by ring,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [show (4 : ℝ) * 16 ≤ 35 ^ 4 by norm_num]
        linarith
      exact htyp.trans
        ((Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq (by norm_num [Fin.sum_univ_two]))
    let B₂ : Set (ℕ → Fin 2) :=
      {ω | 1 / 16 < |empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) 1 - 1 / 2|}
    have hB₂_prob : P_Q.real B₂ ≤ 1 / 4 := by
      let Z : (ℕ → Fin 2) → ℝ :=
        fun ω ↦ ∑ s : Fin 2, |empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s - π_Q s|
      have hintZ : Integrable Z P_Q :=
        integrable_prefix_func (N := N) (by omega) P_Q
          fun a ↦ ∑ s : Fin 2, |empStateFreq a s - π_Q s|
      have hZ_nn (ω : ℕ → Fin 2) : 0 ≤ Z ω := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsub : B₂ ⊆ {ω | (1 / 16 : ℝ) ≤ Z ω} := fun ω hω ↦ by
        have hle : |empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) 1 - π_Q 1| ≤ Z ω :=
          Finset.single_le_sum
            (f := fun s : Fin 2 ↦ |empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s - π_Q s|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (1 : Fin 2))
        exact le_of_lt (lt_of_lt_of_le hω hle)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P_Q)
        (Filter.Eventually.of_forall hZ_nn) hintZ (1 / 16 : ℝ)
      have hl1 := expected_l1_empStateFreq_sub_stationary_le (N := N) hN_pos hMQ hπQ hstatQ
        hπQ_pos hπQ le_rfl ⟨1, by rw [htvQ]; norm_num⟩ hTmix_pos
      dsimp only at hl1
      rw [hTmix_eq1, hnormQ, mul_one, Nat.cast_one, one_mul] at hl1
      have hsqrt_bd : Real.sqrt ((2 : ℝ) / (N : ℝ)) ≤ 2 / (m : ℝ) ^ 4 := by
        rw [Real.sqrt_div zero_le_two, hsqrtN]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      have hm4 : (35 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hm_real 4
      have hprob_le : (1 / 16 : ℝ) * P_Q.real B₂ ≤ 288 / (m : ℝ) ^ 4 := by
        calc (1 / 16 : ℝ) * P_Q.real B₂
            ≤ (1 / 16 : ℝ) * P_Q.real {ω | (1 / 16 : ℝ) ≤ Z ω} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)
          _ ≤ ∫ ω, Z ω ∂P_Q := hmarkov
          _ ≤ 144 * Real.sqrt ((2 : ℝ) / (N : ℝ)) := hl1
          _ ≤ 144 * (2 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hsqrt_bd (by norm_num)
          _ = 288 / (m : ℝ) ^ 4 := by ring
      have hsmall : 16 * (288 / (m : ℝ) ^ 4) ≤ 1 / 4 := by
        rw [show 16 * (288 / (m : ℝ) ^ 4) = 4608 / (m : ℝ) ^ 4 by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show (4608 : ℝ) * 4 ≤ 35 ^ 4 by norm_num]
      linarith
    have hcomp_sub : A_Qᶜ ⊆ B₁ ∪ B₂ := fun ω hω ↦ by
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      apply hω
      refine ⟨not_lt.mp hnot.2, fun s b ↦ ?_⟩
      have htyp := (mem_typicalTransitionSet_iff M_Q (fun i : Fin (N + 1) ↦ ω i.1)).mp
        (not_not.mp hnot.1) s b
      simpa [M_Q, rankOneChain'_apply, π_Q] using htyp.trans htyp_rad
    have hcomp_le : P_Q.real A_Qᶜ ≤ 1 / 2 :=
      (measureReal_mono hcomp_sub).trans ((measureReal_union_le B₁ B₂).trans (by linarith))
    have hcompl_eq : P_Q.real A_Qᶜ = 1 - P_Q.real A_Q := probReal_compl_eq_one_sub hAQ_ms
    linarith
  have hpt_lb : ∀ p ∈ A_P ×ˢ A_Q,
      (1 / 50 : ℝ) ≤
        |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
            (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) 1
            (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
          markovGJS M_P M_Q 1 π_Q| := by
    intro p hp
    let aP : Fin (N + 1) → Fin 2 := fun i ↦ p.1 i.1
    let aQ : Fin (N + 1) → Fin 2 := fun i ↦ p.2 i.1
    have haP : aP = fun _ ↦ 0 := hp.1
    obtain ⟨hfreqQ, htransQ⟩ := hp.2
    have hMP_emp0 : empTransitionMatrix aP 0 = fun b : Fin 2 ↦ if b = 0 then (1 : ℝ) else 0 := by
      ext b
      have hv0 : transitionVisitCount aP 0 = N := by rw [haP, transitionVisitCount_def]; simp
      rw [empTransitionMatrix_apply, hv0]
      fin_cases b
      · have hp00 : transitionPairCount aP 0 0 = N := by rw [haP, transitionPairCount_def]; simp
        change (transitionPairCount aP 0 0 : ℝ) / (N : ℝ) = if (0 : Fin 2) = 0 then 1 else 0
        rw [hp00, div_self hN_real.ne']; simp
      · have hp01 : transitionPairCount aP 0 1 = 0 := by rw [haP, transitionPairCount_def]; simp
        change (transitionPairCount aP 0 1 : ℝ) / (N : ℝ) = if (1 : Fin 2) = 0 then 1 else 0
        rw [hp01, Nat.cast_zero, zero_div]; simp
    have hMP_emp1 : empTransitionMatrix aP 1 = fun _ : Fin 2 ↦ (0 : ℝ) := by
      ext b
      have hv1 : transitionVisitCount aP 1 = 0 := by rw [haP, transitionVisitCount_def]; simp
      rw [empTransitionMatrix_apply, hv1, Nat.cast_zero, div_zero]
    have hQ1_sum : ∑ b : Fin 2, empTransitionMatrix aQ 1 b = 1 := by
      have hpos10 : 0 < empTransitionMatrix aQ 1 0 := by linarith [(abs_le.mp (htransQ 1 0)).1]
      have hv1_pos : 0 < transitionVisitCount aQ 1 := by
        by_contra h0
        have hv0 : transitionVisitCount aQ 1 = 0 := Nat.eq_zero_of_not_pos h0
        rw [empTransitionMatrix_apply, hv0, Nat.cast_zero, div_zero] at hpos10
        linarith
      exact empTransitionMatrix_row_sum_of_pos aQ hv1_pos
    have hrow1_emp :
        gjsDiv (empTransitionMatrix aP 1) (empTransitionMatrix aQ 1) 1 =
          (1 / 2 : ℝ) * Real.log 2 := by
      rw [gjsDiv_eq_sum_gjsPerspective, hMP_emp1, gjsWeight_apply,
        show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num]
      simp_rw [gjsPerspective_half_zero _ (empTransitionMatrix_nonneg aQ 1 _)]
      have hsum_eq :
          (∑ b : Fin 2, (1 / 2 : ℝ) * empTransitionMatrix aQ 1 b * Real.log 2) =
            (1 / 2 : ℝ) * Real.log 2 * ∑ b : Fin 2, empTransitionMatrix aQ 1 b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq, hQ1_sum, mul_one]
    have hrow0_diff :
        |gjsDiv (empTransitionMatrix aP 0) (empTransitionMatrix aQ 0) 1 -
          (3 / 4 : ℝ) * Real.log (4 / 3)| ≤ 1 / 100 := by
      rw [hMP_emp0, ← gjsDiv_pointmass_unif, gjsDiv_eq_sum_gjsPerspective,
        gjsDiv_eq_sum_gjsPerspective, gjsWeight_apply,
        show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Fin.sum_univ_two]
      have h0_bd :
          |gjsPerspective (1 / 2) 1 (empTransitionMatrix aQ 0 0) -
            gjsPerspective (1 / 2) 1 (1 / 2)| ≤ 3 / 400 := by
        rw [gjsPerspective_symm (1 / 2) 1 (empTransitionMatrix aQ 0 0),
          gjsPerspective_symm (1 / 2) 1 (1 / 2), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        have hq0_Icc : empTransitionMatrix aQ 0 0 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨empTransitionMatrix_nonneg aQ 0 0, empTransitionMatrix_le_one aQ 0 0⟩
        have hlip := abs_gjsPerspective_sub_left_le (w := 1 / 2) (by norm_num) (by norm_num)
          (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hq0_Icc (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _))
        have hlog_le : Real.log (1 / max (1 / 2 : ℝ) (empTransitionMatrix aQ 0 0)) ≤ 1 := by
          have hinv : 1 / max (1 / 2 : ℝ) (empTransitionMatrix aQ 0 0) ≤ 2 := by
            rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (le_max_left _ _))]
            linarith [le_max_left (1 / 2 : ℝ) (empTransitionMatrix aQ 0 0)]
          exact (Real.log_le_log (one_div_pos.mpr
            (lt_of_lt_of_le (by norm_num) (le_max_left _ _))) hinv).trans log_two_lt_one.le
        rw [max_eq_left hlog_le] at hlip
        linarith [htransQ 0 0]
      have h1_bd :
          |gjsPerspective (1 / 2) 0 (empTransitionMatrix aQ 0 1) -
            gjsPerspective (1 / 2) 0 (1 / 2)| ≤ 1 / 400 := by
        rw [gjsPerspective_half_zero _ (empTransitionMatrix_nonneg aQ 0 1),
          gjsPerspective_half_zero _ (by norm_num)]
        have hfac : (1 / 2 : ℝ) * empTransitionMatrix aQ 0 1 * Real.log 2 -
            (1 / 2 : ℝ) * (1 / 2) * Real.log 2 =
            ((1 / 2 : ℝ) * Real.log 2) * (empTransitionMatrix aQ 0 1 - 1 / 2) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two))]
        have hcoef : (1 / 2 : ℝ) * Real.log 2 ≤ 1 := by linarith [log_two_lt_one]
        exact (mul_le_mul hcoef (htransQ 0 1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      simpa using (add_le_add h0_bd h1_bd).trans (by norm_num)
    have htrue_diff : |markovGJS M_P M_Q 1 π_Q - (3 / 4 : ℝ) * Real.log (4 / 3)| ≤ 1 / 1000 := by
      have htrue_eq : markovGJS M_P M_Q 1 π_Q = gjsDiv π_P π_Q 1 := by
        rw [markovGJS_def]
        have hrow_eq (s : Fin 2) : gjsDiv (M_P s) (M_Q s) 1 = gjsDiv π_P π_Q 1 := by
          congr 1 <;> ext a <;> simp [M_P, M_Q, rankOneChain'_apply]
        simp_rw [hrow_eq, ← Finset.sum_mul, hπQ.sum_eq_one, one_mul]
      rw [htrue_eq, ← gjsDiv_pointmass_unif, gjsDiv_eq_sum_gjsPerspective,
        gjsDiv_eq_sum_gjsPerspective, gjsWeight_apply,
        show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Fin.sum_univ_two]
      have hε_le : ε ≤ 1 / 1000000 := by
        dsimp [ε]
        have hN_ge : (100 : ℝ) ≤ (N : ℝ) := by
          rw [hN_cast]
          have : (2 : ℝ) ^ 8 ≤ (m : ℝ) ^ 8 := pow_le_pow_left₀ zero_le_two (by linarith) 8
          linarith [show (100 : ℝ) ≤ (2 : ℝ) ^ 8 by norm_num]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h0_bd :
          |gjsPerspective (1 / 2) (1 - ε) (1 / 2) - gjsPerspective (1 / 2) 1 (1 / 2)| ≤
            3 * ε := by
        have hlip := abs_gjsPerspective_sub_left_le (w := 1 / 2) (by norm_num) (by norm_num)
          (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) ⟨h1ε_pos.le, by linarith⟩
          (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        rw [max_eq_left (by linarith : 1 - ε ≤ 1), div_one, Real.log_one, max_eq_left zero_le_one,
          show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos] at hlip
        linarith
      have h1_bd :
          |gjsPerspective (1 / 2) ε (1 / 2) - gjsPerspective (1 / 2) 0 (1 / 2)| ≤ 1 / 2000 := by
        have hlip := abs_gjsPerspective_sub_left_le (w := 1 / 2) (by norm_num) (by norm_num)
          (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) ⟨hε_pos.le, by linarith⟩
          (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
          (lt_of_lt_of_le hε_pos (le_max_right _ _))
        rw [max_eq_right hε_pos.le, sub_zero, abs_of_pos hε_pos] at hlip
        have hlog_sq : Real.log (1 / ε) ≤ 2 / Real.sqrt ε := by
          have hinv_eq : 1 / ε = (1 / Real.sqrt ε) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt hε_pos.le]
          rw [hinv_eq, Real.log_pow]
          have hl := Real.log_le_sub_one_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hε_pos))
          push_cast
          linarith [show (2 : ℝ) * (1 / Real.sqrt ε) = 2 / Real.sqrt ε by ring]
        have hsq_le' : Real.sqrt ε ≤ 1 / 10000 := by
          have hN_ge' : (10000 : ℝ) ≤ (N : ℝ) := by
            rw [hN_cast]
            have : (35 : ℝ) ^ 8 ≤ (m : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hm_real 8
            linarith [show (10000 : ℝ) ≤ (35 : ℝ) ^ 8 by norm_num]
          have hε_le' : ε ≤ (1 / 10000 : ℝ) ^ 2 := by
            dsimp [ε]
            rw [show (1 / 10000 : ℝ) ^ 2 = 1 / 100000000 by norm_num,
              div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          exact (Real.sqrt_le_sqrt hε_le').trans_eq (Real.sqrt_sq (by norm_num))
        have hmax_le : max 1 (Real.log (1 / ε)) ≤ 2 / Real.sqrt ε :=
          max_le (by rw [le_div_iff₀ (Real.sqrt_pos.mpr hε_pos)]; linarith) hlog_sq
        have hprod : (max 1 (Real.log (1 / ε)) + 2) * ε ≤ 2 * Real.sqrt ε + 2 * ε := by
          have h1 : (2 / Real.sqrt ε) * ε = 2 * Real.sqrt ε := by
            rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hε_pos).ne', mul_assoc,
              Real.mul_self_sqrt hε_pos.le]
          have h2 := mul_le_mul_of_nonneg_right hmax_le hε_pos.le
          linarith
        linarith
      simp only [π_P, π_Q, ↓reduceIte, one_ne_zero]
      linarith [add_le_add h0_bd h1_bd]
    have hgap : (1 / 12 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log (4 / 3) := by
      have hlog43 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith [two_thirds_lt_log_two]
    have hfreq_sum : empStateFreq aQ 0 + empStateFreq aQ 1 = 1 := by
      simpa [Fin.sum_univ_two] using (isProbDist_empStateFreq hN_pos aQ).sum_eq_one
    have hfreq0_nn : 0 ≤ empStateFreq aQ 0 := empStateFreq_nonneg aQ 0
    have hfreq0_le1 : empStateFreq aQ 0 ≤ 1 := by linarith [empStateFreq_nonneg aQ 1]
    have hfreq1_ge : (7 / 16 : ℝ) ≤ empStateFreq aQ 1 := by linarith [(abs_le.mp hfreqQ).1]
    have hemp_ge :
        (3 / 4 : ℝ) * Real.log (4 / 3) - 1 / 100 + (7 / 16 : ℝ) * (1 / 12 : ℝ) ≤
          markovGJS (empTransitionMatrix aP) (empTransitionMatrix aQ) 1 (empStateFreq aQ) := by
      rw [markovGJS_def, Fin.sum_univ_two, hrow1_emp]
      have hr0_ge : (3 / 4 : ℝ) * Real.log (4 / 3) - 1 / 100 ≤
          gjsDiv (empTransitionMatrix aP 0) (empTransitionMatrix aQ 0) 1 := by
        linarith [(abs_le.mp hrow0_diff).1]
      have h1 : empStateFreq aQ 0 * ((3 / 4 : ℝ) * Real.log (4 / 3) - 1 / 100) ≤
          empStateFreq aQ 0 * gjsDiv (empTransitionMatrix aP 0) (empTransitionMatrix aQ 0) 1 :=
        mul_le_mul_of_nonneg_left hr0_ge hfreq0_nn
      have h2 : empStateFreq aQ 0 * ((3 / 4 : ℝ) * Real.log (4 / 3) - 1 / 100) +
          empStateFreq aQ 1 * ((1 / 2 : ℝ) * Real.log 2) =
          (3 / 4 : ℝ) * Real.log (4 / 3) - empStateFreq aQ 0 * (1 / 100) +
            empStateFreq aQ 1 * ((1 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log (4 / 3)) := by
        linear_combination ((3 / 4 : ℝ) * Real.log (4 / 3)) * hfreq_sum
      have h3 : (7 / 16 : ℝ) * (1 / 12 : ℝ) ≤
          empStateFreq aQ 1 * ((1 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log (4 / 3)) :=
        mul_le_mul hfreq1_ge hgap (by norm_num) (empStateFreq_nonneg aQ 1)
      linarith
    have htrue_le : markovGJS M_P M_Q 1 π_Q ≤ (3 / 4 : ℝ) * Real.log (4 / 3) + 1 / 1000 := by
      linarith [(abs_le.mp htrue_diff).2]
    exact (by linarith : (1 / 50 : ℝ) ≤
      markovGJS (empTransitionMatrix aP) (empTransitionMatrix aQ) 1 (empStateFreq aQ) -
        markovGJS M_P M_Q 1 π_Q).trans (le_abs_self _)
  let G : (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ := fun p ↦
    |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
        (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) 1
        (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
      markovGJS M_P M_Q 1 π_Q|
  have hint_G : Integrable G (P_P.prod P_Q) :=
    integrable_prefix_prod (N := N) (by omega) P_P P_Q fun q₁ q₂ ↦
      |markovGJS (empTransitionMatrix q₁) (empTransitionMatrix q₂) 1 (empStateFreq q₂) -
        markovGJS M_P M_Q 1 π_Q|
  have hint_ind : Integrable ((A_P ×ˢ A_Q).indicator fun _ ↦ (1 / 50 : ℝ)) (P_P.prod P_Q) :=
    (integrable_const (1 / 50 : ℝ)).indicator (hAP_ms.prod hAQ_ms)
  have hprod_real : (P_P.prod P_Q).real (A_P ×ˢ A_Q) = P_P.real A_P * P_Q.real A_Q := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hint_ge : (1 / 200 : ℝ) ≤ ∫ p, G p ∂(P_P.prod P_Q) := by
    have hmono : ∫ p, (A_P ×ˢ A_Q).indicator (fun _ ↦ (1 / 50 : ℝ)) p ∂(P_P.prod P_Q) ≤
        ∫ p, G p ∂(P_P.prod P_Q) :=
      integral_mono hint_ind hint_G fun p ↦ by
        by_cases hp : p ∈ A_P ×ˢ A_Q
        · rw [Set.indicator_of_mem hp]; exact hpt_lb p hp
        · rw [Set.indicator_of_notMem hp]; exact abs_nonneg _
    rw [integral_indicator_const _ (hAP_ms.prod hAQ_ms), smul_eq_mul, hprod_real] at hmono
    nlinarith
  have hrate := stat_rate_fin2_pow8_le hm2
  have hlt : C * (138 / (m : ℝ)) < 1 / 200 := by
    rw [show C * (138 / (m : ℝ)) = 138 * C / (m : ℝ) by ring, div_lt_iff₀ hm_pos]
    linarith
  exact ((mul_le_mul_of_nonneg_left hrate hC.le).trans_lt hlt).trans_le hint_ge

end ErrataCounterexamples

/-! ### 3. Optimal `N^{1/5}` Bin-Count Scaling and Joint Intended-Domain Witness -/

section OptimalBinScaling

/-- Exact optimal bin-count scaling: for all `c₁, c₂, N > 0`, the unique stationary point and
strict global minimizer of `f(x) = c₁ x^{3/2} N^{-1/2} + c₂ / x` on `(0, ∞)` is
`k* = (2 c₂ / (3 c₁))^{2/5} N^{1/5}`. -/
theorem optimal_bin_count_scaling {c₁ c₂ N : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hN : 0 < N) :
    let f : ℝ → ℝ := fun x ↦ c₁ * x ^ (3 / 2 : ℝ) * N ^ (-1 / 2 : ℝ) + c₂ / x
    let kStar : ℝ := (2 * c₂ / (3 * c₁)) ^ (2 / 5 : ℝ) * N ^ (1 / 5 : ℝ)
    0 < kStar ∧ HasDerivAt f 0 kStar ∧ ∀ x : ℝ, 0 < x → x ≠ kStar → f kStar < f x := by
  intro f kStar
  have hk_pos : 0 < kStar := by positivity
  have hN_pow : N ^ (-1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hN]; norm_num
  have hk52 : kStar ^ (5 / 2 : ℝ) = (2 * c₂ / (3 * c₁)) * N ^ (1 / 2 : ℝ) := by
    dsimp only [kStar]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hN.le]
    norm_num
  have hbal : c₁ * kStar ^ (3 / 2 : ℝ) * N ^ (-1 / 2 : ℝ) = (2 / 3 : ℝ) * (c₂ / kStar) := by
    have hmul : kStar ^ (3 / 2 : ℝ) * kStar = kStar ^ (5 / 2 : ℝ) := by
      rw [show kStar ^ (3 / 2 : ℝ) * kStar = kStar ^ (3 / 2 : ℝ) * kStar ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hk_pos]; norm_num
    have h1 : c₁ * kStar ^ (3 / 2 : ℝ) * N ^ (-1 / 2 : ℝ) * kStar = (2 / 3 : ℝ) * c₂ := by
      calc c₁ * kStar ^ (3 / 2 : ℝ) * N ^ (-1 / 2 : ℝ) * kStar
          = c₁ * (kStar ^ (3 / 2 : ℝ) * kStar) * N ^ (-1 / 2 : ℝ) := by ring
        _ = c₁ * ((2 * c₂ / (3 * c₁)) * N ^ (1 / 2 : ℝ)) * N ^ (-1 / 2 : ℝ) := by rw [hmul, hk52]
        _ = (2 / 3 : ℝ) * c₂ * (N ^ (-1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)) := by field_simp [hc₁.ne']
        _ = (2 / 3 : ℝ) * c₂ := by rw [hN_pow, mul_one]
    have h2 := congrArg (· / kStar) h1
    rw [mul_div_cancel_right₀ _ hk_pos.ne'] at h2
    rw [h2]; ring
  have hderiv : HasDerivAt f 0 kStar := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ c₁ * x ^ (3 / 2 : ℝ) * N ^ (-1 / 2 : ℝ))
        (c₁ * ((3 / 2 : ℝ) * kStar ^ ((3 / 2 : ℝ) - 1)) * N ^ (-1 / 2 : ℝ)) kStar :=
      (((Real.hasDerivAt_rpow_const (Or.inl hk_pos.ne')).const_mul c₁).mul_const _)
    have hd2 : HasDerivAt (fun x : ℝ ↦ c₂ / x) (c₂ * (-(kStar ^ 2)⁻¹)) kStar := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hk_pos.ne').const_mul c₂
    have hsum := hd1.add hd2
    convert hsum using 1
    have hpow : kStar ^ ((3 / 2 : ℝ) - 1) * kStar = kStar ^ (3 / 2 : ℝ) := by
      rw [show kStar ^ ((3 / 2 : ℝ) - 1) * kStar =
        kStar ^ ((3 / 2 : ℝ) - 1) * kStar ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hk_pos]; norm_num
    have hterm1 : c₁ * ((3 / 2 : ℝ) * kStar ^ ((3 / 2 : ℝ) - 1)) * N ^ (-1 / 2 : ℝ) =
        c₂ / kStar ^ 2 := by
      have hcalc : c₁ * ((3 / 2 : ℝ) * kStar ^ ((3 / 2 : ℝ) - 1)) * N ^ (-1 / 2 : ℝ) * kStar =
          c₂ / kStar := by
        calc c₁ * ((3 / 2 : ℝ) * kStar ^ ((3 / 2 : ℝ) - 1)) * N ^ (-1 / 2 : ℝ) * kStar
            = (3 / 2 : ℝ) * (c₁ * (kStar ^ ((3 / 2 : ℝ) - 1) * kStar) * N ^ (-1 / 2 : ℝ)) := by
              ring
          _ = (3 / 2 : ℝ) * (c₁ * kStar ^ (3 / 2 : ℝ) * N ^ (-1 / 2 : ℝ)) := by rw [hpow]
          _ = (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (c₂ / kStar)) := by rw [hbal]
          _ = c₂ / kStar := by ring
      have hdiv := congrArg (· / kStar) hcalc
      rw [mul_div_cancel_right₀ _ hk_pos.ne', div_div, ← sq] at hdiv
      exact hdiv
    rw [hterm1]; field_simp [hk_pos.ne']; ring
  refine ⟨hk_pos, hderiv, fun x hx hne ↦ ?_⟩
  set t : ℝ := (x / kStar) ^ (1 / 2 : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_sq : t ^ 2 = x / kStar := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hx_eq : x = kStar * t ^ 2 := by rw [ht_sq]; field_simp [hk_pos.ne']
  have ht_ne : t ≠ 1 := fun h ↦ hne (by rw [hx_eq, h]; ring)
  have hx32 : x ^ (3 / 2 : ℝ) = kStar ^ (3 / 2 : ℝ) * t ^ 3 := by
    rw [hx_eq, Real.mul_rpow hk_pos.le (sq_nonneg t),
      show (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; norm_num]
  have hfk : f kStar = (5 / 3 : ℝ) * (c₂ / kStar) := by dsimp only [f]; rw [hbal]; ring
  have hfx : f x = (c₂ / (3 * kStar * t ^ 2)) * (2 * t ^ 5 + 3) := by
    dsimp only [f]
    rw [hx32, show c₁ * (kStar ^ (3 / 2 : ℝ) * t ^ 3) * N ^ (-1 / 2 : ℝ) =
      (c₁ * kStar ^ (3 / 2 : ℝ) * N ^ (-1 / 2 : ℝ)) * t ^ 3 by ring, hbal, hx_eq]
    field_simp [hk_pos.ne', ht_pos.ne']
  have hdiff : f x - f kStar =
      (c₂ / (3 * kStar * t ^ 2)) *
        ((t - 1) ^ 2 * (2 * t ^ 3 + 4 * t ^ 2 + 6 * t + 3)) := by
    rw [hfx, hfk]; field_simp [hk_pos.ne', ht_pos.ne']; ring
  have hpos_diff : 0 < f x - f kStar := by
    rw [hdiff]
    have hsq_pos : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne)
    have hpoly_pos : 0 < 2 * t ^ 3 + 4 * t ^ 2 + 6 * t + 3 := by positivity
    positivity
  linarith

/-- Counterexample refuting the literal `(4 c₂ / (3 c₁))^{2/7}` prefactor at `c₁ = c₂ = N = 1`:
`(4 / 3)^{2/7}` is neither a stationary point nor a minimizer of `x^{3/2} + 1 / x`, achieving a
strictly larger objective value than the true minimizer `(2 / 3)^{2/5}`. -/
theorem errata_optimal_bin_exponent_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 : ℝ) * x ^ (3 / 2 : ℝ) * (1 : ℝ) ^ (-1 / 2 : ℝ) + (1 : ℝ) / x
    let kWrong : ℝ := (4 * (1 : ℝ) / (3 * (1 : ℝ))) ^ (2 / 7 : ℝ) * (1 : ℝ) ^ (1 / 5 : ℝ)
    let kStar : ℝ := (2 * (1 : ℝ) / (3 * (1 : ℝ))) ^ (2 / 5 : ℝ) * (1 : ℝ) ^ (1 / 5 : ℝ)
    0 < kWrong ∧ ¬ HasDerivAt f 0 kWrong ∧ f kStar < f kWrong := by
  intro f kWrong kStar
  obtain ⟨_, _, hmin⟩ := optimal_bin_count_scaling zero_lt_one zero_lt_one zero_lt_one
  have hkW_gt1 : 1 < kWrong := by
    dsimp only [kWrong]; rw [Real.one_rpow, mul_one]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hkS_lt1 : kStar < 1 := by
    dsimp only [kStar]; rw [Real.one_rpow, mul_one]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hkW_pos : 0 < kWrong := by linarith
  have hne : kWrong ≠ kStar := by linarith
  have hnot_deriv : ¬ HasDerivAt f 0 kWrong := by
    intro h0
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) * x ^ (3 / 2 : ℝ) * (1 : ℝ) ^ (-1 / 2 : ℝ))
        ((1 : ℝ) * ((3 / 2 : ℝ) * kWrong ^ ((3 / 2 : ℝ) - 1)) * (1 : ℝ) ^ (-1 / 2 : ℝ)) kWrong :=
      (((Real.hasDerivAt_rpow_const (Or.inl hkW_pos.ne')).const_mul 1).mul_const _)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) / x) ((1 : ℝ) * (-(kWrong ^ 2)⁻¹)) kWrong := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hkW_pos.ne').const_mul 1
    have heq := h0.unique (hd1.add hd2)
    rw [Real.one_rpow, one_mul, mul_one, one_mul] at heq
    have hp1 : 1 ≤ kWrong ^ ((3 / 2 : ℝ) - 1) := Real.one_le_rpow hkW_gt1.le (by norm_num)
    have hinv : (kWrong ^ 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; nlinarith
    linarith
  exact ⟨hkW_pos, hnot_deriv, hmin kWrong hkW_pos hne⟩

/-- Non-degenerate intended-domain witness jointly inhabiting every hypothesis of
`expected_markovGJS_stat_error_le` on two distinct positive reversible `Fin 2` chains with
`N = 16`, `c₀ = 2 / 3`, `T_P = T_Q = 1`, and `α = 1`. -/
theorem exists_theorem42_stat_error_witness :
    ∃ (k N T_P T_Q : ℕ) (_hk : 2 ≤ k) (_hN : 2 ≤ N)
      (M_P M_Q : Matrix (Fin k) (Fin k) ℝ) (π_P π_Q φ_P φ_Q : Fin k → ℝ) (c₀ α : ℝ)
      (hP : IsErgodicBoundedChain M_P π_P c₀ T_P) (hQ : IsErgodicBoundedChain M_Q π_Q c₀ T_Q)
      (hφP : IsProbDist φ_P) (hφQ : IsProbDist φ_Q) (_hα : 0 < α),
      M_P ≠ M_Q ∧
      ∫ p : (ℕ → Fin k) × (ℕ → Fin k),
          |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
              (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
              (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
            markovGJS M_P M_Q α π_Q|
          ∂((markovPathLaw hφP hP.stochastic).prod (markovPathLaw hφQ hQ.stochastic)) ≤
        (52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) + 84 / Real.sqrt c₀ +
            104448 * (T_Q : ℝ) / Real.sqrt c₀ + 168) *
            (Real.log (N : ℝ) *
              Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) +
          (16320 * ((T_P + 1 : ℕ) : ℝ) / c₀ + 544 * (T_Q : ℝ) / (c₀ * Real.sqrt c₀) +
            32640 * ((T_Q + 1 : ℕ) : ℝ) + 18) *
            (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) +
          (144 * Real.log 2 * Real.sqrt (T_Q : ℝ) / Real.sqrt c₀) *
            ((k : ℝ) / Real.sqrt (N : ℝ)) := by
  let π_P : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 / 3 else 2 / 3
  let π_Q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hπP_pos : ∀ s : Fin 2, 0 < π_P s := fun s ↦ by fin_cases s <;> norm_num [π_P]
  have hπQ_pos : ∀ s : Fin 2, 0 < π_Q s := fun _ ↦ by norm_num [π_Q]
  have hπP : IsProbDist π_P :=
    isProbDist_iff.mpr ⟨fun s ↦ (hπP_pos s).le, by norm_num [Fin.sum_univ_two, π_P]⟩
  have hπQ : IsProbDist π_Q :=
    isProbDist_iff.mpr ⟨fun s ↦ (hπQ_pos s).le, by norm_num [Fin.sum_univ_two, π_Q]⟩
  obtain ⟨hMP, _, hstatP, _, _, htvP⟩ := rankOneChain'_props hπP hπP_pos
  obtain ⟨hMQ, _, hstatQ, _, _, htvQ⟩ := rankOneChain'_props hπQ hπQ_pos
  have hP : IsErgodicBoundedChain (rankOneChain' π_P) π_P (2 / 3) 1 :=
    (isErgodicBoundedChain_iff _ _ _ _).mpr ⟨hMP, hπP, hstatP, by norm_num, by norm_num,
      by rw [htvP]; norm_num, fun s ↦ by fin_cases s <;> norm_num [π_P]⟩
  have hQ : IsErgodicBoundedChain (rankOneChain' π_Q) π_Q (2 / 3) 1 :=
    (isErgodicBoundedChain_iff _ _ _ _).mpr ⟨hMQ, hπQ, hstatQ, by norm_num, by norm_num,
      by rw [htvQ]; norm_num, fun s ↦ by fin_cases s <;> norm_num [π_Q]⟩
  have hne : rankOneChain' π_P ≠ rankOneChain' π_Q := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [rankOneChain'_apply, π_P, π_Q] at h0
  exact ⟨2, 16, 1, 1, le_rfl, by norm_num,
    rankOneChain' π_P, rankOneChain' π_Q, π_P, π_Q, π_P, π_Q, 2 / 3, 1,
    hP, hQ, hπP, hπQ, zero_lt_one, hne,
    expected_markovGJS_stat_error_le le_rfl (by norm_num)
      hP hQ hπP hπQ zero_lt_one⟩

end OptimalBinScaling

end Papers.arxiv_2510_07500
