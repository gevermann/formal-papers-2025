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

public import Papers.arxiv_2510_07500.MissingMass
public import Papers.arxiv_2510_07500.RowGJSBound

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expected Statistical Estimation Error Bound for Markov GJS Divergence (Theorem 3.2)

Formalization of the expected statistical estimation error bound for `markovGJS` (Theorem 3.2,
`\label{thm:sta-error}`, Appendix D.2.3) for `arXiv:2510.07500v1`, proved completely under
standard Lean axioms.

## Main declarations

* `expected_T1_bound`: expected estimation error from replacing `M̂_P` by `M_P` under the empirical
  state weights of `Q`.
* `expected_T2_bound`: expected estimation error from replacing `(M̂_Q, π̂_Q)` by `(M_Q, π_Q)`.
* `expected_markovGJS_stat_error_le` (`thm:sta-error`): explicit finite-sample expected statistical
  error bound for `|markovGJS M̂_P M̂_Q α π̂_Q - markovGJS M_P M_Q α π_Q|`.

## Source correspondence

* `example_paper.tex`:
  - Section 3.2, Theorem 3.2 (`\label{thm:sta-error}`, L445–452).
  - Appendix D.2.3 (`\label{sec:proof-sta-error}`, L1541–1693).

## Formalization notes

* Theorem 3.2 (`\label{thm:sta-error}`, `example_paper.tex:L449`) omits the outer expectation and
  allows `c = 0` in `π_min ≥ c / k`; see `OptimalBinScaling.lean` for counterexamples
  (`errata_sta_error_pointwise_counterexample`, `errata_sta_error_zero_c_counterexample`) and
  `expected_markovGJS_stat_error_le` here for the sharp repaired expectation bound with `c₀ > 0`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Component Estimation Bounds `T₁` and `T₂` -/

section Theorem32StatError

private theorem expected_T1_bound {k N T_P : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (hkN : k ^ 2 ≤ N)
    (hN_burn : 2 * (Nat.log 2 N + 1) * T_P ≤ N)
    {M_P M_Q : Matrix (Fin k) (Fin k) ℝ} {π_P φ_P φ_Q : Fin k → ℝ} {c₀ α : ℝ}
    (hP : IsErgodicBoundedChain M_P π_P c₀ T_P) (hMQ : IsStochasticMatrix M_Q)
    (hφP : IsProbDist φ_P) (hφQ : IsProbDist φ_Q) (hα : 0 < α) :
    ∫ p : (ℕ → Fin k) × (ℕ → Fin k),
        |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
            (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
            (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
          markovGJS M_P (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
            (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1))|
        ∂((markovPathLaw hφP hP.stochastic).prod (markovPathLaw hφQ hMQ)) ≤
      (52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) + 84 / Real.sqrt c₀) *
          (Real.log (N : ℝ) *
            Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) +
        (16320 * ((T_P + 1 : ℕ) : ℝ) / c₀ + 6) *
          (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by
  let P_P := markovPathLaw hφP hP.stochastic; let P_Q := markovPathLaw hφQ hMQ
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hP.k_pos
  have hc0 : 0 < c₀ := hP.c₀_pos
  have hTP_real : (0 : ℝ) < (T_P : ℝ) := Nat.cast_pos.mpr hP.T_pos
  obtain ⟨hlog_bd, _, hsqrt_bd, hk3_bd⟩ := stat_aux_ineq hk hN hkN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h2log_nn : 0 ≤ 2 + Real.log (1 + (N : ℝ)) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + (N : ℝ))]
  let R_P (s : Fin k) (ω : ℕ → Fin k) : ℝ :=
    6 * Real.log (N : ℝ) *
        (∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M_P s a|) +
      3 * ∑ a : Fin k, if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 ∧ 0 < M_P s a
        then M_P s a * max 1 (Real.log (1 / M_P s a)) else 0
  let B₁ : ℝ :=
    (52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) + 84 / Real.sqrt c₀) *
        (Real.log (N : ℝ) * Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) +
      (16320 * ((T_P + 1 : ℕ) : ℝ) / c₀ + 6) *
        (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ)))
  have hrow_int (s : Fin k) : ∫ ω, R_P s ω ∂P_P ≤ B₁ := by
    have hbd := expected_row_gjs_stat_bound hP.k_pos hN hP.T_pos hN_burn hP hφP s
    have hmin := div_min_pi_le hP hN_pos s
    set u := c₀ * (N : ℝ) / (4352 * (T_P : ℝ) * (k : ℝ))
    have hexp : Real.exp (-π_P s * (N : ℝ) / (4352 * (T_P : ℝ))) ≤
        4352 * (T_P : ℝ) * (k : ℝ) / (c₀ * (N : ℝ)) := by
      have harg : -π_P s * (N : ℝ) / (4352 * (T_P : ℝ)) ≤ -u := by
        have hm := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hP.min_stationary s) hN_real.le)
          (by positivity : (0 : ℝ) ≤ 4352 * (T_P : ℝ))
        have hu_eq : u = c₀ / (k : ℝ) * (N : ℝ) / (4352 * (T_P : ℝ)) := by dsimp [u]; ring
        rw [neg_mul, neg_div]
        linarith [hu_eq, hm]
      exact (Real.exp_le_exp.mpr harg).trans
        ((exp_neg_le_inv (by positivity : 0 < u)).trans_eq
          (by dsimp [u]; field_simp [hc0.ne', hN_real.ne']))
    have h1 : 12 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / c₀) *
          Real.exp (-π_P s * (N : ℝ) / (4352 * (T_P : ℝ))) ≤
        (52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀)) *
          (Real.log (N : ℝ) * Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) :=
      (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ((le_of_eq (by
        rw [Real.sqrt_div hk_real.le]; field_simp [hc0.ne', (Real.sqrt_pos.mpr hc0).ne']
        ring)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk3_bd hlogN_nn)
        (by positivity)))
    have h2 : 84 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (π_P s * (N : ℝ))) ≤
        (84 / Real.sqrt c₀) *
          (Real.log (N : ℝ) * Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by simpa [mul_comm] using hmin))
        (by positivity)).trans ((le_of_eq (by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hk_real.le, Real.sqrt_mul hc0.le]
          field_simp [(Real.sqrt_pos.mpr hc0).ne', (Real.sqrt_pos.mpr hN_real).ne'])).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_bd hlogN_nn) (by positivity)))
    have h3 : 3264 * ((T_P + 1 : ℕ) : ℝ) * (k : ℝ) * (2 + Real.log (1 + (N : ℝ))) /
          ((N : ℝ) * π_P s) ≤
        (16320 * ((T_P + 1 : ℕ) : ℝ) / c₀) *
          (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by
      calc 3264 * ((T_P + 1 : ℕ) : ℝ) * (k : ℝ) * (2 + Real.log (1 + (N : ℝ))) / ((N : ℝ) * π_P s)
          = (3264 * ((T_P + 1 : ℕ) : ℝ) * ((k : ℝ) / ((N : ℝ) * π_P s))) *
              (2 + Real.log (1 + (N : ℝ))) := by ring
        _ ≤ (3264 * ((T_P + 1 : ℕ) : ℝ) * ((k : ℝ) ^ 2 / (c₀ * (N : ℝ)))) *
              (5 * (k : ℝ) * Real.log (1 + (N : ℝ) / (k : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmin (by positivity)) hlog_bd h2log_nn
              (by positivity)
        _ = _ := by ring
    have h4 : 6 * (k : ℝ) / (N : ℝ) ≤
        6 * (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (k_le_k3_log_div hk hN hkN)
        (by norm_num : (0 : ℝ) ≤ 6)
    exact hbd.trans (by dsimp [B₁]; linarith)
  have hpt (p : (ℕ → Fin k) × (ℕ → Fin k)) :
      |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
          (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
          (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
        markovGJS M_P (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
          (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1))| ≤
        ∑ s : Fin k, R_P s p.1 * empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1) s := by
    let aP : Fin (N + 1) → Fin k := fun i ↦ p.1 i.1
    let aQ : Fin (N + 1) → Fin k := fun i ↦ p.2 i.1
    rw [markovGJS_def, markovGJS_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (empStateFreq_nonneg aQ s), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (empStateFreq_nonneg aQ s)
    rw [gjsDiv_eq_sum_gjsPerspective, gjsDiv_eq_sum_gjsPerspective, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (row_gjsPerspective_sub_left_le hN
      (gjsWeight_pos hα) (gjsWeight_lt_one hα.le) aP s
      (fun b ↦ ⟨hP.stochastic.nonneg s b, stochastic_le_one hP.stochastic s b⟩)
      (fun b ↦ ⟨empTransitionMatrix_nonneg aQ s b, empTransitionMatrix_le_one aQ s b⟩))
  have hint_lhs := integrable_prefix_prod (N := N) hP.k_pos P_P P_Q fun q₁ q₂ ↦
    |markovGJS (empTransitionMatrix q₁) (empTransitionMatrix q₂) α (empStateFreq q₂) -
      markovGJS M_P (empTransitionMatrix q₂) α (empStateFreq q₂)|
  have hint_term (s : Fin k) : Integrable (fun p : (ℕ → Fin k) × (ℕ → Fin k) ↦
      R_P s p.1 * empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1) s) (P_P.prod P_Q) :=
    integrable_prefix_prod (N := N) hP.k_pos P_P P_Q fun q₁ q₂ ↦
      (6 * Real.log (N : ℝ) * ∑ a : Fin k, |empTransitionMatrix q₁ s a - M_P s a| +
        3 * ∑ a : Fin k, if empTransitionMatrix q₁ s a = 0 ∧ 0 < M_P s a then
          M_P s a * max 1 (Real.log (1 / M_P s a)) else 0) * empStateFreq q₂ s
  have hfreq_sum : ∑ s : Fin k, ∫ ω, empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s ∂P_Q = 1 := by
    rw [← integral_finsetSum _ fun s _ ↦
      integrable_prefix_func (N := N) hP.k_pos P_Q (fun q ↦ empStateFreq q s)]
    simp_rw [fun ω : ℕ → Fin k ↦ (isProbDist_empStateFreq hN_pos (fun i ↦ ω i.1)).sum_eq_one]
    simp [P_Q]
  calc ∫ p : (ℕ → Fin k) × (ℕ → Fin k),
        |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
            (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
            (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
          markovGJS M_P (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
            (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1))| ∂(P_P.prod P_Q)
      ≤ ∫ p : (ℕ → Fin k) × (ℕ → Fin k),
          ∑ s : Fin k, R_P s p.1 * empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1) s ∂(P_P.prod P_Q) :=
        integral_mono hint_lhs (integrable_finsetSum Finset.univ fun s _ ↦ hint_term s) hpt
    _ = ∑ s : Fin k, (∫ ω, R_P s ω ∂P_P) *
          ∫ ω, empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s ∂P_Q := by
        rw [integral_finsetSum _ fun s _ ↦ hint_term s]
        exact Finset.sum_congr rfl fun s _ ↦ MeasureTheory.integral_prod_mul (μ := P_P) (ν := P_Q)
          (R_P s) (fun ω : ℕ → Fin k ↦ empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s)
    _ ≤ ∑ s : Fin k, B₁ * ∫ ω, empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s ∂P_Q :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_right (hrow_int s) (integral_nonneg fun _ ↦ empStateFreq_nonneg _ s)
    _ = B₁ := by rw [← Finset.mul_sum, hfreq_sum, mul_one]

private theorem expected_T2_bound {k N T_Q : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (hkN : k ^ 2 ≤ N)
    (hN_burn : 2 * (Nat.log 2 N + 1) * T_Q ≤ N)
    {M_A M_Q : Matrix (Fin k) (Fin k) ℝ} {π_Q φ_Q : Fin k → ℝ} {c₀ α : ℝ}
    (hMA : ∀ s a, M_A s a ∈ Set.Icc (0 : ℝ) 1) (hMA_row : ∀ s, ∑ a : Fin k, M_A s a ≤ 1)
    (hQ : IsErgodicBoundedChain M_Q π_Q c₀ T_Q) (hφQ : IsProbDist φ_Q) (hα : 0 < α) :
    ∫ ω : ℕ → Fin k,
        |markovGJS M_A (empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1)) α
            (empStateFreq (fun i : Fin (N + 1) ↦ ω i.1)) -
          markovGJS M_A M_Q α π_Q| ∂(markovPathLaw hφQ hQ.stochastic) ≤
      (104448 * (T_Q : ℝ) / Real.sqrt c₀ + 168) *
          (Real.log (N : ℝ) *
            Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) +
        (544 * (T_Q : ℝ) / (c₀ * Real.sqrt c₀) + 32640 * ((T_Q + 1 : ℕ) : ℝ) + 12) *
          (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) +
        (144 * Real.log 2 * Real.sqrt (T_Q : ℝ) / Real.sqrt c₀) *
          ((k : ℝ) / Real.sqrt (N : ℝ)) := by
  let P_Q := markovPathLaw hφQ hQ.stochastic
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hQ.k_pos
  have hc0 : 0 < c₀ := hQ.c₀_pos
  have hTQ_real : (0 : ℝ) < (T_Q : ℝ) := Nat.cast_pos.mpr hQ.T_pos
  set w := gjsWeight α
  have hw0 : 0 < w := gjsWeight_pos hα; have hw1 : w < 1 := gjsWeight_lt_one hα.le
  obtain ⟨hlog_bd, hlog1_bd, hsqrt_bd, hk3_bd⟩ := stat_aux_ineq hk hN hkN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h2log_nn : 0 ≤ 2 + Real.log (1 + (N : ℝ)) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + (N : ℝ))]
  have hnorm : piNorm π_Q φ_Q ≤ Real.sqrt ((k : ℝ) / c₀) := by
    refine (piNorm_le_inv_sqrt_min hφQ (div_pos hc0 hk_real) hQ.min_stationary).trans_eq ?_
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have hTmix_pos : 0 < M_Q.mixingTime π_Q (1 / 8) :=
    mixingTime_pos_of_two_le hk hQ.probDist ⟨T_Q, hQ.mix_le⟩
  have hTmix_le : M_Q.mixingTime π_Q (1 / 8) ≤ T_Q := Matrix.mixingTime_le_of_le hQ.mix_le
  let E_fin (s : Fin k) : Set (Fin (N + 1) → Fin k) := {q | 2 * π_Q s < empStateFreq q s}
  let E_s (s : Fin k) : Set (ℕ → Fin k) := {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_fin s}
  have hEs_ms (s : Fin k) : MeasurableSet (E_s s) :=
    (measurable_prefix N) (MeasurableSet.of_discrete (s := E_fin s))
  let R_Q (s : Fin k) (ω : ℕ → Fin k) : ℝ :=
    6 * Real.log (N : ℝ) *
        (∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M_Q s a|) +
      3 * ∑ a : Fin k, if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 ∧ 0 < M_Q s a
        then M_Q s a * max 1 (Real.log (1 / M_Q s a)) else 0
  let L_freq (ω : ℕ → Fin k) : ℝ :=
    ∑ s : Fin k, |empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s - π_Q s|
  have hRQ_nn (s : Fin k) (ω : ℕ → Fin k) : 0 ≤ R_Q s ω := by
    refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ ?_))
    split_ifs <;> [exact mul_nonneg (hQ.stochastic.nonneg s a)
      (le_trans zero_le_one (le_max_left _ _)); exact le_rfl]
  have hpt (ω : ℕ → Fin k) :
      |markovGJS M_A (empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1)) α
          (empStateFreq (fun i : Fin (N + 1) ↦ ω i.1)) -
        markovGJS M_A M_Q α π_Q| ≤
      (∑ s : Fin k, ((E_s s).indicator (fun _ ↦ (1 : ℝ)) ω + 2 * π_Q s * R_Q s ω)) +
      Real.log 2 * L_freq ω := by
    let aQ : Fin (N + 1) → Fin k := fun i ↦ ω i.1
    have htri := abs_add_le
      (markovGJS M_A (empTransitionMatrix aQ) α (empStateFreq aQ) -
        markovGJS M_A M_Q α (empStateFreq aQ))
      (markovGJS M_A M_Q α (empStateFreq aQ) - markovGJS M_A M_Q α π_Q)
    rw [sub_add_sub_cancel] at htri
    have h21 : |markovGJS M_A (empTransitionMatrix aQ) α (empStateFreq aQ) -
          markovGJS M_A M_Q α (empStateFreq aQ)| ≤
        ∑ s : Fin k, ((E_s s).indicator (fun _ ↦ (1 : ℝ)) ω + 2 * π_Q s * R_Q s ω) := by
      rw [markovGJS_def, markovGJS_def, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (empStateFreq_nonneg aQ s)]
      by_cases hω : ω ∈ E_s s
      · rw [Set.indicator_of_mem hω]
        have hg1 := gjsDiv_le_log_two_subprob hα.le (fun a ↦ (hMA s a).1)
          (empTransitionMatrix_nonneg aQ s) (hMA_row s) (empTransitionMatrix_row_sum_le_one aQ s)
        have hg2 := gjsDiv_le_log_two_subprob hα.le (fun a ↦ (hMA s a).1) (hQ.stochastic.nonneg s)
          (hMA_row s) (hQ.stochastic.row_sum s).le
        have hg_bd : |gjsDiv (M_A s) (empTransitionMatrix aQ s) α - gjsDiv (M_A s) (M_Q s) α| ≤ 1 :=
          abs_le.mpr ⟨by linarith [log_two_lt_one], by linarith [log_two_lt_one]⟩
        have hfreq_le1 : empStateFreq aQ s ≤ 1 :=
          (Finset.single_le_sum (fun x _ ↦ empStateFreq_nonneg aQ x)
            (Finset.mem_univ s)).trans_eq (isProbDist_empStateFreq hN_pos aQ).sum_eq_one
        have hnn : 0 ≤ 2 * π_Q s * R_Q s ω :=
          mul_nonneg (by linarith [hQ.probDist.nonneg s]) (hRQ_nn s ω)
        linarith [mul_le_mul hfreq_le1 hg_bd (abs_nonneg _) zero_le_one]
      · rw [Set.indicator_of_notMem hω, zero_add]
        have hdiv : |gjsDiv (M_A s) (empTransitionMatrix aQ s) α - gjsDiv (M_A s) (M_Q s) α| ≤
            R_Q s ω := by
          rw [gjsDiv_eq_sum_gjsPerspective, gjsDiv_eq_sum_gjsPerspective, ← Finset.sum_sub_distrib]
          have hsymm : (∑ b : Fin k, (gjsPerspective w (M_A s b) (empTransitionMatrix aQ s b) -
              gjsPerspective w (M_A s b) (M_Q s b))) =
              ∑ b : Fin k, (gjsPerspective (1 - w) (empTransitionMatrix aQ s b) (M_A s b) -
                gjsPerspective (1 - w) (M_Q s b) (M_A s b)) :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [gjsPerspective_symm w (M_A s b) (empTransitionMatrix aQ s b),
                gjsPerspective_symm w (M_A s b) (M_Q s b)]
          rw [hsymm]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (row_gjsPerspective_sub_left_le hN
            (sub_pos.mpr hw1) (by linarith) aQ s
            (fun b ↦ ⟨hQ.stochastic.nonneg s b, stochastic_le_one hQ.stochastic s b⟩) (hMA s))
        exact mul_le_mul (not_lt.mp hω) hdiv (abs_nonneg _) (by linarith [hQ.probDist.nonneg s])
    have h22 : |markovGJS M_A M_Q α (empStateFreq aQ) - markovGJS M_A M_Q α π_Q| ≤
        Real.log 2 * L_freq ω := by
      rw [markovGJS_def, markovGJS_def, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← sub_mul, abs_mul, mul_comm (Real.log 2)]
      have hb := gjsDiv_le_log_two_subprob hα.le (fun a ↦ (hMA s a).1) (hQ.stochastic.nonneg s)
        (hMA_row s) (hQ.stochastic.row_sum s).le
      rw [abs_of_nonneg hb.1]; exact mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)
    exact htri.trans (add_le_add h21 h22)
  have hint_lhs := integrable_prefix_func (N := N) hQ.k_pos P_Q fun q ↦
    |markovGJS M_A (empTransitionMatrix q) α (empStateFreq q) - markovGJS M_A M_Q α π_Q|
  have hint_ind (s : Fin k) := (integrable_const (μ := P_Q) (1 : ℝ)).indicator (hEs_ms s)
  have hint_RQ (s : Fin k) : Integrable (R_Q s) P_Q :=
    integrable_prefix_func (N := N) hQ.k_pos P_Q fun q ↦
      6 * Real.log (N : ℝ) * (∑ a : Fin k, |empTransitionMatrix q s a - M_Q s a|) +
        3 * ∑ a : Fin k, if empTransitionMatrix q s a = 0 ∧ 0 < M_Q s a then
          M_Q s a * max 1 (Real.log (1 / M_Q s a)) else 0
  have hint_s (s : Fin k) :
      Integrable (fun ω ↦ (E_s s).indicator (fun _ ↦ (1 : ℝ)) ω + 2 * π_Q s * R_Q s ω) P_Q :=
    (hint_ind s).add ((hint_RQ s).const_mul (2 * π_Q s))
  have hint_Lfreq : Integrable L_freq P_Q :=
    integrable_prefix_func (N := N) hQ.k_pos P_Q fun q ↦ ∑ s : Fin k, |empStateFreq q s - π_Q s|
  have hsum_Es : ∑ s : Fin k, P_Q.real (E_s s) ≤
      (544 * (T_Q : ℝ) / (c₀ * Real.sqrt c₀)) *
        (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by
    have hper_s (s : Fin k) : P_Q.real (E_s s) ≤
        (544 * (T_Q : ℝ) / (c₀ * Real.sqrt c₀)) * ((k : ℝ) * Real.sqrt (k : ℝ) / (N : ℝ)) := by
      let f_s : Fin k → ℝ := fun x ↦ if x = s then 1 else 0
      have hsub : E_s s ⊆ {ω | (1 + 1) * π_Q s * (N : ℝ) ≤ ∑ i : Fin N, f_s (ω i.1)} :=
        fun ω hω ↦ by
          change 2 * π_Q s < empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s at hω
          rw [empStateFreq_apply, lt_div_iff₀ hN_real] at hω
          change (1 + 1) * π_Q s * (N : ℝ) ≤ ∑ i : Fin N, f_s (ω i.1)
          rw [show (∑ i : Fin N, f_s (ω i.1)) =
            (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) by
            simp [f_s, transitionVisitCount_def]]; linarith
      have hup := markov_state_visit_chernoff_upper (N := N) (f := f_s) hQ.stochastic hQ.probDist
        hQ.stationary hQ.stationary_pos hφQ (by norm_num : (1 / 8 : ℝ) ≤ 1 / 8)
        ⟨T_Q, hQ.mix_le⟩ hTmix_pos (fun x ↦ by dsimp [f_s]; split_ifs <;> norm_num) zero_le_one
      dsimp only at hup
      rw [show ∑ x : Fin k, π_Q x * f_s x = π_Q s by simp [f_s], one_pow, min_self] at hup
      set u := c₀ * (N : ℝ) / (544 * (T_Q : ℝ) * (k : ℝ))
      have hrate : -1 * π_Q s * (N : ℝ) / (72 * (M_Q.mixingTime π_Q (1 / 8) : ℝ)) ≤ -u := by
        have hTm : (M_Q.mixingTime π_Q (1 / 8) : ℝ) ≤ (T_Q : ℝ) := Nat.cast_le.mpr hTmix_le
        have hTm_pos : (0 : ℝ) < (M_Q.mixingTime π_Q (1 / 8) : ℝ) := Nat.cast_pos.mpr hTmix_pos
        have hdiv := div_le_div₀ (mul_nonneg (hQ.probDist.nonneg s) hN_real.le)
          (mul_le_mul_of_nonneg_right (hQ.min_stationary s) hN_real.le) (by positivity)
          (by linarith : 72 * (M_Q.mixingTime π_Q (1 / 8) : ℝ) ≤ 544 * (T_Q : ℝ))
        have hneg : -1 * π_Q s * (N : ℝ) / (72 * (M_Q.mixingTime π_Q (1 / 8) : ℝ)) =
            -(π_Q s * (N : ℝ) / (72 * (M_Q.mixingTime π_Q (1 / 8) : ℝ))) := by ring
        have hu_eq : u = (c₀ / (k : ℝ)) * (N : ℝ) / (544 * (T_Q : ℝ)) := by dsimp [u]; ring
        rw [hneg, hu_eq]; linarith
      calc P_Q.real (E_s s)
          ≤ P_Q.real {ω | (1 + 1) * π_Q s * (N : ℝ) ≤ ∑ i : Fin N, f_s (ω i.1)} :=
            measureReal_mono hsub
        _ ≤ piNorm π_Q φ_Q *
              Real.exp (-1 * π_Q s * (N : ℝ) / (72 * (M_Q.mixingTime π_Q (1 / 8) : ℝ))) := hup
        _ ≤ Real.sqrt ((k : ℝ) / c₀) * (544 * (T_Q : ℝ) * (k : ℝ) / (c₀ * (N : ℝ))) :=
            mul_le_mul hnorm ((Real.exp_le_exp.mpr hrate).trans
              ((exp_neg_le_inv (by positivity : 0 < u)).trans_eq
                (by dsimp [u]; field_simp [hc0.ne', hN_real.ne'])))
              (Real.exp_pos _).le (by positivity)
        _ = (544 * (T_Q : ℝ) / (c₀ * Real.sqrt c₀)) * ((k : ℝ) * Real.sqrt (k : ℝ) / (N : ℝ)) := by
            rw [Real.sqrt_div hk_real.le]; field_simp [hc0.ne', (Real.sqrt_pos.mpr hc0).ne']
    have hsqk : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      nlinarith [Real.sqrt_nonneg (k : ℝ), Real.mul_self_sqrt hk_real.le,
        show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
    calc ∑ s : Fin k, P_Q.real (E_s s)
        ≤ (544 * (T_Q : ℝ) / (c₀ * Real.sqrt c₀)) * ((k : ℝ) ^ 2 * Real.sqrt (k : ℝ) / (N : ℝ)) :=
          (Finset.sum_le_sum fun s _ ↦ hper_s s).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      _ ≤ (544 * (T_Q : ℝ) / (c₀ * Real.sqrt c₀)) *
            (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) ≤ (k : ℝ) ^ 3 := by
            nlinarith [sq_nonneg (k : ℝ), hsqk]
          simpa [div_mul_eq_mul_div] using div_le_div_of_nonneg_right
            (by nlinarith [pow_nonneg hk_real.le 3, hlog1_bd, h1] :
              (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) ≤
                (k : ℝ) ^ 3 * Real.log (1 + (N : ℝ) / (k : ℝ))) hN_real.le
  have hsum_RQ : ∑ s : Fin k, 2 * π_Q s * ∫ ω, R_Q s ω ∂P_Q ≤
      (104448 * (T_Q : ℝ) / Real.sqrt c₀ + 168) *
          (Real.log (N : ℝ) * Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) +
        (32640 * ((T_Q + 1 : ℕ) : ℝ) + 12) *
          (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by
    have hcs_pi : ∑ s : Fin k, Real.sqrt (π_Q s) ≤ Real.sqrt (k : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin k ↦ (1 : ℝ)) (fun s ↦ Real.sqrt (π_Q s))
      have h1 : (∑ s : Fin k, (Real.sqrt (π_Q s)) ^ 2) = 1 :=
        (Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (hQ.probDist.nonneg s)).trans
          hQ.probDist.sum_eq_one
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, h1] at hcs
      exact (Real.sqrt_le_sqrt hcs).trans_eq'
        (Real.sqrt_sq (Finset.sum_nonneg fun s _ ↦ Real.sqrt_nonneg _))
    have hper_s (s : Fin k) : 2 * π_Q s * ∫ ω, R_Q s ω ∂P_Q ≤
        (104448 * (T_Q : ℝ) / Real.sqrt c₀) *
            (Real.log (N : ℝ) * (Real.sqrt (k : ℝ) / (N : ℝ))) +
          168 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (N : ℝ)) * Real.sqrt (π_Q s) +
          6528 * ((T_Q + 1 : ℕ) : ℝ) * (k : ℝ) * (2 + Real.log (1 + (N : ℝ))) / (N : ℝ) +
          12 * (k : ℝ) * π_Q s / (N : ℝ) := by
      have hbd := expected_row_gjs_stat_bound hQ.k_pos hN hQ.T_pos hN_burn hQ hφQ s
      have hps := hQ.stationary_pos s
      set u := π_Q s * (N : ℝ) / (4352 * (T_Q : ℝ))
      have hexp_s : π_Q s * Real.exp (-π_Q s * (N : ℝ) / (4352 * (T_Q : ℝ))) ≤
          4352 * (T_Q : ℝ) / (N : ℝ) := by
        rw [show -π_Q s * (N : ℝ) / (4352 * (T_Q : ℝ)) = -u by dsimp [u]; ring,
          show π_Q s * Real.exp (-u) = (u * Real.exp (-u)) * (4352 * (T_Q : ℝ) / (N : ℝ)) by
            dsimp [u]; field_simp [hTQ_real.ne', hN_real.ne']]
        exact (mul_le_mul_of_nonneg_right (u_mul_exp_neg_le_one u)
          (by positivity : (0 : ℝ) ≤ 4352 * (T_Q : ℝ) / (N : ℝ))).trans_eq (one_mul _)
      have ha1 : 2 * π_Q s * (12 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / c₀) *
            Real.exp (-π_Q s * (N : ℝ) / (4352 * (T_Q : ℝ)))) ≤
          (104448 * (T_Q : ℝ) / Real.sqrt c₀) *
            (Real.log (N : ℝ) * (Real.sqrt (k : ℝ) / (N : ℝ))) :=
        (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hexp_s
          (by positivity : 0 ≤ 24 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / c₀))).trans_eq (by
          rw [Real.sqrt_div hk_real.le]; field_simp [(Real.sqrt_pos.mpr hc0).ne']; ring))
      have ha2 : 2 * π_Q s * (84 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (π_Q s * (N : ℝ)))) =
          168 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (N : ℝ)) * Real.sqrt (π_Q s) := by
        rw [show 2 * π_Q s * (84 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (π_Q s * (N : ℝ)))) =
            168 * Real.log (N : ℝ) * (Real.sqrt ((π_Q s) ^ 2) *
              Real.sqrt ((k : ℝ) / (π_Q s * (N : ℝ)))) by rw [Real.sqrt_sq hps.le]; ring,
          ← Real.sqrt_mul (sq_nonneg _), show (π_Q s) ^ 2 * ((k : ℝ) / (π_Q s * (N : ℝ))) =
            ((k : ℝ) / (N : ℝ)) * π_Q s by field_simp [hps.ne', hN_real.ne'],
          Real.sqrt_mul (by positivity)]; ring
      have ha3 : 2 * π_Q s * (3264 * ((T_Q + 1 : ℕ) : ℝ) * (k : ℝ) * (2 + Real.log (1 + (N : ℝ))) /
            ((N : ℝ) * π_Q s)) =
          6528 * ((T_Q + 1 : ℕ) : ℝ) * (k : ℝ) * (2 + Real.log (1 + (N : ℝ))) / (N : ℝ) := by
        field_simp [hps.ne', hN_real.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hbd (by linarith : 0 ≤ 2 * π_Q s)
      linarith [show 2 * π_Q s * (6 * (k : ℝ) / (N : ℝ)) = 12 * (k : ℝ) * π_Q s / (N : ℝ) by ring]
    have hsum_le : ∑ s : Fin k, 2 * π_Q s * ∫ ω, R_Q s ω ∂P_Q ≤
        (104448 * (T_Q : ℝ) / Real.sqrt c₀) *
            (Real.log (N : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ) / (N : ℝ))) +
          168 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (N : ℝ)) *
              (∑ s : Fin k, Real.sqrt (π_Q s)) +
          6528 * ((T_Q + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 * (2 + Real.log (1 + (N : ℝ))) / (N : ℝ) +
          12 * (k : ℝ) / (N : ℝ) := by
      refine (Finset.sum_le_sum fun s _ ↦ hper_s s).trans_eq ?_
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, show ∀ s : Fin k, 12 * (k : ℝ) * π_Q s / (N : ℝ) =
          (12 * (k : ℝ) / (N : ℝ)) * π_Q s from fun s ↦ by ring, ← Finset.mul_sum,
        hQ.probDist.sum_eq_one, mul_one]; ring
    have ht1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk3_bd hlogN_nn)
      (by positivity : 0 ≤ 104448 * (T_Q : ℝ) / Real.sqrt c₀)
    have ht2 : 168 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (N : ℝ)) *
          (∑ s : Fin k, Real.sqrt (π_Q s)) ≤
        168 * (Real.log (N : ℝ) *
          Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hcs_pi
        (by positivity : 0 ≤ 168 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (N : ℝ)))
      have h2 : Real.sqrt ((k : ℝ) / (N : ℝ)) * Real.sqrt (k : ℝ) =
          (k : ℝ) / Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_div hk_real.le, div_mul_eq_mul_div, Real.mul_self_sqrt hk_real.le]
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_bd hlogN_nn)
        (by norm_num : (0 : ℝ) ≤ 168)
      linarith [show 168 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (N : ℝ)) * Real.sqrt (k : ℝ) =
        168 * (Real.log (N : ℝ) * ((k : ℝ) / Real.sqrt (N : ℝ))) by rw [← h2]; ring]
    have ht3 : 6528 * ((T_Q + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 * (2 + Real.log (1 + (N : ℝ))) / (N : ℝ) ≤
        32640 * ((T_Q + 1 : ℕ) : ℝ) *
          (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by
      calc 6528 * ((T_Q + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 * (2 + Real.log (1 + (N : ℝ))) / (N : ℝ)
          = (6528 * ((T_Q + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 / (N : ℝ)) *
              (2 + Real.log (1 + (N : ℝ))) := by ring
        _ ≤ (6528 * ((T_Q + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 / (N : ℝ)) *
              (5 * (k : ℝ) * Real.log (1 + (N : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        _ = _ := by ring
    have ht4 : 12 * (k : ℝ) / (N : ℝ) ≤
        12 * (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (k_le_k3_log_div hk hN hkN)
        (by norm_num : (0 : ℝ) ≤ 12)
    linarith
  have hfreq_bd : Real.log 2 * ∫ ω, L_freq ω ∂P_Q ≤
      (144 * Real.log 2 * Real.sqrt (T_Q : ℝ) / Real.sqrt c₀) * ((k : ℝ) / Real.sqrt (N : ℝ)) := by
    have hl := expected_l1_empStateFreq_sub_stationary_le hN_pos hQ.stochastic hQ.probDist
      hQ.stationary hQ.stationary_pos hφQ (by norm_num : (1 / 8 : ℝ) ≤ 1 / 8)
      ⟨T_Q, hQ.mix_le⟩ hTmix_pos
    have hsqrt_T : Real.sqrt ((M_Q.mixingTime π_Q (1 / 8) : ℝ) * (k : ℝ) / (N : ℝ)) ≤
        Real.sqrt (T_Q : ℝ) * Real.sqrt ((k : ℝ) / (N : ℝ)) := by
      have h1 : (M_Q.mixingTime π_Q (1 / 8) : ℝ) * (k : ℝ) / (N : ℝ) ≤
          (T_Q : ℝ) * ((k : ℝ) / (N : ℝ)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTmix_le) (by positivity)
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul hTQ_real.le _)
    calc Real.log 2 * ∫ ω, L_freq ω ∂P_Q
        ≤ Real.log 2 * (144 * piNorm π_Q φ_Q *
            Real.sqrt ((M_Q.mixingTime π_Q (1 / 8) : ℝ) * (k : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hl (Real.log_nonneg one_le_two)
      _ ≤ Real.log 2 * (144 * Real.sqrt ((k : ℝ) / c₀) *
            (Real.sqrt (T_Q : ℝ) * Real.sqrt ((k : ℝ) / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by norm_num))
            hsqrt_T (Real.sqrt_nonneg _) (by positivity)) (Real.log_nonneg one_le_two)
      _ = _ := by
          rw [Real.sqrt_div hk_real.le, Real.sqrt_div hk_real.le]
          field_simp [(Real.sqrt_pos.mpr hc0).ne', (Real.sqrt_pos.mpr hN_real).ne']
          rw [Real.sq_sqrt hk_real.le]
  calc ∫ ω : ℕ → Fin k,
        |markovGJS M_A (empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1)) α
            (empStateFreq (fun i : Fin (N + 1) ↦ ω i.1)) -
          markovGJS M_A M_Q α π_Q| ∂P_Q
      ≤ ∫ ω, ((∑ s : Fin k, ((E_s s).indicator (fun _ ↦ (1 : ℝ)) ω + 2 * π_Q s * R_Q s ω)) +
          Real.log 2 * L_freq ω) ∂P_Q :=
        integral_mono hint_lhs ((integrable_finsetSum Finset.univ fun s _ ↦ hint_s s).add
          (hint_Lfreq.const_mul _)) hpt
    _ = (∑ s : Fin k, P_Q.real (E_s s)) + (∑ s : Fin k, 2 * π_Q s * ∫ ω, R_Q s ω ∂P_Q) +
          Real.log 2 * ∫ ω, L_freq ω ∂P_Q := by
        rw [integral_add (integrable_finsetSum Finset.univ fun s _ ↦ hint_s s)
            (hint_Lfreq.const_mul _), integral_finsetSum _ fun s _ ↦ hint_s s,
          integral_const_mul, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_add (hint_ind s) ((hint_RQ s).const_mul _),
          integral_indicator_const _ (hEs_ms s), smul_eq_mul, mul_one, integral_const_mul]
    _ ≤ _ := by linarith [hsum_Es, hsum_RQ, hfreq_bd]

/-! ### 2. Headline Statistical Error Bound for Markov GJS Divergence -/

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

private theorem natLog2_add_one_le_four_mul_log {N : ℕ} (hN : 2 ≤ N) :
    ((Nat.log 2 N : ℝ) + 1) ≤ 4 * Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlogN : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := hlog2.trans (Real.log_le_log (by norm_num) hN2)
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hnatlog : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  linarith

/-- Expected statistical estimation error bound for `markovGJS` (Theorem 3.2, `thm:sta-error`):
for two bounded-mixing ergodic `k`-state chains `(M_P, π_P)` and `(M_Q, π_Q)` satisfying
`π_P(s), π_Q(s) ≥ c₀ / k` with `c₀ > 0`, the expected absolute estimation error of `markovGJS`
under independent paths scales as
`O(log N · √(k³ log(kN) / N) + (k³ / N) log(1 + N / k) + k / √N)`. -/
theorem expected_markovGJS_stat_error_le {k N T_P T_Q : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N)
    {M_P M_Q : Matrix (Fin k) (Fin k) ℝ} {π_P π_Q φ_P φ_Q : Fin k → ℝ} {c₀ α : ℝ}
    (hP : IsErgodicBoundedChain M_P π_P c₀ T_P) (hQ : IsErgodicBoundedChain M_Q π_Q c₀ T_Q)
    (hφP : IsProbDist φ_P) (hφQ : IsProbDist φ_Q) (hα : 0 < α) :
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
  let P_P := markovPathLaw hφP hP.stochastic
  let P_Q := markovPathLaw hφQ hQ.stochastic
  have hint_lhs := integrable_prefix_prod (N := N) hP.k_pos P_P P_Q fun q₁ q₂ ↦
    |markovGJS (empTransitionMatrix q₁) (empTransitionMatrix q₂) α (empStateFreq q₂) -
      markovGJS M_P M_Q α π_Q|
  have hlhs_le_one :
      ∫ p : (ℕ → Fin k) × (ℕ → Fin k),
          |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
              (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
              (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
            markovGJS M_P M_Q α π_Q| ∂(P_P.prod P_Q) ≤ 1 := by
    have hpt1 (p : (ℕ → Fin k) × (ℕ → Fin k)) :
        |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
            (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
            (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
          markovGJS M_P M_Q α π_Q| ≤ 1 :=
      abs_markovGJS_emp_sub_le_one (by omega : 0 < N) hP.stochastic hQ.stochastic hQ.probDist
        hα.le _ _
    exact (integral_mono hint_lhs (integrable_const (1 : ℝ)) hpt1).trans_eq (by simp [P_P, P_Q])
  have hc0_pos : 0 < c₀ := hP.c₀_pos
  have hc0_le1 : c₀ ≤ 1 := hP.c₀_le_one
  have hsqrt_c0_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc0_pos
  have hsqrt_c0_le1 : Real.sqrt c₀ ≤ 1 := (Real.sqrt_le_sqrt hc0_le1).trans_eq Real.sqrt_one
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hTP_ge1 : (1 : ℝ) ≤ (T_P : ℝ) := by exact_mod_cast hP.T_pos
  have hTQ_ge1 : (1 : ℝ) ≤ (T_Q : ℝ) := by exact_mod_cast hQ.T_pos
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlogkN_ge1 : (1 : ℝ) ≤ Real.log ((k : ℝ) * (N : ℝ)) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (k : ℝ) * (N : ℝ) := by nlinarith
    have h := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at h
    push_cast at h; linarith
  have hlog1Nk_nn : 0 ≤ Real.log (1 + (N : ℝ) / (k : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (N : ℝ) / (k : ℝ) by positivity])
  have hterm1_nn : 0 ≤
      (52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) + 84 / Real.sqrt c₀ +
          104448 * (T_Q : ℝ) / Real.sqrt c₀ + 168) *
        (Real.log (N : ℝ) *
          Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) := by positivity
  have hterm2_nn : 0 ≤
      (16320 * ((T_P + 1 : ℕ) : ℝ) / c₀ + 544 * (T_Q : ℝ) / (c₀ * Real.sqrt c₀) +
          32640 * ((T_Q + 1 : ℕ) : ℝ) + 18) *
        (((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ))) := by positivity
  have hterm3_nn : 0 ≤
      (144 * Real.log 2 * Real.sqrt (T_Q : ℝ) / Real.sqrt c₀) *
        ((k : ℝ) / Real.sqrt (N : ℝ)) := by positivity
  have hsqrt_k3log : Real.sqrt (8 / (N : ℝ)) ≤
      Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by linarith))
    have hk3 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hk 3
    have hmul := mul_le_mul_of_nonneg_left hlogkN_ge1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)
    linarith
  have hN8_sqrt : (1 / 2 : ℝ) ≤ ((N : ℝ) / 8) * Real.sqrt (8 / (N : ℝ)) := by
    have hsq : ((N : ℝ) / 8 * Real.sqrt (8 / (N : ℝ))) ^ 2 = (N : ℝ) / 8 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [(by linarith : (N : ℝ) ≠ 0)]
    have hge : (1 / 2 : ℝ) ^ 2 ≤ ((N : ℝ) / 8 * Real.sqrt (8 / (N : ℝ))) ^ 2 := by
      rw [hsq]; linarith
    nlinarith [show 0 ≤ ((N : ℝ) / 8) * Real.sqrt (8 / (N : ℝ)) by positivity]
  by_cases hkN : k ^ 2 ≤ N
  · by_cases hNP : 2 * (Nat.log 2 N + 1) * T_P ≤ N
    · by_cases hNQ : 2 * (Nat.log 2 N + 1) * T_Q ≤ N
      · let T₁ (p : (ℕ → Fin k) × (ℕ → Fin k)) : ℝ :=
          |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
              (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
              (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
            markovGJS M_P (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
              (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1))|
        let T₂ (ω : ℕ → Fin k) : ℝ :=
          |markovGJS M_P (empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1)) α
              (empStateFreq (fun i : Fin (N + 1) ↦ ω i.1)) -
            markovGJS M_P M_Q α π_Q|
        have hpt (p : (ℕ → Fin k) × (ℕ → Fin k)) :
            |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
                (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
                (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
              markovGJS M_P M_Q α π_Q| ≤ T₁ p + T₂ p.2 := by
          have htri := abs_add_le
            (markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
                (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
                (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
              markovGJS M_P (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
                (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)))
            (markovGJS M_P (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
                (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
              markovGJS M_P M_Q α π_Q)
          rwa [sub_add_sub_cancel] at htri
        have hint_T1 := integrable_prefix_prod (N := N) hP.k_pos P_P P_Q fun q₁ q₂ ↦
          |markovGJS (empTransitionMatrix q₁) (empTransitionMatrix q₂) α (empStateFreq q₂) -
            markovGJS M_P (empTransitionMatrix q₂) α (empStateFreq q₂)|
        have hint_T2 := integrable_prefix_prod (N := N) hP.k_pos P_P P_Q fun _ q₂ ↦
          |markovGJS M_P (empTransitionMatrix q₂) α (empStateFreq q₂) - markovGJS M_P M_Q α π_Q|
        have hT1 := expected_T1_bound hk hN hkN hNP hP hQ.stochastic hφP hφQ hα
        have hT2 := expected_T2_bound hk hN hkN hNQ
          (fun s a ↦ ⟨hP.stochastic.nonneg s a, stochastic_le_one hP.stochastic s a⟩)
          (fun s ↦ (hP.stochastic.row_sum s).le) hQ hφQ hα
        have hT2_prod :
            ∫ p : (ℕ → Fin k) × (ℕ → Fin k), T₂ p.2 ∂(P_P.prod P_Q) = ∫ ω, T₂ ω ∂P_Q := by
          have hmul := MeasureTheory.integral_prod_mul (μ := P_P) (ν := P_Q) (fun _ ↦ (1 : ℝ)) T₂
          simpa [P_P] using hmul
        have hint_mono :
            ∫ p : (ℕ → Fin k) × (ℕ → Fin k),
                |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
                    (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
                    (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
                  markovGJS M_P M_Q α π_Q| ∂(P_P.prod P_Q) ≤
              (∫ p, T₁ p ∂(P_P.prod P_Q)) + ∫ ω, T₂ ω ∂P_Q := by
          calc ∫ p : (ℕ → Fin k) × (ℕ → Fin k),
                |markovGJS (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.1 i.1))
                    (empTransitionMatrix (fun i : Fin (N + 1) ↦ p.2 i.1)) α
                    (empStateFreq (fun i : Fin (N + 1) ↦ p.2 i.1)) -
                  markovGJS M_P M_Q α π_Q| ∂(P_P.prod P_Q)
              ≤ ∫ p, (T₁ p + T₂ p.2) ∂(P_P.prod P_Q) :=
                integral_mono hint_lhs (hint_T1.add hint_T2) hpt
            _ = (∫ p, T₁ p ∂(P_P.prod P_Q)) + ∫ p, T₂ p.2 ∂(P_P.prod P_Q) :=
                integral_add hint_T1 hint_T2
            _ = (∫ p, T₁ p ∂(P_P.prod P_Q)) + ∫ ω, T₂ ω ∂P_Q := by rw [hT2_prod]
        linarith
      · have hNQ_lt : (N : ℝ) < 2 * ((Nat.log 2 N : ℝ) + 1) * (T_Q : ℝ) := by
          exact_mod_cast (not_le.mp hNQ)
        have hTQ_log : (N : ℝ) / 8 ≤ (T_Q : ℝ) * Real.log (N : ℝ) := by
          have hlog4 := natLog2_add_one_le_four_mul_log hN
          nlinarith
        have hcoeff : 104448 * (T_Q : ℝ) ≤
            52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) + 84 / Real.sqrt c₀ +
              104448 * (T_Q : ℝ) / Real.sqrt c₀ + 168 := by
          have h1 : 104448 * (T_Q : ℝ) ≤ 104448 * (T_Q : ℝ) / Real.sqrt c₀ := by
            rw [le_div_iff₀ hsqrt_c0_pos]; nlinarith
          have h2 : 0 ≤ 52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) := by positivity
          have h3 : 0 ≤ 84 / Real.sqrt c₀ := by positivity
          linarith
        have h1_ge : 1 ≤
            (52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) + 84 / Real.sqrt c₀ +
                104448 * (T_Q : ℝ) / Real.sqrt c₀ + 168) *
              (Real.log (N : ℝ) *
                Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) := by
          calc (1 : ℝ) ≤ 104448 * (1 / 2 : ℝ) := by norm_num
            _ ≤ 104448 * (((N : ℝ) / 8) * Real.sqrt (8 / (N : ℝ))) :=
                mul_le_mul_of_nonneg_left hN8_sqrt (by norm_num)
            _ ≤ 104448 * (((T_Q : ℝ) * Real.log (N : ℝ)) *
                  Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hTQ_log hsqrt_k3log (by positivity) (by positivity)) (by norm_num)
            _ = (104448 * (T_Q : ℝ)) * (Real.log (N : ℝ) *
                  Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
        linarith
    · have hNP_lt : (N : ℝ) < 2 * ((Nat.log 2 N : ℝ) + 1) * (T_P : ℝ) := by
        exact_mod_cast (not_le.mp hNP)
      have hTP_log : (N : ℝ) / 8 ≤ (T_P : ℝ) * Real.log (N : ℝ) := by
        have hlog4 := natLog2_add_one_le_four_mul_log hN
        nlinarith
      have hcoeff : 52224 * (T_P : ℝ) ≤
          52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) + 84 / Real.sqrt c₀ +
            104448 * (T_Q : ℝ) / Real.sqrt c₀ + 168 := by
        have hc0_prod : c₀ * Real.sqrt c₀ ≤ 1 := by nlinarith
        have h1 : 52224 * (T_P : ℝ) ≤ 52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) := by
          rw [le_div_iff₀ (mul_pos hc0_pos hsqrt_c0_pos)]; nlinarith
        have h2 : 0 ≤ 84 / Real.sqrt c₀ := by positivity
        have h3 : 0 ≤ 104448 * (T_Q : ℝ) / Real.sqrt c₀ := by positivity
        linarith
      have h1_ge : 1 ≤
          (52224 * (T_P : ℝ) / (c₀ * Real.sqrt c₀) + 84 / Real.sqrt c₀ +
              104448 * (T_Q : ℝ) / Real.sqrt c₀ + 168) *
            (Real.log (N : ℝ) *
              Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) := by
        calc (1 : ℝ) ≤ 52224 * (1 / 2 : ℝ) := by norm_num
          _ ≤ 52224 * (((N : ℝ) / 8) * Real.sqrt (8 / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hN8_sqrt (by norm_num)
          _ ≤ 52224 * (((T_P : ℝ) * Real.log (N : ℝ)) *
                Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hTP_log hsqrt_k3log (by positivity) (by positivity)) (by norm_num)
          _ = (52224 * (T_P : ℝ)) * (Real.log (N : ℝ) *
                Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      linarith
  · have hNk2 : (N : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast (not_le.mp hkN)
    have hk_div : (1 : ℝ) ≤ (k : ℝ) / Real.sqrt (N : ℝ) := by
      rw [one_le_div (Real.sqrt_pos.mpr (by linarith))]
      have hsq := Real.sqrt_le_sqrt hNk2.le
      rwa [Real.sqrt_sq (by linarith)] at hsq
    have hsqrt_TQ : (1 : ℝ) ≤ Real.sqrt (T_Q : ℝ) := by
      simpa using Real.sqrt_le_sqrt hTQ_ge1
    have h3_ge : 1 ≤
        (144 * Real.log 2 * Real.sqrt (T_Q : ℝ) / Real.sqrt c₀) *
          ((k : ℝ) / Real.sqrt (N : ℝ)) := by
      have hpre : (72 : ℝ) ≤ 144 * Real.log 2 * Real.sqrt (T_Q : ℝ) / Real.sqrt c₀ := by
        rw [le_div_iff₀ hsqrt_c0_pos]
        have h72 : (72 : ℝ) * Real.sqrt c₀ ≤ 72 := by linarith
        have h144 : (72 : ℝ) ≤ 144 * Real.log 2 := by linarith
        have hmul := mul_le_mul h144 hsqrt_TQ zero_le_one (by positivity)
        linarith
      have hmul := mul_le_mul hpre hk_div zero_le_one (by positivity)
      linarith
    linarith

end Theorem32StatError

end Papers.arxiv_2510_07500
