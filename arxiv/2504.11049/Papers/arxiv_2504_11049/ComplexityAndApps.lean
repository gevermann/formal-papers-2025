module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Giovannetti, Seth Lloyd, Lorenzo
   Maccone, "A quantum algorithm for estimating the determinant", arXiv:2504.11049,
   https://arxiv.org/abs/2504.11049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Papers.arxiv_2504_11049.ErrorBudget
public import Papers.arxiv_2504_11049.QuantumPhaseEstimation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Complexity Bounds, Spectral-Sum Applications, and Non-Vacuity Witnesses

This module formalizes:
1. The resource accounting and complexity bounds from the main text (Eqs. `\eqref{sec}`,
   `\eqref{sec1}`, `main.tex:72-83, 108-118, 190-207`), Appendix B (Eqs. `\label{COMP1}`–
   `\label{COMPNnew}`, `main.tex:413-511`), Appendix C (Eq. `\label{COMPNnew2323}`,
   `main.tex:698-718`), and Appendix D doubling-restart overhead (`main.tex:730-735`).
2. The "Other applications" section (`main.tex:220-251`), including the general differentiable
   spectral-sum error bound (Eq. `\label{ddd}`), the Hamiltonian partition function
   `Z(β) = ∑_j e^{-β E_j} = Tr(exp(-β H))`, and the density-matrix von Neumann entropy
   `S(ρ) = -∑_j p_j log p_j = (log 2) * Cslib.Quantum.vonNeumannEntropy ρ`.
3. Concrete non-degenerate intended-domain witnesses (including the non-diagonal `2`-sparse
   positive definite matrix `[[3/8, 1/8], [1/8, 3/8]]` wired end-to-end with `qpeCondPMF` and
   `relError_logDet_le_eps`).

All results correspond to Vittorio Giovannetti, Seth Lloyd, and Lorenzo Maccone,
*"A quantum algorithm for estimating the determinant"* (`arXiv:2504.11049`).

## Main definitions

- `berryTau`, `berryQueryCost`, `berryTwoQubitCost`, `oracleSimTimeCost`, `globalSimCost`,
  `qpeStepCost`, `logDetTotalCost`: exact resource-accounting cost functions from Appendix B.
- `partitionFunction`: thermal partition function `Z(β) = ∑_j e^{-β E_j}`.
- `vonNeumannEntropyNat`: natural-logarithm von Neumann entropy `S(ρ) = -∑_j p_j log p_j`.
- `nonDiagonalWitnessMatrix`: concrete `2`-sparse non-diagonal rescaled positive definite matrix
  with eigenvalues `1 / 2` and `1 / 4`.

## Main results

- `oracleSimTimeCost_le`, `globalSimCost_le_of_queryCost_le`, `berryTwoQubitCost_le_of_rescaled`,
  `logDetTotalCost_le_of_rescaled`: Appendix B cost-domination inequalities (Eqs.
  `\label{timecomp}`).
- `real_N_mc_mul_N_qpe_eq`, `exists_params_relError_and_cost_le`: end-to-end parameter existence,
  target-`ε` relative-error & Chebyshev guarantees, and explicit complexity bounds matching
  Eqs. `\eqref{sec1}`, `\eqref{COMPNnew2323}`, and `\eqref{sec}`.
- `doubling_schedule_overhead_lt`: doubling-restart geometric overhead `< 2×` final QPE round
  (`main.tex:730-735`).
- `avg_abs_deriv_le_max`, `relError_spectralSum_le_of_deriv_le`,
  `relError_spectralSum_le_of_nonneg`: general differentiable spectral-sum error bounds
  (Eq. `\label{ddd}`, `main.tex:241-250`).
- `partitionFunction_eq_re_trace_exp`, `relError_partitionFunction_le`: partition function trace
  identity and relative error bound (`main.tex:39-40, 226-230`).
- `vonNeumannEntropyNat_eq_log_two_mul_cslib`, `relError_vonNeumannEntropyNat_le`: bridge to
  `Cslib.Quantum.vonNeumannEntropy` and relative error bound (`main.tex:41-43, 231-236`).
- `end_to_end_qpe_logDet_witness`, `joint_complexity_and_apps_witness`: non-degenerate joint
  non-vacuity witnesses on intended-domain matrices.
-/

public section

namespace Papers.arxiv_2504_11049

open scoped BigOperators Matrix ComplexOrder
open Cslib.Quantum Cslib.Probability.PMF

section ResourceAccounting

/-- Sparse Hamiltonian simulation scale parameter `τ = 2π s^2 ‖A‖ₘ` for evolution time `t = 2π`
(`main.tex:448`). -/
noncomputable def berryTau (s maxEntry : ℝ) : ℝ :=
  2 * Real.pi * s ^ 2 * maxEntry

/-- Query complexity expression `#_{query(A)} = τ log(τ/η) / log log(τ/η)` from Berry et al.
(`main.tex:440-441`). -/
noncomputable def berryQueryCost (tau η : ℝ) : ℝ :=
  tau * Real.log (tau / η) / Real.log (Real.log (tau / η))

/-- Extra 2-qubit gate complexity `#_{2-q} = τ log n * log^2(τ/η) / log log(τ/η)` from Berry et al.
(`main.tex:444-446`). -/
noncomputable def berryTwoQubitCost (n tau η : ℝ) : ℝ :=
  tau * Real.log n * Real.log (tau / η) ^ 2 / Real.log (Real.log (tau / η))

/-- Oracle time complexity `T^{[ora]}_U = #_{query(A)} + #_{2-q}` for one `c-U(2π)` call
(Eq. `\label{TU}`, `main.tex:469`). -/
noncomputable def oracleSimTimeCost (n tau η : ℝ) : ℝ :=
  berryQueryCost tau η + berryTwoQubitCost n tau η

/-- Global computational cost `#_U = #_{query(A)} * #_A + #_{2-q}` for one `c-U(2π)` call
(Eq. `\label{DDFewerq}`, `main.tex:479`). -/
noncomputable def globalSimCost (n tau η queryUnitCost : ℝ) : ℝ :=
  berryQueryCost tau η * queryUnitCost + berryTwoQubitCost n tau η

/-- Single-run QPE computational cost `N_qpe = 2^m * #_U + C_QFT` (Eq. `\label{COMP1}`,
`main.tex:416`). -/
noncomputable def qpeStepCost (m : ℕ) (unitaryCost qftCost : ℝ) : ℝ :=
  (2 ^ m : ℝ) * unitaryCost + qftCost

/-- Total computational cost `#_LgD = N * N_qpe = N * (2^m * #_U + C_QFT)` for `N` Monte Carlo
QPE runs (Eq. `\label{COMPN}`, `main.tex:433-434`). -/
noncomputable def logDetTotalCost (N m : ℕ) (unitaryCost qftCost : ℝ) : ℝ :=
  (N : ℝ) * qpeStepCost m unitaryCost qftCost

/-- Auxiliary bound: for `x ≥ e^e`, `log x ≥ e > 1` and `log (log x) ≥ 1`. -/
private lemma one_le_log_log_of_ge {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    Real.exp 1 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) := by
  have h1 : Real.exp 1 ≤ Real.log x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at hlog
  have h2 : 1 ≤ Real.log (Real.log x) := by
    have hlog := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at hlog
  exact ⟨h1, h2⟩

/-- **Oracle time-complexity domination** (Eq. `\label{timecomp}`, `main.tex:469-475`):
when `n ≥ e`, `τ / η ≥ e^e`, and `τ ≥ 0`, the extra 2-qubit gate term dominates the query term,
so `T^{[ora]}_U ≤ 2 * #_{2-q}`. -/
theorem oracleSimTimeCost_le {n tau η : ℝ} (hn : Real.exp 1 ≤ n)
    (htau : 0 ≤ tau) (hratio : Real.exp (Real.exp 1) ≤ tau / η) :
    oracleSimTimeCost n tau η ≤ 2 * berryTwoQubitCost n tau η := by
  obtain ⟨hlog, hloglog⟩ := one_le_log_log_of_ge hratio
  have hlogn : 1 ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos 1) hn
    rwa [Real.log_exp] at this
  have hlog_ge1 : 1 ≤ Real.log (tau / η) := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith
  have hq_le : berryQueryCost tau η ≤ berryTwoQubitCost n tau η := by
    unfold berryQueryCost berryTwoQubitCost
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have h1 : tau * Real.log (tau / η) ≤ tau * Real.log n * Real.log (tau / η) := by
      have hnn : 0 ≤ tau * Real.log (tau / η) := mul_nonneg htau (by linarith)
      calc tau * Real.log (tau / η)
          = (tau * Real.log (tau / η)) * 1 := (mul_one _).symm
        _ ≤ (tau * Real.log (tau / η)) * Real.log n := mul_le_mul_of_nonneg_left hlogn hnn
        _ = tau * Real.log n * Real.log (tau / η) := by ring
    have h2 : tau * Real.log n * Real.log (tau / η) ≤
        tau * Real.log n * Real.log (tau / η) ^ 2 := by
      have hnn : 0 ≤ tau * Real.log n * Real.log (tau / η) :=
        mul_nonneg (mul_nonneg htau (by linarith)) (by linarith)
      calc tau * Real.log n * Real.log (tau / η)
          = (tau * Real.log n * Real.log (tau / η)) * 1 := (mul_one _).symm
        _ ≤ (tau * Real.log n * Real.log (tau / η)) * Real.log (tau / η) :=
            mul_le_mul_of_nonneg_left hlog_ge1 hnn
        _ = tau * Real.log n * Real.log (tau / η) ^ 2 := by ring
    exact le_trans h1 h2
  unfold oracleSimTimeCost
  linarith

/-- **QRAM / efficient-oracle global cost domination** (Eq. `\label{DDFewerqsds}`,
`main.tex:498-504`): if a single oracle query costs `#_A ≤ C_A * log n` (as in QRAM or efficient
Hamiltonian computation), then `#_U ≤ (C_A + 1) * #_{2-q}`. -/
theorem globalSimCost_le_of_queryCost_le {n tau η queryUnitCost C_A : ℝ}
    (htau : 0 ≤ tau) (hratio : Real.exp (Real.exp 1) ≤ tau / η)
    (hA_cost : queryUnitCost ≤ C_A * Real.log n) (hlogn : 0 ≤ Real.log n) (hCA : 0 ≤ C_A) :
    globalSimCost n tau η queryUnitCost ≤ (C_A + 1) * berryTwoQubitCost n tau η := by
  obtain ⟨hlog, hloglog⟩ := one_le_log_log_of_ge hratio
  have hlog_ge1 : 1 ≤ Real.log (tau / η) := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith
  have hq_nn : 0 ≤ berryQueryCost tau η :=
    div_nonneg (mul_nonneg htau (by linarith)) (by linarith)
  have hterm : berryQueryCost tau η * queryUnitCost ≤ C_A * berryTwoQubitCost n tau η := by
    calc berryQueryCost tau η * queryUnitCost
        ≤ berryQueryCost tau η * (C_A * Real.log n) :=
          mul_le_mul_of_nonneg_left hA_cost hq_nn
      _ = C_A * (tau * Real.log n * Real.log (tau / η) / Real.log (Real.log (tau / η))) := by
          unfold berryQueryCost
          ring
      _ ≤ C_A * berryTwoQubitCost n tau η := by
          refine mul_le_mul_of_nonneg_left ?_ hCA
          unfold berryTwoQubitCost
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          have hnn : 0 ≤ tau * Real.log n * Real.log (tau / η) :=
            mul_nonneg (mul_nonneg htau hlogn) (by linarith)
          calc tau * Real.log n * Real.log (tau / η)
              = (tau * Real.log n * Real.log (tau / η)) * 1 := (mul_one _).symm
            _ ≤ (tau * Real.log n * Real.log (tau / η)) * Real.log (tau / η) :=
                mul_le_mul_of_nonneg_left hlog_ge1 hnn
            _ = tau * Real.log n * Real.log (tau / η) ^ 2 := by ring
  unfold globalSimCost
  linarith

/-- Rescaled Berry two-qubit cost simplification (`main.tex:116-118, 493-496`):
under `‖A‖ₘ ≤ 1 / 2` (which holds for every rescaled matrix via
`HasRescaledSpectrum.maxEntryNorm_le_half`), `τ = 2π s^2 ‖A‖ₘ ≤ π s^2`, and dropping the
`log log(τ/η) ≥ 1` denominator yields
`#_{2-q} ≤ 4π s^2 log n * log^2(s^2 / η)`. -/
theorem berryTwoQubitCost_le_of_rescaled {n s maxEntry η : ℝ}
    (hn : 1 ≤ n) (hs : 0 < s) (hM_nn : 0 ≤ maxEntry) (hM_le : maxEntry ≤ 1 / 2) (hη : 0 < η)
    (hs_ratio : Real.exp (Real.exp 1) ≤ s ^ 2 / η)
    (htau_ratio : Real.exp (Real.exp 1) ≤ berryTau s maxEntry / η) :
    berryTwoQubitCost n (berryTau s maxEntry) η ≤
      4 * Real.pi * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2 := by
  obtain ⟨hlog_s, _⟩ := one_le_log_log_of_ge hs_ratio
  obtain ⟨hlog_tau, hloglog_tau⟩ := one_le_log_log_of_ge htau_ratio
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have htau_nn : 0 ≤ berryTau s maxEntry := by
    unfold berryTau
    positivity
  have htau_pos : 0 < berryTau s maxEntry := by
    have hgt : 0 < berryTau s maxEntry / η := lt_of_lt_of_le (Real.exp_pos _) htau_ratio
    exact (div_pos_iff_of_pos_right hη).mp hgt
  have htau_le : berryTau s maxEntry ≤ Real.pi * s ^ 2 := by
    unfold berryTau
    calc 2 * Real.pi * s ^ 2 * maxEntry
        ≤ 2 * Real.pi * s ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = Real.pi * s ^ 2 := by ring
  have hlog_pi_le : Real.log Real.pi ≤ Real.exp 1 := by
    have hpi_lt : Real.pi < Real.exp (Real.exp 1) := by
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq : (2 : ℝ) ^ 2 < Real.exp 1 ^ 2 := pow_lt_pow_left₀ he2 (by norm_num) two_ne_zero
        have hexp2 : Real.exp 1 ^ 2 = Real.exp 2 := by
          rw [sq, ← Real.exp_add]
          norm_num
        linarith
      have hexp_mono : Real.exp 2 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr he2.le
      linarith
    have hlt := Real.log_lt_log Real.pi_pos hpi_lt
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hlog_tau_le : Real.log (berryTau s maxEntry / η) ≤ 2 * Real.log (s ^ 2 / η) := by
    have h1 : berryTau s maxEntry / η ≤ Real.pi * (s ^ 2 / η) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right htau_le hη.le
    have h2 := Real.log_le_log (div_pos htau_pos hη) h1
    rw [Real.log_mul Real.pi_ne_zero (div_pos (pow_pos hs 2) hη).ne'] at h2
    linarith
  have hsq_le : Real.log (berryTau s maxEntry / η) ^ 2 ≤ 4 * Real.log (s ^ 2 / η) ^ 2 := by
    have h1 := pow_le_pow_left₀ (le_trans (Real.exp_pos 1).le hlog_tau) hlog_tau_le 2
    linarith [show (2 * Real.log (s ^ 2 / η)) ^ 2 = 4 * Real.log (s ^ 2 / η) ^ 2 by ring]
  unfold berryTwoQubitCost
  calc berryTau s maxEntry * Real.log n * Real.log (berryTau s maxEntry / η) ^ 2 /
          Real.log (Real.log (berryTau s maxEntry / η))
      ≤ berryTau s maxEntry * Real.log n * Real.log (berryTau s maxEntry / η) ^ 2 / 1 :=
        div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg htau_nn hlogn) (sq_nonneg _)) zero_lt_one hloglog_tau
    _ = berryTau s maxEntry * Real.log n * Real.log (berryTau s maxEntry / η) ^ 2 := div_one _
    _ ≤ (Real.pi * s ^ 2) * Real.log n * (4 * Real.log (s ^ 2 / η) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right htau_le hlogn) hsq_le (sq_nonneg _)
          (mul_nonneg (by positivity) hlogn)
    _ = 4 * Real.pi * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2 := by ring

/-- Elementary QFT domination inequality: `m * log m ≤ 2 ^ m` for every `m : ℕ`
(`main.tex:490-497`). -/
theorem nat_mul_log_le_two_pow (m : ℕ) :
    (m : ℝ) * Real.log (m : ℝ) ≤ (2 : ℝ) ^ m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
    have hnat_sq_le (k : ℕ) (hk : 4 ≤ k) : k * (k - 1) ≤ 2 ^ k := by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hstep : (k + 1) * k ≤ 2 * (k * (k - 1)) := by
          have hk4 : 4 ≤ k := hk
          have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
          nlinarith
        calc (k + 1) * (k + 1 - 1) = (k + 1) * k := by simp
          _ ≤ 2 * (k * (k - 1)) := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    rcases lt_or_ge m 4 with hlt | hge
    · interval_cases m
      · contradiction
      · simp
      · have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        norm_num
        linarith
      · have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
          linarith
        norm_num
        linarith
    · have hreal : ((m * (m - 1) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hnat_sq_le m hge)
      have hcast : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hpow : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
      rw [hcast, hpow] at hreal
      calc (m : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg m)
        _ ≤ (2 : ℝ) ^ m := hreal

/-- Total oracle-model log-determinant complexity bound (Eqs. `\label{TIMEnew}`,
`main.tex:490-509`):
`T^{[ora]}_LgD ≤ 9π * N * 2^m * s^2 * log n * log^2(s^2 / η)`. -/
theorem logDetTotalCost_le_of_rescaled {N m : ℕ} {n s maxEntry η : ℝ}
    (hn : Real.exp 1 ≤ n) (hs : 1 ≤ s) (hM_nn : 0 ≤ maxEntry) (hM_le : maxEntry ≤ 1 / 2)
    (hη : 0 < η) (hs_ratio : Real.exp (Real.exp 1) ≤ s ^ 2 / η)
    (htau_ratio : Real.exp (Real.exp 1) ≤ berryTau s maxEntry / η) :
    logDetTotalCost N m (oracleSimTimeCost n (berryTau s maxEntry) η) ((m : ℝ) * Real.log m) ≤
      9 * Real.pi * (N : ℝ) * (2 ^ m : ℝ) * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2 := by
  have hs_pos : 0 < s := by linarith
  have htau_nn : 0 ≤ berryTau s maxEntry := by unfold berryTau; positivity
  have hn1 : 1 ≤ n := le_trans (by linarith [Real.exp_one_gt_d9]) hn
  have hU1 := oracleSimTimeCost_le hn htau_nn htau_ratio
  have hU2 := berryTwoQubitCost_le_of_rescaled hn1 hs_pos hM_nn hM_le hη hs_ratio htau_ratio
  have hU : oracleSimTimeCost n (berryTau s maxEntry) η ≤
      8 * Real.pi * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2 := by linarith
  have hlogn : 1 ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos 1) hn
    rwa [Real.log_exp] at this
  obtain ⟨hlog_s, _⟩ := one_le_log_log_of_ge hs_ratio
  have hlog_s_ge1 : 1 ≤ Real.log (s ^ 2 / η) := by
    linarith [Real.exp_one_gt_d9]
  have hdom : (1 : ℝ) ≤ Real.pi * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h2 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ Real.log (s ^ 2 / η) ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ Real.pi * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2 := by gcongr
  have hqft : (m : ℝ) * Real.log (m : ℝ) ≤
      (2 ^ m : ℝ) * (Real.pi * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2) := by
    calc (m : ℝ) * Real.log (m : ℝ) ≤ (2 ^ m : ℝ) := nat_mul_log_le_two_pow m
      _ = (2 ^ m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (2 ^ m : ℝ) * (Real.pi * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
  unfold logDetTotalCost qpeStepCost
  have hstep :
      (2 ^ m : ℝ) * oracleSimTimeCost n (berryTau s maxEntry) η + (m : ℝ) * Real.log m ≤
        9 * Real.pi * (2 ^ m : ℝ) * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2 := by
    have h1 : (2 ^ m : ℝ) * oracleSimTimeCost n (berryTau s maxEntry) η ≤
        (2 ^ m : ℝ) * (8 * Real.pi * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2) :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    linarith
  calc (N : ℝ) * ((2 ^ m : ℝ) * oracleSimTimeCost n (berryTau s maxEntry) η +
          (m : ℝ) * Real.log m)
      ≤ (N : ℝ) * (9 * Real.pi * (2 ^ m : ℝ) * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg N)
    _ = 9 * Real.pi * (N : ℝ) * (2 ^ m : ℝ) * s ^ 2 * Real.log n * Real.log (s ^ 2 / η) ^ 2 := by
        ring

/-- Exact real-parameter product identity (`main.tex:700-705`):
`(2 Δ / (|μ| ε))^2 * (2κ (2 / (|μ| ε) + 1)) = (16 κ Δ^2 / (|μ|^3 ε^3)) * (1 + |μ| ε / 2)`. -/
theorem real_N_mc_mul_N_qpe_eq {κ Δ μ_abs ε : ℝ} (hμ : μ_abs ≠ 0) (hε : ε ≠ 0) :
    (2 * Δ / (μ_abs * ε)) ^ 2 * (2 * κ * (2 / (μ_abs * ε) + 1)) =
      16 * κ * Δ ^ 2 / (μ_abs ^ 3 * ε ^ 3) * (1 + μ_abs * ε / 2) := by
  field_simp [hμ, hε]
  ring

/-- **Main End-to-End Accuracy and Complexity Theorem** (Eqs. `\eqref{sec}`, `\eqref{sec1}`,
`\eqref{COMPNnew2323}`, `main.tex:73-75, 190-207, 692-718`):
for any rescaled positive definite matrix `A` with `HasRescaledSpectrum hA κ`, sparsity `s ≥ 1`,
and target relative accuracy `ε > 0` in the non-degenerate sampling regime
`(|μ| ε) ≤ 2` and `(|μ| ε) ≤ 2 Δ`, there exist integer parameters `N ≥ 1` and `m : ℕ` such that:
1. every `2^{-m}`-accurate QPE channel guarantees relative RMSE `Δα_err / |α| ≤ ε` and Chebyshev
   tail `P(|α̃_est - α| ≥ γ |α|) ≤ ε^2 / γ^2`;
2. `N * 2^m ≤ 128 * κ * Δ^2 / (|μ|^3 * ε^3)` (Eq. `\eqref{sec1}` / `\eqref{COMPNnew2323}`);
3. `N * 2^m ≤ (32 / (log 2)^3) * (κ * (log κ)^2 / ε^3)` (Eq. `\eqref{sec}` factor);
4. when `n ≥ e` and `s^2 / ε, τ / ε ≥ e^e`, the total oracle complexity satisfies
   `#_{LgD} ≤ (288π / (log 2)^3) * (κ (log κ)^2 s^2 / ε^3) * log n * log^2(s^2 / ε)`
   (Eq. `\eqref{sec}`, `main.tex:73-75`). -/
theorem exists_params_relError_and_cost_le {ι 𝕜 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ ε : ℝ}
    (hspec : HasRescaledSpectrum hA κ) (hε : 0 < ε)
    (hμε_le : |logSpecMean hA| * ε ≤ 2)
    (hΔ_ge : |logSpecMean hA| * ε ≤ 2 * logSpecStdDev hA) :
    ∃ (N m : ℕ), N ≠ 0 ∧
      (2 * logSpecStdDev hA / (|logSpecMean hA| * ε)) ^ 2 ≤ (N : ℝ) ∧
      2 * κ * (2 / (|logSpecMean hA| * ε) + 1) ≤ (2 ^ m : ℝ) ∧
      (∀ (K : ι → PMF (ZMod (2 ^ m))) (est : ι → ZMod (2 ^ m) → ℝ),
        (∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ (2 ^ m : ℝ)⁻¹) →
        pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) / |logDet hA| ≤ ε ∧
        ∀ {γ : ℝ}, 0 < γ →
          pmfProb (noisyStringPMF K N)
              (fun ω ↦ γ * |logDet hA| ≤ |noisyLogDetEst est N ω - logDet hA|) ≤
            ε ^ 2 / γ ^ 2) ∧
      (N : ℝ) * (2 ^ m : ℝ) ≤
        128 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) ∧
      (N : ℝ) * (2 ^ m : ℝ) ≤
        32 / Real.log 2 ^ 3 * (κ * Real.log κ ^ 2 / ε ^ 3) ∧
      (∀ {s : ℝ}, 1 ≤ s → Real.exp 1 ≤ (Fintype.card ι : ℝ) →
        Real.exp (Real.exp 1) ≤ s ^ 2 / ε →
        Real.exp (Real.exp 1) ≤ berryTau s (maxEntryNorm A) / ε →
        logDetTotalCost N m
            (oracleSimTimeCost (Fintype.card ι : ℝ) (berryTau s (maxEntryNorm A)) ε)
            ((m : ℝ) * Real.log m) ≤
          (288 * Real.pi / Real.log 2 ^ 3) *
            (κ * Real.log κ ^ 2 * s ^ 2 / ε ^ 3) *
            Real.log (Fintype.card ι : ℝ) * Real.log (s ^ 2 / ε) ^ 2) := by
  have hκ_pos : 0 < κ := by linarith [hspec.one_le_kappa]
  have hμ_pos : 0 < |logSpecMean hA| := abs_logSpecMean_pos hspec
  have hμε_pos : 0 < |logSpecMean hA| * ε := mul_pos hμ_pos hε
  let rN : ℝ := (2 * logSpecStdDev hA / (|logSpecMean hA| * ε)) ^ 2
  let rM : ℝ := 2 * κ * (2 / (|logSpecMean hA| * ε) + 1)
  have hrN_ge1 : 1 ≤ rN := by
    have h1 : 1 ≤ 2 * logSpecStdDev hA / (|logSpecMean hA| * ε) :=
      (one_le_div hμε_pos).mpr hΔ_ge
    have hsq := pow_le_pow_left₀ zero_le_one h1 2
    simpa [rN] using hsq
  have hrM_ge2 : 2 ≤ rM := by
    have hpos : 0 < 2 / (|logSpecMean hA| * ε) := by positivity
    dsimp only [rM]
    nlinarith [hspec.one_le_kappa]
  let N : ℕ := Nat.ceil rN
  have hN_ge : rN ≤ (N : ℝ) := Nat.le_ceil rN
  have hN_ne : N ≠ 0 := by
    intro h0
    have : (N : ℝ) = 0 := by simp [h0]
    linarith
  have hN_le : (N : ℝ) ≤ 2 * rN := by
    have hlt : (N : ℝ) < rN + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  -- Choose the smallest `m : ℕ` with `rM ≤ 2 ^ m`.
  have hex_m : ∃ m : ℕ, rM ≤ (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt rM
    refine ⟨m, le_trans hm.le ?_⟩
    have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hle
  classical
  let m : ℕ := Nat.find hex_m
  have hm_ge : rM ≤ (2 : ℝ) ^ m := Nat.find_spec hex_m
  have hm_le : (2 : ℝ) ^ m ≤ 2 * rM := by
    by_cases hm0 : m = 0
    · rw [hm0, pow_zero]
      linarith
    · have hpred_lt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one
      have hnot : ¬ rM ≤ (2 : ℝ) ^ (m - 1) := Nat.find_min hex_m hpred_lt
      push Not at hnot
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)).symm
        conv_lhs => rw [hm_eq, pow_succ, mul_comm]
      linarith
  have hprod_spec :
      (N : ℝ) * (2 ^ m : ℝ) ≤ 128 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) := by
    have hmul : (N : ℝ) * (2 ^ m : ℝ) ≤ 4 * (rN * rM) := by
      have h := mul_le_mul hN_le hm_le (by positivity) (by positivity)
      linarith
    have hid := real_N_mc_mul_N_qpe_eq (κ := κ) (Δ := logSpecStdDev hA)
      hμ_pos.ne' hε.ne'
    have h1 : rN * rM = 16 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) *
        (1 + |logSpecMean hA| * ε / 2) := by
      dsimp only [rN, rM]
      rw [hid, sq_logSpecStdDev]
    have hfactor : 1 + |logSpecMean hA| * ε / 2 ≤ 2 := by linarith
    have hnn : 0 ≤ 16 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ_pos.le) (logSpecVar_nonneg hA))
        (mul_nonneg (pow_nonneg hμ_pos.le 3) (pow_nonneg hε.le 3))
    have h2 : rN * rM ≤ 32 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) := by
      calc rN * rM
          = 16 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) *
              (1 + |logSpecMean hA| * ε / 2) := h1
        _ ≤ 16 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) * 2 :=
            mul_le_mul_of_nonneg_left hfactor hnn
        _ = 32 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) := by ring
    calc (N : ℝ) * (2 ^ m : ℝ) ≤ 4 * (rN * rM) := hmul
      _ ≤ 4 * (32 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 128 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) := by ring
  have hprod_kappa :
      (N : ℝ) * (2 ^ m : ℝ) ≤ 32 / Real.log 2 ^ 3 * (κ * Real.log κ ^ 2 / ε ^ 3) := by
    have hratio := logSpecVar_div_abs_logSpecMean_cube_le hspec
    have hrew : 128 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) =
        (128 * κ / ε ^ 3) * (logSpecVar hA / |logSpecMean hA| ^ 3) := by ring
    calc (N : ℝ) * (2 ^ m : ℝ)
        ≤ 128 * κ * logSpecVar hA / (|logSpecMean hA| ^ 3 * ε ^ 3) := hprod_spec
      _ = (128 * κ / ε ^ 3) * (logSpecVar hA / |logSpecMean hA| ^ 3) := hrew
      _ ≤ (128 * κ / ε ^ 3) * (Real.log κ ^ 2 / (4 * Real.log 2 ^ 3)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 32 / Real.log 2 ^ 3 * (κ * Real.log κ ^ 2 / ε ^ 3) := by ring
  have hacc :
      ∀ (K : ι → PMF (ZMod (2 ^ m))) (est : ι → ZMod (2 ^ m) → ℝ),
        (∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ (2 ^ m : ℝ)⁻¹) →
        pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) / |logDet hA| ≤ ε ∧
        ∀ {γ : ℝ}, 0 < γ →
          pmfProb (noisyStringPMF K N)
              (fun ω ↦ γ * |logDet hA| ≤ |noisyLogDetEst est N ω - logDet hA|) ≤
            ε ^ 2 / γ ^ 2 := fun K est hpert ↦
    ⟨relError_logDet_le_eps hspec hε K est hN_ne hN_ge hm_ge hpert,
      fun hγ ↦ chebyshev_relError_logDet_le_eps hspec hε hγ K est hN_ne hN_ge hm_ge hpert⟩
  refine ⟨N, m, hN_ne, hN_ge, hm_ge, hacc, hprod_spec, hprod_kappa, ?_⟩
  intro s hs hn hs_ratio htau_ratio
  have htot := logDetTotalCost_le_of_rescaled (N := N) (m := m) hn hs
    (maxEntryNorm_nonneg A) hspec.maxEntryNorm_le_half hε hs_ratio htau_ratio
  have hlogn : 0 ≤ Real.log (Fintype.card ι : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 1) hn
    rw [Real.log_exp] at this
    linarith
  calc logDetTotalCost N m
          (oracleSimTimeCost (Fintype.card ι : ℝ) (berryTau s (maxEntryNorm A)) ε)
          ((m : ℝ) * Real.log m)
      ≤ 9 * Real.pi * ((N : ℝ) * (2 ^ m : ℝ)) * s ^ 2 * Real.log (Fintype.card ι : ℝ) *
          Real.log (s ^ 2 / ε) ^ 2 := by linarith
    _ ≤ 9 * Real.pi * (32 / Real.log 2 ^ 3 * (κ * Real.log κ ^ 2 / ε ^ 3)) *
          s ^ 2 * Real.log (Fintype.card ι : ℝ) * Real.log (s ^ 2 / ε) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ hlogn
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
        exact mul_le_mul_of_nonneg_left hprod_kappa (by positivity)
    _ = (288 * Real.pi / Real.log 2 ^ 3) * (κ * Real.log κ ^ 2 * s ^ 2 / ε ^ 3) *
          Real.log (Fintype.card ι : ℝ) * Real.log (s ^ 2 / ε) ^ 2 := by ring

/-- **Appendix D doubling-restart overhead bound** (`main.tex:730-735`):
incrementing the phase-register qubit count `m₀, m₀ + 1, …, m₀ + k` (doubling `2^m` at each
restart) incurs cumulative QPE cost strictly less than `2×` the final round's cost `2^(m₀ + k)`. -/
theorem doubling_schedule_overhead_lt (m₀ k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (2 : ℝ) ^ (m₀ + r) < 2 * (2 : ℝ) ^ (m₀ + k) := by
  have hsum : ∑ r ∈ Finset.range (k + 1), (2 : ℝ) ^ (m₀ + r) =
      (2 : ℝ) ^ m₀ * ((2 : ℝ) ^ (k + 1) - 1) := by
    have hfac : ∑ r ∈ Finset.range (k + 1), (2 : ℝ) ^ (m₀ + r) =
        (2 : ℝ) ^ m₀ * ∑ r ∈ Finset.range (k + 1), (2 : ℝ) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [pow_add]
    rw [hfac, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  rw [hsum, show (2 : ℝ) ^ (m₀ + k) = (2 : ℝ) ^ m₀ * (2 : ℝ) ^ k by rw [pow_add],
    show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ, mul_comm]]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
  nlinarith

end ResourceAccounting

section GeneralSpectralSumsAndApplications

variable {ι κ_out 𝕜 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [RCLike 𝕜]

/-- Middle-to-right inequality of Eq. `\label{ddd}` (`main.tex:242-244`):
`(1 / (2^m n)) ∑_j |f'(λ_j)| ≤ |f'|_{max} / 2^m`. -/
theorem avg_abs_deriv_le_max {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (m : ℕ)
    {L : ℝ} (hL : ∀ j : ι, |deriv f (hA.eigenvalues j)| ≤ L) :
    (∑ j : ι, |deriv f (hA.eigenvalues j)|) / ((2 ^ m : ℝ) * (Fintype.card ι : ℝ)) ≤
      L / (2 ^ m : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_div_iff₀ (mul_pos hM_pos hcard_pos) hM_pos]
  calc (∑ j : ι, |deriv f (hA.eigenvalues j)|) * (2 ^ m : ℝ)
      ≤ (∑ _j : ι, L) * (2 ^ m : ℝ) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hL j) hM_pos.le
    _ = L * ((2 ^ m : ℝ) * (Fintype.card ι : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **General Differentiable Spectral-Sum Error Bound** (Eq. `\label{ddd}`, `main.tex:238-250`):
if `f` is differentiable on `[a, b]` with `|f'(x)| ≤ L`, all eigenvalues and noisy estimates lie
in `[a, b]` with `|λ_j^(k) - λ_j| ≤ δ`, and `F = ∑_j f(λ_j) ≠ 0`, then
`ΔF_err / |F| ≤ (L δ + Δ_f / √N) / |μ_f|`. -/
theorem relError_spectralSum_le_of_deriv_le [Fintype κ_out] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) {a b L δ : ℝ} (hL_nn : 0 ≤ L) (hδ_nn : 0 ≤ δ)
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ L)
    (heig_mem : ∀ j : ι, hA.eigenvalues j ∈ Set.Icc a b)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (hest_mem : ∀ j : ι, ∀ k ∈ (K j).support, est j k ∈ Set.Icc a b)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ δ)
    (hF_ne : spectralSum hA f ≠ 0) :
    pmfRmse (noisyStringPMF K N) (noisySpectralEst f est N) (spectralSum hA f) /
        |spectralSum hA f| ≤
      (L * δ + spectralStdDev hA f / Real.sqrt (N : ℝ)) / |spectralMean hA f| := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hF_abs : |spectralSum hA f| = (Fintype.card ι : ℝ) * |spectralMean hA f| := by
    rw [spectralSum_eq_card_mul_spectralMean, abs_mul, abs_of_nonneg hcard_pos.le]
  have hμ_pos : 0 < |spectralMean hA f| := by
    have hpos : 0 < |spectralSum hA f| := abs_pos.mpr hF_ne
    rw [hF_abs] at hpos
    exact (mul_pos_iff_of_pos_left hcard_pos).mp hpos
  have htot :
      pmfRmse (noisyStringPMF K N) (noisySpectralEst f est N) (spectralSum hA f) ≤
        (Fintype.card ι : ℝ) * (L * δ + spectralStdDev hA f / Real.sqrt (N : ℝ)) := by
    refine totalRmse_spectral_le_of_pointwise hA K f est hN (mul_nonneg hL_nn hδ_nn)
      fun j k hk ↦ ?_
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.Icc a b)
      (C := L) hdiff (fun x hx ↦ by simpa [Real.norm_eq_abs] using hderiv x hx)
      (convex_Icc a b) (heig_mem j) (hest_mem j k hk)
    simp only [Real.norm_eq_abs] at hmvt
    exact le_trans hmvt (mul_le_mul_of_nonneg_left (hpert j k hk) hL_nn)
  rw [hF_abs]
  calc pmfRmse (noisyStringPMF K N) (noisySpectralEst f est N) (spectralSum hA f) /
          ((Fintype.card ι : ℝ) * |spectralMean hA f|)
      ≤ ((Fintype.card ι : ℝ) * (L * δ + spectralStdDev hA f / Real.sqrt (N : ℝ))) /
          ((Fintype.card ι : ℝ) * |spectralMean hA f|) :=
        div_le_div_of_nonneg_right htot (mul_nonneg hcard_pos.le hμ_pos.le)
    _ = (L * δ + spectralStdDev hA f / Real.sqrt (N : ℝ)) / |spectralMean hA f| :=
        mul_div_mul_left _ _ hcard_pos.ne'

/-- Corollary for nonnegative observables with positive spectral sum `F > 0`
(matching `1 / μ_f` without absolute value in Eq. `\label{ddd}`, `main.tex:225, 243-245`). -/
theorem relError_spectralSum_le_of_nonneg [Fintype κ_out] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) {a b L δ : ℝ} (hL_nn : 0 ≤ L) (hδ_nn : 0 ≤ δ)
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ L)
    (heig_mem : ∀ j : ι, hA.eigenvalues j ∈ Set.Icc a b)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (hest_mem : ∀ j : ι, ∀ k ∈ (K j).support, est j k ∈ Set.Icc a b)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ δ)
    (hF_pos : 0 < spectralSum hA f) :
    pmfRmse (noisyStringPMF K N) (noisySpectralEst f est N) (spectralSum hA f) /
        |spectralSum hA f| ≤
      (L * δ + spectralStdDev hA f / Real.sqrt (N : ℝ)) / spectralMean hA f := by
  have hμ_pos : 0 < spectralMean hA f := by
    rw [spectralMean_eq_spectralSum_div]
    exact div_pos hF_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have h := relError_spectralSum_le_of_deriv_le hA f hL_nn hδ_nn hdiff hderiv heig_mem K est hN
    hest_mem hpert hF_pos.ne'
  rwa [abs_of_pos hμ_pos] at h

/-- **Application 1: Thermal partition function** `Z(β) := ∑_j exp(-β E_j)` of a Hermitian
Hamiltonian `H` at inverse temperature `β` (`main.tex:39-40, 226-230`). -/
noncomputable def partitionFunction {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  spectralSum hH fun E ↦ Real.exp (-β * E)

/-- Positivity of the thermal partition function `Z(β) > 0`. -/
theorem partitionFunction_pos {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) (β : ℝ) :
    0 < partitionFunction hH β := by
  unfold partitionFunction
  rw [spectralSum_eq_sum]
  exact Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty

omit [Nonempty ι] [RCLike 𝕜] in
/-- Exact matrix-exponential trace identity `Z(β) = Re(Tr(exp(-β H)))`
(`main.tex:39-40, 226-230`). -/
theorem partitionFunction_eq_re_trace_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    partitionFunction hH β = (NormedSpace.exp (((-β : ℝ) : ℂ) • H)).trace.re := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hUU, hU'U⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := by
    have h1 : U⁻¹ * (U * Uᴴ) = U⁻¹ * 1 := congrArg (U⁻¹ * ·) hUU
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul U (Matrix.isUnit_iff_isUnit_det U |>.mp hU_unit),
      Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  have hst : H = U * Matrix.diagonal (fun j : ι ↦ (hH.eigenvalues j : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hsmul : (((-β : ℝ) : ℂ)) • H =
      U * Matrix.diagonal (fun j : ι ↦ (((-β * hH.eigenvalues j : ℝ) : ℂ))) * U⁻¹ := by
    conv_lhs => rw [hst]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv, Pi.exp_def]
  have hdiag_eq :
      Matrix.diagonal (fun j : ι ↦ NormedSpace.exp (((-β * hH.eigenvalues j : ℝ) : ℂ))) =
        Matrix.diagonal (fun j : ι ↦ (Real.exp (-β * hH.eigenvalues j) : ℂ)) := by
    congr 1
    ext j
    rw [← congrFun Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [hdiag_eq, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  unfold partitionFunction
  rw [spectralSum_eq_sum]

/-- Relative error bound for quantum spectral sampling of the partition function `Z(β)` (`β ≥ 0`)
with energy lower bound `E_min` (`main.tex:39-40, 226-230, 241-250`). -/
theorem relError_partitionFunction_le [Fintype κ_out] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    {β Emin Emax δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (heig_mem : ∀ j : ι, hH.eigenvalues j ∈ Set.Icc Emin Emax)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hH.eigenvalues j| ≤ δ) :
    pmfRmse (noisyStringPMF K N) (noisySpectralEst (fun E ↦ Real.exp (-β * E)) est N)
        (partitionFunction hH β) / |partitionFunction hH β| ≤
      (β * Real.exp (-β * (Emin - δ)) * δ +
          spectralStdDev hH (fun E ↦ Real.exp (-β * E)) / Real.sqrt (N : ℝ)) /
        spectralMean hH (fun E ↦ Real.exp (-β * E)) := by
  have hest_mem : ∀ j : ι, ∀ k ∈ (K j).support, est j k ∈ Set.Icc (Emin - δ) (Emax + δ) := by
    intro j k hk
    have h1 := abs_le.mp (hpert j k hk)
    exact ⟨by linarith [(heig_mem j).1], by linarith [(heig_mem j).2]⟩
  have heig_mem' : ∀ j : ι, hH.eigenvalues j ∈ Set.Icc (Emin - δ) (Emax + δ) := fun j ↦
    ⟨by linarith [(heig_mem j).1], by linarith [(heig_mem j).2]⟩
  have hderiv_eq (x : ℝ) :
      HasDerivAt (fun E ↦ Real.exp (-β * E)) (-β * Real.exp (-β * x)) x := by
    have hlin : HasDerivAt (fun E ↦ -β * E) (-β) x := by
      simpa using (hasDerivAt_id x).const_mul (-β)
    simpa [mul_comm] using hlin.exp
  have hdiff : ∀ x ∈ Set.Icc (Emin - δ) (Emax + δ),
      DifferentiableAt ℝ (fun E ↦ Real.exp (-β * E)) x :=
    fun x _ ↦ (hderiv_eq x).differentiableAt
  have hderiv : ∀ x ∈ Set.Icc (Emin - δ) (Emax + δ),
      |deriv (fun E ↦ Real.exp (-β * E)) x| ≤ β * Real.exp (-β * (Emin - δ)) := by
    intro x hx
    rw [(hderiv_eq x).deriv, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ
    nlinarith [hx.1]
  exact relError_spectralSum_le_of_nonneg hH (fun E ↦ Real.exp (-β * E))
    (mul_nonneg hβ (Real.exp_pos _).le) hδ hdiff hderiv heig_mem' K est hN hest_mem hpert
    (partitionFunction_pos hH β)

/-- **Application 2: Natural-logarithm von Neumann entropy** `S(ρ) := -∑_j p_j log p_j` of a
Hermitian matrix `ρ` (`main.tex:41-43, 231-236`). -/
noncomputable def vonNeumannEntropyNat {ρ : Matrix ι ι 𝕜} (hρ : ρ.IsHermitian) : ℝ :=
  spectralSum hρ Real.negMulLog

omit [Nonempty ι] [RCLike 𝕜] in
/-- Exact bridge to `Cslib.Quantum.vonNeumannEntropy` (which uses base-2 logarithms):
`vonNeumannEntropyNat hρ = log 2 * Cslib.Quantum.vonNeumannEntropy ρ` (`main.tex:42, 235`). -/
theorem vonNeumannEntropyNat_eq_log_two_mul_cslib {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropyNat hρ = Real.log 2 * Cslib.Quantum.vonNeumannEntropy ρ := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold vonNeumannEntropyNat
  rw [spectralSum_eq_sum, vonNeumannEntropy_eq_sum_eigenvalues hρ]
  field_simp [hlog2]

omit [Nonempty ι] [RCLike 𝕜] in
/-- Nonnegativity of `vonNeumannEntropyNat` for any quantum density matrix `ρ`. -/
theorem vonNeumannEntropyNat_nonneg {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vonNeumannEntropyNat hρ.posSemidef.isHermitian := by
  rw [vonNeumannEntropyNat_eq_log_two_mul_cslib]
  exact mul_nonneg (Real.log_pos (by norm_num)).le (vonNeumannEntropy_nonneg hρ)

omit [RCLike 𝕜] in
/-- Relative error bound for quantum spectral sampling of the von Neumann entropy `S(ρ)` of a
strictly positive density matrix (`p_min ≤ p_j ≤ 1`, `δ < p_min`, `S(ρ) > 0`)
(`main.tex:41-43, 231-236, 241-250`). -/
theorem relError_vonNeumannEntropyNat_le [Fintype κ_out] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) {pmin δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : δ < pmin)
    (heig_ge : ∀ j : ι, pmin ≤ hρ.posSemidef.isHermitian.eigenvalues j)
    (heig_le : ∀ j : ι, hρ.posSemidef.isHermitian.eigenvalues j ≤ 1)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support,
      |est j k - hρ.posSemidef.isHermitian.eigenvalues j| ≤ δ)
    (hS_pos : 0 < vonNeumannEntropyNat hρ.posSemidef.isHermitian) :
    pmfRmse (noisyStringPMF K N) (noisySpectralEst Real.negMulLog est N)
        (vonNeumannEntropyNat hρ.posSemidef.isHermitian) /
        |vonNeumannEntropyNat hρ.posSemidef.isHermitian| ≤
      ((max |Real.log (pmin - δ)| |Real.log (1 + δ)| + 1) * δ +
          spectralStdDev hρ.posSemidef.isHermitian Real.negMulLog / Real.sqrt (N : ℝ)) /
        spectralMean hρ.posSemidef.isHermitian Real.negMulLog := by
  have hsub_pos : 0 < pmin - δ := sub_pos.mpr hδ_lt
  have hL_nn : 0 ≤ max |Real.log (pmin - δ)| |Real.log (1 + δ)| + 1 := by
    have : 0 ≤ max |Real.log (pmin - δ)| |Real.log (1 + δ)| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    linarith
  have heig_mem : ∀ j : ι,
      hρ.posSemidef.isHermitian.eigenvalues j ∈ Set.Icc (pmin - δ) (1 + δ) := fun j ↦
    ⟨by linarith [heig_ge j], by linarith [heig_le j]⟩
  have hest_mem : ∀ j : ι, ∀ k ∈ (K j).support, est j k ∈ Set.Icc (pmin - δ) (1 + δ) := by
    intro j k hk
    have h1 := abs_le.mp (hpert j k hk)
    exact ⟨by linarith [heig_ge j], by linarith [heig_le j]⟩
  have hdiff : ∀ x ∈ Set.Icc (pmin - δ) (1 + δ), DifferentiableAt ℝ Real.negMulLog x :=
    fun x hx ↦ (Real.hasDerivAt_negMulLog (lt_of_lt_of_le hsub_pos hx.1).ne').differentiableAt
  have hderiv : ∀ x ∈ Set.Icc (pmin - δ) (1 + δ),
      |deriv Real.negMulLog x| ≤ max |Real.log (pmin - δ)| |Real.log (1 + δ)| + 1 := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hsub_pos hx.1
    rw [(Real.hasDerivAt_negMulLog hx_pos.ne').deriv]
    have hlog_lo : Real.log (pmin - δ) ≤ Real.log x := Real.log_le_log hsub_pos hx.1
    have hlog_hi : Real.log x ≤ Real.log (1 + δ) := Real.log_le_log hx_pos hx.2
    have hlog_abs : |Real.log x| ≤ max |Real.log (pmin - δ)| |Real.log (1 + δ)| := by
      rw [abs_le]
      constructor
      · have : -|Real.log (pmin - δ)| ≤ Real.log (pmin - δ) := neg_abs_le _
        have : -max |Real.log (pmin - δ)| |Real.log (1 + δ)| ≤ -|Real.log (pmin - δ)| :=
          neg_le_neg (le_max_left _ _)
        linarith
      · have : Real.log (1 + δ) ≤ |Real.log (1 + δ)| := le_abs_self _
        have : |Real.log (1 + δ)| ≤ max |Real.log (pmin - δ)| |Real.log (1 + δ)| := le_max_right _ _
        linarith
    have htri : |-Real.log x - 1| ≤ |Real.log x| + 1 := by
      calc |-Real.log x - 1| = |-(Real.log x + 1)| := by ring_nf
        _ = |Real.log x + 1| := abs_neg _
        _ ≤ |Real.log x| + |1| := abs_add_le _ _
        _ = |Real.log x| + 1 := by simp
    linarith
  exact relError_spectralSum_le_of_nonneg hρ.posSemidef.isHermitian Real.negMulLog hL_nn hδ_nn
    hdiff hderiv heig_mem K est hN hest_mem hpert hS_pos

end GeneralSpectralSumsAndApplications

section EndToEndWitnesses

/-- Concrete non-diagonal `2`-sparse rescaled positive definite Hermitian matrix
`A = [[3/8, 1/8], [1/8, 3/8]]` with eigenvalues `1 / 2` and `1 / 4`, condition number `κ = 2`,
`α = -3 log 2`, and `Δ = (log 2) / 2 > 0`. -/
noncomputable def nonDiagonalWitnessMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then ((3 / 8 : ℝ) : ℂ) else ((1 / 8 : ℝ) : ℂ)

/-- `nonDiagonalWitnessMatrix` is Hermitian. -/
theorem isHermitian_nonDiagonalWitnessMatrix : nonDiagonalWitnessMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nonDiagonalWitnessMatrix]

/-- **End-to-End QPE + Monte Carlo Witness**:
the non-diagonal `2`-sparse positive definite matrix `A = [[3/8, 1/8], [1/8, 3/8]]` satisfies:
- `IsSparse 2 A`, `HasRescaledSpectrum hA 2`, `conditionNumber hA = 2`, `maxEntryNorm A = 3 / 8`;
- `logDet hA = -3 * log 2`, `logSpecMean hA = -(3 / 2) * log 2`, `logSpecStdDev hA = log 2 / 2 > 0`;
- wiring the actual `2`-qubit QPE circuit `qpeCondPMF 2 (hA.eigenvalues j)` directly into
  `noisyStringPMF` recovers every eigenvalue with zero QPE error (`qpeProb = 1` on the exact
  dyadic bin) and achieves relative RMSE `≤ ε` for every `ε > 0` with
  `N ≥ (2 Δ / (|μ| ε))^2`. -/
theorem end_to_end_qpe_logDet_witness :
    let A := nonDiagonalWitnessMatrix
    let hA := isHermitian_nonDiagonalWitnessMatrix
    IsSparse 2 A ∧
    A.PosDef ∧
    HasRescaledSpectrum hA 2 ∧
    conditionNumber hA = 2 ∧
    logDet hA = -3 * Real.log 2 ∧
    logSpecStdDev hA = Real.log 2 / 2 ∧
    (∀ (ε : ℝ), 0 < ε → ∃ (N : ℕ), N ≠ 0 ∧
      pmfRmse (noisyStringPMF (fun j ↦ qpeCondPMF 2 (hA.eigenvalues j)) N)
          (noisyLogDetEst (fun _ k ↦ (k.val : ℝ) / (2 ^ 2 : ℝ)) N) (logDet hA) /
          |logDet hA| ≤ ε) := by
  dsimp only
  let A := nonDiagonalWitnessMatrix
  let hA := isHermitian_nonDiagonalWitnessMatrix
  have hsparse : IsSparse 2 A := by
    rw [isSparse_iff_card_filter]
    constructor <;> intro i <;>
      exact le_trans (Finset.card_filter_le _ _) (by simp)
  -- Identify the multiset of eigenvalues of `A` as `{1/2, 1/4}` via `charpoly`.
  have hchar : A.charpoly =
      (Polynomial.X - Polynomial.C ((1 / 2 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((1 / 4 : ℝ) : ℂ)) := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      RingHom.mapMatrix_apply, Matrix.map_apply, Fin.isValue]
    rw [Matrix.diagonal_apply_ne (fun _ ↦ Polynomial.X) (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne (fun _ ↦ Polynomial.X) (by decide : (1 : Fin 2) ≠ 0)]
    simp only [zero_sub, A, nonDiagonalWitnessMatrix, Matrix.of_apply, ↓reduceIte,
      Fin.isValue, zero_ne_one, one_ne_zero]
    have hc1 : Polynomial.C ((3 / 8 : ℝ) : ℂ) + Polynomial.C ((3 / 8 : ℝ) : ℂ) =
        Polynomial.C ((1 / 2 : ℝ) : ℂ) + Polynomial.C ((1 / 4 : ℝ) : ℂ) := by
      rw [← map_add, ← map_add]
      congr 1
      norm_num
    have hc2 : Polynomial.C ((3 / 8 : ℝ) : ℂ) * Polynomial.C ((3 / 8 : ℝ) : ℂ) -
        Polynomial.C ((1 / 8 : ℝ) : ℂ) * Polynomial.C ((1 / 8 : ℝ) : ℂ) =
        Polynomial.C ((1 / 2 : ℝ) : ℂ) * Polynomial.C ((1 / 4 : ℝ) : ℂ) := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_mul]
      congr 1
      norm_num
    linear_combination -(Polynomial.X * hc1) + hc2
  have hmult : Multiset.map hA.eigenvalues Finset.univ.val =
      (1 / 2 : ℝ) ::ₘ (1 / 4 : ℝ) ::ₘ 0 := by
    have hroots1 := hA.roots_charpoly_eq_eigenvalues
    rw [hchar] at hroots1
    have hroots2 :
        ((Polynomial.X - Polynomial.C ((1 / 2 : ℝ) : ℂ)) *
            (Polynomial.X - Polynomial.C ((1 / 4 : ℝ) : ℂ))).roots =
          ((1 / 2 : ℝ) : ℂ) ::ₘ ((1 / 4 : ℝ) : ℂ) ::ₘ 0 := by
      rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hcmap : Multiset.map (fun x : ℝ ↦ (x : ℂ)) (Multiset.map hA.eigenvalues Finset.univ.val) =
        Multiset.map (fun x : ℝ ↦ (x : ℂ)) ((1 / 2 : ℝ) ::ₘ (1 / 4 : ℝ) ::ₘ 0) := by
      rw [Multiset.map_map]
      simpa [Function.comp_def] using hroots1.symm.trans hroots2
    exact Multiset.map_injective Complex.ofReal_injective hcmap
  have hpair : (hA.eigenvalues 0 = 1 / 2 ∧ hA.eigenvalues 1 = 1 / 4) ∨
      (hA.eigenvalues 0 = 1 / 4 ∧ hA.eigenvalues 1 = 1 / 2) := by
    have hfin : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0 := by
      decide
    rw [hfin] at hmult
    simp only [Multiset.map_cons, Multiset.map_zero] at hmult
    have h0 : hA.eigenvalues 0 ∈ ((1 / 2 : ℝ) ::ₘ (1 / 4 : ℝ) ::ₘ 0) := by
      rw [← hmult]
      simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h0
    rcases h0 with h0 | h0
    · rw [h0] at hmult
      have h1 : (hA.eigenvalues 1 ::ₘ 0) = ((1 / 4 : ℝ) ::ₘ 0) :=
        (Multiset.cons_inj_right _).mp hmult
      exact Or.inl ⟨h0, Multiset.singleton_inj.mp h1⟩
    · rw [h0, Multiset.cons_swap (1 / 2 : ℝ) (1 / 4 : ℝ) 0] at hmult
      have h1 : (hA.eigenvalues 1 ::ₘ 0) = ((1 / 2 : ℝ) ::ₘ 0) :=
        (Multiset.cons_inj_right _).mp hmult
      exact Or.inr ⟨h0, Multiset.singleton_inj.mp h1⟩
  have hspec : HasRescaledSpectrum hA 2 := by
    refine ⟨by norm_num, fun j ↦ ?_⟩
    fin_cases j <;> rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1] <;> norm_num
  have hpos : A.PosDef := hspec.posDef
  have hcond : conditionNumber hA = 2 := by
    have hmax : maxEigenvalue hA = 1 / 2 := by
      apply le_antisymm
      · exact (maxEigenvalue_le_iff hA).mpr fun j ↦ (hspec.eigenvalues_mem_Icc j).2
      · rcases hpair with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact h0 ▸ eigenvalue_le_maxEigenvalue hA 0
        · exact h1 ▸ eigenvalue_le_maxEigenvalue hA 1
    have hmin : minEigenvalue hA = 1 / 4 := by
      apply le_antisymm
      · rcases hpair with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact h1 ▸ minEigenvalue_le_eigenvalue hA 1
        · exact h0 ▸ minEigenvalue_le_eigenvalue hA 0
      · exact (le_minEigenvalue_iff hA).mpr fun j ↦ by linarith [(hspec.eigenvalues_mem_Icc j).1]
    rw [conditionNumber_eq_div, hmax, hmin]
    norm_num
  have hlogDet : logDet hA = -3 * Real.log 2 := by
    rw [logDet_eq_spectralSum, spectralSum_eq_sum, Fin.sum_univ_two]
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      ring
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, hlog2, hlog4] <;> ring
  have hstd : logSpecStdDev hA = Real.log 2 / 2 := by
    have hmean : logSpecMean hA = -(3 / 2) * Real.log 2 := by
      rw [logSpecMean_eq_logDet_div, hlogDet, Fintype.card_fin]
      norm_num
      ring
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      ring
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hvar : logSpecVar hA = (Real.log 2 / 2) ^ 2 := by
      rw [logSpecVar_eq_spectralVariance, spectralVariance_eq_sum_div, Fin.sum_univ_two,
        ← logSpecMean_eq_spectralMean, hmean, Fintype.card_fin]
      rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, hlog2, hlog4] <;> norm_num <;> ring
    have hlog2_half_nn : 0 ≤ Real.log 2 / 2 := by
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    rw [logSpecStdDev_eq_sqrt, hvar, Real.sqrt_sq hlog2_half_nn]
  -- Exact QPE recovery on `2` qubits (`2^2 = 4`): `1/2 = 2/4` and `1/4 = 1/4`.
  have hqpe_exact : ∀ j : Fin 2, ∀ k ∈ (qpeCondPMF 2 (hA.eigenvalues j)).support,
      (k.val : ℝ) / (2 ^ 2 : ℝ) = hA.eigenvalues j := by
    intro j k hk
    have hk_ne : qpeProb 2 (hA.eigenvalues j) k ≠ 0 := by
      intro h0
      have h1 := (PMF.mem_support_iff _ _).mp hk
      apply h1
      have hreal := toReal_qpeCondPMF_apply 2 (hA.eigenvalues j) k
      rw [h0] at hreal
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right
        ((qpeCondPMF 2 (hA.eigenvalues j)).apply_ne_top k)
    have hv2 : (2 : ZMod (2 ^ 2)).val = 2 := by decide
    have hv1 : (1 : ZMod (2 ^ 2)).val = 1 := by decide
    have hdyad : ∃ k₀ : ZMod (2 ^ 2), hA.eigenvalues j = (k₀.val : ℝ) / (2 ^ 2 : ℝ) := by
      fin_cases j <;> rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨(2 : ZMod (2 ^ 2)), by change hA.eigenvalues 0 = _; rw [h0, hv2]; norm_num⟩
      · exact ⟨(1 : ZMod (2 ^ 2)), by change hA.eigenvalues 0 = _; rw [h0, hv1]; norm_num⟩
      · exact ⟨(1 : ZMod (2 ^ 2)), by change hA.eigenvalues 1 = _; rw [h1, hv1]; norm_num⟩
      · exact ⟨(2 : ZMod (2 ^ 2)), by change hA.eigenvalues 1 = _; rw [h1, hv2]; norm_num⟩
    rcases hdyad with ⟨k₀, hk₀⟩
    rw [hk₀] at hk_ne ⊢
    have hprob := qpeProb_dyadic 2 k₀ k
    rw [hprob] at hk_ne
    have hkk₀ : k = k₀ := by
      by_contra hne
      simp [hne] at hk_ne
    rw [hkk₀]
  refine ⟨hsparse, hpos, hspec, hcond, hlogDet, hstd, fun ε hε ↦ ?_⟩
  let K : Fin 2 → PMF (ZMod (2 ^ 2)) := fun j ↦ qpeCondPMF 2 (hA.eigenvalues j)
  let est : Fin 2 → ZMod (2 ^ 2) → ℝ := fun _ k ↦ (k.val : ℝ) / (2 ^ 2 : ℝ)
  have hμ_pos : 0 < |logSpecMean hA| := abs_logSpecMean_pos hspec
  let N : ℕ := max 1 (Nat.ceil ((logSpecStdDev hA / (|logSpecMean hA| * ε)) ^ 2))
  have hN_ne : N ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hN_ge : (logSpecStdDev hA / (|logSpecMean hA| * ε)) ^ 2 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hrel := relError_logDet_le hspec (δ := 0) le_rfl (by norm_num) K est hN_ne
    (fun j k hk ↦ by dsimp only [est]; rw [hqpe_exact j k hk, sub_self, abs_zero])
  have hzero : 2 * (2 : ℝ) * 0 / (1 - 2 * 2 * 0) = 0 := by norm_num
  rw [hzero, zero_add] at hrel
  have hbound : (logSpecStdDev hA / Real.sqrt (N : ℝ)) / |logSpecMean hA| ≤ ε := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsqrt_ge : logSpecStdDev hA / (|logSpecMean hA| * ε) ≤ Real.sqrt (N : ℝ) := by
      calc logSpecStdDev hA / (|logSpecMean hA| * ε)
          = Real.sqrt ((logSpecStdDev hA / (|logSpecMean hA| * ε)) ^ 2) :=
            (Real.sqrt_sq (div_nonneg (logSpecStdDev_nonneg hA) (mul_pos hμ_pos hε).le)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hN_ge
    rw [div_le_iff₀ hμ_pos, div_le_iff₀ hsqrt_pos]
    have hmul := mul_le_mul_of_nonneg_right hsqrt_ge (mul_pos hμ_pos hε).le
    have hlhs : logSpecStdDev hA / (|logSpecMean hA| * ε) * (|logSpecMean hA| * ε) =
        logSpecStdDev hA := by field_simp [hμ_pos.ne', hε.ne']
    linarith
  exact ⟨N, hN_ne, le_trans hrel hbound⟩

/-- **Joint Non-Vacuity Witness for Complexity, Partition Function, and Entropy Theorems**:
demonstrates simultaneous non-degenerate inhabitation of `exists_params_relError_and_cost_le`
(on `nonDiagonalWitnessMatrix` with `κ = 2`, `ε = 1 / 4`, `Δ > 0`), `relError_partitionFunction_le`
(at `β = 1`), and `relError_vonNeumannEntropyNat_le` (on the strictly positive non-maximally-mixed
density matrix `diag(2 / 3, 1 / 3)`). -/
theorem joint_complexity_and_apps_witness :
    (∃ (N m : ℕ), N ≠ 0 ∧
      (2 * logSpecStdDev isHermitian_nonDiagonalWitnessMatrix /
          (|logSpecMean isHermitian_nonDiagonalWitnessMatrix| * (1 / 4 : ℝ))) ^ 2 ≤ (N : ℝ) ∧
      2 * (2 : ℝ) * (2 / (|logSpecMean isHermitian_nonDiagonalWitnessMatrix| * (1 / 4 : ℝ)) + 1) ≤
        (2 ^ m : ℝ) ∧
      (N : ℝ) * (2 ^ m : ℝ) ≤
        32 / Real.log 2 ^ 3 * (2 * Real.log 2 ^ 2 / (1 / 4 : ℝ) ^ 3)) ∧
    (0 < partitionFunction isHermitian_nonDiagonalWitnessMatrix 1) ∧
    (∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityMatrix ρ),
      (∀ j : Fin 2, 1 / 3 ≤ hρ.posSemidef.isHermitian.eigenvalues j ∧
        hρ.posSemidef.isHermitian.eigenvalues j ≤ 1) ∧
      0 < vonNeumannEntropyNat hρ.posSemidef.isHermitian) := by
  have hw := end_to_end_qpe_logDet_witness
  have hspec : HasRescaledSpectrum isHermitian_nonDiagonalWitnessMatrix 2 := hw.2.2.1
  have hlogDet : logDet isHermitian_nonDiagonalWitnessMatrix = -3 * Real.log 2 := hw.2.2.2.2.1
  have hstd : logSpecStdDev isHermitian_nonDiagonalWitnessMatrix = Real.log 2 / 2 := hw.2.2.2.2.2.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hμ_eq : |logSpecMean isHermitian_nonDiagonalWitnessMatrix| = (3 / 2) * Real.log 2 := by
    rw [logSpecMean_eq_logDet_div, hlogDet, Fintype.card_fin]
    have h1 : -3 * Real.log 2 / (2 : ℕ) = -((3 / 2) * Real.log 2) := by norm_num; ring
    rw [h1, abs_neg, abs_of_pos (by linarith)]
  have hμε_le : |logSpecMean isHermitian_nonDiagonalWitnessMatrix| * (1 / 4 : ℝ) ≤ 2 := by
    rw [hμ_eq]
    linarith
  have hΔ_ge : |logSpecMean isHermitian_nonDiagonalWitnessMatrix| * (1 / 4 : ℝ) ≤
      2 * logSpecStdDev isHermitian_nonDiagonalWitnessMatrix := by
    rw [hμ_eq, hstd]
    linarith
  obtain ⟨N, m, hN, hN_ge, hm_ge, _, _, hkappa, _⟩ :=
    exists_params_relError_and_cost_le hspec (by norm_num : (0 : ℝ) < 1 / 4) hμε_le hΔ_ge
  refine ⟨⟨N, m, hN, hN_ge, hm_ge, hkappa⟩,
    partitionFunction_pos isHermitian_nonDiagonalWitnessMatrix 1, ?_⟩
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hρ_psd : ρ.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real]
    fin_cases i
    · simp [d]
      norm_num
    · simp [d]
  have hρ_tr : ρ.trace = 1 := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [d, ↓reduceIte, Fin.isValue, one_ne_zero]
    norm_num
  have hρ : IsDensityMatrix ρ := ⟨hρ_psd, hρ_tr⟩
  have hmult : Multiset.map hρ.posSemidef.isHermitian.eigenvalues Finset.univ.val =
      (2 / 3 : ℝ) ::ₘ (1 / 3 : ℝ) ::ₘ 0 := by
    have hchar : ρ.charpoly =
        (Polynomial.X - Polynomial.C ((2 / 3 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 / 3 : ℝ) : ℂ)) := by
      rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
      simp [d]
    have hroots1 := hρ.posSemidef.isHermitian.roots_charpoly_eq_eigenvalues
    rw [hchar] at hroots1
    have hroots2 :
        ((Polynomial.X - Polynomial.C ((2 / 3 : ℝ) : ℂ)) *
            (Polynomial.X - Polynomial.C ((1 / 3 : ℝ) : ℂ))).roots =
          ((2 / 3 : ℝ) : ℂ) ::ₘ ((1 / 3 : ℝ) : ℂ) ::ₘ 0 := by
      rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hcmap :
        Multiset.map (fun x : ℝ ↦ (x : ℂ))
          (Multiset.map hρ.posSemidef.isHermitian.eigenvalues Finset.univ.val) =
        Multiset.map (fun x : ℝ ↦ (x : ℂ)) ((2 / 3 : ℝ) ::ₘ (1 / 3 : ℝ) ::ₘ 0) := by
      rw [Multiset.map_map]
      simpa [Function.comp_def] using hroots1.symm.trans hroots2
    exact Multiset.map_injective Complex.ofReal_injective hcmap
  have heigs : ∀ j : Fin 2, 1 / 3 ≤ hρ.posSemidef.isHermitian.eigenvalues j ∧
      hρ.posSemidef.isHermitian.eigenvalues j ≤ 1 := by
    intro j
    have hmem :
        hρ.posSemidef.isHermitian.eigenvalues j ∈ ((2 / 3 : ℝ) ::ₘ (1 / 3 : ℝ) ::ₘ 0) := by
      rw [← hmult]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
    rcases hmem with h | h <;> rw [h] <;> norm_num
  have hS_pos : 0 < vonNeumannEntropyNat hρ.posSemidef.isHermitian := by
    unfold vonNeumannEntropyNat
    rw [spectralSum_eq_sum]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    have hmem :
        hρ.posSemidef.isHermitian.eigenvalues j ∈ ((2 / 3 : ℝ) ::ₘ (1 / 3 : ℝ) ::ₘ 0) := by
      rw [← hmult]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
    rcases hmem with h | h
    · rw [h, Real.negMulLog_def]
      have hlt : Real.log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      nlinarith
    · rw [h, Real.negMulLog_def]
      have hlt : Real.log (1 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      nlinarith
  exact ⟨ρ, hρ, heigs, hS_pos⟩

end EndToEndWitnesses

end Papers.arxiv_2504_11049

end
