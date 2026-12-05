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

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2510_07500.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Generalized Log-Likelihood Ratio Identity and Second-Order GJS Taylor Expansion

Formalization of Proposition 3.4 (`prop:GJS-n-as-LLR`) and Lemma D.11 (`GJS-exp`) of
`arXiv:2510.07500v1` (*Black-Box Detection of LLM-Generated Text Using Generalized Jensen-Shannon
Divergence*) under standard Lean axioms.

## Main declarations

* Conditional and pooled Markov transition log-likelihoods (`condTransitionLogLik`,
  `pooledEmpTransitionMatrix`, `pooledCondTransitionLogLik`, `pooledCondLogLikRatio`), with
  Gibbs' inequality (`condTransitionLogLik_le_empTransitionMatrix`,
  `pooledCondTransitionLogLik_le_pooledEmpTransitionMatrix`) and exact conditional generalized
  log-likelihood ratio identity (`pooledCondLogLikRatio_eq_deltaGJSUnnorm`,
  `pooledCondLogLikRatio_eq_one_add_mul_deltaGJS`).
* Explicit `Fin 2` counterexamples (`errata_prop_llr_normalization_counterexample`,
  `errata_prop_llr_boundary_counterexample`, `errata_prop_llr_row_weight_counterexample`)
  isolating the `(1 + α)` normalization factor, the concatenation boundary transition and
  stationary initial-state factor `π(a₁)`, and the row-weight discrepancy between empirical
  state frequencies and stationary weights.
* Second-order Taylor expansion of generalized Jensen–Shannon divergence (`gjsInfoDensityLeft`,
  `gjsInfoDensityRight`, `gjsDivFDeriv`, `gjsUnnormFDeriv`, `hasFDerivAt_gjsDiv`,
  `hasFDerivAt_gjsUnnorm`, `gjsDiv_taylor_remainder_bound`, `gjsUnnorm_taylor_remainder_bound`,
  and `markovGJS_taylor_remainder_bound`).

## Source correspondence

* `example_paper.tex`:
  - Section 3.2.2, Proposition 3.4 (`\label{prop:GJS-n-as-LLR}`, L475–487) and Appendix D.3.2
    (`\label{sec:proof-llr}`, L1823–1865).
  - Appendix D.3.1, Lemma D.11 (`\label{GJS-exp}`, L1787–1803) and `example_paper.tex:L1900-1908`.
* Proposition 3.4 (`prop:GJS-n-as-LLR`): (i) Section 2 normalizes `deltaGJS` by `(1 + α)⁻¹`,
  so the generalized conditional log-likelihood ratio equals `(1 + α) * deltaGJS = deltaGJSUnnorm`
  (with `H₁` in the numerator and `H₀` in the denominator matching the entropy difference at
  `example_paper.tex:L1850` and the decision rule `ΔGJS_n > τ ⇒ H₁`); (ii) full stationary
  sequence likelihood `π_M(a₁) ∏ M(a_t, a_{t+1})` and literal sequence concatenation
  `(a^P_{1:N}, a^T_{1:n})` contribute an initial-state factor `log π_M(a₁)` and an extra boundary
  transition `(a^P_N, a^T_1)`; and (iii) exact algebraic reduction to row-wise GJS requires
  matching empirical state frequencies `empStateFreq aP = empStateFreq aT` and
  `empStateFreq aQ = empStateFreq aT` with rows weighted by `empStateFreq aT`.
* Lemma D.11 (`GJS-exp`, L1793–1796): the written first-order coefficients `(α ι₁, ι₂)` are the
  exact partial derivatives of the unnormalized divergence `gjsUnnorm = (1 + α) * gjsDiv`; the
  Section 2 normalized divergence `gjsDiv` has first-order coefficients
  `((α / (1 + α)) ι₁, (1 / (1 + α)) ι₂)`. Both variants are proved here.
-/

public section

open Asymptotics Filter Finset InformationTheory ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2510_07500

section ConditionalLikelihoodRatio

variable {k N n : ℕ}

/-- Conditional transition log-likelihood `∑_{s, s'} N_a(s, s') log M(s, s')` of a discretized
trajectory `a : Fin (N + 1) → Fin k` under transition matrix `M`. -/
noncomputable def condTransitionLogLik (M : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin (N + 1) → Fin k) : ℝ :=
  ∑ s : Fin k, ∑ s' : Fin k, (transitionPairCount a s s' : ℝ) * Real.log (M s s')

theorem condTransitionLogLik_def (M : Matrix (Fin k) (Fin k) ℝ) (a : Fin (N + 1) → Fin k) :
    condTransitionLogLik M a =
      ∑ s : Fin k, ∑ s' : Fin k, (transitionPairCount a s s' : ℝ) * Real.log (M s s') := by rfl

/-- Stepwise form of `condTransitionLogLik`: summing `log M(a_t, a_{t+1})` along transitions
`t = 0, ..., N - 1`. -/
theorem condTransitionLogLik_eq_sum_transitions (M : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin (N + 1) → Fin k) :
    condTransitionLogLik M a = ∑ t : Fin N, Real.log (M (a t.castSucc) (a t.succ)) := by
  rw [condTransitionLogLik_def]
  simp_rw [transitionPairCount_def, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [ite_and]

/-- Pooled empirical transition matrix `(N_a(s, s') + N_b(s, s')) / (N_a(s) + N_b(s))` formed from
the combined transition counts of two trajectories `a` and `b` without introducing an artificial
cross-sequence boundary transition. -/
noncomputable def pooledEmpTransitionMatrix (a : Fin (N + 1) → Fin k)
    (b : Fin (n + 1) → Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun s s' ↦
    ((transitionPairCount a s s' + transitionPairCount b s s' : ℕ) : ℝ) /
      ((transitionVisitCount a s + transitionVisitCount b s : ℕ) : ℝ)

theorem pooledEmpTransitionMatrix_def (a : Fin (N + 1) → Fin k) (b : Fin (n + 1) → Fin k) :
    pooledEmpTransitionMatrix a b =
      Matrix.of fun s s' ↦
        ((transitionPairCount a s s' + transitionPairCount b s s' : ℕ) : ℝ) /
          ((transitionVisitCount a s + transitionVisitCount b s : ℕ) : ℝ) := by rfl

@[simp]
theorem pooledEmpTransitionMatrix_apply (a : Fin (N + 1) → Fin k) (b : Fin (n + 1) → Fin k)
    (s s' : Fin k) :
    pooledEmpTransitionMatrix a b s s' =
      ((transitionPairCount a s s' + transitionPairCount b s s' : ℕ) : ℝ) /
        ((transitionVisitCount a s + transitionVisitCount b s : ℕ) : ℝ) := by rfl

/-- Pooled conditional transition log-likelihood of two trajectories `a` and `b` under a shared
transition matrix `M`. -/
noncomputable def pooledCondTransitionLogLik (M : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin (N + 1) → Fin k) (b : Fin (n + 1) → Fin k) : ℝ :=
  condTransitionLogLik M a + condTransitionLogLik M b

theorem pooledCondTransitionLogLik_def (M : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin (N + 1) → Fin k) (b : Fin (n + 1) → Fin k) :
    pooledCondTransitionLogLik M a b =
      condTransitionLogLik M a + condTransitionLogLik M b := by rfl

/-- Conditional generalized log-likelihood ratio `Λ^{cond}_{n,N}` per test transition comparing
`H₁` (`aQ` and `aT` share a common transition model while `aP` is separate) against `H₀` (`aP`
and `aT` share a common transition model while `aQ` is separate), evaluated at the respective
maximum-likelihood empirical transition matrices. -/
noncomputable def pooledCondLogLikRatio (aP aQ : Fin (N + 1) → Fin k)
    (aT : Fin (n + 1) → Fin k) : ℝ :=
  (1 / (n : ℝ)) *
    ((condTransitionLogLik (empTransitionMatrix aP) aP +
        pooledCondTransitionLogLik (pooledEmpTransitionMatrix aQ aT) aQ aT) -
      (pooledCondTransitionLogLik (pooledEmpTransitionMatrix aP aT) aP aT +
        condTransitionLogLik (empTransitionMatrix aQ) aQ))

theorem pooledCondLogLikRatio_def (aP aQ : Fin (N + 1) → Fin k) (aT : Fin (n + 1) → Fin k) :
    pooledCondLogLikRatio aP aQ aT =
      (1 / (n : ℝ)) *
        ((condTransitionLogLik (empTransitionMatrix aP) aP +
            pooledCondTransitionLogLik (pooledEmpTransitionMatrix aQ aT) aQ aT) -
          (pooledCondTransitionLogLik (pooledEmpTransitionMatrix aP aT) aP aT +
            condTransitionLogLik (empTransitionMatrix aQ) aQ)) := by rfl

private lemma sum_count_mul_log_le_div {ι : Type*} [Fintype ι] (c : ι → ℕ) (q : ι → ℝ)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i ≤ 1) (hpos : ∀ i, 0 < c i → 0 < q i) :
    ∑ i, (c i : ℝ) * Real.log (q i) ≤
      ∑ i, (c i : ℝ) * Real.log ((c i : ℝ) / ((∑ j, c j : ℕ) : ℝ)) := by
  set C : ℕ := ∑ j, c j
  by_cases hC : C = 0
  · have hc0 : ∀ i, c i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hC.le)
    simp [hc0]
  · have hC_pos : 0 < (C : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
    have hdiff (i : ι) : (c i : ℝ) * Real.log (q i) -
        (c i : ℝ) * Real.log ((c i : ℝ) / (C : ℝ)) ≤ (C : ℝ) * q i - (c i : ℝ) := by
      by_cases hci : c i = 0
      · simp [hci, mul_nonneg hC_pos.le (hq_nn i)]
      · have hci_pos_nat : 0 < c i := Nat.pos_of_ne_zero hci
        have hci_pos : 0 < (c i : ℝ) := Nat.cast_pos.mpr hci_pos_nat
        have hqi_pos : 0 < q i := hpos i hci_pos_nat
        have hp_pos : 0 < (c i : ℝ) / (C : ℝ) := div_pos hci_pos hC_pos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqi_pos hp_pos)
        rw [Real.log_div hqi_pos.ne' hp_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hci_pos.le
        have hsimp : (c i : ℝ) * (q i / ((c i : ℝ) / (C : ℝ)) - 1) =
            (C : ℝ) * q i - (c i : ℝ) := by field_simp [hci_pos.ne', hC_pos.ne']
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdiff i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hC_eq : ∑ i, (c i : ℝ) = (C : ℝ) := by exact_mod_cast rfl
    linarith [show (C : ℝ) * ∑ i, q i ≤ (C : ℝ) by nlinarith]

/-- **Gibbs' inequality for Markov transition log-likelihood**: among all row-stochastic matrices
`M` assigning positive probability to every observed transition of `a`, the empirical transition
matrix `empTransitionMatrix a` maximizes `condTransitionLogLik M a`. -/
theorem condTransitionLogLik_le_empTransitionMatrix {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsStochasticMatrix M) (a : Fin (N + 1) → Fin k)
    (hpos : ∀ s s', 0 < transitionPairCount a s s' → 0 < M s s') :
    condTransitionLogLik M a ≤ condTransitionLogLik (empTransitionMatrix a) a := by
  rw [condTransitionLogLik_def, condTransitionLogLik_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  simpa only [empTransitionMatrix_apply, sum_transitionPairCount_eq_transitionVisitCount] using
    sum_count_mul_log_le_div (fun s' ↦ transitionPairCount a s s') (fun s' ↦ M s s')
      (fun s' ↦ hM.nonneg s s') (hM.row_sum s).le (fun s' hs' ↦ hpos s s' hs')

/-- **Gibbs' inequality for pooled Markov transition log-likelihood**: among all row-stochastic
matrices `M` assigning positive probability to every transition observed in `a` or `b`, the pooled
empirical transition matrix `pooledEmpTransitionMatrix a b` maximizes
`pooledCondTransitionLogLik M a b`. -/
theorem pooledCondTransitionLogLik_le_pooledEmpTransitionMatrix {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsStochasticMatrix M) (a : Fin (N + 1) → Fin k) (b : Fin (n + 1) → Fin k)
    (hpos : ∀ s s', 0 < transitionPairCount a s s' + transitionPairCount b s s' → 0 < M s s') :
    pooledCondTransitionLogLik M a b ≤
      pooledCondTransitionLogLik (pooledEmpTransitionMatrix a b) a b := by
  rw [pooledCondTransitionLogLik_def, pooledCondTransitionLogLik_def,
    condTransitionLogLik_def, condTransitionLogLik_def,
    condTransitionLogLik_def, condTransitionLogLik_def,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum_vis : ∑ j : Fin k, (transitionPairCount a s j + transitionPairCount b s j) =
      transitionVisitCount a s + transitionVisitCount b s := by
    rw [Finset.sum_add_distrib, sum_transitionPairCount_eq_transitionVisitCount,
      sum_transitionPairCount_eq_transitionVisitCount]
  have hbound := sum_count_mul_log_le_div
    (fun s' ↦ transitionPairCount a s s' + transitionPairCount b s s')
    (fun s' ↦ M s s') (fun s' ↦ hM.nonneg s s') (hM.row_sum s).le (fun s' hs' ↦ hpos s s' hs')
  rw [hsum_vis] at hbound
  refine le_trans (le_of_eq ?_) (le_trans hbound (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun s' _ ↦ by push_cast; ring
  · refine Finset.sum_congr rfl fun s' _ ↦ by
      rw [pooledEmpTransitionMatrix_apply]; push_cast; ring

/-- When `a` and `b` have identical empirical state frequencies, their pooled empirical transition
matrix coincides row-wise with `gjsMixture` at weight `α = N / n`. -/
theorem pooledEmpTransitionMatrix_eq_gjsMixture (hN : 0 < N) (hn : 0 < n)
    {a : Fin (N + 1) → Fin k} {b : Fin (n + 1) → Fin k}
    (hfreq : empStateFreq a = empStateFreq b) (s s' : Fin k) :
    pooledEmpTransitionMatrix a b s s' =
      gjsMixture (fun x ↦ empTransitionMatrix a s x) (fun x ↦ empTransitionMatrix b s x)
        ((N : ℝ) / (n : ℝ)) s' := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hα_pos : 0 < (N : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hn)
  have h1α_ne : 1 + (N : ℝ) / (n : ℝ) ≠ 0 := by linarith
  have hfs : empStateFreq a s = empStateFreq b s := congrFun hfreq s
  rw [empStateFreq_apply, empStateFreq_apply] at hfs
  rw [pooledEmpTransitionMatrix_apply, gjsMixture_apply, one_sub_gjsWeight h1α_ne,
    gjsWeight_apply, empTransitionMatrix_apply, empTransitionMatrix_apply]
  by_cases hb0 : transitionVisitCount b s = 0
  · have ha0 : transitionVisitCount a s = 0 := by simpa [hb0, hN.ne'] using hfs
    have hpa : transitionPairCount a s s' = 0 :=
      Nat.eq_zero_of_le_zero (ha0 ▸ transitionPairCount_le_transitionVisitCount a s s')
    have hpb : transitionPairCount b s s' = 0 :=
      Nat.eq_zero_of_le_zero (hb0 ▸ transitionPairCount_le_transitionVisitCount b s s')
    simp [ha0, hb0, hpa, hpb]
  · have hb_ne : (transitionVisitCount b s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have ha_eq : (transitionVisitCount a s : ℝ) =
        ((N : ℝ) / (n : ℝ)) * (transitionVisitCount b s : ℝ) := by
      field_simp [hN_ne, hn_ne] at hfs ⊢; linarith
    have hsum_ne : ((transitionVisitCount a s + transitionVisitCount b s : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.add_pos_right _ (Nat.pos_of_ne_zero hb0)).ne'
    push_cast at hsum_ne ⊢
    rw [ha_eq] at hsum_ne ⊢
    field_simp [hb_ne, h1α_ne, hsum_ne, hα_pos.ne']
    ring

/-- Single-pair conditional log-likelihood decomposition into `markovGJSUnnorm` when empirical
state frequencies match. -/
theorem markovGJSUnnorm_empTransitionMatrix_eq (hN : 0 < N) (hn : 0 < n)
    {aP : Fin (N + 1) → Fin k} {aT : Fin (n + 1) → Fin k}
    (hfreq : empStateFreq aP = empStateFreq aT) :
    markovGJSUnnorm (empTransitionMatrix aP) (empTransitionMatrix aT)
        ((N : ℝ) / (n : ℝ)) (empStateFreq aT) =
      (1 / (n : ℝ)) *
        (condTransitionLogLik (empTransitionMatrix aP) aP +
          condTransitionLogLik (empTransitionMatrix aT) aT -
          pooledCondTransitionLogLik (pooledEmpTransitionMatrix aP aT) aP aT) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [markovGJSUnnorm_def, pooledCondTransitionLogLik_def, condTransitionLogLik_def,
    condTransitionLogLik_def, condTransitionLogLik_def, condTransitionLogLik_def]
  have hrow (s : Fin k) :
      (n : ℝ) * (empStateFreq aT s *
          gjsUnnorm (fun s' ↦ empTransitionMatrix aP s s')
            (fun s' ↦ empTransitionMatrix aT s s') ((N : ℝ) / (n : ℝ))) =
        (∑ s' : Fin k, (transitionPairCount aP s s' : ℝ) *
            Real.log (empTransitionMatrix aP s s')) +
          (∑ s' : Fin k, (transitionPairCount aT s s' : ℝ) *
            Real.log (empTransitionMatrix aT s s')) -
          ((∑ s' : Fin k, (transitionPairCount aP s s' : ℝ) *
              Real.log (pooledEmpTransitionMatrix aP aT s s')) +
            (∑ s' : Fin k, (transitionPairCount aT s s' : ℝ) *
              Real.log (pooledEmpTransitionMatrix aP aT s s'))) := by
    rw [gjsUnnorm_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
    have hfs : empStateFreq aP s = empStateFreq aT s := congrFun hfreq s
    by_cases hvT : transitionVisitCount aT s = 0
    · have hvP : transitionVisitCount aP s = 0 := by
        rw [empStateFreq_apply, empStateFreq_apply, hvT] at hfs
        simpa [hN.ne'] using hfs
      have hpP (s' : Fin k) : transitionPairCount aP s s' = 0 :=
        Nat.eq_zero_of_le_zero (hvP ▸ transitionPairCount_le_transitionVisitCount aP s s')
      have hpT (s' : Fin k) : transitionPairCount aT s s' = 0 :=
        Nat.eq_zero_of_le_zero (hvT ▸ transitionPairCount_le_transitionVisitCount aT s s')
      simp [empStateFreq_apply, hvT, hpP, hpT]
    · have hvT_pos : 0 < (transitionVisitCount aT s : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hvT)
      have hvP_pos : 0 < (transitionVisitCount aP s : ℝ) := by
        rw [empStateFreq_apply, empStateFreq_apply] at hfs
        have : (transitionVisitCount aP s : ℝ) =
            (N : ℝ) * ((transitionVisitCount aT s : ℝ) / (n : ℝ)) := by
          field_simp [hN_pos.ne'] at hfs ⊢; linarith
        rw [this]; positivity
      have hn_freq : (n : ℝ) * empStateFreq aT s = (transitionVisitCount aT s : ℝ) := by
        rw [empStateFreq_apply]; field_simp [hn_pos.ne']
      have hN_freq : (n : ℝ) * empStateFreq aT s * ((N : ℝ) / (n : ℝ)) =
          (transitionVisitCount aP s : ℝ) := by
        rw [← hfs, empStateFreq_apply]; field_simp [hn_pos.ne', hN_pos.ne']
      calc
        (n : ℝ) * (empStateFreq aT s *
            (((N : ℝ) / (n : ℝ)) *
                ∑ s' : Fin k, empTransitionMatrix aP s s' *
                  Real.log (empTransitionMatrix aP s s' /
                    gjsMixture (fun x ↦ empTransitionMatrix aP s x)
                      (fun x ↦ empTransitionMatrix aT s x) ((N : ℝ) / (n : ℝ)) s') +
              ∑ s' : Fin k, empTransitionMatrix aT s s' *
                Real.log (empTransitionMatrix aT s s' /
                  gjsMixture (fun x ↦ empTransitionMatrix aP s x)
                    (fun x ↦ empTransitionMatrix aT s x) ((N : ℝ) / (n : ℝ)) s')))
            = ((n : ℝ) * empStateFreq aT s * ((N : ℝ) / (n : ℝ))) *
                ∑ s' : Fin k, empTransitionMatrix aP s s' *
                  Real.log (empTransitionMatrix aP s s' /
                    pooledEmpTransitionMatrix aP aT s s') +
              ((n : ℝ) * empStateFreq aT s) *
                ∑ s' : Fin k, empTransitionMatrix aT s s' *
                  Real.log (empTransitionMatrix aT s s' /
                    pooledEmpTransitionMatrix aP aT s s') := by
          simp_rw [← pooledEmpTransitionMatrix_eq_gjsMixture hN hn hfreq s]; ring
        _ = (∑ s' : Fin k,
              ((transitionPairCount aP s s' : ℝ) * Real.log (empTransitionMatrix aP s s') -
                (transitionPairCount aP s s' : ℝ) *
                  Real.log (pooledEmpTransitionMatrix aP aT s s'))) +
            (∑ s' : Fin k,
              ((transitionPairCount aT s s' : ℝ) * Real.log (empTransitionMatrix aT s s') -
                (transitionPairCount aT s s' : ℝ) *
                  Real.log (pooledEmpTransitionMatrix aP aT s s'))) := by
          rw [hN_freq, hn_freq, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun s' _ ↦ ?_
          · by_cases hc : transitionPairCount aP s s' = 0
            · simp [empTransitionMatrix_apply, hc]
            · have hc_pos : 0 < (transitionPairCount aP s s' : ℝ) :=
                Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
              have hM_pos : 0 < empTransitionMatrix aP s s' := by
                rw [empTransitionMatrix_apply]; exact div_pos hc_pos hvP_pos
              have hpool_pos : 0 < pooledEmpTransitionMatrix aP aT s s' := by
                rw [pooledEmpTransitionMatrix_apply]
                exact div_pos (by exact_mod_cast Nat.add_pos_left (Nat.pos_of_ne_zero hc) _)
                  (by exact_mod_cast Nat.add_pos_right _ (Nat.pos_of_ne_zero hvT))
              have hprod : (transitionVisitCount aP s : ℝ) * empTransitionMatrix aP s s' =
                  (transitionPairCount aP s s' : ℝ) := by
                rw [empTransitionMatrix_apply]; field_simp [hvP_pos.ne']
              rw [← mul_assoc, hprod, Real.log_div hM_pos.ne' hpool_pos.ne']; ring
          · by_cases hc : transitionPairCount aT s s' = 0
            · simp [empTransitionMatrix_apply, hc]
            · have hc_pos : 0 < (transitionPairCount aT s s' : ℝ) :=
                Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
              have hM_pos : 0 < empTransitionMatrix aT s s' := by
                rw [empTransitionMatrix_apply]; exact div_pos hc_pos hvT_pos
              have hpool_pos : 0 < pooledEmpTransitionMatrix aP aT s s' := by
                rw [pooledEmpTransitionMatrix_apply]
                exact div_pos (by exact_mod_cast Nat.add_pos_right _ (Nat.pos_of_ne_zero hc))
                  (by exact_mod_cast Nat.add_pos_right _ (Nat.pos_of_ne_zero hvT))
              have hprod : (transitionVisitCount aT s : ℝ) * empTransitionMatrix aT s s' =
                  (transitionPairCount aT s s' : ℝ) := by
                rw [empTransitionMatrix_apply]; field_simp [hvT_pos.ne']
              rw [← mul_assoc, hprod, Real.log_div hM_pos.ne' hpool_pos.ne']; ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  have hsum := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) ↦ hrow s
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hsum
  field_simp [hn_pos.ne']
  linarith

/-- **Repaired Proposition 3.4 (`prop:GJS-n-as-LLR`, unnormalized form)**: when the reference and
test trajectories share empirical state frequencies (`empStateFreq aP = empStateFreq aT` and
`empStateFreq aQ = empStateFreq aT`) and rows are weighted by `empStateFreq aT`, the conditional
generalized log-likelihood ratio `pooledCondLogLikRatio aP aQ aT` equals `deltaGJSUnnorm`. -/
theorem pooledCondLogLikRatio_eq_deltaGJSUnnorm (hN : 0 < N) (hn : 0 < n)
    {aP aQ : Fin (N + 1) → Fin k} {aT : Fin (n + 1) → Fin k}
    (hP : empStateFreq aP = empStateFreq aT) (hQ : empStateFreq aQ = empStateFreq aT) :
    pooledCondLogLikRatio aP aQ aT =
      deltaGJSUnnorm (empTransitionMatrix aP) (empTransitionMatrix aQ) (empTransitionMatrix aT)
        ((N : ℝ) / (n : ℝ)) (empStateFreq aT) (empStateFreq aT) := by
  rw [deltaGJSUnnorm_def, markovGJSUnnorm_empTransitionMatrix_eq hN hn hP,
    markovGJSUnnorm_empTransitionMatrix_eq hN hn hQ, pooledCondLogLikRatio_def]
  ring

/-- **Repaired Proposition 3.4 (`prop:GJS-n-as-LLR`, `(1 + α)`-scaled Section 2 form)**: under
matching empirical state frequencies and row weighting `empStateFreq aT`, `(1 + α) * deltaGJS`
with `α = N / n` equals `pooledCondLogLikRatio aP aQ aT`. -/
theorem pooledCondLogLikRatio_eq_one_add_mul_deltaGJS (hN : 0 < N) (hn : 0 < n)
    {aP aQ : Fin (N + 1) → Fin k} {aT : Fin (n + 1) → Fin k}
    (hP : empStateFreq aP = empStateFreq aT) (hQ : empStateFreq aQ = empStateFreq aT) :
    (1 + (N : ℝ) / (n : ℝ)) *
        deltaGJS (empTransitionMatrix aP) (empTransitionMatrix aQ) (empTransitionMatrix aT)
          ((N : ℝ) / (n : ℝ)) (empStateFreq aT) (empStateFreq aT) =
      pooledCondLogLikRatio aP aQ aT := by
  have hα : 1 + (N : ℝ) / (n : ℝ) ≠ 0 := by
    have : 0 < (N : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hn)
    linarith
  rw [pooledCondLogLikRatio_eq_deltaGJSUnnorm hN hn hP hQ,
    deltaGJSUnnorm_eq_one_add_mul_deltaGJS _ _ _ hα]

end ConditionalLikelihoodRatio

section PropositionLLRErrata

/-- Full stationary first-order Markov sequence log-likelihood
`log π(a₀) + ∑_{t=0}^{N-1} log M(a_t, a_{t+1})` including the initial-state probability factor
`π(a₀)`. -/
noncomputable def stationarySeqLogLik {k N : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (a : Fin (N + 1) → Fin k) : ℝ :=
  Real.log (π (a 0)) + condTransitionLogLik M a

theorem stationarySeqLogLik_def {k N : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (a : Fin (N + 1) → Fin k) :
    stationarySeqLogLik M π a = Real.log (π (a 0)) + condTransitionLogLik M a := by rfl

/-- Literal concatenation `(a₀, ..., a_N, b₀, ..., b_n) : Fin (N + n + 2) → Fin k` of two state
trajectories `a : Fin (N + 1) → Fin k` and `b : Fin (n + 1) → Fin k`. -/
def seqConcat {k N n : ℕ} (a : Fin (N + 1) → Fin k) (b : Fin (n + 1) → Fin k) :
    Fin (N + n + 2) → Fin k :=
  fun i ↦ if h : i.1 < N + 1 then a ⟨i.1, h⟩ else b ⟨i.1 - (N + 1), by omega⟩

theorem seqConcat_def {k N n : ℕ} (a : Fin (N + 1) → Fin k) (b : Fin (n + 1) → Fin k) :
    seqConcat a b =
      fun i ↦ if h : i.1 < N + 1 then a ⟨i.1, h⟩ else b ⟨i.1 - (N + 1), by omega⟩ := by rfl

/-- Concatenating `a` and `b` adds an extra cross-sequence boundary transition from
`a (Fin.last N)` to `b 0`. -/
theorem transitionPairCount_seqConcat {k N n : ℕ} (a : Fin (N + 1) → Fin k)
    (b : Fin (n + 1) → Fin k) (s s' : Fin k) :
    transitionPairCount (seqConcat a b) s s' =
      transitionPairCount a s s' + transitionPairCount b s s' +
        if a (Fin.last N) = s ∧ b 0 = s' then 1 else 0 := by
  rw [transitionPairCount_def, transitionPairCount_def, transitionPairCount_def]
  let g : Fin (N + 1 + n) → ℕ := fun t ↦
    if seqConcat a b ⟨t.1, by omega⟩ = s ∧ seqConcat a b ⟨t.1 + 1, by omega⟩ = s' then 1 else 0
  have hcast : ∑ t : Fin (N + n + 1),
      (if seqConcat a b t.castSucc = s ∧ seqConcat a b t.succ = s' then 1 else 0) =
      ∑ t : Fin (N + 1 + n), g t :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_add, Fin.sum_univ_castSucc]
  have hleft : ∑ t : Fin N, g (Fin.castAdd n t.castSucc) =
      ∑ t : Fin N, if a t.castSucc = s ∧ a t.succ = s' then 1 else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht1 : t.1 < N + 1 := by omega
    have ht2 : t.1 + 1 < N + 1 := by omega
    dsimp only [g, Fin.castAdd, Fin.castLE, Fin.castSucc, Fin.succ]
    simp only [seqConcat_def, ht1, ht2, ↓reduceDIte]
  have hmid : g (Fin.castAdd n (Fin.last N)) =
      if a (Fin.last N) = s ∧ b 0 = s' then 1 else 0 := by
    have h1 : N < N + 1 := by omega
    have h2 : ¬ (N + 1 < N + 1) := by omega
    dsimp only [g, Fin.castAdd, Fin.castLE, Fin.last]
    simp only [seqConcat_def, h1, h2, ↓reduceDIte, Nat.sub_self]
    rfl
  have hright : ∑ t : Fin n, g (Fin.natAdd (N + 1) t) =
      ∑ t : Fin n, if b t.castSucc = s ∧ b t.succ = s' then 1 else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht1 : ¬ (N + 1 + t.1 < N + 1) := by omega
    have ht2 : ¬ (N + 1 + t.1 + 1 < N + 1) := by omega
    dsimp only [g, Fin.natAdd]
    simp only [seqConcat_def, ht1, ht2, ↓reduceDIte]
    have heq1 : (⟨N + 1 + t.1 - (N + 1), by omega⟩ : Fin (n + 1)) = t.castSucc := by
      ext; simp
    have heq2 : (⟨N + 1 + t.1 + 1 - (N + 1), by omega⟩ : Fin (n + 1)) = t.succ := by
      ext; simp; omega
    rw [heq1, heq2]
  rw [hleft, hmid, hright]
  omega

/-- Maximized transition log-likelihood ratio evaluated on literal concatenated trajectories
`seqConcat aP aT` and `seqConcat aQ aT`. -/
noncomputable def concatCondLogLikRatio {k N n : ℕ} (aP aQ : Fin (N + 1) → Fin k)
    (aT : Fin (n + 1) → Fin k) : ℝ :=
  (1 / (n : ℝ)) *
    ((condTransitionLogLik (empTransitionMatrix aP) aP +
        condTransitionLogLik (empTransitionMatrix (seqConcat aQ aT)) (seqConcat aQ aT)) -
      (condTransitionLogLik (empTransitionMatrix (seqConcat aP aT)) (seqConcat aP aT) +
        condTransitionLogLik (empTransitionMatrix aQ) aQ))

theorem concatCondLogLikRatio_def {k N n : ℕ} (aP aQ : Fin (N + 1) → Fin k)
    (aT : Fin (n + 1) → Fin k) :
    concatCondLogLikRatio aP aQ aT =
      (1 / (n : ℝ)) *
        ((condTransitionLogLik (empTransitionMatrix aP) aP +
            condTransitionLogLik (empTransitionMatrix (seqConcat aQ aT)) (seqConcat aQ aT)) -
          (condTransitionLogLik (empTransitionMatrix (seqConcat aP aT)) (seqConcat aP aT) +
            condTransitionLogLik (empTransitionMatrix aQ) aQ)) := by rfl

/-- Flow-conservation lemma: on any closed trajectory (`a 0 = a (Fin.last N)` with `0 < N`),
`empStateFreq a` is an exact stationary measure of `empTransitionMatrix a`. -/
private lemma isStationaryMeasure_empTransitionMatrix_of_cycle {k N : ℕ} (hN : 0 < N)
    {a : Fin (N + 1) → Fin k} (hclosed : a 0 = a (Fin.last N)) :
    IsStationaryMeasure (empTransitionMatrix a) (empStateFreq a) := by
  rw [isStationaryMeasure_iff]
  ext s'
  change ∑ s : Fin k, empStateFreq a s * empTransitionMatrix a s s' = empStateFreq a s'
  simp_rw [empStateFreq_mul_empTransitionMatrix_eq_empPairFreq hN a _ s', empPairFreq_apply,
    ← Finset.sum_div, ← Nat.cast_sum, empStateFreq_apply]
  congr 1
  norm_cast
  have hin : ∑ s : Fin k, transitionPairCount a s s' =
      ∑ t : Fin N, if a t.succ = s' then 1 else 0 := by
    simp_rw [transitionPairCount_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [ite_and]
  rw [hin, transitionVisitCount_def]
  have h1 := Fin.sum_univ_succ (fun i : Fin (N + 1) ↦ if a i = s' then (1 : ℕ) else 0)
  have h2 := Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ if a i = s' then (1 : ℕ) else 0)
  rw [hclosed] at h1
  omega

private def trajSymP : Fin 7 → Fin 2 := ![0, 0, 0, 1, 1, 1, 0]
private def trajSymQ : Fin 7 → Fin 2 := ![0, 0, 1, 0, 1, 1, 0]
private def trajAsymP : Fin 7 → Fin 2 := ![0, 0, 0, 0, 1, 1, 0]
private def trajAsymQ : Fin 7 → Fin 2 := ![0, 0, 1, 1, 1, 1, 0]
private def trajOpen : Fin 6 → Fin 2 := ![0, 1, 1, 0, 0, 1]

private lemma trajSymP_counts :
    transitionVisitCount trajSymP 0 = 3 ∧ transitionVisitCount trajSymP 1 = 3 ∧
      transitionPairCount trajSymP 0 0 = 2 ∧ transitionPairCount trajSymP 0 1 = 1 ∧
      transitionPairCount trajSymP 1 0 = 1 ∧ transitionPairCount trajSymP 1 1 = 2 := by
  simp only [transitionVisitCount_def, transitionPairCount_def, trajSymP, Fin.sum_univ_six]
  decide

private lemma trajSymQ_counts :
    transitionVisitCount trajSymQ 0 = 3 ∧ transitionVisitCount trajSymQ 1 = 3 ∧
      transitionPairCount trajSymQ 0 0 = 1 ∧ transitionPairCount trajSymQ 0 1 = 2 ∧
      transitionPairCount trajSymQ 1 0 = 2 ∧ transitionPairCount trajSymQ 1 1 = 1 := by
  simp only [transitionVisitCount_def, transitionPairCount_def, trajSymQ, Fin.sum_univ_six]
  decide

private lemma ne_of_mul_exp_ne {a b m r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : m * a = Real.log r₁) (hb : m * b = Real.log r₂) (hne : r₁ ≠ r₂) : a ≠ b := by
  intro hab
  have hexp := congrArg Real.exp (ha.symm.trans ((congrArg (m * ·) hab).trans hb))
  rw [Real.exp_log hr₁, Real.exp_log hr₂] at hexp
  exact hne hexp

private lemma trajSym_empStateFreq_eq : empStateFreq trajSymQ = empStateFreq trajSymP := by
  ext s
  rcases trajSymP_counts with ⟨hp0, hp1, -⟩
  rcases trajSymQ_counts with ⟨hq0, hq1, -⟩
  fin_cases s <;> simp [empStateFreq_apply, hp0, hp1, hq0, hq1]

private lemma trajSym_pool_and_concat_vals :
    (6 : ℝ) * pooledCondLogLikRatio trajSymP trajSymQ trajSymP =
        Real.log (531441 / 1048576) ∧
      (6 : ℝ) * concatCondLogLikRatio trajSymP trajSymQ trajSymP =
        Real.log (19683 / 50000) := by
  rcases trajSymP_counts with ⟨hp0, hp1, hp00, hp01, hp10, hp11⟩
  rcases trajSymQ_counts with ⟨hq0, hq1, hq00, hq01, hq10, hq11⟩
  have hlog2_4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog12 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
  have hlog23 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog13 : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  constructor
  · rw [pooledCondLogLikRatio_def, pooledCondTransitionLogLik_def, pooledCondTransitionLogLik_def]
    simp only [condTransitionLogLik_def, Fin.sum_univ_two, empTransitionMatrix_apply,
      pooledEmpTransitionMatrix_apply, hp0, hp1, hp00, hp01, hp10, hp11,
      hq0, hq1, hq00, hq01, hq10, hq11]
    norm_num
    have hrhs : Real.log ((531441 : ℝ) / 1048576) = 12 * Real.log 3 - 20 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (531441 : ℝ) = (3 : ℝ) ^ 12 by norm_num,
        show (1048576 : ℝ) = (2 : ℝ) ^ 20 by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog12, hlog23, hlog13, hrhs]; ring
  · have hcPP00 : transitionPairCount (seqConcat trajSymP trajSymP) 0 0 = 5 := by
      rw [transitionPairCount_seqConcat, hp00]; decide
    have hcPP01 : transitionPairCount (seqConcat trajSymP trajSymP) 0 1 = 2 := by
      rw [transitionPairCount_seqConcat, hp01]; decide
    have hcPP10 : transitionPairCount (seqConcat trajSymP trajSymP) 1 0 = 2 := by
      rw [transitionPairCount_seqConcat, hp10]; decide
    have hcPP11 : transitionPairCount (seqConcat trajSymP trajSymP) 1 1 = 4 := by
      rw [transitionPairCount_seqConcat, hp11]; decide
    have hvPP0 : transitionVisitCount (seqConcat trajSymP trajSymP) 0 = 7 := by
      rw [← sum_transitionPairCount_eq_transitionVisitCount, Fin.sum_univ_two, hcPP00, hcPP01]
    have hvPP1 : transitionVisitCount (seqConcat trajSymP trajSymP) 1 = 6 := by
      rw [← sum_transitionPairCount_eq_transitionVisitCount, Fin.sum_univ_two, hcPP10, hcPP11]
    have hcQP00 : transitionPairCount (seqConcat trajSymQ trajSymP) 0 0 = 4 := by
      rw [transitionPairCount_seqConcat, hq00, hp00]; decide
    have hcQP01 : transitionPairCount (seqConcat trajSymQ trajSymP) 0 1 = 3 := by
      rw [transitionPairCount_seqConcat, hq01, hp01]; decide
    have hcQP10 : transitionPairCount (seqConcat trajSymQ trajSymP) 1 0 = 3 := by
      rw [transitionPairCount_seqConcat, hq10, hp10]; decide
    have hcQP11 : transitionPairCount (seqConcat trajSymQ trajSymP) 1 1 = 3 := by
      rw [transitionPairCount_seqConcat, hq11, hp11]; decide
    have hvQP0 : transitionVisitCount (seqConcat trajSymQ trajSymP) 0 = 7 := by
      rw [← sum_transitionPairCount_eq_transitionVisitCount, Fin.sum_univ_two, hcQP00, hcQP01]
    have hvQP1 : transitionVisitCount (seqConcat trajSymQ trajSymP) 1 = 6 := by
      rw [← sum_transitionPairCount_eq_transitionVisitCount, Fin.sum_univ_two, hcQP10, hcQP11]
    have hrhs : Real.log ((19683 : ℝ) / 50000) =
        9 * Real.log 3 - 4 * Real.log 2 - 5 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (19683 : ℝ) = (3 : ℝ) ^ 9 by norm_num,
        show (50000 : ℝ) = (2 : ℝ) ^ 4 * (5 : ℝ) ^ 5 by norm_num,
        Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hrhs, concatCondLogLikRatio_def]
    simp only [condTransitionLogLik_def, Fin.sum_univ_two, empTransitionMatrix_apply,
      hp0, hp1, hp00, hp01, hp10, hp11, hq0, hq1, hq00, hq01, hq10, hq11,
      hcPP00, hcPP01, hcPP10, hcPP11, hvPP0, hvPP1, hcQP00, hcQP01, hcQP10, hcQP11, hvQP0, hvQP1]
    norm_num
    rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
      hlog12, hlog23, hlog13, hlog2_4]
    ring

/-- **Erratum counterexample (i) for Proposition 3.4 (`prop:GJS-n-as-LLR`)**: on `Fin 2`, even for
closed-cycle trajectories whose empirical transition matrices are strictly positive and share the
same uniform stationary/empirical distribution `π = (1/2, 1/2)`, Section 2's normalized `deltaGJS`
differs from `pooledCondLogLikRatio` (and from `-pooledCondLogLikRatio`) by the factor `1 + α`. -/
theorem errata_prop_llr_normalization_counterexample :
    ∃ (N n : ℕ) (aP aQ : Fin (N + 1) → Fin 2) (aT : Fin (n + 1) → Fin 2),
      0 < N ∧ 0 < n ∧
      (∀ s s', 0 < empTransitionMatrix aP s s') ∧
      (∀ s s', 0 < empTransitionMatrix aQ s s') ∧
      (∀ s s', 0 < empTransitionMatrix aT s s') ∧
      empStateFreq aP = empStateFreq aT ∧
      empStateFreq aQ = empStateFreq aT ∧
      IsProbDist (empStateFreq aT) ∧
      IsStationaryMeasure (empTransitionMatrix aP) (empStateFreq aT) ∧
      IsStationaryMeasure (empTransitionMatrix aQ) (empStateFreq aT) ∧
      IsStationaryMeasure (empTransitionMatrix aT) (empStateFreq aT) ∧
      deltaGJS (empTransitionMatrix aP) (empTransitionMatrix aQ) (empTransitionMatrix aT)
        ((N : ℝ) / (n : ℝ)) (empStateFreq aT) (empStateFreq aT) ≠
        pooledCondLogLikRatio aP aQ aT ∧
      deltaGJS (empTransitionMatrix aP) (empTransitionMatrix aQ) (empTransitionMatrix aT)
        ((N : ℝ) / (n : ℝ)) (empStateFreq aT) (empStateFreq aT) ≠
        -pooledCondLogLikRatio aP aQ aT := by
  have hposP : ∀ s s', 0 < empTransitionMatrix trajSymP s s' := by
    rcases trajSymP_counts with ⟨hv0, hv1, hp00, hp01, hp10, hp11⟩
    intro s s'; fin_cases s <;> fin_cases s' <;>
      simp [empTransitionMatrix_apply, hv0, hv1, hp00, hp01, hp10, hp11]
  have hposQ : ∀ s s', 0 < empTransitionMatrix trajSymQ s s' := by
    rcases trajSymQ_counts with ⟨hv0, hv1, hp00, hp01, hp10, hp11⟩
    intro s s'; fin_cases s <;> fin_cases s' <;>
      simp [empTransitionMatrix_apply, hv0, hv1, hp00, hp01, hp10, hp11]
  have hpool := trajSym_pool_and_concat_vals.1
  have hrel := pooledCondLogLikRatio_eq_one_add_mul_deltaGJS (by decide) (by decide)
    rfl trajSym_empStateFreq_eq
  have hpool_ne0 : pooledCondLogLikRatio trajSymP trajSymQ trajSymP ≠ 0 :=
    ne_of_mul_exp_ne (by norm_num) zero_lt_one hpool (by simp) (by norm_num)
  have h1α : (1 : ℝ) + ((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 2 := by norm_num
  rw [h1α] at hrel
  refine ⟨6, 6, trajSymP, trajSymQ, trajSymP, by decide, by decide, hposP, hposQ, hposP, rfl,
    trajSym_empStateFreq_eq, isProbDist_empStateFreq (by decide) trajSymP,
    isStationaryMeasure_empTransitionMatrix_of_cycle (by decide) rfl,
    trajSym_empStateFreq_eq ▸ isStationaryMeasure_empTransitionMatrix_of_cycle (by decide) rfl,
    isStationaryMeasure_empTransitionMatrix_of_cycle (by decide) rfl,
    fun h ↦ hpool_ne0 (by linarith), fun h ↦ hpool_ne0 (by linarith)⟩

/-- **Erratum counterexample (ii) for Proposition 3.4 (`prop:GJS-n-as-LLR`)**: on `Fin 2`,
(1) literal trajectory concatenation `seqConcat` adds the boundary transition `(a^P_N, a^T_1)`,
causing `empTransitionMatrix (seqConcat aP aT) ≠ pooledEmpTransitionMatrix aP aT` and causing
`concatCondLogLikRatio` to differ from both `deltaGJSUnnorm` and `deltaGJS`; and
(2) including the stationary initial-state factor `log π(a₁)` in `stationarySeqLogLik` causes the
empirical Markov model `(empTransitionMatrix a, π_emp)` to fail to maximize stationary sequence
log-likelihood over stationary Markov models on `Fin 2`. -/
theorem errata_prop_llr_boundary_counterexample :
    (∃ (N n : ℕ) (aP aQ : Fin (N + 1) → Fin 2) (aT : Fin (n + 1) → Fin 2),
      0 < N ∧ 0 < n ∧
      empStateFreq aP = empStateFreq aT ∧ empStateFreq aQ = empStateFreq aT ∧
      empTransitionMatrix (seqConcat aP aT) ≠ pooledEmpTransitionMatrix aP aT ∧
      concatCondLogLikRatio aP aQ aT ≠
        deltaGJSUnnorm (empTransitionMatrix aP) (empTransitionMatrix aQ) (empTransitionMatrix aT)
          ((N : ℝ) / (n : ℝ)) (empStateFreq aT) (empStateFreq aT) ∧
      concatCondLogLikRatio aP aQ aT ≠
        deltaGJS (empTransitionMatrix aP) (empTransitionMatrix aQ) (empTransitionMatrix aT)
          ((N : ℝ) / (n : ℝ)) (empStateFreq aT) (empStateFreq aT)) ∧
    (∃ (N : ℕ) (a : Fin (N + 1) → Fin 2) (π_emp : Fin 2 → ℝ)
        (M : Matrix (Fin 2) (Fin 2) ℝ) (π_M : Fin 2 → ℝ),
      0 < N ∧
      IsStochasticMatrix (empTransitionMatrix a) ∧
      IsProbDist π_emp ∧ IsStationaryMeasure (empTransitionMatrix a) π_emp ∧
      IsStochasticMatrix M ∧ IsProbDist π_M ∧ IsStationaryMeasure M π_M ∧
      stationarySeqLogLik (empTransitionMatrix a) π_emp a < stationarySeqLogLik M π_M a) := by
  constructor
  · rcases trajSym_pool_and_concat_vals with ⟨hpool, hconcat⟩
    have hrel := pooledCondLogLikRatio_eq_one_add_mul_deltaGJS (by decide) (by decide)
      rfl trajSym_empStateFreq_eq
    have hdelta : (12 : ℝ) * deltaGJS (empTransitionMatrix trajSymP)
        (empTransitionMatrix trajSymQ) (empTransitionMatrix trajSymP)
        (((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) (empStateFreq trajSymP) (empStateFreq trajSymP) =
        Real.log (531441 / 1048576) := by
      have h1α : (1 : ℝ) + ((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 2 := by norm_num
      rw [h1α] at hrel; linarith
    have hconcat12 : (12 : ℝ) * concatCondLogLikRatio trajSymP trajSymQ trajSymP =
        Real.log ((19683 / 50000 : ℝ) ^ 2) := by
      rw [Real.log_pow]; push_cast; linarith
    refine ⟨6, 6, trajSymP, trajSymQ, trajSymP, by decide, by decide, rfl,
      trajSym_empStateFreq_eq, ?_, ?_, ?_⟩
    · intro hmat
      have h00 := congrFun (congrFun hmat 0) 0
      rcases trajSymP_counts with ⟨hp0, -, hp00, hp01, -⟩
      have hcp00 : transitionPairCount (seqConcat trajSymP trajSymP) 0 0 = 5 := by
        rw [transitionPairCount_seqConcat, hp00]; decide
      have hcp01 : transitionPairCount (seqConcat trajSymP trajSymP) 0 1 = 2 := by
        rw [transitionPairCount_seqConcat, hp01]; decide
      have hcv0 : transitionVisitCount (seqConcat trajSymP trajSymP) 0 = 7 := by
        rw [← sum_transitionPairCount_eq_transitionVisitCount, Fin.sum_univ_two, hcp00, hcp01]
      simp [empTransitionMatrix_apply, pooledEmpTransitionMatrix_apply, hcp00, hcv0, hp00, hp0]
        at h00
      norm_num at h00
    · rw [← pooledCondLogLikRatio_eq_deltaGJSUnnorm (by decide) (by decide) rfl
        trajSym_empStateFreq_eq]
      exact ne_of_mul_exp_ne (by norm_num) (by norm_num) hconcat hpool (by norm_num)
    · exact ne_of_mul_exp_ne (by positivity) (by norm_num) hconcat12 hdelta (by norm_num)
  · let π_emp : Fin 2 → ℝ := ![3 / 7, 4 / 7]
    let M : Matrix (Fin 2) (Fin 2) ℝ := ![![2 / 5, 3 / 5], ![1 / 2, 1 / 2]]
    let π_M : Fin 2 → ℝ := ![5 / 11, 6 / 11]
    have hopen : transitionVisitCount trajOpen 0 = 3 ∧ transitionVisitCount trajOpen 1 = 2 ∧
        transitionPairCount trajOpen 0 0 = 1 ∧ transitionPairCount trajOpen 0 1 = 2 ∧
        transitionPairCount trajOpen 1 0 = 1 ∧ transitionPairCount trajOpen 1 1 = 1 := by
      simp only [transitionVisitCount_def, transitionPairCount_def, trajOpen, Fin.sum_univ_five]
      decide
    rcases hopen with ⟨hv0, hv1, hp00, hp01, hp10, hp11⟩
    refine ⟨5, trajOpen, π_emp, M, π_M, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isStochasticMatrix_iff]
      refine ⟨fun x y ↦ empTransitionMatrix_nonneg trajOpen x y, fun x ↦ ?_⟩
      fin_cases x
      · exact empTransitionMatrix_row_sum_of_pos trajOpen (by simp [hv0])
      · exact empTransitionMatrix_row_sum_of_pos trajOpen (by simp [hv1])
    · rw [isProbDist_iff]
      refine ⟨fun x ↦ by fin_cases x <;> norm_num [π_emp], ?_⟩
      simp [Fin.sum_univ_two, π_emp]; norm_num
    · rw [isStationaryMeasure_iff]
      ext s'
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      fin_cases s' <;>
        simp [empTransitionMatrix_apply, hv0, hv1, hp00, hp01, hp10, hp11, π_emp] <;> norm_num
    · rw [isStochasticMatrix_iff]
      refine ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [M], fun x ↦ ?_⟩
      fin_cases x <;> simp [Fin.sum_univ_two, M] <;> norm_num
    · rw [isProbDist_iff]
      refine ⟨fun x ↦ by fin_cases x <;> norm_num [π_M], ?_⟩
      simp [Fin.sum_univ_two, π_M]; norm_num
    · rw [isStationaryMeasure_iff]
      ext s'
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      fin_cases s' <;> simp [M, π_M] <;> norm_num
    · have hemp_val : stationarySeqLogLik (empTransitionMatrix trajOpen) π_emp trajOpen =
          Real.log (1 / 63) := by
        rw [stationarySeqLogLik_def, condTransitionLogLik_def]
        simp only [Fin.sum_univ_two, empTransitionMatrix_apply, hv0, hv1, hp00, hp01, hp10, hp11]
        have h0 : π_emp (trajOpen 0) = 3 / 7 := rfl
        rw [h0]
        norm_num
        rw [Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_one,
          show (63 : ℝ) = (3 : ℝ) ^ 2 * 7 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      have hM_val : stationarySeqLogLik M π_M trajOpen = Real.log (9 / 550) := by
        rw [stationarySeqLogLik_def, condTransitionLogLik_def]
        simp only [Fin.sum_univ_two, hp00, hp01, hp10, hp11]
        have h0 : π_M (trajOpen 0) = 5 / 11 := rfl
        have hm00 : M 0 0 = 2 / 5 := rfl
        have hm01 : M 0 1 = 3 / 5 := rfl
        have hm10 : M 1 0 = 1 / 2 := rfl
        have hm11 : M 1 1 = 1 / 2 := rfl
        rw [h0, hm00, hm01, hm10, hm11]
        norm_num
        rw [Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_one,
          show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num,
          show (550 : ℝ) = 2 * (5 : ℝ) ^ 2 * 11 by norm_num,
          Real.log_pow, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      rw [hemp_val, hM_val]
      exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Erratum counterexample (iii) for Proposition 3.4 (`prop:GJS-n-as-LLR`)**: on `Fin 2`,
when `empStateFreq aQ ≠ empStateFreq aT`, the stationary distribution `π_mix` of the unweighted
row mixture `M̂_{α2}` differs from both `empStateFreq aQ` and `empStateFreq aT`, the pooled
empirical transition matrix `pooledEmpTransitionMatrix aQ aT` differs from `M̂_{α2}`, and
`pooledCondLogLikRatio aP aQ aT` differs from both `deltaGJSUnnorm` and `deltaGJS` for **every**
choice of probability row-weight vectors `w₁, w₂` (including stationary weights `(π_P, π_Q)`,
`(empStateFreq aT, empStateFreq aT)`, and `(π_α1, π_α2)`). -/
theorem errata_prop_llr_row_weight_counterexample :
    ∃ (N n : ℕ) (aP aQ : Fin (N + 1) → Fin 2) (aT : Fin (n + 1) → Fin 2)
      (π_mix : Fin 2 → ℝ),
      0 < N ∧ 0 < n ∧
      (∀ s s', 0 < empTransitionMatrix aP s s') ∧
      (∀ s s', 0 < empTransitionMatrix aQ s s') ∧
      (∀ s s', 0 < empTransitionMatrix aT s s') ∧
      IsStationaryMeasure (empTransitionMatrix aP) (empStateFreq aP) ∧
      IsStationaryMeasure (empTransitionMatrix aQ) (empStateFreq aQ) ∧
      IsStationaryMeasure (empTransitionMatrix aT) (empStateFreq aT) ∧
      IsProbDist π_mix ∧
      IsStationaryMeasure
        (Matrix.of fun s s' ↦ gjsMixture (fun x ↦ empTransitionMatrix aQ s x)
          (fun x ↦ empTransitionMatrix aT s x) ((N : ℝ) / (n : ℝ)) s') π_mix ∧
      π_mix ≠ empStateFreq aQ ∧ π_mix ≠ empStateFreq aT ∧
      pooledEmpTransitionMatrix aQ aT ≠
        (Matrix.of fun s s' ↦ gjsMixture (fun x ↦ empTransitionMatrix aQ s x)
          (fun x ↦ empTransitionMatrix aT s x) ((N : ℝ) / (n : ℝ)) s') ∧
      (∀ w₁ w₂ : Fin 2 → ℝ, IsProbDist w₁ → IsProbDist w₂ →
        pooledCondLogLikRatio aP aQ aT ≠
          deltaGJSUnnorm (empTransitionMatrix aP) (empTransitionMatrix aQ)
            (empTransitionMatrix aT) ((N : ℝ) / (n : ℝ)) w₁ w₂ ∧
        pooledCondLogLikRatio aP aQ aT ≠
          deltaGJS (empTransitionMatrix aP) (empTransitionMatrix aQ) (empTransitionMatrix aT)
            ((N : ℝ) / (n : ℝ)) w₁ w₂) := by
  have haP : transitionVisitCount trajAsymP 0 = 4 ∧ transitionVisitCount trajAsymP 1 = 2 ∧
      transitionPairCount trajAsymP 0 0 = 3 ∧ transitionPairCount trajAsymP 0 1 = 1 ∧
      transitionPairCount trajAsymP 1 0 = 1 ∧ transitionPairCount trajAsymP 1 1 = 1 := by
    simp only [transitionVisitCount_def, transitionPairCount_def, trajAsymP, Fin.sum_univ_six]
    decide
  have haQ : transitionVisitCount trajAsymQ 0 = 2 ∧ transitionVisitCount trajAsymQ 1 = 4 ∧
      transitionPairCount trajAsymQ 0 0 = 1 ∧ transitionPairCount trajAsymQ 0 1 = 1 ∧
      transitionPairCount trajAsymQ 1 0 = 1 ∧ transitionPairCount trajAsymQ 1 1 = 3 := by
    simp only [transitionVisitCount_def, transitionPairCount_def, trajAsymQ, Fin.sum_univ_six]
    decide
  rcases haP with ⟨hp0, hp1, hp00, hp01, hp10, hp11⟩
  rcases haQ with ⟨hq0, hq1, hq00, hq01, hq10, hq11⟩
  have hposP : ∀ s s', 0 < empTransitionMatrix trajAsymP s s' := by
    intro s s'; fin_cases s <;> fin_cases s' <;>
      simp [empTransitionMatrix_apply, hp0, hp1, hp00, hp01, hp10, hp11]
  have hposQ : ∀ s s', 0 < empTransitionMatrix trajAsymQ s s' := by
    intro s s'; fin_cases s <;> fin_cases s' <;>
      simp [empTransitionMatrix_apply, hq0, hq1, hq00, hq01, hq10, hq11]
  let π_mix : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  refine ⟨6, 6, trajAsymP, trajAsymQ, trajAsymP, π_mix, by decide, by decide, hposP, hposQ, hposP,
    isStationaryMeasure_empTransitionMatrix_of_cycle (by decide) rfl,
    isStationaryMeasure_empTransitionMatrix_of_cycle (by decide) rfl,
    isStationaryMeasure_empTransitionMatrix_of_cycle (by decide) rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun x ↦ by fin_cases x <;> norm_num [π_mix], ?_⟩
    simp [Fin.sum_univ_two, π_mix]; norm_num
  · rw [isStationaryMeasure_iff]
    ext s'
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    fin_cases s' <;>
      simp [gjsMixture_apply, gjsWeight_apply, empTransitionMatrix_apply,
        hp0, hp1, hp00, hp01, hp10, hp11, hq0, hq1, hq00, hq01, hq10, hq11, π_mix] <;>
      norm_num
  · intro heq
    have h0 := congrFun heq 0
    simp [π_mix, empStateFreq_apply, hq0] at h0; norm_num at h0
  · intro heq
    have h0 := congrFun heq 0
    simp [π_mix, empStateFreq_apply, hp0] at h0; norm_num at h0
  · intro hmat
    have h00 := congrFun (congrFun hmat 0) 0
    change pooledEmpTransitionMatrix trajAsymQ trajAsymP 0 0 =
      gjsMixture (fun x ↦ empTransitionMatrix trajAsymQ 0 x)
        (fun x ↦ empTransitionMatrix trajAsymP 0 x) (((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) 0 at h00
    simp [pooledEmpTransitionMatrix_apply, gjsMixture_apply, gjsWeight_apply,
      empTransitionMatrix_apply, hp0, hp00, hq0, hq00] at h00
    norm_num at h00
  · intro w₁ w₂ _ hw₂
    have hpool_val : (12 : ℝ) * pooledCondLogLikRatio trajAsymP trajAsymQ trajAsymP =
        Real.log ((2 : ℝ) ^ 56 / (3 : ℝ) ^ 36) := by
      have hrhs : Real.log ((2 : ℝ) ^ 56 / (3 : ℝ) ^ 36) =
          56 * Real.log 2 - 36 * Real.log 3 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [hrhs, pooledCondLogLikRatio_def, pooledCondTransitionLogLik_def,
        pooledCondTransitionLogLik_def]
      simp only [condTransitionLogLik_def, Fin.sum_univ_two, empTransitionMatrix_apply,
        pooledEmpTransitionMatrix_apply, hp0, hp1, hp00, hp01, hp10, hp11,
        hq0, hq1, hq00, hq01, hq10, hq11]
      norm_num
      rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
        Real.log_div one_ne_zero (by norm_num : (4 : ℝ) ≠ 0),
        Real.log_div one_ne_zero two_ne_zero,
        Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
        Real.log_div one_ne_zero (by norm_num : (3 : ℝ) ≠ 0), Real.log_one,
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have hrow_eq (s : Fin 2) :
        gjsUnnorm (fun a ↦ empTransitionMatrix trajAsymQ s a)
          (fun a ↦ empTransitionMatrix trajAsymP s a) (((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) =
        (1 / 4 : ℝ) * Real.log (4096 / 3125) := by
      have hrhs : Real.log ((4096 : ℝ) / 3125) = 12 * Real.log 2 - 5 * Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4096 : ℝ) = (2 : ℝ) ^ 12 by norm_num,
          show (3125 : ℝ) = (5 : ℝ) ^ 5 by norm_num, Real.log_pow, Real.log_pow]
        push_cast; ring
      have hlog45 : Real.log ((4 : ℝ) / 5) = 2 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have hlog43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have hlog65 : Real.log ((6 : ℝ) / 5) = Real.log 2 + Real.log 3 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have hlog23 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
        Real.log_div (by norm_num) (by norm_num)
      fin_cases s
      · rw [Fin.zero_eta, gjsUnnorm_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
        simp only [Fin.sum_univ_two, gjsMixture_apply, gjsWeight_apply, empTransitionMatrix_apply,
          hp0, hq0, hp00, hp01, hq00, hq01]
        norm_num
        rw [hlog45, hlog43, hlog65, hlog23, hrhs]; ring
      · rw [Fin.mk_one, gjsUnnorm_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
        simp only [Fin.sum_univ_two, gjsMixture_apply, gjsWeight_apply, empTransitionMatrix_apply,
          hp1, hq1, hp10, hp11, hq10, hq11]
        norm_num
        rw [hlog45, hlog43, hlog65, hlog23, hrhs]; ring
    have hw₂_sum : w₂ 0 + w₂ 1 = 1 := by simpa [Fin.sum_univ_two] using hw₂.sum_eq_one
    have hunnorm_val : (12 : ℝ) * deltaGJSUnnorm (empTransitionMatrix trajAsymP)
        (empTransitionMatrix trajAsymQ) (empTransitionMatrix trajAsymP)
        (((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) w₁ w₂ =
        Real.log ((5 : ℝ) ^ 15 / (2 : ℝ) ^ 36) := by
      rw [deltaGJSUnnorm_def, markovGJSUnnorm_def, markovGJSUnnorm_def]
      simp only [gjsUnnorm_self, mul_zero, Finset.sum_const_zero, zero_sub, Fin.sum_univ_two]
      rw [hrow_eq 0, hrow_eq 1,
        show (12 : ℝ) * -(w₂ 0 * ((1 / 4 : ℝ) * Real.log (4096 / 3125)) +
            w₂ 1 * ((1 / 4 : ℝ) * Real.log (4096 / 3125))) =
          -(3 : ℝ) * ((w₂ 0 + w₂ 1) * Real.log (4096 / 3125)) by ring,
        hw₂_sum, one_mul,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by positivity) (by positivity),
        show (4096 : ℝ) = (2 : ℝ) ^ 12 by norm_num,
        show (3125 : ℝ) = (5 : ℝ) ^ 5 by norm_num,
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    have hdelta_val : (24 : ℝ) * deltaGJS (empTransitionMatrix trajAsymP)
        (empTransitionMatrix trajAsymQ) (empTransitionMatrix trajAsymP)
        (((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) w₁ w₂ =
        Real.log ((5 : ℝ) ^ 15 / (2 : ℝ) ^ 36) := by
      have hrel := deltaGJSUnnorm_eq_one_add_mul_deltaGJS (empTransitionMatrix trajAsymP)
        (empTransitionMatrix trajAsymQ) (empTransitionMatrix trajAsymP)
        (by norm_num : (1 : ℝ) + ((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) ≠ 0) w₁ w₂
      have h1α : (1 : ℝ) + ((6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = 2 := by norm_num
      rw [h1α] at hrel; linarith
    have hpool_val24 : (24 : ℝ) * pooledCondLogLikRatio trajAsymP trajAsymQ trajAsymP =
        Real.log ((2 : ℝ) ^ 112 / (3 : ℝ) ^ 72) := by
      have hsq : ((2 : ℝ) ^ 56 / (3 : ℝ) ^ 36) ^ 2 = (2 : ℝ) ^ 112 / (3 : ℝ) ^ 72 := by ring
      have hmul : (24 : ℝ) * pooledCondLogLikRatio trajAsymP trajAsymQ trajAsymP =
          ((2 : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ 56 / (3 : ℝ) ^ 36) := by push_cast; linarith
      rw [hmul, ← Real.log_pow, hsq]
    exact ⟨ne_of_mul_exp_ne (by positivity) (by positivity) hpool_val hunnorm_val (by norm_num),
      ne_of_mul_exp_ne (by positivity) (by positivity) hpool_val24 hdelta_val (by norm_num)⟩

end PropositionLLRErrata

section GJSTaylorExpansion

variable {X : Type*}

/-- Left GJS information density `ι₁(x | p₁, p₂, α) = log ((1 + α) p₁(x) / (α p₁(x) + p₂(x)))`
(Lemma D.11, `example_paper.tex:L1799`). -/
noncomputable def gjsInfoDensityLeft (p₁ p₂ : X → ℝ) (α : ℝ) (x : X) : ℝ :=
  Real.log ((1 + α) * p₁ x / (α * p₁ x + p₂ x))

theorem gjsInfoDensityLeft_def (p₁ p₂ : X → ℝ) (α : ℝ) :
    gjsInfoDensityLeft p₁ p₂ α =
      fun x ↦ Real.log ((1 + α) * p₁ x / (α * p₁ x + p₂ x)) := by rfl

@[simp]
theorem gjsInfoDensityLeft_apply (p₁ p₂ : X → ℝ) (α : ℝ) (x : X) :
    gjsInfoDensityLeft p₁ p₂ α x = Real.log ((1 + α) * p₁ x / (α * p₁ x + p₂ x)) := by rfl

/-- Right GJS information density `ι₂(x | p₁, p₂, α) = log ((1 + α) p₂(x) / (α p₁(x) + p₂(x)))`
(Lemma D.11, `example_paper.tex:L1800`). -/
noncomputable def gjsInfoDensityRight (p₁ p₂ : X → ℝ) (α : ℝ) (x : X) : ℝ :=
  Real.log ((1 + α) * p₂ x / (α * p₁ x + p₂ x))

theorem gjsInfoDensityRight_def (p₁ p₂ : X → ℝ) (α : ℝ) :
    gjsInfoDensityRight p₁ p₂ α =
      fun x ↦ Real.log ((1 + α) * p₂ x / (α * p₁ x + p₂ x)) := by rfl

@[simp]
theorem gjsInfoDensityRight_apply (p₁ p₂ : X → ℝ) (α : ℝ) (x : X) :
    gjsInfoDensityRight p₁ p₂ α x = Real.log ((1 + α) * p₂ x / (α * p₁ x + p₂ x)) := by rfl

theorem gjsInfoDensityLeft_self {p : X → ℝ} {α : ℝ} {x : X} (hα : 1 + α ≠ 0) (hp : p x ≠ 0) :
    gjsInfoDensityLeft p p α x = 0 := by
  rw [gjsInfoDensityLeft_apply, show α * p x + p x = (1 + α) * p x by ring,
    div_self (mul_ne_zero hα hp), Real.log_one]

theorem gjsInfoDensityRight_self {p : X → ℝ} {α : ℝ} {x : X} (hα : 1 + α ≠ 0) (hp : p x ≠ 0) :
    gjsInfoDensityRight p p α x = 0 := by
  rw [gjsInfoDensityRight_apply, show α * p x + p x = (1 + α) * p x by ring,
    div_self (mul_ne_zero hα hp), Real.log_one]

theorem gjsUnnorm_eq_sum_infoDensity [Fintype X] (p₁ p₂ : X → ℝ) {α : ℝ} (hα : 1 + α ≠ 0) :
    gjsUnnorm p₁ p₂ α =
      ∑ x : X, (α * p₁ x * gjsInfoDensityLeft p₁ p₂ α x +
        p₂ x * gjsInfoDensityRight p₁ p₂ α x) := by
  rw [gjsUnnorm_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hm : gjsMixture p₁ p₂ α x = (α * p₁ x + p₂ x) / (1 + α) := by
    rw [gjsMixture_apply, one_sub_gjsWeight hα, gjsWeight_apply]; field_simp [hα]
  rw [hm, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm (p₁ x), mul_comm (p₂ x),
    gjsInfoDensityLeft_apply, gjsInfoDensityRight_apply]
  ring_nf

theorem gjsDiv_eq_sum_infoDensity [Fintype X] (p₁ p₂ : X → ℝ) {α : ℝ} (hα : 1 + α ≠ 0) :
    gjsDiv p₁ p₂ α =
      (α / (1 + α)) * ∑ x : X, p₁ x * gjsInfoDensityLeft p₁ p₂ α x +
        (1 / (1 + α)) * ∑ x : X, p₂ x * gjsInfoDensityRight p₁ p₂ α x := by
  have h := gjsUnnorm_eq_one_add_mul_gjsDiv p₁ p₂ hα
  rw [gjsUnnorm_eq_sum_infoDensity p₁ p₂ hα, Finset.sum_add_distrib] at h
  have h1 : ∑ x : X, α * p₁ x * gjsInfoDensityLeft p₁ p₂ α x =
      α * ∑ x : X, p₁ x * gjsInfoDensityLeft p₁ p₂ α x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1] at h
  field_simp [hα] at h ⊢
  linarith

/-- Continuous linear map giving the exact Fréchet derivative of `gjsUnnorm` with respect to
`(p₁, p₂) : (X → ℝ) × (X → ℝ)`. -/
noncomputable def gjsUnnormFDeriv [Fintype X] (p₁ p₂ : X → ℝ) (α : ℝ) :
    ((X → ℝ) × (X → ℝ)) →L[ℝ] ℝ :=
  ∑ x : X,
    ((α * gjsInfoDensityLeft p₁ p₂ α x) •
        ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ))) +
      (gjsInfoDensityRight p₁ p₂ α x) •
        ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ))))

theorem gjsUnnormFDeriv_def [Fintype X] (p₁ p₂ : X → ℝ) (α : ℝ) :
    gjsUnnormFDeriv p₁ p₂ α =
      ∑ x : X,
        ((α * gjsInfoDensityLeft p₁ p₂ α x) •
            ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ))) +
          (gjsInfoDensityRight p₁ p₂ α x) •
            ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ)))) := by
  rfl

@[simp]
theorem gjsUnnormFDeriv_apply [Fintype X] (p₁ p₂ : X → ℝ) (α : ℝ) (d : (X → ℝ) × (X → ℝ)) :
    gjsUnnormFDeriv p₁ p₂ α d =
      α * ∑ x : X, d.1 x * gjsInfoDensityLeft p₁ p₂ α x +
        ∑ x : X, d.2 x * gjsInfoDensityRight p₁ p₂ α x := by
  rw [gjsUnnormFDeriv_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Continuous linear map giving the exact Fréchet derivative of Section 2's normalized `gjsDiv`
with respect to `(p₁, p₂) : (X → ℝ) × (X → ℝ)`. -/
noncomputable def gjsDivFDeriv [Fintype X] (p₁ p₂ : X → ℝ) (α : ℝ) :
    ((X → ℝ) × (X → ℝ)) →L[ℝ] ℝ :=
  (1 / (1 + α)) • gjsUnnormFDeriv p₁ p₂ α

theorem gjsDivFDeriv_def [Fintype X] (p₁ p₂ : X → ℝ) (α : ℝ) :
    gjsDivFDeriv p₁ p₂ α = (1 / (1 + α)) • gjsUnnormFDeriv p₁ p₂ α := by rfl

@[simp]
theorem gjsDivFDeriv_apply [Fintype X] (p₁ p₂ : X → ℝ) (α : ℝ) (d : (X → ℝ) × (X → ℝ)) :
    gjsDivFDeriv p₁ p₂ α d =
      (α / (1 + α)) * ∑ x : X, d.1 x * gjsInfoDensityLeft p₁ p₂ α x +
        (1 / (1 + α)) * ∑ x : X, d.2 x * gjsInfoDensityRight p₁ p₂ α x := by
  rw [gjsDivFDeriv_def, smul_apply, gjsUnnormFDeriv_apply, smul_eq_mul]
  ring

private lemma gjsUnnorm_pointwise_taylor_bounds {u₀ v₀ u₁ v₁ α : ℝ}
    (hα : 0 < α) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hu₁ : 0 < u₁) (hv₁ : 0 < v₁) :
    let m₀ := α * u₀ + v₀
    let m₁ := α * u₁ + v₁
    let rem := (α * u₁ * Real.log ((1 + α) * u₁ / m₁) + v₁ * Real.log ((1 + α) * v₁ / m₁)) -
      (α * u₀ * Real.log ((1 + α) * u₀ / m₀) + v₀ * Real.log ((1 + α) * v₀ / m₀)) -
      (α * (u₁ - u₀) * Real.log ((1 + α) * u₀ / m₀) +
        (v₁ - v₀) * Real.log ((1 + α) * v₀ / m₀))
    0 ≤ rem ∧ rem ≤ α * (u₁ - u₀) ^ 2 / u₀ + (v₁ - v₀) ^ 2 / v₀ := by
  intro m₀ m₁ rem
  have h1α : 0 < 1 + α := by linarith
  have hm₀ : 0 < m₀ := by positivity
  have hm₁ : 0 < m₁ := by positivity
  have hrem_eq : rem =
      α * u₁ * Real.log (u₁ / u₀) + v₁ * Real.log (v₁ / v₀) + m₁ * Real.log (m₀ / m₁) := by
    have hlu : Real.log ((1 + α) * u₁ / m₁) - Real.log ((1 + α) * u₀ / m₀) =
        Real.log (u₁ / u₀) + Real.log (m₀ / m₁) := by
      rw [← Real.log_div (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [h1α.ne', hu₀.ne', hm₀.ne', hm₁.ne']
    have hlv : Real.log ((1 + α) * v₁ / m₁) - Real.log ((1 + α) * v₀ / m₀) =
        Real.log (v₁ / v₀) + Real.log (m₀ / m₁) := by
      rw [← Real.log_div (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [h1α.ne', hv₀.ne', hm₀.ne', hm₁.ne']
    have halg : rem = α * u₁ * (Real.log ((1 + α) * u₁ / m₁) - Real.log ((1 + α) * u₀ / m₀)) +
        v₁ * (Real.log ((1 + α) * v₁ / m₁) - Real.log ((1 + α) * v₀ / m₀)) := by
      dsimp only [rem]; ring
    rw [halg, hlu, hlv]; dsimp only [m₁]; ring
  constructor
  · have hrem_eq2 : rem =
        -(α * u₁ * Real.log ((u₀ * m₁) / (u₁ * m₀))) -
          v₁ * Real.log ((v₀ * m₁) / (v₁ * m₀)) := by
      rw [hrem_eq]
      have h1 : Real.log ((u₀ * m₁) / (u₁ * m₀)) =
          -(Real.log (u₁ / u₀) + Real.log (m₀ / m₁)) := by
        rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_inv,
          show ((u₁ / u₀) * (m₀ / m₁))⁻¹ = (u₀ * m₁) / (u₁ * m₀) by
            field_simp [hu₀.ne', hu₁.ne', hm₀.ne', hm₁.ne']]
      have h2 : Real.log ((v₀ * m₁) / (v₁ * m₀)) =
          -(Real.log (v₁ / v₀) + Real.log (m₀ / m₁)) := by
        rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_inv,
          show ((v₁ / v₀) * (m₀ / m₁))⁻¹ = (v₀ * m₁) / (v₁ * m₀) by
            field_simp [hv₀.ne', hv₁.ne', hm₀.ne', hm₁.ne']]
      rw [h1, h2]; dsimp only [m₁]; ring
    have hb1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < (u₀ * m₁) / (u₁ * m₀) by positivity))
      (show 0 ≤ α * u₁ by positivity)
    have hb2 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < (v₀ * m₁) / (v₁ * m₀) by positivity)) hv₁.le
    have hs1 : α * u₁ * ((u₀ * m₁) / (u₁ * m₀) - 1) = (α * u₀ * m₁) / m₀ - α * u₁ := by
      field_simp [hu₁.ne', hm₀.ne']
    have hs2 : v₁ * ((v₀ * m₁) / (v₁ * m₀) - 1) = (v₀ * m₁) / m₀ - v₁ := by
      field_simp [hv₁.ne', hm₀.ne']
    have hsum_m : (α * u₀ * m₁) / m₀ + (v₀ * m₁) / m₀ - α * u₁ - v₁ = 0 := by
      dsimp only [m₀, m₁]; field_simp [hm₀.ne']; ring
    linarith [hrem_eq2]
  · rw [hrem_eq]
    have hu_le := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hu₁ hu₀)) (show 0 ≤ α * u₁ by positivity)
    have hv_le := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hv₁ hv₀)) hv₁.le
    have hm_le := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hm₀ hm₁)) hm₁.le
    have hsu : α * u₁ * (u₁ / u₀ - 1) + α * (u₀ - u₁) = α * (u₁ - u₀) ^ 2 / u₀ := by
      field_simp [hu₀.ne']; ring
    have hsv : v₁ * (v₁ / v₀ - 1) + (v₀ - v₁) = (v₁ - v₀) ^ 2 / v₀ := by
      field_simp [hv₀.ne']; ring
    have hsm : m₁ * (m₀ / m₁ - 1) = α * (u₀ - u₁) + (v₀ - v₁) := by
      dsimp only [m₀, m₁]; field_simp [hm₁.ne']; ring
    linarith

/-- **Quantitative second-order Taylor remainder bound for `gjsUnnorm` (Lemma D.11, `GJS-exp`)**:
in any uniform positivity region `p₁ x, p₂ x, pHat₁ x, pHat₂ x ≥ δ > 0`, the unnormalized GJS
first-order Taylor remainder is bounded by `((1 + α) / δ) * (‖pHat₁ - p₁‖₂² + ‖pHat₂ - p₂‖₂²)`. -/
theorem gjsUnnorm_taylor_remainder_bound [Fintype X] {p₁ p₂ pHat₁ pHat₂ : X → ℝ} {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ)
    (hp₁ : ∀ x, δ ≤ p₁ x) (hp₂ : ∀ x, δ ≤ p₂ x)
    (hHat₁ : ∀ x, δ ≤ pHat₁ x) (hHat₂ : ∀ x, δ ≤ pHat₂ x) :
    |gjsUnnorm pHat₁ pHat₂ α - gjsUnnorm p₁ p₂ α -
        (α * ∑ x : X, (pHat₁ x - p₁ x) * gjsInfoDensityLeft p₁ p₂ α x +
          ∑ x : X, (pHat₂ x - p₂ x) * gjsInfoDensityRight p₁ p₂ α x)| ≤
      ((1 + α) / δ) * (∑ x : X, (pHat₁ x - p₁ x) ^ 2 + ∑ x : X, (pHat₂ x - p₂ x) ^ 2) := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [gjsUnnorm_eq_sum_infoDensity pHat₁ pHat₂ h1α, gjsUnnorm_eq_sum_infoDensity p₁ p₂ h1α,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hpt (x : X) := gjsUnnorm_pointwise_taylor_bounds hα
    (lt_of_lt_of_le hδ (hp₁ x)) (lt_of_lt_of_le hδ (hp₂ x))
    (lt_of_lt_of_le hδ (hHat₁ x)) (lt_of_lt_of_le hδ (hHat₂ x))
  have hnn : 0 ≤ ∑ x : X,
      ((α * pHat₁ x * gjsInfoDensityLeft pHat₁ pHat₂ α x +
          pHat₂ x * gjsInfoDensityRight pHat₁ pHat₂ α x) -
        (α * p₁ x * gjsInfoDensityLeft p₁ p₂ α x +
          p₂ x * gjsInfoDensityRight p₁ p₂ α x) -
        (α * ((pHat₁ x - p₁ x) * gjsInfoDensityLeft p₁ p₂ α x) +
          (pHat₂ x - p₂ x) * gjsInfoDensityRight p₁ p₂ α x)) := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    have hx := (hpt x).1
    simp only [gjsInfoDensityLeft_apply, gjsInfoDensityRight_apply] at hx ⊢
    linarith
  rw [abs_of_nonneg hnn]
  calc
    _ ≤ ∑ x : X, (α * (pHat₁ x - p₁ x) ^ 2 / p₁ x + (pHat₂ x - p₂ x) ^ 2 / p₂ x) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx := (hpt x).2
      simp only [gjsInfoDensityLeft_apply, gjsInfoDensityRight_apply] at hx ⊢
      linarith
    _ ≤ ∑ x : X, (((1 + α) / δ) * (pHat₁ x - p₁ x) ^ 2 +
          ((1 + α) / δ) * (pHat₂ x - p₂ x) ^ 2) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hu : α * (pHat₁ x - p₁ x) ^ 2 / p₁ x ≤ ((1 + α) / δ) * (pHat₁ x - p₁ x) ^ 2 := by
        calc
          α * (pHat₁ x - p₁ x) ^ 2 / p₁ x ≤ α * (pHat₁ x - p₁ x) ^ 2 / δ :=
            div_le_div_of_nonneg_left (by positivity) hδ (hp₁ x)
          _ ≤ (1 + α) * (pHat₁ x - p₁ x) ^ 2 / δ :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (pHat₁ x - p₁ x)]) hδ.le
          _ = ((1 + α) / δ) * (pHat₁ x - p₁ x) ^ 2 := by ring
      have hv : (pHat₂ x - p₂ x) ^ 2 / p₂ x ≤ ((1 + α) / δ) * (pHat₂ x - p₂ x) ^ 2 := by
        calc
          (pHat₂ x - p₂ x) ^ 2 / p₂ x ≤ (pHat₂ x - p₂ x) ^ 2 / δ :=
            div_le_div_of_nonneg_left (sq_nonneg _) hδ (hp₂ x)
          _ ≤ (1 + α) * (pHat₂ x - p₂ x) ^ 2 / δ :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (pHat₂ x - p₂ x)]) hδ.le
          _ = ((1 + α) / δ) * (pHat₂ x - p₂ x) ^ 2 := by ring
      linarith
    _ = ((1 + α) / δ) * (∑ x : X, (pHat₁ x - p₁ x) ^ 2 + ∑ x : X, (pHat₂ x - p₂ x) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]

/-- **Quantitative second-order Taylor remainder bound for normalized `gjsDiv` (Lemma D.11)**:
in any uniform positivity region `p₁ x, p₂ x, pHat₁ x, pHat₂ x ≥ δ > 0`, the normalized GJS
first-order Taylor remainder is bounded by `(1 / δ) * (‖pHat₁ - p₁‖₂² + ‖pHat₂ - p₂‖₂²)`. -/
theorem gjsDiv_taylor_remainder_bound [Fintype X] {p₁ p₂ pHat₁ pHat₂ : X → ℝ} {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ)
    (hp₁ : ∀ x, δ ≤ p₁ x) (hp₂ : ∀ x, δ ≤ p₂ x)
    (hHat₁ : ∀ x, δ ≤ pHat₁ x) (hHat₂ : ∀ x, δ ≤ pHat₂ x) :
    |gjsDiv pHat₁ pHat₂ α - gjsDiv p₁ p₂ α -
        ((α / (1 + α)) * ∑ x : X, (pHat₁ x - p₁ x) * gjsInfoDensityLeft p₁ p₂ α x +
          (1 / (1 + α)) * ∑ x : X, (pHat₂ x - p₂ x) * gjsInfoDensityRight p₁ p₂ α x)| ≤
      (1 / δ) * (∑ x : X, (pHat₁ x - p₁ x) ^ 2 + ∑ x : X, (pHat₂ x - p₂ x) ^ 2) := by
  have h1α_pos : 0 < 1 + α := by linarith
  have hscale : gjsDiv pHat₁ pHat₂ α - gjsDiv p₁ p₂ α -
      ((α / (1 + α)) * ∑ x : X, (pHat₁ x - p₁ x) * gjsInfoDensityLeft p₁ p₂ α x +
        (1 / (1 + α)) * ∑ x : X, (pHat₂ x - p₂ x) * gjsInfoDensityRight p₁ p₂ α x) =
      (gjsUnnorm pHat₁ pHat₂ α - gjsUnnorm p₁ p₂ α -
        (α * ∑ x : X, (pHat₁ x - p₁ x) * gjsInfoDensityLeft p₁ p₂ α x +
          ∑ x : X, (pHat₂ x - p₂ x) * gjsInfoDensityRight p₁ p₂ α x)) / (1 + α) := by
    rw [gjsUnnorm_eq_one_add_mul_gjsDiv pHat₁ pHat₂ h1α_pos.ne',
      gjsUnnorm_eq_one_add_mul_gjsDiv p₁ p₂ h1α_pos.ne']
    field_simp [h1α_pos.ne']
  rw [hscale, abs_div, abs_of_pos h1α_pos, div_le_iff₀ h1α_pos]
  calc
    _ ≤ ((1 + α) / δ) * (∑ x : X, (pHat₁ x - p₁ x) ^ 2 + ∑ x : X, (pHat₂ x - p₂ x) ^ 2) :=
      gjsUnnorm_taylor_remainder_bound hα hδ hp₁ hp₂ hHat₁ hHat₂
    _ = (1 / δ) * (∑ x : X, (pHat₁ x - p₁ x) ^ 2 + ∑ x : X, (pHat₂ x - p₂ x) ^ 2) * (1 + α) := by
      ring

/-- **Exact Fréchet derivative of `gjsUnnorm` (Lemma D.11, `GJS-exp`)** at any interior pair
`(p₁, p₂)` with `∀ x, 0 < p₁ x`, `∀ x, 0 < p₂ x`, and `0 < α`. -/
theorem hasFDerivAt_gjsUnnorm [Fintype X] {p₁ p₂ : X → ℝ} {α : ℝ}
    (hα : 0 < α) (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x) :
    HasFDerivAt (fun q : (X → ℝ) × (X → ℝ) ↦ gjsUnnorm q.1 q.2 α)
      (gjsUnnormFDeriv p₁ p₂ α) (p₁, p₂) := by
  by_cases hX : Nonempty X
  · classical
    let vals : Finset ℝ := Finset.univ.image (fun x : X ↦ min (p₁ x) (p₂ x) / 2)
    have hne : vals.Nonempty := ⟨min (p₁ hX.some) (p₂ hX.some) / 2,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let δ : ℝ := vals.min' hne
    have hδ : 0 < δ := by
      rcases Finset.mem_image.mp (Finset.min'_mem vals hne) with ⟨x, -, hx⟩
      change 0 < vals.min' hne
      rw [← hx]
      exact half_pos (lt_min (hp₁ x) (hp₂ x))
    have hle_δ (x : X) : 2 * δ ≤ min (p₁ x) (p₂ x) := by
      have hm : min (p₁ x) (p₂ x) / 2 ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ x)
      linarith [Finset.min'_le vals _ hm]
    have hp₁_δ (x : X) : δ ≤ p₁ x := by linarith [hle_δ x, min_le_left (p₁ x) (p₂ x)]
    have hp₂_δ (x : X) : δ ≤ p₂ x := by linarith [hle_δ x, min_le_right (p₁ x) (p₂ x)]
    have hcoord1 (q : (X → ℝ) × (X → ℝ)) (x : X) : |q.1 x - p₁ x| ≤ ‖q - (p₁, p₂)‖ := by
      have h1 : ‖(q.1 - p₁) x‖ ≤ ‖q.1 - p₁‖ := norm_le_pi_norm (q.1 - p₁) x
      have h2 : ‖(q - (p₁, p₂)).1‖ ≤ ‖q - (p₁, p₂)‖ := le_max_left _ _
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hcoord2 (q : (X → ℝ) × (X → ℝ)) (x : X) : |q.2 x - p₂ x| ≤ ‖q - (p₁, p₂)‖ := by
      have h1 : ‖(q.2 - p₂) x‖ ≤ ‖q.2 - p₂‖ := norm_le_pi_norm (q.2 - p₂) x
      have h2 : ‖(q - (p₁, p₂)).2‖ ≤ ‖q - (p₁, p₂)‖ := le_max_right _ _
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hbigO : (fun q : (X → ℝ) × (X → ℝ) ↦
        gjsUnnorm q.1 q.2 α - gjsUnnorm p₁ p₂ α - gjsUnnormFDeriv p₁ p₂ α (q - (p₁, p₂)))
        =O[𝓝 (p₁, p₂)] fun q ↦ ‖q - (p₁, p₂)‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (((1 + α) / δ) * (2 * Fintype.card X : ℝ)) ?_
      filter_upwards [Metric.ball_mem_nhds (p₁, p₂) hδ] with q hq
      have hq₁_δ (x : X) : δ ≤ q.1 x := by
        linarith [(abs_le.mp ((hcoord1 q x).trans hq.le)).1, hle_δ x, min_le_left (p₁ x) (p₂ x)]
      have hq₂_δ (x : X) : δ ≤ q.2 x := by
        linarith [(abs_le.mp ((hcoord2 q x).trans hq.le)).1, hle_δ x, min_le_right (p₁ x) (p₂ x)]
      have hrem := gjsUnnorm_taylor_remainder_bound hα hδ hp₁_δ hp₂_δ hq₁_δ hq₂_δ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖q - (p₁, p₂)‖),
        gjsUnnormFDeriv_apply]
      simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
      have hc_nn : 0 ≤ (1 + α) / δ := by positivity
      rw [mul_assoc]
      refine hrem.trans (mul_le_mul_of_nonneg_left ?_ hc_nn)
      have hb1 : ∑ x : X, (q.1 x - p₁ x) ^ 2 ≤ (Fintype.card X : ℝ) * ‖q - (p₁, p₂)‖ ^ 2 := by
        calc
          ∑ x : X, (q.1 x - p₁ x) ^ 2 ≤ ∑ _ : X, ‖q - (p₁, p₂)‖ ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ by
              nlinarith [hcoord1 q x, abs_nonneg (q.1 x - p₁ x), sq_abs (q.1 x - p₁ x)]
          _ = (Fintype.card X : ℝ) * ‖q - (p₁, p₂)‖ ^ 2 := by simp
      have hb2 : ∑ x : X, (q.2 x - p₂ x) ^ 2 ≤ (Fintype.card X : ℝ) * ‖q - (p₁, p₂)‖ ^ 2 := by
        calc
          ∑ x : X, (q.2 x - p₂ x) ^ 2 ≤ ∑ _ : X, ‖q - (p₁, p₂)‖ ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ by
              nlinarith [hcoord2 q x, abs_nonneg (q.2 x - p₂ x), sq_abs (q.2 x - p₂ x)]
          _ = (Fintype.card X : ℝ) * ‖q - (p₁, p₂)‖ ^ 2 := by simp
      linarith
    have hrem_fderiv : HasFDerivAt
        (fun q : (X → ℝ) × (X → ℝ) ↦
          gjsUnnorm q.1 q.2 α - gjsUnnorm p₁ p₂ α - gjsUnnormFDeriv p₁ p₂ α (q - (p₁, p₂)))
        (0 : ((X → ℝ) × (X → ℝ)) →L[ℝ] ℝ) (p₁, p₂) := hbigO.hasFDerivAt (by decide)
    have hlin : HasFDerivAt
        (fun q : (X → ℝ) × (X → ℝ) ↦
          gjsUnnorm p₁ p₂ α + gjsUnnormFDeriv p₁ p₂ α (q - (p₁, p₂)))
        (gjsUnnormFDeriv p₁ p₂ α) (p₁, p₂) := by
      have hsub : HasFDerivAt (fun q : (X → ℝ) × (X → ℝ) ↦ q - (p₁, p₂))
          (ContinuousLinearMap.id ℝ ((X → ℝ) × (X → ℝ))) (p₁, p₂) := by
        simpa using (hasFDerivAt_id (p₁, p₂)).sub_const (p₁, p₂)
      simpa using ((gjsUnnormFDeriv p₁ p₂ α).hasFDerivAt.comp (p₁, p₂) hsub).const_add
        (gjsUnnorm p₁ p₂ α)
    convert hrem_fderiv.add hlin using 1
    · ext q; simp [Pi.add_apply]
    · simp
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have hz1 : (fun q : (X → ℝ) × (X → ℝ) ↦ gjsUnnorm q.1 q.2 α) = fun _ ↦ 0 := by
      ext q; simp [gjsUnnorm_def, discreteKLDiv_eq_sum]
    have hz2 : gjsUnnormFDeriv p₁ p₂ α = 0 :=
      ContinuousLinearMap.ext fun d ↦ by simp [gjsUnnormFDeriv_apply]
    rw [hz1, hz2]
    exact hasFDerivAt_const 0 (p₁, p₂)

/-- **Exact Fréchet derivative of Section 2's normalized `gjsDiv` (Lemma D.11, `GJS-exp`)** at any
interior pair `(p₁, p₂)` with `∀ x, 0 < p₁ x`, `∀ x, 0 < p₂ x`, and `0 < α`. -/
theorem hasFDerivAt_gjsDiv [Fintype X] {p₁ p₂ : X → ℝ} {α : ℝ}
    (hα : 0 < α) (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x) :
    HasFDerivAt (fun q : (X → ℝ) × (X → ℝ) ↦ gjsDiv q.1 q.2 α)
      (gjsDivFDeriv p₁ p₂ α) (p₁, p₂) := by
  have h1α : 1 + α ≠ 0 := by linarith
  have heq : (fun q : (X → ℝ) × (X → ℝ) ↦ gjsDiv q.1 q.2 α) =
      fun q ↦ (1 / (1 + α)) • gjsUnnorm q.1 q.2 α := by
    ext q
    rw [gjsUnnorm_eq_one_add_mul_gjsDiv q.1 q.2 h1α, smul_eq_mul]
    field_simp [h1α]
  rw [heq, gjsDivFDeriv_def]
  exact (hasFDerivAt_gjsUnnorm hα hp₁ hp₂).const_smul (1 / (1 + α))

/-- Row-aggregated quadratic Taylor remainder bound for `markovGJS`
(Appendix D.3.3, `example_paper.tex:L1900`). -/
theorem markovGJS_taylor_remainder_bound {k : ℕ} {M₁ M₂ MHat₁ MHat₂ : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hπ : ∀ s, 0 ≤ π s)
    (hM₁ : ∀ s a, δ ≤ M₁ s a) (hM₂ : ∀ s a, δ ≤ M₂ s a)
    (hHat₁ : ∀ s a, δ ≤ MHat₁ s a) (hHat₂ : ∀ s a, δ ≤ MHat₂ s a) :
    |markovGJS MHat₁ MHat₂ α π - markovGJS M₁ M₂ α π -
        ∑ s : Fin k, π s *
          ((α / (1 + α)) *
              ∑ a : Fin k, (MHat₁ s a - M₁ s a) *
                gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a +
            (1 / (1 + α)) *
              ∑ a : Fin k, (MHat₂ s a - M₂ s a) *
                gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a)| ≤
      (1 / δ) * ∑ s : Fin k, π s *
        (∑ a : Fin k, (MHat₁ s a - M₁ s a) ^ 2 + ∑ a : Fin k, (MHat₂ s a - M₂ s a) ^ 2) := by
  rw [markovGJS_def, markovGJS_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  calc
    _ ≤ ∑ s : Fin k, |π s * (gjsDiv (fun a ↦ MHat₁ s a) (fun a ↦ MHat₂ s a) α -
          gjsDiv (fun a ↦ M₁ s a) (fun a ↦ M₂ s a) α -
          ((α / (1 + α)) *
              ∑ a : Fin k, (MHat₁ s a - M₁ s a) *
                gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a +
            (1 / (1 + α)) *
              ∑ a : Fin k, (MHat₂ s a - M₂ s a) *
                gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a))| := by
      refine (le_of_eq ?_).trans (Finset.abs_sum_le_sum_abs _ Finset.univ)
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ ∑ s : Fin k, (1 / δ) * (π s *
          (∑ a : Fin k, (MHat₁ s a - M₁ s a) ^ 2 + ∑ a : Fin k, (MHat₂ s a - M₂ s a) ^ 2)) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hπ s)]
      have hrow := gjsDiv_taylor_remainder_bound hα hδ
        (fun a ↦ hM₁ s a) (fun a ↦ hM₂ s a) (fun a ↦ hHat₁ s a) (fun a ↦ hHat₂ s a)
      linarith [mul_le_mul_of_nonneg_left hrow (hπ s)]

/-- Row-aggregated quadratic Taylor remainder bound for `markovGJSUnnorm`
(Appendix D.3.3, `example_paper.tex:L1900`). -/
theorem markovGJSUnnorm_taylor_remainder_bound {k : ℕ}
    {M₁ M₂ MHat₁ MHat₂ : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hπ : ∀ s, 0 ≤ π s)
    (hM₁ : ∀ s a, δ ≤ M₁ s a) (hM₂ : ∀ s a, δ ≤ M₂ s a)
    (hHat₁ : ∀ s a, δ ≤ MHat₁ s a) (hHat₂ : ∀ s a, δ ≤ MHat₂ s a) :
    |markovGJSUnnorm MHat₁ MHat₂ α π - markovGJSUnnorm M₁ M₂ α π -
        ∑ s : Fin k, π s *
          (α * ∑ a : Fin k, (MHat₁ s a - M₁ s a) *
              gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a +
            ∑ a : Fin k, (MHat₂ s a - M₂ s a) *
              gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a)| ≤
      ((1 + α) / δ) * ∑ s : Fin k, π s *
        (∑ a : Fin k, (MHat₁ s a - M₁ s a) ^ 2 + ∑ a : Fin k, (MHat₂ s a - M₂ s a) ^ 2) := by
  rw [markovGJSUnnorm_def, markovGJSUnnorm_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ s : Fin k, |π s * (gjsUnnorm (fun a ↦ MHat₁ s a) (fun a ↦ MHat₂ s a) α -
          gjsUnnorm (fun a ↦ M₁ s a) (fun a ↦ M₂ s a) α -
          (α * ∑ a : Fin k, (MHat₁ s a - M₁ s a) *
              gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a +
            ∑ a : Fin k, (MHat₂ s a - M₂ s a) *
              gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a))| := by
      refine (le_of_eq ?_).trans (Finset.abs_sum_le_sum_abs _ Finset.univ)
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ ∑ s : Fin k, ((1 + α) / δ) * (π s *
          (∑ a : Fin k, (MHat₁ s a - M₁ s a) ^ 2 + ∑ a : Fin k, (MHat₂ s a - M₂ s a) ^ 2)) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hπ s)]
      have hrow := gjsUnnorm_taylor_remainder_bound hα hδ
        (fun a ↦ hM₁ s a) (fun a ↦ hM₂ s a) (fun a ↦ hHat₁ s a) (fun a ↦ hHat₂ s a)
      linarith [mul_le_mul_of_nonneg_left hrow (hπ s)]

end GJSTaylorExpansion

end Papers.arxiv_2510_07500
