module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Maximilien Dreveton,
   "Robust estimation of a Markov chain transition matrix from multiple sample paths",
   arXiv:2506.20325v2, https://arxiv.org/abs/2506.20325v2, DOI: https://doi.org/10.1111/stan.70023
   (Statistica Neerlandica 80(1):e70023, 2026). Original paper copyright (c) 2026 The Author(s).
   Statistica Neerlandica published by John Wiley & Sons Ltd on behalf of Netherlands Society for
   Statistics and Operations Research; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2506_20325.Defs

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2506_20325.Technical

/-!
# Ensemble Paulin–Bernstein Concentration and Nonstationary Change of Measure

This module proves the Rényi divergence tensorization and initial-distribution reduction for
independent-row Markov chain ensembles, the resulting nonstationary change-of-measure bounds, the
stationary and nonstationary ensemble Paulin–Bernstein concentration inequalities for additive
functionals, and the concentration of empirical state-visit frequencies in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2506_20325.renyiDiv_markovPathLaw`: reduction of finite-horizon Markov path Rényi
  divergence $D_\alpha(\mathbb{P}_{\mu, P} \Vert \mathbb{P}_{\nu, P}) = D_\alpha(\mu \Vert \nu)$ for
  $\alpha > 1$.
* `Papers.arxiv_2506_20325.renyiDiv_ensemblePathLaw`: product tensorization
  $D_\alpha(\mathbb{P}_\mu \Vert \mathbb{P}_\nu) = \sum_{m=1}^M D_\alpha(\mu_m \Vert \nu_m)$ across
  $M$ independent heterogeneous Markov trajectories.
* `Papers.arxiv_2506_20325.ensemblePathLaw_measure_bound_ennreal`,
  `Papers.arxiv_2506_20325.nonstationary_markov_ensemble_bound_ennreal`,
  `Papers.arxiv_2506_20325.nonstationary_markov_ensemble_bound`: extended-real and real-valued
  nonstationary Markov ensemble event-probability bounds under rowwise absolute continuity
  $\mu_m \ll \nu_m$.
* `Papers.arxiv_2506_20325.ensemblePathLaw_stationary_bound`,
  `Papers.arxiv_2506_20325.nonstationary_markov_ensemble_stationary_bound`: unconditional
  stationary-reference change-of-measure bound at Rényi order $\alpha = 2$ for ensembles of
  irreducible chains.
* `Papers.arxiv_2506_20325.not_nonstationary_markov_ensemble_bound_without_ac`: concrete witness
  on `Fin 2` ($M = 1$, $T = 1$, uniform irreducible aperiodic transition matrix) showing that
  rowwise absolute continuity $\mu_m \ll \nu_m$ cannot be omitted under $\infty \cdot 0 = 0$.
* `Papers.arxiv_2506_20325.ensemble_paulin_bernstein_stationary`: stationary ensemble
  Paulin–Bernstein concentration inequality via normalized rowwise moment-generating-function bounds
  and Chernoff optimization.
* `Papers.arxiv_2506_20325.ensemble_paulin_bernstein`: general nonstationary ensemble
  Paulin–Bernstein concentration inequality combining stationary concentration with the order-$2$
  Rényi nonstationarity penalty $\frac{1}{2} M \eta$.
* `Papers.arxiv_2506_20325.state_frequency_concentration`,
  `Papers.arxiv_2506_20325.empiricalDist_concentration`: two-sided concentration inequalities for
  empirical state-visit frequencies $N_i / (M T)$ around the ensemble-averaged stationary
  distribution $\bar{\pi}_i$.

## Source correspondence

In `Paper-2025-12-04-Revision1-Submitted.tex` (`arXiv:2506.20325v2`):
* `\label{the:NonstationaryMC}`: `renyiDiv_markovPathLaw`,
  `renyiDiv_ensemblePathLaw`, `ensemblePathLaw_measure_bound_ennreal`,
  `nonstationary_markov_ensemble_bound_ennreal`, `nonstationary_markov_ensemble_bound`,
  `ensemblePathLaw_stationary_bound`, `nonstationary_markov_ensemble_stationary_bound`,
  `not_nonstationary_markov_ensemble_bound_without_ac`.
* `\label{the:StateFrequencies}` and `\label{eq:StateFrequenciesFGStationary}`:
  `ensemble_paulin_bernstein_stationary`,
  `ensemble_paulin_bernstein`.
* `\label{the:StateFrequenciesInd}`:
  `state_frequency_concentration`, `empiricalDist_concentration`.

## Formalization Notes

* `\label{the:NonstationaryMC}` in `arXiv:2506.20325v2`: when $\mu_m \not\ll \nu_m$ for some row $m$
  and $\mathbb{P}_\nu(\mathcal{A}) = 0 < \mathbb{P}_\mu(\mathcal{A})$, the right-hand side
  $\exp((1 - \alpha^{-1}) \sum_m D_\alpha(\mu_m \Vert \nu_m))\, \mathbb{P}_\nu(\mathcal{A})^{1 -
  \alpha^{-1}}$ evaluates to $\infty \cdot 0 = 0$ in $[0, \infty]$. Making $\mu_m \ll \nu_m$
  explicit resolves this (`nonstationary_markov_ensemble_bound_ennreal`,
  `nonstationary_markov_ensemble_bound`), while the stationary specialization $\nu_m = \pi_m > 0$
  used in `\label{the:StateFrequencies}` holds unconditionally
  (`nonstationary_markov_ensemble_stationary_bound`), and
  `not_nonstationary_markov_ensemble_bound_without_ac` records an irreducible aperiodic witness on
  `Fin 2`.
-/

public section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_20325

/-! ### Part 1: Nonstationary Markov Ensemble Change of Measure -/

section NonstationaryEnsembleBound

private lemma sum_prod_transition_filter_init {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    ∀ (T : ℕ) (x : Ω),
      ∑ p ∈ Finset.univ.filter (fun p : Fin (T + 1) → Ω ↦ p 0 = x),
        (∏ t : Fin T, P (p t.castSucc) (p t.succ)) = 1
  | 0, x => by
      have hset : Finset.univ.filter (fun p : Fin 1 → Ω ↦ p 0 = x) = {fun _ ↦ x} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hp ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ hp, fun hp ↦ congrFun hp 0⟩
      simp [hset]
  | T + 1, x => by
      rw [Finset.sum_filter,
        ← (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ Ω)).sum_comp
          (fun p : Fin (T + 2) → Ω ↦
            if p 0 = x then ∏ t : Fin (T + 1), P (p t.castSucc) (p t.succ) else 0),
        Fintype.sum_prod_type, Finset.sum_comm]
      have hstep (q : Fin (T + 1) → Ω) (y : Ω) :
          (if (Fin.snoc (α := fun _ : Fin (T + 2) ↦ Ω) q y) 0 = x then
              ∏ t : Fin (T + 1),
                P (Fin.snoc (α := fun _ : Fin (T + 2) ↦ Ω) q y t.castSucc)
                  (Fin.snoc (α := fun _ : Fin (T + 2) ↦ Ω) q y t.succ) else 0) =
            (if q 0 = x then ∏ t : Fin T, P (q t.castSucc) (q t.succ) else 0) *
              P (q (Fin.last T)) y := by
        have h0 : (Fin.snoc (α := fun _ : Fin (T + 2) ↦ Ω) q y) 0 = q 0 := by
          rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
        have hprod :
            ∏ t : Fin (T + 1),
              P (Fin.snoc (α := fun _ : Fin (T + 2) ↦ Ω) q y t.castSucc)
                (Fin.snoc (α := fun _ : Fin (T + 2) ↦ Ω) q y t.succ) =
            (∏ t : Fin T, P (q t.castSucc) (q t.succ)) * P (q (Fin.last T)) y := by
          rw [Fin.prod_univ_castSucc]; congr 1
          · refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        rw [h0, hprod]; split_ifs <;> ring
      simp_rw [Fin.snocEquiv, Equiv.coe_fn_mk, hstep, ← Finset.mul_sum, hP.row_sum, mul_one,
        ← Finset.sum_filter]
      exact sum_prod_transition_filter_init hP T x

private lemma hellingerIntegral_markovPathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ ν : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hP : IsStochasticMatrix P)
    {α : ℝ} (hα : 1 < α) (T : ℕ) :
    InformationTheory.hellingerIntegral α (markovPathLaw μ P T) (markovPathLaw ν P T) =
      InformationTheory.hellingerIntegral α (vecMeasure μ) (vecMeasure ν) := by
  classical
  have : IsProbabilityMeasure (markovPathLaw ν P T) := isProbabilityMeasure_markovPathLaw hν hP T
  have : IsProbabilityMeasure (vecMeasure ν) := isProbabilityMeasure_vecMeasure hν
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [InformationTheory.hellingerIntegral_fintype_of_one_lt _ hα,
    InformationTheory.hellingerIntegral_fintype_of_one_lt _ hα]
  have hvec_zero {ρ : Ω → ℝ} (hρ : IsProbDist ρ) (x : Ω) :
      vecMeasure ρ {x} = 0 ↔ ρ x = 0 := by
    rw [vecMeasure_singleton, ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ le_antisymm h (hρ.nonneg x), fun h ↦ h.le⟩
  have hpath_zero {ρ : Ω → ℝ} (hρ : IsProbDist ρ) (p : Fin (T + 1) → Ω) :
      markovPathLaw ρ P T {p} = 0 ↔ markovPathWeight ρ P p = 0 := by
    rw [markovPathLaw_singleton, ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ le_antisymm h (markovPathWeight_nonneg hρ hP p), fun h ↦ h.le⟩
  have hac_iff :
      (∀ p : Fin (T + 1) → Ω, markovPathLaw ν P T {p} = 0 → markovPathLaw μ P T {p} = 0) ↔
        (∀ x : Ω, vecMeasure ν {x} = 0 → vecMeasure μ {x} = 0) := by
    simp_rw [hpath_zero hν, hpath_zero hμ, hvec_zero hν, hvec_zero hμ]
    refine ⟨fun hp x hx ↦ ?_, fun hx p hp ↦ ?_⟩
    · have hsum0 : ∑ p ∈ Finset.univ.filter (fun p : Fin (T + 1) → Ω ↦ p 0 = x),
          markovPathWeight μ P p = 0 :=
        Finset.sum_eq_zero fun p hp_mem ↦ hp p (by
          rw [markovPathWeight_def, (Finset.mem_filter.mp hp_mem).2, hx, zero_mul])
      have hsum_eq : ∑ p ∈ Finset.univ.filter (fun p : Fin (T + 1) → Ω ↦ p 0 = x),
          markovPathWeight μ P p = μ x := by
        calc ∑ p ∈ Finset.univ.filter (fun p : Fin (T + 1) → Ω ↦ p 0 = x), markovPathWeight μ P p
            = ∑ p ∈ Finset.univ.filter (fun p : Fin (T + 1) → Ω ↦ p 0 = x),
                μ x * (∏ t : Fin T, P (p t.castSucc) (p t.succ)) :=
              Finset.sum_congr rfl fun p hp_mem ↦ by
                rw [markovPathWeight_def, (Finset.mem_filter.mp hp_mem).2]
          _ = μ x * ∑ p ∈ Finset.univ.filter (fun p : Fin (T + 1) → Ω ↦ p 0 = x),
                (∏ t : Fin T, P (p t.castSucc) (p t.succ)) := (Finset.mul_sum ..).symm
          _ = μ x := by rw [sum_prod_transition_filter_init hP T x, mul_one]
      exact hsum_eq.symm.trans hsum0
    · rw [markovPathWeight_def, mul_eq_zero] at hp ⊢
      exact hp.imp (hx (p 0)) id
  by_cases hdom : ∀ x : Ω, vecMeasure ν {x} = 0 → vecMeasure μ {x} = 0
  · rw [ite_eq_left (hac_iff.mpr hdom), ite_eq_left hdom, Finset.sum_filter, Finset.sum_filter]
    let W : (Fin (T + 1) → Ω) → ℝ := fun p ↦ ∏ t : Fin T, P (p t.castSucc) (p t.succ)
    have hW_nn (p : Fin (T + 1) → Ω) : 0 ≤ W p := Finset.prod_nonneg fun _ _ ↦ hP.nonneg _ _
    have hterm (p : Fin (T + 1) → Ω) :
        (if 0 < markovPathLaw ν P T {p} then
            markovPathLaw μ P T {p} ^ α * markovPathLaw ν P T {p} ^ (1 - α) else 0) =
          (if 0 < vecMeasure ν {p 0} then
              vecMeasure μ {p 0} ^ α * vecMeasure ν {p 0} ^ (1 - α) else 0) *
            ENNReal.ofReal (W p) := by
      let u := ENNReal.ofReal (μ (p 0))
      let v := ENNReal.ofReal (ν (p 0))
      let w := ENNReal.ofReal (W p)
      have hμp : markovPathLaw μ P T {p} = u * w := by
        rw [markovPathLaw_singleton, markovPathWeight_def, ENNReal.ofReal_mul (hμ.nonneg _)]
      have hνp : markovPathLaw ν P T {p} = v * w := by
        rw [markovPathLaw_singleton, markovPathWeight_def, ENNReal.ofReal_mul (hν.nonneg _)]
      have hu_eq : vecMeasure μ {p 0} = u := vecMeasure_singleton μ (p 0)
      have hv_eq : vecMeasure ν {p 0} = v := vecMeasure_singleton ν (p 0)
      change _ = (if 0 < vecMeasure ν {p 0} then _ else 0) * w
      rw [hμp, hνp, hu_eq, hv_eq]
      by_cases hv : 0 < v
      · by_cases hw : 0 < w
        · have hvw : 0 < v * w := ENNReal.mul_pos hv.ne' hw.ne'
          rw [ite_eq_left hvw, ite_eq_left hv]
          have hv_top : v ≠ ∞ := ENNReal.ofReal_ne_top
          have hw_top : w ≠ ∞ := ENNReal.ofReal_ne_top
          have hv_pow_ne0 : v ^ (α - 1) ≠ 0 := (ENNReal.rpow_pos hv hv_top).ne'
          have hv_pow_top : v ^ (α - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hα1.le hv_top
          have hneg : (1 - α : ℝ) = -(α - 1) := by ring
          have hrpow_vw : (v * w) ^ (1 - α) = v ^ (1 - α) * w ^ (1 - α) := by
            rw [hneg, ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ hα1.le,
              ENNReal.mul_inv (.inl hv_pow_ne0) (.inl hv_pow_top), ← ENNReal.rpow_neg,
              ← ENNReal.rpow_neg]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, hrpow_vw,
            show u ^ α * w ^ α * (v ^ (1 - α) * w ^ (1 - α)) =
              (u ^ α * v ^ (1 - α)) * (w ^ α * w ^ (1 - α)) by ring,
            ← ENNReal.rpow_add α (1 - α) hw.ne' hw_top, add_sub_cancel, ENNReal.rpow_one]
        · have hw0 : w = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hw)
          rw [hw0, mul_zero, ite_eq_right (lt_irrefl 0), mul_zero]
      · have hv0 : v = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hv)
        rw [hv0, zero_mul, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0), zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin (T + 1) → Ω ↦ p 0)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcongr :
        ∑ p ∈ Finset.univ.filter (fun p : Fin (T + 1) → Ω ↦ p 0 = x),
          (if 0 < vecMeasure ν {p 0} then
              vecMeasure μ {p 0} ^ α * vecMeasure ν {p 0} ^ (1 - α) else 0) *
            ENNReal.ofReal (W p) =
        (if 0 < vecMeasure ν {x} then
            vecMeasure μ {x} ^ α * vecMeasure ν {x} ^ (1 - α) else 0) *
          ∑ p ∈ Finset.univ.filter (fun p : Fin (T + 1) → Ω ↦ p 0 = x),
            ENNReal.ofReal (W p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp_mem ↦ by rw [(Finset.mem_filter.mp hp_mem).2]
    rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hW_nn p),
      sum_prod_transition_filter_init hP T x, ENNReal.ofReal_one, mul_one]
  · rw [ite_eq_right (mt hac_iff.mp hdom), ite_eq_right hdom]

/-- Finite-horizon Markov path Rényi divergence of order $\alpha > 1$ reduces to the initial
distribution divergence:
$D_\alpha(\mathrm{markovPathLaw}(\mu, P, T) \Vert \mathrm{markovPathLaw}(\nu, P, T)) =
D_\alpha(\mu \Vert \nu)$. -/
theorem renyiDiv_markovPathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ ν : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hP : IsStochasticMatrix P)
    {α : ℝ} (hα : 1 < α) (T : ℕ) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (markovPathLaw μ P T) (markovPathLaw ν P T) =
      InformationTheory.renyiDiv (ENNReal.ofReal α) (vecMeasure μ) (vecMeasure ν) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  rw [InformationTheory.renyiDiv_ofReal hα₀ hα.ne', InformationTheory.renyiDiv_ofReal hα₀ hα.ne',
    hellingerIntegral_markovPathLaw hμ hν hP hα T]

private lemma renyiDiv_pi_fin (α : ℝ≥0∞) :
    ∀ (n : ℕ) {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
      (μ ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
      [∀ i, IsProbabilityMeasure (ν i)],
      InformationTheory.renyiDiv α (Measure.pi μ) (Measure.pi ν) =
        ∑ i : Fin n, InformationTheory.renyiDiv α (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
      rw [Measure.pi_of_empty μ isEmptyElim, Measure.pi_of_empty ν isEmptyElim,
        InformationTheory.renyiDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, Y, _, μ, ν, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove Y 0
      rw [← InformationTheory.renyiDiv_map_measurableEquiv α e,
        (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).map_eq,
        (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).map_eq,
        InformationTheory.renyiDiv_prod α,
        renyiDiv_pi_fin α n (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ ν (Fin.succAbove 0 j)),
        Fin.sum_univ_succ]
      congr 2

/-- Tensorization and initial-distribution reduction of Rényi divergence of order $\alpha > 1$
for an $M$-trajectory Markov ensemble:
$D_\alpha(\mathrm{ensemblePathLaw}(\mu, P, T) \Vert \mathrm{ensemblePathLaw}(\nu, P, T)) =
\sum_{m=1}^M D_\alpha(\mu_m \Vert \nu_m)$. -/
theorem renyiDiv_ensemblePathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {M : ℕ} {μ_ens ν_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hν : ∀ m, IsProbDist (ν_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    {α : ℝ} (hα : 1 < α) (T : ℕ) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (ensemblePathLaw μ_ens P_ens T) (ensemblePathLaw ν_ens P_ens T) =
      ∑ m : Fin M, InformationTheory.renyiDiv (ENNReal.ofReal α)
        (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m)) := by
  have : ∀ m, IsProbabilityMeasure (markovPathLaw (μ_ens m) (P_ens m) T) :=
    fun m ↦ isProbabilityMeasure_markovPathLaw (hμ m) (hP m) T
  have : ∀ m, IsProbabilityMeasure (markovPathLaw (ν_ens m) (P_ens m) T) :=
    fun m ↦ isProbabilityMeasure_markovPathLaw (hν m) (hP m) T
  rw [ensemblePathLaw_def, ensemblePathLaw_def, renyiDiv_pi_fin]
  exact Finset.sum_congr rfl fun m _ ↦ renyiDiv_markovPathLaw (hμ m) (hν m) (hP m) hα T

private lemma markovPathLaw_absolutelyContinuous {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ ν : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hP : IsStochasticMatrix P)
    (hAC : vecMeasure μ ≪ vecMeasure ν) (T : ℕ) :
    markovPathLaw μ P T ≪ markovPathLaw ν P T := by
  refine vecMeasure_absolutelyContinuous (markovPathWeight_nonneg hν hP) fun p hp ↦ ?_
  rw [markovPathWeight_def, mul_eq_zero] at hp ⊢
  refine hp.imp (fun hν0 ↦ ?_) id
  have hν_sing : vecMeasure ν {p 0} = 0 := by simp [hν0]
  have hμ_sing : vecMeasure μ {p 0} = 0 := hAC hν_sing
  rw [vecMeasure_singleton, ENNReal.ofReal_eq_zero] at hμ_sing
  exact le_antisymm hμ_sing (hμ.nonneg _)

private lemma absolutelyContinuous_pi_fin :
    ∀ (n : ℕ) {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
      (μ ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
      (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, _, _, μ, ν, _, _, _ => by
      rw [Measure.pi_of_empty μ isEmptyElim, Measure.pi_of_empty ν isEmptyElim]
  | n + 1, Y, _, μ, ν, _, _, hAC => by
      let e := MeasurableEquiv.piFinSuccAbove Y 0
      have hprod : (Measure.pi μ).map e ≪ (Measure.pi ν).map e := by
        rw [(MeasureTheory.measurePreserving_piFinSuccAbove μ 0).map_eq,
          (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).map_eq]
        exact (hAC 0).prod (absolutelyContinuous_pi_fin n _ _ fun j ↦ hAC (Fin.succAbove 0 j))
      refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
      have hν0 : (Measure.pi ν).map e (e.symm ⁻¹' s) = 0 := by
        rw [Measure.map_apply e.measurable (e.symm.measurable hs), ← Set.preimage_comp,
          e.symm_comp_self, Set.preimage_id]
        exact hνs
      have hμ0 := hprod hν0
      rwa [Measure.map_apply e.measurable (e.symm.measurable hs), ← Set.preimage_comp,
        e.symm_comp_self, Set.preimage_id] at hμ0

private lemma ensemblePathLaw_absolutelyContinuous {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {M : ℕ} {μ_ens ν_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hν : ∀ m, IsProbDist (ν_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hAC : ∀ m, vecMeasure (μ_ens m) ≪ vecMeasure (ν_ens m)) (T : ℕ) :
    ensemblePathLaw μ_ens P_ens T ≪ ensemblePathLaw ν_ens P_ens T := by
  have : ∀ m, IsProbabilityMeasure (markovPathLaw (μ_ens m) (P_ens m) T) :=
    fun m ↦ isProbabilityMeasure_markovPathLaw (hμ m) (hP m) T
  have : ∀ m, IsProbabilityMeasure (markovPathLaw (ν_ens m) (P_ens m) T) :=
    fun m ↦ isProbabilityMeasure_markovPathLaw (hν m) (hP m) T
  rw [ensemblePathLaw_def, ensemblePathLaw_def]
  exact absolutelyContinuous_pi_fin M _ _ fun m ↦
    markovPathLaw_absolutelyContinuous (hμ m) (hν m) (hP m) (hAC m) T

private lemma coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ≥0∞) :
    ((∑ i ∈ s, d i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (d i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add, ih]

/-- Extended-nonnegative-real Rényi change-of-measure bound for canonical Markov ensemble path laws
under rowwise absolute continuity $\mu_m \ll \nu_m$ and order $\alpha > 1$. -/
theorem ensemblePathLaw_measure_bound_ennreal {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {M : ℕ} {μ_ens ν_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hν : ∀ m, IsProbDist (ν_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hAC : ∀ m, vecMeasure (μ_ens m) ≪ vecMeasure (ν_ens m))
    {α : ℝ} (hα : 1 < α) (T : ℕ) (A : Set (Fin M → Fin (T + 1) → Ω)) :
    ensemblePathLaw μ_ens P_ens T A ≤
      EReal.exp (((1 - α⁻¹ : ℝ) : EReal) *
        ((∑ m : Fin M, InformationTheory.renyiDiv (ENNReal.ofReal α)
          (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m))) : EReal)) *
        (ensemblePathLaw ν_ens P_ens T A) ^ (1 - α⁻¹) := by
  have : IsProbabilityMeasure (ensemblePathLaw μ_ens P_ens T) :=
    isProbabilityMeasure_ensemblePathLaw hμ hP T
  have : IsProbabilityMeasure (ensemblePathLaw ν_ens P_ens T) :=
    isProbabilityMeasure_ensemblePathLaw hν hP T
  rw [← coe_ennreal_finset_sum, ← renyiDiv_ensemblePathLaw hμ hν hP hα T]
  exact renyi_measure_bound_ennreal hα (ensemblePathLaw_absolutelyContinuous hμ hν hP hAC T)
    MeasurableSet.of_discrete

/-- Extended-nonnegative-real nonstationary Markov ensemble event-probability bound for random
arrays with independent Markov rows under rowwise absolute continuity $\mu_m \ll \nu_m$. -/
theorem nonstationary_markov_ensemble_bound_ennreal {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {P₁ : Measure E₁} {P₂ : Measure E₂} {M T : ℕ}
    {X₁ : E₁ → Fin M → Fin (T + 1) → Ω} {X₂ : E₂ → Fin M → Fin (T + 1) → Ω}
    {μ_ens ν_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hν : ∀ m, IsProbDist (ν_ens m))
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hAC : ∀ m, vecMeasure (μ_ens m) ≪ vecMeasure (ν_ens m))
    (hIndep₁ : iIndepFun (fun m e ↦ X₁ e m) P₁)
    (hMC₁ : ∀ m, IsMarkovChainRow P₁ (fun e ↦ X₁ e m) (μ_ens m) (P_ens m))
    (hIndep₂ : iIndepFun (fun m e ↦ X₂ e m) P₂)
    (hMC₂ : ∀ m, IsMarkovChainRow P₂ (fun e ↦ X₂ e m) (ν_ens m) (P_ens m))
    {α : ℝ} (hα : 1 < α) (A : Set (Fin M → Fin (T + 1) → Ω)) :
    P₁ (X₁ ⁻¹' A) ≤
      EReal.exp (((1 - α⁻¹ : ℝ) : EReal) *
        ((∑ m : Fin M, InformationTheory.renyiDiv (ENNReal.ofReal α)
          (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m))) : EReal)) *
        (P₂ (X₂ ⁻¹' A)) ^ (1 - α⁻¹) := by
  obtain ⟨hX₁_meas, hX₁_map⟩ := map_eq_ensemblePathLaw hIndep₁ hMC₁
  obtain ⟨hX₂_meas, hX₂_map⟩ := map_eq_ensemblePathLaw hIndep₂ hMC₂
  have h₁ : P₁ (X₁ ⁻¹' A) = ensemblePathLaw μ_ens P_ens T A := by
    rw [← hX₁_map, Measure.map_apply hX₁_meas MeasurableSet.of_discrete]
  have h₂ : P₂ (X₂ ⁻¹' A) = ensemblePathLaw ν_ens P_ens T A := by
    rw [← hX₂_map, Measure.map_apply hX₂_meas MeasurableSet.of_discrete]
  rw [h₁, h₂]
  exact ensemblePathLaw_measure_bound_ennreal hμ hν hP hAC hα T A

private lemma renyiDiv_vecMeasure_ne_top_of_ac {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ ν : Ω → ℝ} (hν : IsProbDist ν)
    (hac : vecMeasure μ ≪ vecMeasure ν) {α : ℝ} (hα : 1 < α) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (vecMeasure μ) (vecMeasure ν) ≠ ∞ := by
  have : IsProbabilityMeasure (vecMeasure ν) := isProbabilityMeasure_vecMeasure hν
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
  have hα_ne1 : ENNReal.ofReal α ≠ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ((ENNReal.ofReal_lt_ofReal_iff hα_pos).mpr hα).ne'
  have htr : (ENNReal.ofReal α).toReal = α := ENNReal.toReal_ofReal hα_pos.le
  have hH_lt : InformationTheory.hellingerIntegral α (vecMeasure μ) (vecMeasure ν) < ∞ := by
    rw [InformationTheory.hellingerIntegral_fintype_of_ac hα_pos hac]
    refine ENNReal.sum_lt_top.mpr fun x hx ↦ ?_
    have hx_pos : 0 < vecMeasure ν {x} := (Finset.mem_filter.mp hx).2
    have h1 : (vecMeasure μ {x}) ^ α < ∞ := by
      rw [vecMeasure_singleton]
      exact ENNReal.rpow_lt_top_of_nonneg hα_pos.le ENNReal.ofReal_ne_top
    have h2 : (vecMeasure ν {x}) ^ (1 - α) < ∞ := by
      rw [show 1 - α = -(α - 1) by ring, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
      exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hα.le)
        (ENNReal.inv_ne_top.mpr hx_pos.ne')
    exact ENNReal.mul_lt_top h1 h2
  rw [InformationTheory.renyiDiv_of_ne hα_ne0 hα_ne1 ENNReal.ofReal_ne_top, htr, ne_eq,
    EReal.toENNReal_eq_top_iff, ← ne_eq, EReal.mul_ne_top]
  have hc_nonneg : (0 : EReal) ≤ ((α - 1)⁻¹ : ℝ) :=
    EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hα.le))
  exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inl hc_nonneg, Or.inl (EReal.coe_ne_top _),
    Or.inr (ENNReal.log_lt_top_iff.mpr hH_lt).ne⟩

/-- Real-valued Rényi change-of-measure bound of order $\alpha > 1$ for canonical Markov ensemble
path laws under rowwise absolute continuity $\mu_m \ll \nu_m$. -/
theorem ensemblePathLaw_measure_bound {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {M : ℕ} {μ_ens ν_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hν : ∀ m, IsProbDist (ν_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hAC : ∀ m, vecMeasure (μ_ens m) ≪ vecMeasure (ν_ens m))
    {α : ℝ} (hα : 1 < α) (T : ℕ) (A : Set (Fin M → Fin (T + 1) → Ω)) :
    (ensemblePathLaw μ_ens P_ens T).real A ≤
      Real.exp ((1 - α⁻¹) * ∑ m : Fin M,
        (InformationTheory.renyiDiv (ENNReal.ofReal α)
          (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m))).toReal) *
        ((ensemblePathLaw ν_ens P_ens T).real A) ^ (1 - α⁻¹) := by
  have : IsProbabilityMeasure (ensemblePathLaw μ_ens P_ens T) :=
    isProbabilityMeasure_ensemblePathLaw hμ hP T
  have : IsProbabilityMeasure (ensemblePathLaw ν_ens P_ens T) :=
    isProbabilityMeasure_ensemblePathLaw hν hP T
  have hfin : ∀ m, InformationTheory.renyiDiv (ENNReal.ofReal α)
      (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m)) ≠ ∞ :=
    fun m ↦ renyiDiv_vecMeasure_ne_top_of_ac (hν m) (hAC m) hα
  have hdiv_eq := renyiDiv_ensemblePathLaw hμ hν hP hα T
  have hsum_fin : InformationTheory.renyiDiv (ENNReal.ofReal α)
      (ensemblePathLaw μ_ens P_ens T) (ensemblePathLaw ν_ens P_ens T) ≠ ∞ := by
    rw [hdiv_eq]
    exact (ENNReal.sum_lt_top.mpr fun m _ ↦ (hfin m).lt_top).ne
  have hb := renyi_measure_bound hα (ensemblePathLaw_absolutelyContinuous hμ hν hP hAC T)
    hsum_fin (A := A) MeasurableSet.of_discrete
  rwa [hdiv_eq, ENNReal.toReal_sum fun m _ ↦ hfin m] at hb

/-- Real-valued nonstationary Markov ensemble event-probability bound of order $\alpha > 1$ for
random arrays with independent Markov rows under rowwise absolute continuity $\mu_m \ll \nu_m$. -/
theorem nonstationary_markov_ensemble_bound {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {P₁ : Measure E₁} {P₂ : Measure E₂} {M T : ℕ}
    {X₁ : E₁ → Fin M → Fin (T + 1) → Ω} {X₂ : E₂ → Fin M → Fin (T + 1) → Ω}
    {μ_ens ν_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hν : ∀ m, IsProbDist (ν_ens m))
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hAC : ∀ m, vecMeasure (μ_ens m) ≪ vecMeasure (ν_ens m))
    (hIndep₁ : iIndepFun (fun m e ↦ X₁ e m) P₁)
    (hMC₁ : ∀ m, IsMarkovChainRow P₁ (fun e ↦ X₁ e m) (μ_ens m) (P_ens m))
    (hIndep₂ : iIndepFun (fun m e ↦ X₂ e m) P₂)
    (hMC₂ : ∀ m, IsMarkovChainRow P₂ (fun e ↦ X₂ e m) (ν_ens m) (P_ens m))
    {α : ℝ} (hα : 1 < α) (A : Set (Fin M → Fin (T + 1) → Ω)) :
    P₁.real (X₁ ⁻¹' A) ≤
      Real.exp ((1 - α⁻¹) * ∑ m : Fin M,
        (InformationTheory.renyiDiv (ENNReal.ofReal α)
          (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m))).toReal) *
        (P₂.real (X₂ ⁻¹' A)) ^ (1 - α⁻¹) := by
  rw [measureReal_preimage_eq_ensemblePathLaw hIndep₁ hMC₁ A,
    measureReal_preimage_eq_ensemblePathLaw hIndep₂ hMC₂ A]
  exact ensemblePathLaw_measure_bound hμ hν hP hAC hα T A

/-- Unconditional stationary-reference change-of-measure bound at Rényi order $\alpha = 2$ on
canonical Markov ensemble path laws for irreducible row-stochastic chains. -/
theorem ensemblePathLaw_stationary_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {M : ℕ}
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (T : ℕ) (A : Set (Fin M → Fin (T + 1) → Ω)) :
    (ensemblePathLaw μ_ens P_ens T).real A ≤
      Real.exp ((1 / 2 : ℝ) * (M : ℝ) * renyiNonstationarity μ_ens P_ens) *
        Real.sqrt ((ensemblePathLaw (fun m ↦ stationaryDist (P_ens m)) P_ens T).real A) := by
  let π_ens : Fin M → Ω → ℝ := fun m ↦ stationaryDist (P_ens m)
  have hπ : ∀ m, IsProbDist (π_ens m) := fun m ↦ stationaryDist_isProbDist (P_ens m)
  have hπ_pos : ∀ m x, 0 < π_ens m x := fun m ↦ stationaryDist_pos (hP m) (hIrr m)
  have hAC : ∀ m, vecMeasure (μ_ens m) ≪ vecMeasure (π_ens m) := fun m ↦
    vecMeasure_absolutelyContinuous (hπ m).nonneg fun x hx ↦ absurd hx (hπ_pos m x).ne'
  refine (ensemblePathLaw_measure_bound hμ hπ hP hAC one_lt_two T A).trans_eq ?_
  have hsum_eta : ∑ m : Fin M,
      (InformationTheory.renyiDiv (ENNReal.ofReal 2)
        (vecMeasure (μ_ens m)) (vecMeasure (π_ens m))).toReal =
      (M : ℝ) * renyiNonstationarity μ_ens P_ens := by
    simp_rw [ENNReal.ofReal_ofNat]
    rw [renyiNonstationarity_def]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]
  rw [hsum_eta, show (1 - (2 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num, mul_assoc,
    ← Real.sqrt_eq_rpow]

/-- Unconditional stationary-reference change-of-measure bound at Rényi order $\alpha = 2$ for a
nonstationary Markov ensemble random array $X$ with irreducible transition matrices:
$\mathbb{P}(X \in A) \le \exp(\frac{1}{2} M \eta) \sqrt{\mathbb{P}_\pi(A)}$. -/
theorem nonstationary_markov_ensemble_stationary_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω}
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible)
    (hIndep : iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    (A : Set (Fin M → Fin (T + 1) → Ω)) :
    P₀.real (X ⁻¹' A) ≤
      Real.exp ((1 / 2 : ℝ) * (M : ℝ) * renyiNonstationarity μ_ens P_ens) *
        Real.sqrt ((ensemblePathLaw (fun m ↦ stationaryDist (P_ens m)) P_ens T).real A) := by
  rw [measureReal_preimage_eq_ensemblePathLaw hIndep hMC A]
  exact ensemblePathLaw_stationary_bound hμ hP hIrr T A

/-- Counterexample on `Fin 2` ($M = 1$, $T = 1$, uniform irreducible and aperiodic transition
matrix, singular initial laws $\mu_0 = \delta_0$ and $\nu_0 = \delta_1$,
$A = \{x \mid x_{0,0} = 0\}$) showing that for every $\alpha > 1$ the $[0, \infty]$-valued
nonstationary Markov ensemble bound fails without $\mu_m \ll \nu_m$ because $\mathbb{P}_\nu(A) = 0$
makes the right-hand side $\infty \cdot 0 = 0$ while $\mathbb{P}_\mu(A) = 1$. -/
theorem not_nonstationary_markov_ensemble_bound_without_ac {α : ℝ} (hα : 1 < α) :
    let P_ens : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let μ_ens : Fin 1 → Fin 2 → ℝ := fun _ x ↦ if x = 0 then 1 else 0
    let ν_ens : Fin 1 → Fin 2 → ℝ := fun _ x ↦ if x = 1 then 1 else 0
    let A : Set (Fin 1 → Fin 2 → Fin 2) := {x | x 0 0 = 0}
    (∀ m, IsStochasticMatrix (P_ens m)) ∧
      (∀ m, (P_ens m).IsIrreducible) ∧
      (∀ m, (P_ens m).IsAperiodic) ∧
      (∀ m, IsProbDist (μ_ens m)) ∧
      (∀ m, IsProbDist (ν_ens m)) ∧
      ensemblePathLaw μ_ens P_ens 1 A = 1 ∧
      EReal.exp (((1 - α⁻¹ : ℝ) : EReal) *
        ((∑ m : Fin 1, InformationTheory.renyiDiv (ENNReal.ofReal α)
          (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m))) : EReal)) *
        (ensemblePathLaw ν_ens P_ens 1 A) ^ (1 - α⁻¹) = 0 ∧
      ¬ (ensemblePathLaw μ_ens P_ens 1 A ≤
        EReal.exp (((1 - α⁻¹ : ℝ) : EReal) *
          ((∑ m : Fin 1, InformationTheory.renyiDiv (ENNReal.ofReal α)
            (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m))) : EReal)) *
          (ensemblePathLaw ν_ens P_ens 1 A) ^ (1 - α⁻¹)) := by
  dsimp only
  let P_unif : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let P_ens : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ P_unif
  let μ_ens : Fin 1 → Fin 2 → ℝ := fun _ x ↦ if x = 0 then 1 else 0
  let ν_ens : Fin 1 → Fin 2 → ℝ := fun _ x ↦ if x = 1 then 1 else 0
  let A : Set (Fin 1 → Fin 2 → Fin 2) := {x | x 0 0 = 0}
  have hP : ∀ m, IsStochasticMatrix (P_ens m) := fun _ ↦
    ⟨fun _ _ ↦ by simp [P_ens, P_unif], fun _ ↦ by simp [P_ens, P_unif]⟩
  have hPrim : P_unif.IsPrimitive :=
    ⟨fun _ _ ↦ by simp [P_unif], 1, zero_lt_one, fun _ _ ↦ by simp [P_unif]⟩
  have hIrrAper := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P_unif).mp hPrim
  have hμ : ∀ m, IsProbDist (μ_ens m) := fun _ ↦
    ⟨fun x ↦ by simp only [μ_ens]; split_ifs <;> norm_num, by simp [μ_ens]⟩
  have hν : ∀ m, IsProbDist (ν_ens m) := fun _ ↦
    ⟨fun x ↦ by simp only [ν_ens]; split_ifs <;> norm_num, by simp [ν_ens]⟩
  have hrow_map (ρ : Fin 1 → Fin 2 → ℝ) (hρ : ∀ m, IsProbDist (ρ m))
      (S : Set (Fin 2 → Fin 2)) :
      ensemblePathLaw ρ P_ens 1 ((fun x : Fin 1 → Fin 2 → Fin 2 ↦ x 0) ⁻¹' S) =
        markovPathLaw (ρ 0) (P_ens 0) 1 S := by
    have hrow := isMarkovChainRow_ensemblePathLaw hρ hP 1 0
    rw [← hrow.2, Measure.map_apply hrow.1 MeasurableSet.of_discrete]
  have hνA_real : (markovPathLaw (ν_ens 0) (P_ens 0) 1).real {p : Fin 2 → Fin 2 | p 0 = 0} = 0 := by
    rw [measureReal_markovPathLaw_eq_sum (hν 0) (hP 0) 1]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p 0 = 0
    · rw [Set.indicator_of_mem (show p ∈ {q : Fin 2 → Fin 2 | q 0 = 0} from hp)]
      simp [markovPathWeight_def, hp, ν_ens]
    · exact Set.indicator_of_notMem (show p ∉ {q : Fin 2 → Fin 2 | q 0 = 0} from hp) _
  have hνA : ensemblePathLaw ν_ens P_ens 1 A = 0 := by
    have : IsProbabilityMeasure (markovPathLaw (ν_ens 0) (P_ens 0) 1) :=
      isProbabilityMeasure_markovPathLaw (hν 0) (hP 0) 1
    change ensemblePathLaw ν_ens P_ens 1 ((fun x ↦ x 0) ⁻¹' {p | p 0 = 0}) = 0
    rw [hrow_map ν_ens hν]
    exact (measureReal_eq_zero_iff (μ := markovPathLaw (ν_ens 0) (P_ens 0) 1)).mp hνA_real
  have hμAc_real :
      (markovPathLaw (μ_ens 0) (P_ens 0) 1).real {p : Fin 2 → Fin 2 | p 0 ≠ 0} = 0 := by
    rw [measureReal_markovPathLaw_eq_sum (hμ 0) (hP 0) 1]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p 0 ≠ 0
    · rw [Set.indicator_of_mem (show p ∈ {q : Fin 2 → Fin 2 | q 0 ≠ 0} from hp)]
      simp [markovPathWeight_def, hp, μ_ens]
    · exact Set.indicator_of_notMem (show p ∉ {q : Fin 2 → Fin 2 | q 0 ≠ 0} from hp) _
  have hμA : ensemblePathLaw μ_ens P_ens 1 A = 1 := by
    have : IsProbabilityMeasure (ensemblePathLaw μ_ens P_ens 1) :=
      isProbabilityMeasure_ensemblePathLaw hμ hP 1
    have : IsProbabilityMeasure (markovPathLaw (μ_ens 0) (P_ens 0) 1) :=
      isProbabilityMeasure_markovPathLaw (hμ 0) (hP 0) 1
    have hAc : ensemblePathLaw μ_ens P_ens 1 Aᶜ = 0 := by
      change ensemblePathLaw μ_ens P_ens 1 ((fun x ↦ x 0) ⁻¹' {p | p 0 ≠ 0}) = 0
      rw [hrow_map μ_ens hμ]
      exact (measureReal_eq_zero_iff (μ := markovPathLaw (μ_ens 0) (P_ens 0) 1)).mp hμAc_real
    have htot := measure_add_measure_compl (μ := ensemblePathLaw μ_ens P_ens 1)
      (s := A) MeasurableSet.of_discrete
    rwa [hAc, add_zero, measure_univ] at htot
  have hrhs0 : EReal.exp (((1 - α⁻¹ : ℝ) : EReal) *
      ((∑ m : Fin 1, InformationTheory.renyiDiv (ENNReal.ofReal α)
        (vecMeasure (μ_ens m)) (vecMeasure (ν_ens m))) : EReal)) *
      (ensemblePathLaw ν_ens P_ens 1 A) ^ (1 - α⁻¹) = 0 := by
    rw [hνA, ENNReal.zero_rpow_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hα)), mul_zero]
  refine ⟨hP, fun _ ↦ hIrrAper.1, fun _ ↦ hIrrAper.2, hμ, hν, hμA, hrhs0, ?_⟩
  rw [hμA, hrhs0]
  exact not_le.mpr zero_lt_one

end NonstationaryEnsembleBound

/-! ### Part 2: Ensemble Paulin–Bernstein Concentration Inequality -/

section EnsemblePaulinBernstein

private lemma sq_div_le_sqrt_add_one_sub_one_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2 / 4) / (1 + x / 2) ≤ (Real.sqrt (1 + x) - 1) ^ 2 := by
  have h1x : 0 ≤ 1 + x := by linarith
  have hden : 0 < 1 + x / 2 := by linarith
  have hsqrt_le : 2 * Real.sqrt (1 + x) * (1 + x / 2) ≤ 2 + 2 * x + x ^ 2 / 4 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt h1x]
    nlinarith [sq_nonneg (x ^ 2)]
  have hexp : (Real.sqrt (1 + x) - 1) ^ 2 = 2 + x - 2 * Real.sqrt (1 + x) := by
    have hsq := Real.sq_sqrt h1x
    nlinarith
  rw [hexp, div_le_iff₀ hden]
  nlinarith

private lemma chernoff_opt_bound {α_var ε B : ℝ} (hα : 0 < α_var) (hε : 0 < ε) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ < ε / 10 ∧
      2 * α_var * (θ ^ 2 / (1 - 10 * θ / ε)) - θ * B ≤
        - (ε * B ^ 2) / (8 * α_var * ε + 20 * B) := by
  let s₁ : ℝ := 5 * B / (α_var * ε)
  have hs₁_pos : 0 < s₁ := by positivity
  let r : ℝ := Real.sqrt (1 + s₁)
  have hr_gt1 : 1 < r := Real.lt_sqrt_of_sq_lt (by linarith)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr_sq : r ^ 2 = 1 + s₁ := Real.sq_sqrt (by linarith)
  let η : ℝ := 1 - 1 / r
  have hη_pos : 0 < η := sub_pos.mpr (div_lt_one hr_pos |>.mpr hr_gt1)
  have hη_lt1 : η < 1 := sub_lt_self 1 (by positivity)
  let θ : ℝ := ε * η / 10
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < ε / 10 := by
    dsimp only [θ]; nlinarith
  refine ⟨θ, hθ_pos, hθ_lt, ?_⟩
  have h10θ : 10 * θ / ε = η := by
    dsimp only [θ]; field_simp [hε.ne']
  have h1_sub : 1 - 10 * θ / ε = 1 / r := by
    rw [h10θ]; dsimp only [η]; ring
  have hB_eq : B = α_var * ε * (r ^ 2 - 1) / 5 := by
    have hs₁_eq : r ^ 2 - 1 = 5 * B / (α_var * ε) := by linarith [hr_sq]
    rw [hs₁_eq]; field_simp [hα.ne', hε.ne']
  have hval : 2 * α_var * (θ ^ 2 / (1 - 10 * θ / ε)) - θ * B =
      - ((α_var * ε ^ 2 / 50) * (r - 1) ^ 2) := by
    rw [h1_sub, hB_eq]
    dsimp only [θ, η]
    field_simp [hr_pos.ne']
    ring
  have hrat_eq : (α_var * ε ^ 2 / 50) * ((s₁ ^ 2 / 4) / (1 + s₁ / 2)) =
      (ε * B ^ 2) / (8 * α_var * ε + 20 * B) := by
    have hden1 : 1 + s₁ / 2 ≠ 0 := by positivity
    have hden2 : 8 * α_var * ε + 20 * B ≠ 0 := by positivity
    dsimp only [s₁]
    field_simp [hα.ne', hε.ne', hden1, hden2]
    ring
  have hstep := mul_le_mul_of_nonneg_left (sq_div_le_sqrt_add_one_sub_one_sq hs₁_pos.le)
    (by positivity : 0 ≤ α_var * ε ^ 2 / 50)
  change (α_var * ε ^ 2 / 50) * ((s₁ ^ 2 / 4) / (1 + s₁ / 2)) ≤
    (α_var * ε ^ 2 / 50) * (r - 1) ^ 2 at hstep
  rw [hrat_eq] at hstep
  rw [hval, neg_div]
  linarith

/-- Stationary ensemble Paulin–Bernstein concentration inequality for a random array $X$ with
independent stationary Markov rows ($\mu_m = \pi_m$): for irreducible and aperiodic row-stochastic
matrices $P_1, \dots, P_M$, functions $f_1, \dots, f_M \colon \Omega \to \mathbb{R}$, and $s > 0$,
$\mathbb{P}_\pi(S \ge s) \le \exp(-\frac{\gamma_{\min} M T s^2}{8(1 + 1/(\gamma_{\min} T)) V +
20 \Delta s})$. -/
theorem ensemble_paulin_bernstein_stationary {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} {M T : ℕ} (hM : 0 < M) (hT : 0 < T) {X : E → Fin M → Fin (T + 1) → Ω}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (stationaryDist (P_ens m)) (P_ens m))
    (f : Fin M → Ω → ℝ) {s : ℝ} (hs : 0 < s) :
    let π := fun m ↦ stationaryDist (P_ens m)
    let mean_f := fun m ↦ ∑ x : Ω, π m x * f m x
    let Δ := Finset.univ.sup' (@Finset.univ_nonempty (Fin M) _ ⟨⟨0, hM⟩⟩)
      (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f m x - mean_f m|))
    let V := ((M : ℝ)⁻¹) * ∑ m : Fin M, ∑ x : Ω, (f m x - mean_f m) ^ 2 * π m x
    let γ_min := minPseudoSpectralGap P_ens
    P₀.real {e | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
        ∑ m : Fin M, ∑ t : Fin T, (f m (X e m t.castSucc) - mean_f m)} ≤
      Real.exp (- (γ_min * (M : ℝ) * (T : ℝ) * s ^ 2) /
        (8 * (1 + 1 / (γ_min * (T : ℝ))) * V + 20 * Δ * s)) := by
  intro π mean_f Δ V γ_min
  change P₀.real (X ⁻¹' {x | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
    ∑ m : Fin M, ∑ t : Fin T, (f m (x m t.castSucc) - mean_f m)}) ≤ _
  rw [measureReal_preimage_eq_ensemblePathLaw hIndep hMC]
  let hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := @Finset.univ_nonempty (Fin M) _ ⟨⟨0, hM⟩⟩
  let Δ_m : Fin M → ℝ := fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f m x - mean_f m|)
  let V_m : Fin M → ℝ := fun m ↦ ∑ x : Ω, (f m x - mean_f m) ^ 2 * π m x
  let γ_m : Fin M → ℝ := fun m ↦ pseudoSpectralGap (P_ens m)
  let Q_π := ensemblePathLaw π P_ens T
  have hπ_prob : ∀ m, IsProbDist (π m) := fun m ↦ stationaryDist_isProbDist (P_ens m)
  have hπ_pos : ∀ m x, 0 < π m x := fun m ↦ stationaryDist_pos (hP m) (hIrr m)
  have : IsProbabilityMeasure Q_π := isProbabilityMeasure_ensemblePathLaw hπ_prob hP T
  obtain ⟨x_arb⟩ := ‹Nonempty Ω›
  have hΔm_nn (m : Fin M) : 0 ≤ Δ_m m :=
    (abs_nonneg _).trans (Finset.le_sup' (fun x ↦ |f m x - mean_f m|) (Finset.mem_univ x_arb))
  have hΔ_nn : 0 ≤ Δ := (hΔm_nn ⟨0, hM⟩).trans (Finset.le_sup' Δ_m (Finset.mem_univ ⟨0, hM⟩))
  rcases hΔ_nn.eq_or_lt with hΔ0 | hΔ_pos
  · have hzero (m : Fin M) (x : Ω) : f m x - mean_f m = 0 := by
      have hle : |f m x - mean_f m| ≤ 0 :=
        ((Finset.le_sup' (fun y ↦ |f m y - mean_f m|) (Finset.mem_univ x)).trans
          (Finset.le_sup' Δ_m (Finset.mem_univ m))).trans_eq hΔ0.symm
      exact abs_nonpos_iff.mp hle
    have hempty : {x : Fin M → Fin (T + 1) → Ω | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
        ∑ m : Fin M, ∑ t : Fin T, (f m (x m t.castSucc) - mean_f m)} = ∅ := by
      ext x; simp [hzero, not_le.mpr hs]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hMT_pos : 0 < (M : ℝ) * (T : ℝ) := mul_pos hM_pos hT_pos
    have hγ_min_pos : 0 < γ_min := minPseudoSpectralGap_pos hM hP hIrr hAper
    have hγm_pos : ∀ m, 0 < γ_m m := fun m ↦ pseudoSpectralGap_pos (hP m) (hIrr m) (hAper m)
    obtain ⟨m₀, _, hm₀_eq⟩ := Finset.exists_mem_eq_sup' hM_ne Δ_m
    have hΔm₀_pos : 0 < Δ_m m₀ := hm₀_eq ▸ hΔ_pos
    obtain ⟨x₀, _, hx₀_eq⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x ↦ |f m₀ x - mean_f m₀|)
    have hx₀_pos : 0 < |f m₀ x₀ - mean_f m₀| := hx₀_eq ▸ hΔm₀_pos
    have hVm_nn (m : Fin M) : 0 ≤ V_m m :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (hπ_pos m x).le
    have hVm₀_pos : 0 < V_m m₀ := by
      have hsq_pos : 0 < (f m₀ x₀ - mean_f m₀) ^ 2 := by
        rw [← sq_abs]; exact pow_pos hx₀_pos 2
      dsimp only [V_m]
      exact lt_of_lt_of_le (mul_pos hsq_pos (hπ_pos m₀ x₀))
        (Finset.single_le_sum (f := fun x ↦ (f m₀ x - mean_f m₀) ^ 2 * π m₀ x)
          (fun x _ ↦ mul_nonneg (sq_nonneg _) (hπ_pos m₀ x).le) (Finset.mem_univ x₀))
    have hsumV_pos : 0 < ∑ m : Fin M, V_m m :=
      lt_of_lt_of_le hVm₀_pos (Finset.single_le_sum (fun m _ ↦ hVm_nn m) (Finset.mem_univ m₀))
    have hV_pos : 0 < V := mul_pos (inv_pos.mpr hM_pos) hsumV_pos
    let g : Fin M → Ω → ℝ := fun m x ↦ if 0 < Δ_m m then (f m x - mean_f m) / Δ_m m else 0
    have hg_mul (m : Fin M) (x : Ω) : Δ_m m * g m x = f m x - mean_f m := by
      dsimp only [g]; split_ifs with hm
      · exact mul_div_cancel₀ _ hm.ne'
      · have hm0 : Δ_m m = 0 := le_antisymm (not_lt.mp hm) (hΔm_nn m)
        have hx0 : |f m x - mean_f m| ≤ 0 :=
          (Finset.le_sup' (fun y ↦ |f m y - mean_f m|) (Finset.mem_univ x)).trans_eq hm0
        rw [hm0, zero_mul, abs_nonpos_iff.mp hx0]
    let S_row : Fin M → (Fin (T + 1) → Ω) → ℝ := fun m p ↦ ∑ t : Fin T, g m (p t.castSucc)
    let S_pos : Finset (Fin M) := Finset.univ.filter (fun m ↦ 0 < Δ_m m)
    have hS_pos_ne : S_pos.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hΔm₀_pos⟩⟩
    let ε : ℝ := S_pos.inf' hS_pos_ne (fun m ↦ γ_m m / Δ_m m)
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS_pos_ne).mpr fun m hm ↦
      div_pos (hγm_pos m) (Finset.mem_filter.mp hm).2
    have hε_ge : γ_min / Δ ≤ ε := Finset.le_inf' hS_pos_ne _ fun m hm ↦ by
      have hm_pos : 0 < Δ_m m := (Finset.mem_filter.mp hm).2
      have hm_le : Δ_m m ≤ Δ := Finset.le_sup' Δ_m (Finset.mem_univ m)
      have hγ_le : γ_min ≤ γ_m m := minPseudoSpectralGap_le hM P_ens m
      exact (div_le_div_of_nonneg_left hγ_min_pos.le hm_pos hm_le).trans
        (div_le_div_of_nonneg_right hγ_le hm_pos.le)
    let α_var : ℝ := ∑ m : Fin M, V_m m * (((T : ℝ) + 1 / γ_m m) / γ_m m)
    have hα_var_pos : 0 < α_var := by
      have ht_m (m : Fin M) : 0 < ((T : ℝ) + 1 / γ_m m) / γ_m m :=
        div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg T) (div_pos zero_lt_one (hγm_pos m)))
          (hγm_pos m)
      dsimp only [α_var]
      exact lt_of_lt_of_le (mul_pos hVm₀_pos (ht_m m₀))
        (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hVm_nn m) (ht_m m).le)
          (Finset.mem_univ m₀))
    have hrow_mgf (θ : ℝ) (hθ_pos : 0 < θ) (hθ_lt : θ < ε / 10) (m : Fin M) :
        ∫ p, Real.exp (θ * (Δ_m m * S_row m p)) ∂(markovPathLaw (π m) (P_ens m) T) ≤
          Real.exp (2 * V_m m * (((T : ℝ) + 1 / γ_m m) / γ_m m) *
            (θ ^ 2 / (1 - 10 * θ / ε))) := by
      have : IsProbabilityMeasure (markovPathLaw (π m) (P_ens m) T) :=
        isProbabilityMeasure_markovPathLaw (hπ_prob m) (hP m) T
      have h10ε_pos : 0 < 1 - 10 * θ / ε := by
        rw [sub_pos, div_lt_one hε_pos]; linarith
      by_cases hm_pos : 0 < Δ_m m
      · have hm_mem : m ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_pos⟩
        have hε_le : ε ≤ γ_m m / Δ_m m := Finset.inf'_le (fun k ↦ γ_m k / Δ_m k) hm_mem
        have hΔε_le : Δ_m m * ε ≤ γ_m m := by
          have := (le_div_iff₀ hm_pos).mp hε_le; linarith
        set θ' : ℝ := Δ_m m * θ
        have hθ'_pos : 0 < θ' := mul_pos hm_pos hθ_pos
        have hθ'_lt : θ' < γ_m m / 10 := by
          dsimp only [θ']; nlinarith
        obtain ⟨k, hk, hk_eq⟩ := exists_pos_nat_pseudoSpectralGap_eq (hP m) (hIrr m) (hAper m)
        have hg_mean : ∑ x : Ω, π m x * g m x = 0 := by
          have hg_def (x : Ω) : g m x = (f m x - mean_f m) / Δ_m m := by
            dsimp only [g]; rw [ite_eq_left hm_pos]
          simp_rw [hg_def, ← mul_div_assoc]
          rw [← Finset.sum_div]
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ_prob m).sum_eq_one, one_mul]
          dsimp only [mean_f]; rw [sub_self, zero_div]
        have hg_bdd (x : Ω) : |g m x| ≤ 1 := by
          dsimp only [g]; rw [ite_eq_left hm_pos, abs_div, abs_of_pos hm_pos]
          exact (div_le_one hm_pos).mpr
            (Finset.le_sup' (fun y ↦ |f m y - mean_f m|) (Finset.mem_univ x))
        rw [integral_markovPathLaw_eq_sum (hπ_prob m) (hP m) T]
        have hlhs_eq :
            ∑ p : Fin (T + 1) → Ω, markovPathWeight (π m) (P_ens m) p *
                Real.exp (θ * (Δ_m m * S_row m p)) =
              ∑ p : Fin (T + 1) → Ω,
                (π m (p 0) * ∏ t : Fin T, P_ens m (p t.castSucc) (p t.succ)) *
                  Real.exp (θ' * ∑ t : Fin T, g m (p t.castSucc)) :=
          Finset.sum_congr rfl fun p _ ↦ by
            simp only [markovPathWeight_def, θ', S_row]; congr 2; ring
        rw [hlhs_eq]
        refine (nonreversible_paulin_modulo_mgf_bound (hπ_prob m) (hπ_pos m) (hP m)
          (stationaryDist_isStationaryMeasure (hP m) (hIrr m)) hk (hγm_pos m) hk_eq hg_mean hg_bdd
          T hθ'_pos hθ'_lt).trans (Real.exp_le_exp.mpr ?_)
        have hvar_eq : (∑ x : Ω, π m x * (g m x) ^ 2) * θ' ^ 2 = V_m m * θ ^ 2 := by
          dsimp only [θ', V_m]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [g]; rw [ite_eq_left hm_pos]; field_simp [hm_pos.ne']
        have hden_ge : 1 - 10 * θ / ε ≤ 1 - 10 * θ' / γ_m m := by
          have hratio : θ' / γ_m m ≤ θ / ε := by
            rw [div_le_div_iff₀ (hγm_pos m) hε_pos]; dsimp only [θ']; nlinarith
          rw [mul_div_assoc, mul_div_assoc]
          linarith
        have hcoef_nn : 0 ≤ 2 * (((T : ℝ) + 1 / γ_m m) / γ_m m) := by
          have := hγm_pos m; positivity
        calc 2 * (∑ x : Ω, π m x * (g m x) ^ 2) * (((T : ℝ) + 1 / γ_m m) / γ_m m) *
              (θ' ^ 2 / (1 - 10 * θ' / γ_m m))
            = 2 * (((T : ℝ) + 1 / γ_m m) / γ_m m) *
                (((∑ x : Ω, π m x * (g m x) ^ 2) * θ' ^ 2) / (1 - 10 * θ' / γ_m m)) := by ring
          _ = 2 * (((T : ℝ) + 1 / γ_m m) / γ_m m) *
                ((V_m m * θ ^ 2) / (1 - 10 * θ' / γ_m m)) := by rw [hvar_eq]
          _ ≤ 2 * (((T : ℝ) + 1 / γ_m m) / γ_m m) *
                ((V_m m * θ ^ 2) / (1 - 10 * θ / ε)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (mul_nonneg (hVm_nn m) (sq_nonneg θ)) h10ε_pos hden_ge)
              hcoef_nn
          _ = 2 * V_m m * (((T : ℝ) + 1 / γ_m m) / γ_m m) * (θ ^ 2 / (1 - 10 * θ / ε)) := by ring
      · have hm0 : Δ_m m = 0 := le_antisymm (not_lt.mp hm_pos) (hΔm_nn m)
        simp only [hm0, zero_mul, mul_zero, Real.exp_zero, integral_const, Measure.real,
          measure_univ, ENNReal.toReal_one, one_smul]
        refine Real.one_le_exp ?_
        have := hγm_pos m
        exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hVm_nn m)) (by positivity))
          (div_nonneg (sq_nonneg θ) h10ε_pos.le)
    let Z : (Fin M → Fin (T + 1) → Ω) → ℝ := fun x ↦ ∑ m : Fin M, Δ_m m * S_row m (x m)
    have hZ_eq (x : Fin M → Fin (T + 1) → Ω) :
        ∑ m : Fin M, ∑ t : Fin T, (f m (x m t.castSucc) - mean_f m) = Z x :=
      Finset.sum_congr rfl fun m _ ↦ by
        dsimp only [S_row]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ (hg_mul m (x m t.castSucc)).symm
    have hens_mgf (θ : ℝ) (hθ_pos : 0 < θ) (hθ_lt : θ < ε / 10) :
        ∫ x, Real.exp (θ * Z x) ∂Q_π ≤ Real.exp (2 * α_var * (θ ^ 2 / (1 - 10 * θ / ε))) := by
      have hexp_prod : (fun x : Fin M → Fin (T + 1) → Ω ↦ Real.exp (θ * Z x)) =
          fun x ↦ ∏ m : Fin M, Real.exp (θ * (Δ_m m * S_row m (x m))) := by
        ext x; dsimp only [Z]; rw [Finset.mul_sum, Real.exp_sum]
      have hIndep_π := iIndepFun_ensemblePathLaw hπ_prob hP T
      dsimp only [Q_π]
      rw [hexp_prod, hIndep_π.integral_fun_prod_comp
        (f := fun m p ↦ Real.exp (θ * (Δ_m m * S_row m p)))
        (fun m ↦ (measurable_pi_apply m).aemeasurable)
        (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)]
      have hcoord (m : Fin M) :
          ∫ x, Real.exp (θ * (Δ_m m * S_row m (x m))) ∂(ensemblePathLaw π P_ens T) =
            ∫ p, Real.exp (θ * (Δ_m m * S_row m p)) ∂(markovPathLaw (π m) (P_ens m) T) := by
        have hrow := isMarkovChainRow_ensemblePathLaw hπ_prob hP T m
        rw [← hrow.2, integral_map hrow.1.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      simp_rw [hcoord]
      calc ∏ m : Fin M, ∫ p, Real.exp (θ * (Δ_m m * S_row m p)) ∂(markovPathLaw (π m) (P_ens m) T)
          ≤ ∏ m : Fin M, Real.exp (2 * V_m m * (((T : ℝ) + 1 / γ_m m) / γ_m m) *
              (θ ^ 2 / (1 - 10 * θ / ε))) := by
            gcongr with m; exact hrow_mgf θ hθ_pos hθ_lt m
        _ = Real.exp (2 * α_var * (θ ^ 2 / (1 - 10 * θ / ε))) := by
            rw [← Real.exp_sum]
            congr 1
            dsimp only [α_var]
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    set B : ℝ := (M : ℝ) * (T : ℝ) * s
    have hB_pos : 0 < B := mul_pos hMT_pos hs
    obtain ⟨θ, hθ_pos, hθ_lt, hθ_opt⟩ := chernoff_opt_bound hα_var_pos hε_pos hB_pos
    let E_s : Set (Fin M → Fin (T + 1) → Ω) :=
      {x | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
        ∑ m : Fin M, ∑ t : Fin T, (f m (x m t.castSucc) - mean_f m)}
    have hmarkov : Q_π.real E_s ≤
        Real.exp (2 * α_var * (θ ^ 2 / (1 - 10 * θ / ε)) - θ * B) := by
      have hpt (x : Fin M → Fin (T + 1) → Ω) :
          E_s.indicator (fun _ ↦ Real.exp (θ * B)) x ≤ Real.exp (θ * Z x) := by
        by_cases hx : x ∈ E_s
        · rw [Set.indicator_of_mem hx]
          have hZx : B ≤ Z x := by
            have hx' : s ≤ (1 / ((M : ℝ) * (T : ℝ))) * Z x := by
              simpa only [E_s, Set.mem_ofPred_eq, hZ_eq x] using hx
            dsimp only [B]
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hMT_pos] at hx'
            linarith
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZx hθ_pos.le)
        · rw [Set.indicator_of_notMem hx]
          exact (Real.exp_pos _).le
      have hint := integral_mono (μ := Q_π) Integrable.of_finite Integrable.of_finite hpt
      rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul] at hint
      have hdiv := (le_div_iff₀ (Real.exp_pos (θ * B))).mpr
        (hint.trans (hens_mgf θ hθ_pos hθ_lt))
      rwa [← Real.exp_sub] at hdiv
    refine hmarkov.trans ((Real.exp_le_exp.mpr hθ_opt).trans (Real.exp_le_exp.mpr ?_))
    have hα_le : α_var ≤ (((T : ℝ) + 1 / γ_min) / γ_min) * ((M : ℝ) * V) := by
      have hMV : (M : ℝ) * V = ∑ m : Fin M, V_m m := by
        dsimp only [V]; rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      rw [hMV, mul_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hVm_nn m)
      have hγ_le : γ_min ≤ γ_m m := minPseudoSpectralGap_le hM P_ens m
      have hinv_le : 1 / γ_m m ≤ 1 / γ_min :=
        div_le_div_of_nonneg_left zero_le_one hγ_min_pos hγ_le
      exact (div_le_div_of_nonneg_right (by linarith) (hγm_pos m).le).trans
        (div_le_div_of_nonneg_left (by positivity) hγ_min_pos hγ_le)
    have hBε_le : B / ε ≤ B * Δ / γ_min := by
      have h1 := div_le_div_of_nonneg_left hB_pos.le (div_pos hγ_min_pos hΔ_pos) hε_ge
      rwa [div_div_eq_mul_div] at h1
    have hden_pos : 0 < 8 * α_var + 20 * (B / ε) := by positivity
    have hden_rhs_pos : 0 < 8 * (1 + 1 / (γ_min * (T : ℝ))) * V + 20 * Δ * s := by positivity
    have hden_le : 8 * α_var + 20 * (B / ε) ≤
        ((M : ℝ) * (T : ℝ) / γ_min) * (8 * (1 + 1 / (γ_min * (T : ℝ))) * V + 20 * Δ * s) := by
      have h1 : (((T : ℝ) + 1 / γ_min) / γ_min) * ((M : ℝ) * V) =
          ((M : ℝ) * (T : ℝ) / γ_min) * ((1 + 1 / (γ_min * (T : ℝ))) * V) := by
        field_simp [hγ_min_pos.ne', hT_pos.ne']
      have h2 : B * Δ / γ_min = ((M : ℝ) * (T : ℝ) / γ_min) * (Δ * s) := by
        dsimp only [B]; ring
      linarith
    have hrew1 : (ε * B ^ 2) / (8 * α_var * ε + 20 * B) = B ^ 2 / (8 * α_var + 20 * (B / ε)) := by
      have hd1 : 8 * α_var * ε + 20 * B ≠ 0 := by positivity
      field_simp [hε_pos.ne', hd1, hden_pos.ne']
    have hrew2 : B ^ 2 / (((M : ℝ) * (T : ℝ) / γ_min) *
        (8 * (1 + 1 / (γ_min * (T : ℝ))) * V + 20 * Δ * s)) =
        (γ_min * (M : ℝ) * (T : ℝ) * s ^ 2) /
          (8 * (1 + 1 / (γ_min * (T : ℝ))) * V + 20 * Δ * s) := by
      dsimp only [B]
      field_simp [hγ_min_pos.ne', hM_pos.ne', hT_pos.ne', hden_rhs_pos.ne']
    have hquot_ge :
        (γ_min * (M : ℝ) * (T : ℝ) * s ^ 2) /
          (8 * (1 + 1 / (γ_min * (T : ℝ))) * V + 20 * Δ * s) ≤
          (ε * B ^ 2) / (8 * α_var * ε + 20 * B) := by
      rw [hrew1, ← hrew2]
      exact div_le_div_of_nonneg_left (sq_nonneg B) hden_pos hden_le
    rw [neg_div, neg_div]
    linarith

/-- Ensemble Paulin–Bernstein concentration inequality for additive functionals of $M$ independent
heterogeneous and nonstationary Markov chains with irreducible aperiodic transition matrices: for
any $f_1, \dots, f_M \colon \Omega \to \mathbb{R}$ and $s > 0$,
$\mathbb{P}(S \ge s) \le \exp(-\frac{\gamma_{\min} M T s^2}{16(1 + 1/(\gamma_{\min} T)) V +
40 \Delta s} + \frac{1}{2} M \eta)$. -/
theorem ensemble_paulin_bernstein {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} {μ_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hP : ∀ m, IsStochasticMatrix (P_ens m)) (hIrr : ∀ m, (P_ens m).IsIrreducible)
    (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    (f : Fin M → Ω → ℝ) {s : ℝ} (hs : 0 < s) :
    let π := fun m ↦ stationaryDist (P_ens m)
    let mean_f := fun m ↦ ∑ x : Ω, π m x * f m x
    let Δ := Finset.univ.sup' (@Finset.univ_nonempty (Fin M) _ ⟨⟨0, hM⟩⟩)
      (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f m x - mean_f m|))
    let V := ((M : ℝ)⁻¹) * ∑ m : Fin M, ∑ x : Ω, (f m x - mean_f m) ^ 2 * π m x
    let γ_min := minPseudoSpectralGap P_ens
    P₀.real {e | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
        ∑ m : Fin M, ∑ t : Fin T, (f m (X e m t.castSucc) - mean_f m)} ≤
      Real.exp (- (γ_min * (M : ℝ) * (T : ℝ) * s ^ 2) /
        (16 * (1 + 1 / (γ_min * (T : ℝ))) * V + 40 * Δ * s) +
        (1 / 2 : ℝ) * (M : ℝ) * renyiNonstationarity μ_ens P_ens) := by
  intro π mean_f Δ V γ_min
  let A : Set (Fin M → Fin (T + 1) → Ω) :=
    {x | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
      ∑ m : Fin M, ∑ t : Fin T, (f m (x m t.castSucc) - mean_f m)}
  change P₀.real (X ⁻¹' A) ≤ _
  have hπ_prob : ∀ m, IsProbDist (π m) := fun m ↦ stationaryDist_isProbDist (P_ens m)
  have hns := nonstationary_markov_ensemble_stationary_bound hμ hP hIrr hIndep hMC A
  have hstat : (ensemblePathLaw π P_ens T).real A ≤
      Real.exp (- (γ_min * (M : ℝ) * (T : ℝ) * s ^ 2) /
        (8 * (1 + 1 / (γ_min * (T : ℝ))) * V + 20 * Δ * s)) :=
    ensemble_paulin_bernstein_stationary (X := id) hM hT hP hIrr hAper
      (iIndepFun_ensemblePathLaw hπ_prob hP T) (isMarkovChainRow_ensemblePathLaw hπ_prob hP T) f hs
  refine hns.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hstat)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  have hhalf (N D : ℝ) : (-N / D) * (1 / 2 : ℝ) = -N / (2 * D) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [hhalf, show 16 * (1 + 1 / (γ_min * (T : ℝ))) * V + 40 * Δ * s =
    2 * (8 * (1 + 1 / (γ_min * (T : ℝ))) * V + 20 * Δ * s) by ring]
  ring

end EnsemblePaulinBernstein

/-! ### Part 3: Concentration of Empirical State Frequencies -/

section StateFrequencyConcentration

private lemma one_sided_state_frequency_concentration {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} {μ_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hP : ∀ m, IsStochasticMatrix (P_ens m)) (hIrr : ∀ m, (P_ens m).IsIrreducible)
    (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    (i : Ω) (sgn : ℝ) (hsgn : |sgn| = 1) {s : ℝ} (hs : 0 < s) :
    P₀.real {e | s ≤ sgn * ((stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) -
        avgStationaryDist P_ens i)} ≤
      Real.exp (- (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * s ^ 2) /
        (16 * (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) * avgStationaryDist P_ens i +
          40 * s) +
        (1 / 2 : ℝ) * (M : ℝ) * renyiNonstationarity μ_ens P_ens) := by
  generalize hf_def : (fun (_ : Fin M) (x : Ω) ↦ sgn * (if x = i then (1 : ℝ) else 0)) = f
  have hf_apply (m : Fin M) (x : Ω) : f m x = sgn * (if x = i then (1 : ℝ) else 0) :=
    congrFun (congrFun hf_def.symm m) x
  let π := fun m ↦ stationaryDist (P_ens m)
  let mean_f := fun m ↦ ∑ x : Ω, π m x * f m x
  have hmean (m : Fin M) : mean_f m = sgn * π m i := by
    dsimp only [mean_f]
    simp_rw [hf_apply, show ∀ x : Ω, π m x * (sgn * if x = i then (1 : ℝ) else 0) =
        if x = i then sgn * π m i else 0 from fun x ↦ by
      split_ifs with h <;> [subst h; skip] <;> ring]
    simp
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have havg_eq (e : E) :
      (1 / ((M : ℝ) * (T : ℝ))) *
        ∑ m : Fin M, ∑ t : Fin T, (f m (X e m t.castSucc) - mean_f m) =
      sgn * ((stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) - avgStationaryDist P_ens i) := by
    simp_rw [hmean, hf_apply, show ∀ (m : Fin M) (t : Fin T),
        sgn * (if X e m t.castSucc = i then (1 : ℝ) else 0) - sgn * π m i =
          sgn * ((if X e m t.castSucc = i then (1 : ℝ) else 0) - π m i) from
      fun _ _ ↦ by ring, ← Finset.mul_sum]
    have hsum_inner :
        ∑ m : Fin M, ∑ t : Fin T, ((if X e m t.castSucc = i then (1 : ℝ) else 0) - π m i) =
          (stateCount (X e) i : ℝ) - (T : ℝ) * ∑ m : Fin M, π m i := by
      have hrow (m : Fin M) :
          ∑ t : Fin T, ((if X e m t.castSucc = i then (1 : ℝ) else 0) - π m i) =
            (rowStateCount (X e) m i : ℝ) - (T : ℝ) * π m i := by
        rw [Finset.sum_sub_distrib, ← cast_rowStateCount_eq_sum_ite, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [hrow]
      rw [Finset.sum_sub_distrib, ← cast_stateCount, ← Finset.mul_sum]
    rw [hsum_inner, avgStationaryDist_apply]
    dsimp only [π]
    field_simp [hM_ne, hT_ne]
  have hevent :
      {e : E | s ≤ sgn * ((stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) -
        avgStationaryDist P_ens i)} =
      {e : E | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
        ∑ m : Fin M, ∑ t : Fin T, (f m (X e m t.castSucc) - mean_f m)} := by
    ext e; simp only [Set.mem_ofPred_eq, havg_eq e]
  rw [hevent]
  let Δ := Finset.univ.sup' (@Finset.univ_nonempty (Fin M) _ ⟨⟨0, hM⟩⟩)
    (fun m ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f m x - mean_f m|))
  let V := ((M : ℝ)⁻¹) * ∑ m : Fin M, ∑ x : Ω, (f m x - mean_f m) ^ 2 * π m x
  obtain ⟨x_arb⟩ := ‹Nonempty Ω›
  have hΔ_nn : 0 ≤ Δ :=
    (abs_nonneg _).trans ((Finset.le_sup' (fun x ↦ |f ⟨0, hM⟩ x - mean_f ⟨0, hM⟩|)
      (Finset.mem_univ x_arb)).trans
      (Finset.le_sup' (fun m ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ |f m x - mean_f m|)) (Finset.mem_univ ⟨0, hM⟩)))
  rcases hΔ_nn.eq_or_lt with hΔ0 | hΔ_pos
  · have hzero (m : Fin M) (x : Ω) : f m x - mean_f m = 0 := by
      have hle : |f m x - mean_f m| ≤ 0 :=
        ((Finset.le_sup' (fun y ↦ |f m y - mean_f m|) (Finset.mem_univ x)).trans
          (Finset.le_sup' (fun k ↦ Finset.univ.sup' Finset.univ_nonempty
            (fun y ↦ |f k y - mean_f k|)) (Finset.mem_univ m))).trans_eq hΔ0.symm
      exact abs_nonpos_iff.mp hle
    have hempty : {e : E | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
        ∑ m : Fin M, ∑ t : Fin T, (f m (X e m t.castSucc) - mean_f m)} = ∅ := by
      ext e; simp [hzero, not_le.mpr hs]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hb : P₀.real {e | s ≤ (1 / ((M : ℝ) * (T : ℝ))) *
        ∑ m : Fin M, ∑ t : Fin T, (f m (X e m t.castSucc) - mean_f m)} ≤
      Real.exp (- (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * s ^ 2) /
        (16 * (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) * V + 40 * Δ * s) +
        (1 / 2 : ℝ) * (M : ℝ) * renyiNonstationarity μ_ens P_ens) :=
      ensemble_paulin_bernstein hM hT hμ hP hIrr hAper hIndep hMC f hs
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    have hsgn_sq : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
    have hπ_prob (m : Fin M) : IsProbDist (π m) := stationaryDist_isProbDist (P_ens m)
    have hπ_le1 (m : Fin M) : π m i ≤ 1 :=
      (Finset.single_le_sum (fun y _ ↦ (hπ_prob m).nonneg y) (Finset.mem_univ i)).trans_eq
        (hπ_prob m).sum_eq_one
    have hΔ_le1 : Δ ≤ 1 :=
      Finset.sup'_le _ _ fun m _ ↦ Finset.sup'_le _ _ fun x _ ↦ by
        rw [hmean m, hf_apply, show sgn * (if x = i then (1 : ℝ) else 0) - sgn * π m i =
            sgn * ((if x = i then (1 : ℝ) else 0) - π m i) by ring,
          abs_mul, hsgn, one_mul]
        have h0 := (hπ_prob m).nonneg i
        have h1 := hπ_le1 m
        split_ifs <;> [rw [abs_of_nonneg (by linarith)]; rw [zero_sub, abs_neg, abs_of_nonneg h0]]
        <;> linarith
    have hV_nn : 0 ≤ V := mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) ((hπ_prob m).nonneg x))
    have hV_le : V ≤ avgStationaryDist P_ens i := by
      dsimp only [V]
      rw [avgStationaryDist_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
      have hexp (x : Ω) : (f m x - mean_f m) ^ 2 * π m x =
          (if x = i then (1 - 2 * π m i) * π m i else 0) + (π m i) ^ 2 * π m x := by
        rw [hmean m, hf_apply]
        split_ifs with hx
        · subst hx; linear_combination (1 - π m x) ^ 2 * π m x * hsgn_sq
        · linear_combination (π m i) ^ 2 * π m x * hsgn_sq
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i),
        ← Finset.mul_sum, (hπ_prob m).sum_eq_one, mul_one]
      nlinarith [sq_nonneg (π m i)]
    have hγ_pos : 0 < minPseudoSpectralGap P_ens := minPseudoSpectralGap_pos hM hP hIrr hAper
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hden1_pos :
        0 < 16 * (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) * V + 40 * Δ * s := by
      positivity
    have hden_le :
        16 * (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) * V + 40 * Δ * s ≤
          16 * (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) * avgStationaryDist P_ens i +
            40 * s := by
      have hc1 : 0 ≤ 16 * (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hV_le hc1]
    have hquot_ge := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * s ^ 2)
      hden1_pos hden_le
    rw [neg_div, neg_div]
    linarith

/-- Two-sided concentration inequality for the empirical state-visit frequency $N_i / (M T)$ around
the ensemble-averaged stationary distribution $\bar{\pi}_i$ for $M$ independent heterogeneous and
nonstationary irreducible aperiodic Markov chains: for every state $i \in \Omega$ and $s > 0$,
$\mathbb{P}(|N_i / (M T) - \bar{\pi}_i| \ge s) \le 2 \exp(-\frac{\gamma_{\min} M T s^2}
{16(1 + 1/(\gamma_{\min} T)) \bar{\pi}_i + 40 s} + \frac{1}{2} M \eta)$. -/
theorem state_frequency_concentration {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} {μ_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hP : ∀ m, IsStochasticMatrix (P_ens m)) (hIrr : ∀ m, (P_ens m).IsIrreducible)
    (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    (i : Ω) {s : ℝ} (hs : 0 < s) :
    P₀.real {e | s ≤ |(stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) -
        avgStationaryDist P_ens i|} ≤
      2 * Real.exp (- (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * s ^ 2) /
        (16 * (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) * avgStationaryDist P_ens i +
          40 * s) +
        (1 / 2 : ℝ) * (M : ℝ) * renyiNonstationarity μ_ens P_ens) := by
  have hunion :
      {e : E | s ≤ |(stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) -
        avgStationaryDist P_ens i|} =
      {e : E | s ≤ (1 : ℝ) * ((stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) -
        avgStationaryDist P_ens i)} ∪
      {e : E | s ≤ (-1 : ℝ) * ((stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) -
        avgStationaryDist P_ens i)} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_union, one_mul, neg_one_mul, le_abs]
  rw [hunion]
  have hpos := one_sided_state_frequency_concentration hM hT hμ hP hIrr hAper hIndep hMC
    i 1 (by norm_num) hs
  have hneg := one_sided_state_frequency_concentration hM hT hμ hP hIrr hAper hIndep hMC
    i (-1) (by norm_num) hs
  linarith [measureReal_union_le (μ := P₀)
    {e : E | s ≤ (1 : ℝ) * ((stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) -
      avgStationaryDist P_ens i)}
    {e : E | s ≤ (-1 : ℝ) * ((stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) -
      avgStationaryDist P_ens i)}]

/-- Two-sided concentration inequality stated directly for the empirical state-visit distribution
`empiricalDist (X e) i` around `avgStationaryDist P_ens i`. -/
theorem empiricalDist_concentration {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} {μ_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hP : ∀ m, IsStochasticMatrix (P_ens m)) (hIrr : ∀ m, (P_ens m).IsIrreducible)
    (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    (i : Ω) {s : ℝ} (hs : 0 < s) :
    P₀.real {e | s ≤ |empiricalDist (X e) i - avgStationaryDist P_ens i|} ≤
      2 * Real.exp (- (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * s ^ 2) /
        (16 * (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) * avgStationaryDist P_ens i +
          40 * s) +
        (1 / 2 : ℝ) * (M : ℝ) * renyiNonstationarity μ_ens P_ens) :=
  state_frequency_concentration hM hT hμ hP hIrr hAper hIndep hMC i hs

end StateFrequencyConcentration

end Papers.arxiv_2506_20325
