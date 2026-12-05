module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.BipartiteMatching
public import «Papers».arxiv_2507_08108.CentralRankingBounds
public import «Papers».arxiv_2507_08108.CentralRankingL1
public import «Papers».arxiv_2507_08108.ParameterEstimation

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Independence.InfinitePi

/-!
# End-to-End Two-Step MLE Convergence (`arXiv:2507.08108v1`)

This module combines Step 1 central-ranking estimation (`BipartiteMatching`, `CentralRanking`,
`CentralRankingBounds`, `CentralRankingL1`) with Step 2 parameter estimation (`Identifiability`,
`ParameterEstimation`) into unified end-to-end theorems for Algorithm 1 (`\label{alg:onepass_mle}`)
under standard Lean axioms:

1. **Deterministic Step 1 bipartite-matching estimator**: `step1CentralRanking` selects an exact
   minimizer of the empirical $L_1$ objective via minimum-weight perfect bipartite matching
   (`step1CentralRanking_isMinOn`, `step1CentralRanking_matching_isMinOn`).
2. **End-to-end two-step exact MLE (`Theorem 2.4`, `\label{thm:main_mle}`)**:
   `twoStepMallowsMLE_consistent_and_asymptoticallyNormal` (`n ≥ 3, α₀ ≥ 1`) and
   `twoStepMallowsMLE_consistent_and_asymptoticallyNormal_le_seven` (`3 ≤ n ≤ 7, α₀ > 0`) prove
   simultaneously—for any Step 1 minimum-weight perfect-matching central ranking estimator
   $\hat{\sigma}_m$ and Step 2 MLE $\hat{\theta}_m$ on compact $\Theta \subseteq (0, \infty)^2$
   with $(\alpha_0, \beta_0) \in \mathrm{int}(\Theta)$—that $\hat{\sigma}_m = \sigma_0$
   eventually almost surely, $\mathbb{P}(\hat{\sigma}_m \ne \sigma_0)$ satisfies the sharp
   Hoeffding concentration bound, $\hat{\theta}_m \to (\alpha_0, \beta_0)$ almost surely and in
   probability, and $\sqrt{m}\,(\hat{\theta}_m - (\alpha_0, \beta_0)) \xrightarrow{d}
   \mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$.
3. **End-to-end two-step approximate-score estimator (`Theorem 2.6`)**:
   - `twoStepMallowsApproxMLE_asymptoticallyNormal` transfers asymptotic normality under an
     explicit consistency hypothesis for arbitrary $(n \ge 3, \Theta)$;
   - `twoStepMallowsApproxMLE_localBall` (`n ≥ 3, α₀ ≥ 1`) and
     `twoStepMallowsApproxMLE_localBall_le_seven` (`3 ≤ n ≤ 7, α₀ > 0`) prove asymptotic normality
     unconditionally on a local `HasIdentifiableZero` closed ball without extra consistency or
     identifiability binders;
   - `twoStepMallowsApproxMLE_three` and `twoStepMallowsApproxMLE_three_of_root` prove asymptotic
     normality unconditionally for $n = 3, \alpha_0 > 0, \beta_0 > 0$ on arbitrary compact
     $\Theta \subseteq (0, \infty)^2$.
4. **Joint non-vacuity witnesses on `Fin 3`**: `exists_twoStepMallowsMLE_fin3_witness` and
   `exists_twoStepMallowsApproxMLE_fin3_witness` realize both the exact and approximate-score
   Algorithm 1 pipelines on `(ℕ → Equiv.Perm (Fin 3), Measure.infinitePi ...)` at
   $(\alpha_0, \beta_0, \sigma_0) = (1, 1, 1)$, the latter with genuinely nonzero
   $\Delta_m(\theta) = (-(m + 1)^{-1}, 0) \ne 0$.

## Main declarations

* `Papers.«arxiv-2507.08108».step1CentralRanking`,
  `Papers.«arxiv-2507.08108».step1CentralRanking_isMinOn`,
  `Papers.«arxiv-2507.08108».step1CentralRanking_matching_isMinOn`.
* `Papers.«arxiv-2507.08108».twoStepMallowsMLE_consistent_and_asymptoticallyNormal`,
  `Papers.«arxiv-2507.08108».twoStepMallowsMLE_consistent_and_asymptoticallyNormal_le_seven`,
  `Papers.«arxiv-2507.08108».twoStepMallowsApproxMLE_asymptoticallyNormal`,
  `Papers.«arxiv-2507.08108».twoStepMallowsApproxMLE_localBall`,
  `Papers.«arxiv-2507.08108».twoStepMallowsApproxMLE_localBall_le_seven`,
  `Papers.«arxiv-2507.08108».twoStepMallowsApproxMLE_three`,
  `Papers.«arxiv-2507.08108».twoStepMallowsApproxMLE_three_of_root`.
* `Papers.«arxiv-2507.08108».exists_twoStepMallowsMLE_fin3_witness`,
  `Papers.«arxiv-2507.08108».exists_twoStepMallowsApproxMLE_fin3_witness`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/mle.tex`: Algorithm 1 (`\label{alg:onepass_mle}`, lines 90–119), Proposition 2.2
  (`\label{prop:update-sigma-matching}`), Theorem 2.4 (`\label{thm:main_mle}`, lines 132–167), and
  Theorem 2.6 (`\label{thm:approximate mle}`, lines 189–208).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

/-! ### 1. Deterministic Step 1 Minimum-Matching Central Ranking Selector -/

/-- Step 1 central ranking selector choosing a minimizer of the empirical $L_1$ distance
$\sum_{l=0}^{m-1} d_1(\pi^{(l)}, \tau)$ over `Equiv.Perm (Fin n)` (equivalently minimizing
`matchingTotalCost` over perfect bipartite matchings). -/
noncomputable def step1CentralRanking (n m : ℕ) (t : Fin m → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  (exists_isMinOn_empiricalDist m n 1 t).choose

/-- Optimality of `step1CentralRanking` for the empirical $L_1$ objective over `Set.univ`. -/
theorem step1CentralRanking_isMinOn (n m : ℕ) (t : Fin m → Equiv.Perm (Fin n)) :
    IsMinOn (fun τ ↦ ∑ l : Fin m, mallowsDist 1 (t l) τ) Set.univ
      (step1CentralRanking n m t) :=
  (exists_isMinOn_empiricalDist m n 1 t).choose_spec

/-- Range-indexed empirical $L_1$ optimality of `step1CentralRanking` along prefix samples
`Fin m → Equiv.Perm (Fin n)`. -/
theorem step1CentralRanking_isMinOn_range (n m : ℕ) (obs : ℕ → Equiv.Perm (Fin n)) :
    IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (obs l) τ) Set.univ
      (step1CentralRanking n m (fun l : Fin m ↦ obs l.val)) := by
  have hmin := step1CentralRanking_isMinOn n m (fun l : Fin m ↦ obs l.val)
  have h_eq : (fun τ ↦ ∑ l : Fin m, mallowsDist 1 (obs l.val) τ) =
      fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (obs l) τ :=
    funext fun τ ↦ Fin.sum_univ_eq_sum_range (fun l ↦ mallowsDist 1 (obs l) τ) m
  rwa [h_eq] at hmin

/-- Equivalence of `step1CentralRanking` to a minimum-weight perfect matching in
`completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem step1CentralRanking_matching_isMinOn (n m : ℕ) (t : Fin m → Equiv.Perm (Fin n)) :
    IsMinOn (matchingTotalCost m n 1 t) {M | M.IsPerfectMatching}
      (permToMatching n (step1CentralRanking n m t)) :=
  (isMinOn_empiricalL1Dist_iff_isMinOn_matchingTotalCost m n t _).mp
    (step1CentralRanking_isMinOn n m t)

/-! ### 2. End-to-End Two-Step Exact & Approximate MLE Convergence -/

private lemma hasLaw_identDistrib {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (Equiv.Perm (Fin n))} {X : Ω → Equiv.Perm (Fin n)} (hX : HasLaw X μ P) :
    IdentDistrib X id P μ :=
  ⟨hX.aemeasurable, aemeasurable_id, by rw [hX.map_eq, Measure.map_id]⟩

private lemma prefix_min_of_matching_min {n : ℕ} (m : ℕ) (obs : ℕ → Equiv.Perm (Fin n))
    {σ : Equiv.Perm (Fin n)}
    (hmatch : IsMinOn (matchingTotalCost m n 1 (fun l : Fin m ↦ obs l.val))
      {M | M.IsPerfectMatching} (permToMatching n σ)) :
    IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (obs l) τ) Set.univ σ := by
  have h1 := (isMinOn_empiricalL1Dist_iff_isMinOn_matchingTotalCost m n
    (fun l : Fin m ↦ obs l.val) σ).mpr hmatch
  have h_eq : (fun τ ↦ ∑ l : Fin m, mallowsDist 1 (obs l.val) τ) =
      fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (obs l) τ :=
    funext fun τ ↦ Fin.sum_univ_eq_sum_range (fun l ↦ mallowsDist 1 (obs l) τ) m
  rwa [h_eq] at h1

private lemma step1_matching_recovery {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀)
    (σ₀ : Equiv.Perm (Fin n)) {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m n 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching n (σ_hat m ω))) :
    (∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ σ_hat m ω) atTop (𝓝 σ₀)) ∧
      Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) ∧
      (∀ m, P.real {ω | σ_hat m ω ≠ σ₀} ≤ (Nat.factorial n : ℝ) *
        Real.exp (-(m : ℝ) * (centralRankingGap n α₀ β₀ 1) ^ 2 /
          (2 * (n : ℝ) ^ ((4 : ℝ))))) := by
  have hident_id : ∀ l, IdentDistrib (πs l) id P (mallowsMeasure n α₀ β₀ σ₀) :=
    fun l ↦ hasLaw_identDistrib (hident l)
  have hpair : Pairwise (fun l₁ l₂ ↦ πs l₁ ⟂ᵢ[P] πs l₂) := fun _ _ hne ↦ hindep.indepFun hne
  have hmin1 : ∀ m ω,
      IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (πs l ω) τ) Set.univ (σ_hat m ω) :=
    fun m ω ↦ prefix_min_of_matching_min m (fun l ↦ πs l ω) (hstep1 m ω)
  have hσ_ev := eventually_centralRanking_eq_ae P hα₀ hβ₀ le_rfl σ₀ hpair hident_id hmin1
  have hσ_ae_prob := tendsto_step1CentralRanking_ae_and_prob P hα₀ hβ₀ σ₀ hindep hident_id hmin1
  refine ⟨hσ_ev, hσ_ae_prob.1, hσ_ae_prob.2, fun m ↦ ?_⟩
  have hbound :=
    measureReal_centralRanking_ne_le_exp P hα₀ hβ₀ le_rfl σ₀ hindep hident_id hmin1 m
  rwa [show (2 : ℝ) * 1 + 2 = (4 : ℝ) by norm_num] at hbound

private lemma step1_matching_recovery_le_seven {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn7 : n ≤ 7) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (σ₀ : Equiv.Perm (Fin n)) {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m n 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching n (σ_hat m ω))) :
    (∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ σ_hat m ω) atTop (𝓝 σ₀)) ∧
      Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) ∧
      (∀ m, P.real {ω | σ_hat m ω ≠ σ₀} ≤ (Nat.factorial n : ℝ) *
        Real.exp (-(m : ℝ) * (centralRankingGap n α₀ β₀ 1) ^ 2 /
          (2 * (n : ℝ) ^ ((4 : ℝ))))) := by
  have hident_id : ∀ l, IdentDistrib (πs l) id P (mallowsMeasure n α₀ β₀ σ₀) :=
    fun l ↦ hasLaw_identDistrib (hident l)
  have hpair : Pairwise (fun l₁ l₂ ↦ πs l₁ ⟂ᵢ[P] πs l₂) := fun _ _ hne ↦ hindep.indepFun hne
  have hmin1 : ∀ m ω,
      IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist 1 (πs l ω) τ) Set.univ (σ_hat m ω) :=
    fun m ω ↦ prefix_min_of_matching_min m (fun l ↦ πs l ω) (hstep1 m ω)
  have hσ_ev :=
    eventually_centralRanking_l1_eq_ae_of_le_seven hn7 P hα₀ hβ₀ σ₀ hpair hident_id hmin1
  have hσ_ae_prob :=
    tendsto_step1CentralRanking_l1_ae_and_prob_of_le_seven hn7 P hα₀ hβ₀ σ₀ hindep hident_id hmin1
  exact ⟨hσ_ev, hσ_ae_prob.1, hσ_ae_prob.2,
    measureReal_centralRanking_l1_ne_le_exp_of_le_seven hn7 P hα₀ hβ₀ σ₀ hindep hident_id hmin1⟩

/-- **End-to-End Two-Step Exact MLE Convergence**: for $n \ge 3$, $\alpha_0 \ge 1$,
$\beta_0 > 0$, i.i.d. observations `πs`, Step 1 central-ranking estimators `σ_hat` induced by
minimum-weight perfect bipartite matchings, and measurable Step 2 MLEs `θ_hat` maximizing
`mallowsEmpiricalLogLik` on compact $\Theta \subseteq (0, \infty)^2$ with
$(\alpha_0, \beta_0) \in \mathrm{int}(\Theta)$:
1. $\hat{\sigma}_m = \sigma_0$ eventually almost surely (hence $\hat{\sigma}_m \to \sigma_0$ a.s.
   and in probability), with finite-sample Hoeffding bound via `centralRankingGap n α₀ β₀ 1`;
2. $\hat{\theta}_m \to (\alpha_0, \beta_0)$ almost surely and in probability;
3. $\sqrt{m}\,(\hat{\theta}_m - (\alpha_0, \beta_0)) \xrightarrow{d}
   \mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$. -/
theorem twoStepMallowsMLE_consistent_and_asymptoticallyNormal {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)}
    (hindep : iIndepFun πs P) (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ_meas : ∀ m, Measurable (σ_hat m))
    (hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m n 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching n (σ_hat m ω)))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀_int : mallowsParam α₀ β₀ ∈ interior Θ)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hstep2 : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    (∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ σ_hat m ω) atTop (𝓝 σ₀)) ∧
      Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) ∧
      (∀ m, P.real {ω | σ_hat m ω ≠ σ₀} ≤ (Nat.factorial n : ℝ) *
        Real.exp (-(m : ℝ) * (centralRankingGap n α₀ β₀ 1) ^ 2 /
          (2 * (n : ℝ) ^ ((4 : ℝ))))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 (mallowsParam α₀ β₀))) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam α₀ β₀)}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam α₀ β₀))
        atTop W (fun _ ↦ P) P'' := by
  have hα₀_pos : 0 < α₀ := by linarith
  have hθ₀ : mallowsParam α₀ β₀ ∈ Θ := interior_subset hθ₀_int
  obtain ⟨hσ_ev, hσ_ae, hσ_prob, hhoeff⟩ :=
    step1_matching_recovery hα₀ hβ₀ σ₀ hindep hident hstep1
  have hθ_ae := ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn hn hindep hident hσ_ev hΘ hΘ_sub
    hθ₀ θ_hat hstep2
  have hθ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam α₀ β₀)}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_mallowsMLE hn hindep hident hσ_ev hΘ hΘ_sub hθ₀ θ_hat
      hθ_meas hstep2 hε
  have hθ_clt := tendstoInDistribution_mallowsMLE hn hα₀_pos hβ₀ hindep hident hπ_meas hσ_ev
    hσ_meas hΘ hΘ_sub hθ₀_int θ_hat hθ_meas hstep2 hW
  exact ⟨hσ_ev, hσ_ae, hσ_prob, hhoeff, hθ_ae, hθ_prob, hθ_clt⟩

/-- **Unconditional $n \le 7$ Two-Step Exact MLE Convergence**: for $3 \le n \le 7$ and all
$\alpha_0 > 0, \beta_0 > 0$ (without assuming $1 \le \alpha_0$), Step 1 bipartite-matching $L_1$
central ranking estimators `σ_hat` and Step 2 empirical log-likelihood maximizers `θ_hat` on
compact $\Theta \subseteq (0, \infty)^2$ with $(\alpha_0, \beta_0) \in \mathrm{int}(\Theta)$
satisfy a.s. and Hoeffding recovery of $\sigma_0$, strong and in-probability consistency of
$\hat{\theta}_m$, and $\sqrt{m}$-asymptotic normality to
$\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$. -/
theorem twoStepMallowsMLE_consistent_and_asymptoticallyNormal_le_seven {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)}
    (hindep : iIndepFun πs P) (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ_meas : ∀ m, Measurable (σ_hat m))
    (hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m n 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching n (σ_hat m ω)))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀_int : mallowsParam α₀ β₀ ∈ interior Θ)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hstep2 : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    (∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ σ_hat m ω) atTop (𝓝 σ₀)) ∧
      Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) ∧
      (∀ m, P.real {ω | σ_hat m ω ≠ σ₀} ≤ (Nat.factorial n : ℝ) *
        Real.exp (-(m : ℝ) * (centralRankingGap n α₀ β₀ 1) ^ 2 /
          (2 * (n : ℝ) ^ ((4 : ℝ))))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 (mallowsParam α₀ β₀))) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam α₀ β₀)}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam α₀ β₀))
        atTop W (fun _ ↦ P) P'' := by
  have hθ₀ : mallowsParam α₀ β₀ ∈ Θ := interior_subset hθ₀_int
  obtain ⟨hσ_ev, hσ_ae, hσ_prob, hhoeff⟩ :=
    step1_matching_recovery_le_seven hn7 hα₀ hβ₀ σ₀ hindep hident hstep1
  have hθ_ae := ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn hn3 hindep hident hσ_ev hΘ hΘ_sub
    hθ₀ θ_hat hstep2
  have hθ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam α₀ β₀)}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_mallowsMLE hn3 hindep hident hσ_ev hΘ hΘ_sub hθ₀ θ_hat
      hθ_meas hstep2 hε
  have hθ_clt := tendstoInDistribution_mallowsMLE hn3 hα₀ hβ₀ hindep hident hπ_meas hσ_ev
    hσ_meas hΘ hΘ_sub hθ₀_int θ_hat hθ_meas hstep2 hW
  exact ⟨hσ_ev, hσ_ae, hσ_prob, hhoeff, hθ_ae, hθ_prob, hθ_clt⟩

/-- **End-to-End Two-Step Approximate-Score Asymptotic Normality**: combining a Step 1
minimum-weight perfect-matching central ranking estimator `σ_hat` (with $\alpha_0 \ge 1,
\beta_0 > 0, n \ge 3$) with a consistent approximate Step 2 root `θ_tilde` of
`mallowsEmpiricalScore ... (σ_hat m ω) + Δ m ω = 0` whose uniform error satisfies
`sup_{θ ∈ Θ} ‖Δ m ω θ‖ ≤ err m = o(m^{-1/2})` preserves
$\sqrt{m}\,(\tilde{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\theta_0}^{-1})$. -/
theorem twoStepMallowsApproxMLE_asymptoticallyNormal {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)}
    (hindep : iIndepFun πs P) (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ_meas : ∀ m, Measurable (σ_hat m))
    (hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m n 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching n (σ_hat m ω)))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (err : ℕ → ℝ) (herr_tend : Tendsto (fun (m : ℕ) ↦ √(m : ℝ) * err m) atTop (𝓝 0))
    (herr_bd : ∀ᶠ m in atTop, ∀ ω, ∀ θ ∈ Θ, ‖Δ m ω θ‖ ≤ err m)
    (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_tilde m) P)
    (hmem : ∀ m ω, θ_tilde m ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖θ_tilde m ω - mallowsParam α₀ β₀‖}) atTop (𝓝 0))
    (hroot : ∀ m ω, mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) +
      Δ m ω (θ_tilde m ω) = 0)
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' := by
  have hα₀_pos : 0 < α₀ := by linarith
  have hσ_ev := (step1_matching_recovery hα₀ hβ₀ σ₀ hindep hident hstep1).1
  exact tendstoInDistribution_mallowsApproxMLE_of_o_inv_sqrt hn hα₀_pos hβ₀ hindep hident hπ_meas
    hσ_ev hσ_meas hΘ hΘ_sub hθ₀ Δ err herr_tend herr_bd θ_tilde hθ_meas hmem hθ_cons hroot hW

/-- **Unconditional local-ball two-step approximate-score asymptotic normality**: for all $n \ge 3$,
$\alpha_0 \ge 1$, and $\beta_0 > 0$, there exists a closed ball
$\Theta = \overline{B}((\alpha_0, \beta_0), r_0) \subseteq (0, \infty)^2$ on which every Step 1
matching estimator `σ_hat` paired with any approximate Step 2 score estimator `θ_tilde` taking
values in $\Theta$ with uniform $o(m^{-1/2})$ score perturbation satisfies
$\sqrt{m}\,(\tilde{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$ unconditionally. -/
theorem twoStepMallowsApproxMLE_localBall {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀),
      let Θ := Metric.closedBall (mallowsParam α₀ β₀) r₀
      Θ ⊆ mallowsParamSpace ∧
      ∀ {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
        {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)},
        iIndepFun πs P →
        (∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P) →
        (∀ k, Measurable (πs k)) →
        ∀ {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)},
        (∀ m, Measurable (σ_hat m)) →
        (∀ m ω, IsMinOn (matchingTotalCost m n 1 (fun l : Fin m ↦ πs l.val ω))
          {M | M.IsPerfectMatching} (permToMatching n (σ_hat m ω))) →
        ∀ (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        (∀ m, AEMeasurable (θ_tilde m) P) →
        (∀ m ω, θ_tilde m ω ∈ Θ) →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
          P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0)) →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
          P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
            (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0)) →
        ∀ {W : Ω'' → EuclideanSpace ℝ (Fin 2)},
        HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'' →
        TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
          atTop W (fun _ ↦ P) P'' := by
  have hα₀_pos : 0 < α₀ := by linarith
  obtain ⟨r₀, hr₀, hball_sub, happrox⟩ :=
    tendstoInDistribution_mallowsApproxMLE_localBall hn hα₀_pos hβ₀
  refine ⟨r₀, hr₀, hball_sub, ?_⟩
  intro Ω Ω'' _ P _ _ P'' _ σ₀ πs hindep hident hπ_meas σ_hat hσ_meas hstep1 Δ θ_tilde
    hθ_meas hmem hΔ hZ_tilde W hW
  have hσ_ev := (step1_matching_recovery hα₀ hβ₀ σ₀ hindep hident hstep1).1
  exact happrox hindep hident hπ_meas hσ_ev hσ_meas Δ θ_tilde hθ_meas hmem hΔ hZ_tilde hW

/-- **Unconditional $n \le 7$ local-ball two-step approximate-score asymptotic normality**:
for $3 \le n \le 7$ and all $\alpha_0 > 0, \beta_0 > 0$, there exists a closed ball
$\Theta = \overline{B}((\alpha_0, \beta_0), r_0) \subseteq (0, \infty)^2$ on which every Step 1
matching estimator `σ_hat` paired with any approximate Step 2 score estimator `θ_tilde` taking
values in $\Theta$ with uniform $o(m^{-1/2})$ score perturbation satisfies
$\sqrt{m}\,(\tilde{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$ unconditionally. -/
theorem twoStepMallowsApproxMLE_localBall_le_seven {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀),
      let Θ := Metric.closedBall (mallowsParam α₀ β₀) r₀
      Θ ⊆ mallowsParamSpace ∧
      ∀ {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
        {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)},
        iIndepFun πs P →
        (∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P) →
        (∀ k, Measurable (πs k)) →
        ∀ {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)},
        (∀ m, Measurable (σ_hat m)) →
        (∀ m ω, IsMinOn (matchingTotalCost m n 1 (fun l : Fin m ↦ πs l.val ω))
          {M | M.IsPerfectMatching} (permToMatching n (σ_hat m ω))) →
        ∀ (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        (∀ m, AEMeasurable (θ_tilde m) P) →
        (∀ m ω, θ_tilde m ω ∈ Θ) →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
          P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0)) →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
          P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
            (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0)) →
        ∀ {W : Ω'' → EuclideanSpace ℝ (Fin 2)},
        HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'' →
        TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
          atTop W (fun _ ↦ P) P'' := by
  obtain ⟨r₀, hr₀, hball_sub, happrox⟩ :=
    tendstoInDistribution_mallowsApproxMLE_localBall hn3 hα₀ hβ₀
  refine ⟨r₀, hr₀, hball_sub, ?_⟩
  intro Ω Ω'' _ P _ _ P'' _ σ₀ πs hindep hident hπ_meas σ_hat hσ_meas hstep1 Δ θ_tilde
    hθ_meas hmem hΔ hZ_tilde W hW
  have hσ_ev := (step1_matching_recovery_le_seven hn7 hα₀ hβ₀ σ₀ hindep hident hstep1).1
  exact happrox hindep hident hπ_meas hσ_ev hσ_meas Δ θ_tilde hθ_meas hmem hΔ hZ_tilde hW

/-- **Unconditional $n = 3$ two-step approximate-score asymptotic normality**: for $n = 3$,
$\alpha_0 > 0$, $\beta_0 > 0$, and **any** compact $\Theta \subseteq (0, \infty)^2$ containing
$(\alpha_0, \beta_0)$, combining any Step 1 matching central-ranking estimator `σ_hat` with any
approximate Step 2 score estimator `θ_tilde` taking values in $\Theta$ with uniform $o(m^{-1/2})$
perturbation preserves $\sqrt{m}\,(\tilde{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$ unconditionally. -/
theorem twoStepMallowsApproxMLE_three {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin 3)} {πs : ℕ → Ω → Equiv.Perm (Fin 3)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure 3 α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin 3)} (hσ_meas : ∀ m, Measurable (σ_hat m))
    (hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m 3 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching 3 (σ_hat m ω)))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_tilde m) P)
    (hmem : ∀ m ω, θ_tilde m ω ∈ Θ)
    (hΔ : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0))
    (hZ_tilde : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix 3 α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' := by
  have hσ_ev :=
    (step1_matching_recovery_le_seven (by norm_num : 3 ≤ 7) hα₀ hβ₀ σ₀ hindep hident hstep1).1
  exact tendstoInDistribution_mallowsApproxMLE_three hα₀ hβ₀ hindep hident hπ_meas hσ_ev hσ_meas
    hΘ hΘ_sub hθ₀ Δ θ_tilde hθ_meas hmem hΔ hZ_tilde hW

/-- Exact-root specialization of `twoStepMallowsApproxMLE_three` on arbitrary compact
$\Theta \subseteq (0, \infty)^2$ with uniform $o(m^{-1/2})$ perturbation bound `err`. -/
theorem twoStepMallowsApproxMLE_three_of_root {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin 3)} {πs : ℕ → Ω → Equiv.Perm (Fin 3)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure 3 α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin 3)} (hσ_meas : ∀ m, Measurable (σ_hat m))
    (hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m 3 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching 3 (σ_hat m ω)))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (err : ℕ → ℝ) (herr_tend : Tendsto (fun (m : ℕ) ↦ √(m : ℝ) * err m) atTop (𝓝 0))
    (herr_bd : ∀ᶠ m in atTop, ∀ ω, ∀ θ ∈ Θ, ‖Δ m ω θ‖ ≤ err m)
    (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_tilde m) P)
    (hmem : ∀ m ω, θ_tilde m ω ∈ Θ)
    (hroot : ∀ m ω, mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) +
      Δ m ω (θ_tilde m ω) = 0)
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix 3 α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' := by
  have hΔ : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [herr_bd, herr_tend.eventually (gt_mem_nhds hε)] with m hm_bd hm_lt
    have hemp : {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨θ, hθ, hge⟩ ↦
        not_lt_of_ge (hge.trans (mul_le_mul_of_nonneg_left (hm_bd ω θ hθ) (Real.sqrt_nonneg _)))
          hm_lt
    change 0 = P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}
    rw [hemp, measureReal_empty]
  have hZ_tilde : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0) := by
    intro ε hε
    have hemp (m : ℕ) : {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω)
        (σ_hat m ω) (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hge ↦ by
        have h' : ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω)
            (σ_hat m ω) (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖ := hge
        rw [hroot m ω, smul_zero, norm_zero] at h'
        exact not_lt_of_ge h' hε
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds
  exact twoStepMallowsApproxMLE_three hα₀ hβ₀ hindep hident hπ_meas hσ_meas hstep1 hΘ hΘ_sub hθ₀
    Δ θ_tilde hθ_meas hmem hΔ hZ_tilde hW

/-! ### 3. Concrete Two-Step Intended-Domain Non-Vacuity Witnesses on $S_3$ -/

/-- **Full two-step exact MLE witness on `Fin 3`**: on the canonical i.i.d. product space
`(ℕ → Equiv.Perm (Fin 3), Measure.infinitePi (fun _ ↦ mallowsMeasure 3 1 1 1))`, the Step 1
bipartite-matching central ranking estimator `step1CentralRanking` and Step 2 empirical
log-likelihood maximizer `θ_hat` on `Metric.closedBall (mallowsParam 1 1) (1 / 2)` satisfy
consistent central ranking recovery, strong parameter consistency, and $\sqrt{m}$-asymptotic
normality to $\mathcal{N}(0, \mathcal{I}_{1, 1}^{-1})$. -/
theorem exists_twoStepMallowsMLE_fin3_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (πs : ℕ → Ω → Equiv.Perm (Fin 3)) (σ_hat : ℕ → Ω → Equiv.Perm (Fin 3))
      (Θ : Set (EuclideanSpace ℝ (Fin 2))) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      iIndepFun πs P ∧
        (∀ k, HasLaw (πs k) (mallowsMeasure 3 1 1 1) P) ∧
        (∀ m ω, IsMinOn (matchingTotalCost m 3 1 (fun l : Fin m ↦ πs l.val ω))
          {M | M.IsPerfectMatching} (permToMatching 3 (σ_hat m ω))) ∧
        IsCompact Θ ∧ Θ ⊆ mallowsParamSpace ∧ mallowsParam 1 1 ∈ interior Θ ∧
        (∀ m ω, IsEmpiricalMaximizerOn Θ
          (mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) (σ_hat m ω)) (θ_hat m ω)) ∧
        (∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = 1) ∧
        Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ 1}) atTop (𝓝 0) ∧
        (∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 (mallowsParam 1 1))) ∧
        TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam 1 1))
          atTop id (fun _ ↦ P) (multivariateGaussian 0 (mallowsFisherMatrix 3 1 1)⁻¹) := by
  let Ω := ℕ → Equiv.Perm (Fin 3)
  let μ : Measure (Equiv.Perm (Fin 3)) := mallowsMeasure 3 1 1 1
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let πs : ℕ → Ω → Equiv.Perm (Fin 3) := fun k ω ↦ ω k
  have hπ_meas : ∀ k, Measurable (πs k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun πs P := iIndepFun_infinitePi (P := fun _ ↦ μ) (fun _ ↦ measurable_id)
  have hident : ∀ k, HasLaw (πs k) μ P := fun k ↦
    ⟨(hπ_meas k).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ μ) k⟩
  let pack : (m : ℕ) → Ω → (Fin m → Equiv.Perm (Fin 3)) := fun m ω l ↦ πs l.val ω
  have hpack_meas : ∀ m, Measurable (pack m) := fun m ↦ measurable_pi_iff.mpr fun l ↦ hπ_meas l.val
  let σ_hat : ℕ → Ω → Equiv.Perm (Fin 3) := fun m ω ↦ step1CentralRanking 3 m (pack m ω)
  have hσ_meas : ∀ m, Measurable (σ_hat m) := fun m ↦
    (Measurable.of_discrete : Measurable (step1CentralRanking 3 m)).comp (hpack_meas m)
  have hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m 3 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching 3 (σ_hat m ω)) := fun m ω ↦
    step1CentralRanking_matching_isMinOn 3 m (pack m ω)
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (mallowsParam 1 1) (1 / 2)
  have hΘ_comp : IsCompact Θ := isCompact_closedBall _ _
  have hΘ_sub : Θ ⊆ mallowsParamSpace := fun θ hθ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have h0 : |θ 0 - 1| ≤ (1 / 2 : ℝ) := by
      have h := PiLp.norm_apply_le (θ - mallowsParam 1 1) 0
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, mallowsParam_zero] using h.trans hθ
    have h1 : |θ 1 - 1| ≤ (1 / 2 : ℝ) := by
      have h := PiLp.norm_apply_le (θ - mallowsParam 1 1) 1
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, mallowsParam_one] using h.trans hθ
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1]⟩
  have hθ₀_int : mallowsParam 1 1 ∈ interior Θ := by
    rw [mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds _ (by norm_num)
  have hΘ_ne : Θ.Nonempty := ⟨mallowsParam 1 1, interior_subset hθ₀_int⟩
  let θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun m ω ↦
    mleArgmax Θ hΘ_comp hΘ_sub hΘ_ne m (pack m ω) (σ_hat m ω)
  have hθ_meas : ∀ m, AEMeasurable (θ_hat m) P := fun m ↦
    (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete :
        Measurable fun q : (Fin m → Equiv.Perm (Fin 3)) × Equiv.Perm (Fin 3) ↦
          (mleArgmax Θ hΘ_comp hΘ_sub hΘ_ne m q.1 q.2).ofLp)).comp
      ((hpack_meas m).prodMk (hσ_meas m))).aemeasurable
  have hstep2_all : ∀ m ω,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω) := fun m ω ↦ by
    have heq : mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) (σ_hat m ω) =
        mallowsEmpiricalLogLik 3 m (padPermSeq' m (pack m ω)) (σ_hat m ω) :=
      funext fun θ ↦ mallowsEmpiricalLogLik_eq_prefix m _ _
        (fun k hk ↦ by simp [padPermSeq', pack, hk]) _ θ
    rw [heq]
    exact mleArgmax_spec Θ hΘ_comp hΘ_sub hΘ_ne m (pack m ω) (σ_hat m ω)
  have hstep2 : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω) :=
    Eventually.of_forall fun ω ↦ Eventually.of_forall fun m ↦ hstep2_all m ω
  obtain ⟨hσ_ev, _, hσ_prob, _, hθ_ae, _, hθ_clt⟩ :=
    twoStepMallowsMLE_consistent_and_asymptoticallyNormal (le_refl 3) le_rfl zero_lt_one hindep
      hident hπ_meas hσ_meas hstep1 hΘ_comp hΘ_sub hθ₀_int θ_hat hθ_meas hstep2 HasLaw.id
  exact ⟨Ω, inferInstance, P, hP_prob, πs, σ_hat, Θ, θ_hat, hindep, hident, hstep1, hΘ_comp,
    hΘ_sub, hθ₀_int, hstep2_all, hσ_ev, hσ_prob, hθ_ae, hθ_clt⟩

private noncomputable def pertApproxLogLik (m : ℕ) (t : ℕ → Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin 3)) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mallowsEmpiricalLogLik 3 m t σ θ - ((m : ℝ) + 1)⁻¹ * θ 1

private lemma continuousOn_pertApproxLogLik (m : ℕ) (t : ℕ → Equiv.Perm (Fin 3))
    (σ : Equiv.Perm (Fin 3)) :
    ContinuousOn (pertApproxLogLik m t σ) mallowsParamSpace :=
  (continuousOn_mallowsEmpiricalLogLik m t σ).sub
    (continuousOn_const.mul (mallowsProj 1).continuous.continuousOn)

private noncomputable def pertApproxArgmax (Θ : Set (EuclideanSpace ℝ (Fin 2)))
    (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) (hΘ_ne : Θ.Nonempty) (m : ℕ)
    (t : Fin m → Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  (hΘ.exists_isMaxOn hΘ_ne
    ((continuousOn_pertApproxLogLik m (padPermSeq' m t) σ).mono hΘ_sub)).choose

private lemma pertApproxArgmax_spec (Θ : Set (EuclideanSpace ℝ (Fin 2))) (hΘ : IsCompact Θ)
    (hΘ_sub : Θ ⊆ mallowsParamSpace) (hΘ_ne : Θ.Nonempty) (m : ℕ)
    (t : Fin m → Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)) :
    IsMaxOn (pertApproxLogLik m (padPermSeq' m t) σ) Θ
      (pertApproxArgmax Θ hΘ hΘ_sub hΘ_ne m t σ) ∧
      pertApproxArgmax Θ hΘ hΘ_sub hΘ_ne m t σ ∈ Θ := by
  have hspec := (hΘ.exists_isMaxOn hΘ_ne
    ((continuousOn_pertApproxLogLik m (padPermSeq' m t) σ).mono hΘ_sub)).choose_spec
  exact ⟨hspec.2, hspec.1⟩

/-- **Full two-step approximate-score witness with nonzero perturbation on `Fin 3`**: on the
canonical i.i.d. product space `(ℕ → Equiv.Perm (Fin 3), Measure.infinitePi ...)`, pairing
`step1CentralRanking` with maximizers `θ_tilde` of the linearly perturbed log-likelihood
$\mathcal{L}_m(\theta; \hat{\sigma}_m) - (m + 1)^{-1} \theta_1$ on
`Metric.closedBall (mallowsParam 1 1) (1 / 2)` yields a genuinely nonzero perturbation
$\Delta_m(\theta) = (-(m + 1)^{-1}, 0) \ne 0$ of size $o(m^{-1/2})$ solving
$\Psi_m(\tilde{\theta}_m; \hat{\sigma}_m) + \Delta_m(\tilde{\theta}_m) = 0$ eventually a.s.
and satisfying $\sqrt{m}\,(\tilde{\theta}_m - (1, 1)) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{1, 1}^{-1})$. -/
theorem exists_twoStepMallowsApproxMLE_fin3_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (πs : ℕ → Ω → Equiv.Perm (Fin 3)) (σ_hat : ℕ → Ω → Equiv.Perm (Fin 3))
      (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      iIndepFun πs P ∧
        (∀ k, HasLaw (πs k) (mallowsMeasure 3 1 1 1) P) ∧
        (∀ m ω, IsMinOn (matchingTotalCost m 3 1 (fun l : Fin m ↦ πs l.val ω))
          {M | M.IsPerfectMatching} (permToMatching 3 (σ_hat m ω))) ∧
        IsCompact Θ ∧ Θ ⊆ mallowsParamSpace ∧ mallowsParam 1 1 ∈ Θ ∧
        (∀ m ω θ, Δ m ω θ ≠ 0) ∧
        (∀ m ω, θ_tilde m ω ∈ Θ) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
          P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
          P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω)
            (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, ∀ᶠ m in atTop,
          mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) +
            Δ m ω (θ_tilde m ω) = 0) ∧
        (∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = 1) ∧
        Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ 1}) atTop (𝓝 0) ∧
        TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam 1 1))
          atTop id (fun _ ↦ P) (multivariateGaussian 0 (mallowsFisherMatrix 3 1 1)⁻¹) := by
  let Ω := ℕ → Equiv.Perm (Fin 3)
  let μ : Measure (Equiv.Perm (Fin 3)) := mallowsMeasure 3 1 1 1
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let πs : ℕ → Ω → Equiv.Perm (Fin 3) := fun k ω ↦ ω k
  have hπ_meas : ∀ k, Measurable (πs k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun πs P := iIndepFun_infinitePi (P := fun _ ↦ μ) (fun _ ↦ measurable_id)
  have hident : ∀ k, HasLaw (πs k) μ P := fun k ↦
    ⟨(hπ_meas k).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ μ) k⟩
  let pack : (m : ℕ) → Ω → (Fin m → Equiv.Perm (Fin 3)) := fun m ω l ↦ πs l.val ω
  have hpack_meas : ∀ m, Measurable (pack m) := fun m ↦ measurable_pi_iff.mpr fun l ↦ hπ_meas l.val
  let σ_hat : ℕ → Ω → Equiv.Perm (Fin 3) := fun m ω ↦ step1CentralRanking 3 m (pack m ω)
  have hσ_meas : ∀ m, Measurable (σ_hat m) := fun m ↦
    (Measurable.of_discrete : Measurable (step1CentralRanking 3 m)).comp (hpack_meas m)
  have hstep1 : ∀ m ω,
      IsMinOn (matchingTotalCost m 3 1 (fun l : Fin m ↦ πs l.val ω))
        {M | M.IsPerfectMatching} (permToMatching 3 (σ_hat m ω)) := fun m ω ↦
    step1CentralRanking_matching_isMinOn 3 m (pack m ω)
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (mallowsParam 1 1) (1 / 2)
  have hΘ_comp : IsCompact Θ := isCompact_closedBall _ _
  have hΘ_sub : Θ ⊆ mallowsParamSpace := fun θ hθ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have h0 : |θ 0 - 1| ≤ (1 / 2 : ℝ) := by
      have h := PiLp.norm_apply_le (θ - mallowsParam 1 1) 0
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, mallowsParam_zero] using h.trans hθ
    have h1 : |θ 1 - 1| ≤ (1 / 2 : ℝ) := by
      have h := PiLp.norm_apply_le (θ - mallowsParam 1 1) 1
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, mallowsParam_one] using h.trans hθ
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1]⟩
  have hθ₀_mem : mallowsParam 1 1 ∈ Θ := Metric.mem_closedBall_self (by norm_num)
  have hΘ_ne : Θ.Nonempty := ⟨mallowsParam 1 1, hθ₀_mem⟩
  let Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun m _ _ ↦ mallowsParam (-((m : ℝ) + 1)⁻¹) 0
  have hΔ_ne : ∀ m ω θ, Δ m ω θ ≠ 0 := fun m _ _ h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Δ, mallowsParam_zero, PiLp.zero_apply, neg_eq_zero, inv_eq_zero] at h0
    linarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]
  have hΔ_norm : ∀ m ω θ, ‖Δ m ω θ‖ = ((m : ℝ) + 1)⁻¹ := fun m _ _ ↦ by
    dsimp [Δ]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, mallowsParam_zero, mallowsParam_one,
      Real.norm_eq_abs, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_abs, abs_neg]
    exact abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))
  let θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun m ω ↦
    pertApproxArgmax Θ hΘ_comp hΘ_sub hΘ_ne m (pack m ω) (σ_hat m ω)
  have hθ_meas : ∀ m, AEMeasurable (θ_tilde m) P := fun m ↦
    (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete :
        Measurable fun q : (Fin m → Equiv.Perm (Fin 3)) × Equiv.Perm (Fin 3) ↦
          (pertApproxArgmax Θ hΘ_comp hΘ_sub hΘ_ne m q.1 q.2).ofLp)).comp
      ((hpack_meas m).prodMk (hσ_meas m))).aemeasurable
  have hmem : ∀ m ω, θ_tilde m ω ∈ Θ := fun m ω ↦
    (pertApproxArgmax_spec Θ hΘ_comp hΘ_sub hΘ_ne m (pack m ω) (σ_hat m ω)).2
  have hmax_pert : ∀ m ω,
      IsMaxOn (pertApproxLogLik m (fun k ↦ πs k ω) (σ_hat m ω)) Θ (θ_tilde m ω) := by
    intro m ω θ hθ
    have heq : pertApproxLogLik m (fun k ↦ πs k ω) (σ_hat m ω) =
        pertApproxLogLik m (padPermSeq' m (pack m ω)) (σ_hat m ω) :=
      funext fun x ↦ congrArg (· - ((m : ℝ) + 1)⁻¹ * x 1)
        (mallowsEmpiricalLogLik_eq_prefix m (fun k ↦ πs k ω) (padPermSeq' m (pack m ω))
          (fun k hk ↦ by simp only [padPermSeq', hk, ↓reduceDIte, pack]) (σ_hat m ω) x)
    rw [heq]
    exact (pertApproxArgmax_spec Θ hΘ_comp hΘ_sub hΘ_ne m (pack m ω) (σ_hat m ω)).1 hθ
  obtain ⟨hσ_ev, _, hσ_prob, _⟩ := step1_matching_recovery_le_seven
    (by norm_num : 3 ≤ 7) zero_lt_one zero_lt_one 1 hindep hident hstep1
  have hθ_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_tilde m ω) atTop (𝓝 (mallowsParam 1 1)) := by
    let η : ℕ → Ω → ℝ := fun m _ ↦ ((m : ℝ) + 1)⁻¹ * (1 / 2)
    have hη_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ η m ω) atTop (𝓝 0) :=
      Eventually.of_forall fun _ ↦ by
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa only [η, zero_mul] using hinv.mul_const (1 / 2 : ℝ)
    have happrox : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
        mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) (σ_hat m ω) (mallowsParam 1 1) - η m ω ≤
          mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) := by
      refine Eventually.of_forall fun ω ↦ Eventually.of_forall fun m ↦ ?_
      have hmax0 : pertApproxLogLik m (fun k ↦ πs k ω) (σ_hat m ω) (mallowsParam 1 1) ≤
          pertApproxLogLik m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) :=
        hmax_pert m ω hθ₀_mem
      dsimp only [pertApproxLogLik] at hmax0
      rw [mallowsParam_one, mul_one] at hmax0
      have hmem_ball := hmem m ω
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem_ball
      have h1 : |θ_tilde m ω 1 - 1| ≤ (1 / 2 : ℝ) := by
        have h := PiLp.norm_apply_le (θ_tilde m ω - mallowsParam 1 1) 1
        simpa only [Real.norm_eq_abs, PiLp.sub_apply, mallowsParam_one] using h.trans hmem_ball
      have hdiff1 : 1 - θ_tilde m ω 1 ≤ (1 / 2 : ℝ) := by linarith [(abs_le.mp h1).1]
      have hinv_nn : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
      have hmul : ((m : ℝ) + 1)⁻¹ * (1 - θ_tilde m ω 1) ≤ η m ω :=
        mul_le_mul_of_nonneg_left hdiff1 hinv_nn
      dsimp only [η] at hmul ⊢
      linarith
    exact ae_tendsto_mallowsMLE_of_approx_maximizer (le_refl 3) hindep hident hσ_ev hΘ_comp
      hΘ_sub hθ₀_mem θ_tilde (Eventually.of_forall fun _ ↦ Eventually.of_forall fun m ↦ hmem m _)
      hη_ae happrox
  have hroot_of_ball : ∀ m ω, ‖θ_tilde m ω - mallowsParam 1 1‖ < 1 / 2 →
      mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) +
        Δ m ω (θ_tilde m ω) = 0 := by
    intro m ω hball
    have hloc : IsLocalMax (pertApproxLogLik m (fun k ↦ πs k ω) (σ_hat m ω)) (θ_tilde m ω) := by
      rw [IsLocalMax]
      filter_upwards [Metric.ball_mem_nhds (θ_tilde m ω) (sub_pos.mpr hball)] with y hy
      have hy_Θ : y ∈ Θ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        calc ‖y - mallowsParam 1 1‖
            = ‖(y - θ_tilde m ω) + (θ_tilde m ω - mallowsParam 1 1)‖ := by abel_nf
          _ ≤ ‖y - θ_tilde m ω‖ + ‖θ_tilde m ω - mallowsParam 1 1‖ := norm_add_le _ _
          _ ≤ 1 / 2 := by linarith
      exact hmax_pert m ω hy_Θ
    have hf0 := hloc.fderiv_eq_zero
    have hpos := hΘ_sub (hmem m ω)
    have hder_ll := hasStrictFDerivAt_mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) (σ_hat m ω) hpos.1
    have hder_lin : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((m : ℝ) + 1)⁻¹ * x 1)
        ((((m : ℝ) + 1)⁻¹) • mallowsProj 1) (θ_tilde m ω) := by
      simpa only [mallowsProj_apply] using
        (mallowsProj 1).hasStrictFDerivAt.const_mul ((m : ℝ) + 1)⁻¹
    have hder_pert : HasStrictFDerivAt (pertApproxLogLik m (fun k ↦ πs k ω) (σ_hat m ω))
        ((θ_tilde m ω 1 * mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω)
            (θ_tilde m ω) 1) • mallowsProj 0 +
          (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) 0 -
            ((m : ℝ) + 1)⁻¹) • mallowsProj 1) (θ_tilde m ω) := by
      refine (hder_ll.sub hder_lin).congr_fderiv ?_
      ext v
      simp
      ring
    have hclm0 : (θ_tilde m ω 1 * mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_tilde m ω) 1) • mallowsProj 0 +
        (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) 0 -
          ((m : ℝ) + 1)⁻¹) • mallowsProj 1 = 0 := by
      rw [← hder_pert.hasFDerivAt.fderiv, hf0]
    have hsc1 : mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) 1 = 0 := by
      have hev0 := ContinuousLinearMap.ext_iff.mp hclm0 (mallowsParam 1 0)
      have heq0 : θ_tilde m ω 1 *
          mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) 1 = 0 := by
        simpa using hev0
      exact (mul_eq_zero.mp heq0).resolve_left hpos.2.ne'
    have hsc0 : mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) 0 =
        ((m : ℝ) + 1)⁻¹ := by
      have hev1 := ContinuousLinearMap.ext_iff.mp hclm0 (mallowsParam 0 1)
      have heq1 : mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) 0 -
          ((m : ℝ) + 1)⁻¹ = 0 := by
        simpa using hev1
      exact sub_eq_zero.mp heq1
    ext i
    fin_cases i
    · simp [Δ, hsc0]
    · simp [Δ, hsc1]
  have hΔ : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε ^ 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    have hm_gt : 1 / ε ^ 2 < (m : ℝ) + 1 := by
      have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hsq_lt : (m : ℝ) < ε ^ 2 * ((m : ℝ) + 1) ^ 2 := by
      have hpos_m1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : 1 < ε ^ 2 * ((m : ℝ) + 1) := by
        rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hm_gt
        nlinarith
      nlinarith
    have hsqrt_lt : √(m : ℝ) < ε * ((m : ℝ) + 1) := by
      have hr : √(m : ℝ) < √(ε ^ 2 * ((m : ℝ) + 1) ^ 2) :=
        Real.sqrt_lt_sqrt (Nat.cast_nonneg m) hsq_lt
      simpa only [← mul_pow, Real.sqrt_sq (by positivity : 0 ≤ ε * ((m : ℝ) + 1))] using hr
    have hprod_lt : √(m : ℝ) * ((m : ℝ) + 1)⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 1)]
      exact hsqrt_lt
    have hemp : {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨θ, _, hge⟩ ↦ by
        rw [hΔ_norm m ω θ] at hge
        exact not_lt_of_ge hge hprod_lt
    change 0 = P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}
    rw [hemp, measureReal_empty]
  have hZ_tilde : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0) := by
    intro ε hε
    have hball_prob : Tendsto (fun m ↦
        P.real {ω | (1 / 2 : ℝ) ≤ ‖θ_tilde m ω - mallowsParam 1 1‖}) atTop (𝓝 0) := by
      simpa only [dist_eq_norm] using
        tendsto_measureReal_dist_ge_of_tendsto_ae hθ_meas hθ_ae (by norm_num : (0 : ℝ) < 1 / 2)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
      hball_prob
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt hω ⊢
    have hz := hroot_of_ball m ω hlt
    have hω' : ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖ := hω
    rw [hz, smul_zero, norm_zero] at hω'
    exact not_lt_of_ge hω' hε
  have hroot_ae : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) +
        Δ m ω (θ_tilde m ω) = 0 := by
    filter_upwards [hθ_ae] with ω hω
    have hev_ball : ∀ᶠ m in atTop, ‖θ_tilde m ω - mallowsParam 1 1‖ < 1 / 2 := by
      simpa only [dist_eq_norm] using
        (Metric.tendsto_nhds.mp hω) (1 / 2) (by norm_num)
    exact hev_ball.mono fun m hm ↦ hroot_of_ball m ω hm
  have hθ_clt := twoStepMallowsApproxMLE_three zero_lt_one zero_lt_one hindep hident hπ_meas
    hσ_meas hstep1 hΘ_comp hΘ_sub hθ₀_mem Δ θ_tilde hθ_meas hmem hΔ hZ_tilde HasLaw.id
  exact ⟨Ω, inferInstance, P, hP_prob, πs, σ_hat, Θ, Δ, θ_tilde, hindep, hident, hstep1,
    hΘ_comp, hΘ_sub, hθ₀_mem, hΔ_ne, hmem, hΔ, hZ_tilde, hroot_ae, hσ_ev, hσ_prob, hθ_clt⟩

end Papers.arxiv_2507_08108

end
