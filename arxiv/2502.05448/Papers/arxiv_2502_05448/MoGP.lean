module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wu, Chao Ning, "Distributionally
   Robust Model Predictive Control with Mixture of Gaussian Processes", arXiv:2502.05448 (v1),
   https://arxiv.org/abs/2502.05448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Infinite Mixture of Gaussian Processes (MoGP)

This module formalizes Section III ("Infinite Mixture of GPs") of Wu and Ning,
*Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes*
(`arXiv:2502.05448v1`), under standard Lean axioms:

1. **MoGP observation likelihood (`mogpObservationLikelihood`)**: product over training
   observations of expert likelihoods weighted by gating probabilities, with nonnegativity and
   unit upper bound under normalized gating vectors.
2. **Input-dependent Dirichlet process gating network (`dpEffectiveCount`,
   `dpOccupiedClusterProb`, `dpNewClusterProb`, `dpGatingProb`)**: kernel-weighted leave-one-out
   effective cluster counts $n_{-i,j}$ and conditional cluster assignment probabilities, exact
   recovery of standard Chinese Restaurant Process counts under constant kernels, vanishing on
   unoccupied clusters, and exact probability normalization across occupied clusters plus a new
   cluster.
3. **Local Gaussian process regression posterior (`gpGramMatrix`, `gpCrossCov`,
   `gpNoiseGramMatrix`, `gpPredictiveMean`, `gpPredictiveVar`)**: noisy Gram matrix
   $K_\sigma = k(\mathbf{z}, \mathbf{z}) + \sigma^2 I$, posterior predictive mean and variance,
   exact bridges to `ProbabilityTheory.simpleKrigingMean`, `ProbabilityTheory.simpleKrigingVar`,
   and `ProbabilityTheory.simpleKrigingPredCov`, positive definiteness of $K_\sigma$, Schur
   nonnegativity and strict positivity of the predictive variance (even at training inputs when
   $\sigma^2 > 0$ and $k(z^*, z^*) > 0$), and prior variance dominance
   $\Sigma(z^*) \le k(z^*, z^*)$.
4. **MoGP predictive Gaussian mixture distribution (`mogpPredictiveMeasure`,
   `mogpPredictiveDensity`)**: finite Gaussian mixture predictive measure and density, probability
   measure properness, Lebesgue density representation, characteristic function linearity, first
   and second moment formulas, law-of-total-variance decomposition, end-to-end MoGP assembly, and
   concrete non-degenerate witnesses.

## Main declarations

* `Papers.arxiv_2502_05448.mogpObservationLikelihood`,
  `Papers.arxiv_2502_05448.mogpObservationLikelihood_nonneg`,
  `Papers.arxiv_2502_05448.mogpObservationLikelihood_le_one`.
* `Papers.arxiv_2502_05448.dpEffectiveCount`, `Papers.arxiv_2502_05448.dpOccupiedClusterProb`,
  `Papers.arxiv_2502_05448.dpNewClusterProb`, `Papers.arxiv_2502_05448.dpGatingProb`,
  `Papers.arxiv_2502_05448.dpEffectiveCount_const_kernel`,
  `Papers.arxiv_2502_05448.sum_dpEffectiveCount_eq`,
  `Papers.arxiv_2502_05448.sum_dpOccupiedClusterProb_add_new_eq_one`.
* `Papers.arxiv_2502_05448.gpGramMatrix`, `Papers.arxiv_2502_05448.gpCrossCov`,
  `Papers.arxiv_2502_05448.gpNoiseGramMatrix`, `Papers.arxiv_2502_05448.gpPredictiveMean`,
  `Papers.arxiv_2502_05448.gpPredictiveVar`,
  `Papers.arxiv_2502_05448.gpPredictiveMean_eq_simpleKrigingMean`,
  `Papers.arxiv_2502_05448.gpPredictiveVar_eq_simpleKrigingVar`,
  `Papers.arxiv_2502_05448.posDef_gpNoiseGramMatrix`,
  `Papers.arxiv_2502_05448.gpPredictiveVar_nonneg`,
  `Papers.arxiv_2502_05448.gpPredictiveVar_pos`,
  `Papers.arxiv_2502_05448.gpPredictiveVar_le_prior`.
* `Papers.arxiv_2502_05448.mogpPredictiveMeasure`,
  `Papers.arxiv_2502_05448.mogpPredictiveDensity`,
  `Papers.arxiv_2502_05448.isProbabilityMeasure_mogpPredictiveMeasure`,
  `Papers.arxiv_2502_05448.integrable_id_mogpPredictiveMeasure`,
  `Papers.arxiv_2502_05448.integral_id_mogpPredictiveMeasure`,
  `Papers.arxiv_2502_05448.integrable_sq_mogpPredictiveMeasure`,
  `Papers.arxiv_2502_05448.integral_sq_mogpPredictiveMeasure`,
  `Papers.arxiv_2502_05448.variance_id_mogpPredictiveMeasure`,
  `Papers.arxiv_2502_05448.exists_nontrivial_mogp_witness`.

## Source correspondence

* `main.tex`, Section III ("Infinite Mixture of GPs"):
  * Unnumbered MoGP observation likelihood display: `mogpObservationLikelihood` and bounds.
  * Subsection III-A ("Gating Network Based on Dirichlet Process"), DP conditional probability and
    input-dependent effective count displays: `dpEffectiveCount`, `dpOccupiedClusterProb`,
    `dpNewClusterProb`, `dpGatingProb`, and normalization theorems.
  * Subsection III-B ("Local Gaussian Process"), GP predictive posterior display: `gpGramMatrix`,
    `gpCrossCov`, `gpNoiseGramMatrix`, `gpPredictiveMean`, `gpPredictiveVar`, Kriging bridges,
    and Schur variance bounds.
  * Section III predictive Gaussian mixture display: `mogpPredictiveMeasure`,
    `mogpPredictiveDensity`, properness, moment identities, and concrete witnesses.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2502_05448

/-! ### 1. MoGP Observation Likelihood -/

section ObservationLikelihood

/-- Observation likelihood $\prod_{i=1}^N \sum_{j=1}^M \Pr(y_i \mid c_i = j, z_i, \theta_j)
\Pr(c_i = j \mid z_i, \phi)$ of the Mixture of Gaussian Processes model with $N$ observations and
$M$ local experts. -/
def mogpObservationLikelihood {N M : ℕ} (expertLik : Fin N → Fin M → ℝ)
    (gatingProb : Fin N → Fin M → ℝ) : ℝ :=
  ∏ i : Fin N, ∑ j : Fin M, expertLik i j * gatingProb i j

/-- Unfolding equation for `mogpObservationLikelihood`. -/
@[grind =]
lemma mogpObservationLikelihood_def {N M : ℕ} (expertLik : Fin N → Fin M → ℝ)
    (gatingProb : Fin N → Fin M → ℝ) :
    mogpObservationLikelihood expertLik gatingProb =
      ∏ i : Fin N, ∑ j : Fin M, expertLik i j * gatingProb i j := rfl

/-- Evaluation equation for `mogpObservationLikelihood`. -/
@[simp, grind =]
lemma mogpObservationLikelihood_apply {N M : ℕ} (expertLik : Fin N → Fin M → ℝ)
    (gatingProb : Fin N → Fin M → ℝ) :
    mogpObservationLikelihood expertLik gatingProb =
      ∏ i : Fin N, ∑ j : Fin M, expertLik i j * gatingProb i j := rfl

/-- With zero observations ($N = 0$), the empty product likelihood equals $1$. -/
lemma mogpObservationLikelihood_zero_obs {M : ℕ} (expertLik : Fin 0 → Fin M → ℝ)
    (gatingProb : Fin 0 → Fin M → ℝ) :
    mogpObservationLikelihood expertLik gatingProb = 1 := by
  simp

/-- With zero experts ($M = 0$) and at least one observation ($1 \le N$), the observation
likelihood vanishes. -/
lemma mogpObservationLikelihood_zero_experts {N : ℕ} (hN : 1 ≤ N)
    (expertLik : Fin N → Fin 0 → ℝ) (gatingProb : Fin N → Fin 0 → ℝ) :
    mogpObservationLikelihood expertLik gatingProb = 0 := by
  rw [mogpObservationLikelihood_def]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hN⟩ : Fin N)) (by simp)

/-- When all expert likelihoods and gating probabilities are nonnegative, the MoGP observation
likelihood is nonnegative. -/
theorem mogpObservationLikelihood_nonneg {N M : ℕ} {expertLik gatingProb : Fin N → Fin M → ℝ}
    (hexp : ∀ i j, 0 ≤ expertLik i j) (hgate : ∀ i j, 0 ≤ gatingProb i j) :
    0 ≤ mogpObservationLikelihood expertLik gatingProb := by
  rw [mogpObservationLikelihood_def]
  exact Finset.prod_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hexp i j) (hgate i j)

/-- When all expert likelihoods lie in $[0, 1]$ and each observation's gating weights are
nonnegative with sum at most $1$, the MoGP observation likelihood is at most $1$. -/
theorem mogpObservationLikelihood_le_one_of_sum_le_one {N M : ℕ}
    {expertLik gatingProb : Fin N → Fin M → ℝ}
    (hexp₀ : ∀ i j, 0 ≤ expertLik i j) (hexp₁ : ∀ i j, expertLik i j ≤ 1)
    (hgate₀ : ∀ i j, 0 ≤ gatingProb i j) (hgate₁ : ∀ i, ∑ j : Fin M, gatingProb i j ≤ 1) :
    mogpObservationLikelihood expertLik gatingProb ≤ 1 := by
  rw [mogpObservationLikelihood_def]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hexp₀ i j) (hgate₀ i j)
  · calc
      ∑ j : Fin M, expertLik i j * gatingProb i j
        ≤ ∑ j : Fin M, 1 * gatingProb i j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hexp₁ i j) (hgate₀ i j)
      _ = ∑ j : Fin M, gatingProb i j := by simp
      _ ≤ 1 := hgate₁ i

/-- When all expert likelihoods lie in $[0, 1]$ and each `gatingProb i` is a probability vector,
the MoGP observation likelihood is at most $1$. -/
theorem mogpObservationLikelihood_le_one {N M : ℕ} {expertLik gatingProb : Fin N → Fin M → ℝ}
    (hexp₀ : ∀ i j, 0 ≤ expertLik i j) (hexp₁ : ∀ i j, expertLik i j ≤ 1)
    (hgate₀ : ∀ i j, 0 ≤ gatingProb i j) (hgate₁ : ∀ i, ∑ j : Fin M, gatingProb i j = 1) :
    mogpObservationLikelihood expertLik gatingProb ≤ 1 :=
  mogpObservationLikelihood_le_one_of_sum_le_one hexp₀ hexp₁ hgate₀ fun i ↦ (hgate₁ i).le

/-- Under deterministic indicator gating $g_{i, j} = \mathbf{1}_{j = c_i}$, the MoGP observation
likelihood reduces to the product $\prod_{i=1}^N \Pr(y_i \mid c_i, z_i, \theta_{c_i})$. -/
theorem mogpObservationLikelihood_single_gating {N M : ℕ} [DecidableEq (Fin M)]
    (expertLik : Fin N → Fin M → ℝ) (c : Fin N → Fin M) :
    mogpObservationLikelihood expertLik (fun i ↦ Pi.single (c i) 1) =
      ∏ i : Fin N, expertLik i (c i) := by
  rw [mogpObservationLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (c i)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hmem
    exact absurd (Finset.mem_univ (c i)) hmem

end ObservationLikelihood

/-! ### 2. Input-Dependent Dirichlet Process Gating Network -/

section DirichletProcessGating

/-- Kernel-weighted leave-one-out effective cluster count
$n_{-i, j} = (N - 1) \frac{\sum_{i' \ne i} K_\phi(z_i, z_{i'}) \delta(c_{i'}, j)}
{\sum_{i' \ne i} K_\phi(z_i, z_{i'})}$ for observation $i$ and cluster label $j$. -/
noncomputable def dpEffectiveCount {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (i : Fin N) (j : ℕ) : ℝ :=
  ((N : ℝ) - 1) * (∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0) /
    (∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i'))

/-- Unfolding equation for `dpEffectiveCount`. -/
@[grind =]
lemma dpEffectiveCount_def {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (i : Fin N) :
    dpEffectiveCount K_φ z c i = fun j ↦
      ((N : ℝ) - 1) * (∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0) /
        (∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i')) := rfl

/-- Evaluation equation for `dpEffectiveCount`. -/
@[simp, grind =]
lemma dpEffectiveCount_apply {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (i : Fin N) (j : ℕ) :
    dpEffectiveCount K_φ z c i j =
      ((N : ℝ) - 1) * (∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0) /
        (∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i')) := rfl

/-- Conditional probability $p(c_i = j \mid \mathbf{c}_{-i}, z_i, \alpha) =
\frac{n_{-i, j}}{N - 1 + \alpha}$ of assigning observation $i$ to an existing cluster $j$. -/
noncomputable def dpOccupiedClusterProb {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) (j : ℕ) : ℝ :=
  dpEffectiveCount K_φ z c i j / ((N : ℝ) - 1 + α)

/-- Unfolding equation for `dpOccupiedClusterProb`. -/
@[grind =]
lemma dpOccupiedClusterProb_def {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) :
    dpOccupiedClusterProb K_φ z c α i = fun j ↦
      dpEffectiveCount K_φ z c i j / ((N : ℝ) - 1 + α) := rfl

/-- Relation expressing `dpOccupiedClusterProb` in terms of `dpEffectiveCount`. -/
@[grind =]
lemma dpOccupiedClusterProb_eq_div_effectiveCount {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) (j : ℕ) :
    dpOccupiedClusterProb K_φ z c α i j =
      dpEffectiveCount K_φ z c i j / ((N : ℝ) - 1 + α) := rfl

/-- Expanded evaluation equation for `dpOccupiedClusterProb`. -/
@[simp, grind =]
lemma dpOccupiedClusterProb_apply {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) (j : ℕ) :
    dpOccupiedClusterProb K_φ z c α i j =
      (((N : ℝ) - 1) * (∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0) /
        (∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i'))) / ((N : ℝ) - 1 + α) := rfl

/-- Conditional probability $p(c_i \ne c_{i'}\;\forall i' \ne i \mid \mathbf{c}_{-i}, \alpha) =
\frac{\alpha}{N - 1 + \alpha}$ of opening a new cluster in the Dirichlet process gating network. -/
noncomputable def dpNewClusterProb (N : ℕ) (α : ℝ) : ℝ :=
  α / ((N : ℝ) - 1 + α)

/-- Unfolding equation for `dpNewClusterProb`. -/
@[grind =]
lemma dpNewClusterProb_def (N : ℕ) (α : ℝ) :
    dpNewClusterProb N α = α / ((N : ℝ) - 1 + α) := rfl

/-- Evaluation equation for `dpNewClusterProb`. -/
@[simp, grind =]
lemma dpNewClusterProb_apply (N : ℕ) (α : ℝ) :
    dpNewClusterProb N α = α / ((N : ℝ) - 1 + α) := rfl

/-- Gating probability vector on $\mathrm{Fin}(M + 1)$ combining the $M$ existing cluster slots
$0, \dots, M - 1$ with the new-cluster slot at index $M$. -/
noncomputable def dpGatingProb {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) (M : ℕ) : Fin (M + 1) → ℝ :=
  Fin.snoc (fun j : Fin M ↦ dpOccupiedClusterProb K_φ z c α i j.1) (dpNewClusterProb N α)

/-- Unfolding equation for `dpGatingProb`. -/
@[grind =]
lemma dpGatingProb_def {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) (M : ℕ) :
    dpGatingProb K_φ z c α i M =
      Fin.snoc (fun j : Fin M ↦ dpOccupiedClusterProb K_φ z c α i j.1)
        (dpNewClusterProb N α) := rfl

/-- Evaluation of `dpGatingProb` on an existing cluster index `Fin.castSucc j`. -/
@[simp, grind =]
lemma dpGatingProb_castSucc {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) {M : ℕ} (j : Fin M) :
    dpGatingProb K_φ z c α i M (Fin.castSucc j) =
      dpOccupiedClusterProb K_φ z c α i j.1 := by
  simp [dpGatingProb_def]

/-- Evaluation of `dpGatingProb` on the new-cluster index `Fin.last M`. -/
@[simp, grind =]
lemma dpGatingProb_last {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) (M : ℕ) :
    dpGatingProb K_φ z c α i M (Fin.last M) = dpNewClusterProb N α := by
  simp [dpGatingProb_def]

private lemma one_le_cast_of_fin {N : ℕ} (i : Fin N) : (1 : ℝ) ≤ (N : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt i.pos

/-- For any nonnegative kernel $K_\phi \ge 0$, the leave-one-out effective cluster count
`dpEffectiveCount` is nonnegative. -/
theorem dpEffectiveCount_nonneg {N : ℕ} {Z : Type*} {K_φ : Z → Z → ℝ}
    (hK : ∀ x y, 0 ≤ K_φ x y) (z : Fin N → Z) (c : Fin N → ℕ) (i : Fin N) (j : ℕ) :
    0 ≤ dpEffectiveCount K_φ z c i j := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (one_le_cast_of_fin i)
  have hnum : 0 ≤ ∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0 := by
    refine Finset.sum_nonneg fun i' _ ↦ ?_
    split_ifs
    · exact hK (z i) (z i')
    · exact le_rfl
  have hden : 0 ≤ ∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i') :=
    Finset.sum_nonneg fun i' _ ↦ hK (z i) (z i')
  rw [dpEffectiveCount_apply]
  exact div_nonneg (mul_nonneg hN1 hnum) hden

/-- When $K_\phi \equiv 1$ and $2 \le N$, `dpEffectiveCount` recovers the exact standard Chinese
Restaurant Process count $|\{i' \ne i : c_{i'} = j\}|$. -/
theorem dpEffectiveCount_const_kernel {N : ℕ} {Z : Type*} {K_φ : Z → Z → ℝ}
    (hK : ∀ x y, K_φ x y = 1) (hN : 2 ≤ N) (z : Fin N → Z) (c : Fin N → ℕ)
    (i : Fin N) (j : ℕ) :
    dpEffectiveCount K_φ z c i j =
      (((Finset.univ.erase i).filter (fun i' ↦ c i' = j)).card : ℝ) := by
  have hcard : (Finset.univ.erase i).card = N - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hden : ∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i') = (N : ℝ) - 1 := by
    simp only [hK, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
  have hnum : (∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0) =
      (((Finset.univ.erase i).filter (fun i' ↦ c i' = j)).card : ℝ) := by
    simp [hK, Finset.sum_boole]
  have hN_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [dpEffectiveCount_apply, hnum, hden, mul_div_cancel_left₀ _ hN_ne]

/-- If cluster $j$ has no assigned observations among $\{i' : i' \ne i\}$, then both
`dpEffectiveCount` and `dpOccupiedClusterProb` vanish at $j$. -/
theorem dpEffectiveCount_eq_zero_of_notMem_image {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (i : Fin N) {j : ℕ}
    (hj : j ∉ (Finset.univ.erase i).image c) :
    dpEffectiveCount K_φ z c i j = 0 := by
  have hnum : (∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0) = 0 := by
    refine Finset.sum_eq_zero fun i' hi' ↦ ?_
    have hne : c i' ≠ j := fun h ↦ hj (Finset.mem_image.mpr ⟨i', hi', h⟩)
    simp [hne]
  rw [dpEffectiveCount_apply, hnum, mul_zero, zero_div]

/-- For an unoccupied cluster $j \notin \{c_{i'} : i' \ne i\}$, the occupied-cluster assignment
probability vanishes. -/
theorem dpOccupiedClusterProb_eq_zero_of_notMem_image {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (α : ℝ) (i : Fin N) {j : ℕ}
    (hj : j ∉ (Finset.univ.erase i).image c) :
    dpOccupiedClusterProb K_φ z c α i j = 0 := by
  rw [dpOccupiedClusterProb_eq_div_effectiveCount,
    dpEffectiveCount_eq_zero_of_notMem_image K_φ z c i hj, zero_div]

/-- When $2 \le N$ and $K_\phi(z_i, z_{i'}) > 0$ for all $i' \ne i$, the effective cluster count
`dpEffectiveCount` is strictly positive if and only if $j$ appears among $\{c_{i'} : i' \ne i\}$. -/
theorem dpEffectiveCount_pos_iff_mem_image {N : ℕ} {Z : Type*} {K_φ : Z → Z → ℝ}
    (hN : 2 ≤ N) (z : Fin N → Z) (c : Fin N → ℕ) (i : Fin N) (j : ℕ)
    (hK : ∀ i' ∈ Finset.univ.erase i, 0 < K_φ (z i) (z i')) :
    0 < dpEffectiveCount K_φ z c i j ↔ j ∈ (Finset.univ.erase i).image c := by
  constructor
  · intro hpos
    by_contra hj
    linarith [dpEffectiveCount_eq_zero_of_notMem_image K_φ z c i hj]
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨i₀, hi₀, rfl⟩
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hden : 0 < ∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i') :=
      Finset.sum_pos hK ⟨i₀, hi₀⟩
    have hterm : 0 < if c i₀ = c i₀ then K_φ (z i) (z i₀) else 0 := by
      simpa using hK i₀ hi₀
    have hnum : 0 < ∑ i' ∈ Finset.univ.erase i, if c i' = c i₀ then K_φ (z i) (z i') else 0 := by
      refine lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun i' ↦ if c i' = c i₀ then K_φ (z i) (z i') else 0)
          (fun i' hi' ↦ ?_) hi₀)
      split_ifs
      · exact (hK i' hi').le
      · exact le_rfl
    rw [dpEffectiveCount_apply]
    exact div_pos (mul_pos hN1 hnum) hden

/-- Across any finite superset $S$ containing all leave-one-out cluster labels
$\{c_{i'} : i' \ne i\}$, the effective counts `dpEffectiveCount` sum to $N - 1$ whenever the
leave-one-out kernel weight sum is nonzero. -/
theorem sum_dpEffectiveCount_eq {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) (i : Fin N) (S : Finset ℕ)
    (hS : (Finset.univ.erase i).image c ⊆ S)
    (hdenom : ∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i') ≠ 0) :
    ∑ j ∈ S, dpEffectiveCount K_φ z c i j = (N : ℝ) - 1 := by
  have hswap : (∑ j ∈ S, ∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0) =
      ∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    have hc : c i' ∈ S := hS (Finset.mem_image_of_mem c hi')
    rw [Finset.sum_ite_eq S (c i') (fun _ ↦ K_φ (z i) (z i'))]
    simp [hc]
  calc
    ∑ j ∈ S, dpEffectiveCount K_φ z c i j
      = ((N : ℝ) - 1) *
          (∑ j ∈ S, ∑ i' ∈ Finset.univ.erase i, if c i' = j then K_φ (z i) (z i') else 0) /
          (∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i')) := by
        simp_rw [dpEffectiveCount_apply, ← Finset.sum_div, ← Finset.mul_sum]
    _ = ((N : ℝ) - 1) * (∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i')) /
          (∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i')) := by rw [hswap]
    _ = (N : ℝ) - 1 := mul_div_cancel_right₀ ((N : ℝ) - 1) hdenom

/-- When $K_\phi \ge 0$ and $\alpha > 0$, each occupied-cluster probability
`dpOccupiedClusterProb` is nonnegative. -/
theorem dpOccupiedClusterProb_nonneg {N : ℕ} {Z : Type*} {K_φ : Z → Z → ℝ}
    (hK : ∀ x y, 0 ≤ K_φ x y) (z : Fin N → Z) (c : Fin N → ℕ) {α : ℝ} (hα : 0 < α)
    (i : Fin N) (j : ℕ) :
    0 ≤ dpOccupiedClusterProb K_φ z c α i j := by
  have hden : 0 < (N : ℝ) - 1 + α := by
    linarith [one_le_cast_of_fin i]
  rw [dpOccupiedClusterProb_eq_div_effectiveCount]
  exact div_nonneg (dpEffectiveCount_nonneg hK z c i j) hden.le

/-- When $1 \le N$ and $\alpha > 0$, the new-cluster probability `dpNewClusterProb` is
nonnegative (in fact strictly positive). -/
theorem dpNewClusterProb_nonneg {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    0 ≤ dpNewClusterProb N α := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [dpNewClusterProb_apply]
  exact div_nonneg hα.le (by linarith)

/-- When $1 \le N$ and $\alpha > 0$, the new-cluster probability `dpNewClusterProb` is strictly
positive. -/
theorem dpNewClusterProb_pos {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    0 < dpNewClusterProb N α := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [dpNewClusterProb_apply]
  exact div_pos hα (by linarith)

/-- Probability normalization of the Dirichlet process gating network: for any finite superset
$S$ containing $\{c_{i'} : i' \ne i\}$, when $\alpha > 0$ and the leave-one-out kernel weight sum
is nonzero, the occupied-cluster probabilities over $S$ plus the new-cluster probability sum to
$1$. -/
theorem sum_dpOccupiedClusterProb_add_new_eq_one {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) {α : ℝ} (hα : 0 < α) (i : Fin N) (S : Finset ℕ)
    (hS : (Finset.univ.erase i).image c ⊆ S)
    (hdenom : ∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i') ≠ 0) :
    (∑ j ∈ S, dpOccupiedClusterProb K_φ z c α i j) + dpNewClusterProb N α = 1 := by
  have hden : 0 < (N : ℝ) - 1 + α := by
    linarith [one_le_cast_of_fin i]
  calc
    (∑ j ∈ S, dpOccupiedClusterProb K_φ z c α i j) + dpNewClusterProb N α
      = ((∑ j ∈ S, dpEffectiveCount K_φ z c i j) + α) / ((N : ℝ) - 1 + α) := by
        simp_rw [dpOccupiedClusterProb_eq_div_effectiveCount, dpNewClusterProb_apply,
          ← Finset.sum_div, ← add_div]
    _ = ((N : ℝ) - 1 + α) / ((N : ℝ) - 1 + α) := by
        rw [sum_dpEffectiveCount_eq K_φ z c i S hS hdenom]
    _ = 1 := div_self hden.ne'

/-- When all leave-one-out cluster labels satisfy $c_{i'} < M$, $K_\phi \ge 0$, $\alpha > 0$, and
the leave-one-out kernel weight sum is nonzero, `dpGatingProb` is a probability vector on
$\mathrm{Fin}(M + 1)$. -/
theorem dpGatingProb_nonneg {N : ℕ} {Z : Type*} {K_φ : Z → Z → ℝ}
    (hK : ∀ x y, 0 ≤ K_φ x y) (z : Fin N → Z) (c : Fin N → ℕ) {α : ℝ} (hα : 0 < α)
    (i : Fin N) (M : ℕ) (k : Fin (M + 1)) :
    0 ≤ dpGatingProb K_φ z c α i M k := by
  refine Fin.lastCases ?_ ?_ k
  · rw [dpGatingProb_last]
    exact dpNewClusterProb_nonneg (Nat.succ_le_of_lt i.pos) hα
  · intro j
    rw [dpGatingProb_castSucc]
    exact dpOccupiedClusterProb_nonneg hK z c hα i j.1

/-- Total probability mass of `dpGatingProb` on $\mathrm{Fin}(M + 1)$ equals $1$ whenever all
leave-one-out cluster assignments lie in $\{0, \dots, M - 1\}$. -/
theorem sum_dpGatingProb_eq_one {N : ℕ} {Z : Type*} (K_φ : Z → Z → ℝ)
    (z : Fin N → Z) (c : Fin N → ℕ) {α : ℝ} (hα : 0 < α) (i : Fin N) (M : ℕ)
    (hc : ∀ i' ∈ Finset.univ.erase i, c i' < M)
    (hdenom : ∑ i' ∈ Finset.univ.erase i, K_φ (z i) (z i') ≠ 0) :
    ∑ k : Fin (M + 1), dpGatingProb K_φ z c α i M k = 1 := by
  let S : Finset ℕ := Finset.univ.image (Fin.val : Fin M → ℕ)
  have hS : (Finset.univ.erase i).image c ⊆ S := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i', hi', rfl⟩
    exact Finset.mem_image.mpr ⟨⟨c i', hc i' hi'⟩, Finset.mem_univ _, rfl⟩
  rw [Fin.sum_univ_castSucc]
  simp_rw [dpGatingProb_castSucc, dpGatingProb_last]
  have hsum : (∑ j : Fin M, dpOccupiedClusterProb K_φ z c α i j.1) =
      ∑ j ∈ S, dpOccupiedClusterProb K_φ z c α i j := by
    dsimp [S]
    rw [Finset.sum_image (fun a _ b _ h ↦ Fin.val_injective h)]
  rw [hsum]
  exact sum_dpOccupiedClusterProb_add_new_eq_one K_φ z c hα i S hS hdenom

end DirichletProcessGating

/-! ### 3. Local Gaussian Process Regression Posterior -/

section LocalGaussianProcess

/-- Prior kernel Gram matrix $k(\mathbf{z}, \mathbf{z}) \in \mathbb{R}^{N \times N}$ on training
inputs $\mathbf{z} : \mathrm{Fin}\,N \to Z$. -/
def gpGramMatrix {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q ↦ k (z p) (z q)

/-- Unfolding equation for `gpGramMatrix`. -/
@[grind =]
lemma gpGramMatrix_def {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) :
    gpGramMatrix k z = Matrix.of fun p q ↦ k (z p) (z q) := rfl

/-- Entrywise evaluation of `gpGramMatrix`. -/
@[simp, grind =]
lemma gpGramMatrix_apply {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) (p q : Fin N) :
    gpGramMatrix k z p q = k (z p) (z q) := rfl

/-- Cross-covariance vector $k(z^*, \mathbf{z}) \in \mathbb{R}^N$ between a test input $z^*$ and
training inputs $\mathbf{z} : \mathrm{Fin}\,N \to Z$. -/
def gpCrossCov {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) (zStar : Z) :
    Fin N → ℝ :=
  fun p ↦ k zStar (z p)

/-- Unfolding equation for `gpCrossCov`. -/
@[grind =]
lemma gpCrossCov_def {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) (zStar : Z) :
    gpCrossCov k z zStar = fun p ↦ k zStar (z p) := rfl

/-- Coordinatewise evaluation of `gpCrossCov`. -/
@[simp, grind =]
lemma gpCrossCov_apply {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) (zStar : Z)
    (p : Fin N) :
    gpCrossCov k z zStar p = k zStar (z p) := rfl

/-- Noisy training Gram matrix $K_\sigma = k(\mathbf{z}, \mathbf{z}) + \sigma^2 I_N$. -/
def gpNoiseGramMatrix {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) (σSq : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  gpGramMatrix k z + σSq • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Unfolding equation for `gpNoiseGramMatrix`. -/
@[grind =]
lemma gpNoiseGramMatrix_def {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) (σSq : ℝ) :
    gpNoiseGramMatrix k z σSq = gpGramMatrix k z + σSq • (1 : Matrix (Fin N) (Fin N) ℝ) := rfl

/-- Entrywise evaluation of `gpNoiseGramMatrix`. -/
@[simp, grind =]
lemma gpNoiseGramMatrix_apply {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) (σSq : ℝ)
    (p q : Fin N) :
    gpNoiseGramMatrix k z σSq p q = k (z p) (z q) + σSq * (1 : Matrix (Fin N) (Fin N) ℝ) p q :=
  rfl

/-- `gpNoiseGramMatrix` coincides with `ProbabilityTheory.nuggetMatrix (gpGramMatrix k z) σSq`.
-/
lemma gpNoiseGramMatrix_eq_nuggetMatrix {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    (σSq : ℝ) :
    gpNoiseGramMatrix k z σSq = ProbabilityTheory.nuggetMatrix (gpGramMatrix k z) σSq := rfl

/-- Local Gaussian process posterior predictive mean
$\mu(z^*) = k(z^*, \mathbf{z}) K_\sigma^{-1} \mathbf{y}$. -/
noncomputable def gpPredictiveMean {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    (y : Fin N → ℝ) (σSq : ℝ) (zStar : Z) : ℝ :=
  dotProduct (gpCrossCov k z zStar) ((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ y)

/-- Unfolding equation for `gpPredictiveMean`. -/
@[grind =]
lemma gpPredictiveMean_def {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    (y : Fin N → ℝ) (σSq : ℝ) (zStar : Z) :
    gpPredictiveMean k z y σSq zStar =
      dotProduct (gpCrossCov k z zStar) ((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ y) := rfl

/-- Evaluation equation for `gpPredictiveMean`. -/
@[simp, grind =]
lemma gpPredictiveMean_apply {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    (y : Fin N → ℝ) (σSq : ℝ) (zStar : Z) :
    gpPredictiveMean k z y σSq zStar =
      dotProduct (gpCrossCov k z zStar) ((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ y) := rfl

/-- Local Gaussian process posterior predictive variance
$\Sigma(z^*) = k(z^*, z^*) - k(z^*, \mathbf{z}) K_\sigma^{-1} k(\mathbf{z}, z^*)$. -/
noncomputable def gpPredictiveVar {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    (σSq : ℝ) (zStar : Z) : ℝ :=
  k zStar zStar - dotProduct (gpCrossCov k z zStar)
    ((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar)

/-- Unfolding equation for `gpPredictiveVar`. -/
@[grind =]
lemma gpPredictiveVar_def {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    (σSq : ℝ) (zStar : Z) :
    gpPredictiveVar k z σSq zStar =
      k zStar zStar - dotProduct (gpCrossCov k z zStar)
        ((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar) := rfl

/-- Evaluation equation for `gpPredictiveVar`. -/
@[simp, grind =]
lemma gpPredictiveVar_apply {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    (σSq : ℝ) (zStar : Z) :
    gpPredictiveVar k z σSq zStar =
      k zStar zStar - dotProduct (gpCrossCov k z zStar)
        ((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar) := rfl

/-- Symmetry of a kernel $k$ implies symmetry of `gpGramMatrix`. -/
theorem isSymm_gpGramMatrix {N : ℕ} {Z : Type*} {k : Z → Z → ℝ}
    (hk : ∀ x y, k x y = k y x) (z : Fin N → Z) :
    (gpGramMatrix k z).IsSymm := by
  ext p q
  exact hk (z q) (z p)

/-- Symmetry of a kernel $k$ implies symmetry of `gpNoiseGramMatrix`. -/
theorem isSymm_gpNoiseGramMatrix {N : ℕ} {Z : Type*} {k : Z → Z → ℝ}
    (hk : ∀ x y, k x y = k y x) (z : Fin N → Z) (σSq : ℝ) :
    (gpNoiseGramMatrix k z σSq).IsSymm :=
  ProbabilityTheory.isSymm_nuggetMatrix (isSymm_gpGramMatrix hk z) σSq

/-- Exact bridge from `gpPredictiveMean` to `ProbabilityTheory.simpleKrigingMean` with zero prior
mean when `gpNoiseGramMatrix` is symmetric. -/
theorem gpPredictiveMean_eq_simpleKrigingMean {N : ℕ} {Z : Type*} (k : Z → Z → ℝ)
    (z : Fin N → Z) (y : Fin N → ℝ) (σSq : ℝ) (zStar : Z)
    (hsymm : (gpNoiseGramMatrix k z σSq).IsSymm) :
    gpPredictiveMean k z y σSq zStar =
      ProbabilityTheory.simpleKrigingMean (gpNoiseGramMatrix k z σSq)
        (gpCrossCov k z zStar) y 0 := by
  rw [gpPredictiveMean_def, ProbabilityTheory.simpleKrigingMean_def]
  simp only [zero_smul, sub_zero, zero_add]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.inv.eq, dotProduct_comm]

/-- Exact bridge from `gpPredictiveMean` to `ProbabilityTheory.simpleKrigingPredMean` with zero
prior means when `gpNoiseGramMatrix` is symmetric. -/
theorem gpPredictiveMean_eq_simpleKrigingPredMean {N : ℕ} {Z : Type*} (k : Z → Z → ℝ)
    (z : Fin N → Z) (y : Fin N → ℝ) (σSq : ℝ) (zStar : Z)
    (hsymm : (gpNoiseGramMatrix k z σSq).IsSymm) :
    gpPredictiveMean k z y σSq zStar =
      ProbabilityTheory.simpleKrigingPredMean (gpNoiseGramMatrix k z σSq)
        (Matrix.replicateRow (Fin 1) (gpCrossCov k z zStar)) y 0 0 0 := by
  rw [gpPredictiveMean_eq_simpleKrigingMean k z y σSq zStar hsymm]
  exact (ProbabilityTheory.simpleKrigingPredMean_replicateRow_apply hsymm
    (gpCrossCov k z zStar) y 0).symm

/-- Unconditional Schur-complement bridge from `gpPredictiveVar` to
`ProbabilityTheory.simpleKrigingPredCov`. -/
theorem gpPredictiveVar_eq_simpleKrigingPredCov {N : ℕ} {Z : Type*} (k : Z → Z → ℝ)
    (z : Fin N → Z) (σSq : ℝ) (zStar : Z) :
    gpPredictiveVar k z σSq zStar =
      ProbabilityTheory.simpleKrigingPredCov
        (Matrix.of fun _ _ : Fin 1 ↦ k zStar zStar)
        (Matrix.replicateRow (Fin 1) (gpCrossCov k z zStar))
        (gpNoiseGramMatrix k z σSq) 0 0 := by
  rw [gpPredictiveVar_def, ProbabilityTheory.simpleKrigingPredCov_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateRow_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inv_smul_matrix_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hdet : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A hdet]
  · have hA0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hdet
    have hcA : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, hA0, mul_zero]
      exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      smul_zero]

/-- Exact bridge from `gpPredictiveVar` to `ProbabilityTheory.simpleKrigingVar` whenever
$k(z^*, z^*) \ne 0$. -/
theorem gpPredictiveVar_eq_simpleKrigingVar {N : ℕ} {Z : Type*} (k : Z → Z → ℝ)
    (z : Fin N → Z) (σSq : ℝ) {zStar : Z} (hk : k zStar zStar ≠ 0) :
    gpPredictiveVar k z σSq zStar =
      ProbabilityTheory.simpleKrigingVar ((k zStar zStar)⁻¹ • gpNoiseGramMatrix k z σSq)
        ((k zStar zStar)⁻¹ • gpCrossCov k z zStar) (k zStar zStar) := by
  rw [gpPredictiveVar_def, ProbabilityTheory.simpleKrigingVar_def,
    inv_smul_matrix_real _ (inv_ne_zero hk), inv_inv, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, smul_dotProduct,
    smul_eq_mul, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-- At unit prior variance $k(z^*, z^*) = 1$, `gpPredictiveVar` agrees directly with
`ProbabilityTheory.simpleKrigingVar (gpNoiseGramMatrix k z σSq) (gpCrossCov k z zStar) 1`. -/
theorem gpPredictiveVar_eq_simpleKrigingVar_of_diag_one {N : ℕ} {Z : Type*} (k : Z → Z → ℝ)
    (z : Fin N → Z) (σSq : ℝ) {zStar : Z} (hk : k zStar zStar = 1) :
    gpPredictiveVar k z σSq zStar =
      ProbabilityTheory.simpleKrigingVar (gpNoiseGramMatrix k z σSq)
        (gpCrossCov k z zStar) 1 := by
  rw [gpPredictiveVar_def, ProbabilityTheory.simpleKrigingVar_def, hk, one_mul]

/-- Positive definiteness of the noisy training Gram matrix $K_\sigma = k(\mathbf{z}, \mathbf{z})
+ \sigma^2 I_N$ whenever $k(\mathbf{z}, \mathbf{z})$ is positive semidefinite and $\sigma^2 > 0$.
-/
theorem posDef_gpNoiseGramMatrix {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    {σSq : ℝ} (hGram : (gpGramMatrix k z).PosSemidef) (hσ : 0 < σSq) :
    (gpNoiseGramMatrix k z σSq).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef hGram hσ

private lemma gpPredictiveVar_eq_aug_quad_add_nugget_normSq
    {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z) {σSq : ℝ} (hσ : 0 < σSq)
    (zStar : Z)
    (hK : (Matrix.of fun a b : Fin N ⊕ Unit ↦
      k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b)).PosSemidef) :
    gpPredictiveVar k z σSq zStar =
      (star (Sum.elim (-((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar))
          (fun _ : Unit ↦ (1 : ℝ))) ⬝ᵥ
        ((Matrix.of fun a b : Fin N ⊕ Unit ↦
          k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b)) *ᵥ
        Sum.elim (-((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar))
          (fun _ : Unit ↦ (1 : ℝ)))) +
      σSq * (((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar) ⬝ᵥ
        ((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar)) := by
  let K_aug : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ :=
    Matrix.of fun a b ↦ k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b)
  let u : Fin N → ℝ := (gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar
  let w : Fin N ⊕ Unit → ℝ := Sum.elim (-u) (fun _ ↦ 1)
  have hGram : (gpGramMatrix k z).PosSemidef := by
    have heq : K_aug.submatrix Sum.inl Sum.inl = gpGramMatrix k z := by
      ext p q
      rfl
    rw [← heq]
    exact hK.submatrix Sum.inl
  have hKσ : (gpNoiseGramMatrix k z σSq).PosDef := posDef_gpNoiseGramMatrix k z hGram hσ
  have hKσ_u : gpNoiseGramMatrix k z σSq *ᵥ u = gpCrossCov k z zStar := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKσ.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hsymm : ∀ p : Fin N, k (z p) zStar = gpCrossCov k z zStar p := fun p ↦ by
    have h := congrFun (congrFun hK.isHermitian.isSymm.eq (Sum.inl p)) (Sum.inr ())
    simpa [K_aug, gpCrossCov_apply] using h.symm
  have hMw_inl : ∀ p : Fin N, (K_aug *ᵥ w) (Sum.inl p) = σSq * u p := fun p ↦ by
    have hrow : (gpNoiseGramMatrix k z σSq *ᵥ u) p = gpCrossCov k z zStar p :=
      congrFun hKσ_u p
    simp only [gpNoiseGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrow
    simp only [K_aug, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, mul_one, Pi.neg_apply]
    simp_rw [hsymm]
    have hlin : (∑ q : Fin N, k (z p) (z q) * -u q) =
        -(gpGramMatrix k z *ᵥ u) p := by
      simp only [Matrix.mulVec, dotProduct, gpGramMatrix_apply, mul_neg, Finset.sum_neg_distrib]
    rw [hlin]
    linarith
  have hMw_inr : (K_aug *ᵥ w) (Sum.inr ()) =
      -(gpCrossCov k z zStar ⬝ᵥ u) + k zStar zStar := by
    simp only [K_aug, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, mul_one, Pi.neg_apply, gpCrossCov_apply]
    have hneg : (∑ q : Fin N, k zStar (z q) * -u q) = -∑ q : Fin N, k zStar (z q) * u q := by
      simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hneg]
  have hquad : star w ⬝ᵥ (K_aug *ᵥ w) =
      k zStar zStar - gpCrossCov k z zStar ⬝ᵥ u - σSq * (u ⬝ᵥ u) := by
    rw [star_trivial]
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    have hleft : (∑ p : Fin N, w (Sum.inl p) * (K_aug *ᵥ w) (Sum.inl p)) =
        -σSq * (u ⬝ᵥ u) := by
      simp only [w, Sum.elim_inl, hMw_inl, dotProduct, Finset.mul_sum, Pi.neg_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hleft]
    simp only [w, Sum.elim_inr, hMw_inr, one_mul, dotProduct]
    ring
  change gpPredictiveVar k z σSq zStar = (star w ⬝ᵥ (K_aug *ᵥ w)) + σSq * (u ⬝ᵥ u)
  rw [gpPredictiveVar_def, hquad]
  simp only [dotProduct]
  ring

/-- Nonnegativity of the local GP predictive variance: whenever the $(N + 1) \times (N + 1)$ prior
kernel matrix on $\mathrm{Fin}\,N \oplus \mathrm{Unit}$ is positive semidefinite and $\sigma^2 > 0$,
we have $0 \le \Sigma(z^*)$. -/
theorem gpPredictiveVar_nonneg {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    {σSq : ℝ} (hσ : 0 < σSq) (zStar : Z)
    (hK : (Matrix.of fun a b : Fin N ⊕ Unit ↦
      k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b)).PosSemidef) :
    0 ≤ gpPredictiveVar k z σSq zStar := by
  rw [gpPredictiveVar_eq_aug_quad_add_nugget_normSq k z hσ zStar hK]
  set u := (gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar
  set w : Fin N ⊕ Unit → ℝ := Sum.elim (-u) (fun _ ↦ 1)
  have h1 : 0 ≤ star w ⬝ᵥ ((Matrix.of fun a b : Fin N ⊕ Unit ↦
      k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b)) *ᵥ w) :=
    hK.dotProduct_mulVec_nonneg w
  have h2 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (u p)
  exact add_nonneg h1 (mul_nonneg hσ.le h2)

/-- Strict positivity of the local GP predictive variance: whenever the $(N + 1) \times (N + 1)$
prior kernel matrix on $\mathrm{Fin}\,N \oplus \mathrm{Unit}$ is positive semidefinite,
$\sigma^2 > 0$, and $k(z^*, z^*) > 0$, we have $0 < \Sigma(z^*)$ (even when $z^*$ coincides with
a training input $z_i$). -/
theorem gpPredictiveVar_pos {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    {σSq : ℝ} (hσ : 0 < σSq) {zStar : Z} (hk_pos : 0 < k zStar zStar)
    (hK : (Matrix.of fun a b : Fin N ⊕ Unit ↦
      k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b)).PosSemidef) :
    0 < gpPredictiveVar k z σSq zStar := by
  by_cases hu : (gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar = 0
  · rw [gpPredictiveVar_def, hu, dotProduct_zero, sub_zero]
    exact hk_pos
  · rw [gpPredictiveVar_eq_aug_quad_add_nugget_normSq k z hσ zStar hK]
    set u := (gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar
    set w : Fin N ⊕ Unit → ℝ := Sum.elim (-u) (fun _ ↦ 1)
    have h1 : 0 ≤ star w ⬝ᵥ ((Matrix.of fun a b : Fin N ⊕ Unit ↦
        k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b)) *ᵥ w) :=
      hK.dotProduct_mulVec_nonneg w
    have hu_ne : ∃ p : Fin N, u p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    rcases hu_ne with ⟨p₀, hp₀⟩
    have h2 : 0 < u ⬝ᵥ u := by
      refine lt_of_lt_of_le (mul_self_pos.mpr hp₀) ?_
      exact Finset.single_le_sum (fun p _ ↦ mul_self_nonneg (u p)) (Finset.mem_univ p₀)
    exact add_pos_of_nonneg_of_pos h1 (mul_pos hσ h2)

/-- Prior variance dominance: when `gpGramMatrix k z` is positive semidefinite and $\sigma^2 > 0$,
conditioning never increases variance, i.e., $\Sigma(z^*) \le k(z^*, z^*)$. -/
theorem gpPredictiveVar_le_prior {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    {σSq : ℝ} (hσ : 0 < σSq) (zStar : Z)
    (hGram : (gpGramMatrix k z).PosSemidef) :
    gpPredictiveVar k z σSq zStar ≤ k zStar zStar := by
  have hKσ : (gpNoiseGramMatrix k z σSq).PosDef := posDef_gpNoiseGramMatrix k z hGram hσ
  have hquad : 0 ≤ dotProduct (gpCrossCov k z zStar)
      ((gpNoiseGramMatrix k z σSq)⁻¹ *ᵥ gpCrossCov k z zStar) := by
    simpa using hKσ.inv.posSemidef.dotProduct_mulVec_nonneg (gpCrossCov k z zStar)
  rw [gpPredictiveVar_def]
  linarith

/-- Helper lifting positive semidefiniteness of the $(N + 1) \times (N + 1)$ kernel matrix on
`Fin (N + 1)` at `Fin.snoc z zStar` to the block index type `Fin N ⊕ Unit`. -/
theorem posSemidef_sumElim_of_fin_snoc {N : ℕ} {Z : Type*} (k : Z → Z → ℝ)
    (z : Fin N → Z) (zStar : Z)
    (hK : (Matrix.of fun p q : Fin (N + 1) ↦
      k (Fin.snoc (α := fun _ ↦ Z) z zStar p)
        (Fin.snoc (α := fun _ ↦ Z) z zStar q)).PosSemidef) :
    (Matrix.of fun a b : Fin N ⊕ Unit ↦
      k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b)).PosSemidef := by
  let e : Fin N ⊕ Unit → Fin (N + 1) := Sum.elim Fin.castSucc (fun _ ↦ Fin.last N)
  have heq : (Matrix.of fun p q : Fin (N + 1) ↦
      k (Fin.snoc (α := fun _ ↦ Z) z zStar p)
        (Fin.snoc (α := fun _ ↦ Z) z zStar q)).submatrix e e =
      Matrix.of fun a b : Fin N ⊕ Unit ↦
        k (Sum.elim z (fun _ ↦ zStar) a) (Sum.elim z (fun _ ↦ zStar) b) := by
    ext a b
    cases a with
    | inl p =>
      cases b with
      | inl q => simp [e]
      | inr _ => simp [e]
    | inr _ =>
      cases b with
      | inl q => simp [e]
      | inr _ => simp [e]
  rw [← heq]
  exact hK.submatrix e

end LocalGaussianProcess

/-! ### 4. MoGP Predictive Gaussian Mixture Distribution -/

section PredictiveGaussianMixture

/-- Predictive Gaussian mixture probability measure
$\sum_{j=1}^M \gamma_j \, \mathcal{N}(\mu_j, \Sigma_j)$ on $\mathbb{R}$ generated by the MoGP
gating weights $\gamma_j$ and local GP predictive means $\mu_j$ and variances $\Sigma_j$. -/
noncomputable def mogpPredictiveMeasure {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ) :
    Measure ℝ :=
  ProbabilityTheory.mixtureMeasure γ
    (fun j ↦ ProbabilityTheory.gaussianReal (μ j) (sigmaSq j).toNNReal)

/-- Unfolding equation for `mogpPredictiveMeasure`. -/
@[grind =]
lemma mogpPredictiveMeasure_def {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ) :
    mogpPredictiveMeasure γ μ sigmaSq =
      ProbabilityTheory.mixtureMeasure γ
        (fun j ↦ ProbabilityTheory.gaussianReal (μ j) (sigmaSq j).toNNReal) := rfl

/-- Set evaluation equation for `mogpPredictiveMeasure`. -/
@[simp, grind =]
lemma mogpPredictiveMeasure_apply {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ) (s : Set ℝ) :
    mogpPredictiveMeasure γ μ sigmaSq s =
      ∑ j : Fin M, ENNReal.ofReal (γ j) *
        ProbabilityTheory.gaussianReal (μ j) (sigmaSq j).toNNReal s := by
  simp [mogpPredictiveMeasure_def, ProbabilityTheory.mixtureMeasure_apply]

/-- Predictive Gaussian mixture density
$y \mapsto \sum_{j=1}^M \gamma_j \, \mathcal{N}(y \mid \mu_j, \Sigma_j)$ on $\mathbb{R}$. -/
noncomputable def mogpPredictiveDensity {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ)
    (y : ℝ) : ℝ :=
  ∑ j : Fin M, γ j * ProbabilityTheory.gaussianPDFReal (μ j) (sigmaSq j).toNNReal y

/-- Unfolding equation for `mogpPredictiveDensity`. -/
@[grind =]
lemma mogpPredictiveDensity_def {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ) :
    mogpPredictiveDensity γ μ sigmaSq =
      fun y ↦ ∑ j : Fin M, γ j *
        ProbabilityTheory.gaussianPDFReal (μ j) (sigmaSq j).toNNReal y := rfl

/-- Pointwise evaluation equation for `mogpPredictiveDensity`. -/
@[simp, grind =]
lemma mogpPredictiveDensity_apply {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ) (y : ℝ) :
    mogpPredictiveDensity γ μ sigmaSq y =
      ∑ j : Fin M, γ j * ProbabilityTheory.gaussianPDFReal (μ j) (sigmaSq j).toNNReal y := rfl

/-- Identification of `mogpPredictiveDensity` with `ProbabilityTheory.mixtureDensity` of
univariate Gaussian PDFs. -/
lemma mogpPredictiveDensity_eq_mixtureDensity {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ) :
    mogpPredictiveDensity γ μ sigmaSq =
      ProbabilityTheory.mixtureDensity γ
        (fun j y ↦ ProbabilityTheory.gaussianPDFReal (μ j) (sigmaSq j).toNNReal y) := rfl

/-- `mogpPredictiveMeasure` is always a finite measure. -/
instance instIsFiniteMeasureMogpPredictiveMeasure {M : ℕ} (γ μ sigmaSq : Fin M → ℝ) :
    IsFiniteMeasure (mogpPredictiveMeasure γ μ sigmaSq) where
  measure_univ_lt_top := by
    rw [mogpPredictiveMeasure_apply]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- When the mixture weights $\gamma_j$ are nonnegative and sum to $1$, `mogpPredictiveMeasure` is
a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_mogpPredictiveMeasure {M : ℕ} {γ : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ j) (hγ₁ : ∑ j, γ j = 1) (μ sigmaSq : Fin M → ℝ) :
    IsProbabilityMeasure (mogpPredictiveMeasure γ μ sigmaSq) :=
  ProbabilityTheory.isProbabilityMeasure_mixtureMeasure hγ₀ hγ₁
    (fun j ↦ ProbabilityTheory.gaussianReal (μ j) (sigmaSq j).toNNReal)

/-- Nonnegativity of `mogpPredictiveDensity` when $\gamma_j \ge 0$. -/
theorem mogpPredictiveDensity_nonneg {M : ℕ} {γ : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ j) (μ sigmaSq : Fin M → ℝ) (y : ℝ) :
    0 ≤ mogpPredictiveDensity γ μ sigmaSq y := by
  rw [mogpPredictiveDensity_apply]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hγ₀ j) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ y)

/-- Measurability of `mogpPredictiveDensity`. -/
theorem measurable_mogpPredictiveDensity {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ) :
    Measurable (mogpPredictiveDensity γ μ sigmaSq) := by
  rw [mogpPredictiveDensity_def]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul
      (ProbabilityTheory.measurable_gaussianPDFReal (μ j) (sigmaSq j).toNNReal)

/-- Lebesgue integrability of `mogpPredictiveDensity`. -/
theorem integrable_mogpPredictiveDensity {M : ℕ} (γ : Fin M → ℝ) (μ sigmaSq : Fin M → ℝ) :
    Integrable (mogpPredictiveDensity γ μ sigmaSq) := by
  rw [mogpPredictiveDensity_def]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (ProbabilityTheory.integrable_gaussianPDFReal (μ j) (sigmaSq j).toNNReal).const_mul (γ j)

/-- Total Lebesgue integral of `mogpPredictiveDensity` when every component has strictly positive
variance $\Sigma_j > 0$. -/
theorem integral_mogpPredictiveDensity {M : ℕ} (γ : Fin M → ℝ) (μ : Fin M → ℝ)
    {sigmaSq : Fin M → ℝ} (hsigma : ∀ j, 0 < sigmaSq j) :
    ∫ y, mogpPredictiveDensity γ μ sigmaSq y = ∑ j, γ j := by
  rw [mogpPredictiveDensity_def, integral_finsetSum Finset.univ fun j _ ↦
    (ProbabilityTheory.integrable_gaussianPDFReal (μ j) (sigmaSq j).toNNReal).const_mul (γ j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : (sigmaSq j).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (hsigma j))
  rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ j) hv, mul_one]

/-- When $\gamma_j \ge 0$ and $\Sigma_j > 0$ for all $j$, `mogpPredictiveMeasure` is Lebesgue
measure weighted by `mogpPredictiveDensity`. -/
theorem mogpPredictiveMeasure_eq_withDensity {M : ℕ} {γ : Fin M → ℝ} (hγ₀ : ∀ j, 0 ≤ γ j)
    (μ : Fin M → ℝ) {sigmaSq : Fin M → ℝ} (hsigma : ∀ j, 0 < sigmaSq j) :
    mogpPredictiveMeasure γ μ sigmaSq =
      volume.withDensity (fun y ↦ ENNReal.ofReal (mogpPredictiveDensity γ μ sigmaSq y)) := by
  ext s hs
  rw [mogpPredictiveMeasure_apply, withDensity_apply _ hs]
  have hpoint : (fun y ↦ ENNReal.ofReal (mogpPredictiveDensity γ μ sigmaSq y)) =
      fun y ↦ ∑ j : Fin M, ENNReal.ofReal (γ j) *
        ProbabilityTheory.gaussianPDF (μ j) (sigmaSq j).toNNReal y := by
    ext y
    rw [mogpPredictiveDensity_apply, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (hγ₀ j) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ y)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_mul (hγ₀ j), ProbabilityTheory.gaussianPDF_def]
  rw [hpoint, lintegral_finsetSum' Finset.univ
    (f := fun j y ↦ ENNReal.ofReal (γ j) *
      ProbabilityTheory.gaussianPDF (μ j) (sigmaSq j).toNNReal y)
    (fun j _ ↦ (measurable_const.mul (ProbabilityTheory.measurable_gaussianPDF _ _)).aemeasurable)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : (sigmaSq j).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (hsigma j))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ProbabilityTheory.gaussianReal_apply (μ j) hv s]

/-- Integrability of the identity observable $y \mapsto y$ under `mogpPredictiveMeasure`. -/
theorem integrable_id_mogpPredictiveMeasure {M : ℕ} (γ μ sigmaSq : Fin M → ℝ) :
    Integrable id (mogpPredictiveMeasure γ μ sigmaSq) := by
  rw [mogpPredictiveMeasure_def, ProbabilityTheory.mixtureMeasure_def,
    integrable_finsetSum_measure]
  intro j _
  exact ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).smul_measure
    ENNReal.ofReal_ne_top

/-- First moment (expectation) of `mogpPredictiveMeasure`:
$\int y \, dP_{\mathrm{MoGP}}(y) = \sum_{j=1}^M \gamma_j \mu_j$ when $\gamma_j \ge 0$. -/
theorem integral_id_mogpPredictiveMeasure {M : ℕ} {γ : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ j) (μ sigmaSq : Fin M → ℝ) :
    ∫ y, y ∂(mogpPredictiveMeasure γ μ sigmaSq) = ∑ j, γ j * μ j := by
  rw [mogpPredictiveMeasure_def, ProbabilityTheory.mixtureMeasure_def,
    integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hγ₀ j), smul_eq_mul,
      ProbabilityTheory.integral_id_gaussianReal]
  · intro j _
    exact ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).smul_measure
      ENNReal.ofReal_ne_top

private lemma integral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ y : ℝ, y ^ 2 ∂(ProbabilityTheory.gaussianReal m v) = (v : ℝ) + m ^ 2 := by
  have hmem : MemLp id 2 (ProbabilityTheory.gaussianReal m v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hvar := ProbabilityTheory.variance_eq_sub hmem
  simp only [id_eq] at hvar
  rw [ProbabilityTheory.variance_id_gaussianReal, ProbabilityTheory.integral_id_gaussianReal]
    at hvar
  change (v : ℝ) = (∫ y : ℝ, y ^ 2 ∂ProbabilityTheory.gaussianReal m v) - m ^ 2 at hvar
  linarith

/-- Integrability of the squared observable $y \mapsto y^2$ under `mogpPredictiveMeasure`. -/
theorem integrable_sq_mogpPredictiveMeasure {M : ℕ} (γ μ sigmaSq : Fin M → ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 2) (mogpPredictiveMeasure γ μ sigmaSq) := by
  rw [mogpPredictiveMeasure_def, ProbabilityTheory.mixtureMeasure_def,
    integrable_finsetSum_measure]
  intro j _
  exact (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq.smul_measure
    ENNReal.ofReal_ne_top

/-- Second moment of `mogpPredictiveMeasure`:
$\int y^2 \, dP_{\mathrm{MoGP}}(y) = \sum_{j=1}^M \gamma_j (\Sigma_j + \mu_j^2)$ when
$\gamma_j \ge 0$ and $\Sigma_j \ge 0$. -/
theorem integral_sq_mogpPredictiveMeasure {M : ℕ} {γ μ sigmaSq : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ j) (hsigma : ∀ j, 0 ≤ sigmaSq j) :
    ∫ y, y ^ 2 ∂(mogpPredictiveMeasure γ μ sigmaSq) = ∑ j, γ j * (sigmaSq j + μ j ^ 2) := by
  rw [mogpPredictiveMeasure_def, ProbabilityTheory.mixtureMeasure_def,
    integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hγ₀ j), smul_eq_mul,
      integral_sq_gaussianReal, Real.coe_toNNReal (sigmaSq j) (hsigma j)]
  · intro j _
    exact (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq.smul_measure
      ENNReal.ofReal_ne_top

/-- Membership of `id` in $L^2(\mathrm{mogpPredictiveMeasure}\;\gamma\;\mu\;\Sigma)$. -/
theorem memLp_id_mogpPredictiveMeasure {M : ℕ} (γ μ sigmaSq : Fin M → ℝ) :
    MemLp id 2 (mogpPredictiveMeasure γ μ sigmaSq) := by
  refine (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr ?_
  simpa using integrable_sq_mogpPredictiveMeasure γ μ sigmaSq

/-- Variance of `mogpPredictiveMeasure`:
$\mathrm{Var}[Y] = \sum_{j=1}^M \gamma_j (\Sigma_j + \mu_j^2) - (\sum_{j=1}^M \gamma_j \mu_j)^2$.
-/
theorem variance_id_mogpPredictiveMeasure {M : ℕ} {γ μ sigmaSq : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ j) (hγ₁ : ∑ j, γ j = 1) (hsigma : ∀ j, 0 ≤ sigmaSq j) :
    Var[id; mogpPredictiveMeasure γ μ sigmaSq] =
      (∑ j, γ j * (sigmaSq j + μ j ^ 2)) - (∑ j, γ j * μ j) ^ 2 := by
  have _ : IsProbabilityMeasure (mogpPredictiveMeasure γ μ sigmaSq) :=
    isProbabilityMeasure_mogpPredictiveMeasure hγ₀ hγ₁ μ sigmaSq
  rw [ProbabilityTheory.variance_eq_sub (memLp_id_mogpPredictiveMeasure γ μ sigmaSq)]
  change (∫ y : ℝ, y ^ 2 ∂mogpPredictiveMeasure γ μ sigmaSq) -
    (∫ y : ℝ, y ∂mogpPredictiveMeasure γ μ sigmaSq) ^ 2 = _
  rw [integral_sq_mogpPredictiveMeasure hγ₀ hsigma,
    integral_id_mogpPredictiveMeasure hγ₀ μ sigmaSq]

/-- Law of total variance for `mogpPredictiveMeasure`:
$\mathrm{Var}[Y] = \sum_{j=1}^M \gamma_j \Sigma_j +
\sum_{j=1}^M \gamma_j (\mu_j - \sum_{l=1}^M \gamma_l \mu_l)^2$. -/
theorem variance_id_mogpPredictiveMeasure_eq_total_variance {M : ℕ} {γ μ sigmaSq : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ j) (hγ₁ : ∑ j, γ j = 1) (hsigma : ∀ j, 0 ≤ sigmaSq j) :
    Var[id; mogpPredictiveMeasure γ μ sigmaSq] =
      (∑ j, γ j * sigmaSq j) + ∑ j, γ j * (μ j - ∑ l, γ l * μ l) ^ 2 := by
  rw [variance_id_mogpPredictiveMeasure hγ₀ hγ₁ hsigma]
  set m := ∑ l, γ l * μ l
  have hdecomp : (∑ j, γ j * (μ j - m) ^ 2) = (∑ j, γ j * μ j ^ 2) - m ^ 2 := by
    have hterm : ∀ j : Fin M,
        γ j * (μ j - m) ^ 2 = γ j * μ j ^ 2 - 2 * m * (γ j * μ j) + m ^ 2 * γ j := fun j ↦ by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hγ₁]
    change (∑ j, γ j * μ j ^ 2) - 2 * m * m + m ^ 2 * 1 = _
    ring
  rw [hdecomp]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

/-- Characteristic function of `mogpPredictiveMeasure` as the $\gamma$-weighted sum of component
Gaussian characteristic functions. -/
theorem charFun_mogpPredictiveMeasure {M : ℕ} {γ : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ j) (μ sigmaSq : Fin M → ℝ) (t : ℝ) :
    charFun (mogpPredictiveMeasure γ μ sigmaSq) t =
      ∑ j : Fin M, (γ j : ℂ) *
        Complex.exp ((t : ℂ) * (μ j : ℂ) * Complex.I -
          ((sigmaSq j).toNNReal : ℂ) * (t : ℂ) ^ 2 / 2) := by
  rw [mogpPredictiveMeasure_def, ProbabilityTheory.charFun_mixtureMeasure hγ₀]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.charFun_gaussianReal]

end PredictiveGaussianMixture

/-! ### 5. End-to-End MoGP Assembly and Non-Vacuity Witnesses -/

section AssemblyAndWitnesses

/-- End-to-end MoGP predictive distribution theorem: given Dirichlet process gating weights
`dpGatingProb K_φ z c α i M` and local GP experts whose augmented kernel matrices are positive
semidefinite with positive noise variances $\sigma_j^2 > 0$, the resulting $(M + 1)$-component
MoGP predictive distribution at $z^*$ is a probability measure with closed-form first and second
moments. -/
theorem mogpPredictiveMeasure_dp_gp_moments {N M : ℕ} {Z : Type*}
    (K_φ : Z → Z → ℝ) (hK_φ : ∀ x y, 0 ≤ K_φ x y)
    (z_gate : Fin N → Z) (c : Fin N → ℕ) {α : ℝ} (hα : 0 < α) (i : Fin N)
    (hc : ∀ i' ∈ Finset.univ.erase i, c i' < M)
    (hdenom : ∑ i' ∈ Finset.univ.erase i, K_φ (z_gate i) (z_gate i') ≠ 0)
    (N_exp : Fin (M + 1) → ℕ) (k : Fin (M + 1) → Z → Z → ℝ)
    (z_exp : ∀ j : Fin (M + 1), Fin (N_exp j) → Z)
    (y_exp : ∀ j : Fin (M + 1), Fin (N_exp j) → ℝ)
    (σSq : Fin (M + 1) → ℝ) (hσ : ∀ j, 0 < σSq j) (zStar : Z)
    (hK_exp : ∀ j : Fin (M + 1), (Matrix.of fun a b : Fin (N_exp j) ⊕ Unit ↦
      k j (Sum.elim (z_exp j) (fun _ ↦ zStar) a)
        (Sum.elim (z_exp j) (fun _ ↦ zStar) b)).PosSemidef) :
    let γ := dpGatingProb K_φ z_gate c α i M
    let μ := fun j : Fin (M + 1) ↦ gpPredictiveMean (k j) (z_exp j) (y_exp j) (σSq j) zStar
    let sigmaSq := fun j : Fin (M + 1) ↦ gpPredictiveVar (k j) (z_exp j) (σSq j) zStar
    IsProbabilityMeasure (mogpPredictiveMeasure γ μ sigmaSq) ∧
      (∫ y, y ∂(mogpPredictiveMeasure γ μ sigmaSq) = ∑ j, γ j * μ j) ∧
      (∫ y, y ^ 2 ∂(mogpPredictiveMeasure γ μ sigmaSq) = ∑ j, γ j * (sigmaSq j + μ j ^ 2)) := by
  intro γ μ sigmaSq
  have hγ₀ : ∀ j, 0 ≤ γ j := dpGatingProb_nonneg hK_φ z_gate c hα i M
  have hγ₁ : ∑ j, γ j = 1 := sum_dpGatingProb_eq_one K_φ z_gate c hα i M hc hdenom
  have hsigma : ∀ j, 0 ≤ sigmaSq j := fun j ↦
    gpPredictiveVar_nonneg (k j) (z_exp j) (hσ j) zStar (hK_exp j)
  exact ⟨isProbabilityMeasure_mogpPredictiveMeasure hγ₀ hγ₁ μ sigmaSq,
    integral_id_mogpPredictiveMeasure hγ₀ μ sigmaSq,
    integral_sq_mogpPredictiveMeasure hγ₀ hsigma⟩

private lemma linearBiasKernel_posSemidef (xs : Fin 2 → ℝ) :
    (Matrix.of fun p q : Fin 2 ↦ (1 : ℝ) + xs p * xs q).PosSemidef := by
  rw [Matrix.PosSemidef]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    simp [mul_comm]
  · rw [Finsupp.sum_fintype v
      (fun i xi ↦ v.sum fun j xj ↦
        star xi * (Matrix.of fun p q : Fin 2 ↦ (1 : ℝ) + xs p * xs q) i j * xj)
      (fun _ ↦ by simp)]
    have hinner : ∀ i : Fin 2,
        (v.sum fun j xj ↦
          star (v i) * (Matrix.of fun p q : Fin 2 ↦ (1 : ℝ) + xs p * xs q) i j * xj) =
        ∑ j : Fin 2,
          star (v i) * (Matrix.of fun p q : Fin 2 ↦ (1 : ℝ) + xs p * xs q) i j * v j :=
      fun i ↦ Finsupp.sum_fintype v _ (fun _ ↦ by simp)
    simp_rw [hinner]
    simp only [star_trivial, Fin.sum_univ_two, Matrix.of_apply]
    have hsq : 0 ≤ (v 0 + v 1) ^ 2 + (v 0 * xs 0 + v 1 * xs 1) ^ 2 := by positivity
    linarith

/-- Concrete non-vacuity and sharpness witness for MoGP gating, local GP regression, and
predictive Gaussian mixture moments on nontrivial inputs:
1. For $N = 2$ observations at $z = (0, 1)$ with cluster assignments $c = (0, 1)$, constant gating
   kernel $K_\phi \equiv 1$, and $\alpha = 1$, `dpGatingProb` at $i = 0$ with $M = 2$ yields
   gating weights $(0, 1/2, 1/2)$ on $\mathrm{Fin}\,3$ summing to $1$.
2. For a local GP with linear-bias kernel $k(x, y) = 1 + x y$, training point $z_0 = 0$, target
   $y_0 = 2$, noise variance $\sigma^2 = 1$, and test input $z^* = 1$, the noisy Gram matrix is
   positive definite, the predictive mean is $1$, and the predictive variance is $3/2 \in (0, 2]$.
3. For a $2$-component Gaussian mixture with weights $(1/3, 2/3)$, means $(-1, 2)$, and variances
   $(1/2, 1/4)$, the predictive distribution is a probability measure with mean $1$, second moment
   $10/3$, and variance $7/3$. -/
theorem exists_nontrivial_mogp_witness :
    let K_φ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let z_gate : Fin 2 → ℝ := ![0, 1]
    let c_gate : Fin 2 → ℕ := ![0, 1]
    let k_gp : ℝ → ℝ → ℝ := fun x y ↦ 1 + x * y
    let z_gp : Fin 1 → ℝ := ![0]
    let y_gp : Fin 1 → ℝ := ![2]
    let γ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let μ : Fin 2 → ℝ := ![-1, 2]
    let sigmaSq : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    (∑ r : Fin 3, dpGatingProb K_φ z_gate c_gate 1 0 2 r = 1) ∧
      (gpNoiseGramMatrix k_gp z_gp 1).PosDef ∧
      gpPredictiveMean k_gp z_gp y_gp 1 1 = 1 ∧
      gpPredictiveVar k_gp z_gp 1 1 = 3 / 2 ∧
      0 < gpPredictiveVar k_gp z_gp 1 1 ∧
      gpPredictiveVar k_gp z_gp 1 1 ≤ k_gp 1 1 ∧
      IsProbabilityMeasure (mogpPredictiveMeasure γ μ sigmaSq) ∧
      (∫ y, y ∂(mogpPredictiveMeasure γ μ sigmaSq) = 1) ∧
      (∫ y, y ^ 2 ∂(mogpPredictiveMeasure γ μ sigmaSq) = 10 / 3) ∧
      Var[id; mogpPredictiveMeasure γ μ sigmaSq] = 7 / 3 := by
  intro K_φ z_gate c_gate k_gp z_gp y_gp γ μ sigmaSq
  have hgate_sum : ∑ r : Fin 3, dpGatingProb K_φ z_gate c_gate 1 0 2 r = 1 := by
    refine sum_dpGatingProb_eq_one K_φ z_gate c_gate zero_lt_one 0 2 ?_ ?_
    · intro i' hi'
      have hlt : i'.1 < 2 := i'.isLt
      have hne : i' ≠ 0 := (Finset.mem_erase.mp hi').1
      have h1 : i' = 1 := Fin.ext (by omega)
      rw [h1]
      simp [c_gate]
    · simp [K_φ]
  have hgram_psd : (gpGramMatrix k_gp z_gp).PosSemidef := by
    have heq : (Matrix.of fun p q : Fin 2 ↦
        (1 : ℝ) + (![0, 1] : Fin 2 → ℝ) p * (![0, 1] : Fin 2 → ℝ) q).submatrix
        (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) =
        gpGramMatrix k_gp z_gp := by
      ext p q
      fin_cases p
      fin_cases q
      simp [gpGramMatrix_apply, k_gp, z_gp]
    rw [← heq]
    exact (linearBiasKernel_posSemidef ![0, 1]).submatrix _
  have hnoise_pd : (gpNoiseGramMatrix k_gp z_gp 1).PosDef :=
    posDef_gpNoiseGramMatrix k_gp z_gp hgram_psd zero_lt_one
  have hnoise_eq : gpNoiseGramMatrix k_gp z_gp 1 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext p q
    fin_cases p
    fin_cases q
    simp [gpNoiseGramMatrix_apply, k_gp, z_gp]
    norm_num
  have hinv_eq : (gpNoiseGramMatrix k_gp z_gp 1)⁻¹ =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hnoise_eq, inv_smul_matrix_real 1 (by norm_num), inv_one]
  have hmean : gpPredictiveMean k_gp z_gp y_gp 1 1 = 1 := by
    rw [gpPredictiveMean_def, hinv_eq]
    simp [dotProduct, Matrix.mulVec, gpCrossCov_apply, k_gp, z_gp, y_gp]
  have hvar : gpPredictiveVar k_gp z_gp 1 1 = 3 / 2 := by
    rw [gpPredictiveVar_def, hinv_eq]
    simp [dotProduct, Matrix.mulVec, gpCrossCov_apply, k_gp, z_gp]
    norm_num
  have hγ₀ : ∀ j : Fin 2, 0 ≤ γ j := by
    intro j
    fin_cases j <;> norm_num [γ]
  have hγ₁ : ∑ j : Fin 2, γ j = 1 := by
    simp [Fin.sum_univ_two, γ]
    norm_num
  have hsigma : ∀ j : Fin 2, 0 ≤ sigmaSq j := by
    intro j
    fin_cases j <;> norm_num [sigmaSq]
  have hprob : IsProbabilityMeasure (mogpPredictiveMeasure γ μ sigmaSq) :=
    isProbabilityMeasure_mogpPredictiveMeasure hγ₀ hγ₁ μ sigmaSq
  have hint1 : ∫ y, y ∂(mogpPredictiveMeasure γ μ sigmaSq) = 1 := by
    rw [integral_id_mogpPredictiveMeasure hγ₀ μ sigmaSq]
    simp [Fin.sum_univ_two, γ, μ]
    norm_num
  have hint2 : ∫ y, y ^ 2 ∂(mogpPredictiveMeasure γ μ sigmaSq) = 10 / 3 := by
    rw [integral_sq_mogpPredictiveMeasure hγ₀ hsigma]
    simp [Fin.sum_univ_two, γ, μ, sigmaSq]
    norm_num
  have hvar_mix : Var[id; mogpPredictiveMeasure γ μ sigmaSq] = 7 / 3 := by
    rw [variance_id_mogpPredictiveMeasure hγ₀ hγ₁ hsigma]
    simp [Fin.sum_univ_two, γ, μ, sigmaSq]
    norm_num
  refine ⟨hgate_sum, hnoise_pd, hmean, hvar, ?_, ?_, hprob, hint1, hint2, hvar_mix⟩
  · linarith
  · rw [hvar]
    dsimp [k_gp]
    norm_num

end AssemblyAndWitnesses

end Papers.arxiv_2502_05448
