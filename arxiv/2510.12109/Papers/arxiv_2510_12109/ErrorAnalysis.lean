module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Mengyao Xia, Na Ou, "Stochastic
   Finite Volume Approximation with Clustering in the Parameter Space for the Forward
   Uncertainty Quantification of Differential Equations with Random Parameters",
   arXiv:2510.12109, https://arxiv.org/abs/2510.12109. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_12109.Schemes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Analysis Setup, Moment Estimators, and $L_\infty$-Norm Estimates (Section 4 & 4.1)

Formalization of the Section 4 setup, cluster indicator moment estimators, and Section 4.1
$L_\infty$-norm error analysis (`manuscript.tex:347-466`) of Zhao Zhang, Mengyao Xia, and Na Ou,
*"Stochastic Finite Volume Approximation with Clustering in the Parameter Space for the Forward
Uncertainty Quantification of Differential Equations with Random Parameters"* (`arXiv:2510.12109`):

1. **Exact, semi-discrete, and SFV-Cluster empirical expectation and variance**
   (`manuscript.tex:349-376`):
   - Exact expectation $\mathbb{E}[p](x) = \int_\Omega p(x, y) \rho(y) \, d\mu(y)$ (`exactMean`)
     and exact variance $\mathbb{V}[p](x) = \mathbb{E}[p^2](x) - (\mathbb{E}[p](x))^2$
     (`exactVar`).
   - Exact cluster weights $\alpha_k = \int_{\omega_k} \rho(y) \, d\mu(y)$ (`exactClusterWeight`),
     empirical Monte Carlo cluster weights $\tilde{\alpha}_k = \frac{1}{N} \sum_{n=1}^N
     \mathbf{1}(y_n \in \omega_k) = \frac{m_k}{N}$ (`empiricalClusterWeight`,
     `empiricalClusterWeight_eq_indicator_avg`), and cluster-piecewise approximations
     $p_h^{xy}(x, y) = \sum_{k \in C} p_k^{xy}(x) \mathbf{1}_{\omega_k}(y)$ (`piecewiseClusterFn`).
   - Semi-discrete expectation $\mathbb{E}[p_h](x) = \sum_{k \in C} p_k(x) \alpha_k$
     (`semiDiscreteMean`) and variance $\mathbb{V}[p_h](x)$ (`semiDiscreteVar`), bridged to
     `exactMean` of `piecewiseClusterFn` (`exactMean_piecewiseClusterFn`,
     `exactSecondMoment_piecewiseClusterFn`).
   - SFV-Cluster empirical expectation $E_h[p_h](x) = \sum_{k \in C} p_k(x) \tilde{\alpha}_k$
     (`sfvClusterMean`) and empirical variance $V_h[p_h](x)$ (`sfvClusterVar`).
2. **Cluster indicator moment estimators (`manuscript.tex:381-394`, `463-466`)**:
   - Zero-order estimate $\bar{z} = m_k / N$ (`indicatorSampleMean`), second-order sample variance
     $s_k^2$ (`indicatorSampleVar`), indicator-sum reduction (`indicatorSampleVar_eq_sum_sq`),
     closed form $s_k^2 = \frac{(N - m_k) m_k}{N(N - 1)}$ (`indicatorSampleVar_eq`), exact
     $\mathrm{Binomial}(N, \alpha_k)$ unbiasedness $\mathbb{E}[s_k^2] = \alpha_k (1 - \alpha_k)$
     (`indicatorSampleVar_unbiased`, `indicatorSampleVar_binomial_expectation`), strict
     monotonicity below $N / 2$ (`indicatorSampleVar_strictMono_below_half`), and the pigeonhole
     cluster sample-size bound $\exists k \in C, m_k \ge N / N_y$ (`exists_cluster_card_ge_div`).
3. **Section 4.1 — Estimates in the $L_\infty$-norm (`\label{thm1}`, `manuscript.tex:398-461`)**:
   - Pointwise and uniform $L^\infty(D)$ expectation and variance error decompositions and bounds
     (`abs_exactMean_sub_semiDiscreteMean_le`, `abs_semiDiscreteMean_sub_sfvClusterMean_le`,
     `abs_exactMean_sub_sfvClusterMean_le`, `abs_exactVar_sub_sfvClusterVar_le`,
     `abs_exactSecondMoment_sub_sfvCluster_le`, `abs_sq_exactMean_sub_sq_sfvClusterMean_le`).
   - **Theorem 4.1** (`\label{thm1}`, `manuscript.tex:405-415`,
     `sfvCluster_linfty_error_estimates`, `sfvCluster_linfty_error_iSup`) with
     $\sigma = \max_{k \in C} \sigma_k$, and a non-constant, positive-variance intended-domain
     non-vacuity witness (`exists_sfvCluster_linfty_error_witness`).

## Main declarations

- `Papers.arxiv_2510_12109.exactMean`, `Papers.arxiv_2510_12109.exactVar`,
  `Papers.arxiv_2510_12109.exactClusterWeight`,
  `Papers.arxiv_2510_12109.empiricalClusterWeight`,
  `Papers.arxiv_2510_12109.piecewiseClusterFn`,
  `Papers.arxiv_2510_12109.semiDiscreteMean`, `Papers.arxiv_2510_12109.semiDiscreteVar`,
  `Papers.arxiv_2510_12109.sfvClusterMean`, `Papers.arxiv_2510_12109.sfvClusterVar`:
  Section 4 expectation and variance functionals (`manuscript.tex:349-376`).
- `Papers.arxiv_2510_12109.indicatorSampleMean`,
  `Papers.arxiv_2510_12109.indicatorSampleVar`,
  `Papers.arxiv_2510_12109.indicatorSampleVar_eq_sum_sq`,
  `Papers.arxiv_2510_12109.indicatorSampleVar_eq`,
  `Papers.arxiv_2510_12109.indicatorSampleVar_binomial_expectation`,
  `Papers.arxiv_2510_12109.indicatorSampleVar_strictMono_below_half`,
  `Papers.arxiv_2510_12109.exists_cluster_card_ge_div`:
  Section 4 cluster indicator moment estimators (`manuscript.tex:381-394`, `463-466`).
- `Papers.arxiv_2510_12109.sfvCluster_linfty_error_estimates`,
  `Papers.arxiv_2510_12109.sfvCluster_linfty_error_iSup`,
  `Papers.arxiv_2510_12109.exists_sfvCluster_linfty_error_witness`:
  Section 4.1 Theorem 4.1 (`\label{thm1}`, `manuscript.tex:405-415`) and non-vacuity witness.

## Source correspondence

- `manuscript.tex:349-376`: `exactMean`, `exactVar`, `exactClusterWeight`,
  `empiricalClusterWeight`, `empiricalClusterWeight_eq_indicator_avg`, `piecewiseClusterFn`,
  `semiDiscreteMean`, `semiDiscreteVar`, `sfvClusterMean`, `sfvClusterVar`,
  `exactMean_piecewiseClusterFn`, `exactSecondMoment_piecewiseClusterFn`.
- `manuscript.tex:381-394`, `463-466`: `indicatorSampleMean`, `indicatorSampleVar`,
  `indicatorSampleVar_eq_sum_sq`, `indicatorSampleVar_eq`, `indicatorSampleVar_unbiased`,
  `indicatorSampleVar_binomial_expectation`, `indicatorSampleVar_strictMono_below_half`,
  `exists_cluster_card_ge_div`.
- `manuscript.tex:398-461`: `abs_exactMean_sub_semiDiscreteMean_le`,
  `abs_semiDiscreteMean_sub_sfvClusterMean_le`, `abs_exactMean_sub_sfvClusterMean_le`,
  `abs_exactVar_sub_sfvClusterVar_le`, `abs_exactSecondMoment_sub_sfvCluster_le`,
  `abs_sq_exactMean_sub_sq_sfvClusterMean_le`, `sfvCluster_linfty_error_estimates`,
  `sfvCluster_linfty_error_iSup`, `exists_sfvCluster_linfty_error_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_12109

open MeasureTheory Filter

/-! ## Section 4: Expectation, Variance, Cluster Weights, and Moment Estimators -/

section PiecewiseClusterDefs

variable {D Ω κ : Type*}

/-- Cluster-piecewise approximation $p_h^{xy}(x, y) = \sum_{k \in C} p_k^{xy}(x)
\mathbf{1}_{\omega_k}(y)$ on $D \times \Omega$ (`manuscript.tex:359, 477, 563`). -/
noncomputable def piecewiseClusterFn (C : Finset κ) (ω : κ → Set Ω) (p_h : D → κ → ℝ)
    (x : D) (y : Ω) : ℝ :=
  ∑ k ∈ C, (ω k).indicator (fun _ ↦ p_h x k) y

/-- Unfolding lemma for `piecewiseClusterFn`. -/
lemma piecewiseClusterFn_def (C : Finset κ) (ω : κ → Set Ω) (p_h : D → κ → ℝ) (x : D) (y : Ω) :
    piecewiseClusterFn C ω p_h x y = ∑ k ∈ C, (ω k).indicator (fun _ ↦ p_h x k) y := by rfl

/-- Pointwise evaluation of `piecewiseClusterFn`. -/
@[simp, grind =]
lemma piecewiseClusterFn_apply (C : Finset κ) (ω : κ → Set Ω) (p_h : D → κ → ℝ) (x : D) (y : Ω) :
    piecewiseClusterFn C ω p_h x y = ∑ k ∈ C, (ω k).indicator (fun _ ↦ p_h x k) y := by rfl

/-- On pairwise disjoint parameter clusters, `piecewiseClusterFn` evaluates to $p_k(x)$ for
$y \in \omega_k$. -/
theorem piecewiseClusterFn_eq_of_mem {C : Finset κ} {ω : κ → Set Ω}
    (hdisj : (C : Set κ).PairwiseDisjoint ω) (p_h : D → κ → ℝ) (x : D) {k : κ} (hk : k ∈ C)
    {y : Ω} (hy : y ∈ ω k) :
    piecewiseClusterFn C ω p_h x y = p_h x k := by
  rw [piecewiseClusterFn_apply, Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hy _
  · intro j hj hjk
    have hnot : y ∉ ω j := Set.disjoint_left.mp (hdisj hk hj hjk.symm) hy
    exact Set.indicator_of_notMem hnot _
  · intro hnot; exact (hnot hk).elim

/-- On pairwise disjoint parameter clusters, squaring `piecewiseClusterFn` acts clusterwise without
cross terms. -/
theorem piecewiseClusterFn_sq {C : Finset κ} {ω : κ → Set Ω}
    (hdisj : (C : Set κ).PairwiseDisjoint ω) (p_h : D → κ → ℝ) (x : D) (y : Ω) :
    (piecewiseClusterFn C ω p_h x y) ^ 2 =
      piecewiseClusterFn C ω (fun x' k ↦ (p_h x' k) ^ 2) x y := by
  by_cases hmem : ∃ k ∈ C, y ∈ ω k
  · rcases hmem with ⟨k, hk, hy⟩
    rw [piecewiseClusterFn_eq_of_mem hdisj p_h x hk hy,
      piecewiseClusterFn_eq_of_mem hdisj (fun x' j ↦ (p_h x' j) ^ 2) x hk hy]
  · push Not at hmem
    have h0 : ∀ g : D → κ → ℝ, piecewiseClusterFn C ω g x y = 0 := fun g ↦ by
      rw [piecewiseClusterFn_apply]
      exact Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hmem k hk) _
    rw [h0 p_h, h0 (fun x' k ↦ (p_h x' k) ^ 2), zero_pow (by norm_num)]

/-- Pointwise bound $|p_h^{xy}(x, y)| \le M_h$ on all of $\Omega$ from the clusterwise bound
$|p_k(x)| \le M_h$. -/
theorem abs_piecewiseClusterFn_le {C : Finset κ} {ω : κ → Set Ω}
    (hdisj : (C : Set κ).PairwiseDisjoint ω) {p_h : D → κ → ℝ} {x : D} {M_h : ℝ}
    (hMh : 0 ≤ M_h) (hp_bdd : ∀ k ∈ C, |p_h x k| ≤ M_h) (y : Ω) :
    |piecewiseClusterFn C ω p_h x y| ≤ M_h := by
  by_cases hmem : ∃ k ∈ C, y ∈ ω k
  · rcases hmem with ⟨k, hk, hy⟩
    rw [piecewiseClusterFn_eq_of_mem hdisj p_h x hk hy]
    exact hp_bdd k hk
  · push Not at hmem
    have h0 : piecewiseClusterFn C ω p_h x y = 0 := by
      rw [piecewiseClusterFn_apply]
      exact Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hmem k hk) _
    rw [h0, abs_zero]
    exact hMh

end PiecewiseClusterDefs

section ExpectationAndVarianceDefs

variable {D Ω κ : Type*} [MeasurableSpace Ω]

private lemma integrable_sum_of_mem {μ : Measure Ω} (C : Finset κ) (f : κ → Ω → ℝ)
    (hf : ∀ k ∈ C, Integrable (f k) μ) :
    Integrable (fun y ↦ ∑ k ∈ C, f k y) μ := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun y ↦ ∑ k ∈ s, f k y) μ :=
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_sum_of_mem {μ : Measure Ω} (C : Finset κ) (f : κ → Ω → ℝ)
    (hf : ∀ k ∈ C, Integrable (f k) μ) :
    ∫ y, (∑ k ∈ C, f k y) ∂μ = ∑ k ∈ C, ∫ y, f k y ∂μ := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun y ↦ ∑ k ∈ s, f k y) μ :=
      integrable_sum_of_mem s f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hadd : ∫ y, (f a y + ∑ k ∈ s, f k y) ∂μ =
        (∫ y, f a y ∂μ) + ∫ y, (∑ k ∈ s, f k y) ∂μ := integral_add h1 h2
    simp only [Finset.sum_insert ha]
    rw [hadd, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- Exact expectation $\mathbb{E}[p](x) = \int_\Omega p(x, y) \rho(y) \, d\mu(y)$ at a physical/time
point $x \in D$ (`manuscript.tex:351-352`). -/
noncomputable def exactMean (μ : Measure Ω) (ρ : Ω → ℝ) (p : D → Ω → ℝ) (x : D) : ℝ :=
  ∫ y, p x y * ρ y ∂μ

/-- Unfolding lemma for `exactMean`. -/
lemma exactMean_def (μ : Measure Ω) (ρ : Ω → ℝ) (p : D → Ω → ℝ) (x : D) :
    exactMean μ ρ p x = ∫ y, p x y * ρ y ∂μ := by rfl

/-- Pointwise evaluation of `exactMean`. -/
@[simp, grind =]
lemma exactMean_apply (μ : Measure Ω) (ρ : Ω → ℝ) (p : D → Ω → ℝ) (x : D) :
    exactMean μ ρ p x = ∫ y, p x y * ρ y ∂μ := by rfl

/-- Exact variance $\mathbb{V}[p](x) = \mathbb{E}[p^2](x) - (\mathbb{E}[p](x))^2$ at $x \in D$
(`manuscript.tex:353-354`). -/
noncomputable def exactVar (μ : Measure Ω) (ρ : Ω → ℝ) (p : D → Ω → ℝ) (x : D) : ℝ :=
  exactMean μ ρ (fun x' y ↦ (p x' y) ^ 2) x - (exactMean μ ρ p x) ^ 2

/-- Unfolding lemma for `exactVar`. -/
lemma exactVar_def (μ : Measure Ω) (ρ : Ω → ℝ) (p : D → Ω → ℝ) (x : D) :
    exactVar μ ρ p x =
      exactMean μ ρ (fun x' y ↦ (p x' y) ^ 2) x - (exactMean μ ρ p x) ^ 2 := by rfl

/-- Pointwise evaluation of `exactVar`. -/
@[simp, grind =]
lemma exactVar_apply (μ : Measure Ω) (ρ : Ω → ℝ) (p : D → Ω → ℝ) (x : D) :
    exactVar μ ρ p x =
      (∫ y, (p x y) ^ 2 * ρ y ∂μ) - (∫ y, p x y * ρ y ∂μ) ^ 2 := by rfl

/-- Exact probability weight $\alpha_k = \int_{\omega_k} \rho(y) \, d\mu(y)$ of the $k$-th parameter
cluster $\omega_k$ (`manuscript.tex:372-373`). -/
noncomputable def exactClusterWeight (μ : Measure Ω) (ρ : Ω → ℝ) (ω : κ → Set Ω) (k : κ) : ℝ :=
  ∫ y in ω k, ρ y ∂μ

/-- Unfolding lemma for `exactClusterWeight`. -/
lemma exactClusterWeight_def (μ : Measure Ω) (ρ : Ω → ℝ) (ω : κ → Set Ω) (k : κ) :
    exactClusterWeight μ ρ ω k = ∫ y in ω k, ρ y ∂μ := by rfl

/-- Pointwise evaluation of `exactClusterWeight`. -/
@[simp, grind =]
lemma exactClusterWeight_apply (μ : Measure Ω) (ρ : Ω → ℝ) (ω : κ → Set Ω) (k : κ) :
    exactClusterWeight μ ρ ω k = ∫ y in ω k, ρ y ∂μ := by rfl

/-- Empirical Monte Carlo cluster weight
$\tilde{\alpha}_k = \frac{1}{N} \sum_{n=1}^N \mathbf{1}(y_n \in \omega_k) = \frac{m_k}{N}$, where
$m_k$ is the number of samples belonging to the $k$-th cluster (`manuscript.tex:374-375, 382-385`).
-/
noncomputable def empiricalClusterWeight (N : ℕ) (m_k : κ → ℕ) (k : κ) : ℝ :=
  (m_k k : ℝ) / (N : ℝ)

/-- Unfolding lemma for `empiricalClusterWeight`. -/
lemma empiricalClusterWeight_def (N : ℕ) (m_k : κ → ℕ) (k : κ) :
    empiricalClusterWeight N m_k k = (m_k k : ℝ) / (N : ℝ) := by rfl

/-- Pointwise evaluation of `empiricalClusterWeight`. -/
@[simp, grind =]
lemma empiricalClusterWeight_apply (N : ℕ) (m_k : κ → ℕ) (k : κ) :
    empiricalClusterWeight N m_k k = (m_k k : ℝ) / (N : ℝ) := by rfl

omit [MeasurableSpace Ω] in
/-- Bridge from the Monte Carlo indicator average
$\frac{1}{N} \sum_{n=1}^N \mathbf{1}(y_n \in \omega_k)$ (`manuscript.tex:374`) to
`empiricalClusterWeight` via the cluster sample count $m_k$. -/
theorem empiricalClusterWeight_eq_indicator_avg {N : ℕ} (y_samp : Fin N → Ω) (ω : κ → Set Ω)
    (m_k : κ → ℕ) (k : κ) [DecidablePred fun n : Fin N ↦ y_samp n ∈ ω k]
    (hmk : m_k k = (Finset.univ.filter (fun n : Fin N ↦ y_samp n ∈ ω k)).card) :
    (1 / (N : ℝ)) * ∑ n : Fin N, (ω k).indicator (fun _ ↦ (1 : ℝ)) (y_samp n) =
      empiricalClusterWeight N m_k k := by
  have hsum :
      (∑ n : Fin N, (ω k).indicator (fun _ ↦ (1 : ℝ)) (y_samp n)) =
        ((Finset.univ.filter (fun n : Fin N ↦ y_samp n ∈ ω k)).card : ℝ) := by
    trans ∑ n : Fin N, if y_samp n ∈ ω k then (1 : ℝ) else 0
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases h : y_samp n ∈ ω k <;> simp [Set.indicator, h]
    · simp [Finset.sum_boole]
  rw [hsum, empiricalClusterWeight_apply, hmk, one_div, inv_mul_eq_div]

/-- Semi-discrete expectation $\mathbb{E}[p_h](x) = \sum_{k \in C} p_k(x) \alpha_k$ of the
cluster-piecewise approximation $p_h$ with exact cluster weights $\alpha_k$
(`manuscript.tex:358-359, 420, 525`). -/
noncomputable def semiDiscreteMean (C : Finset κ) (α : κ → ℝ) (p_h : D → κ → ℝ) (x : D) : ℝ :=
  ∑ k ∈ C, p_h x k * α k

/-- Unfolding lemma for `semiDiscreteMean`. -/
lemma semiDiscreteMean_def (C : Finset κ) (α : κ → ℝ) (p_h : D → κ → ℝ) (x : D) :
    semiDiscreteMean C α p_h x = ∑ k ∈ C, p_h x k * α k := by rfl

/-- Pointwise evaluation of `semiDiscreteMean`. -/
@[simp, grind =]
lemma semiDiscreteMean_apply (C : Finset κ) (α : κ → ℝ) (p_h : D → κ → ℝ) (x : D) :
    semiDiscreteMean C α p_h x = ∑ k ∈ C, p_h x k * α k := by rfl

/-- Semi-discrete variance $\mathbb{V}[p_h](x) = \mathbb{E}[p_h^2](x) - (\mathbb{E}[p_h](x))^2$
(`manuscript.tex:360-361`). -/
noncomputable def semiDiscreteVar (C : Finset κ) (α : κ → ℝ) (p_h : D → κ → ℝ) (x : D) : ℝ :=
  semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x - (semiDiscreteMean C α p_h x) ^ 2

/-- Unfolding lemma for `semiDiscreteVar`. -/
lemma semiDiscreteVar_def (C : Finset κ) (α : κ → ℝ) (p_h : D → κ → ℝ) (x : D) :
    semiDiscreteVar C α p_h x =
      semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x - (semiDiscreteMean C α p_h x) ^ 2 := by
  rfl

/-- Pointwise evaluation of `semiDiscreteVar`. -/
@[simp, grind =]
lemma semiDiscreteVar_apply (C : Finset κ) (α : κ → ℝ) (p_h : D → κ → ℝ) (x : D) :
    semiDiscreteVar C α p_h x =
      (∑ k ∈ C, (p_h x k) ^ 2 * α k) - (∑ k ∈ C, p_h x k * α k) ^ 2 := by rfl

/-- Integrability of `piecewiseClusterFn C ω p_h x y * ρ y` on $\Omega$ when $\rho$ is integrable
and each cluster $\omega_k$ is measurable. -/
theorem integrable_piecewiseClusterFn_mul {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    {ρ : Ω → ℝ} (hmeas : ∀ k ∈ C, MeasurableSet (ω k)) (hρ_int : Integrable ρ μ)
    (p_h : D → κ → ℝ) (x : D) :
    Integrable (fun y ↦ piecewiseClusterFn C ω p_h x y * ρ y) μ := by
  have heq : (fun y ↦ piecewiseClusterFn C ω p_h x y * ρ y) =
      fun y ↦ ∑ k ∈ C, (ω k).indicator (fun y' ↦ p_h x k * ρ y') y := by
    ext y
    rw [piecewiseClusterFn_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hy : y ∈ ω k <;> simp [Set.indicator, hy]
  rw [heq]
  exact integrable_sum_of_mem C _ fun k hk ↦ (hρ_int.const_mul (p_h x k)).indicator (hmeas k hk)

/-- The exact parameter-space expectation of the cluster-piecewise function `piecewiseClusterFn`
equals `semiDiscreteMean` with the exact cluster weights $\alpha_k$ (`manuscript.tex:358-359`). -/
theorem exactMean_piecewiseClusterFn {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω} {ρ : Ω → ℝ}
    (hmeas : ∀ k ∈ C, MeasurableSet (ω k)) (hρ_int : Integrable ρ μ)
    (p_h : D → κ → ℝ) (x : D) :
    exactMean μ ρ (piecewiseClusterFn C ω p_h) x =
      semiDiscreteMean C (exactClusterWeight μ ρ ω) p_h x := by
  rw [exactMean_apply, semiDiscreteMean_apply]
  have heq : (fun y ↦ piecewiseClusterFn C ω p_h x y * ρ y) =
      fun y ↦ ∑ k ∈ C, (ω k).indicator (fun y' ↦ p_h x k * ρ y') y := by
    ext y
    rw [piecewiseClusterFn_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hy : y ∈ ω k <;> simp [Set.indicator, hy]
  rw [heq, integral_sum_of_mem C _ fun k hk ↦ (hρ_int.const_mul (p_h x k)).indicator (hmeas k hk)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_indicator (hmeas k hk), integral_const_mul, exactClusterWeight_apply]

/-- The exact parameter-space second moment of `piecewiseClusterFn` equals the semi-discrete second
moment $\sum_{k \in C} (p_k(x))^2 \alpha_k$ (`manuscript.tex:563-564`). -/
theorem exactSecondMoment_piecewiseClusterFn {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    {ρ : Ω → ℝ} (hmeas : ∀ k ∈ C, MeasurableSet (ω k)) (hdisj : (C : Set κ).PairwiseDisjoint ω)
    (hρ_int : Integrable ρ μ) (p_h : D → κ → ℝ) (x : D) :
    exactMean μ ρ (fun x' y ↦ (piecewiseClusterFn C ω p_h x' y) ^ 2) x =
      semiDiscreteMean C (exactClusterWeight μ ρ ω) (fun x' k ↦ (p_h x' k) ^ 2) x := by
  have heq : (fun y ↦ (piecewiseClusterFn C ω p_h x y) ^ 2 * ρ y) =
      fun y ↦ piecewiseClusterFn C ω (fun x' k ↦ (p_h x' k) ^ 2) x y * ρ y := by
    ext y
    rw [piecewiseClusterFn_sq hdisj]
  rw [exactMean_apply, heq]
  exact exactMean_piecewiseClusterFn hmeas hρ_int (fun x' k ↦ (p_h x' k) ^ 2) x

/-- SFV-Cluster empirical expectation $E_h[p_h](x) = \sum_{k \in C} p_k(x) \tilde{\alpha}_k$
(`manuscript.tex:365-366`). -/
noncomputable def sfvClusterMean (C : Finset κ) (αTilde : κ → ℝ) (p_h : D → κ → ℝ) (x : D) : ℝ :=
  ∑ k ∈ C, p_h x k * αTilde k

/-- Unfolding lemma for `sfvClusterMean`. -/
lemma sfvClusterMean_def (C : Finset κ) (αTilde : κ → ℝ) (p_h : D → κ → ℝ) (x : D) :
    sfvClusterMean C αTilde p_h x = ∑ k ∈ C, p_h x k * αTilde k := by rfl

/-- Pointwise evaluation of `sfvClusterMean`. -/
@[simp, grind =]
lemma sfvClusterMean_apply (C : Finset κ) (αTilde : κ → ℝ) (p_h : D → κ → ℝ) (x : D) :
    sfvClusterMean C αTilde p_h x = ∑ k ∈ C, p_h x k * αTilde k := by rfl

/-- SFV-Cluster empirical variance $V_h[p_h](x) = E_h[p_h^2](x) - (E_h[p_h](x))^2$
(`manuscript.tex:367-368`). -/
noncomputable def sfvClusterVar (C : Finset κ) (αTilde : κ → ℝ) (p_h : D → κ → ℝ) (x : D) : ℝ :=
  sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x - (sfvClusterMean C αTilde p_h x) ^ 2

/-- Unfolding lemma for `sfvClusterVar`. -/
lemma sfvClusterVar_def (C : Finset κ) (αTilde : κ → ℝ) (p_h : D → κ → ℝ) (x : D) :
    sfvClusterVar C αTilde p_h x =
      sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x -
        (sfvClusterMean C αTilde p_h x) ^ 2 := by rfl

/-- Pointwise evaluation of `sfvClusterVar`. -/
@[simp, grind =]
lemma sfvClusterVar_apply (C : Finset κ) (αTilde : κ → ℝ) (p_h : D → κ → ℝ) (x : D) :
    sfvClusterVar C αTilde p_h x =
      (∑ k ∈ C, (p_h x k) ^ 2 * αTilde k) - (∑ k ∈ C, p_h x k * αTilde k) ^ 2 := by rfl

/-- Zero-order moment estimate $\bar{z} = m_k / N$ of the cluster indicator random variable
$Z = \mathbf{1}(y \in \omega_k)$ (`manuscript.tex:381-385`). -/
noncomputable def indicatorSampleMean (N m_k : ℕ) : ℝ :=
  (m_k : ℝ) / (N : ℝ)

/-- Unfolding lemma for `indicatorSampleMean`. -/
lemma indicatorSampleMean_def (N m_k : ℕ) :
    indicatorSampleMean N m_k = (m_k : ℝ) / (N : ℝ) := by rfl

/-- Pointwise evaluation of `indicatorSampleMean`. -/
@[simp, grind =]
lemma indicatorSampleMean_apply (N m_k : ℕ) :
    indicatorSampleMean N m_k = (m_k : ℝ) / (N : ℝ) := by rfl

/-- Second-order sample variance estimator
$s_k^2 = \frac{1}{N - 1} \left(m_k \left(1 - \frac{m_k}{N}\right)^2
  + (N - m_k) \left(0 - \frac{m_k}{N}\right)^2\right)$
of the cluster indicator random variable $Z = \mathbf{1}(y \in \omega_k)$ with $m_k$ ones and
$N - m_k$ zeros (`manuscript.tex:386-391`). -/
noncomputable def indicatorSampleVar (N m_k : ℕ) : ℝ :=
  (1 / ((N : ℝ) - 1)) *
    ((m_k : ℝ) * (1 - (m_k : ℝ) / (N : ℝ)) ^ 2 +
      ((N : ℝ) - (m_k : ℝ)) * (0 - (m_k : ℝ) / (N : ℝ)) ^ 2)

/-- Unfolding lemma for `indicatorSampleVar`. -/
lemma indicatorSampleVar_def (N m_k : ℕ) :
    indicatorSampleVar N m_k =
      (1 / ((N : ℝ) - 1)) *
        ((m_k : ℝ) * (1 - (m_k : ℝ) / (N : ℝ)) ^ 2 +
          ((N : ℝ) - (m_k : ℝ)) * (0 - (m_k : ℝ) / (N : ℝ)) ^ 2) := by rfl

/-- **Sample-sum expansion of the cluster indicator sample variance** (`manuscript.tex:388-389`):
for any binary indicator sequence $z_i = \mathbf{1}(i \in S)$ on $N$ samples with $m_k = |S|$,
$\frac{1}{N - 1} \sum_{i=1}^N (z_i - \bar{z})^2 = s_k^2$. -/
theorem indicatorSampleVar_eq_sum_sq {N : ℕ} (S : Finset (Fin N)) :
    (1 / ((N : ℝ) - 1)) *
        ∑ i : Fin N, ((if i ∈ S then (1 : ℝ) else 0) - indicatorSampleMean N S.card) ^ 2 =
      indicatorSampleVar N S.card := by
  have hle : S.card ≤ N := by simpa using S.card_le_univ
  have hsplit :
      (∑ i : Fin N, ((if i ∈ S then (1 : ℝ) else 0) - indicatorSampleMean N S.card) ^ 2) =
        (∑ i ∈ S, (1 - (S.card : ℝ) / (N : ℝ)) ^ 2) +
          (∑ i ∈ Sᶜ, (0 - (S.card : ℝ) / (N : ℝ)) ^ 2) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi, indicatorSampleMean_apply]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnot : i ∉ S := Finset.mem_compl.mp hi
      simp [hnot, indicatorSampleMean_apply]
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle, indicatorSampleVar_def]

/-- **Closed-form identity for the second-order cluster indicator moment estimator**
(`manuscript.tex:387-391`): for $N > 1$,
$s_k^2 = \frac{1}{N - 1} \left(\sum_{i=1}^{m_k} (1 - m_k / N)^2
  + \sum_{i=1}^{N - m_k} (0 - m_k / N)^2\right) = \frac{(N - m_k) m_k}{N(N - 1)}$. -/
theorem indicatorSampleVar_eq {N : ℕ} (hN : 1 < N) (m_k : ℕ) (hmk : m_k ≤ N) :
    (1 / ((N : ℝ) - 1)) *
        ((∑ _i ∈ Finset.range m_k, (1 - (m_k : ℝ) / (N : ℝ)) ^ 2) +
          (∑ _i ∈ Finset.range (N - m_k), (0 - (m_k : ℝ) / (N : ℝ)) ^ 2)) =
      indicatorSampleVar N m_k ∧
      indicatorSampleVar N m_k =
        ((N : ℝ) - (m_k : ℝ)) * (m_k : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
    linarith
  constructor
  · rw [indicatorSampleVar_def, Finset.sum_const, Finset.sum_const, Finset.card_range,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hmk]
  · rw [indicatorSampleVar_def]
    field_simp [hN0, hN1]
    ring

/-- **Unbiasedness of the second-order cluster indicator variance estimator**
(`manuscript.tex:393`): for $N > 1$, substituting $\mathbb{E}[m_k] = N \alpha_k$ and
$\mathbb{E}[m_k^2] = N \alpha_k (1 - \alpha_k) + N^2 \alpha_k^2$ into
$(N \mathbb{E}[m_k] - \mathbb{E}[m_k^2]) / (N(N - 1))$ yields
$\sigma_k^2 = \alpha_k (1 - \alpha_k)$. -/
theorem indicatorSampleVar_unbiased {N : ℕ} (hN : 1 < N) (α_k E_mk E_mk_sq : ℝ)
    (hE1 : E_mk = (N : ℝ) * α_k)
    (hE2 : E_mk_sq = (N : ℝ) * α_k * (1 - α_k) + (N : ℝ) ^ 2 * α_k ^ 2) :
    ((N : ℝ) * E_mk - E_mk_sq) / ((N : ℝ) * ((N : ℝ) - 1)) = α_k * (1 - α_k) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
    linarith
  rw [hE1, hE2]
  field_simp [hN0, hN1]
  ring

private lemma choose_mul_sub_eq (n j : ℕ) :
    (n + 2).choose (j + 1) * (j + 1) * (n + 1 - j) =
      (n + 2) * (n + 1) * n.choose j := by
  have h1 : (n + 2).choose (j + 1) * (j + 1) = (n + 2) * (n + 1).choose j := by
    have h := Nat.choose_mul (n := n + 2) (k := j + 1) (s := 1) (by omega)
    simpa [Nat.choose_one_right] using h
  have h2 : (n + 1).choose j * (n + 1 - j) = n.choose j * (n + 1) :=
    (Nat.choose_mul_succ_eq n j).symm
  calc (n + 2).choose (j + 1) * (j + 1) * (n + 1 - j)
      = (n + 2) * ((n + 1).choose j * (n + 1 - j)) := by rw [h1, mul_assoc]
    _ = (n + 2) * (n.choose j * (n + 1)) := by rw [h2]
    _ = (n + 2) * (n + 1) * n.choose j := by ring

/-- **Exact Binomial($N, \alpha_k$) expectation of the cluster indicator variance estimator**
(`manuscript.tex:387-393`): for $N > 1$, the expectation of `indicatorSampleVar N m` under the
$\mathrm{Binomial}(N, \alpha_k)$ probability mass function
$\binom{N}{m} \alpha_k^m (1 - \alpha_k)^{N - m}$ equals $\sigma_k^2 = \alpha_k (1 - \alpha_k)$. -/
theorem indicatorSampleVar_binomial_expectation {N : ℕ} (hN : 1 < N) (α_k : ℝ) :
    ∑ m ∈ Finset.range (N + 1),
      (N.choose m : ℝ) * α_k ^ m * (1 - α_k) ^ (N - m) * indicatorSampleVar N m =
    α_k * (1 - α_k) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h0 : indicatorSampleVar (n + 2) 0 = 0 := by
    rw [(indicatorSampleVar_eq (by omega) 0 (by omega)).2]
    simp
  have hlast : indicatorSampleVar (n + 2) (n + 1 + 1) = 0 := by
    rw [(indicatorSampleVar_eq (by omega) (n + 1 + 1) le_rfl).2]
    simp
  rw [h0, hlast, mul_zero, mul_zero, add_zero, add_zero]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((n + 2).choose (j + 1) : ℝ) * α_k ^ (j + 1) * (1 - α_k) ^ (n + 2 - (j + 1)) *
          indicatorSampleVar (n + 2) (j + 1) =
        (α_k * (1 - α_k)) * (α_k ^ j * (1 - α_k) ^ (n - j) * (n.choose j : ℝ)) := by
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [(indicatorSampleVar_eq (by omega) (j + 1) (by omega)).2]
    have hsub1 : ((n + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) = ((n + 1 - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hsub_pow : n + 2 - (j + 1) = (n - j) + 1 := by omega
    have hchoose : (((n + 2).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
        ((n + 1 - j : ℕ) : ℝ) =
        (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * (n.choose j : ℝ) := by
      exact_mod_cast choose_mul_sub_eq n j
    rw [hsub1, hsub_pow, pow_succ, pow_succ]
    have hden : ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) =
        ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hden]
    have hprod_ne : ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc ((n + 2).choose (j + 1) : ℝ) * (α_k ^ j * α_k) *
            ((1 - α_k) ^ (n - j) * (1 - α_k)) *
            (((n + 1 - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
              (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
        = (α_k * (1 - α_k)) * (α_k ^ j * (1 - α_k) ^ (n - j)) *
            ((((n + 2).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
              ((n + 1 - j : ℕ) : ℝ) /
              (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) := by ring
      _ = (α_k * (1 - α_k)) * (α_k ^ j * (1 - α_k) ^ (n - j) * (n.choose j : ℝ)) := by
          rw [hchoose, mul_div_cancel_left₀ _ hprod_ne, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
  have h1 : α_k + (1 - α_k) = 1 := by ring
  rw [h1, one_pow, mul_one]

/-- **Monotonicity of the estimated cluster variance below $N / 2$** (`manuscript.tex:393`):
when $m_1 < m_2 \le N / 2$ and $N > 1$, fewer points in the cluster yield a strictly smaller
estimated variance $s_k^2 = \frac{(N - m_k) m_k}{N(N - 1)}$. -/
theorem indicatorSampleVar_strictMono_below_half {N m₁ m₂ : ℕ} (hN : 1 < N)
    (hm12 : m₁ < m₂) (hm2 : 2 * m₂ ≤ N) :
    ((N : ℝ) - (m₁ : ℝ)) * (m₁ : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) <
      ((N : ℝ) - (m₂ : ℝ)) * (m₂ : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN_gt : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
    have : 0 < (N : ℝ) - 1 := by linarith
    positivity
  rw [div_lt_div_iff_of_pos_right hden_pos]
  have hlt : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm12
  have hsum : (m₁ : ℝ) + (m₂ : ℝ) < (N : ℝ) := by
    have hm2_cast : 2 * (m₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm2
    linarith
  have hdiff :
      ((N : ℝ) - (m₂ : ℝ)) * (m₂ : ℝ) - ((N : ℝ) - (m₁ : ℝ)) * (m₁ : ℝ) =
        ((m₂ : ℝ) - (m₁ : ℝ)) * ((N : ℝ) - ((m₁ : ℝ) + (m₂ : ℝ))) := by ring
  have hpos : 0 < ((m₂ : ℝ) - (m₁ : ℝ)) * ((N : ℝ) - ((m₁ : ℝ) + (m₂ : ℝ))) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- **Cluster sample-size lower bound** (`manuscript.tex:463-466`): when $N$ samples are partitioned
across $N_y = |C| > 0$ clusters with cluster sample counts $m_k$ satisfying
$\sum_{k \in C} m_k = N$, at least one cluster $k \in C$ satisfies $m_k \ge \frac{N}{N_y}$. -/
theorem exists_cluster_card_ge_div {C : Finset κ} (hC : C.Nonempty) (m_k : κ → ℕ) (N : ℕ)
    (hsum : ∑ k ∈ C, m_k k = N) :
    ∃ k ∈ C, (N : ℝ) / (C.card : ℝ) ≤ (m_k k : ℝ) := by
  by_contra! hlt
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hsum_lt : (∑ k ∈ C, (m_k k : ℝ)) < ∑ _k ∈ C, (N : ℝ) / (C.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hC hlt
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hC_pos.ne', ← Nat.cast_sum, hsum]
    at hsum_lt
  exact lt_irrefl _ hsum_lt

end ExpectationAndVarianceDefs

/-! ## Section 4.1: Estimates in the $L_\infty$-Norm (Theorem 4.1) -/

section LInftyErrorAnalysis

variable {D Ω κ : Type*} [MeasurableSpace Ω]

/-- Across a parameter-space partition, the exact cluster weights $\alpha_k$ of a probability
density $\rho$ sum to $1$. -/
theorem sum_exactClusterWeight_eq_one {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    {ρ : Ω → ℝ} (hpart : IsParameterPartition μ C ω) (hρ_int : Integrable ρ μ)
    (hρ_one : ∫ y, ρ y ∂μ = 1) :
    ∑ k ∈ C, exactClusterWeight μ ρ ω k = 1 := by
  have h := integral_eq_sum_setIntegral_of_isParameterPartition hpart hρ_int
  simpa only [exactClusterWeight_apply, hρ_one] using h.symm

/-- Uniform bound $|\mathbb{E}[p](x)| \le M_p$ on the exact expectation when $|p(x, y)| \le M_p$ on
every cluster of a parameter-space partition. -/
theorem abs_exactMean_le {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω} {ρ : Ω → ℝ}
    {p : D → Ω → ℝ} {x : D} {M_p : ℝ}
    (hpart : IsParameterPartition μ C ω) (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ μ) (hρ_one : ∫ y, ρ y ∂μ = 1)
    (hInt_p : Integrable (fun y ↦ p x y * ρ y) μ)
    (hp_bdd : ∀ k ∈ C, ∀ y ∈ ω k, |p x y| ≤ M_p) :
    |exactMean μ ρ p x| ≤ M_p := by
  have hmeas := ((isParameterPartition_iff μ C ω).mp hpart).1
  have hdecomp := integral_eq_sum_setIntegral_of_isParameterPartition hpart hInt_p
  have hα_sum := sum_exactClusterWeight_eq_one hpart hρ_int hρ_one
  rw [exactMean_apply, hdecomp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcell : ∀ k ∈ C, |∫ y in ω k, p x y * ρ y ∂μ| ≤ M_p * exactClusterWeight μ ρ ω k := by
    intro k hk
    rw [← Real.norm_eq_abs, exactClusterWeight_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ y ∈ ω k, ‖p x y * ρ y‖ ≤ M_p * ρ y := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
      exact mul_le_mul_of_nonneg_right (hp_bdd k hk y hy) (hρ_nonneg y)
    refine (setIntegral_mono_on hInt_p.integrableOn.norm (hρ_int.integrableOn.const_mul M_p)
      (hmeas k hk) hle).trans ?_
    rw [integral_const_mul]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum, hα_sum, mul_one]

/-- Uniform bound $|E_h[p_h](x)| \le M_h$ on the SFV-Cluster empirical expectation when
$\tilde{\alpha}_k \ge 0$, $\sum_{k \in C} \tilde{\alpha}_k = 1$, and $|p_k(x)| \le M_h$. -/
theorem abs_sfvClusterMean_le {C : Finset κ} {αTilde : κ → ℝ} {p_h : D → κ → ℝ} {x : D} {M_h : ℝ}
    (hα_nonneg : ∀ k ∈ C, 0 ≤ αTilde k) (hα_sum : ∑ k ∈ C, αTilde k = 1)
    (hph_bdd : ∀ k ∈ C, |p_h x k| ≤ M_h) :
    |sfvClusterMean C αTilde p_h x| ≤ M_h := by
  rw [sfvClusterMean_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ C, |p_h x k * αTilde k| ≤ M_h * αTilde k := by
    intro k hk
    rw [abs_mul, abs_of_nonneg (hα_nonneg k hk)]
    exact mul_le_mul_of_nonneg_right (hph_bdd k hk) (hα_nonneg k hk)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, hα_sum, mul_one]

/-- First term in the pointwise $L_\infty$ expectation error proof (`manuscript.tex:420-421`):
if $|p(x, y) - p_k(x)| \le \varepsilon_x$ on each cluster $\omega_k$ of a parameter-space
partition, then $|\mathbb{E}[p](x) - \mathbb{E}[p_h](x)| \le \varepsilon_x$. -/
theorem abs_exactMean_sub_semiDiscreteMean_le {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    {ρ : Ω → ℝ} {p : D → Ω → ℝ} {p_h : D → κ → ℝ} {x : D} {ε_x : ℝ}
    (hpart : IsParameterPartition μ C ω) (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ μ) (hρ_one : ∫ y, ρ y ∂μ = 1)
    (hInt_p : Integrable (fun y ↦ p x y * ρ y) μ)
    (herr : ∀ k ∈ C, ∀ y ∈ ω k, |p x y - p_h x k| ≤ ε_x) :
    |exactMean μ ρ p x - semiDiscreteMean C (exactClusterWeight μ ρ ω) p_h x| ≤ ε_x := by
  have hmeas := ((isParameterPartition_iff μ C ω).mp hpart).1
  have hdecomp := integral_eq_sum_setIntegral_of_isParameterPartition hpart hInt_p
  have hα_sum := sum_exactClusterWeight_eq_one hpart hρ_int hρ_one
  rw [exactMean_apply, semiDiscreteMean_apply, hdecomp, ← Finset.sum_sub_distrib]
  have hcell : ∀ k ∈ C,
      |(∫ y in ω k, p x y * ρ y ∂μ) - p_h x k * exactClusterWeight μ ρ ω k| ≤
        ε_x * exactClusterWeight μ ρ ω k := by
    intro k hk
    rw [exactClusterWeight_apply, ← integral_const_mul,
      ← integral_sub hInt_p.integrableOn (hρ_int.integrableOn.const_mul _)]
    have hsub_eq : (fun y ↦ p x y * ρ y - p_h x k * ρ y) =
        fun y ↦ (p x y - p_h x k) * ρ y := by ext y; ring
    have hInt_diff : IntegrableOn (fun y ↦ (p x y - p_h x k) * ρ y) (ω k) μ := by
      rw [← hsub_eq]
      exact hInt_p.integrableOn.sub (hρ_int.integrableOn.const_mul _)
    rw [hsub_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbound : ∀ y ∈ ω k, ‖(p x y - p_h x k) * ρ y‖ ≤ ε_x * ρ y := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
      exact mul_le_mul_of_nonneg_right (herr k hk y hy) (hρ_nonneg y)
    refine (setIntegral_mono_on hInt_diff.norm (hρ_int.integrableOn.const_mul _) (hmeas k hk)
      hbound).trans ?_
    rw [integral_const_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum, hα_sum, mul_one]

/-- Second term in the pointwise $L_\infty$ expectation error proof
(`manuscript.tex:420-421, 525-526`): if $|\alpha_k - \tilde{\alpha}_k| \le \delta$ and
$|p_k(x)| \le M_h$ for all $k \in C$, then
$|\sum_{k \in C} p_k(x) (\alpha_k - \tilde{\alpha}_k)| \le |C| \cdot \delta \cdot M_h$. -/
theorem abs_semiDiscreteMean_sub_sfvClusterMean_le {C : Finset κ} {α αTilde : κ → ℝ}
    {p_h : D → κ → ℝ} {x : D} {δ M_h : ℝ} (hδ : 0 ≤ δ)
    (hα_err : ∀ k ∈ C, |α k - αTilde k| ≤ δ)
    (hp_bdd : ∀ k ∈ C, |p_h x k| ≤ M_h) :
    |semiDiscreteMean C α p_h x - sfvClusterMean C αTilde p_h x| ≤
      (C.card : ℝ) * δ * M_h := by
  rw [semiDiscreteMean_apply, sfvClusterMean_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ C, |p_h x k * α k - p_h x k * αTilde k| ≤ δ * M_h := by
    intro k hk
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul (hα_err k hk) (hp_bdd k hk) (abs_nonneg _) hδ
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Pointwise expectation error estimate in $L_\infty$ analysis** (`manuscript.tex:418-422`):
$|\mathbb{E}[p](x) - E_h[p_h](x)|
  \le \varepsilon_x + c_{\mathrm{MC}} M_h \frac{\sigma N_y}{\sqrt{N}}$. -/
theorem abs_exactMean_sub_sfvClusterMean_le {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    {ρ : Ω → ℝ} {αTilde : κ → ℝ} {p : D → Ω → ℝ} {p_h : D → κ → ℝ} {x : D}
    {ε_x c_mc σ M_h : ℝ} {N : ℕ}
    (hpart : IsParameterPartition μ C ω) (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ μ) (hρ_one : ∫ y, ρ y ∂μ = 1)
    (hInt_p : Integrable (fun y ↦ p x y * ρ y) μ)
    (herr : ∀ k ∈ C, ∀ y ∈ ω k, |p x y - p_h x k| ≤ ε_x)
    (hc_mc : 0 ≤ c_mc) (hσ : 0 ≤ σ)
    (hα_err : ∀ k ∈ C, |exactClusterWeight μ ρ ω k - αTilde k| ≤ c_mc * (σ / Real.sqrt (N : ℝ)))
    (hp_bdd : ∀ k ∈ C, |p_h x k| ≤ M_h) :
    |exactMean μ ρ p x - sfvClusterMean C αTilde p_h x| ≤
      ε_x + (c_mc * M_h) * (σ * (C.card : ℝ) / Real.sqrt (N : ℝ)) := by
  have htri :
      |exactMean μ ρ p x - sfvClusterMean C αTilde p_h x| ≤
        |exactMean μ ρ p x - semiDiscreteMean C (exactClusterWeight μ ρ ω) p_h x| +
          |semiDiscreteMean C (exactClusterWeight μ ρ ω) p_h x - sfvClusterMean C αTilde p_h x| :=
    abs_sub_le _ _ _
  have h1 := abs_exactMean_sub_semiDiscreteMean_le hpart hρ_nonneg hρ_int hρ_one hInt_p herr
  have hδ : 0 ≤ c_mc * (σ / Real.sqrt (N : ℝ)) := by positivity
  have h2 := abs_semiDiscreteMean_sub_sfvClusterMean_le hδ hα_err hp_bdd
  have h2_eq : (C.card : ℝ) * (c_mc * (σ / Real.sqrt (N : ℝ))) * M_h =
      (c_mc * M_h) * (σ * (C.card : ℝ) / Real.sqrt (N : ℝ)) := by ring
  linarith

/-- Variance error triangle decomposition (`manuscript.tex:432-434, 541-542`):
$|\mathbb{V}[p](x) - V_h[p_h](x)|
  \le |\mathbb{E}[p^2](x) - E_h[p_h^2](x)| + |(\mathbb{E}[p](x))^2 - (E_h[p_h](x))^2|$. -/
theorem abs_exactVar_sub_sfvClusterVar_le (μ : Measure Ω) (C : Finset κ) (ρ : Ω → ℝ)
    (αTilde : κ → ℝ) (p : D → Ω → ℝ) (p_h : D → κ → ℝ) (x : D) :
    |exactVar μ ρ p x - sfvClusterVar C αTilde p_h x| ≤
      |exactMean μ ρ (fun x' y ↦ (p x' y) ^ 2) x -
          sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x| +
        |(exactMean μ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2| := by
  rw [exactVar_def, sfvClusterVar_def]
  have hrew :
      (exactMean μ ρ (fun x' y ↦ (p x' y) ^ 2) x - (exactMean μ ρ p x) ^ 2) -
          (sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x -
            (sfvClusterMean C αTilde p_h x) ^ 2) =
        (exactMean μ ρ (fun x' y ↦ (p x' y) ^ 2) x -
            sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x) -
          ((exactMean μ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2) := by ring
  rw [hrew]
  exact abs_sub _ _

/-- Second-moment error estimate in the $L_\infty$ variance proof (`manuscript.tex:436-446`):
$|\mathbb{E}[p^2](x) - E_h[p_h^2](x)|
  \le C_{\mathrm{sum}} \varepsilon_x + c_{\mathrm{MC}} M_{h, 2} \frac{\sigma N_y}{\sqrt{N}}$. -/
theorem abs_exactSecondMoment_sub_sfvCluster_le {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    {ρ : Ω → ℝ} {αTilde : κ → ℝ} {p : D → Ω → ℝ} {p_h : D → κ → ℝ} {x : D}
    {ε_x C_sum c_mc σ M_h2 : ℝ} {N : ℕ}
    (hpart : IsParameterPartition μ C ω) (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ μ) (hρ_one : ∫ y, ρ y ∂μ = 1)
    (hInt_p2 : Integrable (fun y ↦ (p x y) ^ 2 * ρ y) μ)
    (herr : ∀ k ∈ C, ∀ y ∈ ω k, |p x y - p_h x k| ≤ ε_x)
    (hsum_bdd : ∀ k ∈ C, ∀ y ∈ ω k, |p x y + p_h x k| ≤ C_sum)
    (hC_sum : 0 ≤ C_sum) (hc_mc : 0 ≤ c_mc) (hσ : 0 ≤ σ)
    (hα_err : ∀ k ∈ C, |exactClusterWeight μ ρ ω k - αTilde k| ≤ c_mc * (σ / Real.sqrt (N : ℝ)))
    (hp2_bdd : ∀ k ∈ C, |(p_h x k) ^ 2| ≤ M_h2) :
    |exactMean μ ρ (fun x' y ↦ (p x' y) ^ 2) x -
        sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x| ≤
      C_sum * ε_x + (c_mc * M_h2) * (σ * (C.card : ℝ) / Real.sqrt (N : ℝ)) := by
  have herr2 : ∀ k ∈ C, ∀ y ∈ ω k, |(p x y) ^ 2 - (p_h x k) ^ 2| ≤ C_sum * ε_x := by
    intro k hk y hy
    have hfac : (p x y) ^ 2 - (p_h x k) ^ 2 = (p x y + p_h x k) * (p x y - p_h x k) := by ring
    rw [hfac, abs_mul]
    exact mul_le_mul (hsum_bdd k hk y hy) (herr k hk y hy) (abs_nonneg _) hC_sum
  exact abs_exactMean_sub_sfvClusterMean_le hpart hρ_nonneg hρ_int hρ_one hInt_p2
    herr2 hc_mc hσ hα_err hp2_bdd

/-- Squared-expectation difference estimate (`manuscript.tex:449-455, 574-578`):
$|(\mathbb{E}[p](x))^2 - (E_h[p_h](x))^2|
  \le C_{\mathrm{mean}} |\mathbb{E}[p](x) - E_h[p_h](x)|$ when
$|\mathbb{E}[p](x) + E_h[p_h](x)| \le C_{\mathrm{mean}}$. -/
theorem abs_sq_exactMean_sub_sq_sfvClusterMean_le {μ : Measure Ω} {C : Finset κ} {ρ : Ω → ℝ}
    {αTilde : κ → ℝ} {p : D → Ω → ℝ} {p_h : D → κ → ℝ} {x : D} {C_mean : ℝ}
    (hmean_sum : |exactMean μ ρ p x + sfvClusterMean C αTilde p_h x| ≤ C_mean) :
    |(exactMean μ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2| ≤
      C_mean * |exactMean μ ρ p x - sfvClusterMean C αTilde p_h x| := by
  have hfac :
      (exactMean μ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2 =
        (exactMean μ ρ p x + sfvClusterMean C αTilde p_h x) *
          (exactMean μ ρ p x - sfvClusterMean C αTilde p_h x) := by ring
  rw [hfac, abs_mul]
  exact mul_le_mul_of_nonneg_right hmean_sum (abs_nonneg _)

/-- **Theorem 4.1 (`\label{thm1}`, `manuscript.tex:405-415`) — SFV-Cluster $L_\infty$-norm error
estimates for expectation and variance**:
given a parameter-space partition $\{\omega_k\}_{k \in C}$ ($N_y = |C|$), probability density
$\rho \ge 0$ with $\int_\Omega \rho = 1$, bounded exact and approximate solutions $|p| \le M_p$,
$|p_h| \le M_h$, empirical cluster probability weights $\tilde{\alpha}_k \ge 0$ summing to $1$,
the $L^\infty(D \times \Omega)$ discretization bound
$\|p - p_h\|_{L^\infty(D \times \Omega)} \le C_1 \Delta x^q + C_2 \Delta y^r$, and the Monte
Carlo cluster-weight bound $|\alpha_k - \tilde{\alpha}_k| \le c_{\mathrm{MC}}
\frac{\sigma_k}{\sqrt{N}}$, let $\sigma = \max_{k \in C} \sigma_k$. Then both the expectation and
variance $L^\infty(D)$ errors are bounded by
$\mathcal{O}(\Delta x^q + \Delta y^r + \frac{\sigma N_y}{\sqrt{N}})$. -/
theorem sfvCluster_linfty_error_estimates {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    {ρ : Ω → ℝ} {αTilde σ_k : κ → ℝ} {p : D → Ω → ℝ} {p_h : D → κ → ℝ}
    {C₁ C₂ dx dy q r c_mc M_p M_h : ℝ} {N : ℕ}
    (hpart : IsParameterPartition μ C ω) (hC : C.Nonempty)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_int : Integrable ρ μ) (hρ_one : ∫ y, ρ y ∂μ = 1)
    (hInt_p : ∀ x, Integrable (fun y ↦ p x y * ρ y) μ)
    (hInt_p2 : ∀ x, Integrable (fun y ↦ (p x y) ^ 2 * ρ y) μ)
    (hMp : 0 ≤ M_p) (hp_bdd : ∀ x, ∀ k ∈ C, ∀ y ∈ ω k, |p x y| ≤ M_p)
    (hMh : 0 ≤ M_h) (hph_bdd : ∀ x, ∀ k ∈ C, |p_h x k| ≤ M_h)
    (hαTilde_nonneg : ∀ k ∈ C, 0 ≤ αTilde k) (hαTilde_sum : ∑ k ∈ C, αTilde k = 1)
    (herr : ∀ x, ∀ k ∈ C, ∀ y ∈ ω k, |p x y - p_h x k| ≤ C₁ * dx ^ q + C₂ * dy ^ r)
    (hc_mc : 0 ≤ c_mc) (hσ_k : ∀ k ∈ C, 0 ≤ σ_k k)
    (hα_err : ∀ k ∈ C, |exactClusterWeight μ ρ ω k - αTilde k| ≤
      c_mc * (σ_k k / Real.sqrt (N : ℝ))) :
    let σ := C.sup' hC σ_k
    let C₃ := c_mc * M_h
    let C₁' := 2 * (M_p + M_h) * C₁
    let C₂' := 2 * (M_p + M_h) * C₂
    let C₃' := c_mc * (M_h ^ 2 + (M_p + M_h) * M_h)
    (∀ x : D,
      |exactMean μ ρ p x - sfvClusterMean C αTilde p_h x| ≤
        C₁ * dx ^ q + C₂ * dy ^ r + C₃ * (σ * (C.card : ℝ) / Real.sqrt (N : ℝ))) ∧
    (∀ x : D,
      |exactVar μ ρ p x - sfvClusterVar C αTilde p_h x| ≤
        C₁' * dx ^ q + C₂' * dy ^ r + C₃' * (σ * (C.card : ℝ) / Real.sqrt (N : ℝ))) := by
  let σ : ℝ := C.sup' hC σ_k
  have hσ_nonneg : 0 ≤ σ := by
    rcases hC with ⟨k0, hk0⟩
    exact (hσ_k k0 hk0).trans (Finset.le_sup' σ_k hk0)
  have hα_err_max : ∀ k ∈ C,
      |exactClusterWeight μ ρ ω k - αTilde k| ≤ c_mc * (σ / Real.sqrt (N : ℝ)) := by
    intro k hk
    refine (hα_err k hk).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc_mc
    exact div_le_div_of_nonneg_right (Finset.le_sup' σ_k hk) (Real.sqrt_nonneg _)
  have hMean : ∀ x : D,
      |exactMean μ ρ p x - sfvClusterMean C αTilde p_h x| ≤
        C₁ * dx ^ q + C₂ * dy ^ r + (c_mc * M_h) * (σ * (C.card : ℝ) / Real.sqrt (N : ℝ)) :=
    fun x ↦ abs_exactMean_sub_sfvClusterMean_le hpart hρ_nonneg hρ_int hρ_one (hInt_p x)
      (herr x) hc_mc hσ_nonneg hα_err_max (hph_bdd x)
  refine ⟨hMean, fun x ↦ ?_⟩
  have htri := abs_exactVar_sub_sfvClusterVar_le μ C ρ αTilde p p_h x
  have hsum_bdd : ∀ k ∈ C, ∀ y ∈ ω k, |p x y + p_h x k| ≤ M_p + M_h := fun k hk y hy ↦
    (abs_add_le _ _).trans (add_le_add (hp_bdd x k hk y hy) (hph_bdd x k hk))
  have hp2_bdd : ∀ k ∈ C, |(p_h x k) ^ 2| ≤ M_h ^ 2 := fun k hk ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hph_bdd x k hk) 2
  have h2nd := abs_exactSecondMoment_sub_sfvCluster_le hpart hρ_nonneg hρ_int hρ_one (hInt_p2 x)
    (herr x) hsum_bdd (add_nonneg hMp hMh) hc_mc hσ_nonneg hα_err_max hp2_bdd
  have hmean_sum : |exactMean μ ρ p x + sfvClusterMean C αTilde p_h x| ≤ M_p + M_h :=
    (abs_add_le _ _).trans
      (add_le_add
        (abs_exactMean_le hpart hρ_nonneg hρ_int hρ_one (hInt_p x) (hp_bdd x))
        (abs_sfvClusterMean_le hαTilde_nonneg hαTilde_sum (hph_bdd x)))
  have hsq := (abs_sq_exactMean_sub_sq_sfvClusterMean_le hmean_sum).trans
    (mul_le_mul_of_nonneg_left (hMean x) (add_nonneg hMp hMh))
  linarith

/-- Explicit $L^\infty(D)$ supremum-norm formulation of **Theorem 4.1** (`\label{thm1}`,
`manuscript.tex:405-415`) on any nonempty physical domain $D$. -/
theorem sfvCluster_linfty_error_iSup [Nonempty D] {μ : Measure Ω} {C : Finset κ} {ω : κ → Set Ω}
    {ρ : Ω → ℝ} {αTilde σ_k : κ → ℝ} {p : D → Ω → ℝ} {p_h : D → κ → ℝ}
    {C₁ C₂ dx dy q r c_mc M_p M_h : ℝ} {N : ℕ}
    (hpart : IsParameterPartition μ C ω) (hC : C.Nonempty)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_int : Integrable ρ μ) (hρ_one : ∫ y, ρ y ∂μ = 1)
    (hInt_p : ∀ x, Integrable (fun y ↦ p x y * ρ y) μ)
    (hInt_p2 : ∀ x, Integrable (fun y ↦ (p x y) ^ 2 * ρ y) μ)
    (hMp : 0 ≤ M_p) (hp_bdd : ∀ x, ∀ k ∈ C, ∀ y ∈ ω k, |p x y| ≤ M_p)
    (hMh : 0 ≤ M_h) (hph_bdd : ∀ x, ∀ k ∈ C, |p_h x k| ≤ M_h)
    (hαTilde_nonneg : ∀ k ∈ C, 0 ≤ αTilde k) (hαTilde_sum : ∑ k ∈ C, αTilde k = 1)
    (herr : ∀ x, ∀ k ∈ C, ∀ y ∈ ω k, |p x y - p_h x k| ≤ C₁ * dx ^ q + C₂ * dy ^ r)
    (hc_mc : 0 ≤ c_mc) (hσ_k : ∀ k ∈ C, 0 ≤ σ_k k)
    (hα_err : ∀ k ∈ C, |exactClusterWeight μ ρ ω k - αTilde k| ≤
      c_mc * (σ_k k / Real.sqrt (N : ℝ))) :
    let σ := C.sup' hC σ_k
    let C₃ := c_mc * M_h
    let C₁' := 2 * (M_p + M_h) * C₁
    let C₂' := 2 * (M_p + M_h) * C₂
    let C₃' := c_mc * (M_h ^ 2 + (M_p + M_h) * M_h)
    (⨆ x : D, |exactMean μ ρ p x - sfvClusterMean C αTilde p_h x|) ≤
        C₁ * dx ^ q + C₂ * dy ^ r + C₃ * (σ * (C.card : ℝ) / Real.sqrt (N : ℝ)) ∧
      (⨆ x : D, |exactVar μ ρ p x - sfvClusterVar C αTilde p_h x|) ≤
        C₁' * dx ^ q + C₂' * dy ^ r + C₃' * (σ * (C.card : ℝ) / Real.sqrt (N : ℝ)) := by
  have h := sfvCluster_linfty_error_estimates hpart hC hρ_nonneg hρ_int hρ_one hInt_p hInt_p2
    hMp hp_bdd hMh hph_bdd hαTilde_nonneg hαTilde_sum herr hc_mc hσ_k hα_err
  exact ⟨ciSup_le h.1, ciSup_le h.2⟩

end LInftyErrorAnalysis

/-! ## Non-Vacuity Witness for Theorem 4.1 -/

section LInftyNonVacuityWitness

/-- Unit-interval indicator ramp `t ↦ t` on `[0, 1]` and `0` outside, used for non-constant,
positive-variance non-vacuity witnesses of Theorems 4.1 and 4.2. -/
noncomputable def unitClamp (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then t else 0

/-- Unfolding lemma for `unitClamp`. -/
lemma unitClamp_def (t : ℝ) :
    unitClamp t = if t ∈ Set.Icc (0 : ℝ) 1 then t else 0 := by rfl

/-- Evaluation of `unitClamp` on `[0, 1]`. -/
@[simp, grind =]
lemma unitClamp_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : unitClamp t = t := by
  simp [unitClamp_def, ht]

/-- Measurability of `unitClamp`. -/
lemma measurable_unitClamp : Measurable unitClamp :=
  measurable_id.ite measurableSet_Icc measurable_const

/-- Uniform bound `|unitClamp t| ≤ 1`. -/
lemma abs_unitClamp_le_one (t : ℝ) : |unitClamp t| ≤ 1 := by
  rw [unitClamp_def]
  split_ifs with ht
  · rw [abs_of_nonneg ht.1]; exact ht.2
  · simp

/-- Distance bound `|unitClamp t - 1 / 2| ≤ 1 / 2`. -/
lemma abs_unitClamp_sub_half_le (t : ℝ) : |unitClamp t - 1 / 2| ≤ 1 / 2 := by
  rw [unitClamp_def]
  split_ifs with ht
  · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  · norm_num

/-- Two equal-measure clusters `[0, 1/2]` and `(1/2, 1]` form a valid parameter-space partition of
`([0, 1], volume.restrict [0, 1])`. -/
theorem twoClusterPartition :
    IsParameterPartition (volume.restrict (Set.Icc (0 : ℝ) 1))
      ({true, false} : Finset Bool)
      (fun b ↦ if b then Set.Icc (0 : ℝ) (1 / 2) else Set.Ioc (1 / 2 : ℝ) 1) := by
  rw [isParameterPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro k _; cases k
    · exact measurableSet_Ioc
    · exact measurableSet_Icc
  · intro a _ b _ hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_le.mpr hy1.1 hy2.2
    · exact Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_le.mpr hy2.1 hy1.2
    · exact (hab rfl).elim
  · have hunion :
        (⋃ k ∈ ({true, false} : Finset Bool),
          if k then Set.Icc (0 : ℝ) (1 / 2) else Set.Ioc (1 / 2 : ℝ) 1) =
          Set.Icc (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
      constructor
      · rintro ⟨k, _, hy⟩
        cases k
        · exact ⟨by linarith [hy.1], hy.2⟩
        · exact ⟨hy.1, by linarith [hy.2]⟩
      · rintro ⟨hy0, hy1⟩
        by_cases h : y ≤ 1 / 2
        · exact ⟨true, Or.inl rfl, hy0, h⟩
        · exact ⟨false, Or.inr rfl, not_le.mp h, hy1⟩
    rw [hunion]
    exact ae_eq_univ.mpr (ae_restrict_mem measurableSet_Icc)

/-- Each of the two clusters `[0, 1/2]` and `(1/2, 1]` has exact probability weight `1 / 2`. -/
theorem twoClusterWeight (b : Bool) :
    exactClusterWeight (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ (1 : ℝ))
      (fun k ↦ if k then Set.Icc (0 : ℝ) (1 / 2) else Set.Ioc (1 / 2 : ℝ) 1) b = 1 / 2 := by
  cases b
  · have hsub : Set.Ioc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num))
    rw [exactClusterWeight_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    simp
    norm_num
  · have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc_right (by norm_num)
    rw [exactClusterWeight_apply]
    simp only [↓reduceIte]
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub]
    simp

/-- The non-constant function `(x, y) ↦ unitClamp x + unitClamp y` has strictly positive exact
variance `1 / 12 > 0` at every `x : ℝ`. -/
theorem exactVar_unitClamp_add_pos (x : ℝ) :
    0 < exactVar (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ (1 : ℝ))
      (fun x' y ↦ unitClamp x' + unitClamp y) x := by
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have h1 : ∫ y, (unitClamp x + unitClamp y) * 1 ∂μ0 = unitClamp x + 1 / 2 := by
    have hcongr : ∫ y in Set.Icc (0 : ℝ) 1, (unitClamp x + unitClamp y) * 1 =
        ∫ y in Set.Icc (0 : ℝ) 1, (unitClamp x + y) := by
      refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      simp [unitClamp_of_mem hy]
    change ∫ y in Set.Icc (0 : ℝ) 1, (unitClamp x + unitClamp y) * 1 = _
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ unitClamp x * s + s ^ 2 / 2) (unitClamp x + t) t := fun t _ ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ unitClamp x * s) (unitClamp x) t := by
        simpa using (hasDerivAt_id' t).const_mul (unitClamp x)
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        have h := ((hasDerivAt_id' t).pow 2).div_const 2
        exact h.congr_deriv (by norm_num)
      exact ha.add hb
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    ring
  have h2 : ∫ y, (unitClamp x + unitClamp y) ^ 2 * 1 ∂μ0 =
      (unitClamp x) ^ 2 + unitClamp x + 1 / 3 := by
    have hcongr : ∫ y in Set.Icc (0 : ℝ) 1, (unitClamp x + unitClamp y) ^ 2 * 1 =
        ∫ y in Set.Icc (0 : ℝ) 1, ((unitClamp x) ^ 2 + 2 * unitClamp x * y + y ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      simp only [unitClamp_of_mem hy, mul_one]
      ring
    change ∫ y in Set.Icc (0 : ℝ) 1, (unitClamp x + unitClamp y) ^ 2 * 1 = _
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (unitClamp x) ^ 2 * s + unitClamp x * s ^ 2 + s ^ 3 / 3)
          ((unitClamp x) ^ 2 + 2 * unitClamp x * t + t ^ 2) t := fun t _ ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ (unitClamp x) ^ 2 * s) ((unitClamp x) ^ 2) t := by
        simpa using (hasDerivAt_id' t).const_mul ((unitClamp x) ^ 2)
      have hb : HasDerivAt (fun s : ℝ ↦ unitClamp x * s ^ 2) (2 * unitClamp x * t) t := by
        have h := ((hasDerivAt_id' t).pow 2).const_mul (unitClamp x)
        exact h.congr_deriv (by norm_num; ring)
      have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        have h := ((hasDerivAt_id' t).pow 3).div_const 3
        exact h.congr_deriv (by norm_num)
      exact (ha.add hb).add hc
    have hcont : Continuous fun s : ℝ ↦ (unitClamp x) ^ 2 + 2 * unitClamp x * s + s ^ 2 := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont.intervalIntegrable _ _)]
    ring
  rw [exactVar_apply, h1, h2]
  linarith

/-- **Intended-domain non-vacuity witness for Theorem 4.1**:
all hypotheses of `sfvCluster_linfty_error_estimates` hold jointly on the continuous probability
space $\Omega = [0, 1]$ with two equal-measure clusters $\omega_{\mathrm{true}} = [0, 1/2]$ and
$\omega_{\mathrm{false}} = (1/2, 1]$, a non-constant solution $p(x, y) = \mathrm{clamp}(x) +
\mathrm{clamp}(y)$ having strictly positive exact variance $\mathbb{V}[p](x) = 1/12 > 0$,
non-zero empirical weight perturbation $\tilde{\alpha} = (3/8, 5/8)$ ($N = 16$, $\sigma = 1/2$),
and Theorem 4.1 delivers both $L^\infty$ bounds. -/
theorem exists_sfvCluster_linfty_error_witness :
    ∃ (C : Finset Bool) (ω : Bool → Set ℝ) (ρ : ℝ → ℝ) (αTilde : Bool → ℝ)
      (p : ℝ → ℝ → ℝ) (p_h : ℝ → Bool → ℝ),
      C.Nonempty ∧
      IsParameterPartition (volume.restrict (Set.Icc (0 : ℝ) 1)) C ω ∧
      (∀ x : ℝ, 0 < exactVar (volume.restrict (Set.Icc (0 : ℝ) 1)) ρ p x) ∧
      (∀ x : ℝ,
        |exactMean (volume.restrict (Set.Icc (0 : ℝ) 1)) ρ p x -
            sfvClusterMean C αTilde p_h x| ≤
          (1 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℝ) + (1 : ℝ) * (1 / 4 : ℝ) ^ (1 : ℝ) +
            ((1 : ℝ) * (5 / 4)) * ((1 / 2 : ℝ) * (C.card : ℝ) / Real.sqrt (16 : ℝ))) ∧
      (∀ x : ℝ,
        |exactVar (volume.restrict (Set.Icc (0 : ℝ) 1)) ρ p x -
            sfvClusterVar C αTilde p_h x| ≤
          (2 * ((2 : ℝ) + 5 / 4) * 1) * (1 / 2 : ℝ) ^ (1 : ℝ) +
            (2 * ((2 : ℝ) + 5 / 4) * 1) * (1 / 4 : ℝ) ^ (1 : ℝ) +
            (1 * ((5 / 4 : ℝ) ^ 2 + ((2 : ℝ) + 5 / 4) * (5 / 4))) *
              ((1 / 2 : ℝ) * (C.card : ℝ) / Real.sqrt (16 : ℝ))) := by
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let C0 : Finset Bool := {true, false}
  let ω0 : Bool → Set ℝ := fun b ↦ if b then Set.Icc (0 : ℝ) (1 / 2) else Set.Ioc (1 / 2 : ℝ) 1
  let ρ0 : ℝ → ℝ := fun _ ↦ 1
  let αT : Bool → ℝ := fun b ↦ if b then 3 / 8 else 5 / 8
  let p0 : ℝ → ℝ → ℝ := fun x y ↦ unitClamp x + unitClamp y
  let ph0 : ℝ → Bool → ℝ := fun _ b ↦ if b then 3 / 4 else 5 / 4
  have hC0 : C0.Nonempty := Finset.insert_nonempty _ _
  have hρ_int : Integrable ρ0 μ0 := integrable_const (1 : ℝ)
  have hρ_one : ∫ y, ρ0 y ∂μ0 = 1 := by simp [μ0, ρ0]
  have hInt_p : ∀ x, Integrable (fun y ↦ p0 x y * ρ0 y) μ0 := fun x ↦ by
    refine Integrable.of_bound
      (((measurable_const.add measurable_unitClamp).mul measurable_const).aestronglyMeasurable) 2
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [p0, ρ0, mul_one]
    exact (abs_add_le _ _).trans (by linarith [abs_unitClamp_le_one x, abs_unitClamp_le_one y])
  have hInt_p2 : ∀ x, Integrable (fun y ↦ (p0 x y) ^ 2 * ρ0 y) μ0 := fun x ↦ by
    refine Integrable.of_bound
      ((((measurable_const.add measurable_unitClamp).pow_const 2).mul
        measurable_const).aestronglyMeasurable) 4
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [p0, ρ0, mul_one, abs_pow]
    have hle : |unitClamp x + unitClamp y| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [abs_unitClamp_le_one x, abs_unitClamp_le_one y])
    nlinarith [abs_nonneg (unitClamp x + unitClamp y)]
  have hp_bdd : ∀ x, ∀ k ∈ C0, ∀ y ∈ ω0 k, |p0 x y| ≤ 2 := fun x _ _ y _ ↦
    (abs_add_le _ _).trans (by linarith [abs_unitClamp_le_one x, abs_unitClamp_le_one y])
  have hph_bdd : ∀ x, ∀ k ∈ C0, |ph0 x k| ≤ 5 / 4 := fun _ k _ ↦ by
    cases k <;> norm_num [ph0]
  have hαT_nonneg : ∀ k ∈ C0, 0 ≤ αT k := fun k _ ↦ by cases k <;> norm_num [αT]
  have hαT_sum : ∑ k ∈ C0, αT k = 1 := by
    rw [Finset.sum_pair (by decide : true ≠ false)]; norm_num [αT]
  have herr : ∀ x, ∀ k ∈ C0, ∀ y ∈ ω0 k,
      |p0 x y - ph0 x k| ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℝ) + (1 : ℝ) * (1 / 4 : ℝ) ^ (1 : ℝ) := by
    intro x k _ y hy
    have hx := abs_unitClamp_sub_half_le x
    cases k
    · have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
      have hvy : unitClamp y = y := unitClamp_of_mem hyIcc
      have hrew : p0 x y - ph0 x false = (unitClamp x - 1 / 2) + (y - 3 / 4) := by
        simp only [p0, ph0, hvy, Bool.false_eq_true, ↓reduceIte]; ring
      have hyb : |y - 3 / 4| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      rw [hrew, Real.rpow_one, Real.rpow_one]
      exact (abs_add_le _ _).trans (by linarith)
    · have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
      have hvy : unitClamp y = y := unitClamp_of_mem hyIcc
      have hrew : p0 x y - ph0 x true = (unitClamp x - 1 / 2) + (y - 1 / 4) := by
        simp only [p0, ph0, hvy, ↓reduceIte]; ring
      have hyb : |y - 1 / 4| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      rw [hrew, Real.rpow_one, Real.rpow_one]
      exact (abs_add_le _ _).trans (by linarith)
  have hα_err : ∀ k ∈ C0,
      |exactClusterWeight μ0 ρ0 ω0 k - αT k| ≤ 1 * ((1 / 2 : ℝ) / Real.sqrt (16 : ℝ)) := by
    intro k _
    have hsqrt : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [twoClusterWeight k, hsqrt]
    cases k <;> norm_num [αT]
  have hthm := sfvCluster_linfty_error_estimates (σ_k := fun _ ↦ (1 / 2 : ℝ)) (N := 16)
    (M_p := 2) (M_h := 5 / 4)
    twoClusterPartition hC0 (fun _ ↦ by norm_num) hρ_int hρ_one hInt_p hInt_p2
    (by norm_num) hp_bdd (by norm_num) hph_bdd hαT_nonneg hαT_sum herr
    (by norm_num) (fun _ _ ↦ by norm_num) hα_err
  have hsup : C0.sup' hC0 (fun _ ↦ (1 / 2 : ℝ)) = 1 / 2 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
    · exact Finset.le_sup' (fun _ ↦ (1 / 2 : ℝ)) (Finset.mem_insert_self true _)
  rw [hsup] at hthm
  exact ⟨C0, ω0, ρ0, αT, p0, ph0, hC0, twoClusterPartition, exactVar_unitClamp_add_pos,
    hthm.1, hthm.2⟩

end LInftyNonVacuityWitness

end Papers.arxiv_2510_12109
