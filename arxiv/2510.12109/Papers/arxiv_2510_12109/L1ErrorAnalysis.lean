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

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2510_12109.ErrorAnalysis

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $L_1$-Norm Error Analysis of SFV-Cluster (Section 4.2, Theorem 4.2)

Formalization of Section 4.2 (`\subsection{Estimates in $L_1$-norm}`, `manuscript.tex:476-584`) of
Zhao Zhang, Mengyao Xia, and Na Ou, *"Stochastic Finite Volume Approximation with Clustering in the
Parameter Space for the Forward Uncertainty Quantification of Differential Equations with Random
Parameters"* (`arXiv:2510.12109`):

1. **Expectation error decomposition and term estimates (`manuscript.tex:495-538`)**:
   - Three-term $L^1(D)$ triangle decomposition (`l1_exactMean_sub_sfvClusterMean_decomp`).
   - Parameter-space discretization bound (`l1_exactMean_sub_paramDiscretized_le`).
   - Physical-space discretization bound proved via Fubini's theorem
     (`l1_paramDiscretized_sub_semiDiscrete_le`).
   - Empirical cluster weight error bound (`l1_semiDiscrete_sub_sfvClusterMean_le`).
2. **Variance error decomposition and term estimates (`manuscript.tex:539-584`)**:
   - Three-term $L^1(D)$ variance decomposition (`l1_exactVar_sub_sfvClusterVar_decomp`).
   - Second-moment discretization bound proved via Fubini's theorem
     (`l1_exactSecondMoment_sub_semiDiscrete_le`).
   - Empirical cluster second-moment error bound
     (`l1_semiDiscreteSecondMoment_sub_sfvCluster_le`).
   - Squared-expectation $L^1(D)$ bound (`l1_sq_exactMean_sub_sq_sfvClusterMean_le`).
3. **Theorem 4.2 (`manuscript.tex:485-494`) and non-vacuity witness**:
   - `sfvCluster_l1_error_estimates`: end-to-end $L^1(D)$ expectation and variance error bounds
     from the paper's $L^1$ discretization and Monte Carlo cluster-weight assumptions.
   - `exists_sfvCluster_l1_error_witness`: intended-domain non-vacuity witness on
     $D = \Omega = [0, 1]$ with strictly positive exact variance $\mathbb{V}[p](x) = 1 / 12 > 0$.

## Main declarations

- `Papers.arxiv_2510_12109.l1_exactMean_sub_sfvClusterMean_decomp`,
  `Papers.arxiv_2510_12109.l1_exactMean_sub_paramDiscretized_le`,
  `Papers.arxiv_2510_12109.l1_paramDiscretized_sub_semiDiscrete_le`,
  `Papers.arxiv_2510_12109.l1_semiDiscrete_sub_sfvClusterMean_le`:
  Section 4.2 expectation $L^1(D)$ estimates (`manuscript.tex:497-538`).
- `Papers.arxiv_2510_12109.l1_exactVar_sub_sfvClusterVar_decomp`,
  `Papers.arxiv_2510_12109.l1_exactSecondMoment_sub_semiDiscrete_le`,
  `Papers.arxiv_2510_12109.l1_semiDiscreteSecondMoment_sub_sfvCluster_le`,
  `Papers.arxiv_2510_12109.l1_sq_exactMean_sub_sq_sfvClusterMean_le`:
  Section 4.2 variance $L^1(D)$ estimates (`manuscript.tex:540-584`).
- `Papers.arxiv_2510_12109.sfvCluster_l1_error_estimates`,
  `Papers.arxiv_2510_12109.exists_sfvCluster_l1_error_witness`:
  Section 4.2 Theorem 4.2 (`manuscript.tex:485-494`) and non-vacuity witness.

## Source correspondence

- `manuscript.tex:476-584`: `l1_exactMean_sub_sfvClusterMean_decomp`,
  `l1_exactMean_sub_paramDiscretized_le`, `l1_paramDiscretized_sub_semiDiscrete_le`,
  `l1_semiDiscrete_sub_sfvClusterMean_le`, `l1_exactVar_sub_sfvClusterVar_decomp`,
  `l1_exactSecondMoment_sub_semiDiscrete_le`, `l1_semiDiscreteSecondMoment_sub_sfvCluster_le`,
  `l1_sq_exactMean_sub_sq_sfvClusterMean_le`, `sfvCluster_l1_error_estimates`,
  `exists_sfvCluster_l1_error_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_12109

open MeasureTheory Filter

/-! ## Section 4.2: Estimates in the $L_1$-Norm (Theorem 4.2) -/

section L1ErrorAnalysis

variable {D Ω κ : Type*} [MeasurableSpace D] [MeasurableSpace Ω]

/-- Three-term triangle decomposition of the $L^1(D)$ expectation error
(`manuscript.tex:497-501`):
$\|\mathbb{E}[p] - E_h[p_h^{xy}]\|_{L^1(D)}
  \le \|\mathbb{E}[p] - \mathbb{E}[p_h^y]\|_{L^1(D)}
    + \|\mathbb{E}[p_h^y] - \mathbb{E}[p_h^{xy}]\|_{L^1(D)}
    + \|\mathbb{E}[p_h^{xy}] - E_h[p_h^{xy}]\|_{L^1(D)}$. -/
theorem l1_exactMean_sub_sfvClusterMean_decomp (μD : Measure D) {f g h k : D → ℝ}
    (h1 : Integrable (fun x ↦ |f x - g x|) μD)
    (h2 : Integrable (fun x ↦ |g x - h x|) μD)
    (h3 : Integrable (fun x ↦ |h x - k x|) μD) :
    ∫ x, |f x - k x| ∂μD ≤
      (∫ x, |f x - g x| ∂μD) + (∫ x, |g x - h x| ∂μD) + (∫ x, |h x - k x| ∂μD) := by
  have hpt : ∀ x, |f x - k x| ≤ |f x - g x| + |g x - h x| + |h x - k x| := fun x ↦ by
    have ha := abs_sub_le (f x) (g x) (h x)
    have hb := abs_sub_le (f x) (h x) (k x)
    linarith
  have h12 : Integrable (fun x ↦ |f x - g x| + |g x - h x|) μD := h1.add h2
  have h123 : Integrable (fun x ↦ |f x - g x| + |g x - h x| + |h x - k x|) μD := h12.add h3
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    h123 (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_add h12 h3, integral_add h1 h2]

/-- **First integral estimate in Theorem 4.2** (`manuscript.tex:504-512`):
if $\rho(y) \le \rho_{\max}$ on $\Omega$ and $\|p(x, \cdot) - p_h^y(x, \cdot)\|_{L^1(\Omega)}
\le C_2 \Delta y^r$ for all $x \in D$, then
$\|\mathbb{E}[p] - \mathbb{E}[p_h^y]\|_{L^1(D)}
  \le \rho_{\max} |D| C_2 \Delta y^r$. -/
theorem l1_exactMean_sub_paramDiscretized_le (μD : Measure D) [IsFiniteMeasure μD]
    (μΩ : Measure Ω) {ρ : Ω → ℝ} {p p_hy : D → Ω → ℝ} {ρ_max C₂ dy r : ℝ}
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_bdd : ∀ y, ρ y ≤ ρ_max) (hρ_max : 0 ≤ ρ_max)
    (hInt_p : ∀ x, Integrable (fun y ↦ p x y * ρ y) μΩ)
    (hInt_phy : ∀ x, Integrable (fun y ↦ p_hy x y * ρ y) μΩ)
    (hInt_diff : ∀ x, Integrable (fun y ↦ |p x y - p_hy x y|) μΩ)
    (herr_y : ∀ x, ∫ y, |p x y - p_hy x y| ∂μΩ ≤ C₂ * dy ^ r) :
    ∫ x, |exactMean μΩ ρ p x - exactMean μΩ ρ p_hy x| ∂μD ≤
      ρ_max * μD.real Set.univ * (C₂ * dy ^ r) := by
  have hpt : ∀ x,
      |exactMean μΩ ρ p x - exactMean μΩ ρ p_hy x| ≤ ρ_max * (C₂ * dy ^ r) := by
    intro x
    rw [exactMean_apply, exactMean_apply, ← integral_sub (hInt_p x) (hInt_phy x)]
    have hsub : (fun y ↦ p x y * ρ y - p_hy x y * ρ y) =
        fun y ↦ (p x y - p_hy x y) * ρ y := by ext y; ring
    have hInt_sub : Integrable (fun y ↦ (p x y - p_hy x y) * ρ y) μΩ := by
      rw [← hsub]
      exact (hInt_p x).sub (hInt_phy x)
    rw [hsub, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ y, ‖(p x y - p_hy x y) * ρ y‖ ≤ ρ_max * |p x y - p_hy x y| := by
      intro y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y), mul_comm]
      exact mul_le_mul_of_nonneg_right (hρ_bdd y) (abs_nonneg _)
    refine (integral_mono hInt_sub.norm ((hInt_diff x).const_mul ρ_max) hle).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (herr_y x) hρ_max
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (integrable_const _) (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_const, smul_eq_mul]
  ring

/-- **Second integral estimate in Theorem 4.2** (`manuscript.tex:514-521`):
using Fubini's theorem (`MeasureTheory.integral_integral_swap`), if
$\|p_h^y(\cdot, y) - p_h^{xy}(\cdot, y)\|_{L^1(D)} \le C_1 \Delta x^q$ for all $y \in \Omega$
and $\int_\Omega \rho(y) \, d\mu_\Omega(y) = 1$, then
$\|\mathbb{E}[p_h^y] - \mathbb{E}[p_h^{xy}]\|_{L^1(D)} \le C_1 \Delta x^q$. -/
theorem l1_paramDiscretized_sub_semiDiscrete_le (μD : Measure D) (μΩ : Measure Ω)
    [SFinite μD] [SFinite μΩ] {ρ : Ω → ℝ} {p_hy p_hxy : D → Ω → ℝ} {C₁ dx q : ℝ}
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_int : Integrable ρ μΩ) (hρ_one : ∫ y, ρ y ∂μΩ = 1)
    (hInt_phy : ∀ x, Integrable (fun y ↦ p_hy x y * ρ y) μΩ)
    (hInt_phxy : ∀ x, Integrable (fun y ↦ p_hxy x y * ρ y) μΩ)
    (hInt_prod : Integrable (Function.uncurry fun x y ↦ |p_hy x y - p_hxy x y| * ρ y)
      (μD.prod μΩ))
    (herr_x : ∀ y, ∫ x, |p_hy x y - p_hxy x y| ∂μD ≤ C₁ * dx ^ q) :
    ∫ x, |exactMean μΩ ρ p_hy x - exactMean μΩ ρ p_hxy x| ∂μD ≤ C₁ * dx ^ q := by
  have hpt : ∀ x,
      |exactMean μΩ ρ p_hy x - exactMean μΩ ρ p_hxy x| ≤
        ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ := by
    intro x
    rw [exactMean_apply, exactMean_apply, ← integral_sub (hInt_phy x) (hInt_phxy x)]
    have hsub : (fun y ↦ p_hy x y * ρ y - p_hxy x y * ρ y) =
        fun y ↦ (p_hy x y - p_hxy x y) * ρ y := by ext y; ring
    rw [hsub, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
  have h1 :
      ∫ x, |exactMean μΩ ρ p_hy x - exactMean μΩ ρ p_hxy x| ∂μD ≤
        ∫ x, ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ ∂μD :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hInt_prod.integral_prod_left (Eventually.of_forall hpt)
  refine h1.trans ?_
  rw [integral_integral_swap hInt_prod]
  have hright : Integrable (fun y ↦ ∫ x, |p_hy x y - p_hxy x y| * ρ y ∂μD) μΩ :=
    hInt_prod.integral_prod_right
  have hle : ∀ y, (∫ x, |p_hy x y - p_hxy x y| * ρ y ∂μD) ≤ (C₁ * dx ^ q) * ρ y := by
    intro y
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (herr_x y) (hρ_nonneg y)
  refine (integral_mono hright (hρ_int.const_mul _) hle).trans_eq ?_
  rw [integral_const_mul, hρ_one, mul_one]

/-- **Third integral estimate in Theorem 4.2** (`manuscript.tex:523-533`):
if $|\alpha_k - \tilde{\alpha}_k| \le c_{\mathrm{MC}} \frac{\sigma}{\sqrt{N}}$ for all $k \in C$,
then pointwise $|\mathbb{E}[p_h^{xy}](x) - E_h[p_h^{xy}](x)|
  \le c_{\mathrm{MC}} \frac{\sigma}{\sqrt{N}} \sum_{k \in C} |p_k^{xy}(x)|$, and integrating over
$D$ yields
$\|\mathbb{E}[p_h^{xy}] - E_h[p_h^{xy}]\|_{L^1(D)}
  \le c_{\mathrm{MC}} \frac{\sigma}{\sqrt{N}} \int_D \sum_{k \in C} |p_k^{xy}(x)| \, d\mu_D(x)$.
-/
theorem l1_semiDiscrete_sub_sfvClusterMean_le (μD : Measure D) (C : Finset κ)
    {α αTilde : κ → ℝ} {p_h : D → κ → ℝ} {c_mc σ : ℝ} {N : ℕ}
    (hα_err : ∀ k ∈ C, |α k - αTilde k| ≤ c_mc * (σ / Real.sqrt (N : ℝ)))
    (hInt_sum : Integrable (fun x ↦ ∑ k ∈ C, |p_h x k|) μD) :
    (∀ x, |semiDiscreteMean C α p_h x - sfvClusterMean C αTilde p_h x| ≤
      (c_mc * (σ / Real.sqrt (N : ℝ))) * ∑ k ∈ C, |p_h x k|) ∧
    ∫ x, |semiDiscreteMean C α p_h x - sfvClusterMean C αTilde p_h x| ∂μD ≤
      (c_mc * ∫ x, (∑ k ∈ C, |p_h x k|) ∂μD) * (σ / Real.sqrt (N : ℝ)) := by
  have hpt : ∀ x, |semiDiscreteMean C α p_h x - sfvClusterMean C αTilde p_h x| ≤
      (c_mc * (σ / Real.sqrt (N : ℝ))) * ∑ k ∈ C, |p_h x k| := by
    intro x
    rw [semiDiscreteMean_apply, sfvClusterMean_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hα_err k hk) (abs_nonneg _)
  refine ⟨hpt, ?_⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (hInt_sum.const_mul _) (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- Three-term $L^1(D)$ variance error decomposition (`manuscript.tex:540-546`):
$\|\mathbb{V}[p] - V_h[p_h^{xy}]\|_{L^1(D)}
  \le \|\mathbb{E}[p^2] - \mathbb{E}[(p_h^{xy})^2]\|_{L^1(D)}
    + \|\mathbb{E}[(p_h^{xy})^2] - E_h[(p_h^{xy})^2]\|_{L^1(D)}
    + \|(\mathbb{E}[p])^2 - (E_h[p_h^{xy}])^2\|_{L^1(D)}$. -/
theorem l1_exactVar_sub_sfvClusterVar_decomp (μD : Measure D) (μΩ : Measure Ω)
    (C : Finset κ) (ρ : Ω → ℝ) (α αTilde : κ → ℝ) (p : D → Ω → ℝ) (p_h : D → κ → ℝ)
    (h1 : Integrable (fun x ↦
      |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
        semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x|) μD)
    (h2 : Integrable (fun x ↦
      |semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x -
        sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x|) μD)
    (h3 : Integrable (fun x ↦
      |(exactMean μΩ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2|) μD) :
    ∫ x, |exactVar μΩ ρ p x - sfvClusterVar C αTilde p_h x| ∂μD ≤
      (∫ x, |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
          semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x| ∂μD) +
        (∫ x, |semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x -
          sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x| ∂μD) +
        (∫ x, |(exactMean μΩ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2| ∂μD) := by
  have hpt : ∀ x,
      |exactVar μΩ ρ p x - sfvClusterVar C αTilde p_h x| ≤
        |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
            semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x| +
          |semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x -
            sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x| +
          |(exactMean μΩ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2| := by
    intro x
    have hvar := abs_exactVar_sub_sfvClusterVar_le μΩ C ρ αTilde p p_h x
    have h2nd := abs_sub_le
      (exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x)
      (semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x)
      (sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x)
    linarith
  have h12 : Integrable (fun x ↦
      |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
          semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x| +
        |semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x -
          sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x|) μD := h1.add h2
  have h123 : Integrable (fun x ↦
      |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
          semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x| +
        |semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x -
          sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x| +
        |(exactMean μΩ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2|) μD := h12.add h3
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    h123 (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_add h12 h3, integral_add h1 h2]

omit [MeasurableSpace D] in
/-- Pointwise second-moment error bound in the $L^1(D)$ variance analysis
(`manuscript.tex:550-555`). -/
private lemma abs_exactSecondMoment_sub_pointwise_le (μΩ : Measure Ω) {ρ : Ω → ℝ}
    {p p_hy p_hxy : D → Ω → ℝ} {C_sum ρ_max C₂ dy r : ℝ} (x : D)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_bdd : ∀ y, ρ y ≤ ρ_max) (hρ_max : 0 ≤ ρ_max)
    (hInt_p : Integrable (fun y ↦ p x y * ρ y) μΩ)
    (hInt_p2 : Integrable (fun y ↦ (p x y) ^ 2 * ρ y) μΩ)
    (hInt_phy : Integrable (fun y ↦ p_hy x y * ρ y) μΩ)
    (hInt_phxy : Integrable (fun y ↦ p_hxy x y * ρ y) μΩ)
    (hInt_phxy2 : Integrable (fun y ↦ (p_hxy x y) ^ 2 * ρ y) μΩ)
    (hInt_diff_y : Integrable (fun y ↦ |p x y - p_hy x y|) μΩ)
    (hC_sum : 0 ≤ C_sum) (hsum_bdd : ∀ y, |p x y + p_hxy x y| ≤ C_sum)
    (herr_y : ∫ y, |p x y - p_hy x y| ∂μΩ ≤ C₂ * dy ^ r) :
    |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
        exactMean μΩ ρ (fun x' y ↦ (p_hxy x' y) ^ 2) x| ≤
      C_sum * (ρ_max * (C₂ * dy ^ r)) +
        C_sum * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ := by
  rw [exactMean_apply, exactMean_apply, ← integral_sub hInt_p2 hInt_phxy2]
  have hsub2 : (fun y ↦ (p x y) ^ 2 * ρ y - (p_hxy x y) ^ 2 * ρ y) =
      fun y ↦ ((p x y) ^ 2 - (p_hxy x y) ^ 2) * ρ y := by ext y; ring
  have hInt_sub2 : Integrable (fun y ↦ ((p x y) ^ 2 - (p_hxy x y) ^ 2) * ρ y) μΩ := by
    rw [← hsub2]
    exact hInt_p2.sub hInt_phxy2
  have hInt_hy_hxy : Integrable (fun y ↦ |p_hy x y - p_hxy x y| * ρ y) μΩ := by
    have hdiff : Integrable (fun y ↦ (p_hy x y - p_hxy x y) * ρ y) μΩ := by
      have hrew : (fun y ↦ (p_hy x y - p_hxy x y) * ρ y) =
          fun y ↦ p_hy x y * ρ y - p_hxy x y * ρ y := by ext y; ring
      rw [hrew]
      exact hInt_phy.sub hInt_phxy
    refine hdiff.norm.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
  have hInt_p_hy_rho : Integrable (fun y ↦ |p x y - p_hy x y| * ρ y) μΩ := by
    have hdiff : Integrable (fun y ↦ (p x y - p_hy x y) * ρ y) μΩ := by
      have hrew : (fun y ↦ (p x y - p_hy x y) * ρ y) =
          fun y ↦ p x y * ρ y - p_hy x y * ρ y := by ext y; ring
      rw [hrew]
      exact hInt_p.sub hInt_phy
    refine hdiff.norm.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
  rw [hsub2, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ y,
      ‖((p x y) ^ 2 - (p_hxy x y) ^ 2) * ρ y‖ ≤
        C_sum * (|p x y - p_hy x y| * ρ y) + C_sum * (|p_hy x y - p_hxy x y| * ρ y) := by
    intro y
    have hfac : (p x y) ^ 2 - (p_hxy x y) ^ 2 = (p x y - p_hxy x y) * (p x y + p_hxy x y) := by
      ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y), hfac, abs_mul]
    have h1 : |p x y - p_hxy x y| * |p x y + p_hxy x y| ≤
        C_sum * (|p x y - p_hy x y| + |p_hy x y - p_hxy x y|) := by
      calc |p x y - p_hxy x y| * |p x y + p_hxy x y|
          ≤ |p x y - p_hxy x y| * C_sum :=
            mul_le_mul_of_nonneg_left (hsum_bdd y) (abs_nonneg _)
        _ = C_sum * |p x y - p_hxy x y| := mul_comm _ _
        _ ≤ C_sum * (|p x y - p_hy x y| + |p_hy x y - p_hxy x y|) :=
            mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hC_sum
    calc |p x y - p_hxy x y| * |p x y + p_hxy x y| * ρ y
        ≤ C_sum * (|p x y - p_hy x y| + |p_hy x y - p_hxy x y|) * ρ y :=
          mul_le_mul_of_nonneg_right h1 (hρ_nonneg y)
      _ = C_sum * (|p x y - p_hy x y| * ρ y) + C_sum * (|p_hy x y - p_hxy x y| * ρ y) := by ring
  have hInt_sum : Integrable
      (fun y ↦ C_sum * (|p x y - p_hy x y| * ρ y) + C_sum * (|p_hy x y - p_hxy x y| * ρ y)) μΩ :=
    (hInt_p_hy_rho.const_mul C_sum).add (hInt_hy_hxy.const_mul C_sum)
  refine (integral_mono hInt_sub2.norm hInt_sum hle).trans ?_
  rw [integral_add (hInt_p_hy_rho.const_mul C_sum) (hInt_hy_hxy.const_mul C_sum),
    integral_const_mul, integral_const_mul]
  have h_y : ∫ y, |p x y - p_hy x y| * ρ y ∂μΩ ≤ ρ_max * (C₂ * dy ^ r) := by
    have hle_y : ∀ y, |p x y - p_hy x y| * ρ y ≤ ρ_max * |p x y - p_hy x y| := fun y ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hρ_bdd y) (abs_nonneg _)
    refine (integral_mono hInt_p_hy_rho (hInt_diff_y.const_mul ρ_max) hle_y).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left herr_y hρ_max
  have h_y_mul := mul_le_mul_of_nonneg_left h_y hC_sum
  linarith

/-- **First variance term estimate in Theorem 4.2** (`manuscript.tex:549-558`):
proved directly from $|p + p_h^{xy}| \le C_{\mathrm{sum}}$, the $L^1(\Omega)$ bound on
$p - p_h^y$, the $L^1(D)$ bound on $p_h^y - p_h^{xy}$, and Fubini's theorem:
$\|\mathbb{E}[p^2] - \mathbb{E}[(p_h^{xy})^2]\|_{L^1(D)}
  \le C_{\mathrm{sum}} \rho_{\max} |D| C_2 \Delta y^r + C_{\mathrm{sum}} C_1 \Delta x^q$. -/
theorem l1_exactSecondMoment_sub_semiDiscrete_le (μD : Measure D) [IsFiniteMeasure μD]
    (μΩ : Measure Ω) [SFinite μΩ] {ρ : Ω → ℝ} {p p_hy p_hxy : D → Ω → ℝ}
    {C_sum ρ_max C₁ C₂ dx dy q r : ℝ}
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_bdd : ∀ y, ρ y ≤ ρ_max) (hρ_max : 0 ≤ ρ_max)
    (hρ_int : Integrable ρ μΩ) (hρ_one : ∫ y, ρ y ∂μΩ = 1)
    (hInt_p : ∀ x, Integrable (fun y ↦ p x y * ρ y) μΩ)
    (hInt_p2 : ∀ x, Integrable (fun y ↦ (p x y) ^ 2 * ρ y) μΩ)
    (hInt_phy : ∀ x, Integrable (fun y ↦ p_hy x y * ρ y) μΩ)
    (hInt_phxy : ∀ x, Integrable (fun y ↦ p_hxy x y * ρ y) μΩ)
    (hInt_phxy2 : ∀ x, Integrable (fun y ↦ (p_hxy x y) ^ 2 * ρ y) μΩ)
    (hInt_diff_y : ∀ x, Integrable (fun y ↦ |p x y - p_hy x y|) μΩ)
    (hInt_prod : Integrable (Function.uncurry fun x y ↦ |p_hy x y - p_hxy x y| * ρ y)
      (μD.prod μΩ))
    (hC_sum : 0 ≤ C_sum) (hsum_bdd : ∀ x y, |p x y + p_hxy x y| ≤ C_sum)
    (herr_x : ∀ y, ∫ x, |p_hy x y - p_hxy x y| ∂μD ≤ C₁ * dx ^ q)
    (herr_y : ∀ x, ∫ y, |p x y - p_hy x y| ∂μΩ ≤ C₂ * dy ^ r) :
    ∫ x, |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
        exactMean μΩ ρ (fun x' y ↦ (p_hxy x' y) ^ 2) x| ∂μD ≤
      C_sum * (ρ_max * μD.real Set.univ * (C₂ * dy ^ r)) + C_sum * (C₁ * dx ^ q) := by
  have hpt : ∀ x,
      |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
          exactMean μΩ ρ (fun x' y ↦ (p_hxy x' y) ^ 2) x| ≤
        C_sum * (ρ_max * (C₂ * dy ^ r)) +
          C_sum * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ := fun x ↦
    abs_exactSecondMoment_sub_pointwise_le μΩ x hρ_nonneg hρ_bdd hρ_max
      (hInt_p x) (hInt_p2 x) (hInt_phy x) (hInt_phxy x) (hInt_phxy2 x) (hInt_diff_y x)
      hC_sum (hsum_bdd x) (herr_y x)
  have hInt_inner : Integrable (fun x ↦ ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) μD :=
    hInt_prod.integral_prod_left
  have hInt_rhs : Integrable (fun x ↦
      C_sum * (ρ_max * (C₂ * dy ^ r)) +
        C_sum * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) μD :=
    (integrable_const _).add (hInt_inner.const_mul C_sum)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hInt_rhs (Eventually.of_forall hpt)).trans ?_
  rw [integral_add (integrable_const _) (hInt_inner.const_mul C_sum),
    integral_const, smul_eq_mul, integral_const_mul, integral_integral_swap hInt_prod]
  have h_x : ∫ y, ∫ x, |p_hy x y - p_hxy x y| * ρ y ∂μD ∂μΩ ≤ C₁ * dx ^ q := by
    have hle_x : ∀ y, (∫ x, |p_hy x y - p_hxy x y| * ρ y ∂μD) ≤ (C₁ * dx ^ q) * ρ y := by
      intro y
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (herr_x y) (hρ_nonneg y)
    refine (integral_mono hInt_prod.integral_prod_right (hρ_int.const_mul _) hle_x).trans_eq ?_
    rw [integral_const_mul, hρ_one, mul_one]
  have h_x_mul := mul_le_mul_of_nonneg_left h_x hC_sum
  have hconst_eq : μD.real Set.univ * (C_sum * (ρ_max * (C₂ * dy ^ r))) =
      C_sum * (ρ_max * μD.real Set.univ * (C₂ * dy ^ r)) := by ring
  linarith

/-- **Second variance term estimate in Theorem 4.2** (`manuscript.tex:560-571`):
if $|\alpha_k - \tilde{\alpha}_k| \le c_{\mathrm{MC}} \frac{\sigma}{\sqrt{N}}$ for all $k \in C$,
then
$\|\mathbb{E}[(p_h^{xy})^2] - E_h[(p_h^{xy})^2]\|_{L^1(D)}
  \le c_{\mathrm{MC}} \frac{\sigma}{\sqrt{N}} \int_D \sum_{k \in C} (p_k^{xy}(x))^2 \, d\mu_D(x)$.
-/
theorem l1_semiDiscreteSecondMoment_sub_sfvCluster_le (μD : Measure D) (C : Finset κ)
    {α αTilde : κ → ℝ} {p_h : D → κ → ℝ} {c_mc σ : ℝ} {N : ℕ}
    (hα_err : ∀ k ∈ C, |α k - αTilde k| ≤ c_mc * (σ / Real.sqrt (N : ℝ)))
    (hInt_sq : Integrable (fun x ↦ ∑ k ∈ C, (p_h x k) ^ 2) μD) :
    (∀ x,
      |semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x -
          sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x| ≤
        (c_mc * (σ / Real.sqrt (N : ℝ))) * ∑ k ∈ C, (p_h x k) ^ 2) ∧
    ∫ x, |semiDiscreteMean C α (fun x' k ↦ (p_h x' k) ^ 2) x -
        sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x| ∂μD ≤
      (c_mc * ∫ x, (∑ k ∈ C, (p_h x k) ^ 2) ∂μD) * (σ / Real.sqrt (N : ℝ)) := by
  have h := l1_semiDiscrete_sub_sfvClusterMean_le μD C (p_h := fun x' k ↦ (p_h x' k) ^ 2) hα_err
    (by simpa only [abs_sq] using hInt_sq)
  simpa only [abs_sq] using h

/-- **Third variance term estimate in Theorem 4.2** (`manuscript.tex:573-579`):
if $|\mathbb{E}[p](x) + E_h[p_h^{xy}](x)| \le C_{\mathrm{mean}}$ on $D$, then
$\|(\mathbb{E}[p])^2 - (E_h[p_h^{xy}])^2\|_{L^1(D)}
  \le C_{\mathrm{mean}} \|\mathbb{E}[p] - E_h[p_h^{xy}]\|_{L^1(D)}$. -/
theorem l1_sq_exactMean_sub_sq_sfvClusterMean_le (μD : Measure D) (μΩ : Measure Ω)
    (C : Finset κ) (ρ : Ω → ℝ) (αTilde : κ → ℝ) (p : D → Ω → ℝ) (p_h : D → κ → ℝ)
    {C_mean : ℝ}
    (hmean_sum : ∀ x, |exactMean μΩ ρ p x + sfvClusterMean C αTilde p_h x| ≤ C_mean)
    (hInt_mean_err : Integrable (fun x ↦ |exactMean μΩ ρ p x - sfvClusterMean C αTilde p_h x|) μD) :
    ∫ x, |(exactMean μΩ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2| ∂μD ≤
      C_mean * ∫ x, |exactMean μΩ ρ p x - sfvClusterMean C αTilde p_h x| ∂μD := by
  have hpt : ∀ x,
      |(exactMean μΩ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2| ≤
        C_mean * |exactMean μΩ ρ p x - sfvClusterMean C αTilde p_h x| := fun x ↦
    abs_sq_exactMean_sub_sq_sfvClusterMean_le (hmean_sum x)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (hInt_mean_err.const_mul _) (Eventually.of_forall hpt)).trans_eq ?_
  exact integral_const_mul _ _

/-- **Theorem 4.2 (`manuscript.tex:485-494`) — SFV-Cluster $L_1$-norm error estimates for
expectation and variance**:
from the paper's physical-discretization bound
$\|p_h^y(\cdot, y) - p_h^{xy}(\cdot, y)\|_{L^1(D)} \le C_1 \Delta x^q$ (`manuscript.tex:480`),
parameter-discretization bound $\|p(x, \cdot) - p_h^y(x, \cdot)\|_{L^1(\Omega)} \le C_2 \Delta y^r$
(`manuscript.tex:481`), and Monte Carlo cluster-weight bound
$|\alpha_k - \tilde{\alpha}_k| \le c_{\mathrm{MC}} \frac{\sigma_k}{\sqrt{N}}$
(`manuscript.tex:379`), with $\sigma = \max_{k \in C} \sigma_k$, both the expectation and variance
$L^1(D)$ errors satisfy
$\|\mathbb{E}[p] - E_h[p_h^{xy}]\|_{L^1(D)}
  \le C_1 \Delta x^q + C \Delta y^r + C_3 \frac{\sigma}{\sqrt{N}}$ and
$\|\mathbb{V}[p] - V_h[p_h^{xy}]\|_{L^1(D)}
  \le C_1' \Delta x^q + C' \Delta y^r + C_3' \frac{\sigma}{\sqrt{N}}$. -/
theorem sfvCluster_l1_error_estimates (μD : Measure D) [IsFiniteMeasure μD]
    (μΩ : Measure Ω) [SFinite μΩ]
    {C : Finset κ} {ω : κ → Set Ω} {ρ : Ω → ℝ} {αTilde σ_k : κ → ℝ}
    {p p_hy : D → Ω → ℝ} {p_h : D → κ → ℝ}
    {C₁ C₂ dx dy q r ρ_max c_mc M_p M_h : ℝ} {N : ℕ}
    (hpart : IsParameterPartition μΩ C ω) (hC : C.Nonempty)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_bdd : ∀ y, ρ y ≤ ρ_max) (hρ_max : 0 ≤ ρ_max)
    (hρ_int : Integrable ρ μΩ) (hρ_one : ∫ y, ρ y ∂μΩ = 1)
    (hInt_p : ∀ x, Integrable (fun y ↦ p x y * ρ y) μΩ)
    (hInt_p2 : ∀ x, Integrable (fun y ↦ (p x y) ^ 2 * ρ y) μΩ)
    (hInt_phy : ∀ x, Integrable (fun y ↦ p_hy x y * ρ y) μΩ)
    (hInt_diff_y : ∀ x, Integrable (fun y ↦ |p x y - p_hy x y|) μΩ)
    (hInt_prod : Integrable
      (Function.uncurry fun x y ↦ |p_hy x y - piecewiseClusterFn C ω p_h x y| * ρ y)
      (μD.prod μΩ))
    (hInt_ph_sum : Integrable (fun x ↦ ∑ k ∈ C, |p_h x k|) μD)
    (hInt_ph_sq_sum : Integrable (fun x ↦ ∑ k ∈ C, (p_h x k) ^ 2) μD)
    (hMp : 0 ≤ M_p) (hp_bdd : ∀ x y, |p x y| ≤ M_p)
    (hMh : 0 ≤ M_h) (hph_bdd : ∀ x, ∀ k ∈ C, |p_h x k| ≤ M_h)
    (hαTilde_nonneg : ∀ k ∈ C, 0 ≤ αTilde k) (hαTilde_sum : ∑ k ∈ C, αTilde k = 1)
    (herr_x : ∀ y, ∫ x, |p_hy x y - piecewiseClusterFn C ω p_h x y| ∂μD ≤ C₁ * dx ^ q)
    (herr_y : ∀ x, ∫ y, |p x y - p_hy x y| ∂μΩ ≤ C₂ * dy ^ r)
    (hc_mc : 0 ≤ c_mc)
    (hα_err : ∀ k ∈ C, |exactClusterWeight μΩ ρ ω k - αTilde k| ≤
      c_mc * (σ_k k / Real.sqrt (N : ℝ))) :
    let σ := C.sup' hC σ_k
    let C_y := ρ_max * μD.real Set.univ * C₂
    let C₃ := c_mc * ∫ x, (∑ k ∈ C, |p_h x k|) ∂μD
    let C₁' := 2 * (M_p + M_h) * C₁
    let C_y' := 2 * (M_p + M_h) * (ρ_max * μD.real Set.univ * C₂)
    let C₃' := c_mc * (∫ x, (∑ k ∈ C, (p_h x k) ^ 2) ∂μD) + (M_p + M_h) * C₃
    (∫ x, |exactMean μΩ ρ p x - sfvClusterMean C αTilde p_h x| ∂μD ≤
      C₁ * dx ^ q + C_y * dy ^ r + C₃ * (σ / Real.sqrt (N : ℝ))) ∧
    (∫ x, |exactVar μΩ ρ p x - sfvClusterVar C αTilde p_h x| ∂μD ≤
      C₁' * dx ^ q + C_y' * dy ^ r + C₃' * (σ / Real.sqrt (N : ℝ))) := by
  have hmeas := ((isParameterPartition_iff μΩ C ω).mp hpart).1
  have hdisj := ((isParameterPartition_iff μΩ C ω).mp hpart).2.1
  let σ : ℝ := C.sup' hC σ_k
  let p_hxy : D → Ω → ℝ := piecewiseClusterFn C ω p_h
  have hα_err_max : ∀ k ∈ C,
      |exactClusterWeight μΩ ρ ω k - αTilde k| ≤ c_mc * (σ / Real.sqrt (N : ℝ)) := by
    intro k hk
    refine (hα_err k hk).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc_mc
    exact div_le_div_of_nonneg_right (Finset.le_sup' σ_k hk) (Real.sqrt_nonneg _)
  have hInt_phxy : ∀ x, Integrable (fun y ↦ p_hxy x y * ρ y) μΩ :=
    fun x ↦ integrable_piecewiseClusterFn_mul hmeas hρ_int p_h x
  have hInt_phxy2 : ∀ x, Integrable (fun y ↦ (p_hxy x y) ^ 2 * ρ y) μΩ := fun x ↦ by
    have heq : (fun y ↦ (p_hxy x y) ^ 2 * ρ y) =
        fun y ↦ piecewiseClusterFn C ω (fun x' k ↦ (p_h x' k) ^ 2) x y * ρ y := by
      ext y; rw [piecewiseClusterFn_sq hdisj]
    rw [heq]
    exact integrable_piecewiseClusterFn_mul hmeas hρ_int (fun x' k ↦ (p_h x' k) ^ 2) x
  have hEq_mean : ∀ x,
      exactMean μΩ ρ p_hxy x = semiDiscreteMean C (exactClusterWeight μΩ ρ ω) p_h x :=
    fun x ↦ exactMean_piecewiseClusterFn hmeas hρ_int p_h x
  have hEq_sq : ∀ x,
      exactMean μΩ ρ (fun x' y ↦ (p_hxy x' y) ^ 2) x =
        semiDiscreteMean C (exactClusterWeight μΩ ρ ω) (fun x' k ↦ (p_h x' k) ^ 2) x :=
    fun x ↦ exactSecondMoment_piecewiseClusterFn hmeas hdisj hρ_int p_h x
  have hpt1 : ∀ x, |exactMean μΩ ρ p x - exactMean μΩ ρ p_hy x| ≤ ρ_max * (C₂ * dy ^ r) := by
    intro x
    rw [exactMean_apply, exactMean_apply, ← integral_sub (hInt_p x) (hInt_phy x)]
    have hsub : (fun y ↦ p x y * ρ y - p_hy x y * ρ y) =
        fun y ↦ (p x y - p_hy x y) * ρ y := by ext y; ring
    have hInt_sub : Integrable (fun y ↦ (p x y - p_hy x y) * ρ y) μΩ := by
      rw [← hsub]; exact (hInt_p x).sub (hInt_phy x)
    rw [hsub, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ y, ‖(p x y - p_hy x y) * ρ y‖ ≤ ρ_max * |p x y - p_hy x y| := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y), mul_comm]
      exact mul_le_mul_of_nonneg_right (hρ_bdd y) (abs_nonneg _)
    refine (integral_mono hInt_sub.norm ((hInt_diff_y x).const_mul ρ_max) hle).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (herr_y x) hρ_max
  have hpt2 : ∀ x,
      |exactMean μΩ ρ p_hy x - semiDiscreteMean C (exactClusterWeight μΩ ρ ω) p_h x| ≤
        ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ := by
    intro x
    rw [← hEq_mean x, exactMean_apply, exactMean_apply,
      ← integral_sub (hInt_phy x) (hInt_phxy x)]
    have hsub : (fun y ↦ p_hy x y * ρ y - p_hxy x y * ρ y) =
        fun y ↦ (p_hy x y - p_hxy x y) * ρ y := by ext y; ring
    rw [hsub, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
  have h3 := l1_semiDiscrete_sub_sfvClusterMean_le μD C hα_err_max hInt_ph_sum
  have hpt_mean : ∀ x,
      |exactMean μΩ ρ p x - sfvClusterMean C αTilde p_h x| ≤
        ρ_max * (C₂ * dy ^ r) + (∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) +
          (c_mc * (σ / Real.sqrt (N : ℝ))) * ∑ k ∈ C, |p_h x k| := by
    intro x
    have ha := abs_sub_le (exactMean μΩ ρ p x) (exactMean μΩ ρ p_hy x)
      (semiDiscreteMean C (exactClusterWeight μΩ ρ ω) p_h x)
    have hb := abs_sub_le (exactMean μΩ ρ p x)
      (semiDiscreteMean C (exactClusterWeight μΩ ρ ω) p_h x)
      (sfvClusterMean C αTilde p_h x)
    linarith [hpt1 x, hpt2 x, h3.1 x]
  have hFubini_x : ∫ x, ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ ∂μD ≤ C₁ * dx ^ q := by
    rw [integral_integral_swap hInt_prod]
    have hle : ∀ y, (∫ x, |p_hy x y - p_hxy x y| * ρ y ∂μD) ≤ (C₁ * dx ^ q) * ρ y := by
      intro y
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (herr_x y) (hρ_nonneg y)
    refine (integral_mono hInt_prod.integral_prod_right (hρ_int.const_mul _) hle).trans_eq ?_
    rw [integral_const_mul, hρ_one, mul_one]
  have hInt_inner : Integrable (fun x ↦ ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) μD :=
    hInt_prod.integral_prod_left
  let gMean : D → ℝ := fun x ↦
    ρ_max * (C₂ * dy ^ r) + (∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) +
      (c_mc * (σ / Real.sqrt (N : ℝ))) * ∑ k ∈ C, |p_h x k|
  have hInt_gMean12 : Integrable (fun x ↦
      ρ_max * (C₂ * dy ^ r) + ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) μD :=
    (integrable_const _).add hInt_inner
  have hInt_gMean : Integrable gMean μD :=
    hInt_gMean12.add (hInt_ph_sum.const_mul _)
  have hgMean_int :
      ∫ x, gMean x ∂μD ≤
        C₁ * dx ^ q + (ρ_max * μD.real Set.univ * C₂) * dy ^ r +
          (c_mc * ∫ x, (∑ k ∈ C, |p_h x k|) ∂μD) * (σ / Real.sqrt (N : ℝ)) := by
    have hsplit : ∫ x, gMean x ∂μD =
        μD.real Set.univ * (ρ_max * (C₂ * dy ^ r)) +
          (∫ x, ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ ∂μD) +
          (c_mc * (σ / Real.sqrt (N : ℝ))) * ∫ x, (∑ k ∈ C, |p_h x k|) ∂μD := by
      change ∫ x, ((ρ_max * (C₂ * dy ^ r) + ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) +
          (c_mc * (σ / Real.sqrt (N : ℝ))) * ∑ k ∈ C, |p_h x k|) ∂μD = _
      rw [integral_add hInt_gMean12 (hInt_ph_sum.const_mul _),
        integral_add (integrable_const _) hInt_inner,
        integral_const, smul_eq_mul, integral_const_mul]
    linarith
  have hMean : ∫ x, |exactMean μΩ ρ p x - sfvClusterMean C αTilde p_h x| ∂μD ≤
      C₁ * dx ^ q + (ρ_max * μD.real Set.univ * C₂) * dy ^ r +
        (c_mc * ∫ x, (∑ k ∈ C, |p_h x k|) ∂μD) * (σ / Real.sqrt (N : ℝ)) :=
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hInt_gMean (Eventually.of_forall hpt_mean)).trans hgMean_int
  refine ⟨hMean, ?_⟩
  have hsum_bdd : ∀ x y, |p x y + p_hxy x y| ≤ M_p + M_h := fun x y ↦
    (abs_add_le _ _).trans
      (add_le_add (hp_bdd x y) (abs_piecewiseClusterFn_le hdisj hMh (hph_bdd x) y))
  have hV1_pt : ∀ x,
      |exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x -
          semiDiscreteMean C (exactClusterWeight μΩ ρ ω) (fun x' k ↦ (p_h x' k) ^ 2) x| ≤
        (M_p + M_h) * (ρ_max * (C₂ * dy ^ r)) +
          (M_p + M_h) * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ := fun x ↦ by
    rw [← hEq_sq x]
    exact abs_exactSecondMoment_sub_pointwise_le μΩ x hρ_nonneg hρ_bdd hρ_max
      (hInt_p x) (hInt_p2 x) (hInt_phy x) (hInt_phxy x) (hInt_phxy2 x) (hInt_diff_y x)
      (add_nonneg hMp hMh) (hsum_bdd x) (herr_y x)
  have hV2 := l1_semiDiscreteSecondMoment_sub_sfvCluster_le μD C hα_err_max hInt_ph_sq_sum
  have hV3_pt : ∀ x,
      |(exactMean μΩ ρ p x) ^ 2 - (sfvClusterMean C αTilde p_h x) ^ 2| ≤
        (M_p + M_h) * gMean x := by
    intro x
    have hmean_sum : |exactMean μΩ ρ p x + sfvClusterMean C αTilde p_h x| ≤ M_p + M_h :=
      (abs_add_le _ _).trans
        (add_le_add
          (abs_exactMean_le hpart hρ_nonneg hρ_int hρ_one (hInt_p x) (fun _ _ y _ ↦ hp_bdd x y))
          (abs_sfvClusterMean_le hαTilde_nonneg hαTilde_sum (hph_bdd x)))
    exact (abs_sq_exactMean_sub_sq_sfvClusterMean_le hmean_sum).trans
      (mul_le_mul_of_nonneg_left (hpt_mean x) (add_nonneg hMp hMh))
  have hpt_var : ∀ x,
      |exactVar μΩ ρ p x - sfvClusterVar C αTilde p_h x| ≤
        ((M_p + M_h) * (ρ_max * (C₂ * dy ^ r)) +
            (M_p + M_h) * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) +
          (c_mc * (σ / Real.sqrt (N : ℝ))) * (∑ k ∈ C, (p_h x k) ^ 2) +
          (M_p + M_h) * gMean x := by
    intro x
    have hvar := abs_exactVar_sub_sfvClusterVar_le μΩ C ρ αTilde p p_h x
    have h2nd := abs_sub_le
      (exactMean μΩ ρ (fun x' y ↦ (p x' y) ^ 2) x)
      (semiDiscreteMean C (exactClusterWeight μΩ ρ ω) (fun x' k ↦ (p_h x' k) ^ 2) x)
      (sfvClusterMean C αTilde (fun x' k ↦ (p_h x' k) ^ 2) x)
    linarith [hV1_pt x, hV2.1 x, hV3_pt x]
  have hInt_V1 : Integrable (fun x ↦
      (M_p + M_h) * (ρ_max * (C₂ * dy ^ r)) +
        (M_p + M_h) * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) μD :=
    (integrable_const _).add (hInt_inner.const_mul (M_p + M_h))
  have hInt_V12 : Integrable (fun x ↦
      ((M_p + M_h) * (ρ_max * (C₂ * dy ^ r)) +
          (M_p + M_h) * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) +
        (c_mc * (σ / Real.sqrt (N : ℝ))) * (∑ k ∈ C, (p_h x k) ^ 2)) μD :=
    hInt_V1.add (hInt_ph_sq_sum.const_mul _)
  have hInt_V_rhs : Integrable (fun x ↦
      ((M_p + M_h) * (ρ_max * (C₂ * dy ^ r)) +
          (M_p + M_h) * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) +
        (c_mc * (σ / Real.sqrt (N : ℝ))) * (∑ k ∈ C, (p_h x k) ^ 2) +
        (M_p + M_h) * gMean x) μD :=
    hInt_V12.add (hInt_gMean.const_mul (M_p + M_h))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hInt_V_rhs (Eventually.of_forall hpt_var)).trans ?_
  have hV_split :
      ∫ x, (((M_p + M_h) * (ρ_max * (C₂ * dy ^ r)) +
            (M_p + M_h) * ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ) +
          (c_mc * (σ / Real.sqrt (N : ℝ))) * (∑ k ∈ C, (p_h x k) ^ 2) +
          (M_p + M_h) * gMean x) ∂μD =
        μD.real Set.univ * ((M_p + M_h) * (ρ_max * (C₂ * dy ^ r))) +
          (M_p + M_h) * (∫ x, ∫ y, |p_hy x y - p_hxy x y| * ρ y ∂μΩ ∂μD) +
          (c_mc * (σ / Real.sqrt (N : ℝ))) * (∫ x, (∑ k ∈ C, (p_h x k) ^ 2) ∂μD) +
          (M_p + M_h) * ∫ x, gMean x ∂μD := by
    rw [integral_add hInt_V12 (hInt_gMean.const_mul _),
      integral_add hInt_V1 (hInt_ph_sq_sum.const_mul _),
      integral_add (integrable_const _) (hInt_inner.const_mul _),
      integral_const, smul_eq_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hV_split]
  have hmul_x := mul_le_mul_of_nonneg_left hFubini_x (add_nonneg hMp hMh)
  have hmul_g := mul_le_mul_of_nonneg_left hgMean_int (add_nonneg hMp hMh)
  change _ ≤ 2 * (M_p + M_h) * C₁ * dx ^ q +
    2 * (M_p + M_h) * (ρ_max * μD.real Set.univ * C₂) * dy ^ r +
    (c_mc * (∫ x, (∑ k ∈ C, (p_h x k) ^ 2) ∂μD) +
      (M_p + M_h) * (c_mc * ∫ x, (∑ k ∈ C, |p_h x k|) ∂μD)) * (σ / Real.sqrt (N : ℝ))
  linarith

end L1ErrorAnalysis

/-! ## Non-Vacuity Witness for Theorem 4.2 -/

section L1NonVacuityWitness

/-- **Intended-domain non-vacuity witness for Theorem 4.2**:
all hypotheses of `sfvCluster_l1_error_estimates` hold jointly on the continuous finite measure
spaces $D = [0, 1]$ and $\Omega = [0, 1]$ with two equal-measure clusters, a non-constant solution
$p(x, y) = \mathrm{clamp}(x) + \mathrm{clamp}(y)$ having strictly positive exact variance
$\mathbb{V}[p](x) = 1/12 > 0$, non-zero empirical weight perturbation $\tilde{\alpha} = (3/8, 5/8)$
($N = 16$, $\sigma = 1/2$), and Theorem 4.2 delivers both $L^1(D)$ bounds. -/
theorem exists_sfvCluster_l1_error_witness :
    ∃ (μD μΩ : Measure ℝ) (C : Finset Bool) (ω : Bool → Set ℝ) (ρ : ℝ → ℝ)
      (αTilde : Bool → ℝ) (p : ℝ → ℝ → ℝ) (p_h : ℝ → Bool → ℝ),
      C.Nonempty ∧
      IsParameterPartition μΩ C ω ∧
      (∀ x : ℝ, 0 < exactVar μΩ ρ p x) ∧
      (∫ x, |exactMean μΩ ρ p x - sfvClusterMean C αTilde p_h x| ∂μD ≤
        (1 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℝ) +
          (1 * μD.real Set.univ * 1) * (1 / 4 : ℝ) ^ (1 : ℝ) +
          (1 * ∫ x, (∑ k ∈ C, |p_h x k|) ∂μD) * ((1 / 2 : ℝ) / Real.sqrt (16 : ℝ))) ∧
      (∫ x, |exactVar μΩ ρ p x - sfvClusterVar C αTilde p_h x| ∂μD ≤
        (2 * ((2 : ℝ) + 5 / 4) * 1) * (1 / 2 : ℝ) ^ (1 : ℝ) +
          (2 * ((2 : ℝ) + 5 / 4) * (1 * μD.real Set.univ * 1)) * (1 / 4 : ℝ) ^ (1 : ℝ) +
          (1 * (∫ x, (∑ k ∈ C, (p_h x k) ^ 2) ∂μD) +
            ((2 : ℝ) + 5 / 4) * (1 * ∫ x, (∑ k ∈ C, |p_h x k|) ∂μD)) *
            ((1 / 2 : ℝ) / Real.sqrt (16 : ℝ))) := by
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let C0 : Finset Bool := {true, false}
  let ω0 : Bool → Set ℝ := fun b ↦ if b then Set.Icc (0 : ℝ) (1 / 2) else Set.Ioc (1 / 2 : ℝ) 1
  let ρ0 : ℝ → ℝ := fun _ ↦ 1
  let αT : Bool → ℝ := fun b ↦ if b then 3 / 8 else 5 / 8
  let p0 : ℝ → ℝ → ℝ := fun x y ↦ unitClamp x + unitClamp y
  let phy0 : ℝ → ℝ → ℝ := fun x y ↦
    if y ∈ Set.Icc (0 : ℝ) (1 / 2) then unitClamp x + 1 / 4
    else if y ∈ Set.Ioc (1 / 2 : ℝ) 1 then unitClamp x + 3 / 4
    else 0
  let ph0 : ℝ → Bool → ℝ := fun _ b ↦ if b then 3 / 4 else 5 / 4
  have hC0 : C0.Nonempty := Finset.insert_nonempty _ _
  have hdisj : (C0 : Set Bool).PairwiseDisjoint ω0 :=
    ((isParameterPartition_iff μ0 C0 ω0).mp twoClusterPartition).2.1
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
  have hmeas_phy_prod : Measurable (Function.uncurry phy0) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦ unitClamp q.1 + 1 / 4) :=
      (measurable_unitClamp.comp measurable_fst).add measurable_const
    have h2 : Measurable (fun q : ℝ × ℝ ↦ unitClamp q.1 + 3 / 4) :=
      (measurable_unitClamp.comp measurable_fst).add measurable_const
    exact h1.ite (measurableSet_Icc.preimage measurable_snd)
      (h2.ite (measurableSet_Ioc.preimage measurable_snd) measurable_const)
  have hInt_phy : ∀ x, Integrable (fun y ↦ phy0 x y * ρ0 y) μ0 := fun x ↦ by
    have hmeas_x : Measurable (fun y ↦ phy0 x y * ρ0 y) :=
      (hmeas_phy_prod.comp (measurable_const.prodMk measurable_id)).mul measurable_const
    refine Integrable.of_bound hmeas_x.aestronglyMeasurable 2 (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [phy0, ρ0, mul_one]
    split_ifs <;> linarith [abs_unitClamp_le_one x, abs_add_le (unitClamp x) (1 / 4),
      abs_add_le (unitClamp x) (3 / 4), show |(0 : ℝ)| = 0 by norm_num,
      show |(1 / 4 : ℝ)| = 1 / 4 by norm_num, show |(3 / 4 : ℝ)| = 3 / 4 by norm_num]
  have hInt_diff_y : ∀ x, Integrable (fun y ↦ |p0 x y - phy0 x y|) μ0 := fun x ↦ by
    have hmeas_x : Measurable (fun y ↦ |p0 x y - phy0 x y|) :=
      continuous_abs.measurable.comp
        ((measurable_const.add measurable_unitClamp).sub
          (hmeas_phy_prod.comp (measurable_const.prodMk measurable_id)))
    refine Integrable.of_bound hmeas_x.aestronglyMeasurable 4 (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have hp : |p0 x y| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [abs_unitClamp_le_one x, abs_unitClamp_le_one y])
    have hq : |phy0 x y| ≤ 2 := by
      simp only [phy0]
      split_ifs <;> linarith [abs_unitClamp_le_one x, abs_add_le (unitClamp x) (1 / 4),
        abs_add_le (unitClamp x) (3 / 4), show |(0 : ℝ)| = 0 by norm_num,
        show |(1 / 4 : ℝ)| = 1 / 4 by norm_num, show |(3 / 4 : ℝ)| = 3 / 4 by norm_num]
    exact (abs_sub _ _).trans (by linarith)
  have hdiff_xy_le : ∀ x y, |phy0 x y - piecewiseClusterFn C0 ω0 ph0 x y| ≤ 1 / 2 := by
    intro x y
    have hx := abs_unitClamp_sub_half_le x
    by_cases h1 : y ∈ Set.Icc (0 : ℝ) (1 / 2)
    · have hpw : piecewiseClusterFn C0 ω0 ph0 x y = 3 / 4 :=
        piecewiseClusterFn_eq_of_mem hdisj ph0 x (Finset.mem_insert_self true _) h1
      rw [hpw]; simp only [phy0, h1, ↓reduceIte]
      have hrew : unitClamp x + 1 / 4 - 3 / 4 = unitClamp x - 1 / 2 := by ring
      rw [hrew]; exact hx
    · by_cases h2 : y ∈ Set.Ioc (1 / 2 : ℝ) 1
      · have hpw : piecewiseClusterFn C0 ω0 ph0 x y = 5 / 4 :=
          piecewiseClusterFn_eq_of_mem hdisj ph0 x
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self false)) h2
        rw [hpw]; simp only [phy0, h1, h2, ↓reduceIte]
        have hrew : unitClamp x + 3 / 4 - 5 / 4 = unitClamp x - 1 / 2 := by ring
        rw [hrew]; exact hx
      · have hpw : piecewiseClusterFn C0 ω0 ph0 x y = 0 := by
          rw [piecewiseClusterFn_apply, Finset.sum_pair (by decide : true ≠ false)]
          have ht : (ω0 true).indicator (fun _ ↦ ph0 x true) y = 0 :=
            Set.indicator_of_notMem h1 _
          have hf : (ω0 false).indicator (fun _ ↦ ph0 x false) y = 0 :=
            Set.indicator_of_notMem h2 _
          rw [ht, hf, add_zero]
        rw [hpw]; simp only [phy0, h1, h2, ↓reduceIte, sub_self, abs_zero]
        norm_num
  have hmeas_pw_prod :
      Measurable (Function.uncurry (piecewiseClusterFn C0 ω0 ph0)) := by
    have heq : Function.uncurry (piecewiseClusterFn C0 ω0 ph0) =
        fun q : ℝ × ℝ ↦
          (ω0 true).indicator (fun _ ↦ (3 / 4 : ℝ)) q.2 +
            (ω0 false).indicator (fun _ ↦ (5 / 4 : ℝ)) q.2 := by
      ext ⟨x, y⟩
      simp [Function.uncurry, piecewiseClusterFn_apply, C0, ph0]
    rw [heq]
    exact ((measurable_const.indicator measurableSet_Icc).comp measurable_snd).add
      ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd)
  have hInt_prod : Integrable
      (Function.uncurry fun x y ↦ |phy0 x y - piecewiseClusterFn C0 ω0 ph0 x y| * ρ0 y)
      (μ0.prod μ0) := by
    have hmeas_f : Measurable
        (Function.uncurry fun x y ↦ |phy0 x y - piecewiseClusterFn C0 ω0 ph0 x y| * ρ0 y) :=
      (continuous_abs.measurable.comp (hmeas_phy_prod.sub hmeas_pw_prod)).mul measurable_const
    refine Integrable.of_bound hmeas_f.aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [Function.uncurry, ρ0, mul_one, abs_abs]
    exact hdiff_xy_le x y
  have hInt_ph_sum : Integrable (fun x ↦ ∑ k ∈ C0, |ph0 x k|) μ0 := by
    have hconst : (fun x ↦ ∑ k ∈ C0, |ph0 x k|) = fun _ ↦ (2 : ℝ) := by
      ext x
      rw [Finset.sum_pair (by decide : true ≠ false)]
      norm_num [ph0]
    rw [hconst]
    exact integrable_const (2 : ℝ)
  have hInt_ph_sq_sum : Integrable (fun x ↦ ∑ k ∈ C0, (ph0 x k) ^ 2) μ0 := by
    have hconst : (fun x ↦ ∑ k ∈ C0, (ph0 x k) ^ 2) = fun _ ↦ (17 / 8 : ℝ) := by
      ext x
      rw [Finset.sum_pair (by decide : true ≠ false)]
      norm_num [ph0]
    rw [hconst]
    exact integrable_const (17 / 8 : ℝ)
  have herr_x : ∀ y, ∫ x, |phy0 x y - piecewiseClusterFn C0 ω0 ph0 x y| ∂μ0 ≤
      (1 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℝ) := by
    intro y
    rw [Real.rpow_one, one_mul]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const (1 / 2 : ℝ)) (Eventually.of_forall fun x ↦ hdiff_xy_le x y)).trans_eq ?_
    simp [μ0]
  have herr_y : ∀ x, ∫ y, |p0 x y - phy0 x y| ∂μ0 ≤ (1 : ℝ) * (1 / 4 : ℝ) ^ (1 : ℝ) := by
    intro x
    rw [Real.rpow_one, one_mul]
    have hpt : ∀ᵐ y ∂μ0, |p0 x y - phy0 x y| ≤ 1 / 4 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hvy : unitClamp y = y := unitClamp_of_mem hy
      by_cases h1 : y ≤ 1 / 2
      · have hm : y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hy.1, h1⟩
        simp only [p0, phy0, hvy, hm, ↓reduceIte]
        have hrew : unitClamp x + y - (unitClamp x + 1 / 4) = y - 1 / 4 := by ring
        rw [hrew, abs_le]; constructor <;> linarith [hy.1, h1]
      · have hm1 : y ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ h1 h.2
        have hm2 : y ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨not_le.mp h1, hy.2⟩
        simp only [p0, phy0, hvy, hm1, hm2, ↓reduceIte]
        have hrew : unitClamp x + y - (unitClamp x + 3 / 4) = y - 3 / 4 := by ring
        rw [hrew, abs_le]; constructor <;> linarith [hm2.1, hy.2]
    refine (integral_mono_ae (hInt_diff_y x) (integrable_const (1 / 4 : ℝ)) hpt).trans_eq ?_
    simp [μ0]
  have hα_err : ∀ k ∈ C0,
      |exactClusterWeight μ0 ρ0 ω0 k - αT k| ≤ 1 * ((1 / 2 : ℝ) / Real.sqrt (16 : ℝ)) := by
    intro k _
    have hsqrt : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [twoClusterWeight k, hsqrt]
    cases k <;> norm_num [αT]
  have hthm := sfvCluster_l1_error_estimates μ0 μ0 (σ_k := fun _ ↦ (1 / 2 : ℝ)) (N := 16)
    (M_p := 2) (M_h := 5 / 4)
    twoClusterPartition hC0 (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num) hρ_int hρ_one
    hInt_p hInt_p2 hInt_phy hInt_diff_y hInt_prod hInt_ph_sum hInt_ph_sq_sum
    (by norm_num)
    (fun x y ↦ (abs_add_le _ _).trans
      (by linarith [abs_unitClamp_le_one x, abs_unitClamp_le_one y]))
    (by norm_num) (fun _ k _ ↦ by cases k <;> norm_num [ph0])
    (fun k _ ↦ by cases k <;> norm_num [αT])
    (by rw [Finset.sum_pair (by decide : true ≠ false)]; norm_num [αT])
    herr_x herr_y (by norm_num) hα_err
  have hsup : C0.sup' hC0 (fun _ ↦ (1 / 2 : ℝ)) = 1 / 2 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
    · exact Finset.le_sup' (fun _ ↦ (1 / 2 : ℝ)) (Finset.mem_insert_self true _)
  rw [hsup] at hthm
  exact ⟨μ0, μ0, C0, ω0, ρ0, αT, p0, ph0, hC0, twoClusterPartition, exactVar_unitClamp_add_pos,
    hthm.1, hthm.2⟩

end L1NonVacuityWitness

end Papers.arxiv_2510_12109
