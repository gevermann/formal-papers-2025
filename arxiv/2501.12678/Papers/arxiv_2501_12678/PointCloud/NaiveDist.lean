module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2501_12678.AtlasGraph.Retraction
public import Papers.arxiv_2501_12678.PointCloud.KernelBoundary
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Naïve Approximate Distance, Claim 7, Dense Nearest-Neighbor Graph, and Riemannian Logarithm

This module formalizes §5.2.3 (`sec:app_naive_dist`, `eqn:naive_approx_dist`), Algorithm 6
(`alg:dense_graph`), §5.2.5 Algorithm 7 (`alg:riem_log`), and Appendix G.4 (`app:naive_app_dist`,
`clm:naive_approx_dist`) of Robinett, Orecchia, and Riesenfeld (`arXiv:2501.12678v1`):

1. **Naïve Approximate Distance & Claim 7 Repairs** (§5.2.3, App. G.4):
   `naiveLambda`, `naiveKappa₀`, `naiveKappa₁`, `naiveMu₀₀`, `naiveMu₀₁`, `naiveMu₁₁`, `naiveA`,
   `naiveB`, `naiveC`, `naiveApproxDist`, quadratic expansion `naiveApproxDist_integrand_eq`,
   discriminant positivity `naiveA_sq_lt_naiveB`, repaired Case (a) closed form
   `naiveApproxDist_eq_closed_form_pos` (using $b_i - a_i^2$), repaired Case (b) constant integral
   `naiveApproxDist_eq_sqrt_of_quadCoeff_eq_zero`, and explicit counterexamples
   `claim_g3a_paper_discriminant_neg_counterexample` and
   `claim_g3b_paper_div_by_zero_counterexample`.
2. **Dense Nearest-Neighbor Subgraph (Algorithm 6)**:
   `chartGrid1D`, `denseChartVertices`, `denseSubgraphSimpleGraph` (`SimpleGraph`), finiteness
   `finite_chartGrid1D`, and symmetry/loopless properties.
3. **Approximate Riemannian Logarithm (Algorithm 7)**:
   `RiemLogState`, `approxRiemLogStep`, `approxRiemLogPath`, the same-chart telescoping theorem
   `approxRiemLogPath_sameChart_eq_quasiEuclideanLog`, cross-chart Euclidean invariance across
   shifted flat charts `approxRiemLogPath_flat_shifted_eq`, and explicit counterexamples
   `alg7_line664_lookup_ne`, `alg7_line684_omitted_center_ne`, `alg7_line686_affine_accum_ne`,
   `alg7_line690_missing_dq_update_ne`, and `alg7_line693_omitted_dq_ne`.

## Source correspondence

* §5.2.3 (`sec:app_naive_dist`, `eqn:naive_approx_dist`, `alg:dense_graph`, `ex_article.tex`
  lines 594–637): `naiveApproxDist`, `chartGrid1D`, `denseChartVertices`,
  `denseSubgraphSimpleGraph`.
* §5.2.5 (`sec:riem_log`, `alg:riem_log`, `ex_article.tex` lines 652–700):
  `approxRiemLogStep`, `approxRiemLogPath`, `approxRiemLogPath_sameChart_eq_quasiEuclideanLog`,
  `approxRiemLogPath_flat_shifted_eq`, `alg7_line664_lookup_ne`, `alg7_line684_omitted_center_ne`,
  `alg7_line686_affine_accum_ne`, `alg7_line690_missing_dq_update_ne`,
  `alg7_line693_omitted_dq_ne`.
* App. G.4 (`app:naive_app_dist`, `clm:naive_approx_dist`, `ex_supplement.tex` lines 900–954):
  `naiveLambda`, `naiveKappa₀`, `naiveKappa₀_def`, `naiveKappa₁`, `naiveKappa₁_def`, `naiveMu₀₀`,
  `naiveMu₀₀_def`, `naiveMu₀₁`, `naiveMu₀₁_def`, `naiveMu₁₁`, `naiveMu₁₁_def`, `naiveA`,
  `naiveB`, `naiveC`, `naiveA_sq_lt_naiveB`, `quadSqrtPrimitive`, `integral_sqrt_quad_eq`,
  `naiveApproxDist_eq_closed_form_pos`, `naiveApproxDist_eq_sqrt_of_quadCoeff_eq_zero`,
  `integral_sqrt_affine_eq`, `claim_g3a_paper_discriminant_neg_counterexample`,
  `claim_g3b_paper_div_by_zero_counterexample`.

## Formalization notes

* `ex_article.tex` line 664 (Algorithm 7 `alg:riem_log`, `arXiv:2501.12678v1`): computing the
  ambient point $\vec{x}^*$ evaluates chart $i^*$ at the basepoint $\vec{\xi}$ instead of
  $\vec{\xi}^*$ (`alg7_line664_lookup_ne`).
* `ex_article.tex` line 684 (Algorithm 7 `alg:riem_log`, `arXiv:2501.12678v1`): re-expressing
  $\vec{\xi}_{\mathrm{dq}}$ in chart $\tilde{i}$ omits subtracting the target center
  $-\vec{c}_{\tilde{i}}$ before multiplying by $L_{\tilde{i}}^\top$
  (`alg7_line684_omitted_center_ne`).
* `ex_article.tex` line 686 (Algorithm 7 `alg:riem_log`, `arXiv:2501.12678v1`): transporting the
  cumulative tangent vector $\vec{\xi}'$ applies the affine chart map in an unspecified index
  $i'$ rather than the differential pushforward
  $L_{\tilde{i}}^\top [D\tilde{\varphi}_{i_{\mathrm{dq}}}^{-1}]_{\vec{\xi}_{\mathrm{dq}}}$
  applied to $\vec{\xi}'$, failing to map $0$ to $0$ when $\vec{c}_{i_{\mathrm{dq}}} \neq 0$
  (`alg7_line686_affine_accum_ne`).
* `ex_article.tex` line 690 (Algorithm 7 `alg:riem_log`, `arXiv:2501.12678v1`): the `else` branch
  updates $i_{\mathrm{dq}} \gets \tilde{i}$ without resetting $\vec{\xi}_{\mathrm{dq}} \gets
  \tilde{\xi}$ (`alg7_line690_missing_dq_update_ne`).
* `ex_article.tex` line 693 (Algorithm 7 `alg:riem_log`, `arXiv:2501.12678v1`): returning
  $\vec{\xi}' - \vec{\xi}$ omits $+\,\vec{\xi}_{\mathrm{dq}}$, dropping the final step from the
  last dequeued vertex to the basepoint $\vec{\xi}$ (`alg7_line693_omitted_dq_ne`).
* `ex_supplement.tex` lines 916–918 and 940–944 (`clm:naive_approx_dist`(a), `arXiv:2501.12678v1`):
  Completing the square $t^2 + 2a_i t + b_i = (t + a_i)^2 + (b_i - a_i^2)$ gives discriminant
  $b_i - a_i^2$ (not $b_i - a_i$) and endpoints $\sqrt{1 + 2a_i + b_i}$ and $\sqrt{b_i}$;
  `claim_g3a_paper_discriminant_neg_counterexample` shows $b_i - a_i = -1/9 < 0$ while
  $b_i - a_i^2 = 1/9 > 0$.
* `ex_supplement.tex` lines 920–924 and 946–951 (`clm:naive_approx_dist`(b), `arXiv:2501.12678v1`):
  By Cauchy-Schwarz and sum of squares, $\mu_{i00} + \mu_{i11} - 2\mu_{i01} = 0$ implies
  $\mu_{i01} - \mu_{i00} = 0$ identically, so dividing by $3(\mu_{i01} - \mu_{i00})$ always
  divides by zero; the integral is constant $\sqrt{\lambda + \mu_{i00}}$
  (`claim_g3b_paper_div_by_zero_counterexample`).
-/

public section

namespace Papers.arxiv_2501_12678

open Matrix BigOperators Set

/-! ### 1. Naïve Approximate Distance & Claim 7 (App. G.4) -/

/-- Squared Euclidean displacement $\lambda := (\vec{\xi}_1 - \vec{\xi}_0)^\top
(\vec{\xi}_1 - \vec{\xi}_0)$ (`\label{clm:naive_approx_dist}`, `ex_supplement.tex` line 906). -/
def naiveLambda {d : ℕ} (ξ₀ ξ₁ : Fin d → ℝ) : ℝ := (ξ₁ - ξ₀) ⬝ᵥ (ξ₁ - ξ₀)

lemma naiveLambda_def {d : ℕ} (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveLambda ξ₀ ξ₁ = (ξ₁ - ξ₀) ⬝ᵥ (ξ₁ - ξ₀) := by rfl

/-- Start-point directional curvature pairing $\kappa_{ij0} :=
(\vec{\xi}_1 - \vec{\xi}_0)^\top K_{ij}\vec{\xi}_0$ (`ex_supplement.tex` line 906). -/
def naiveKappa₀ {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) (j : Fin m) : ℝ :=
  (ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ξ₀

lemma naiveKappa₀_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) (j : Fin m) :
    naiveKappa₀ K ξ₀ ξ₁ j = (ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ξ₀ := by rfl

/-- Endpoint directional curvature pairing $\kappa_{ij1} :=
(\vec{\xi}_1 - \vec{\xi}_0)^\top K_{ij}\vec{\xi}_1$ (`ex_supplement.tex` line 906). -/
def naiveKappa₁ {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) (j : Fin m) : ℝ :=
  (ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ξ₁

lemma naiveKappa₁_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) (j : Fin m) :
    naiveKappa₁ K ξ₀ ξ₁ j = (ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ξ₁ := by rfl

/-- Sum of squared start-point curvature pairings $\mu_{i00} := \sum_j \kappa_{ij0}^2$. -/
def naiveMu₀₀ {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) : ℝ :=
  ∑ j : Fin m, (naiveKappa₀ K ξ₀ ξ₁ j) ^ 2

lemma naiveMu₀₀_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveMu₀₀ K ξ₀ ξ₁ = ∑ j : Fin m, (naiveKappa₀ K ξ₀ ξ₁ j) ^ 2 := by rfl

/-- Sum of cross curvature pairings $\mu_{i01} := \sum_j \kappa_{ij0}\kappa_{ij1}$. -/
def naiveMu₀₁ {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) : ℝ :=
  ∑ j : Fin m, naiveKappa₀ K ξ₀ ξ₁ j * naiveKappa₁ K ξ₀ ξ₁ j

lemma naiveMu₀₁_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveMu₀₁ K ξ₀ ξ₁ = ∑ j : Fin m, naiveKappa₀ K ξ₀ ξ₁ j * naiveKappa₁ K ξ₀ ξ₁ j := by rfl

/-- Sum of squared endpoint curvature pairings $\mu_{i11} := \sum_j \kappa_{ij1}^2$. -/
def naiveMu₁₁ {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) : ℝ :=
  ∑ j : Fin m, (naiveKappa₁ K ξ₀ ξ₁ j) ^ 2

lemma naiveMu₁₁_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveMu₁₁ K ξ₀ ξ₁ = ∑ j : Fin m, (naiveKappa₁ K ξ₀ ξ₁ j) ^ 2 := by rfl

/-- Normalized linear coefficient $a_i := \frac{\mu_{i01} - \mu_{i00}}{\mu_{i00} + \mu_{i11} -
2\mu_{i01}}$. -/
noncomputable def naiveA {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) : ℝ :=
  (naiveMu₀₁ K ξ₀ ξ₁ - naiveMu₀₀ K ξ₀ ξ₁) /
    (naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁)

lemma naiveA_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveA K ξ₀ ξ₁ =
      (naiveMu₀₁ K ξ₀ ξ₁ - naiveMu₀₀ K ξ₀ ξ₁) /
        (naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁) := by rfl

/-- Normalized constant coefficient $b_i := \frac{\lambda + \mu_{i00}}{\mu_{i00} + \mu_{i11} -
2\mu_{i01}}$. -/
noncomputable def naiveB {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) : ℝ :=
  (naiveLambda ξ₀ ξ₁ + naiveMu₀₀ K ξ₀ ξ₁) /
    (naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁)

lemma naiveB_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveB K ξ₀ ξ₁ =
      (naiveLambda ξ₀ ξ₁ + naiveMu₀₀ K ξ₀ ξ₁) /
        (naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁) := by rfl

/-- Scale factor $c_i := \sqrt{\mu_{i00} + \mu_{i11} - 2\mu_{i01}}$. -/
noncomputable def naiveC {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) : ℝ :=
  Real.sqrt (naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁)

lemma naiveC_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveC K ξ₀ ξ₁ =
      Real.sqrt (naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁) := by rfl

/-- The naïve approximate distance $\tilde{d}_i(\vec{\xi}_0, \vec{\xi}_1)$ between two points in
chart $i$ (`\label{eqn:naive_approx_dist}`, `ex_article.tex` line 597). -/
noncomputable def naiveApproxDist {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt
      (naiveLambda ξ₀ ξ₁ +
        ∑ j : Fin m, ((ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ((1 - t) • ξ₀ + t • ξ₁)) ^ 2)

lemma naiveApproxDist_def {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveApproxDist K ξ₀ ξ₁ =
      ∫ t in (0 : ℝ)..1,
        Real.sqrt
          (naiveLambda ξ₀ ξ₁ +
            ∑ j : Fin m, ((ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ((1 - t) • ξ₀ + t • ξ₁)) ^ 2) := by rfl

theorem naiveLambda_nonneg {d : ℕ} (ξ₀ ξ₁ : Fin d → ℝ) : 0 ≤ naiveLambda ξ₀ ξ₁ := by
  rw [naiveLambda_def, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem naiveMu₀₀_nonneg {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) : 0 ≤ naiveMu₀₀ K ξ₀ ξ₁ := by
  rw [naiveMu₀₀_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic-in-$t$ expansion of the radicand in `naiveApproxDist`
(`ex_supplement.tex` lines 929–934). -/
theorem naiveApproxDist_integrand_eq {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) (t : ℝ) :
    naiveLambda ξ₀ ξ₁ +
      ∑ j : Fin m, ((ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ((1 - t) • ξ₀ + t • ξ₁)) ^ 2 =
    (naiveLambda ξ₀ ξ₁ + naiveMu₀₀ K ξ₀ ξ₁) +
      2 * (naiveMu₀₁ K ξ₀ ξ₁ - naiveMu₀₀ K ξ₀ ξ₁) * t +
      (naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁) * t ^ 2 := by
  have hlin : ∀ j : Fin m,
      ((ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ((1 - t) • ξ₀ + t • ξ₁)) ^ 2 =
        (1 - t) ^ 2 * (naiveKappa₀ K ξ₀ ξ₁ j) ^ 2 +
        2 * t * (1 - t) * (naiveKappa₀ K ξ₀ ξ₁ j * naiveKappa₁ K ξ₀ ξ₁ j) +
        t ^ 2 * (naiveKappa₁ K ξ₀ ξ₁ j) ^ 2 := fun j ↦ by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul, naiveKappa₀_def, naiveKappa₁_def]
    ring
  simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [naiveMu₀₀_def, naiveMu₀₁_def, naiveMu₁₁_def]
  ring

/-- The leading quadratic coefficient $\mu_{i00} + \mu_{i11} - 2\mu_{i01}$ equals
$\sum_j (\kappa_{ij1} - \kappa_{ij0})^2$. -/
theorem naiveMu_quadCoeff_eq_sum_sq {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) :
    naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ =
      ∑ j : Fin m, (naiveKappa₁ K ξ₀ ξ₁ j - naiveKappa₀ K ξ₀ ξ₁ j) ^ 2 := by
  simp only [naiveMu₀₀_def, naiveMu₀₁_def, naiveMu₁₁_def, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The leading quadratic coefficient $\mu_{i00} + \mu_{i11} - 2\mu_{i01}$ is always nonnegative. -/
theorem naiveMu_quadCoeff_nonneg {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) :
    0 ≤ naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ := by
  rw [naiveMu_quadCoeff_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- By Cauchy-Schwarz, whenever $\lambda > 0$ and $\mu_{i00} + \mu_{i11} - 2\mu_{i01} > 0$,
the true discriminant $b_i - a_i^2$ is strictly positive. -/
theorem naiveA_sq_lt_naiveB {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ) (hlam : 0 < naiveLambda ξ₀ ξ₁)
    (hμ : 0 < naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁) :
    0 < naiveB K ξ₀ ξ₁ - (naiveA K ξ₀ ξ₁) ^ 2 := by
  have hcs : (naiveMu₀₁ K ξ₀ ξ₁) ^ 2 ≤ naiveMu₀₀ K ξ₀ ξ₁ * naiveMu₁₁ K ξ₀ ξ₁ :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (naiveKappa₀ K ξ₀ ξ₁) (naiveKappa₁ K ξ₀ ξ₁)
  set D := naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁
  have hD_ne : D ≠ 0 := ne_of_gt hμ
  have hfac : naiveB K ξ₀ ξ₁ - (naiveA K ξ₀ ξ₁) ^ 2 =
      (naiveLambda ξ₀ ξ₁ * D +
        (naiveMu₀₀ K ξ₀ ξ₁ * naiveMu₁₁ K ξ₀ ξ₁ - (naiveMu₀₁ K ξ₀ ξ₁) ^ 2)) / D ^ 2 := by
    dsimp [naiveA, naiveB, D]; field_simp; ring
  rw [hfac]
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hlam hμ) (sub_nonneg.mpr hcs))
    (sq_pos_of_pos hμ)

/-- Exact antiderivative primitive for $\sqrt{t^2 + 2at + b}$ when $b - a^2 > 0$. -/
noncomputable def quadSqrtPrimitive (a b t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t + a) * Real.sqrt (t ^ 2 + 2 * a * t + b) +
    (1 / 2 : ℝ) * (b - a ^ 2) *
      Real.log ((t + a) / Real.sqrt (b - a ^ 2) + Real.sqrt ((t + a) ^ 2 / (b - a ^ 2) + 1))

lemma quadSqrtPrimitive_def (a b t : ℝ) :
    quadSqrtPrimitive a b t =
      (1 / 2 : ℝ) * (t + a) * Real.sqrt (t ^ 2 + 2 * a * t + b) +
        (1 / 2 : ℝ) * (b - a ^ 2) *
          Real.log ((t + a) / Real.sqrt (b - a ^ 2) +
            Real.sqrt ((t + a) ^ 2 / (b - a ^ 2) + 1)) := by rfl

/-- Derivative of `quadSqrtPrimitive a b` is $\sqrt{t^2 + 2at + b}$ when $b - a^2 > 0$. -/
theorem hasDerivAt_quadSqrtPrimitive {a b : ℝ} (hab : 0 < b - a ^ 2) (t : ℝ) :
    HasDerivAt (quadSqrtPrimitive a b) (Real.sqrt (t ^ 2 + 2 * a * t + b)) t := by
  set Δ : ℝ := b - a ^ 2
  set s : ℝ := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hab
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hab
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hab)
  have hpoly_eq : ∀ x : ℝ, x ^ 2 + 2 * a * x + b = (x + a) ^ 2 + Δ := fun x ↦ by dsimp [Δ]; ring
  have hpoly_pos : 0 < t ^ 2 + 2 * a * t + b := by
    rw [hpoly_eq]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) hab
  set R : ℝ := Real.sqrt (t ^ 2 + 2 * a * t + b)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hpoly_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hR_sq : R ^ 2 = (t + a) ^ 2 + Δ := by
    dsimp [R]; rw [Real.sq_sqrt (le_of_lt hpoly_pos), hpoly_eq]
  have hq_eq : ∀ x : ℝ, (x + a) ^ 2 / Δ + 1 = (x ^ 2 + 2 * a * x + b) / Δ := fun x ↦ by
    rw [hpoly_eq, add_div, div_self hΔ_ne]
  have hq_pos : 0 < (t + a) ^ 2 / Δ + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (le_of_lt hab)) zero_lt_one
  have hq_sqrt : Real.sqrt ((t + a) ^ 2 / Δ + 1) = R / s := by
    rw [hq_eq, Real.sqrt_div (le_of_lt hpoly_pos)]
  have hu_pos : 0 < (t + a) / s + Real.sqrt ((t + a) ^ 2 / Δ + 1) := by
    rw [hq_sqrt, ← add_div]
    refine div_pos ?_ hs_pos
    have hlt : |t + a| < R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hpoly_eq]; linarith)
    linarith [neg_abs_le (t + a)]
  have hd_ta : HasDerivAt (fun x : ℝ ↦ x + a) 1 t := (hasDerivAt_id t).add_const a
  have hd_poly : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2 * a * x + b) (2 * (t + a)) t := by
    convert (((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul (2 * a))).add_const b) using 1
    · ext x; simp [mul_assoc]
    · simp; ring
  have hd_R : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 2 * a * x + b)) ((t + a) / R) t := by
    convert (hd_poly.sqrt (ne_of_gt hpoly_pos)) using 1; dsimp [R]; field_simp
  have hd_q : HasDerivAt (fun x : ℝ ↦ (x + a) ^ 2 / Δ + 1) (2 * (t + a) / Δ) t :=
    (hd_poly.div_const Δ).congr_of_eventuallyEq (Filter.Eventually.of_forall hq_eq)
  have hd_sqrt_q :
      HasDerivAt (fun x : ℝ ↦ Real.sqrt ((x + a) ^ 2 / Δ + 1)) ((t + a) / (s * R)) t := by
    convert (hd_q.sqrt (ne_of_gt hq_pos)) using 1; rw [hq_sqrt, ← hs_sq]; field_simp
  have hd_u :
      HasDerivAt (fun x : ℝ ↦ (x + a) / s + Real.sqrt ((x + a) ^ 2 / Δ + 1))
        ((R + (t + a)) / (s * R)) t := by
    convert ((hd_ta.div_const s).add hd_sqrt_q) using 1; field_simp
  have hd_log :
      HasDerivAt
        (fun x : ℝ ↦ Real.log ((x + a) / s + Real.sqrt ((x + a) ^ 2 / Δ + 1))) (1 / R) t := by
    convert (hd_u.log (ne_of_gt hu_pos)) using 1
    rw [hq_sqrt, ← add_div]
    have hsum_ne : t + a + R ≠ 0 := by
      have hpos := mul_pos hu_pos hs_pos
      rw [hq_sqrt, ← add_div, div_mul_cancel₀ _ hs_ne] at hpos
      exact ne_of_gt hpos
    field_simp; ring
  have hd_prim := ((hd_ta.mul hd_R).const_mul (1 / 2 : ℝ)).add
    (hd_log.const_mul ((1 / 2 : ℝ) * Δ))
  convert hd_prim using 1
  · ext x; simp [quadSqrtPrimitive_def, Δ, s, mul_assoc]
  · symm
    calc (1 / 2 : ℝ) * (1 * R + (t + a) * ((t + a) / R)) + (1 / 2 : ℝ) * Δ * (1 / R)
      _ = (R ^ 2 + ((t + a) ^ 2 + Δ)) / (2 * R) := by field_simp; ring
      _ = (R ^ 2 + R ^ 2) / (2 * R) := by rw [hR_sq]
      _ = R := by field_simp; ring

/-- Repaired closed-form evaluation of $c \int_0^1 \sqrt{t^2 + 2at + b}\,dt$ when
$b - a^2 > 0$. -/
theorem integral_sqrt_quad_eq {a b c : ℝ} (hab : 0 < b - a ^ 2) :
    c * (∫ t in (0 : ℝ)..1, Real.sqrt (t ^ 2 + 2 * a * t + b)) =
      (1 / 2 : ℝ) * c * (1 + a) * Real.sqrt (1 + 2 * a + b) -
      (1 / 2 : ℝ) * c * a * Real.sqrt b +
      (1 / 2 : ℝ) * c * (b - a ^ 2) *
        Real.log ((1 + a) / Real.sqrt (b - a ^ 2) + Real.sqrt ((1 + a) ^ 2 / (b - a ^ 2) + 1)) -
      (1 / 2 : ℝ) * c * (b - a ^ 2) *
        Real.log (a / Real.sqrt (b - a ^ 2) + Real.sqrt (a ^ 2 / (b - a ^ 2) + 1)) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 2 * a * t + b)) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_quadSqrtPrimitive hab t) (hcont.intervalIntegrable 0 1)
  rw [hint]; simp only [quadSqrtPrimitive_def]
  have h1 : (1 : ℝ) ^ 2 + 2 * a * 1 + b = 1 + 2 * a + b := by ring
  have h0 : (0 : ℝ) ^ 2 + 2 * a * 0 + b = b := by ring
  rw [h1, h0, zero_add]; ring

/-- **Claim 7(a)** (`\label{clm:naive_approx_dist}`, repaired closed form, `ex_supplement.tex`
lines 914–919 and 936–945): exact closed-form integral for `naiveApproxDist` using $b_i - a_i^2$. -/
theorem naiveApproxDist_eq_closed_form_pos {d m : ℕ} (K : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (ξ₀ ξ₁ : Fin d → ℝ)
    (hμ : 0 < naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁) :
    let a := naiveA K ξ₀ ξ₁
    let b := naiveB K ξ₀ ξ₁
    let c := naiveC K ξ₀ ξ₁
    naiveApproxDist K ξ₀ ξ₁ =
      (1 / 2 : ℝ) * c * (1 + a) * Real.sqrt (1 + 2 * a + b) -
      (1 / 2 : ℝ) * c * a * Real.sqrt b +
      (1 / 2 : ℝ) * c * (b - a ^ 2) *
        Real.log ((1 + a) / Real.sqrt (b - a ^ 2) + Real.sqrt ((1 + a) ^ 2 / (b - a ^ 2) + 1)) -
      (1 / 2 : ℝ) * c * (b - a ^ 2) *
        Real.log (a / Real.sqrt (b - a ^ 2) + Real.sqrt (a ^ 2 / (b - a ^ 2) + 1)) := by
  intro a b c
  have hdiff_ne : ξ₁ - ξ₀ ≠ 0 := by
    intro h0
    have h0' : naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ = 0 := by
      simp [naiveMu₀₀_def, naiveMu₀₁_def, naiveMu₁₁_def, naiveKappa₀_def, naiveKappa₁_def, h0]
    linarith
  have hlam_pos : 0 < naiveLambda ξ₀ ξ₁ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hdiff_ne
    rw [naiveLambda_def, dotProduct]
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hab : 0 < b - a ^ 2 := naiveA_sq_lt_naiveB K ξ₀ ξ₁ hlam_pos hμ
  have hfactor : ∀ t : ℝ,
      Real.sqrt (naiveLambda ξ₀ ξ₁ +
        ∑ j : Fin m, ((ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ((1 - t) • ξ₀ + t • ξ₁)) ^ 2) =
      c * Real.sqrt (t ^ 2 + 2 * a * t + b) := fun t ↦ by
    rw [naiveApproxDist_integrand_eq]; dsimp [a, b, c, naiveA, naiveB, naiveC]
    rw [← Real.sqrt_mul (le_of_lt hμ)]; congr 1
    have hne : naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ ≠ 0 := ne_of_gt hμ
    field_simp; ring
  rw [naiveApproxDist_def]; simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul, integral_sqrt_quad_eq hab]

/-- When $\mu_{i00} + \mu_{i11} - 2\mu_{i01} = 0$, every $\kappa_{ij1} = \kappa_{ij0}$. -/
theorem naiveKappa₁_eq_naiveKappa₀_of_quadCoeff_eq_zero {d m : ℕ}
    (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ)
    (hμ : naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ = 0) (j : Fin m) :
    naiveKappa₁ K ξ₀ ξ₁ j = naiveKappa₀ K ξ₀ ξ₁ j := by
  rw [naiveMu_quadCoeff_eq_sum_sq] at hμ
  have h0 : (naiveKappa₁ K ξ₀ ξ₁ j - naiveKappa₀ K ξ₀ ξ₁ j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hμ j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- When $\mu_{i00} + \mu_{i11} - 2\mu_{i01} = 0$, automatically $\mu_{i01} = \mu_{i00}$. -/
theorem naiveMu01_eq_naiveMu00_of_quadCoeff_eq_zero {d m : ℕ}
    (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ)
    (hμ : naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ = 0) :
    naiveMu₀₁ K ξ₀ ξ₁ = naiveMu₀₀ K ξ₀ ξ₁ := by
  simp only [naiveMu₀₁_def, naiveMu₀₀_def, sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [naiveKappa₁_eq_naiveKappa₀_of_quadCoeff_eq_zero K ξ₀ ξ₁ hμ j]

/-- **Claim 7(b)** (`\label{clm:naive_approx_dist}`, repaired closed form, `ex_supplement.tex`
lines 920–924 and 946–951): when $\mu_{i00} + \mu_{i11} - 2\mu_{i01} = 0$, the integrand is
constant and $\tilde{d}_i(\vec{\xi}_0, \vec{\xi}_1) = \sqrt{\lambda + \mu_{i00}}$. -/
theorem naiveApproxDist_eq_sqrt_of_quadCoeff_eq_zero {d m : ℕ}
    (K : Fin m → Matrix (Fin d) (Fin d) ℝ) (ξ₀ ξ₁ : Fin d → ℝ)
    (hμ : naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ = 0) :
    naiveApproxDist K ξ₀ ξ₁ = Real.sqrt (naiveLambda ξ₀ ξ₁ + naiveMu₀₀ K ξ₀ ξ₁) := by
  have h01 : naiveMu₀₁ K ξ₀ ξ₁ - naiveMu₀₀ K ξ₀ ξ₁ = 0 :=
    sub_eq_zero.mpr (naiveMu01_eq_naiveMu00_of_quadCoeff_eq_zero K ξ₀ ξ₁ hμ)
  rw [naiveApproxDist_def]
  have hconst : ∀ t : ℝ,
      Real.sqrt (naiveLambda ξ₀ ξ₁ +
        ∑ j : Fin m, ((ξ₁ - ξ₀) ⬝ᵥ (K j).mulVec ((1 - t) • ξ₀ + t • ξ₁)) ^ 2) =
      Real.sqrt (naiveLambda ξ₀ ξ₁ + naiveMu₀₀ K ξ₀ ξ₁) := fun t ↦ by
    rw [naiveApproxDist_integrand_eq, hμ, h01]; ring_nf
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Auxiliary 1D calculus identity (`ex_supplement.tex` lines 948–950): for $\beta \neq 0$,
$0 \le \alpha$, and $0 \le \alpha + 2\beta$,
$\int_0^1 \sqrt{\alpha + 2\beta t}\,dt =
\frac{1}{3\beta}\left((\alpha + 2\beta)^{3/2} - \alpha^{3/2}\right)$. -/
theorem integral_sqrt_affine_eq {α β : ℝ} (hβ : β ≠ 0) (hα : 0 ≤ α) (hαβ : 0 ≤ α + 2 * β) :
    (∫ t in (0 : ℝ)..1, Real.sqrt (α + 2 * β * t)) =
      (1 / (3 * β)) * ((α + 2 * β) ^ (3 / 2 : ℝ) - α ^ (3 / 2 : ℝ)) := by
  have ht_nonneg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 ≤ α + 2 * β * t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hconv : α + 2 * β * t = (1 - t) * α + t * (α + 2 * β) := by ring
    rw [hconv]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hα) (mul_nonneg ht.1 hαβ)
  have ht_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < α + 2 * β * t := by
    intro t ht
    have hnn := ht_nonneg t
      ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ Set.Ioo_subset_Icc_self ht)
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hconv : (1 - t) * α + t * (α + 2 * β) = 0 := by linarith
    have h1 : 0 ≤ (1 - t) * α := mul_nonneg (sub_nonneg.mpr ht.2.le) hα
    have h2 : 0 ≤ t * (α + 2 * β) := mul_nonneg ht.1.le hαβ
    have hα0 : α = 0 :=
      (mul_eq_zero.mp (by linarith : (1 - t) * α = 0)).resolve_left (sub_pos.mpr ht.2).ne'
    have hαβ0 : α + 2 * β = 0 :=
      (mul_eq_zero.mp (by linarith : t * (α + 2 * β) = 0)).resolve_left ht.1.ne'
    exact hβ (by linarith)
  have h_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 / (3 * β)) * (α + 2 * β * x) ^ (3 / 2 : ℝ))
        (Real.sqrt (α + 2 * β * t)) t := fun t ht ↦ by
    have ht_p : 0 < α + 2 * β * t := ht_pos t ht
    have hlin : HasDerivAt (fun x : ℝ ↦ α + 2 * β * x) (2 * β) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * β)).const_add α
    have hrpow :=
      (hlin.rpow (hasDerivAt_const t (3 / 2 : ℝ)) ht_p).const_mul (1 / (3 * β))
    convert hrpow using 1
    have h_half : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [zero_mul, zero_mul, add_zero, h_half, ← Real.sqrt_eq_rpow]
    field_simp
  have hcontF :
      ContinuousOn (fun x : ℝ ↦ (1 / (3 * β)) * (α + 2 * β * x) ^ (3 / 2 : ℝ))
        (Set.Icc (0 : ℝ) 1) := by
    have h_eq : Set.EqOn (fun x : ℝ ↦ (1 / (3 * β)) * (α + 2 * β * x) ^ (3 / 2 : ℝ))
        (fun x : ℝ ↦
          (1 / (3 * β)) * (((α + 2 * β * x).toNNReal ^ (3 / 2 : ℝ) : NNReal) : ℝ))
        (Set.Icc (0 : ℝ) 1) := by
      intro x hx
      dsimp only
      have hx_nn : 0 ≤ α + 2 * β * x :=
        ht_nonneg x ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hx)
      rw [NNReal.coe_rpow, Real.coe_toNNReal _ hx_nn]
    refine ContinuousOn.congr ?_ h_eq
    refine Continuous.continuousOn ?_
    exact continuous_const.mul (NNReal.continuous_coe.comp
      ((NNReal.continuous_rpow_const (by norm_num)).comp
        (continuous_real_toNNReal.comp (by fun_prop))))
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (α + 2 * β * t))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have h_eq : Set.EqOn (fun t : ℝ ↦ Real.sqrt (α + 2 * β * t))
        (fun t : ℝ ↦ ((NNReal.sqrt (α + 2 * β * t).toNNReal : NNReal) : ℝ))
        (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      dsimp only
      rw [Real.coe_sqrt, Real.coe_toNNReal _ (ht_nonneg t ht)]
    refine ContinuousOn.congr ?_ h_eq
    exact Continuous.continuousOn (NNReal.continuous_coe.comp
      (NNReal.continuous_sqrt.comp (continuous_real_toNNReal.comp (by fun_prop))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcontF h_deriv hint]
  ring_nf

/-- **Erratum counterexample for Claim G.3(a)** (`ex_supplement.tex` lines 916–918, 940–944):
for $d = m = 1, K_0 = (1), \vec{\xi}_0 = (1), \vec{\xi}_1 = (4)$, the unedited discriminant is
$b_i - a_i = -1/9 < 0$, whereas the true discriminant is $b_i - a_i^2 = 1/9 > 0$. -/
theorem claim_g3a_paper_discriminant_neg_counterexample :
    let K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let ξ₀ : Fin 1 → ℝ := ![1]
    let ξ₁ : Fin 1 → ℝ := ![4]
    naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ = 81 ∧
    naiveA K ξ₀ ξ₁ = 1 / 3 ∧ naiveB K ξ₀ ξ₁ = 2 / 9 ∧
    naiveB K ξ₀ ξ₁ - (naiveA K ξ₀ ξ₁) ^ 2 = 1 / 9 ∧
    naiveB K ξ₀ ξ₁ - naiveA K ξ₀ ξ₁ = -1 / 9 := by
  dsimp only
  have hκ0 : naiveKappa₀ (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ![1] ![4] 0 = 3 := by
    simp [naiveKappa₀_def, dotProduct, Matrix.one_mulVec]; norm_num
  have hκ1 : naiveKappa₁ (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ![1] ![4] 0 = 12 := by
    simp [naiveKappa₁_def, dotProduct, Matrix.one_mulVec]; norm_num
  have hlam : naiveLambda (![1] : Fin 1 → ℝ) ![4] = 9 := by
    simp [naiveLambda_def, dotProduct]; norm_num
  have hμ00 : naiveMu₀₀ (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ![1] ![4] = 9 := by
    simp [naiveMu₀₀_def, hκ0]; norm_num
  have hμ01 : naiveMu₀₁ (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ![1] ![4] = 36 := by
    simp [naiveMu₀₁_def, hκ0, hκ1]; norm_num
  have hμ11 : naiveMu₁₁ (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ![1] ![4] = 144 := by
    simp [naiveMu₁₁_def, hκ1]; norm_num
  simp only [naiveA_def, naiveB_def, hlam, hμ00, hμ01, hμ11]; norm_num

/-- **Erratum counterexample for Claim G.3(b)** (`ex_supplement.tex` lines 920–924, 946–951):
for $K = 0, \vec{\xi}_0 = (0), \vec{\xi}_1 = (1)$, the Case (b) hypothesis holds and the printed
denominator $3(\mu_{i01} - \mu_{i00}) = 0$, while $\tilde{d}_i(\vec{\xi}_0, \vec{\xi}_1) = 1$. -/
theorem claim_g3b_paper_div_by_zero_counterexample :
    let K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let ξ₀ : Fin 1 → ℝ := ![0]
    let ξ₁ : Fin 1 → ℝ := ![1]
    naiveMu₀₀ K ξ₀ ξ₁ + naiveMu₁₁ K ξ₀ ξ₁ - 2 * naiveMu₀₁ K ξ₀ ξ₁ = 0 ∧
    naiveMu₀₁ K ξ₀ ξ₁ - naiveMu₀₀ K ξ₀ ξ₁ = 0 ∧
    naiveApproxDist K ξ₀ ξ₁ = 1 := by
  dsimp only
  have h00 : naiveMu₀₀ (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) ![0] ![1] = 0 := by
    simp [naiveMu₀₀_def, naiveKappa₀_def]
  have h01 : naiveMu₀₁ (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) ![0] ![1] = 0 := by
    simp [naiveMu₀₁_def, naiveKappa₀_def]
  have h11 : naiveMu₁₁ (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) ![0] ![1] = 0 := by
    simp [naiveMu₁₁_def, naiveKappa₁_def]
  have hμ :
      naiveMu₀₀ (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) ![0] ![1] +
      naiveMu₁₁ (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) ![0] ![1] -
      2 * naiveMu₀₁ (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) ![0] ![1] = 0 := by
    rw [h00, h01, h11]; ring
  refine ⟨hμ, by rw [h01, h00, sub_self], ?_⟩
  rw [naiveApproxDist_eq_sqrt_of_quadCoeff_eq_zero _ _ _ hμ, h00, add_zero]
  simp [naiveLambda_def, dotProduct]

/-! ### 2. Dense Nearest-Neighbor Subgraph (Algorithm 6) -/

/-- Evenly spaced 1D coordinate sample set $S_i = \{n\delta \mid n \in \mathbb{Z} \cap
(-r_i/\delta, r_i/\delta)\}$ in Algorithm 6 (`alg:dense_graph`, `ex_article.tex` line 615). -/
def chartGrid1D (r δ : ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℤ, -r / δ < (n : ℝ) ∧ (n : ℝ) < r / δ ∧ x = (n : ℝ) * δ}

lemma mem_chartGrid1D_iff (r δ x : ℝ) :
    x ∈ chartGrid1D r δ ↔
      ∃ n : ℤ, -r / δ < (n : ℝ) ∧ (n : ℝ) < r / δ ∧ x = (n : ℝ) * δ := Iff.rfl

/-- Each 1D coordinate grid `chartGrid1D r δ` in Algorithm 6 is finite. -/
theorem finite_chartGrid1D (r δ : ℝ) : (chartGrid1D r δ).Finite := by
  let lo : ℤ := ⌊-r / δ⌋
  let hi : ℤ := ⌈r / δ⌉
  have hsub : {n : ℤ | -r / δ < (n : ℝ) ∧ (n : ℝ) < r / δ} ⊆ Icc lo hi := by
    intro n hn
    exact ⟨le_of_lt (Int.floor_lt.mpr hn.1), le_of_lt (Int.lt_ceil.mpr hn.2)⟩
  have hfinZ : {n : ℤ | -r / δ < (n : ℝ) ∧ (n : ℝ) < r / δ}.Finite :=
    (Set.finite_Icc lo hi).subset hsub
  have himg : chartGrid1D r δ = (fun n : ℤ ↦ (n : ℝ) * δ) ''
      {n : ℤ | -r / δ < (n : ℝ) ∧ (n : ℝ) < r / δ} := by
    ext x
    simp only [mem_chartGrid1D_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨n, h1, h2, rfl⟩; exact ⟨n, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; exact ⟨n, h1, h2, rfl⟩
  rw [himg]
  exact hfinZ.image _

/-- Ambient vertex set `V` of densely sampled points from the approximate atlas graph in
Algorithm 6 (`alg:dense_graph`, `ex_article.tex` lines 613–622). -/
noncomputable def denseChartVertices {D d m k : ℕ}
    (M : Fin k → Matrix (Fin D) (Fin m) ℝ)
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Fin k → Matrix (Fin D) (Fin d) ℝ)
    (c : Fin k → Fin D → ℝ) (r : Fin k → ℝ)
    (f : Fin k → (Fin D → ℝ) → ℝ) (δ : ℝ) : Set (Fin D → ℝ) :=
  {x : Fin D → ℝ | ∃ i : Fin k, ∃ ξ : Fin d → ℝ,
    (∀ j : Fin d, ξ j ∈ chartGrid1D (r i) δ) ∧
      x = quadChartApprox (M i) (K i) (L i) (c i) ξ ∧ f i x < 0}

lemma mem_denseChartVertices_iff {D d m k : ℕ}
    (M : Fin k → Matrix (Fin D) (Fin m) ℝ)
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Fin k → Matrix (Fin D) (Fin d) ℝ)
    (c : Fin k → Fin D → ℝ) (r : Fin k → ℝ)
    (f : Fin k → (Fin D → ℝ) → ℝ) (δ : ℝ) (x : Fin D → ℝ) :
    x ∈ denseChartVertices M K L c r f δ ↔
      ∃ i : Fin k, ∃ ξ : Fin d → ℝ,
        (∀ j : Fin d, ξ j ∈ chartGrid1D (r i) δ) ∧
          x = quadChartApprox (M i) (K i) (L i) (c i) ξ ∧ f i x < 0 := Iff.rfl

/-- The unweighted $\epsilon$-nearest-neighbor `SimpleGraph` $G_{\mathrm{NN}} = (V, E)$ on a
vertex set $V \subseteq \mathbb{R}^D$ (Algorithm 6, `ex_article.tex` lines 623–634). -/
noncomputable def denseSubgraphSimpleGraph {D : ℕ} (V : Set (Fin D → ℝ)) (ε : ℝ) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ Real.sqrt ((u.1 - v.1) ⬝ᵥ (u.1 - v.1)) < ε
  symm := ⟨fun u v h ↦ by
    have hdot : (v.1 - u.1) ⬝ᵥ (v.1 - u.1) = (u.1 - v.1) ⬝ᵥ (u.1 - v.1) := by
      rw [← neg_sub u.1 v.1, dotProduct_neg, neg_dotProduct, neg_neg]
    exact ⟨h.1.symm, hdot ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma denseSubgraphSimpleGraph_adj {D : ℕ} (V : Set (Fin D → ℝ)) (ε : ℝ) (u v : V) :
    (denseSubgraphSimpleGraph V ε).Adj u v ↔
      u ≠ v ∧ Real.sqrt ((u.1 - v.1) ⬝ᵥ (u.1 - v.1)) < ε := Iff.rfl

/-! ### 3. Approximate Riemannian Logarithm (Algorithm 7) -/

/-- State `(ξ', ξ_dq, i_dq)` maintained during the reverse path fold of Algorithm 7
(`alg:riem_log`, `ex_article.tex` lines 671–692). -/
structure RiemLogState (d k : ℕ) where
  /-- Cumulative approximate logarithm vector $\vec{\xi}'$. -/
  accum : Fin d → ℝ
  /-- Next dequeue coordinate $\vec{\xi}_{\mathrm{dq}}$ in chart `chartIdx`. -/
  dq : Fin d → ℝ
  /-- Current chart index $i_{\mathrm{dq}}$. -/
  chartIdx : Fin k

/-- Single edge step of Algorithm 7 (`alg:riem_log`, `ex_article.tex` lines 675–692), pulling back
across chart boundaries when `step.1 ≠ state.chartIdx`. -/
noncomputable def approxRiemLogStep {D d m k : ℕ}
    (M : Fin k → Matrix (Fin D) (Fin m) ℝ)
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Fin k → Matrix (Fin D) (Fin d) ℝ)
    (c : Fin k → Fin D → ℝ)
    (step : Fin k × (Fin d → ℝ)) (state : RiemLogState d k) : RiemLogState d k :=
  let iNext := step.1
  let ξNext := step.2
  if state.chartIdx = iNext then
    { accum := state.accum + (state.dq - ξNext), dq := ξNext, chartIdx := iNext }
  else
    let dq_proj := approxTransitionMap (M state.chartIdx) (K state.chartIdx)
      (L state.chartIdx) (c state.chartIdx) (L iNext) (c iNext) state.dq
    let acc_proj := (L iNext)ᵀ.mulVec (quadChartApproxFDeriv (M state.chartIdx) (K state.chartIdx)
      (L state.chartIdx) state.dq state.accum)
    { accum := acc_proj + (dq_proj - ξNext), dq := ξNext, chartIdx := iNext }

lemma approxRiemLogStep_same {D d m k : ℕ}
    (M : Fin k → Matrix (Fin D) (Fin m) ℝ)
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Fin k → Matrix (Fin D) (Fin d) ℝ)
    (c : Fin k → Fin D → ℝ)
    (i : Fin k) (ξNext : Fin d → ℝ) (acc dq : Fin d → ℝ) :
    approxRiemLogStep M K L c (i, ξNext) ⟨acc, dq, i⟩ = ⟨acc + (dq - ξNext), ξNext, i⟩ := by
  simp [approxRiemLogStep]

/-- Full Algorithm 7 (`alg:riem_log`, `ex_article.tex` lines 671–694) approximate Riemannian
logarithm along a reverse path `path` from $\vec{\xi}^*$ in chart $i^*$ back to basepoint
$\vec{\xi}$ in chart $i$. -/
noncomputable def approxRiemLogPath {D d m k : ℕ}
    (M : Fin k → Matrix (Fin D) (Fin m) ℝ)
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Fin k → Matrix (Fin D) (Fin d) ℝ)
    (c : Fin k → Fin D → ℝ)
    (iStar : Fin k) (ξStar : Fin d → ℝ)
    (path : List (Fin k × (Fin d → ℝ))) (ξ : Fin d → ℝ) : Fin d → ℝ :=
  let finalState := path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
    ⟨0, ξStar, iStar⟩
  finalState.accum + (finalState.dq - ξ)

lemma approxRiemLogPath_def {D d m k : ℕ}
    (M : Fin k → Matrix (Fin D) (Fin m) ℝ)
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Fin k → Matrix (Fin D) (Fin d) ℝ)
    (c : Fin k → Fin D → ℝ)
    (iStar : Fin k) (ξStar : Fin d → ℝ)
    (path : List (Fin k × (Fin d → ℝ))) (ξ : Fin d → ℝ) :
    approxRiemLogPath M K L c iStar ξStar path ξ =
      let finalState := path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
        ⟨0, ξStar, iStar⟩
      finalState.accum + (finalState.dq - ξ) := by rfl

private lemma foldl_approxRiemLogStep_sameChart {D d m k : ℕ}
    (M : Fin k → Matrix (Fin D) (Fin m) ℝ)
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Fin k → Matrix (Fin D) (Fin d) ℝ)
    (c : Fin k → Fin D → ℝ) (i : Fin k)
    (path : List (Fin k × (Fin d → ℝ)))
    (hpath : ∀ p ∈ path, p.1 = i) (st : RiemLogState d k) (hst : st.chartIdx = i) :
    let out := path.foldl (fun s step ↦ approxRiemLogStep M K L c step s) st
    out.chartIdx = i ∧ out.accum + out.dq = st.accum + st.dq := by
  induction path generalizing st with
  | nil => exact ⟨hst, rfl⟩
  | cons hd tl ih =>
    have hhd : hd.1 = i := hpath hd List.mem_cons_self
    have htl : ∀ p ∈ tl, p.1 = i := fun p hp ↦ hpath p (List.mem_cons_of_mem hd hp)
    rcases st with ⟨acc, dq, idx⟩
    dsimp only at hst
    subst hst
    have hstep : approxRiemLogStep M K L c hd ⟨acc, dq, idx⟩ =
        ⟨acc + (dq - hd.2), hd.2, idx⟩ := by
      rw [← hhd]; exact approxRiemLogStep_same M K L c hd.1 hd.2 acc dq
    rw [List.foldl_cons, hstep]
    have hih := ih htl ⟨acc + (dq - hd.2), hd.2, idx⟩ rfl
    refine ⟨hih.1, ?_⟩
    rw [hih.2]
    dsimp only
    abel

/-- Telescoping exactness of Algorithm 7 within a single chart (`ex_article.tex` lines 675–699):
whenever all vertices of the path lie in chart $i$, `approxRiemLogPath` collapses to the
quasi-Euclidean retraction logarithm
$\vec{\xi}^* - \vec{\xi} = \mathbf{Log}^{\mathbf{Ret}}_{\vec{\xi}}(\vec{\xi}^*)$. -/
theorem approxRiemLogPath_sameChart_eq_quasiEuclideanLog {D d m k : ℕ}
    (M : Fin k → Matrix (Fin D) (Fin m) ℝ)
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Fin k → Matrix (Fin D) (Fin d) ℝ)
    (c : Fin k → Fin D → ℝ) (i : Fin k) (ξStar ξ : Fin d → ℝ)
    (path : List (Fin k × (Fin d → ℝ))) (hpath : ∀ p ∈ path, p.1 = i) :
    approxRiemLogPath M K L c i ξStar path ξ = quasiEuclideanLog ξ ξStar := by
  rw [approxRiemLogPath_def, quasiEuclideanLog_apply]
  have hfold := foldl_approxRiemLogStep_sameChart M K L c i path hpath ⟨0, ξStar, i⟩ rfl
  dsimp only at hfold
  calc
    (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st) ⟨0, ξStar, i⟩).accum +
        ((path.foldl (fun st step ↦ approxRiemLogStep M K L c step st) ⟨0, ξStar, i⟩).dq - ξ)
      = ((path.foldl (fun st step ↦ approxRiemLogStep M K L c step st) ⟨0, ξStar, i⟩).accum +
          (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st) ⟨0, ξStar, i⟩).dq) - ξ := by
        abel
    _ = (0 + ξStar) - ξ := by rw [hfold.2]
    _ = ξStar - ξ := by rw [zero_add]

private lemma approxRiemLogStep_flat_shifted {d m k : ℕ}
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (c : Fin k → Fin d → ℝ) (step : Fin k × (Fin d → ℝ)) (st : RiemLogState d k) :
    let M : Fin k → Matrix (Fin d) (Fin m) ℝ := fun _ ↦ 0
    let L : Fin k → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1
    let st' := approxRiemLogStep M K L c step st
    st'.chartIdx = step.1 ∧
      st'.accum + st'.dq + c st'.chartIdx = st.accum + st.dq + c st.chartIdx := by
  intro M L st'
  have hchart : st'.chartIdx = step.1 := by
    dsimp only [st', approxRiemLogStep]
    split_ifs <;> rfl
  refine ⟨hchart, ?_⟩
  dsimp only [st', approxRiemLogStep]
  by_cases h : st.chartIdx = step.1
  · simp only [h, ↓reduceIte]
    rw [← h]
    abel
  · simp only [h, ↓reduceIte, approxTransitionMap_def, quadChartApprox_def,
      quadChartApproxFDeriv_apply, M, L, Matrix.zero_mul, Matrix.zero_mulVec, smul_zero, zero_add,
      Matrix.transpose_one, Matrix.one_mulVec]
    abel

private lemma foldl_approxRiemLogStep_flat_shifted {d m k : ℕ}
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (c : Fin k → Fin d → ℝ) (path : List (Fin k × (Fin d → ℝ))) (st : RiemLogState d k) :
    let M : Fin k → Matrix (Fin d) (Fin m) ℝ := fun _ ↦ 0
    let L : Fin k → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1
    let out := path.foldl (fun s step ↦ approxRiemLogStep M K L c step s) st
    out.chartIdx = (path.getLast?.map Prod.fst).getD st.chartIdx ∧
      out.accum + out.dq + c out.chartIdx = st.accum + st.dq + c st.chartIdx := by
  intro M L
  induction path generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    have hstep := approxRiemLogStep_flat_shifted K c hd st
    dsimp only at hstep
    rw [List.foldl_cons]
    have hih := ih (approxRiemLogStep M K L c hd st)
    refine ⟨?_, ?_⟩
    · rw [hih.1, hstep.1]
      cases tl with
      | nil => rfl
      | cons hd₂ tl₂ =>
        change (Option.map Prod.fst (hd₂ :: tl₂).getLast?).getD hd.1 =
          (Option.map Prod.fst (hd₂ :: tl₂).getLast?).getD st.chartIdx
        obtain ⟨q, hq⟩ : ∃ q, (hd₂ :: tl₂).getLast? = some q :=
          Option.isSome_iff_exists.mp (by simp)
        rw [hq]
        rfl
    · rw [hih.2, hstep.2]

/-- **Exact cross-chart Euclidean invariance of repaired Algorithm 7** (`alg:riem_log`,
`ex_article.tex` lines 671–694): on any flat atlas ($D = d$, $M_j = 0$, $L_j = I_d$) with
arbitrary shifted chart centers $\vec{c}_j$, `approxRiemLogPath` across arbitrarily many chart
hops recovers the exact ambient Euclidean displacement $\vec{x}^* - \vec{x}$. -/
theorem approxRiemLogPath_flat_shifted_eq {d m k : ℕ}
    (K : Fin k → Matrix (Fin m) (Fin d × Fin d) ℝ)
    (c : Fin k → Fin d → ℝ) (iStar i : Fin k) (ξStar ξ : Fin d → ℝ)
    (path : List (Fin k × (Fin d → ℝ)))
    (hlast : (path.getLast?.map Prod.fst).getD iStar = i) :
    let M : Fin k → Matrix (Fin d) (Fin m) ℝ := fun _ ↦ 0
    let L : Fin k → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1
    approxRiemLogPath M K L c iStar ξStar path ξ =
      quadChartApprox (M iStar) (K iStar) (L iStar) (c iStar) ξStar -
        quadChartApprox (M i) (K i) (L i) (c i) ξ := by
  intro M L
  rw [approxRiemLogPath_def]
  have hfold := foldl_approxRiemLogStep_flat_shifted K c path ⟨0, ξStar, iStar⟩
  dsimp only at hfold
  have hchart : (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
      ⟨0, ξStar, iStar⟩).chartIdx = i := hfold.1.trans hlast
  have hsum : (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
      ⟨0, ξStar, iStar⟩).accum +
      (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
        ⟨0, ξStar, iStar⟩).dq + c i = ξStar + c iStar := by
    dsimp only [M, L] at hchart ⊢
    rw [← hchart]
    simpa [zero_add] using hfold.2
  have hrhs : quadChartApprox (M iStar) (K iStar) (L iStar) (c iStar) ξStar -
      quadChartApprox (M i) (K i) (L i) (c i) ξ = (ξStar + c iStar) - (ξ + c i) := by
    simp [quadChartApprox_def, M, L]
  rw [hrhs]
  have hsum' : (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
      ⟨0, ξStar, iStar⟩).accum +
      (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
        ⟨0, ξStar, iStar⟩).dq = ξStar + c iStar - c i :=
    eq_sub_iff_add_eq.mpr hsum
  calc
    (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
        ⟨0, ξStar, iStar⟩).accum +
        ((path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
          ⟨0, ξStar, iStar⟩).dq - ξ)
      = ((path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
            ⟨0, ξStar, iStar⟩).accum +
          (path.foldl (fun st step ↦ approxRiemLogStep M K L c step st)
            ⟨0, ξStar, iStar⟩).dq) - ξ := by
        abel
    _ = (ξStar + c iStar - c i) - ξ := by rw [hsum']
    _ = (ξStar + c iStar) - (ξ + c i) := by abel

/-- **Erratum counterexample for Algorithm 7 line 664** (`ex_article.tex`, `arXiv:2501.12678v1`):
evaluating chart $i^*$ at the basepoint $\vec{\xi}$ instead of $\vec{\xi}^*$ computes
$\vec{x} = (0)$ rather than $\vec{x}^* = (1)$. -/
theorem alg7_line664_lookup_ne :
    let M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let K : Fin 1 → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ 0
    let L : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let c : Fin 1 → Fin 1 → ℝ := fun _ ↦ 0
    let iStar : Fin 1 := 0
    let ξ : Fin 1 → ℝ := ![0]
    let ξStar : Fin 1 → ℝ := ![1]
    quadChartApprox (M iStar) (K iStar) (L iStar) (c iStar) ξ = ![0] ∧
      quadChartApprox (M iStar) (K iStar) (L iStar) (c iStar) ξStar = ![1] ∧
      quadChartApprox (M iStar) (K iStar) (L iStar) (c iStar) ξ ≠
        quadChartApprox (M iStar) (K iStar) (L iStar) (c iStar) ξStar := by
  dsimp only
  refine ⟨by simp [quadChartApprox_def], by simp [quadChartApprox_def], fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp [quadChartApprox_def] at h0

/-- **Erratum counterexample for Algorithm 7 line 684** (`ex_article.tex`, `arXiv:2501.12678v1`):
omitting $-\vec{c}_{\tilde{i}}$ when mapping $\vec{\xi}_{\mathrm{dq}}$ from chart $0$
(center $0$) to chart $1$ (center $1$) yields `![1]` instead of `![0]`, corrupting the
reconstructed Riemannian logarithm on a two-chart flat atlas. -/
theorem alg7_line684_omitted_center_ne :
    let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let K : Fin 2 → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ 0
    let L : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let c : Fin 2 → Fin 1 → ℝ := fun j ↦ if j = 0 then ![0] else ![1]
    let dq_printed := (L 1)ᵀ.mulVec (quadChartApprox (M 0) (K 0) (L 0) (c 0) ![1])
    let dq_true := approxTransitionMap (M 0) (K 0) (L 0) (c 0) (L 1) (c 1) ![1]
    dq_printed = ![1] ∧ dq_true = ![0] ∧ dq_printed ≠ dq_true ∧
      approxRiemLogPath M K L c 0 ![1] [(1, ![0])] ![0] = ![0] := by
  dsimp only
  have hp : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.mulVec
      (quadChartApprox (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (if (0 : Fin 2) = 0 then ![0] else ![1])
        ![1]) = ![1] := by
    ext i; fin_cases i; simp [quadChartApprox_def]
  have ht : approxTransitionMap (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1
      (if (0 : Fin 2) = 0 then ![0] else ![1]) 1 (if (1 : Fin 2) = 0 then ![0] else ![1])
      ![1] = ![0] := by
    ext i; fin_cases i; simp [approxTransitionMap_def, quadChartApprox_def]
  have hne : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.mulVec
      (quadChartApprox (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (if (0 : Fin 2) = 0 then ![0] else ![1])
        ![1]) ≠
      approxTransitionMap (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1
        (if (0 : Fin 2) = 0 then ![0] else ![1]) 1 (if (1 : Fin 2) = 0 then ![0] else ![1])
        ![1] := by
    rw [hp, ht]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hpath := approxRiemLogPath_flat_shifted_eq
    (fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
    (fun j : Fin 2 ↦ if j = 0 then ![0] else ![1]) 0 1 ![1] ![0] [(1, ![0])] rfl
  dsimp only at hpath
  simp only [quadChartApprox_def, Matrix.zero_mul, Matrix.zero_mulVec, smul_zero, zero_add,
    Matrix.one_mulVec, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hpath
  have h0 : (![1] + ![0] - (![0] + ![1]) : Fin 1 → ℝ) = ![0] := by
    ext i; fin_cases i; simp
  exact ⟨hp, ht, hne, hpath.trans h0⟩

/-- **Erratum counterexample for Algorithm 7 line 686** (`ex_article.tex`, `arXiv:2501.12678v1`):
applying the affine chart map `(L iNext)ᵀ * quadChartApprox ... accum` to transport the
cumulative tangent vector $\vec{\xi}' = 0$ from chart $0$ (center $1$) to chart $1$ (center $0$)
yields `![1] ≠ 0`, whereas differential vector transport via `quadChartApproxFDeriv` yields `0`
and preserves exact cross-chart Euclidean invariance. -/
theorem alg7_line686_affine_accum_ne :
    let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let K : Fin 2 → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ 0
    let L : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let c : Fin 2 → Fin 1 → ℝ := fun j ↦ if j = 0 then ![1] else ![0]
    let acc_printed := (L 1)ᵀ.mulVec (quadChartApprox (M 0) (K 0) (L 0) (c 0) ![0])
    let acc_true := (L 1)ᵀ.mulVec (quadChartApproxFDeriv (M 0) (K 0) (L 0) ![0] ![0])
    acc_printed = ![1] ∧ acc_true = ![0] ∧ acc_printed ≠ acc_true ∧
      approxRiemLogPath M K L c 0 ![0] [(1, ![0])] ![0] = ![1] := by
  dsimp only
  have hp : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.mulVec
      (quadChartApprox (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (if (0 : Fin 2) = 0 then ![1] else ![0])
        ![0]) = ![1] := by
    ext i; fin_cases i; simp [quadChartApprox_def]
  have ht : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.mulVec
      (quadChartApproxFDeriv (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ![0] ![0]) = ![0] := by
    ext i; fin_cases i; simp [quadChartApproxFDeriv_apply]
  have hne : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.mulVec
      (quadChartApprox (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (if (0 : Fin 2) = 0 then ![1] else ![0])
        ![0]) ≠
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.mulVec
        (quadChartApproxFDeriv (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ![0] ![0]) := by
    rw [hp, ht]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hpath := approxRiemLogPath_flat_shifted_eq
    (fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
    (fun j : Fin 2 ↦ if j = 0 then ![1] else ![0]) 0 1 ![0] ![0] [(1, ![0])] rfl
  dsimp only at hpath
  simp only [quadChartApprox_def, Matrix.zero_mul, Matrix.zero_mulVec, smul_zero, zero_add,
    Matrix.one_mulVec, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hpath
  have h1 : (![0] + ![1] - (![0] + ![0]) : Fin 1 → ℝ) = ![1] := by
    ext i; fin_cases i; simp
  exact ⟨hp, ht, hne, hpath.trans h1⟩

/-- **Erratum counterexample for Algorithm 7 line 690** (`ex_article.tex`, `arXiv:2501.12678v1`):
omitting $\vec{\xi}_{\mathrm{dq}} \gets \tilde{\xi}$ at the end of the `else` branch leaves
$\vec{\xi}_{\mathrm{dq}}$ stale at the mapped previous coordinate `![0]` instead of advancing to
`![2]`, yielding `![-3]` rather than the true flat displacement `![-1]`. -/
theorem alg7_line690_missing_dq_update_ne :
    let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let K : Fin 2 → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ 0
    let L : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let c : Fin 2 → Fin 1 → ℝ := fun _ ↦ 0
    let st₁ := approxRiemLogStep M K L c (1, ![2]) ⟨![0], ![0], 0⟩
    let st₁_printed : RiemLogState 1 2 :=
      { st₁ with dq := approxTransitionMap (M 0) (K 0) (L 0) (c 0) (L 1) (c 1) ![0] }
    let st₂_printed := approxRiemLogStep M K L c (1, ![1]) st₁_printed
    let out_printed := st₂_printed.accum + (st₂_printed.dq - ![1])
    let out_true := approxRiemLogPath M K L c 0 ![0] [(1, ![2]), (1, ![1])] ![1]
    out_printed = ![(-3 : ℝ)] ∧ out_true = ![(-1 : ℝ)] ∧ out_printed ≠ out_true := by
  dsimp only
  have hp :
      let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
      let K : Fin 2 → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ 0
      let L : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
      let c : Fin 2 → Fin 1 → ℝ := fun _ ↦ 0
      let st₁ := approxRiemLogStep M K L c (1, ![2]) ⟨![0], ![0], 0⟩
      let st₁_printed : RiemLogState 1 2 :=
        { st₁ with dq := approxTransitionMap (M 0) (K 0) (L 0) (c 0) (L 1) (c 1) ![0] }
      let st₂_printed := approxRiemLogStep M K L c (1, ![1]) st₁_printed
      st₂_printed.accum + (st₂_printed.dq - ![1]) = ![(-3 : ℝ)] := by
    ext i; fin_cases i
    simp [approxRiemLogStep, approxTransitionMap_def, quadChartApprox_def,
      quadChartApproxFDeriv_apply]
    norm_num
  have ht :
      approxRiemLogPath (fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
        (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 2 ↦ (0 : Fin 1 → ℝ)) 0 ![0] [(1, ![2]), (1, ![1])] ![1] = ![(-1 : ℝ)] := by
    have hpath := approxRiemLogPath_flat_shifted_eq
      (fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
      (fun _ : Fin 2 ↦ (0 : Fin 1 → ℝ)) 0 1 ![0] ![1] [(1, ![2]), (1, ![1])] rfl
    dsimp only at hpath
    rw [hpath]
    ext i; fin_cases i
    simp [quadChartApprox_def]
  have hne :
      (let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
      let K : Fin 2 → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ 0
      let L : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
      let c : Fin 2 → Fin 1 → ℝ := fun _ ↦ 0
      let st₁ := approxRiemLogStep M K L c (1, ![2]) ⟨![0], ![0], 0⟩
      let st₁_printed : RiemLogState 1 2 :=
        { st₁ with dq := approxTransitionMap (M 0) (K 0) (L 0) (c 0) (L 1) (c 1) ![0] }
      let st₂_printed := approxRiemLogStep M K L c (1, ![1]) st₁_printed
      st₂_printed.accum + (st₂_printed.dq - ![1])) ≠
        approxRiemLogPath (fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
          (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ : Fin 2 ↦ (0 : Fin 1 → ℝ)) 0 ![0] [(1, ![2]), (1, ![1])] ![1] := by
    rw [hp, ht]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  exact ⟨hp, ht, hne⟩

/-- **Erratum counterexample for Algorithm 7 line 693** (`ex_article.tex`, `arXiv:2501.12678v1`):
computing $\vec{\xi}' \gets \vec{\xi}' - \vec{\xi}$ after the loop omits
$+\,\vec{\xi}_{\mathrm{dq}}$, dropping the final edge from the last dequeued vertex `![1]` to
the basepoint `![0]` and returning `![1]` instead of `![2]`. -/
theorem alg7_line693_omitted_dq_ne :
    let M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let K : Fin 1 → Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ 0
    let L : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let c : Fin 1 → Fin 1 → ℝ := fun _ ↦ 0
    let finalState := [(0, (![1] : Fin 1 → ℝ))].foldl
      (fun st step ↦ approxRiemLogStep M K L c step st) ⟨0, ![2], 0⟩
    let out_printed := finalState.accum - ![0]
    let out_true := approxRiemLogPath M K L c 0 ![2] [(0, ![1])] ![0]
    out_printed = ![1] ∧ out_true = ![2] ∧ out_printed ≠ out_true := by
  dsimp only
  have hp : (([(0, (![1] : Fin 1 → ℝ))].foldl
      (fun st step ↦ approxRiemLogStep
        (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (0 : Fin 1 → ℝ)) step st) ⟨0, ![2], 0⟩).accum - ![0]) = ![1] := by
    ext i; fin_cases i
    simp [approxRiemLogStep]
    norm_num
  have ht : approxRiemLogPath
      (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
      (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 1 ↦ (0 : Fin 1 → ℝ)) 0 ![2] [(0, ![1])] ![0] = ![2] := by
    rw [approxRiemLogPath_sameChart_eq_quasiEuclideanLog _ _ _ _ 0 _ _ _ (by simp),
      quasiEuclideanLog_apply]
    ext i; fin_cases i; simp
  have hne : (([(0, (![1] : Fin 1 → ℝ))].foldl
      (fun st step ↦ approxRiemLogStep
        (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (0 : Fin 1 → ℝ)) step st) ⟨0, ![2], 0⟩).accum - ![0]) ≠
      approxRiemLogPath
        (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ (0 : Fin 1 → ℝ)) 0 ![2] [(0, ![1])] ![0] := by
    rw [hp, ht]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  exact ⟨hp, ht, hne⟩

end Papers.arxiv_2501_12678
