module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_07911.Defs
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2502_07911.ExamplesConvolution
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Iterated Gaussian Ornstein–Uhlenbeck Definitions, Riemann $L^4$ Approximation, and Gaussianity

This module formalizes the kernel and covariance definitions, Riemann-sum $L^2$/$L^4$ convergence,
and Gaussianity of both $S_t$ and $\widetilde{S}_t$ for the iterated Gaussian Ornstein–Uhlenbeck
processes in Subsection 4.5 of `arXiv:2502.07911v1` under standard Lean axioms.

## Main declarations

- **Kernels, covariances, and auxiliary processes**: `iteratedOUKernel`, `iteratedOUKernel_def`,
  `iteratedOUKernel_zero`, `iteratedOUFiniteCov`, `iteratedOUFiniteCov_def`, `iteratedOULimitCov`,
  `iteratedOULimitCov_def`, `iteratedOUTildeConv`, `iteratedOUTildeConv_def`,
  `pathwiseStochasticConv_eq_iteratedOUTildeConv_sub`, `riemannConv`, `riemannConv_def`.
- **Gaussianity and zero mean**: `hasGaussianLaw_pathwiseStochasticConv`,
  `hasGaussianLaw_iteratedOUTildeConv`.

## Source correspondence and errata

In `foup_arxiv.tex` (`arXiv:2502.07911v1`), Subsection 4.5
(lines 766–814):
- Integration by parts (line 792) carries a $-$ sign on the drift integral, giving $-$ signs on
  the two single-integral cross terms in `iteratedOUFiniteCov` and `iteratedOULimitCov`.
- For stationary $\mathcal{R}_D(s) = \mathbb{E}[D_s D_0^*]$, the change of variables $u = t - s$,
  $v = t - w$ gives $\mathcal{R}_D(v - u)$ in the double integral.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Kernels, Covariances, and Riemann Approximations -/

section IteratedKernel

variable {m : ℕ}

/-- Exponential drift kernel $K(u) = \Lambda e^{-\Lambda u} \in \mathbb{R}^{m \times m}$ for
iterated Ornstein–Uhlenbeck covariance formulas (`foup_arxiv.tex`, Subsection 4.5). -/
def iteratedOUKernel (Λ : Matrix (Fin m) (Fin m) ℝ) (u : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Λ * NormedSpace.exp (-u • Λ)

theorem iteratedOUKernel_def (Λ : Matrix (Fin m) (Fin m) ℝ) (u : ℝ) :
    iteratedOUKernel Λ u = Λ * NormedSpace.exp (-u • Λ) := by rfl

@[simp, grind =]
theorem iteratedOUKernel_zero (Λ : Matrix (Fin m) (Fin m) ℝ) : iteratedOUKernel Λ 0 = Λ := by
  simp [iteratedOUKernel]

/-- Finite-time covariance matrix $\Sigma_t$ of $\widetilde{S}_t = D_t - \int_0^t \Lambda
e^{-\Lambda(t-s)} D_s\,\mathrm{d}s$ (`foup_arxiv.tex`, Subsection 4.5, lines 802–803 with
repaired $-$ signs on the two single-integral cross terms and $\mathcal{R}_D(v - u)$ in the
double integral). -/
def iteratedOUFiniteCov (Λ : Matrix (Fin m) (Fin m) ℝ)
    (R : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦
    R 0 i j - (∫ u in (0 : ℝ)..t, (R u * (iteratedOUKernel Λ u)ᵀ) i j) -
      (∫ u in (0 : ℝ)..t, (iteratedOUKernel Λ u * R (-u)) i j) +
      ∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
        (iteratedOUKernel Λ u * R (v - u) * (iteratedOUKernel Λ v)ᵀ) i j

theorem iteratedOUFiniteCov_def (Λ : Matrix (Fin m) (Fin m) ℝ)
    (R : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    iteratedOUFiniteCov Λ R t = Matrix.of fun i j : Fin m ↦
      R 0 i j - (∫ u in (0 : ℝ)..t, (R u * (iteratedOUKernel Λ u)ᵀ) i j) -
        (∫ u in (0 : ℝ)..t, (iteratedOUKernel Λ u * R (-u)) i j) +
        ∫ v in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
          (iteratedOUKernel Λ u * R (v - u) * (iteratedOUKernel Λ v)ᵀ) i j := by rfl

/-- Limiting covariance matrix $\Sigma$ of the iterated Gaussian Ornstein–Uhlenbeck process
(`foup_arxiv.tex`, Proposition 4.5, lines 781–783 with repaired $-$ signs on the two
single-integral cross terms and $\mathcal{R}_D(v - u)$ in the double integral). -/
def iteratedOULimitCov (Λ : Matrix (Fin m) (Fin m) ℝ)
    (R : ℝ → Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦
    R 0 i j - (∫ u in Ioi (0 : ℝ), (R u * (iteratedOUKernel Λ u)ᵀ) i j) -
      (∫ u in Ioi (0 : ℝ), (iteratedOUKernel Λ u * R (-u)) i j) +
      ∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
        (iteratedOUKernel Λ u * R (v - u) * (iteratedOUKernel Λ v)ᵀ) i j

theorem iteratedOULimitCov_def (Λ : Matrix (Fin m) (Fin m) ℝ)
    (R : ℝ → Matrix (Fin m) (Fin m) ℝ) :
    iteratedOULimitCov Λ R = Matrix.of fun i j : Fin m ↦
      R 0 i j - (∫ u in Ioi (0 : ℝ), (R u * (iteratedOUKernel Λ u)ᵀ) i j) -
        (∫ u in Ioi (0 : ℝ), (iteratedOUKernel Λ u * R (-u)) i j) +
        ∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
          (iteratedOUKernel Λ u * R (v - u) * (iteratedOUKernel Λ v)ᵀ) i j := by rfl

/-- Truncated integration-by-parts process
$\widetilde{S}_t(\omega) = D_t(\omega) - \int_0^t \Lambda e^{-\Lambda(t-s)} D_s(\omega)\,\mathrm{d}s
= S_t(\omega) + e^{-\Lambda t} D_0(\omega)$ (`foup_arxiv.tex`, Subsection 4.5, line 796 with
repaired $-$ sign). -/
def iteratedOUTildeConv {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  D t ω - ∫ s in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
    (linearDriftFlow Λ (t - s) (D s ω))

theorem iteratedOUTildeConv_def {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) :
    iteratedOUTildeConv Λ D t ω =
      D t ω - ∫ s in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
        (linearDriftFlow Λ (t - s) (D s ω)) := by rfl

theorem pathwiseStochasticConv_eq_iteratedOUTildeConv_sub {Ω : Type*}
    (Λ : Matrix (Fin m) (Fin m) ℝ) (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) :
    pathwiseStochasticConv Λ D t ω =
      iteratedOUTildeConv Λ D t ω - linearDriftFlow Λ t (D 0 ω) := by
  rw [pathwiseStochasticConv_def, iteratedOUTildeConv_def]; abel

/-- Riemann-sum approximation of `pathwiseStochasticConv Λ D t ω` on $[0, t]$ using $N$ uniform
subintervals. -/
def riemannConv {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  D t ω - linearDriftFlow Λ t (D 0 ω) -
    ∑ k ∈ Finset.range N, (t / (N : ℝ)) •
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
        (linearDriftFlow Λ (t - (k : ℝ) * t / (N : ℝ)) (D ((k : ℝ) * t / (N : ℝ)) ω))

theorem riemannConv_def {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (N : ℕ) (ω : Ω) :
    riemannConv Λ D t N ω =
      D t ω - linearDriftFlow Λ t (D 0 ω) -
        ∑ k ∈ Finset.range N, (t / (N : ℝ)) •
          Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
            (linearDriftFlow Λ (t - (k : ℝ) * t / (N : ℝ)) (D ((k : ℝ) * t / (N : ℝ)) ω)) := by
  rfl

/-! ### 2. Kernel, Stationary Moment, and Riemann $L^4$ Helpers -/

lemma clm_linearDriftFlow_apply (Λ : Matrix (Fin m) (Fin m) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ (linearDriftFlow Λ u x) i =
      ∑ j : Fin m, iteratedOUKernel Λ u i j * x j := by
  rw [Matrix.ofLp_toEuclideanCLM, ofLp_linearDriftFlow, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, iteratedOUKernel_def]

lemma continuous_and_bound_iteratedOUKernel {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) :
    Continuous (iteratedOUKernel Λ) ∧
      ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ u : ℝ, 0 ≤ u → ∀ i j : Fin m,
        |iteratedOUKernel Λ u i j| ≤ C * Real.exp (-α * u) := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  let e (j : Fin m) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have heq (u : ℝ) (i j : Fin m) : iteratedOUKernel Λ u i j = A (linearDriftFlow Λ u (e j)) i := by
    rw [clm_linearDriftFlow_apply]; simp [e, Pi.single_apply]
  have hcont : Continuous (iteratedOUKernel Λ) := by
    change Continuous fun u i j ↦ iteratedOUKernel Λ u i j
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    simp_rw [heq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (A.continuous.comp ((continuous_linearDriftFlow Λ).comp
        (continuous_id.prodMk continuous_const)))
  obtain ⟨K, α, hK, hα, hdec⟩ := linearDriftFlow_exp_decay hΛ
  refine ⟨hcont, ‖A‖ * K, α, by positivity, hα, fun u hu i j ↦ ?_⟩
  rw [heq u i j, ← Real.norm_eq_abs]
  have hnorm_ej : ‖e j‖ ≤ 1 := by
    have hsq : ‖e j‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e, Pi.single_apply]
    nlinarith [norm_nonneg (e j)]
  calc ‖A (linearDriftFlow Λ u (e j)) i‖
      ≤ ‖A (linearDriftFlow Λ u (e j))‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖A‖ * ‖linearDriftFlow Λ u (e j)‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (K * Real.exp (-α * u) * ‖e j‖) :=
        mul_le_mul_of_nonneg_left (hdec u hu (e j)) (norm_nonneg A)
    _ ≤ ‖A‖ * (K * Real.exp (-α * u) * 1) := by gcongr
    _ = (‖A‖ * K) * Real.exp (-α * u) := by ring

lemma stationary_gaussian_coord_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j) :
    have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
    (∀ s : ℝ, ∀ i : Fin m,
      ∫ ω, D s ω i ∂P = 0 ∧ 0 ≤ R 0 i i ∧
      P.map (fun ω ↦ D s ω i) = gaussianReal 0 (R 0 i i).toNNReal ∧
      ∫ ω, (D s ω i) ^ 2 ∂P = R 0 i i ∧
      ∫ ω, (D s ω i) ^ 4 ∂P = ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 (R 0 i i).toNNReal) ∧
    (∀ s t : ℝ, ∀ i j : Fin m, R (s - t) i j = ∫ ω, D s ω i * D t ω j ∂P) := by
  have := hGP.isProbabilityMeasure
  have hmc (s : ℝ) (i : Fin m) : ∫ ω, D s ω i ∂P = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm
      (hGP.hasGaussianLaw_eval s).integrable
    exact h.trans (by rw [hmean s, map_zero])
  have hmem (s : ℝ) (i : Fin m) : MemLp (fun ω ↦ D s ω i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' ((hGP.hasGaussianLaw_eval s).memLp (by simp))
  have hR0_nn (s : ℝ) (i : Fin m) : 0 ≤ R 0 i i := by
    nth_rw 2 [← sub_self s]
    rw [← hcov s s i i, covariance_self (hmem s i).aemeasurable]
    exact variance_nonneg _ _
  refine ⟨fun s i ↦ ?_, fun s t i j ↦ ?_⟩
  · have hlaw : P.map (fun ω ↦ D s ω i) = gaussianReal 0 (R 0 i i).toNNReal := by
      have hg : HasGaussianLaw (fun ω ↦ D s ω i) P :=
        (hGP.hasGaussianLaw_eval s).map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)
      rw [hg.map_eq_gaussianReal, hmc s i, ← covariance_self (hmem s i).aemeasurable,
        hcov s s i i, sub_self]
    have hsq : ∫ ω, (D s ω i) ^ 2 ∂P = R 0 i i := by
      rw [← variance_of_integral_eq_zero (hmem s i).aemeasurable (hmc s i),
        ← covariance_self (hmem s i).aemeasurable, hcov s s i i, sub_self]
    have hq4 : ∫ ω, (D s ω i) ^ 4 ∂P = ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 (R 0 i i).toNNReal := by
      rw [← hlaw, integral_map (hmem s i).aemeasurable (by fun_prop)]
    exact ⟨hmc s i, hR0_nn s i, hlaw, hsq, hq4⟩
  · rw [← hcov s t i j, covariance_eq_sub (hmem s i) (hmem t j)]
    simp [hmc s i, hmc t j, Pi.mul_apply]

private lemma abs_le_min_add_sq_div {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    a ≤ min a K + a ^ 2 / K := by
  rcases le_or_gt a K with h | h
  · exact (min_eq_left h).symm.trans_le (le_add_of_nonneg_right (by positivity))
  · exact ((le_div_iff₀ hK).mpr (by nlinarith)).trans (le_add_of_nonneg_left (le_min ha hK.le))

private lemma tendsto_integral_of_tendsto_of_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf_nn : ∀ i ω, 0 ≤ f i ω) (hf_meas : ∀ i, AEStronglyMeasurable (f i) P)
    (hf_lim : ∀ ω, Tendsto (fun i ↦ f i ω) l (𝓝 0))
    (hf_sq : ∀ᶠ i in l, Integrable (fun ω ↦ f i ω ^ 2) P ∧ ∫ ω, f i ω ^ 2 ∂P ≤ M) :
    Tendsto (fun i ↦ ∫ ω, f i ω ∂P) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let K : ℝ := 2 * (M + 1) / ε
  have hK : 0 < K := by positivity
  have hmin_lim : Tendsto (fun i ↦ ∫ ω, min (f i ω) K ∂P) l (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (F := fun i ω ↦ min (f i ω) K)
      (f := fun _ ↦ 0) (fun _ ↦ K)
      (Eventually.of_forall fun i ↦ (hf_meas i).inf aestronglyMeasurable_const)
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf_nn i ω) hK.le)]; exact min_le_right _ _)
      (integrable_const K)
      (Eventually.of_forall fun ω ↦ by
        simpa only [min_eq_left hK.le] using (hf_lim ω).min (tendsto_const_nhds (x := K)))
  filter_upwards [hmin_lim.eventually (gt_mem_nhds (half_pos hε)), hf_sq] with i hmin hsq
  have hmin_int : Integrable (fun ω ↦ min (f i ω) K) P :=
    (integrable_const K).mono' ((hf_meas i).inf aestronglyMeasurable_const)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf_nn i ω) hK.le)]; exact min_le_right _ _)
  have hsq_int : Integrable (fun ω ↦ f i ω ^ 2 / K) P := hsq.1.div_const K
  have hf_int : Integrable (f i) P := (hmin_int.add hsq_int).mono' (hf_meas i)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn i ω)]
      exact abs_le_min_add_sq_div (hf_nn i ω) hK)
  have hdiv_le : ∫ ω, f i ω ^ 2 / K ∂P ≤ ε / 2 := by
    rw [integral_div, div_le_iff₀ hK]
    have hMK : M + 1 = K * (ε / 2) := by dsimp only [K]; field_simp [hε.ne']
    nlinarith [hsq.2]
  have hbd : ∫ ω, f i ω ∂P ≤ (∫ ω, min (f i ω) K ∂P) + ∫ ω, f i ω ^ 2 / K ∂P := by
    rw [← integral_add hmin_int hsq_int]
    exact integral_mono hf_int (hmin_int.add hsq_int) fun ω ↦ abs_le_min_add_sq_div (hf_nn i ω) hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hf_nn i))]
  linarith

lemma continuous_and_bounds_stationary_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j) :
    Continuous R ∧
      (∃ BR : ℝ, 0 ≤ BR ∧ ∀ s : ℝ, ∀ i j : Fin m, |R s i j| ≤ BR) ∧
      (∃ B4 : ℝ, 0 ≤ B4 ∧ ∀ s : ℝ, Integrable (fun ω ↦ ‖D s ω‖ ^ 4) P ∧
        ∫ ω, ‖D s ω‖ ^ 4 ∂P ≤ B4) := by
  have := hGP.isProbabilityMeasure
  obtain ⟨hc, hR_eq⟩ := stationary_gaussian_coord_props hGP hmean hcov
  have hmem2 (s : ℝ) (i : Fin m) : MemLp (fun ω ↦ D s ω i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' ((hGP.hasGaussianLaw_eval s).memLp (by simp))
  have hBR : ∀ s : ℝ, ∀ i j : Fin m, |R s i j| ≤ ∑ k : Fin m, R 0 k k := fun s i j ↦ by
    have hint_sq (r : ℝ) (k : Fin m) : Integrable (fun ω ↦ (D r ω k) ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hmem2 r k).integrable_norm_pow (by norm_num)
    rw [show R s i j = R (s - 0) i j by rw [sub_zero], hR_eq s 0 i j]
    calc |∫ ω, D s ω i * D 0 ω j ∂P|
        ≤ ∫ ω, |D s ω i * D 0 ω j| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((D s ω i) ^ 2 + (D 0 ω j) ^ 2) / 2 ∂P :=
          integral_mono ((hmem2 s i).integrable_mul (hmem2 0 j)).abs
            (((hint_sq s i).add (hint_sq 0 j)).div_const 2) fun ω ↦ by
              rcases le_total 0 (D s ω i * D 0 ω j) with h | h
              · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (D s ω i - D 0 ω j)]
              · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (D s ω i + D 0 ω j)]
      _ = (R 0 i i + R 0 j j) / 2 := by
          rw [integral_div, integral_add (hint_sq s i) (hint_sq 0 j),
            (hc s i).2.2.2.1, (hc 0 j).2.2.2.1]
      _ ≤ ∑ k : Fin m, R 0 k k := by
          have hi := Finset.single_le_sum (fun k _ ↦ (hc 0 k).2.1) (Finset.mem_univ i)
          have hj := Finset.single_le_sum (fun k _ ↦ (hc 0 k).2.1) (Finset.mem_univ j)
          linarith
  let C4 (i : Fin m) : ℝ := ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 (R 0 i i).toNNReal
  have hC4_nn (i : Fin m) : 0 ≤ C4 i := by
    dsimp only [C4]; rw [← (hc 0 i).2.2.2.2]; exact integral_nonneg fun ω ↦ by positivity
  have hint_c4 (s : ℝ) (i : Fin m) : Integrable (fun ω ↦ (D s ω i) ^ 4) P := by
    have hmem4 : MemLp (fun ω ↦ D s ω i) 4 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' ((hGP.hasGaussianLaw_eval s).memLp (by simp))
    simpa only [Real.norm_eq_abs, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]] using
      hmem4.integrable_norm_pow (by norm_num)
  have hB4 (s : ℝ) : Integrable (fun ω ↦ ‖D s ω‖ ^ 4) P ∧
      ∫ ω, ‖D s ω‖ ^ 4 ∂P ≤ (m : ℝ) * ∑ i : Fin m, C4 i := by
    have hint_norm : Integrable (fun ω ↦ ‖D s ω‖ ^ 4) P :=
      ((hGP.hasGaussianLaw_eval s).memLp (by simp)).integrable_norm_pow (by norm_num)
    have hpt (ω : Ω) : ‖D s ω‖ ^ 4 ≤ (m : ℝ) * ∑ i : Fin m, (D s ω i) ^ 4 := by
      have hsq : ‖D s ω‖ ^ 2 = ∑ i : Fin m, (D s ω i) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin m ↦ (D s ω i) ^ 2)).trans_eq ?_
      simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul]
    refine ⟨hint_norm, (integral_mono hint_norm
      ((integrable_finsetSum _ fun i _ ↦ hint_c4 s i).const_mul (m : ℝ)) hpt).trans_eq ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_c4 s i]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hc s i).2.2.2.2
  have hcontR : Continuous R := by
    change Continuous fun s i j ↦ R s i j
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    rw [continuous_iff_continuousAt]; intro s₀
    let f (s : ℝ) (ω : Ω) : ℝ := |D s ω i * D 0 ω j - D s₀ ω i * D 0 ω j|
    have hf_meas (s : ℝ) : AEStronglyMeasurable (f s) P :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp_aemeasurable
        (hGP.aemeasurable s)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable
          (hGP.aemeasurable 0))).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp_aemeasurable
          (hGP.aemeasurable s₀)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable
            (hGP.aemeasurable 0))) |>.norm.aestronglyMeasurable
    have hf_lim (ω : Ω) : Tendsto (fun s ↦ f s ω) (𝓝 s₀) (𝓝 0) := by
      have hc_mul : Continuous (fun s ↦ D s ω i * D 0 ω j) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hcont ω)).mul continuous_const
      simpa only [f, sub_self, abs_zero] using
        ((hc_mul.tendsto s₀).sub_const (D s₀ ω i * D 0 ω j)).abs
    have hsq_bd (s : ℝ) : Integrable (fun ω ↦ f s ω ^ 2) P ∧
        ∫ ω, f s ω ^ 2 ∂P ≤ 2 * (C4 i + C4 j) := by
      have hsq_r (r : ℝ) : Integrable (fun ω ↦ (D r ω i * D 0 ω j) ^ 2) P :=
        ((hint_c4 r i).add (hint_c4 0 j)).mono'
          ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp_aemeasurable
            (hGP.aemeasurable r)).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable
              (hGP.aemeasurable 0))).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg ((D r ω i) ^ 2 - (D 0 ω j) ^ 2)])
      have hsq_int : Integrable (fun ω ↦ f s ω ^ 2) P :=
        (((hsq_r s).add (hsq_r s₀)).const_mul 2).mono' ((hf_meas s).pow 2)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [f, Pi.add_apply]; rw [sq_abs]
            nlinarith [sq_nonneg (D s ω i * D 0 ω j + D s₀ ω i * D 0 ω j)])
      let p4 (r : ℝ) (ω : Ω) : ℝ := (D r ω i) ^ 4 + (D 0 ω j) ^ 4
      have hp4_int (r : ℝ) : Integrable (p4 r) P := (hint_c4 r i).add (hint_c4 0 j)
      refine ⟨hsq_int, (integral_mono hsq_int ((hp4_int s).add (hp4_int s₀)) fun ω ↦ ?_).trans_eq
        ?_⟩
      · dsimp only [f, p4, Pi.add_apply]; rw [sq_abs]
        have h1 : (D s ω i * D 0 ω j) ^ 2 ≤ ((D s ω i) ^ 4 + (D 0 ω j) ^ 4) / 2 := by
          nlinarith [sq_nonneg ((D s ω i) ^ 2 - (D 0 ω j) ^ 2)]
        have h2 : (D s₀ ω i * D 0 ω j) ^ 2 ≤ ((D s₀ ω i) ^ 4 + (D 0 ω j) ^ 4) / 2 := by
          nlinarith [sq_nonneg ((D s₀ ω i) ^ 2 - (D 0 ω j) ^ 2)]
        nlinarith [sq_nonneg (D s ω i * D 0 ω j + D s₀ ω i * D 0 ω j)]
      · change ∫ ω, (p4 s ω + p4 s₀ ω) ∂P = _
        rw [integral_add (hp4_int s) (hp4_int s₀),
          integral_add (hint_c4 s i) (hint_c4 0 j), integral_add (hint_c4 s₀ i) (hint_c4 0 j),
          (hc s i).2.2.2.2, (hc s₀ i).2.2.2.2, (hc 0 j).2.2.2.2]
        ring
    have hflim := tendsto_integral_of_tendsto_of_sq_le (l := 𝓝 s₀) (M := 2 * (C4 i + C4 j))
      (by linarith [hC4_nn i, hC4_nn j]) (fun _ _ ↦ abs_nonneg _) hf_meas hf_lim
      (Eventually.of_forall hsq_bd)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hflim
    have hint_p (r : ℝ) : Integrable (fun ω ↦ D r ω i * D 0 ω j) P :=
      (hmem2 r i).integrable_mul (hmem2 0 j)
    rw [Real.norm_eq_abs, show R s i j = R (s - 0) i j by rw [sub_zero],
      show R s₀ i j = R (s₀ - 0) i j by rw [sub_zero], hR_eq s 0 i j, hR_eq s₀ 0 i j,
      ← integral_sub (hint_p s) (hint_p s₀)]
    exact abs_integral_le_integral_abs
  exact ⟨hcontR, ⟨∑ k : Fin m, R 0 k k, Finset.sum_nonneg fun k _ ↦ (hc 0 k).2.1, hBR⟩,
    ⟨(m : ℝ) * ∑ i : Fin m, C4 i, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦
      hC4_nn i), hB4⟩⟩

lemma intervalIntegral_sq_le {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, f s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let c : ℝ := (∫ s in (0 : ℝ)..t, f s) / t
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s - c) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have h1 : IntervalIntegrable (fun s ↦ f s ^ 2 - 2 * c * f s) volume 0 t :=
    ((hf.pow 2).sub (hf.const_mul (2 * c))).intervalIntegrable 0 t
  have hexp : ∫ s in (0 : ℝ)..t, (f s - c) ^ 2 =
      (∫ s in (0 : ℝ)..t, f s ^ 2) - 2 * c * (∫ s in (0 : ℝ)..t, f s) + c ^ 2 * t := by
    rw [show (fun s : ℝ ↦ (f s - c) ^ 2) = fun s ↦ (f s ^ 2 - 2 * c * f s) + c ^ 2 from
        funext fun s ↦ by ring,
      intervalIntegral.integral_add h1 intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun s ↦ f s ^ 2) (g := fun s ↦ 2 * c * f s)
        ((hf.pow 2).intervalIntegrable 0 t) ((hf.const_mul (2 * c)).intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_comm t (c ^ 2)]
  have hval : 2 * c * (∫ s in (0 : ℝ)..t, f s) - c ^ 2 * t = (∫ s in (0 : ℝ)..t, f s) ^ 2 / t := by
    dsimp only [c]; field_simp [ht_pos.ne']; ring
  rw [hexp] at hnn
  exact ((div_le_iff₀ ht_pos).mp (by linarith)).trans_eq (mul_comm _ _)

private lemma intervalIntegral_pow_four_le {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, f s) ^ 4 ≤ t ^ 3 * ∫ s in (0 : ℝ)..t, f s ^ 4 := by
  have h1 := intervalIntegral_sq_le hf ht
  have h2 := intervalIntegral_sq_le (hf.pow 2) ht
  have hsq : ((∫ s in (0 : ℝ)..t, f s) ^ 2) ^ 2 ≤ (t * ∫ s in (0 : ℝ)..t, f s ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [← pow_mul] at hsq
  calc (∫ s in (0 : ℝ)..t, f s) ^ 4
      ≤ t ^ 2 * (∫ s in (0 : ℝ)..t, f s ^ 2) ^ 2 := hsq.trans_eq (by ring)
    _ ≤ t ^ 2 * (t * ∫ s in (0 : ℝ)..t, (f s ^ 2) ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    _ = t ^ 3 * ∫ s in (0 : ℝ)..t, f s ^ 4 := by simp_rw [← pow_mul]; ring

lemma aemeasurable_uncurry_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hD_meas : ∀ s, AEMeasurable (D s) P) (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    {t : ℝ} (ht : 0 < t) :
    AEMeasurable (fun p : ℝ × Ω ↦ D p.1 p.2) ((volume.restrict (Ioc 0 t)).prod P) := by
  let μ : Measure (ℝ × Ω) := (volume.restrict (Ioc 0 t)).prod P
  let idx (n : ℕ) (s : ℝ) : ℕ := ⌊s * ((n : ℝ) + 1) / t⌋₊
  let stepD (n : ℕ) (p : ℝ × Ω) : EuclideanSpace ℝ (Fin m) :=
    ∑ k ∈ Finset.range (n + 2),
      Set.indicator {q : ℝ × Ω | idx n q.1 = k} (fun q ↦ D ((k : ℝ) * t / ((n : ℝ) + 1)) q.2) p
  have hstep_meas (n : ℕ) : AEMeasurable (stepD n) μ :=
    aemeasurable_finset_sum_euc (Finset.range (n + 2)) _ fun k _ ↦ by
      have hidx_m : Measurable fun p : ℝ × Ω ↦ idx n p.1 :=
        (Nat.measurable_floor.comp ((measurable_id.mul_const _).div_const _)).comp measurable_fst
      exact ((hD_meas _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator
        (hidx_m (measurableSet_singleton k))
  have hae_Ioc : ∀ᵐ p : ℝ × Ω ∂μ, p.1 ∈ Ioc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine aemeasurable_of_tendsto_metrizable_ae' hstep_meas (hae_Ioc.mono fun p hp ↦ ?_)
  have hstep_eq (n : ℕ) : stepD n p = D ((idx n p.1 : ℝ) * t / ((n : ℝ) + 1)) p.2 := by
    have hlt : idx n p.1 < n + 2 := by
      have hle : p.1 * ((n : ℝ) + 1) / t ≤ ((n + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ ht]; push_cast; nlinarith [hp.2]
      exact Nat.lt_succ_of_le (Nat.floor_le_of_le hle)
    simp [stepD, Set.indicator_apply, eq_comm, Finset.sum_ite_eq', hlt]
  simp_rw [hstep_eq]
  have harg_lim : Tendsto (fun n : ℕ ↦ (idx n p.1 : ℝ) * t / ((n : ℝ) + 1)) atTop (𝓝 p.1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (t / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have h1 : (idx n p.1 : ℝ) ≤ p.1 * ((n : ℝ) + 1) / t :=
      Nat.floor_le (div_nonneg (mul_nonneg hp.1.le hn1.le) ht.le)
    have h2 : p.1 * ((n : ℝ) + 1) / t < (idx n p.1 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo : p.1 - t / ((n : ℝ) + 1) < (idx n p.1 : ℝ) * t / ((n : ℝ) + 1) := by
      rw [lt_div_iff₀ hn1]; have := (div_lt_iff₀ ht).mp h2
      have hmul : (p.1 - t / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = p.1 * ((n : ℝ) + 1) - t := by
        field_simp [hn1.ne']
      linarith
    have hhi : (idx n p.1 : ℝ) * t / ((n : ℝ) + 1) ≤ p.1 := by
      rw [div_le_iff₀ hn1]; have := (le_div_iff₀ ht).mp h1; nlinarith
    have hdist : |(idx n p.1 : ℝ) * t / ((n : ℝ) + 1) - p.1| ≤ t / ((n : ℝ) + 1) :=
      abs_le.mpr ⟨by linarith, by linarith [div_nonneg ht.le hn1.le]⟩
    refine (Real.dist_eq _ _ ▸ hdist).trans_lt ?_
    rw [div_lt_iff₀ hn1]; have := (div_lt_iff₀ hε).mp hN
    nlinarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  exact ((hcont p.2).continuousAt.tendsto).comp harg_lim

private lemma tendsto_integral_sq_riemannConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (pathwiseStochasticConv Λ D t) P ∧
      MemLp (pathwiseStochasticConv Λ D t) 4 P ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, ‖riemannConv Λ D t N ω - pathwiseStochasticConv Λ D t ω‖ ^ 2 ∂P)
        atTop (𝓝 0) := by
  have := hGP.isProbabilityMeasure
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  obtain ⟨_, ⟨_, _, _⟩, B4, hB4_nn, hB4⟩ :=
    continuous_and_bounds_stationary_gaussian hGP hmean hcont hcov
  have hS_cont (ω : Ω) : Continuous fun s ↦ A (linearDriftFlow Λ (t - s) (D s ω)) :=
    A.continuous.comp ((continuous_linearDriftFlow Λ).comp
      ((continuous_const.sub continuous_id).prodMk (hcont ω)))
  have hriem_lim (ω : Ω) :
      Tendsto (fun N ↦ riemannConv Λ D t N ω) atTop (𝓝 (pathwiseStochasticConv Λ D t ω)) := by
    simpa only [riemannConv_def, pathwiseStochasticConv_def] using
      tendsto_const_nhds.sub (tendsto_riemannSum_intervalIntegral (hS_cont ω) ht)
  have hriem_meas (N : ℕ) : AEMeasurable (riemannConv Λ D t N) P :=
    ((hGP.aemeasurable t).sub
      ((continuous_linearDriftFlow_const Λ t).measurable.comp_aemeasurable
        (hGP.aemeasurable 0))).sub
      (aemeasurable_finset_sum_euc (Finset.range N) _ fun k _ ↦
        ((measurable_const_smul _).comp (A.measurable.comp
          (continuous_linearDriftFlow_const Λ _).measurable)).comp_aemeasurable
          (hGP.aemeasurable _))
  have hS_meas : AEMeasurable (pathwiseStochasticConv Λ D t) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop hriem_meas (Eventually.of_forall hriem_lim)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hS0 : pathwiseStochasticConv Λ D 0 = fun _ ↦ 0 := funext fun ω ↦ by simp
    exact ⟨hS_meas, hS0 ▸ MemLp.zero, by simp [riemannConv_def, pathwiseStochasticConv_def]⟩
  · obtain ⟨K, α, hK, hα, hdec⟩ := linearDriftFlow_exp_decay hΛ
    let MF : ℝ := ‖A‖ * K
    have hMF_nn : 0 ≤ MF := mul_nonneg (norm_nonneg A) hK.le
    have hF_bd (s : ℝ) (hs : s ∈ Icc 0 t) (ω : Ω) :
        ‖A (linearDriftFlow Λ (t - s) (D s ω))‖ ≤ MF * ‖D s ω‖ := by
      have h1 : ‖linearDriftFlow Λ (t - s) (D s ω)‖ ≤ K * ‖D s ω‖ := by
        have hd := hdec (t - s) (sub_nonneg.mpr hs.2) (D s ω)
        have hexp : Real.exp (-α * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sub_nonneg.mpr hs.2))
        exact hd.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hK.le hexp) (norm_nonneg _))
      exact (A.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left h1 (norm_nonneg A)).trans_eq (by ring))
    let I (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
      ∫ s in (0 : ℝ)..t, A (linearDriftFlow Λ (t - s) (D s ω))
    have hI_meas : AEMeasurable I P := by
      have heq : I = fun ω ↦ D t ω - linearDriftFlow Λ t (D 0 ω) -
          pathwiseStochasticConv Λ D t ω := funext fun ω ↦ by rw [pathwiseStochasticConv_def]; abel
      rw [heq]
      exact ((hGP.aemeasurable t).sub
        ((continuous_linearDriftFlow_const Λ t).measurable.comp_aemeasurable
          (hGP.aemeasurable 0))).sub hS_meas
    have hI_pow4_bd :
        Integrable (fun ω ↦ ‖I ω‖ ^ 4) P ∧ ∫ ω, ‖I ω‖ ^ 4 ∂P ≤ MF ^ 4 * t ^ 4 * B4 := by
      have hton : ∫⁻ ω, ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖D s ω‖ ^ 4) ∂P ≤
          ENNReal.ofReal (t * B4) := by
        have heq_in (ω : Ω) : ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖D s ω‖ ^ 4) =
            ∫⁻ s in Ioc 0 t, ENNReal.ofReal (‖D s ω‖ ^ 4) := by
          have hint4 : IntegrableOn (fun s ↦ ‖D s ω‖ ^ 4) (Ioc 0 t) volume :=
            (by fun_prop : Continuous fun s ↦ ‖D s ω‖ ^ 4).continuousOn.integrableOn_Icc.mono_set
              Ioc_subset_Icc_self
          rw [intervalIntegral.integral_of_le ht_pos.le,
            ofReal_integral_eq_lintegral_ofReal hint4
              (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
        have hlin_swap := lintegral_lintegral_swap (f := fun s ω ↦ ENNReal.ofReal (‖D s ω‖ ^ 4))
          ((aemeasurable_uncurry_Ioc hGP.aemeasurable hcont ht_pos).norm.pow_const 4).ennreal_ofReal
        have hlin_bd : ∫⁻ s in Ioc 0 t, ∫⁻ ω, ENNReal.ofReal (‖D s ω‖ ^ 4) ∂P ≤
            ∫⁻ _ in Ioc 0 t, ENNReal.ofReal B4 := lintegral_mono fun s ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hB4 s).1
            (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
          exact ENNReal.ofReal_le_ofReal (hB4 s).2
        simp_rw [heq_in]
        refine hlin_swap.symm ▸ hlin_bd.trans_eq ?_
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hB4_nn, mul_comm]
      have hpt_bd (ω : Ω) : ‖I ω‖ ^ 4 ≤ MF ^ 4 * t ^ 3 * ∫ s in (0 : ℝ)..t, ‖D s ω‖ ^ 4 := by
        have h1 : ‖I ω‖ ≤ MF * ∫ s in (0 : ℝ)..t, ‖D s ω‖ := by
          refine (intervalIntegral.norm_integral_le_integral_norm ht_pos.le).trans ?_
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on ht_pos.le
            ((hS_cont ω).norm.intervalIntegrable 0 t)
            (((hcont ω).norm.const_mul MF).intervalIntegrable 0 t) fun s hs ↦ hF_bd s hs ω
        have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans_eq (by ring :
          (MF * ∫ s in (0 : ℝ)..t, ‖D s ω‖) ^ 4 = MF ^ 4 * (∫ s in (0 : ℝ)..t, ‖D s ω‖) ^ 4)
        exact h2.trans ((mul_le_mul_of_nonneg_left (intervalIntegral_pow_four_le (hcont ω).norm
          ht_pos.le) (by positivity)).trans_eq (by ring))
      have hlin_I : ∫⁻ ω, ENNReal.ofReal (‖I ω‖ ^ 4) ∂P ≤ ENNReal.ofReal (MF ^ 4 * t ^ 4 * B4) :=
        calc ∫⁻ ω, ENNReal.ofReal (‖I ω‖ ^ 4) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal (MF ^ 4 * t ^ 3) *
                ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖D s ω‖ ^ 4) ∂P := lintegral_mono fun ω ↦ by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  exact ENNReal.ofReal_le_ofReal (hpt_bd ω)
          _ = ENNReal.ofReal (MF ^ 4 * t ^ 3) *
                ∫⁻ ω, ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖D s ω‖ ^ 4) ∂P :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (MF ^ 4 * t ^ 3) * ENNReal.ofReal (t * B4) := by gcongr
          _ = ENNReal.ofReal (MF ^ 4 * t ^ 4 * B4) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hint_I : Integrable (fun ω ↦ ‖I ω‖ ^ 4) P :=
        ⟨(hI_meas.norm.pow_const 4).aestronglyMeasurable,
         by rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
              pow_nonneg (norm_nonneg _) 4)]
            exact hlin_I.trans_lt ENNReal.ofReal_lt_top⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint_I
        (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)] at hlin_I
      exact ⟨hint_I, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin_I⟩
    have hD_pow4 (s : ℝ) : MemLp (D s) 4 P := (hGP.hasGaussianLaw_eval s).memLp (by simp)
    have hflow0_pow4 : MemLp (fun ω ↦ linearDriftFlow Λ t (D 0 ω)) 4 P :=
      ((NormedSpace.exp (-t • A)).comp_memLp' (hD_pow4 0)).ae_eq
        (Eventually.of_forall fun ω ↦ (linearDriftFlow_def Λ t (D 0 ω)).symm)
    have hI_mem4 : MemLp I 4 P := by
      rw [← integrable_norm_rpow_iff hI_meas.aestronglyMeasurable (by simp) (by simp)]
      simpa [ENNReal.toReal_ofNat] using hI_pow4_bd.1
    have hS_mem4 : MemLp (pathwiseStochasticConv Λ D t) 4 P := by
      rw [show pathwiseStochasticConv Λ D t = fun ω ↦ D t ω - linearDriftFlow Λ t (D 0 ω) - I ω from
        funext fun ω ↦ pathwiseStochasticConv_def Λ D t ω]
      exact ((hD_pow4 t).sub hflow0_pow4).sub hI_mem4
    let S_N (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) := ∑ k ∈ Finset.range N, (t / (N : ℝ)) •
      A (linearDriftFlow Λ (t - (k : ℝ) * t / (N : ℝ)) (D ((k : ℝ) * t / (N : ℝ)) ω))
    have hS_N_mem (N : ℕ) : MemLp (S_N N) 4 P :=
      MeasureTheory.memLp_finsetSum (Finset.range N) fun k _ ↦ by
        have hcomp := (A.comp (NormedSpace.exp (-(t - (k : ℝ) * t / (N : ℝ)) • A))).comp_memLp'
          (hD_pow4 ((k : ℝ) * t / (N : ℝ)))
        exact (hcomp.const_smul (t / (N : ℝ))).ae_eq (Eventually.of_forall fun ω ↦ by
          simp [linearDriftFlow_def, A])
    have hS_N_bd (N : ℕ) (hN : 1 ≤ N) : ∫ ω, ‖S_N N ω‖ ^ 4 ∂P ≤ MF ^ 4 * t ^ 4 * B4 := by
      have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hpt (ω : Ω) : ‖S_N N ω‖ ^ 4 ≤ (MF ^ 4 * t ^ 4 / (N : ℝ)) *
          ∑ k ∈ Finset.range N, ‖D ((k : ℝ) * t / (N : ℝ)) ω‖ ^ 4 := by
        have h1 : ‖S_N N ω‖ ≤ (MF * t) * ∑ k ∈ Finset.range N,
            (1 / (N : ℝ)) * ‖D ((k : ℝ) * t / (N : ℝ)) ω‖ := by
          refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hmem_Icc : (k : ℝ) * t / (N : ℝ) ∈ Icc 0 t := ⟨by positivity, by
            rw [div_le_iff₀ hN_pos]
            nlinarith [show (k : ℝ) ≤ N from Nat.cast_le.mpr (Finset.mem_range.mp hk).le]⟩
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left (hF_bd _ hmem_Icc ω) (by positivity)).trans_eq (by ring)
        have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans_eq (by ring :
          ((MF * t) * ∑ k ∈ Finset.range N, (1 / (N : ℝ)) * ‖D ((k : ℝ) * t / (N : ℝ)) ω‖) ^ 4 =
            (MF * t) ^ 4 *
              (∑ k ∈ Finset.range N, (1 / (N : ℝ)) * ‖D ((k : ℝ) * t / (N : ℝ)) ω‖) ^ 4)
        have hm4 : (∑ k ∈ Finset.range N, (1 / (N : ℝ)) * ‖D ((k : ℝ) * t / (N : ℝ)) ω‖) ^ 4 ≤
            ∑ k ∈ Finset.range N, (1 / (N : ℝ)) * ‖D ((k : ℝ) * t / (N : ℝ)) ω‖ ^ 4 := by
          simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using
            Real.rpow_arith_mean_le_arith_mean_rpow (Finset.range N) (fun _ ↦ 1 / (N : ℝ))
              (fun k ↦ ‖D ((k : ℝ) * t / (N : ℝ)) ω‖) (fun _ _ ↦ by positivity)
              (by simp [hN_pos.ne']) (fun _ _ ↦ norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 4)
        refine h2.trans ((mul_le_mul_of_nonneg_left hm4 (by positivity)).trans_eq ?_)
        rw [← Finset.mul_sum, mul_pow]; ring
      have hint_rhs := (integrable_finsetSum (Finset.range N) fun k _ ↦
        (hB4 ((k : ℝ) * t / (N : ℝ))).1).const_mul (MF ^ 4 * t ^ 4 / (N : ℝ))
      refine (integral_mono ((hS_N_mem N).integrable_norm_pow (by simp)) hint_rhs hpt).trans ?_
      rw [integral_const_mul, integral_finsetSum (Finset.range N) fun k _ ↦ (hB4 _).1]
      calc (MF ^ 4 * t ^ 4 / (N : ℝ)) * ∑ k ∈ Finset.range N,
              ∫ ω, ‖D ((k : ℝ) * t / (N : ℝ)) ω‖ ^ 4 ∂P
          ≤ (MF ^ 4 * t ^ 4 / (N : ℝ)) * ∑ _ ∈ Finset.range N, B4 := by
            gcongr; exact (hB4 _).2
        _ = MF ^ 4 * t ^ 4 * B4 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']
    let g (N : ℕ) (ω : Ω) : ℝ := ‖riemannConv Λ D t N ω - pathwiseStochasticConv Λ D t ω‖ ^ 2
    refine ⟨hS_meas, hS_mem4, tendsto_integral_of_tendsto_of_sq_le (l := atTop)
      (M := 16 * (MF ^ 4 * t ^ 4 * B4)) (by positivity) (fun _ _ ↦ sq_nonneg _)
      (fun N ↦ ((hriem_meas N).sub hS_meas).norm.pow_const 2 |>.aestronglyMeasurable)
      (fun ω ↦ by simpa only [g, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
        ((hriem_lim ω).sub_const (pathwiseStochasticConv Λ D t ω)).norm.pow 2)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)⟩
    have hdiff (ω : Ω) : riemannConv Λ D t N ω - pathwiseStochasticConv Λ D t ω =
        I ω - S_N N ω := by
      rw [riemannConv_def, pathwiseStochasticConv_def]; dsimp only [I, S_N]; abel
    have hsq_int : Integrable (fun ω ↦ g N ω ^ 2) P := by
      have heq : (fun ω ↦ g N ω ^ 2) = fun ω ↦ ‖I ω - S_N N ω‖ ^ 4 :=
        funext fun ω ↦ by simp only [g, hdiff, ← pow_mul]
      rw [heq]; exact (hI_mem4.sub (hS_N_mem N)).integrable_norm_pow (by norm_num)
    have hsq_bd : ∫ ω, g N ω ^ 2 ∂P ≤ 16 * (MF ^ 4 * t ^ 4 * B4) := by
      have h8 := integral_mono hsq_int
        ((hI_pow4_bd.1.add ((hS_N_mem N).integrable_norm_pow (by simp))).const_mul 8)
        fun ω ↦ by
          dsimp only [g, Pi.add_apply]; rw [hdiff, ← pow_mul, show 2 * 2 = 4 from rfl]
          have h1 : ‖I ω - S_N N ω‖ ^ 4 ≤ (‖I ω‖ + ‖S_N N ω‖) ^ 4 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4
          nlinarith [sq_nonneg (‖I ω‖ - ‖S_N N ω‖), sq_nonneg (‖I ω‖ ^ 2 - ‖S_N N ω‖ ^ 2)]
      change ∫ x, g N x ^ 2 ∂P ≤ ∫ ω, 8 * (‖I ω‖ ^ 4 + ‖S_N N ω‖ ^ 4) ∂P at h8
      rw [integral_const_mul, integral_add hI_pow4_bd.1
        ((hS_N_mem N).integrable_norm_pow (by simp))] at h8
      linarith [hI_pow4_bd.2, hS_N_bd N hN]
    exact ⟨hsq_int, hsq_bd⟩

private lemma hasGaussianLaw_of_tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hXn : ∀ N, HasGaussianLaw (X N) P)
    (hX₀_meas : AEMeasurable X₀ P) (hX₀_mem : MemLp X₀ 2 P)
    (hL2 : Tendsto (fun N : ℕ ↦ ∫ ω, ‖X N ω - X₀ ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    HasGaussianLaw X₀ P ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, X N ω ∂P) atTop (𝓝 (∫ ω, X₀ ω ∂P)) := by
  have hnorm1_le (f : Ω → EuclideanSpace ℝ (Fin m)) (hf : MemLp f 2 P) :
      (∫ ω, ‖f ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
    have hv := variance_nonneg (fun ω ↦ ‖f ω‖) P
    rw [variance_eq_sub hf.norm] at hv; simp only [Pi.pow_apply] at hv; linarith
  have hL1 : Tendsto (fun N : ℕ ↦ ∫ ω, ‖X N ω - X₀ ω‖ ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun N ↦ Real.le_sqrt_of_sq_le (hnorm1_le _ ((hXn N).memLp_two.sub hX₀_mem)))
      (by simpa only [Real.sqrt_zero] using hL2.sqrt)
  have hmean_lim : Tendsto (fun N : ℕ ↦ ∫ ω, X N ω ∂P) atTop (𝓝 (∫ ω, X₀ ω ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hL1
    rw [← integral_sub (hXn N).integrable (hX₀_mem.integrable one_le_two)]
    exact norm_integral_le_integral_norm _
  refine ⟨(hasGaussianLaw_iff_charFun_map_eq hX₀_meas).mpr fun z ↦ ?_, hmean_lim⟩
  have hcf_lim :
      Tendsto (fun N : ℕ ↦ charFun (P.map (X N)) z) atTop (𝓝 (charFun (P.map X₀) z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa only [mul_zero] using hL1.const_mul ‖z‖)
    have hint_cf (Y : Ω → EuclideanSpace ℝ (Fin m)) (hY : AEMeasurable Y P) :
        Integrable (fun ω ↦ Complex.exp ((⟪Y ω, z⟫ : ℂ) * Complex.I)) P :=
      Integrable.of_bound
        ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)).measurable.comp_aemeasurable
          hY).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by simp)
    rw [charFun_apply, charFun_apply, integral_map (hXn N).aemeasurable (by fun_prop),
      integral_map hX₀_meas (by fun_prop)]
    rw [← integral_sub (hint_cf (X N) (hXn N).aemeasurable) (hint_cf X₀ hX₀_meas)]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono ((hint_cf (X N) (hXn N).aemeasurable).sub (hint_cf X₀ hX₀_meas)).norm
      ((((hXn N).memLp_two.sub hX₀_mem).integrable one_le_two).norm.const_mul ‖z‖)
      fun ω ↦ norm_cexp_inner_mul_I_sub_le z (X N ω) (X₀ ω)
  let f (N : ℕ) (ω : Ω) : ℝ := ⟪z, X N ω⟫
  let f₀ (ω : Ω) : ℝ := ⟪z, X₀ ω⟫
  have hf_mem (N : ℕ) : MemLp (f N) 2 P := (innerSL ℝ z).comp_memLp' (hXn N).memLp_two
  have hf₀_mem : MemLp f₀ 2 P := (innerSL ℝ z).comp_memLp' hX₀_mem
  have hf_mean : Tendsto (fun N : ℕ ↦ P[f N]) atTop (𝓝 P[f₀]) := by
    have heq (N : ℕ) : P[f N] = ⟪z, ∫ ω, X N ω ∂P⟫ := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ z).integral_comp_comm (hXn N).integrable
    have heq0 : P[f₀] = ⟪z, ∫ ω, X₀ ω ∂P⟫ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ z).integral_comp_comm (hX₀_mem.integrable one_le_two)
    simp_rw [heq, heq0]
    exact ((innerSL ℝ z).continuous.tendsto _).comp hmean_lim
  have hf_diff_sq : Tendsto (fun N : ℕ ↦ ∫ ω, (f N ω - f₀ ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
      (by simpa only [mul_zero] using hL2.const_mul (‖z‖ ^ 2))
    rw [← integral_const_mul]
    refine integral_mono (((hf_mem N).sub hf₀_mem).integrable_norm_pow (by simp) |>.congr
      (Eventually.of_forall fun ω ↦ by simp))
      (((hXn N).memLp_two.sub hX₀_mem).integrable_norm_pow (by simp) |>.const_mul (‖z‖ ^ 2))
      fun ω ↦ ?_
    have hcs : |⟪z, X N ω - X₀ ω⟫| ≤ ‖z‖ * ‖X N ω - X₀ ω‖ := abs_real_inner_le_norm z _
    have hsq : ⟪z, X N ω - X₀ ω⟫ ^ 2 ≤ (‖z‖ * ‖X N ω - X₀ ω‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    simpa only [f, f₀, inner_sub_right, mul_pow] using hsq
  have hf_sq : Tendsto (fun N : ℕ ↦ ∫ ω, f N ω ^ 2 ∂P) atTop (𝓝 (∫ ω, f₀ ω ^ 2 ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hint_sq (g : Ω → ℝ) (hg : MemLp g 2 P) : Integrable (fun ω ↦ g ω ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow (by simp)
    have hprod_sq : Tendsto (fun N : ℕ ↦ (∫ ω, (f N ω - f₀ ω) ^ 2 ∂P) *
        (2 * ∫ ω, (f N ω - f₀ ω) ^ 2 ∂P + 8 * ∫ ω, f₀ ω ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hf_diff_sq.mul ((hf_diff_sq.const_mul 2).add tendsto_const_nhds)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa only [Real.sqrt_zero] using hprod_sq.sqrt)
    have h1 : ‖(∫ ω, f N ω ^ 2 ∂P) - ∫ ω, f₀ ω ^ 2 ∂P‖ ≤
        ∫ ω, |(f N ω - f₀ ω) * (f N ω + f₀ ω)| ∂P := by
      rw [Real.norm_eq_abs, ← integral_sub (hint_sq _ (hf_mem N)) (hint_sq _ hf₀_mem)]
      refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Eventually.of_forall
        fun ω ↦ by ring_nf))
    refine h1.trans (Real.le_sqrt_of_sq_le ?_)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((hf_mem N).sub hf₀_mem).abs ((hf_mem N).add hf₀_mem).abs
    have hcs' : (∫ ω, |(f N ω - f₀ ω) * (f N ω + f₀ ω)| ∂P) ^ 2 ≤
        (∫ ω, (f N ω - f₀ ω) ^ 2 ∂P) * ∫ ω, (f N ω + f₀ ω) ^ 2 ∂P := by
      simpa only [Pi.abs_apply, Pi.sub_apply, Pi.add_apply, abs_mul, sq_abs] using hcs
    refine hcs'.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ ↦ sq_nonneg _))
    have hpt (ω : Ω) : (f N ω + f₀ ω) ^ 2 ≤ 2 * (f N ω - f₀ ω) ^ 2 + 8 * f₀ ω ^ 2 := by
      nlinarith [sq_nonneg (f N ω - 3 * f₀ ω)]
    have hsub_sq : Integrable (fun ω ↦ (f N ω - f₀ ω) ^ 2) P :=
      (hint_sq _ ((hf_mem N).sub hf₀_mem))
    refine (integral_mono (hint_sq _ ((hf_mem N).add hf₀_mem))
      ((hsub_sq.const_mul 2).add ((hint_sq _ hf₀_mem).const_mul 8)) hpt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (hsub_sq.const_mul 2) ((hint_sq _ hf₀_mem).const_mul 8),
      integral_const_mul, integral_const_mul]
  have hvar_lim : Tendsto (fun N : ℕ ↦ Var[f N; P]) atTop (𝓝 Var[f₀; P]) := by
    simp_rw [fun N ↦ variance_eq_sub (hf_mem N), variance_eq_sub hf₀_mem]
    exact hf_sq.sub (hf_mean.pow 2)
  have hrhs : Tendsto (fun N : ℕ ↦
        Complex.exp (((P[f N] : ℝ) : ℂ) * Complex.I - ((Var[f N; P] : ℝ) : ℂ) / 2))
      atTop (𝓝 (Complex.exp (((P[f₀] : ℝ) : ℂ) * Complex.I - ((Var[f₀; P] : ℝ) : ℂ) / 2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hf_mean).mul_const Complex.I).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar_lim).div_const 2))
  exact tendsto_nhds_unique hcf_lim (hrhs.congr fun N ↦ ((hXn N).charFun_map_eq z).symm)

lemma eq_multivariateGaussian_of_isGaussian (μ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsGaussian μ] (hmean : μ[id] = 0) :
    μ = multivariateGaussian 0 (TauCeti.covMatrix μ) := by
  have hpsd : (TauCeti.covMatrix μ).PosSemidef :=
    TauCeti.posSemidef_covMatrix μ IsGaussian.memLp_two_id
  refine IsGaussian.ext (by rw [hmean, integral_id_multivariateGaussian']) ?_
  ext x y
  rw [TauCeti.covarianceBilin_eq_covMatrix μ IsGaussian.memLp_two_id x y,
    TauCeti.covarianceBilin_eq_covMatrix (multivariateGaussian 0 (TauCeti.covMatrix μ))
      IsGaussian.memLp_two_id x y,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hpsd]

private lemma hasGaussianLaw_and_mean_riemann_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Λ : Matrix (Fin m) (Fin m) ℝ)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hGP : IsGaussianProcess D P)
    (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0) (c t : ℝ) (N : ℕ) :
    let X : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
      D t ω - c • linearDriftFlow Λ t (D 0 ω) -
        ∑ k ∈ Finset.range N, (t / (N : ℝ)) •
          Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
            (linearDriftFlow Λ (t - (k : ℝ) * t / (N : ℝ)) (D ((k : ℝ) * t / (N : ℝ)) ω))
    HasGaussianLaw X P ∧ ∫ ω, X ω ∂P = 0 := by
  have := hGP.isProbabilityMeasure
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  let ts : Fin (N + 2) → ℝ := Fin.cons t (Fin.cons 0 fun k : Fin N ↦ (k.1 : ℝ) * t / (N : ℝ))
  let L : Fin (N + 2) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Fin.cons (ContinuousLinearMap.id ℝ _)
      (Fin.cons ((-c) • NormedSpace.exp (-t • A)) fun k : Fin N ↦
        (-(t / (N : ℝ))) • (A.comp (NormedSpace.exp (-(t - (k.1 : ℝ) * t / (N : ℝ)) • A))))
  have hX_eq (ω : Ω) : (∑ j : Fin (N + 2), L j (D (ts j) ω)) =
      D t ω - c • linearDriftFlow Λ t (D 0 ω) - ∑ k ∈ Finset.range N, (t / (N : ℝ)) •
        A (linearDriftFlow Λ (t - (k : ℝ) * t / (N : ℝ)) (D ((k : ℝ) * t / (N : ℝ)) ω)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [ts, L, Fin.cons_zero, Fin.cons_succ, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    dsimp only [A]
    simp only [← linearDriftFlow_def]
    simp only [neg_smul, Finset.sum_neg_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (t / (N : ℝ)) •
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
        (linearDriftFlow Λ (t - (k : ℝ) * t / (N : ℝ)) (D ((k : ℝ) * t / (N : ℝ)) ω)))]
    abel
  have hg : HasGaussianLaw (fun ω ↦ ∑ j : Fin (N + 2), L j (D (ts j) ω)) P :=
    ((hGP.comp_right ts).comp_left L).hasGaussianLaw_fun_sum
  have hint (j : Fin (N + 2)) : Integrable (fun ω ↦ L j (D (ts j) ω)) P :=
    ((hGP.hasGaussianLaw_eval (ts j)).map_fun (L j)).integrable
  have hm : ∫ ω, (∑ j : Fin (N + 2), L j (D (ts j) ω)) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(L j).integral_comp_comm (hGP.hasGaussianLaw_eval (ts j)).integrable, hmean, map_zero]
  exact ⟨hg.congr (Eventually.of_forall hX_eq), by simpa only [hX_eq] using hm⟩

/-! ### 3. Gaussianity and Zero Mean of $S_t$ and $\widetilde{S}_t$ -/

/-- Gaussianity and zero mean of $S_t = \int_0^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s$ for a
centered, sample-continuous, stationary Gaussian driver $D$ (`foup_arxiv.tex`, Subsection 4.5,
Proposition 4.5). -/
theorem hasGaussianLaw_pathwiseStochasticConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    {t : ℝ} (ht : 0 ≤ t) :
    HasGaussianLaw (pathwiseStochasticConv Λ D t) P ∧
      ∫ ω, pathwiseStochasticConv Λ D t ω ∂P = 0 := by
  have := hGP.isProbabilityMeasure
  obtain ⟨hS_meas, hS_mem4, hL2⟩ :=
    tendsto_integral_sq_riemannConv hΛ hGP hmean hcont hcov ht
  have happrox (N : ℕ) := hasGaussianLaw_and_mean_riemann_approx Λ hGP hmean 1 t N
  have hXn (N : ℕ) : HasGaussianLaw (riemannConv Λ D t N) P :=
    (happrox N).1.congr (Eventually.of_forall fun ω ↦ by simp [riemannConv_def])
  obtain ⟨hg, hlim⟩ := hasGaussianLaw_of_tendsto_integral_sq hXn hS_meas
    (hS_mem4.mono_exponent (by norm_num)) hL2
  have h0 : Tendsto (fun N : ℕ ↦ ∫ ω, riemannConv Λ D t N ω ∂P) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun N ↦ by
      have h : ∫ ω, riemannConv Λ D t N ω ∂P = 0 := by
        simpa [riemannConv_def] using (happrox N).2
      exact h.symm
  exact ⟨hg, tendsto_nhds_unique hlim h0⟩

/-- Gaussianity and zero mean of $\widetilde{S}_t = S_t + e^{-\Lambda t} D_0$
(`foup_arxiv.tex`, Subsection 4.5, line 796). -/
theorem hasGaussianLaw_iteratedOUTildeConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable)
    {D : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hGP : IsGaussianProcess D P) (hmean : ∀ t : ℝ, ∫ ω, D t ω ∂P = 0)
    (hcont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hcov : ∀ s t : ℝ, ∀ i j : Fin m,
      cov[fun ω ↦ D s ω i, fun ω ↦ D t ω j; P] = R (s - t) i j)
    {t : ℝ} (ht : 0 ≤ t) :
    HasGaussianLaw (iteratedOUTildeConv Λ D t) P ∧
      ∫ ω, iteratedOUTildeConv Λ D t ω ∂P = 0 := by
  have := hGP.isProbabilityMeasure
  obtain ⟨hS_meas, hS_mem4, hL2⟩ :=
    tendsto_integral_sq_riemannConv hΛ hGP hmean hcont hcov ht
  let tildeR (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
    riemannConv Λ D t N ω + linearDriftFlow Λ t (D 0 ω)
  have happrox (N : ℕ) := hasGaussianLaw_and_mean_riemann_approx Λ hGP hmean 0 t N
  have htildeR_eq (N : ℕ) (ω : Ω) : tildeR N ω = D t ω - (0 : ℝ) • linearDriftFlow Λ t (D 0 ω) -
      ∑ k ∈ Finset.range N, (t / (N : ℝ)) •
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
          (linearDriftFlow Λ (t - (k : ℝ) * t / (N : ℝ)) (D ((k : ℝ) * t / (N : ℝ)) ω)) := by
    dsimp only [tildeR]; rw [riemannConv_def, zero_smul, sub_zero]; abel
  have hXn (N : ℕ) : HasGaussianLaw (tildeR N) P :=
    (happrox N).1.congr (Eventually.of_forall fun ω ↦ (htildeR_eq N ω).symm)
  have hflow_mem2 : MemLp (fun ω ↦ linearDriftFlow Λ t (D 0 ω)) 2 P :=
    ((NormedSpace.exp (-t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ)).comp_memLp'
      ((hGP.hasGaussianLaw_eval 0).memLp_two)).ae_eq
      (Eventually.of_forall fun ω ↦ (linearDriftFlow_def Λ t (D 0 ω)).symm)
  have hStilde_eq : iteratedOUTildeConv Λ D t =
      fun ω ↦ pathwiseStochasticConv Λ D t ω + linearDriftFlow Λ t (D 0 ω) :=
    funext fun ω ↦ by rw [pathwiseStochasticConv_eq_iteratedOUTildeConv_sub]; abel
  have hStilde_meas : AEMeasurable (iteratedOUTildeConv Λ D t) P := by
    rw [hStilde_eq]; exact hS_meas.add hflow_mem2.aemeasurable
  have hStilde_mem2 : MemLp (iteratedOUTildeConv Λ D t) 2 P := by
    rw [hStilde_eq]; exact (hS_mem4.mono_exponent (by norm_num)).add hflow_mem2
  have hL2' : Tendsto (fun N : ℕ ↦ ∫ ω, ‖tildeR N ω - iteratedOUTildeConv Λ D t ω‖ ^ 2 ∂P)
      atTop (𝓝 0) :=
    hL2.congr fun N ↦ congrArg (fun f ↦ ∫ ω, f ω ∂P) (funext fun ω ↦ by
      rw [hStilde_eq]; dsimp only [tildeR]; congr 1; abel_nf)
  obtain ⟨hg, hlim⟩ := hasGaussianLaw_of_tendsto_integral_sq hXn hStilde_meas hStilde_mem2 hL2'
  have h0 : Tendsto (fun N : ℕ ↦ ∫ ω, tildeR N ω ∂P) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun N ↦ by
      have h : ∫ ω, tildeR N ω ∂P = 0 := by simpa only [← htildeR_eq N] using (happrox N).2
      exact h.symm
  exact ⟨hg, tendsto_nhds_unique hlim h0⟩

end IteratedKernel

end Papers.arxiv_2502_07911

end
