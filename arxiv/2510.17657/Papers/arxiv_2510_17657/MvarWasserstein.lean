module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmaria Viola, Alessandro Della Pia,
   Ioannis Kevrekidis, Lucia Russo, Constantinos Siettos, "PDE-Free Mass-Constrained Learning of
   Complex Systems with Hidden States", arXiv:2510.17657v3,
   https://arxiv.org/abs/2510.17657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Manifold-Informed Multivariate Autoregressive Modeling and Wasserstein-1 Error Metrics

Formalization under standard Lean axioms of the latent-space surrogate modeling and spatial
reconstruction error framework from Gianmaria Viola, Alessandro Della Pia, Ioannis Kevrekidis,
Lucia Russo, and Constantinos Siettos, *PDE-Free Mass-Constrained Learning of Complex Systems with
Hidden States* (`arXiv:2510.17657v3`).

Given low-dimensional latent trajectories $\mathbf{y}^{(n)}(t) \in \mathbb{R}^d$ obtained via
Proper Orthogonal Decomposition (POD) or Diffusion Maps (DMs), an order-$l$ Multivariate
Autoregressive (MVAR) surrogate expresses the next latent state as a linear combination of the
preceding $l$ delay states. Stacking the delay-coordinate regressors $\mathbf{r}^{(n)}(t) \in
\mathbb{R}^{d \cdot l}$ across $N_{\mathrm{ic}}$ initial conditions and $N_t - l$ transition steps
reduces multi-trajectory least-squares training to closed-form matrix Ordinary Least Squares (OLS),
with lag order $l$ selected via the Bayesian Information Criterion (BIC). High-dimensional
reconstructed density fields are evaluated in physical space $\mathbb{R}^2$ using the Kantorovich
Wasserstein-1 optimal transport distance $W_1$ alongside absolute and relative $L^2$ norms.

## Main declarations

- `Papers.«arxiv-2510.17657».mvarLagStep`, `Papers.«arxiv-2510.17657».mvarRegressor`,
  `Papers.«arxiv-2510.17657».mvarConcatMatrix`, `Papers.«arxiv-2510.17657».mvarExtractBlock`,
  `Papers.«arxiv-2510.17657».mvarConcatLinearEquiv`,
  `Papers.«arxiv-2510.17657».mvarConcatMatrix_mulVec_mvarRegressor`: order-$l$ MVAR lag-sum update,
  delay-coordinate regressor $\mathbf{r}(t) \in \mathbb{R}^{l \cdot d}$, block-concatenation linear
  equivalence $(\mathrm{Fin}\, l \to \mathbb{R}^{d \times d}) \simeq_{\mathbb{R}}
  \mathbb{R}^{d \times (l \cdot d)}$, and exact compact-form identity
  $\mathbf{C}\mathbf{r}(t) = \sum_{k=0}^{l-1} \mathbf{C}_k \mathbf{y}(t - k)$.
- `Papers.«arxiv-2510.17657».mvarParamCount`,
  `Papers.«arxiv-2510.17657».card_mvarConcatMatrix_entries`,
  `Papers.«arxiv-2510.17657».mvarParamCount_dms_benchmark`,
  `Papers.«arxiv-2510.17657».mvarParamCount_pod_benchmark`: autoregressive parameter count
  $T_c = l \cdot d^2$ and benchmark evaluations $T_c(10, 8) = 800$ (DMs-ROM) and
  $T_c(20, 5) = 2000$ (POD-ROM).
- `Papers.«arxiv-2510.17657».IsMvarTrajectory`, `Papers.«arxiv-2510.17657».mvarRollout`,
  `Papers.«arxiv-2510.17657».mvarWindowShift`,
  `Papers.«arxiv-2510.17657».mvarWindowShift_iterate_mvarRegressor`: delay-window companion shift
  operator, concrete trajectory rollout constructor, and exact multi-step rollout agreement on
  delay windows.
- `Papers.«arxiv-2510.17657».mvarMultiSeqError`, `Papers.«arxiv-2510.17657».mvarDesignMatrix`,
  `Papers.«arxiv-2510.17657».mvarTargetMatrix`,
  `Papers.«arxiv-2510.17657».mvarMatrixOlsObjective`, `Papers.«arxiv-2510.17657».mvarOlsEstimate`,
  `Papers.«arxiv-2510.17657».mvarMultiSeqError_eq_mvarMatrixOlsObjective`,
  `Papers.«arxiv-2510.17657».isMinOn_mvarMatrixOlsObjective_iff_normalEq`,
  `Papers.«arxiv-2510.17657».isMinOn_mvarMatrixOlsObjective_iff_eq_mvarOlsEstimate`,
  `Papers.«arxiv-2510.17657».mvarOlsEstimate_eq_of_noiseless`: multi-trajectory squared-$\ell^2$
  prediction loss, stacked regressor and target matrices $\mathbf{R}$ and $\mathbf{Y}$, closed-form
  estimator $\hat{\mathbf{C}}^{\mathsf{T}} = (\mathbf{R}^{\mathsf{T}}\mathbf{R})^{-1}
  \mathbf{R}^{\mathsf{T}}\mathbf{Y}$, unconditional normal-equations characterization, unique
  global optimality under full column rank, and exact noiseless recovery.
- `Papers.«arxiv-2510.17657».mvarBic`, `Papers.«arxiv-2510.17657».mvarBic_antitone_likelihood`,
  `Papers.«arxiv-2510.17657».mvarBic_strictMono_lag`,
  `Papers.«arxiv-2510.17657».mvarBic_mono_lag`: Bayesian Information Criterion
  $\mathrm{BIC}(l) = -2 \log \hat{\mathcal{L}}_h(l) + \log(N_\tau) T_c$ with likelihood and lag
  complexity monotonicity.
- `Papers.«arxiv-2510.17657».wasserstein1EDist`, `Papers.«arxiv-2510.17657».wasserstein1Dist`,
  `Papers.«arxiv-2510.17657».wasserstein1EDist_eq_iInf_lintegral`,
  `Papers.«arxiv-2510.17657».wasserstein1Dist_eq_ciInf_integral`,
  `Papers.«arxiv-2510.17657».wasserstein1Dist_eq_zero_iff`,
  `Papers.«arxiv-2510.17657».wasserstein1Dist_triangle`,
  `Papers.«arxiv-2510.17657».wasserstein1Dist_map_add_right`: spatial Wasserstein-1 distance on
  Borel measures over $\mathbb{R}^2$, Kantorovich coupling infimum, metric axioms on finite-moment
  probability laws, and exact translation sensitivity $W_1(\mu, (T_v)_* \mu) = \|v\|_2$.
- `Papers.«arxiv-2510.17657».gridMeasure`,
  `Papers.«arxiv-2510.17657».isProbabilityMeasure_gridMeasure`,
  `Papers.«arxiv-2510.17657».hasFiniteMoment_gridMeasure`,
  `Papers.«arxiv-2510.17657».wasserstein1EDist_gridMeasure_ne_top`,
  `Papers.«arxiv-2510.17657».wasserstein1EDist_gridMeasure_eq_top_of_sum_ne`: discrete spatial-grid
  empirical measure bridge proving finiteness of $W_1$ for mass-normalized snapshots and
  $W_1 = \infty$ under total-mass mismatch.
- `Papers.«arxiv-2510.17657».absL2Error`, `Papers.«arxiv-2510.17657».relL2Error`,
  `Papers.«arxiv-2510.17657».wasserstein1Dist_gridMeasure_le_diam_mul_sqrt_mul_absL2Error`,
  `Papers.«arxiv-2510.17657».gridMeasure_dirac_shift_wasserstein1_vs_l2`: discrete absolute and
  relative $L^2$ reconstruction errors, Kantorovich--Cauchy--Schwarz upper bound
  $W_1 \le \mathrm{diam} \cdot \sqrt{N} \cdot \varepsilon_2$, and point-mass shift comparison
  contrasting $W_1 = \|g_i - g_j\|_2$ against constant $\varepsilon_2 = \varepsilon_2^r = \sqrt{2}$.

## Source correspondence

From `main_revised.tex` (`arXiv:2510.17657v3`):

- Section 2.2.1 (`\label{subsec:multivariate}`), `\label{eq:mar_latent_y}` (Eq. (27)),
  `\label{eq:mar_compact_y}` (Eq. (28)), and `\label{eq:regressor}` (Eq. (29)): `mvarLagStep`,
  `mvarRegressor`, `mvarConcatMatrix`, `mvarExtractBlock`, `mvarConcatLinearEquiv`,
  `mvarConcatMatrix_mulVec_mvarRegressor`, `IsMvarTrajectory`, `mvarRollout`, `mvarWindowShift`,
  `mvarWindowShift_iterate_mvarRegressor`.
- Section 2.2.1, `\label{eq:mar_optimization_latent_multi_y}` (Eq. (30)),
  `\label{eq:ols_solution_y}` (Eq. (31)), and `\label{eq:bic_y}` (Eq. (32)):
  `mvarMultiSeqError`, `mvarDesignMatrix`, `mvarTargetMatrix`, `mvarMatrixOlsObjective`,
  `mvarOlsEstimate`, `mvarMultiSeqError_eq_mvarMatrixOlsObjective`,
  `isMinOn_mvarMatrixOlsObjective_iff_normalEq`,
  `isMinOn_mvarMatrixOlsObjective_iff_eq_mvarOlsEstimate`, `mvarOlsEstimate_eq_of_noiseless`,
  `mvarBic`, `mvarBic_antitone_likelihood`, `mvarBic_strictMono_lag`, `mvarBic_mono_lag`.
- Section 2.2.1 and Section 4.1 (`\label{subsec:crowd}`, Table 1): `mvarParamCount`,
  `card_mvarConcatMatrix_entries`, `mvarParamCount_dms_benchmark`, `mvarParamCount_pod_benchmark`.
- Section 2.3 (`\label{subsec:recon_err}`), `\label{eq:L2_errors}` (Eq. (34)), and
  `\label{eq:wasserstein}` (Eq. (35)): `wasserstein1EDist`, `wasserstein1Dist`,
  `wasserstein1EDist_eq_iInf_lintegral`, `wasserstein1Dist_eq_ciInf_integral`,
  `wasserstein1Dist_eq_zero_iff`, `wasserstein1Dist_triangle`, `wasserstein1Dist_map_add_right`,
  `gridMeasure`, `wasserstein1EDist_gridMeasure_ne_top`,
  `wasserstein1EDist_gridMeasure_eq_top_of_sum_ne`, `absL2Error`, `relL2Error`,
  `wasserstein1Dist_gridMeasure_le_diam_mul_sqrt_mul_absL2Error`,
  `gridMeasure_dirac_shift_wasserstein1_vs_l2`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2510_17657

/-! ### 1. Order-$l$ MVAR Latent Dynamics, Delay Regressor, and Block Concatenation -/

section MvarDynamics

/-- Order-$l$ multivariate autoregressive (MVAR) lag-sum update
$\sum_{k=0}^{l-1} \mathbf{C}_k \mathbf{y}(t - k)$ on $d$-dimensional latent states. When
$l \le t + 1$, every lag index satisfies $k \le t$, avoiding natural-number subtraction
underflow. -/
noncomputable def mvarLagStep {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (ySeq : ℕ → Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  ∑ k : Fin l, C k *ᵥ ySeq (t - k)

lemma mvarLagStep_def {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (ySeq : ℕ → Fin d → ℝ) (t : ℕ) :
    mvarLagStep C ySeq t = ∑ k : Fin l, C k *ᵥ ySeq (t - k) := by rfl

@[simp, grind =]
lemma mvarLagStep_apply {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (ySeq : ℕ → Fin d → ℝ) (t : ℕ) (j : Fin d) :
    mvarLagStep C ySeq t j = ∑ k : Fin l, (C k *ᵥ ySeq (t - k)) j := by
  simp [mvarLagStep_def]

/-- Under the lag-window guard `l ≤ t + 1`, `mvarLagStep` on the restriction of any signed-time
sequence `yInt : ℤ → Fin d → ℝ` agrees identically with the signed-integer lag sum
`∑ k : Fin l, C k *ᵥ yInt ((t : ℤ) - (k : ℤ))`, with zero natural-number subtraction truncation. -/
theorem mvarLagStep_comp_natCast {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (yInt : ℤ → Fin d → ℝ) {t : ℕ} (hl : l ≤ t + 1) :
    mvarLagStep C (fun n : ℕ ↦ yInt n) t =
      ∑ k : Fin l, C k *ᵥ yInt ((t : ℤ) - (k : ℤ)) := by
  rw [mvarLagStep_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_sub (Nat.le_of_lt_succ (lt_of_lt_of_le k.isLt hl))]

/-- Delay-coordinate regressor vector $\mathbf{r}(t) \in \mathbb{R}^{l \cdot d}$ stacking the $l$
lagged latent vectors $\mathbf{y}(t), \mathbf{y}(t - 1), \dots, \mathbf{y}(t - (l - 1))$ via
`finProdFinEquiv : Fin l × Fin d ≃ Fin (l * d)`. -/
def mvarRegressor {d l : ℕ} (ySeq : ℕ → Fin d → ℝ) (t : ℕ) : Fin (l * d) → ℝ :=
  fun idx ↦ let p := finProdFinEquiv.symm idx; ySeq (t - p.1) p.2

lemma mvarRegressor_def {d l : ℕ} (ySeq : ℕ → Fin d → ℝ) (t : ℕ) :
    mvarRegressor (l := l) ySeq t =
      fun idx ↦ let p := finProdFinEquiv.symm idx; ySeq (t - p.1) p.2 := by rfl

@[simp, grind =]
lemma mvarRegressor_apply {d l : ℕ} (ySeq : ℕ → Fin d → ℝ) (t : ℕ) (idx : Fin (l * d)) :
    mvarRegressor ySeq t idx =
      ySeq (t - (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := by rfl

@[grind =]
lemma mvarRegressor_finProdFinEquiv {d l : ℕ} (ySeq : ℕ → Fin d → ℝ) (t : ℕ)
    (k : Fin l) (i : Fin d) :
    mvarRegressor ySeq t (finProdFinEquiv (k, i)) = ySeq (t - k) i := by
  rw [mvarRegressor_apply, finProdFinEquiv.symm_apply_apply]

/-- Horizontal block concatenation $\mathbf{C} = [\mathbf{C}_0, \dots, \mathbf{C}_{l-1}] \in
\mathbb{R}^{d \times (l \cdot d)}$ of $l$ lag coefficient matrices $\mathbf{C}_k \in
\mathbb{R}^{d \times d}$. -/
def mvarConcatMatrix {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin (l * d)) ℝ :=
  Matrix.of fun j idx ↦ let p := finProdFinEquiv.symm idx; C p.1 j p.2

lemma mvarConcatMatrix_def {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ) :
    mvarConcatMatrix C =
      Matrix.of fun j idx ↦ let p := finProdFinEquiv.symm idx; C p.1 j p.2 := by rfl

@[simp, grind =]
lemma mvarConcatMatrix_apply {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) (idx : Fin (l * d)) :
    mvarConcatMatrix C j idx =
      C (finProdFinEquiv.symm idx).1 j (finProdFinEquiv.symm idx).2 := by rfl

@[grind =]
lemma mvarConcatMatrix_finProdFinEquiv {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) (k : Fin l) (i : Fin d) :
    mvarConcatMatrix C j (finProdFinEquiv (k, i)) = C k j i := by
  rw [mvarConcatMatrix_apply, finProdFinEquiv.symm_apply_apply]

/-- Inverse block extraction recovering the $k$-th lag matrix $\mathbf{C}_k \in
\mathbb{R}^{d \times d}$ from a concatenated MVAR matrix $\mathbf{C} \in
\mathbb{R}^{d \times (l \cdot d)}$. -/
def mvarExtractBlock {d l : ℕ} (Cmat : Matrix (Fin d) (Fin (l * d)) ℝ) (k : Fin l) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j i ↦ Cmat j (finProdFinEquiv (k, i))

lemma mvarExtractBlock_def {d l : ℕ} (Cmat : Matrix (Fin d) (Fin (l * d)) ℝ) (k : Fin l) :
    mvarExtractBlock Cmat k = Matrix.of fun j i ↦ Cmat j (finProdFinEquiv (k, i)) := by rfl

@[simp, grind =]
lemma mvarExtractBlock_apply {d l : ℕ} (Cmat : Matrix (Fin d) (Fin (l * d)) ℝ)
    (k : Fin l) (j i : Fin d) :
    mvarExtractBlock Cmat k j i = Cmat j (finProdFinEquiv (k, i)) := by rfl

@[simp, grind =]
lemma mvarExtractBlock_mvarConcatMatrix {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ) :
    mvarExtractBlock (mvarConcatMatrix C) = C := by
  ext k j i
  rw [mvarExtractBlock_apply, mvarConcatMatrix_finProdFinEquiv]

@[simp, grind =]
lemma mvarConcatMatrix_mvarExtractBlock {d l : ℕ} (Cmat : Matrix (Fin d) (Fin (l * d)) ℝ) :
    mvarConcatMatrix (mvarExtractBlock Cmat) = Cmat := by
  ext j idx
  rw [mvarConcatMatrix_apply, mvarExtractBlock_apply, Prod.mk.eta,
    finProdFinEquiv.apply_symm_apply]

/-- Linear equivalence between $l$-tuples of $d \times d$ lag matrices and concatenated
$d \times (l \cdot d)$ MVAR forecasting matrices. -/
noncomputable def mvarConcatLinearEquiv (d l : ℕ) :
    (Fin l → Matrix (Fin d) (Fin d) ℝ) ≃ₗ[ℝ] Matrix (Fin d) (Fin (l * d)) ℝ where
  toFun := mvarConcatMatrix
  invFun := mvarExtractBlock
  left_inv := mvarExtractBlock_mvarConcatMatrix
  right_inv := mvarConcatMatrix_mvarExtractBlock
  map_add' C₁ C₂ := by ext j idx; simp
  map_smul' a C := by ext j idx; simp

@[simp, grind =]
lemma mvarConcatLinearEquiv_apply {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ) :
    mvarConcatLinearEquiv d l C = mvarConcatMatrix C := by rfl

@[simp, grind =]
lemma mvarConcatLinearEquiv_symm_apply {d l : ℕ} (Cmat : Matrix (Fin d) (Fin (l * d)) ℝ) :
    (mvarConcatLinearEquiv d l).symm Cmat = mvarExtractBlock Cmat := by rfl

/-- Exact compact-form MVAR identity: multiplying the block-concatenated matrix `mvarConcatMatrix C`
by the delay-coordinate regressor `mvarRegressor ySeq t` equals the lag-sum update
`mvarLagStep C ySeq t`. -/
theorem mvarConcatMatrix_mulVec_mvarRegressor {d l : ℕ}
    (C : Fin l → Matrix (Fin d) (Fin d) ℝ) (ySeq : ℕ → Fin d → ℝ) (t : ℕ) :
    mvarConcatMatrix C *ᵥ mvarRegressor ySeq t = mvarLagStep C ySeq t := by
  ext j
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    mvarLagStep_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mulVec, dotProduct]

/-- Number of scalar autoregressive parameters $T_c = l \cdot d^2$ in an order-$l$ MVAR model on a
$d$-dimensional latent space. -/
def mvarParamCount (d l : ℕ) : ℕ :=
  l * d ^ 2

lemma mvarParamCount_def (d l : ℕ) : mvarParamCount d l = l * d ^ 2 := by rfl

@[simp, grind =]
lemma mvarParamCount_apply (d l : ℕ) : mvarParamCount d l = l * d ^ 2 := by rfl

/-- The entry index set `Fin d × Fin (l * d)` of the MVAR matrix $\mathbf{C}$ has cardinality
`mvarParamCount d l = l * d ^ 2`. -/
theorem card_mvarConcatMatrix_entries (d l : ℕ) :
    Fintype.card (Fin d × Fin (l * d)) = mvarParamCount d l := by
  simp only [Fintype.card_prod, Fintype.card_fin, mvarParamCount_def, sq]
  ring

/-- The real vector-space dimension of `Matrix (Fin d) (Fin (l * d)) ℝ` equals
`mvarParamCount d l`. -/
theorem finrank_mvarConcatMatrix (d l : ℕ) :
    Module.finrank ℝ (Matrix (Fin d) (Fin (l * d)) ℝ) = mvarParamCount d l := by
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, Fintype.card_fin,
    mvarParamCount_def, sq]
  ring

/-- Benchmark MVAR parameter count for the selected Diffusion-Maps-informed ROM ($d = 10$,
$l = 8$): $T_c = 800$. -/
theorem mvarParamCount_dms_benchmark : mvarParamCount 10 8 = 800 := by
  norm_num [mvarParamCount_def]

/-- Benchmark MVAR parameter count for the selected POD-informed ROM ($d = 20$, $l = 5$):
$T_c = 2000$. -/
theorem mvarParamCount_pod_benchmark : mvarParamCount 20 5 = 2000 := by
  norm_num [mvarParamCount_def]

/-- Parsimony comparison between the selected DMs-ROM ($d = 10$, $l = 8$, $800$ parameters) and
POD-ROM ($d = 20$, $l = 5$, $2000$ parameters). -/
theorem mvarParamCount_dms_lt_pod : mvarParamCount 10 8 < mvarParamCount 20 5 := by
  norm_num [mvarParamCount_def]

/-- Predicate asserting that a sequence `ySeq : ℕ → Fin d → ℝ` evolves according to the order-$l$
MVAR recurrence `ySeq (t + 1) = mvarLagStep C ySeq t` for every `t` with `l ≤ t + 1`. -/
def IsMvarTrajectory {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (ySeq : ℕ → Fin d → ℝ) : Prop :=
  ∀ t : ℕ, l ≤ t + 1 → ySeq (t + 1) = mvarLagStep C ySeq t

lemma isMvarTrajectory_def {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (ySeq : ℕ → Fin d → ℝ) :
    IsMvarTrajectory C ySeq ↔ ∀ t : ℕ, l ≤ t + 1 → ySeq (t + 1) = mvarLagStep C ySeq t := by rfl

/-- Autoregressive trajectory rollout extending an initial history `init : ℕ → Fin d → ℝ` on
`0, ..., l - 1` forward in time via the order-$l$ MVAR recurrence. -/
noncomputable def mvarRollout {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (init : ℕ → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => init 0
  | t + 1 =>
    if t + 1 < l then init (t + 1)
    else ∑ k : Fin l, C k *ᵥ mvarRollout C init (t - k)
termination_by n => n
decreasing_by omega

@[simp]
lemma mvarRollout_zero {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (init : ℕ → Fin d → ℝ) :
    mvarRollout C init 0 = init 0 := by rw [mvarRollout]

/-- `mvarRollout C init` agrees with `init` at `t = 0` and on every initial lag step `t < l`. -/
lemma mvarRollout_eq_init_of_lt {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (init : ℕ → Fin d → ℝ) {t : ℕ} (ht : t < l) :
    mvarRollout C init t = init t := by
  cases t with
  | zero => simp
  | succ n => simp [mvarRollout, ht]

/-- `mvarRollout C init` satisfies `IsMvarTrajectory C` for every coefficient tuple `C` and initial
sequence `init`. -/
theorem isMvarTrajectory_mvarRollout {d l : ℕ} (C : Fin l → Matrix (Fin d) (Fin d) ℝ)
    (init : ℕ → Fin d → ℝ) :
    IsMvarTrajectory C (mvarRollout C init) := by
  intro t hl
  have hnot : ¬ t + 1 < l := not_lt.mpr hl
  simp [mvarRollout, hnot, mvarLagStep_def]

/-- Companion state-space shift operator on delay-coordinate windows `r : Fin (l * d) → ℝ`:
lag `0` is updated to the one-step forecast `C *ᵥ r`, while lag `k + 1` shifts from lag `k`. -/
noncomputable def mvarWindowShift {d l : ℕ} (C : Matrix (Fin d) (Fin (l * d)) ℝ)
    (r : Fin (l * d) → ℝ) : Fin (l * d) → ℝ :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    if h0 : (p.1 : ℕ) = 0 then (C *ᵥ r) p.2
    else r (finProdFinEquiv (⟨(p.1 : ℕ) - 1, by omega⟩, p.2))

lemma mvarWindowShift_def {d l : ℕ} (C : Matrix (Fin d) (Fin (l * d)) ℝ)
    (r : Fin (l * d) → ℝ) :
    mvarWindowShift C r =
      fun idx ↦
        let p := finProdFinEquiv.symm idx
        if _ : (p.1 : ℕ) = 0 then (C *ᵥ r) p.2
        else r (finProdFinEquiv (⟨(p.1 : ℕ) - 1, by omega⟩, p.2)) := by rfl

@[simp, grind =]
lemma mvarWindowShift_zero_lag {d l : ℕ} (C : Matrix (Fin d) (Fin (l * d)) ℝ)
    (r : Fin (l * d) → ℝ) (hl : 0 < l) (i : Fin d) :
    mvarWindowShift C r (finProdFinEquiv (⟨0, hl⟩, i)) = (C *ᵥ r) i := by
  rw [mvarWindowShift_def]
  simp only [finProdFinEquiv.symm_apply_apply, Fin.val_mk, dite_true]

@[simp, grind =]
lemma mvarWindowShift_succ_lag {d l : ℕ} (C : Matrix (Fin d) (Fin (l * d)) ℝ)
    (r : Fin (l * d) → ℝ) {k : ℕ} (hk : k + 1 < l) (i : Fin d) :
    mvarWindowShift C r (finProdFinEquiv (⟨k + 1, hk⟩, i)) =
      r (finProdFinEquiv (⟨k, Nat.lt_of_succ_lt hk⟩, i)) := by
  rw [mvarWindowShift_def]
  simp only [finProdFinEquiv.symm_apply_apply, Fin.val_mk, Nat.succ_ne_zero, dite_false,
    Nat.add_sub_cancel]

/-- One-step delay-window shift identity: whenever `ySeq (t + 1) = C *ᵥ mvarRegressor ySeq t`,
applying `mvarWindowShift C` to `mvarRegressor ySeq t` yields `mvarRegressor ySeq (t + 1)`. -/
theorem mvarWindowShift_mvarRegressor {d l : ℕ} (C : Matrix (Fin d) (Fin (l * d)) ℝ)
    {ySeq : ℕ → Fin d → ℝ} {t : ℕ}
    (hstep : ySeq (t + 1) = C *ᵥ mvarRegressor ySeq t) :
    mvarWindowShift C (mvarRegressor ySeq t) = mvarRegressor ySeq (t + 1) := by
  ext idx
  obtain ⟨⟨⟨k, hk⟩, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  cases k with
  | zero =>
    rw [mvarWindowShift_zero_lag C _ hk i, mvarRegressor_finProdFinEquiv, Fin.val_mk,
      Nat.sub_zero, hstep]
  | succ m =>
    rw [mvarWindowShift_succ_lag C _ hk i, mvarRegressor_finProdFinEquiv,
      mvarRegressor_finProdFinEquiv]
    simp

/-- Multi-step state-space rollout agreement: for any trajectory satisfying `IsMvarTrajectory C`
and any initial window time `t₀` with `l ≤ t₀ + 1`, iterating `mvarWindowShift (mvarConcatMatrix C)`
`s` times on `mvarRegressor ySeq t₀` produces `mvarRegressor ySeq (t₀ + s)`. -/
theorem mvarWindowShift_iterate_mvarRegressor {d l : ℕ}
    {C : Fin l → Matrix (Fin d) (Fin d) ℝ} {ySeq : ℕ → Fin d → ℝ}
    (htraj : IsMvarTrajectory C ySeq) {t₀ : ℕ} (hl : l ≤ t₀ + 1) (s : ℕ) :
    (mvarWindowShift (mvarConcatMatrix C))^[s] (mvarRegressor ySeq t₀) =
      mvarRegressor ySeq (t₀ + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc]
    apply mvarWindowShift_mvarRegressor
    rw [mvarConcatMatrix_mulVec_mvarRegressor]
    exact htraj (t₀ + s) (by omega)

/-- Extracting the lag-`0` block after `s` iterations of `mvarWindowShift (mvarConcatMatrix C)`
recovers the exact latent state `ySeq (t₀ + s)` whenever `0 < l` and `l ≤ t₀ + 1`. -/
theorem mvarWindowShift_iterate_zero_lag {d l : ℕ}
    {C : Fin l → Matrix (Fin d) (Fin d) ℝ} {ySeq : ℕ → Fin d → ℝ}
    (htraj : IsMvarTrajectory C ySeq) (hl_pos : 0 < l) {t₀ : ℕ} (hl : l ≤ t₀ + 1) (s : ℕ) :
    (fun i : Fin d ↦
      ((mvarWindowShift (mvarConcatMatrix C))^[s] (mvarRegressor ySeq t₀))
        (finProdFinEquiv (⟨0, hl_pos⟩, i))) =
      ySeq (t₀ + s) := by
  ext i
  rw [mvarWindowShift_iterate_mvarRegressor htraj hl s, mvarRegressor_finProdFinEquiv,
    Fin.val_mk, Nat.sub_zero]

end MvarDynamics

/-! ### 2. Multi-Trajectory Ordinary Least Squares Estimation and BIC -/

section MvarOlsAndBic

/-- Total squared Euclidean prediction error across `Nic` latent sequences over `Nt - l` transition
steps $(t = l - 1 + s \mapsto l + s)$:
$\sum_{n=0}^{N_{\mathrm{ic}}-1} \sum_{s=0}^{N_t - l - 1}
  \|\mathbf{y}^{(n)}(l + s) - \mathbf{C}\mathbf{r}^{(n)}(l - 1 + s)\|_2^2$. -/
noncomputable def mvarMultiSeqError {d l Nic Nt : ℕ}
    (yEns : Fin Nic → ℕ → Fin d → ℝ) (C : Matrix (Fin d) (Fin (l * d)) ℝ) : ℝ :=
  ∑ n : Fin Nic, ∑ s : Fin (Nt - l),
    ‖WithLp.toLp 2 (yEns n (l + s) - C *ᵥ mvarRegressor (yEns n) (l - 1 + s))‖ ^ 2

lemma mvarMultiSeqError_def {d l Nic Nt : ℕ}
    (yEns : Fin Nic → ℕ → Fin d → ℝ) (C : Matrix (Fin d) (Fin (l * d)) ℝ) :
    mvarMultiSeqError (Nt := Nt) yEns C =
      ∑ n : Fin Nic, ∑ s : Fin (Nt - l),
        ‖WithLp.toLp 2 (yEns n (l + s) - C *ᵥ mvarRegressor (yEns n) (l - 1 + s))‖ ^ 2 := by rfl

/-- Nonnegativity of the multi-trajectory MVAR squared prediction error. -/
lemma mvarMultiSeqError_nonneg {d l Nic Nt : ℕ}
    (yEns : Fin Nic → ℕ → Fin d → ℝ) (C : Matrix (Fin d) (Fin (l * d)) ℝ) :
    0 ≤ mvarMultiSeqError (Nt := Nt) yEns C := by
  rw [mvarMultiSeqError_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Stacked design matrix
$\mathbf{R} \in \mathbb{R}^{(N_{\mathrm{ic}}(N_t - l)) \times (l \cdot d)}$ whose row
`finProdFinEquiv (n, s)` is the delay regressor `mvarRegressor (yEns n) (l - 1 + s)`. -/
def mvarDesignMatrix {d l Nic Nt : ℕ} (yEns : Fin Nic → ℕ → Fin d → ℝ) :
    Matrix (Fin (Nic * (Nt - l))) (Fin (l * d)) ℝ :=
  Matrix.of fun m idx ↦ let p := finProdFinEquiv.symm m; mvarRegressor (yEns p.1) (l - 1 + p.2) idx

lemma mvarDesignMatrix_def {d l Nic Nt : ℕ} (yEns : Fin Nic → ℕ → Fin d → ℝ) :
    mvarDesignMatrix (l := l) (Nt := Nt) yEns =
      Matrix.of fun m idx ↦
        let p := finProdFinEquiv.symm m
        mvarRegressor (yEns p.1) (l - 1 + p.2) idx := by rfl

@[simp, grind =]
lemma mvarDesignMatrix_finProdFinEquiv {d l Nic Nt : ℕ}
    (yEns : Fin Nic → ℕ → Fin d → ℝ) (n : Fin Nic) (s : Fin (Nt - l)) (idx : Fin (l * d)) :
    mvarDesignMatrix (l := l) (Nt := Nt) yEns (finProdFinEquiv (n, s)) idx =
      mvarRegressor (yEns n) (l - 1 + s) idx := by
  rw [mvarDesignMatrix_def, Matrix.of_apply]
  simp only [finProdFinEquiv.symm_apply_apply]

/-- Stacked target matrix $\mathbf{Y} \in \mathbb{R}^{(N_{\mathrm{ic}}(N_t - l)) \times d}$ whose
row `finProdFinEquiv (n, s)` is the next latent state `yEns n (l + s)`. -/
def mvarTargetMatrix {d l Nic Nt : ℕ} (yEns : Fin Nic → ℕ → Fin d → ℝ) :
    Matrix (Fin (Nic * (Nt - l))) (Fin d) ℝ :=
  Matrix.of fun m j ↦ let p := finProdFinEquiv.symm m; yEns p.1 (l + p.2) j

lemma mvarTargetMatrix_def {d l Nic Nt : ℕ} (yEns : Fin Nic → ℕ → Fin d → ℝ) :
    mvarTargetMatrix (l := l) (Nt := Nt) yEns =
      Matrix.of fun m j ↦ let p := finProdFinEquiv.symm m; yEns p.1 (l + p.2) j := by rfl

@[simp, grind =]
lemma mvarTargetMatrix_finProdFinEquiv {d l Nic Nt : ℕ}
    (yEns : Fin Nic → ℕ → Fin d → ℝ) (n : Fin Nic) (s : Fin (Nt - l)) (j : Fin d) :
    mvarTargetMatrix (l := l) (Nt := Nt) yEns (finProdFinEquiv (n, s)) j =
      yEns n (l + s) j := by
  rw [mvarTargetMatrix_def, Matrix.of_apply]
  simp only [finProdFinEquiv.symm_apply_apply]

/-- Horizon and lag-index bounds: when `1 ≤ l`, every transition index `s : Fin (Nt - l)` satisfies
`(l - 1 + s) + 1 = l + s < Nt` and every lag `k : Fin l` satisfies `(k : ℕ) ≤ l - 1 + s`. -/
lemma mvarTransition_bounds {l Nt : ℕ} (hl : 1 ≤ l) (s : Fin (Nt - l)) (k : Fin l) :
    (l - 1 + (s : ℕ)) + 1 = l + (s : ℕ) ∧ l + (s : ℕ) < Nt ∧ (k : ℕ) ≤ l - 1 + (s : ℕ) := by
  have hs := s.isLt
  have hk := k.isLt
  omega

/-- Matrix Ordinary Least Squares Frobenius-norm objective
$\|\mathbf{Y} - \mathbf{R}\mathbf{C}^{\mathsf{T}}\|_F^2 =
  \sum_{m} \sum_{j} (Y_{m,j} - (\mathbf{R}\mathbf{C}^{\mathsf{T}})_{m,j})^2$. -/
def mvarMatrixOlsObjective {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin p) ℝ) : ℝ :=
  ∑ m : Fin Mreg, ∑ j : Fin d, (Y m j - (R * Cᵀ) m j) ^ 2

lemma mvarMatrixOlsObjective_def {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin p) ℝ) :
    mvarMatrixOlsObjective R Y C = ∑ m : Fin Mreg, ∑ j : Fin d, (Y m j - (R * Cᵀ) m j) ^ 2 := by rfl

@[simp, grind =]
lemma mvarMatrixOlsObjective_apply {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin p) ℝ) :
    mvarMatrixOlsObjective R Y C = ∑ m : Fin Mreg, ∑ j : Fin d, (Y m j - (R * Cᵀ) m j) ^ 2 := by rfl

/-- Nonnegativity of `mvarMatrixOlsObjective`. -/
lemma mvarMatrixOlsObjective_nonneg {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin p) ℝ) :
    0 ≤ mvarMatrixOlsObjective R Y C := by
  rw [mvarMatrixOlsObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Decomposition of the matrix OLS objective into `d` independent vector OLS objectives
`ProbabilityTheory.olsObjective` along the output coordinates `j : Fin d`. -/
theorem mvarMatrixOlsObjective_eq_sum_olsObjective {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin p) ℝ) :
    mvarMatrixOlsObjective R Y C =
      ∑ j : Fin d, ProbabilityTheory.olsObjective R (fun m ↦ Y m j) (fun idx ↦ C j idx) := by
  rw [mvarMatrixOlsObjective_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.olsObjective_def]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Exact equivalence between the multi-trajectory MVAR prediction error `mvarMultiSeqError yEns C`
and the stacked matrix OLS objective on `mvarDesignMatrix yEns` and `mvarTargetMatrix yEns`. -/
theorem mvarMultiSeqError_eq_mvarMatrixOlsObjective {d l Nic Nt : ℕ}
    (yEns : Fin Nic → ℕ → Fin d → ℝ) (C : Matrix (Fin d) (Fin (l * d)) ℝ) :
    mvarMultiSeqError (Nt := Nt) yEns C =
      mvarMatrixOlsObjective (mvarDesignMatrix (l := l) (Nt := Nt) yEns)
        (mvarTargetMatrix (l := l) (Nt := Nt) yEns) C := by
  rw [mvarMatrixOlsObjective_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    mvarMultiSeqError_def]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfit : (mvarDesignMatrix (l := l) (Nt := Nt) yEns * Cᵀ) (finProdFinEquiv (n, s)) j =
      (C *ᵥ mvarRegressor (yEns n) (l - 1 + s)) j := by
    simp only [Matrix.mul_apply, mvarDesignMatrix_finProdFinEquiv, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  rw [hfit, mvarTargetMatrix_finProdFinEquiv]
  simp [Real.norm_eq_abs, sq_abs]

/-- Closed-form matrix Ordinary Least Squares estimator
$\hat{\mathbf{C}} =
  ((\mathbf{R}^{\mathsf{T}}\mathbf{R})^{-1}\mathbf{R}^{\mathsf{T}}\mathbf{Y})^{\mathsf{T}}$,
so that $\hat{\mathbf{C}}^{\mathsf{T}} = (\mathbf{R}^{\mathsf{T}}\mathbf{R})^{-1}
\mathbf{R}^{\mathsf{T}}\mathbf{Y}$. -/
noncomputable def mvarOlsEstimate {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ) :
    Matrix (Fin d) (Fin p) ℝ :=
  ((Rᵀ * R)⁻¹ * Rᵀ * Y)ᵀ

lemma mvarOlsEstimate_def {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ) :
    mvarOlsEstimate R Y = ((Rᵀ * R)⁻¹ * Rᵀ * Y)ᵀ := by rfl

/-- Transpose form of the closed-form MVAR OLS estimator:
$(\hat{\mathbf{C}})^{\mathsf{T}} = (\mathbf{R}^{\mathsf{T}}\mathbf{R})^{-1}
\mathbf{R}^{\mathsf{T}}\mathbf{Y}$. -/
@[simp, grind =]
theorem transpose_mvarOlsEstimate {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ) :
    (mvarOlsEstimate R Y)ᵀ = (Rᵀ * R)⁻¹ * Rᵀ * Y := by
  rw [mvarOlsEstimate_def, Matrix.transpose_transpose]

/-- Each row `j : Fin d` of `mvarOlsEstimate R Y` agrees with the single-response estimator
`ProbabilityTheory.multipleOlsEstimate R (fun m ↦ Y m j)`. -/
theorem mvarOlsEstimate_row_eq_multipleOlsEstimate {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ) (j : Fin d) :
    (fun idx ↦ mvarOlsEstimate R Y j idx) =
      ProbabilityTheory.multipleOlsEstimate R (fun m ↦ Y m j) := by
  ext idx
  rw [mvarOlsEstimate_def, Matrix.transpose_apply, ProbabilityTheory.multipleOlsEstimate_def,
    ProbabilityTheory.gramMatrix_def, Matrix.mulVec_mulVec]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma isMinOn_mvarMatrixOlsObjective_iff_forall_row {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin p) ℝ) :
    IsMinOn (mvarMatrixOlsObjective R Y) Set.univ C ↔
      ∀ j : Fin d,
        IsMinOn (ProbabilityTheory.olsObjective R (fun m ↦ Y m j))
          Set.univ (fun idx ↦ C j idx) := by
  refine ⟨fun hmin j β _ ↦ ?_, fun hrows C' _ ↦ ?_⟩
  · change ProbabilityTheory.olsObjective R (fun m ↦ Y m j) (fun idx ↦ C j idx) ≤
      ProbabilityTheory.olsObjective R (fun m ↦ Y m j) β
    let C' : Matrix (Fin d) (Fin p) ℝ :=
      Matrix.of fun j' idx ↦ if j' = j then β idx else C j' idx
    have hle : mvarMatrixOlsObjective R Y C ≤ mvarMatrixOlsObjective R Y C' :=
      hmin (Set.mem_univ C')
    rw [mvarMatrixOlsObjective_eq_sum_olsObjective,
      mvarMatrixOlsObjective_eq_sum_olsObjective] at hle
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hle
    have hrest :
        (∑ j' ∈ Finset.univ.erase j,
          ProbabilityTheory.olsObjective R (fun m ↦ Y m j') (fun idx ↦ C' j' idx)) =
        ∑ j' ∈ Finset.univ.erase j,
          ProbabilityTheory.olsObjective R (fun m ↦ Y m j') (fun idx ↦ C j' idx) := by
      refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      have hjne : j' ≠ j := Finset.ne_of_mem_erase hj'
      simp [C', hjne]
    have hj : (fun idx ↦ C' j idx) = β := by ext idx; simp [C']
    rw [hrest, hj] at hle
    linarith
  · change mvarMatrixOlsObjective R Y C ≤ mvarMatrixOlsObjective R Y C'
    rw [mvarMatrixOlsObjective_eq_sum_olsObjective, mvarMatrixOlsObjective_eq_sum_olsObjective]
    exact Finset.sum_le_sum fun j _ ↦ hrows j (Set.mem_univ _)

/-- Unconditional normal-equations characterization for matrix OLS: `C` globally minimizes
`mvarMatrixOlsObjective R Y` on `Set.univ` if and only if `(Rᵀ * R) * Cᵀ = Rᵀ * Y`. -/
theorem isMinOn_mvarMatrixOlsObjective_iff_normalEq {Mreg p d : ℕ}
    (R : Matrix (Fin Mreg) (Fin p) ℝ) (Y : Matrix (Fin Mreg) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin p) ℝ) :
    IsMinOn (mvarMatrixOlsObjective R Y) Set.univ C ↔ (Rᵀ * R) * Cᵀ = Rᵀ * Y := by
  rw [isMinOn_mvarMatrixOlsObjective_iff_forall_row]
  simp_rw [ProbabilityTheory.isMinOn_olsObjective_iff_normalEq, ProbabilityTheory.gramMatrix_def]
  refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · ext idx j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (h j) idx
  · ext idx
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h idx) j

/-- Full-column-rank characterizations for the stacked MVAR design matrix `mvarDesignMatrix yEns`:
positive definiteness and determinant invertibility of `Rᵀ * R` are both equivalent to injectivity
of `R.mulVec`. -/
theorem posDef_and_isUnit_det_mvarDesignMatrix_iff {d l Nic Nt : ℕ}
    (yEns : Fin Nic → ℕ → Fin d → ℝ) :
    let R := mvarDesignMatrix (l := l) (Nt := Nt) yEns
    ((Rᵀ * R).PosDef ↔ Function.Injective R.mulVec) ∧
      (IsUnit (Rᵀ * R).det ↔ Function.Injective R.mulVec) :=
  ⟨ProbabilityTheory.posDef_gramMatrix_iff_injective _,
    ProbabilityTheory.isUnit_det_gramMatrix_iff_injective _⟩

/-- Unique global minimizer of `mvarMatrixOlsObjective R Y` under full column rank: when
`R.mulVec` is injective, `C` minimizes `mvarMatrixOlsObjective R Y` on `Set.univ` if and only if
`C = mvarOlsEstimate R Y`. -/
theorem isMinOn_mvarMatrixOlsObjective_iff_eq_mvarOlsEstimate {Mreg p d : ℕ}
    {R : Matrix (Fin Mreg) (Fin p) ℝ} (hR : Function.Injective R.mulVec)
    (Y : Matrix (Fin Mreg) (Fin d) ℝ) (C : Matrix (Fin d) (Fin p) ℝ) :
    IsMinOn (mvarMatrixOlsObjective R Y) Set.univ C ↔ C = mvarOlsEstimate R Y := by
  have hunit : IsUnit (ProbabilityTheory.gramMatrix R).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective R).mpr hR
  rw [isMinOn_mvarMatrixOlsObjective_iff_forall_row]
  simp_rw [ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit,
    ← mvarOlsEstimate_row_eq_multipleOlsEstimate]
  exact ⟨fun h ↦ by ext j idx; exact congrFun (h j) idx, fun h j ↦ by subst h; rfl⟩

/-- Positive-definite Gram-matrix specialization: when `(Rᵀ * R).PosDef`, `mvarOlsEstimate R Y` is
the unique global minimizer of `mvarMatrixOlsObjective R Y`. -/
theorem isMinOn_mvarMatrixOlsObjective_iff_eq_mvarOlsEstimate_of_posDef {Mreg p d : ℕ}
    {R : Matrix (Fin Mreg) (Fin p) ℝ} (hR : (Rᵀ * R).PosDef)
    (Y : Matrix (Fin Mreg) (Fin d) ℝ) (C : Matrix (Fin d) (Fin p) ℝ) :
    IsMinOn (mvarMatrixOlsObjective R Y) Set.univ C ↔ C = mvarOlsEstimate R Y :=
  isMinOn_mvarMatrixOlsObjective_iff_eq_mvarOlsEstimate
    ((ProbabilityTheory.posDef_gramMatrix_iff_injective R).mp hR) Y C

/-- Unique global minimizer of `mvarMultiSeqError yEns` under full column rank of the stacked
design matrix `mvarDesignMatrix yEns`. -/
theorem isMinOn_mvarMultiSeqError_iff_eq_mvarOlsEstimate {d l Nic Nt : ℕ}
    {yEns : Fin Nic → ℕ → Fin d → ℝ}
    (hR : Function.Injective (mvarDesignMatrix (l := l) (Nt := Nt) yEns).mulVec)
    (C : Matrix (Fin d) (Fin (l * d)) ℝ) :
    IsMinOn (mvarMultiSeqError (Nt := Nt) yEns) Set.univ C ↔
      C = mvarOlsEstimate (mvarDesignMatrix (l := l) (Nt := Nt) yEns)
        (mvarTargetMatrix (l := l) (Nt := Nt) yEns) := by
  have hfun : mvarMultiSeqError (Nt := Nt) yEns =
      mvarMatrixOlsObjective (mvarDesignMatrix (l := l) (Nt := Nt) yEns)
        (mvarTargetMatrix (l := l) (Nt := Nt) yEns) :=
    funext (mvarMultiSeqError_eq_mvarMatrixOlsObjective yEns)
  rw [hfun, isMinOn_mvarMatrixOlsObjective_iff_eq_mvarOlsEstimate hR]

/-- Exact noiseless matrix OLS recovery: if `R.mulVec` is injective and `Y = R * C₀ᵀ`, then
`mvarOlsEstimate R Y = C₀` and the residual objective vanishes. -/
theorem mvarOlsEstimate_eq_of_noiseless {Mreg p d : ℕ}
    {R : Matrix (Fin Mreg) (Fin p) ℝ} (hR : Function.Injective R.mulVec)
    (C₀ : Matrix (Fin d) (Fin p) ℝ) {Y : Matrix (Fin Mreg) (Fin d) ℝ}
    (hY : Y = R * C₀ᵀ) :
    mvarOlsEstimate R Y = C₀ ∧ mvarMatrixOlsObjective R Y (mvarOlsEstimate R Y) = 0 := by
  have hzero : mvarMatrixOlsObjective R Y C₀ = 0 := by simp [hY]
  have hmin : IsMinOn (mvarMatrixOlsObjective R Y) Set.univ C₀ := fun C _ ↦ by
    change mvarMatrixOlsObjective R Y C₀ ≤ mvarMatrixOlsObjective R Y C
    rw [hzero]
    exact mvarMatrixOlsObjective_nonneg R Y C
  have heq : C₀ = mvarOlsEstimate R Y :=
    (isMinOn_mvarMatrixOlsObjective_iff_eq_mvarOlsEstimate hR Y C₀).mp hmin
  exact ⟨heq.symm, heq ▸ hzero⟩

/-- Exact multi-trajectory MVAR coefficient recovery: if `1 ≤ l`, every sequence in `yEns`
satisfies `IsMvarTrajectory C₀ (yEns n)`, and `mvarDesignMatrix yEns` has full column rank, then
`mvarOlsEstimate` recovers `mvarConcatMatrix C₀` with zero multi-sequence error. -/
theorem mvarOlsEstimate_recover_mvarConcatMatrix {d l Nic Nt : ℕ}
    (hl : 1 ≤ l) {C₀ : Fin l → Matrix (Fin d) (Fin d) ℝ}
    {yEns : Fin Nic → ℕ → Fin d → ℝ}
    (htraj : ∀ n : Fin Nic, IsMvarTrajectory C₀ (yEns n))
    (hR : Function.Injective (mvarDesignMatrix (l := l) (Nt := Nt) yEns).mulVec) :
    mvarOlsEstimate (mvarDesignMatrix (l := l) (Nt := Nt) yEns)
        (mvarTargetMatrix (l := l) (Nt := Nt) yEns) = mvarConcatMatrix C₀ ∧
      mvarMultiSeqError (Nt := Nt) yEns (mvarConcatMatrix C₀) = 0 := by
  have hY : mvarTargetMatrix (l := l) (Nt := Nt) yEns =
      mvarDesignMatrix (l := l) (Nt := Nt) yEns * (mvarConcatMatrix C₀)ᵀ := by
    ext m j
    obtain ⟨⟨n, s⟩, rfl⟩ := finProdFinEquiv.surjective m
    have hstep : yEns n (l + s) = mvarConcatMatrix C₀ *ᵥ mvarRegressor (yEns n) (l - 1 + s) := by
      have ht : l + (s : ℕ) = (l - 1 + (s : ℕ)) + 1 := by omega
      rw [ht, htraj n (l - 1 + s) (by omega), mvarConcatMatrix_mulVec_mvarRegressor]
    rw [mvarTargetMatrix_finProdFinEquiv, hstep]
    simp only [Matrix.mul_apply, mvarDesignMatrix_finProdFinEquiv, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  obtain ⟨hest, hobj⟩ := mvarOlsEstimate_eq_of_noiseless hR (mvarConcatMatrix C₀) hY
  rw [hest] at hobj
  rw [mvarMultiSeqError_eq_mvarMatrixOlsObjective]
  exact ⟨hest, hobj⟩

/-- Concrete non-vacuity witness (`d = 2, l = 1, Nic = 2, Nt = 2`): two genuine MVAR trajectories
generated by `mvarRollout` from linearly independent initial states produce an invertible design
matrix and recover the exact $2 \times 2$ transition matrix via `mvarOlsEstimate`. -/
theorem mvarOlsEstimate_nonvacuity_witness :
    let C₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![2, -1], ![0, 3]]
    let yEns : Fin 2 → ℕ → Fin 2 → ℝ :=
      ![mvarRollout C₀ fun _ ↦ ![1, 0], mvarRollout C₀ fun _ ↦ ![0, 1]]
    Function.Injective (mvarDesignMatrix (l := 1) (Nt := 2) yEns).mulVec ∧
      mvarOlsEstimate (mvarDesignMatrix (l := 1) (Nt := 2) yEns)
        (mvarTargetMatrix (l := 1) (Nt := 2) yEns) = mvarConcatMatrix C₀ ∧
      mvarMultiSeqError (Nt := 2) yEns (mvarConcatMatrix C₀) = 0 := by
  intro C₀ yEns
  have htraj : ∀ n : Fin 2, IsMvarTrajectory C₀ (yEns n) := fun n ↦ by
    fin_cases n <;> exact isMvarTrajectory_mvarRollout C₀ _
  have hR_eq : mvarDesignMatrix (l := 1) (Nt := 2) yEns = 1 := by
    ext m idx
    fin_cases m <;> fin_cases idx <;>
      simp [yEns, mvarDesignMatrix_def, finProdFinEquiv, Fin.divNat, Fin.modNat]
  have hinj : Function.Injective (mvarDesignMatrix (l := 1) (Nt := 2) yEns).mulVec := by
    rw [hR_eq]
    intro u v huv
    simpa [Matrix.one_mulVec] using huv
  exact ⟨hinj, (mvarOlsEstimate_recover_mvarConcatMatrix le_rfl htraj hinj).1,
    (mvarOlsEstimate_recover_mvarConcatMatrix le_rfl htraj hinj).2⟩

/-- Bayesian Information Criterion (BIC) for lag selection in an order-$l$ MVAR model on a
$d$-dimensional latent space with sample size $N_\tau$ and maximized likelihood $\hat{\mathcal{L}}$:
$\mathrm{BIC}(l) = -2 \log(\hat{\mathcal{L}}) + \log(N_\tau) \cdot (l \cdot d^2)$. -/
noncomputable def mvarBic (d Nτ l : ℕ) (Lhat : ℝ) : ℝ :=
  -2 * Real.log Lhat + Real.log (Nτ : ℝ) * (mvarParamCount d l : ℝ)

lemma mvarBic_def (d Nτ l : ℕ) (Lhat : ℝ) :
    mvarBic d Nτ l Lhat =
      -2 * Real.log Lhat + Real.log (Nτ : ℝ) * (mvarParamCount d l : ℝ) := by rfl

@[simp, grind =]
lemma mvarBic_apply (d Nτ l : ℕ) (Lhat : ℝ) :
    mvarBic d Nτ l Lhat =
      -2 * Real.log Lhat + Real.log (Nτ : ℝ) * (mvarParamCount d l : ℝ) := by rfl

/-- Likelihood monotonicity of BIC: for positive likelihoods `0 < L₁ ≤ L₂`, higher likelihood
yields smaller or equal BIC at fixed lag `l`. -/
theorem mvarBic_antitone_likelihood (d Nτ l : ℕ) {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) :
    mvarBic d Nτ l L₂ ≤ mvarBic d Nτ l L₁ := by
  have hlog : Real.log L₁ ≤ Real.log L₂ := Real.log_le_log hL₁ hL
  simp only [mvarBic_def]
  linarith

/-- Strict complexity monotonicity of BIC in the lag order: for sample size `2 ≤ Nτ`, positive
latent dimension `0 < d`, and `l₁ < l₂`, `mvarBic d Nτ l₁ Lhat < mvarBic d Nτ l₂ Lhat`. -/
theorem mvarBic_strictMono_lag {d Nτ l₁ l₂ : ℕ}
    (hNτ : 2 ≤ Nτ) (hd : 0 < d) (hl : l₁ < l₂) (Lhat : ℝ) :
    mvarBic d Nτ l₁ Lhat < mvarBic d Nτ l₂ Lhat := by
  have hNτ1 : (1 : ℝ) < (Nτ : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hNτ)
  have hlog : 0 < Real.log (Nτ : ℝ) := Real.log_pos hNτ1
  have hparam_lt : mvarParamCount d l₁ < mvarParamCount d l₂ := by
    rw [mvarParamCount_def, mvarParamCount_def]
    exact Nat.mul_lt_mul_of_pos_right hl (pow_pos hd 2)
  have hparam_real : (mvarParamCount d l₁ : ℝ) < (mvarParamCount d l₂ : ℝ) := by
    exact_mod_cast hparam_lt
  simp only [mvarBic_def]
  linarith [mul_lt_mul_of_pos_left hparam_real hlog]

/-- Complexity monotonicity of BIC in the lag order: for `2 ≤ Nτ`, `0 < d`, and `l₁ ≤ l₂`,
`mvarBic d Nτ l₁ Lhat ≤ mvarBic d Nτ l₂ Lhat`. -/
theorem mvarBic_mono_lag {d Nτ l₁ l₂ : ℕ}
    (hNτ : 2 ≤ Nτ) (hd : 0 < d) (hl : l₁ ≤ l₂) (Lhat : ℝ) :
    mvarBic d Nτ l₁ Lhat ≤ mvarBic d Nτ l₂ Lhat := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · exact le_rfl
  · exact (mvarBic_strictMono_lag hNτ hd hlt Lhat).le

end MvarOlsAndBic

/-! ### 3. Wasserstein-1 Optimal Transport and $L^2$ Reconstruction Error Metrics -/

section WassersteinAndL2Metrics

/-- Extended-nonnegative-real Wasserstein-1 optimal transport distance on Borel measures over the
two-dimensional spatial domain `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def wasserstein1EDist (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 μ ν

lemma wasserstein1EDist_def (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    wasserstein1EDist μ ν = TauCeti.wassersteinEDist 1 μ ν := by rfl

/-- Real-valued Wasserstein-1 optimal transport distance $W_1(\mu, \nu) \in \mathbb{R}$ on Borel
measures over `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def wasserstein1Dist (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (TauCeti.wassersteinEDist 1 μ ν).toReal

lemma wasserstein1Dist_def (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    wasserstein1Dist μ ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by rfl

@[grind =]
lemma wasserstein1Dist_eq_toReal (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    wasserstein1Dist μ ν = (wasserstein1EDist μ ν).toReal := by rfl

/-- Kantorovich primal coupling characterization of `wasserstein1EDist`: infimum of the expected
Euclidean transport cost $\int \|z_1 - z_2\|_2 \, d\gamma$ over all couplings
`TauCeti.IsCoupling γ μ ν`. -/
theorem wasserstein1EDist_eq_iInf_lintegral
    (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    wasserstein1EDist μ ν =
      ⨅ (γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
        (_ : TauCeti.IsCoupling γ μ ν), ∫⁻ z, edist z.1 z.2 ∂γ := by
  rw [wasserstein1EDist_def, TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    TauCeti.transportCost_def]

/-- Finiteness of `wasserstein1EDist μ ν` for probability measures on $\mathbb{R}^2$ with finite
first moments. -/
theorem wasserstein1EDist_ne_top_of_hasFiniteMoment
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    wasserstein1EDist μ ν ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).mp hν

private lemma integrable_norm_sub_of_isCoupling
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγ : TauCeti.IsCoupling γ μ ν)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖z.1 - z.2‖) γ := by
  let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.2 - z.1)
      1 γ :=
    TauCeti.memLp_sub_of_hasFiniteMoment (hγ.fst_eq ▸ hμ) (hγ.snd_eq ▸ hν)
  exact (memLp_one_iff_integrable.mp hmem).norm.congr (.of_forall fun z ↦ norm_sub_rev z.2 z.1)

private lemma lintegral_edist_eq_ofReal_integral_norm_sub
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    {γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγ : TauCeti.IsCoupling γ μ ν)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∫⁻ z, edist z.1 z.2 ∂γ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂γ) := by
  have hint := integrable_norm_sub_of_isCoupling hγ hμ hν
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_congr fun z ↦ by rw [edist_dist, dist_eq_norm]

/-- Optimal Kantorovich coupling attainment on $\mathbb{R}^2$: for probability measures `μ` and `ν`
with finite first moments, some coupling `γ` realizes
`∫ z, ‖z.1 - z.2‖ ∂γ = wasserstein1Dist μ ν`. -/
theorem exists_isCoupling_integral_eq_wasserstein1Dist
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∃ γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsCoupling γ μ ν ∧ ∫ z, ‖z.1 - z.2‖ ∂γ = wasserstein1Dist μ ν := by
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist μ ν
  refine ⟨γ, hγ.toIsCoupling, ?_⟩
  have hval := hγ.lintegral_eq
  rw [← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    lintegral_edist_eq_ofReal_integral_norm_sub hγ.toIsCoupling hμ hν] at hval
  have hnn : 0 ≤ ∫ z, ‖z.1 - z.2‖ ∂γ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [wasserstein1Dist_def, ← hval, ENNReal.toReal_ofReal hnn]

/-- Real Bochner-integral Kantorovich infimum formula for `wasserstein1Dist` on probability
measures with finite first moments:
$W_1(\mu, \nu) = \inf_{\gamma \in \Gamma(\mu, \nu)} \int_{\mathbb{R}^2 \times \mathbb{R}^2}
  \|z_1 - z_2\|_2 \, d\gamma(z_1, z_2)$. -/
theorem wasserstein1Dist_eq_ciInf_integral
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    wasserstein1Dist μ ν =
      ⨅ (γ : {γ // TauCeti.IsCoupling γ μ ν}), ∫ z, ‖z.1 - z.2‖ ∂γ.1 := by
  let _ : Nonempty {γ // TauCeti.IsCoupling γ μ ν} :=
    ⟨⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩⟩
  have hbdd : BddBelow (Set.range fun γ : {γ // TauCeti.IsCoupling γ μ ν} ↦
      ∫ z, ‖z.1 - z.2‖ ∂γ.1) :=
    ⟨0, by rintro _ ⟨γ, rfl⟩; exact integral_nonneg fun _ ↦ norm_nonneg _⟩
  apply le_antisymm
  · refine le_ciInf fun γ ↦ ?_
    have hle : wasserstein1EDist μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂γ.1 := by
      rw [wasserstein1EDist_eq_iInf_lintegral]
      exact iInf₂_le γ.1 γ.2
    rw [lintegral_edist_eq_ofReal_integral_norm_sub γ.2 hμ hν] at hle
    have hnn : 0 ≤ ∫ z, ‖z.1 - z.2‖ ∂γ.1 := integral_nonneg fun _ ↦ norm_nonneg _
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hnn)
  · obtain ⟨γ₀, hγ₀, hval⟩ := exists_isCoupling_integral_eq_wasserstein1Dist hμ hν
    exact (ciInf_le hbdd ⟨γ₀, hγ₀⟩).trans_eq hval

/-- Nonnegativity of `wasserstein1Dist`. -/
theorem wasserstein1Dist_nonneg (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ wasserstein1Dist μ ν := by
  rw [wasserstein1Dist_def]
  exact ENNReal.toReal_nonneg

/-- Extended self-distance vanishes: `wasserstein1EDist μ μ = 0`. -/
@[simp, grind =]
theorem wasserstein1EDist_self (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    wasserstein1EDist μ μ = 0 := by
  rw [wasserstein1EDist_def, TauCeti.wassersteinEDist_self]

/-- Self-distance vanishes: `wasserstein1Dist μ μ = 0`. -/
@[simp, grind =]
theorem wasserstein1Dist_self (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    wasserstein1Dist μ μ = 0 := by
  rw [wasserstein1Dist_def, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]

/-- Symmetry of `wasserstein1EDist`. -/
theorem wasserstein1EDist_comm (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    wasserstein1EDist μ ν = wasserstein1EDist ν μ := by
  rw [wasserstein1EDist_def, wasserstein1EDist_def]
  exact TauCeti.wassersteinEDist_comm measurable_edist 1 μ ν

/-- Symmetry of `wasserstein1Dist`. -/
theorem wasserstein1Dist_comm (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    wasserstein1Dist μ ν = wasserstein1Dist ν μ := by
  rw [wasserstein1Dist_eq_toReal, wasserstein1EDist_comm, ← wasserstein1Dist_eq_toReal]

/-- Identity of indiscernibles for `wasserstein1Dist` on probability measures with finite first
moments: `wasserstein1Dist μ ν = 0 ↔ μ = ν`. -/
theorem wasserstein1Dist_eq_zero_iff
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    wasserstein1Dist μ ν = 0 ↔ μ = ν := by
  have htop : wasserstein1EDist μ ν ≠ ⊤ := wasserstein1EDist_ne_top_of_hasFiniteMoment hμ hν
  rw [wasserstein1Dist_eq_toReal, ENNReal.toReal_eq_zero_iff, or_iff_left htop,
    wasserstein1EDist_def, TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top]

/-- Triangle inequality for `wasserstein1Dist` on probability measures with finite first moments. -/
theorem wasserstein1Dist_triangle
    {μ ν κ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    (hκ : TauCeti.HasFiniteMoment 1 κ) :
    wasserstein1Dist μ κ ≤ wasserstein1Dist μ ν + wasserstein1Dist ν κ := by
  have h₁ : wasserstein1EDist μ ν ≠ ⊤ := wasserstein1EDist_ne_top_of_hasFiniteMoment hμ hν
  have h₂ : wasserstein1EDist ν κ ≠ ⊤ := wasserstein1EDist_ne_top_of_hasFiniteMoment hν hκ
  have htri : wasserstein1EDist μ κ ≤ wasserstein1EDist μ ν + wasserstein1EDist ν κ :=
    TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ ν κ
  rw [wasserstein1Dist_eq_toReal, wasserstein1Dist_eq_toReal, wasserstein1Dist_eq_toReal,
    ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) htri

private lemma abs_clamp_sub_le (M a b : ℝ) :
    |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := by
  have hmin : |min M a - min M b| ≤ |a - b| := by
    rcases le_total M a with ha | ha <;> rcases le_total M b with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_le]
      exact ⟨by linarith [le_abs_self (a - b), neg_abs_le (a - b)],
        by linarith [le_abs_self (a - b), neg_abs_le (a - b)]⟩
    · rw [min_eq_right ha, min_eq_left hb, abs_le]
      exact ⟨by linarith [le_abs_self (a - b), neg_abs_le (a - b)],
        by linarith [le_abs_self (a - b), neg_abs_le (a - b)]⟩
    · simp [min_eq_right ha, min_eq_right hb]
  rcases le_total (-M) (min M a) with ha | ha <;> rcases le_total (-M) (min M b) with hb | hb
  · rwa [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_le]
    exact ⟨by linarith [le_abs_self (min M a - min M b), neg_abs_le (min M a - min M b), hmin],
      by linarith [le_abs_self (min M a - min M b), neg_abs_le (min M a - min M b), hmin]⟩
  · rw [max_eq_left ha, max_eq_right hb, abs_le]
    exact ⟨by linarith [le_abs_self (min M a - min M b), neg_abs_le (min M a - min M b), hmin],
      by linarith [le_abs_self (min M a - min M b), neg_abs_le (min M a - min M b), hmin]⟩
  · simp [max_eq_left ha, max_eq_left hb]

private lemma lipschitzWith_clamped_inner (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ ≤ 1) (M : ℝ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ max (-M) (min M (inner ℝ u x))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  calc
    |max (-M) (min M (inner ℝ u x)) - max (-M) (min M (inner ℝ u y))|
        ≤ |inner ℝ u x - inner ℝ u y| := abs_clamp_sub_le M _ _
    _ = |inner ℝ u (x - y)| := by rw [← inner_sub_right]
    _ ≤ ‖u‖ * ‖x - y‖ := abs_real_inner_le_norm u (x - y)
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = ‖x - y‖ := one_mul _

/-- Exact translation sensitivity of `wasserstein1EDist`: pushing any probability measure `μ` on
$\mathbb{R}^2$ forward by a spatial shift `x ↦ x + v` incurs extended Wasserstein-1 distance
`ENNReal.ofReal ‖v‖`. -/
theorem wasserstein1EDist_map_add_right
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (v : EuclideanSpace ℝ (Fin 2)) :
    wasserstein1EDist μ (μ.map (fun x ↦ x + v)) = ENNReal.ofReal ‖v‖ := by
  have hshift_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + v) :=
    measurable_add_const v
  have hle : wasserstein1EDist μ (μ.map (fun x ↦ x + v)) ≤ ENNReal.ofReal ‖v‖ := by
    rw [wasserstein1EDist_def]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist hshift_meas.aemeasurable 1).trans_eq ?_
    have hconst : (fun x : EuclideanSpace ℝ (Fin 2) ↦ edist x (x + v)) =
        fun _ ↦ ENNReal.ofReal ‖v‖ := by
      ext x
      rw [edist_dist, dist_eq_norm, sub_add_cancel_left, norm_neg]
    rw [hconst, eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero μ)]
    simp
  apply le_antisymm hle
  by_cases hv : v = 0
  · subst hv
    simp
  · have htop : wasserstein1EDist μ (μ.map (fun x ↦ x + v)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    have huv : inner ℝ u v = ‖v‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hv_pos.ne']
    let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (inner ℝ u x))
    let F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x ↦ g n (x + v) - g n x
    let _ : IsProbabilityMeasure (μ.map (fun x ↦ x + v)) :=
      ⟨by rw [Measure.map_apply hshift_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hg_lip : ∀ n : ℕ, LipschitzWith 1 (g n) :=
      fun n ↦ lipschitzWith_clamped_inner u hu_norm.le (n : ℝ)
    have hg_int : ∀ (n : ℕ) (σ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure σ],
        Integrable (g n) σ := fun n σ _ ↦
      Integrable.of_bound (hg_lip n).continuous.aestronglyMeasurable (n : ℝ) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    have hF_le_W : ∀ n : ℕ,
        ∫ x, F n x ∂μ ≤ (wasserstein1EDist μ (μ.map (fun x ↦ x + v))).toReal := fun n ↦ by
      have hdual := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one (hg_lip n)
        (hg_int n (μ.map (fun x ↦ x + v))) (hg_int n μ)
      rw [TauCeti.wassersteinEDist_comm measurable_edist, ← wasserstein1EDist_def] at hdual
      have hint_eq : ∫ y, g n y ∂(μ.map (fun x ↦ x + v)) - ∫ x, g n x ∂μ = ∫ x, F n x ∂μ := by
        rw [integral_map hshift_meas.aemeasurable (hg_lip n).continuous.aestronglyMeasurable]
        exact (integral_sub ((hg_int n (μ.map (fun x ↦ x + v))).comp_measurable hshift_meas)
          (hg_int n μ)).symm
      rw [hint_eq] at hdual
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hdual
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
      (((hg_lip n).continuous.comp (continuous_add_const v)).sub
        (hg_lip n).continuous).aestronglyMeasurable
    have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖v‖ := fun n ↦ .of_forall fun x ↦ by
      have hd := (hg_lip n).dist_le_mul (x + v) x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hd
      simpa [F, Real.norm_eq_abs] using hd
    have hF_lim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n : ℕ ↦ F n x) Filter.atTop (nhds ‖v‖) := by
      refine .of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := exists_nat_ge (|inner ℝ u x| + ‖v‖)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnR : |inner ℝ u x| + ‖v‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have hx_le : |inner ℝ u x| ≤ (n : ℝ) := by linarith [hv_pos]
      have hxv : inner ℝ u (x + v) = inner ℝ u x + ‖v‖ := by rw [inner_add_right, huv]
      have h1 : g n x = inner ℝ u x := by
        simp only [g]
        rw [min_eq_right (abs_le.mp hx_le).2, max_eq_right (abs_le.mp hx_le).1]
      have h2 : g n (x + v) = inner ℝ u x + ‖v‖ := by
        simp only [g, hxv]
        rw [min_eq_right (by linarith [le_abs_self (inner ℝ u x)]),
          max_eq_right (by linarith [neg_abs_le (inner ℝ u x), hv_pos])]
      dsimp [F]
      linarith
    have htendsto := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖v‖)
      hF_meas (integrable_const ‖v‖) hF_bound hF_lim
    simp only [integral_const, probReal_univ, one_smul] at htendsto
    exact le_of_tendsto' htendsto hF_le_W

/-- Exact translation sensitivity of `wasserstein1Dist`: shifting any probability measure `μ` on
$\mathbb{R}^2$ by displacement vector `v` yields $W_1(\mu, (T_v)_*\mu) = \|v\|_2$, so small spatial
shifts produce proportionally small $W_1$ error. -/
theorem wasserstein1Dist_map_add_right
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (v : EuclideanSpace ℝ (Fin 2)) :
    wasserstein1Dist μ (μ.map (fun x ↦ x + v)) = ‖v‖ := by
  rw [wasserstein1Dist_eq_toReal, wasserstein1EDist_map_add_right,
    ENNReal.toReal_ofReal (norm_nonneg v)]

/-- Empirical spatial measure on $\mathbb{R}^2$ associated with a discrete computational grid
`grid : Fin N → EuclideanSpace ℝ (Fin 2)` and a field snapshot `x : Fin N → ℝ`:
$\mu_{\mathrm{grid}}(\mathbf{x}) = \sum_{i=0}^{N-1} \max(x_i, 0) \, \delta_{\mathrm{grid}(i)}$. -/
noncomputable def gridMeasure {N : ℕ} (grid : Fin N → EuclideanSpace ℝ (Fin 2))
    (x : Fin N → ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ i : Fin N, ENNReal.ofReal (x i) • Measure.dirac (grid i)

lemma gridMeasure_def {N : ℕ} (grid : Fin N → EuclideanSpace ℝ (Fin 2)) (x : Fin N → ℝ) :
    gridMeasure grid x = ∑ i : Fin N, ENNReal.ofReal (x i) • Measure.dirac (grid i) := by rfl

private lemma isFiniteMeasure_sum_smul_dirac {N : ℕ}
    (grid : Fin N → EuclideanSpace ℝ (Fin 2)) (x : Fin N → ℝ) (s : Finset (Fin N)) :
    IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (x i) • Measure.dirac (grid i)) := by
  refine ⟨?_⟩
  have huniv : (∑ i ∈ s, ENNReal.ofReal (x i) • Measure.dirac (grid i)) Set.univ =
      ∑ i ∈ s, ENNReal.ofReal (x i) := by simp
  rw [huniv]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Total mass of `gridMeasure grid x` for a nonnegative snapshot `x` equals
`ENNReal.ofReal (∑ i, x i)`. -/
theorem gridMeasure_univ {N : ℕ} (grid : Fin N → EuclideanSpace ℝ (Fin 2))
    (x : Fin N → ℝ) (hx_nn : ∀ i, 0 ≤ x i) :
    gridMeasure grid x Set.univ = ENNReal.ofReal (∑ i : Fin N, x i) := by
  have huniv : (∑ i : Fin N, ENNReal.ofReal (x i) • Measure.dirac (grid i)) Set.univ =
      ∑ i : Fin N, ENNReal.ofReal (x i) := by simp
  rw [gridMeasure_def, huniv]
  exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hx_nn i).symm

/-- `gridMeasure grid x` is a finite Borel measure for every finite grid and snapshot `x`. -/
instance isFiniteMeasure_gridMeasure {N : ℕ} (grid : Fin N → EuclideanSpace ℝ (Fin 2))
    (x : Fin N → ℝ) : IsFiniteMeasure (gridMeasure grid x) := by
  rw [gridMeasure_def]
  exact isFiniteMeasure_sum_smul_dirac grid x Finset.univ

/-- Any nonnegative unit-mass snapshot (`∀ i, 0 ≤ x i` and `∑ i, x i = 1`) induces a genuine Borel
probability measure `gridMeasure grid x` on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_gridMeasure {N : ℕ} (grid : Fin N → EuclideanSpace ℝ (Fin 2))
    {x : Fin N → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin N, x i = 1) :
    IsProbabilityMeasure (gridMeasure grid x) :=
  ⟨by rw [gridMeasure_univ grid x hx_nn, hx_sum, ENNReal.ofReal_one]⟩

/-- Every discrete spatial-grid measure `gridMeasure grid x` has finite $p$-th moment (in particular
finite first moment `TauCeti.HasFiniteMoment 1`). -/
theorem hasFiniteMoment_gridMeasure {N : ℕ} (grid : Fin N → EuclideanSpace ℝ (Fin 2))
    (x : Fin N → ℝ) (p : ℝ≥0∞ := 1) :
    TauCeti.HasFiniteMoment p (gridMeasure grid x) := by
  classical
  rw [gridMeasure_def]
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
  · rw [Finset.sum_empty]
    exact TauCeti.hasFiniteMoment_def.mpr ⟨(0 : EuclideanSpace ℝ (Fin 2)), by simp [MemLp]⟩
  · intro i s hi ih
    rw [Finset.sum_insert hi]
    let _ : IsFiniteMeasure (∑ j ∈ s, ENNReal.ofReal (x j) • Measure.dirac (grid j)) :=
      isFiniteMeasure_sum_smul_dirac grid x s
    exact ((TauCeti.hasFiniteMoment_dirac p (grid i)).smul_measure
      ENNReal.ofReal_ne_top).add_measure ih

/-- Finiteness of `wasserstein1EDist` between two mass-conserving nonnegative grid snapshots. -/
theorem wasserstein1EDist_gridMeasure_ne_top {N : ℕ} (grid : Fin N → EuclideanSpace ℝ (Fin 2))
    {x xHat : Fin N → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin N, x i = 1)
    (hxHat_nn : ∀ i, 0 ≤ xHat i) (hxHat_sum : ∑ i : Fin N, xHat i = 1) :
    wasserstein1EDist (gridMeasure grid x) (gridMeasure grid xHat) ≠ ⊤ := by
  let _ : IsProbabilityMeasure (gridMeasure grid x) :=
    isProbabilityMeasure_gridMeasure grid hx_nn hx_sum
  let _ : IsProbabilityMeasure (gridMeasure grid xHat) :=
    isProbabilityMeasure_gridMeasure grid hxHat_nn hxHat_sum
  exact wasserstein1EDist_ne_top_of_hasFiniteMoment
    (hasFiniteMoment_gridMeasure grid x 1) (hasFiniteMoment_gridMeasure grid xHat 1)

/-- Nonexistence of Kantorovich couplings when two nonnegative snapshots have distinct total
mass. -/
theorem not_exists_isCoupling_gridMeasure_of_sum_ne {N : ℕ}
    (grid : Fin N → EuclideanSpace ℝ (Fin 2)) {x xHat : Fin N → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hxHat_nn : ∀ i, 0 ≤ xHat i)
    (h_ne : ∑ i : Fin N, x i ≠ ∑ i : Fin N, xHat i) :
    ¬ ∃ γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsCoupling γ (gridMeasure grid x) (gridMeasure grid xHat) := by
  rintro ⟨γ, hγ⟩
  have huniv := hγ.measure_univ_eq
  rw [gridMeasure_univ grid x hx_nn, gridMeasure_univ grid xHat hxHat_nn] at huniv
  have hsum_x : 0 ≤ ∑ i : Fin N, x i := Finset.sum_nonneg fun i _ ↦ hx_nn i
  have hsum_xHat : 0 ≤ ∑ i : Fin N, xHat i := Finset.sum_nonneg fun i _ ↦ hxHat_nn i
  have heq := congrArg ENNReal.toReal huniv
  rw [ENNReal.toReal_ofReal hsum_x, ENNReal.toReal_ofReal hsum_xHat] at heq
  exact h_ne heq

/-- Mass-mismatch blow-up: if two nonnegative grid snapshots fail to conserve total mass
(`∑ i, x i ≠ ∑ i, xHat i`), no transport plan exists and `wasserstein1EDist` equals `⊤`. -/
theorem wasserstein1EDist_gridMeasure_eq_top_of_sum_ne {N : ℕ}
    (grid : Fin N → EuclideanSpace ℝ (Fin 2)) {x xHat : Fin N → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hxHat_nn : ∀ i, 0 ≤ xHat i)
    (h_ne : ∑ i : Fin N, x i ≠ ∑ i : Fin N, xHat i) :
    wasserstein1EDist (gridMeasure grid x) (gridMeasure grid xHat) = ⊤ :=
  TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling
    (not_exists_isCoupling_gridMeasure_of_sum_ne grid hx_nn hxHat_nn h_ne) 1

/-- Absolute $L^2$ reconstruction error $\varepsilon_2 = \|\rho - \hat{\rho}\|_2$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def absL2Error {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖ρ - ρHat‖

lemma absL2Error_def {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    absL2Error ρ ρHat = ‖ρ - ρHat‖ := by rfl

@[grind =]
lemma absL2Error_apply {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    absL2Error ρ ρHat = ‖ρ - ρHat‖ := by rfl

/-- Relative $L^2$ reconstruction error
$\varepsilon_2^r = \|\rho - \hat{\rho}\|_2 / \|\rho\|_2$ on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def relL2Error {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖ρ - ρHat‖ / ‖ρ‖

lemma relL2Error_def {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    relL2Error ρ ρHat = ‖ρ - ρHat‖ / ‖ρ‖ := by rfl

@[grind =]
lemma relL2Error_apply {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    relL2Error ρ ρHat = ‖ρ - ρHat‖ / ‖ρ‖ := by rfl

/-- Self-error vanishes: `absL2Error ρ ρ = 0`. -/
@[simp, grind =]
theorem absL2Error_self {N : ℕ} (ρ : EuclideanSpace ℝ (Fin N)) :
    absL2Error ρ ρ = 0 := by
  rw [absL2Error_def, sub_self, norm_zero]

/-- Nonnegativity of `absL2Error`. -/
theorem absL2Error_nonneg {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    0 ≤ absL2Error ρ ρHat := by
  rw [absL2Error_def]
  exact norm_nonneg _

/-- Symmetry of `absL2Error`. -/
theorem absL2Error_comm {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    absL2Error ρ ρHat = absL2Error ρHat ρ := by
  rw [absL2Error_def, absL2Error_def]
  exact norm_sub_rev ρ ρHat

/-- `absL2Error ρ ρHat = 0` holds if and only if `ρ = ρHat`. -/
@[simp, grind =]
theorem absL2Error_eq_zero_iff {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    absL2Error ρ ρHat = 0 ↔ ρ = ρHat := by
  rw [absL2Error_def]
  exact norm_sub_eq_zero_iff

/-- Nonnegativity of `relL2Error`. -/
theorem relL2Error_nonneg {N : ℕ} (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    0 ≤ relL2Error ρ ρHat := by
  rw [relL2Error_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero reference field `ρ ≠ 0` (guarding division by `‖ρ‖`), `relL2Error ρ ρHat = 0`
holds if and only if `ρ = ρHat`. -/
theorem relL2Error_eq_zero_iff {N : ℕ} {ρ : EuclideanSpace ℝ (Fin N)} (hρ : ρ ≠ 0)
    (ρHat : EuclideanSpace ℝ (Fin N)) :
    relL2Error ρ ρHat = 0 ↔ ρ = ρHat := by
  rw [relL2Error_def, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hρ),
    norm_sub_eq_zero_iff]

/-- Positive-scale invariance of the relative $L^2$ reconstruction error: for `0 < c`,
`relL2Error (c • ρ) (c • ρHat) = relL2Error ρ ρHat`. -/
theorem relL2Error_smul {N : ℕ} {c : ℝ} (hc : 0 < c)
    (ρ ρHat : EuclideanSpace ℝ (Fin N)) :
    relL2Error (c • ρ) (c • ρHat) = relL2Error ρ ρHat := by
  rw [relL2Error_def, relL2Error_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

private lemma integral_gridMeasure_of_continuous {N : ℕ}
    (grid : Fin N → EuclideanSpace ℝ (Fin 2)) {x : Fin N → ℝ} (hx_nn : ∀ i, 0 ≤ x i)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂(gridMeasure grid x) = ∑ i : Fin N, x i * f (grid i) := by
  classical
  rw [gridMeasure_def]
  have hint_sum : ∀ s : Finset (Fin N),
      Integrable f (∑ i ∈ s, ENNReal.ofReal (x i) • Measure.dirac (grid i)) ∧
        ∫ z, f z ∂(∑ i ∈ s, ENNReal.ofReal (x i) • Measure.dirac (grid i)) =
          ∑ i ∈ s, x i * f (grid i) := fun s ↦ by
    refine Finset.induction_on s ⟨integrable_zero_measure, by simp⟩ fun i s hi ⟨hIs, hEqs⟩ ↦ ?_
    have hIi : Integrable f (ENNReal.ofReal (x i) • Measure.dirac (grid i)) :=
      (integrable_dirac (by simp [Real.eNorm_eq_ofReal_abs])).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨hIi.add_measure hIs, ?_⟩
    rw [integral_add_measure hIi hIs, hEqs, integral_smul_measure,
      integral_dirac' f (grid i) hf.stronglyMeasurable, ENNReal.toReal_ofReal (hx_nn i),
      smul_eq_mul]
  exact (hint_sum Finset.univ).2

/-- Cauchy--Schwarz $\ell^1$-to-$\ell^2$ bound on `Fin N`:
$\sum_{i=0}^{N-1} |x_i - \hat{x}_i| \le
  \sqrt{N} \cdot \varepsilon_2(\mathbf{x}, \hat{\mathbf{x}})$. -/
theorem sum_abs_sub_le_sqrt_mul_absL2Error {N : ℕ} (x xHat : Fin N → ℝ) :
    ∑ i : Fin N, |x i - xHat i| ≤
      Real.sqrt (N : ℝ) * absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ |x i - xHat i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sq_abs] at hcs
  have hnorm_sq : (∑ i : Fin N, (x i - xHat i) ^ 2) =
      absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) ^ 2 := by
    rw [absL2Error_def, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hrhs_sq : (∑ i : Fin N, (x i - xHat i) ^ 2) * (N : ℝ) =
      (Real.sqrt (N : ℝ) * absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat)) ^ 2 := by
    rw [hnorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_comm]
  rw [hrhs_sq] at hcs
  exact le_of_sq_le_sq hcs (mul_nonneg (Real.sqrt_nonneg _) (absL2Error_nonneg _ _))

private lemma finset_univ_nonempty_of_sum_eq_one {N : ℕ} {x : Fin N → ℝ}
    (hx_sum : ∑ i : Fin N, x i = 1) :
    Finset.Nonempty (Finset.univ : Finset (Fin N)) := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Finset.sum_empty] at hx_sum
  norm_num at hx_sum

/-- Finite-grid Kantorovich--Rubinstein total-variation bound: if all pairwise grid distances are
at most `diam`, then $W_1(\mu_{\mathrm{grid}}(\mathbf{x}), \mu_{\mathrm{grid}}(\hat{\mathbf{x}}))
\le \mathrm{diam} \cdot \sum_i |x_i - \hat{x}_i|$. -/
theorem wasserstein1Dist_gridMeasure_le_diam_mul_l1 {N : ℕ}
    {grid : Fin N → EuclideanSpace ℝ (Fin 2)} {diam : ℝ}
    (hdiam : ∀ i j : Fin N, ‖grid i - grid j‖ ≤ diam)
    {x xHat : Fin N → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin N, x i = 1)
    (hxHat_nn : ∀ i, 0 ≤ xHat i) (hxHat_sum : ∑ i : Fin N, xHat i = 1) :
    wasserstein1Dist (gridMeasure grid x) (gridMeasure grid xHat) ≤
      diam * ∑ i : Fin N, |x i - xHat i| := by
  obtain ⟨i₀, _⟩ := finset_univ_nonempty_of_sum_eq_one hx_sum
  have hdiam_nn : 0 ≤ diam := by simpa using hdiam i₀ i₀
  let μ := gridMeasure grid x
  let ν := gridMeasure grid xHat
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gridMeasure grid hx_nn hx_sum
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_gridMeasure grid hxHat_nn hxHat_sum
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_gridMeasure grid x 1
  have hν_mom : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_gridMeasure grid xHat 1
  have hed : wasserstein1EDist μ ν ≤
      ENNReal.ofReal (diam * ∑ i : Fin N, |x i - xHat i|) := by
    rw [wasserstein1EDist_def,
      TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ_mom hν_mom (grid i₀)]
    refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
    rw [integral_gridMeasure_of_continuous grid hx_nn hf.continuous,
      integral_gridMeasure_of_continuous grid hxHat_nn hf.continuous, ← Finset.sum_sub_distrib]
    calc
      ∑ i : Fin N, (x i * f (grid i) - xHat i * f (grid i))
          = ∑ i : Fin N, (x i - xHat i) * f (grid i) :=
        Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
      _ ≤ ∑ i : Fin N, |(x i - xHat i) * f (grid i)| :=
        Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin N, |x i - xHat i| * |f (grid i)| :=
        Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin N, |x i - xHat i| * diam := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hlip := hf.dist_le_mul (grid i) (grid i₀)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, hf0, sub_zero, dist_eq_norm] at hlip
        exact hlip.trans (hdiam i i₀)
      _ = diam * ∑ i : Fin N, |x i - xHat i| := by rw [← Finset.sum_mul, mul_comm]
  have hrhs_nn : 0 ≤ diam * ∑ i : Fin N, |x i - xHat i| :=
    mul_nonneg hdiam_nn (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hrhs_nn)

/-- Finite-grid Kantorovich--Cauchy--Schwarz reconstruction bound: on a grid of diameter at most
`diam` with `N` nodes, the Wasserstein-1 distance between two mass-normalized nonnegative snapshots
is bounded above by
$\mathrm{diam} \cdot \sqrt{N} \cdot \varepsilon_2(\mathbf{x}, \hat{\mathbf{x}})$. -/
theorem wasserstein1Dist_gridMeasure_le_diam_mul_sqrt_mul_absL2Error {N : ℕ}
    {grid : Fin N → EuclideanSpace ℝ (Fin 2)} {diam : ℝ}
    (hdiam : ∀ i j : Fin N, ‖grid i - grid j‖ ≤ diam)
    {x xHat : Fin N → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin N, x i = 1)
    (hxHat_nn : ∀ i, 0 ≤ xHat i) (hxHat_sum : ∑ i : Fin N, xHat i = 1) :
    wasserstein1Dist (gridMeasure grid x) (gridMeasure grid xHat) ≤
      diam * Real.sqrt (N : ℝ) * absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) := by
  obtain ⟨i₀, _⟩ := finset_univ_nonempty_of_sum_eq_one hx_sum
  have hdiam_nn : 0 ≤ diam := by simpa using hdiam i₀ i₀
  calc
    wasserstein1Dist (gridMeasure grid x) (gridMeasure grid xHat)
        ≤ diam * ∑ i : Fin N, |x i - xHat i| :=
      wasserstein1Dist_gridMeasure_le_diam_mul_l1 hdiam hx_nn hx_sum hxHat_nn hxHat_sum
    _ ≤ diam * (Real.sqrt (N : ℝ) * absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat)) :=
      mul_le_mul_of_nonneg_left (sum_abs_sub_le_sqrt_mul_absL2Error x xHat) hdiam_nn
    _ = diam * Real.sqrt (N : ℝ) * absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) :=
      (mul_assoc _ _ _).symm

/-- Structural misalignment comparison on a discrete spatial grid: shifting a unit mass between two
distinct grid cells `i ≠ j` produces Wasserstein-1 distance `‖grid i - grid j‖` (proportional to
the physical shift), whereas both `absL2Error` and `relL2Error` remain fixed at `√2` regardless of
how close `grid i` and `grid j` are in $\mathbb{R}^2$. -/
theorem gridMeasure_dirac_shift_wasserstein1_vs_l2 {N : ℕ}
    (grid : Fin N → EuclideanSpace ℝ (Fin 2)) {i j : Fin N} (hij : i ≠ j) :
    let x : Fin N → ℝ := Pi.single i 1
    let xHat : Fin N → ℝ := Pi.single j 1
    wasserstein1Dist (gridMeasure grid x) (gridMeasure grid xHat) = ‖grid i - grid j‖ ∧
      absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) = Real.sqrt 2 ∧
      relL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) = Real.sqrt 2 := by
  intro x xHat
  have hgx : gridMeasure grid x = Measure.dirac (grid i) := by
    rw [gridMeasure_def, Finset.sum_eq_single i]
    · simp [x]
    · intro k _ hki; simp [x, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hgxHat : gridMeasure grid xHat = Measure.dirac (grid j) := by
    rw [gridMeasure_def, Finset.sum_eq_single j]
    · simp [xHat]
    · intro k _ hkj; simp [xHat, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hw1 : wasserstein1Dist (gridMeasure grid x) (gridMeasure grid xHat) =
      ‖grid i - grid j‖ := by
    rw [hgx, hgxHat, wasserstein1Dist_def,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, dist_eq_norm,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  have hnorm_x : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
      · simp [x]
      · intro k _ hki; simp [x, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    nlinarith [norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N))]
  have habs : absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) = Real.sqrt 2 := by
    have hsq : absL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) ^ 2 = 2 := by
      rw [absL2Error_def, PiLp.norm_sq_eq_of_L2,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          ‖(WithLp.toLp 2 x - WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin N)) k‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [x, xHat, hki, hkj]
      rw [hrest]
      simp [x, xHat, hij, hij.symm]
      norm_num
    rw [← Real.sqrt_sq (absL2Error_nonneg _ _), hsq]
  have hrel : relL2Error (WithLp.toLp 2 x) (WithLp.toLp 2 xHat) = Real.sqrt 2 := by
    rw [relL2Error_def, ← absL2Error_def, habs, hnorm_x, div_one]
  exact ⟨hw1, habs, hrel⟩

end WassersteinAndL2Metrics

end Papers.arxiv_2510_17657
