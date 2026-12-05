module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyou Liu, Mohammad Khosravi,
   "Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
   Observation Models", arXiv:2502.15667 (v1), https://arxiv.org/abs/2502.15667. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2502_15667.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance

/-!
# Forward Kalman Filter and Backward Rauch–Tung–Striebel Smoother (`arXiv:2502.15667v1`)

Forward Kalman filter recursions, backward Rauch–Tung–Striebel (RTS) smoother recursions,
Sherman–Morrison–Woodbury positive-definite decomposition of the smoothed state covariances, exact
finite-horizon Bayesian optimality against the complete-data Gaussian posterior, and posterior
first- and second-moment Bochner integral identities for Section 5.1 and Appendix C of Diyou Liu
and Mohammad Khosravi, *"Probabilistic Formulations for System Identification of Linear Dynamics
with Bilinear Observation Models"* (`arXiv:2502.15667v1`).

## Main declarations

- **Forward Kalman filter**: `kfPredCov`, `kfInnovCov`, `kfGain`, `kfFiltCov`, `kfPredMean`,
  `kfFiltMean`, `kfPredCov_posDef`, `kfInnovCov_posDef`, `kfFiltCov_posDef`, `kfFiltCov_inv_eq`.
- **Backward RTS smoother & Woodbury covariance decomposition**: `rtsGain`, `rtsMean`, `rtsCov`,
  `rtsMean_pred_last`, `rtsCov_pred_last`, `rtsCov_castSucc_eq_inv_add`, `rtsCov_posDef`.
- **Exact Bayesian optimality**: `posteriorStateMean_eq_rtsMean`,
  `posteriorStateCov_diag_eq_rtsCov`, `posteriorStateCov_lagOne_eq_rtsCov_mul_rtsGain`,
  `posteriorStateCov_lagOne_transpose_eq_rtsGain_mul_rtsCov`,
  `posteriorStateMean_pred_last_eq_kfFiltMean`, `posteriorStateCov_pred_last_eq_kfFiltCov`.
- **Source discrepancy counterexample**: `kalman_literal_prior_and_feedthrough_counterexample`.
- **Posterior moment integral identities**: `instIsGaussianPosteriorStateLaw`,
  `memLp_coord_posteriorStateLaw`, `integrable_stateSlice_posteriorStateLaw`,
  `integrable_vecMulVec_posteriorStateLaw`, `integral_posteriorStateLaw_eq_rtsMean`,
  `integral_vecMulVec_self_posteriorStateLaw`, `integral_vecMulVec_succ_posteriorStateLaw`,
  `integral_vecMulVec_castSucc_succ_posteriorStateLaw`.

## Source correspondence

- `sec_05_EM.tex` (`\label{sec:RTS smoother}`, `\label{eq:kalman filter}`,
  `\label{eq:mean and covariance}`, `\label{eq:correlation}`): `kfPredCov`, `kfInnovCov`, `kfGain`,
  `kfFiltCov`, `kfPredMean`, `kfFiltMean`, `rtsGain`, `rtsMean`, `rtsCov`,
  `posteriorStateMean_eq_rtsMean`, `posteriorStateCov_diag_eq_rtsCov`,
  `posteriorStateCov_lagOne_eq_rtsCov_mul_rtsGain`, `integral_posteriorStateLaw_eq_rtsMean`,
  `integral_vecMulVec_self_posteriorStateLaw`, `integral_vecMulVec_succ_posteriorStateLaw`.
- `sec_99_appendix.tex` (`\label{app:proof PD of Expectation}`, `\label{eq:expectation 1}`,
  `\label{eq:expectation 2}`, `\label{eq:expectation 3}`, `\label{eq:P_t|nD}`):
  `rtsCov_castSucc_eq_inv_add`, `rtsCov_posDef`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_15667

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker Matrix.Norms.Elementwise

/-! ### 1. Forward Kalman Filter and Backward RTS Smoother Recursions -/

section RecursionsAndPosDef
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

/-- Forward Kalman predicted (prior) state error covariance $P_{t \mid t-1}(\hat{\theta})$,
initialized at $P_{0 \mid -1} = \hat{S}_{x_0}$ before observing $y_0$. -/
def kfPredCov {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => θ.covX0
  | k + 1 => if hk : k < nD then
      θ.matA * ProbabilityTheory.kalmanMeasUpdateCov (θ.xiAt (u ⟨k, hk⟩)) θ.covV (kfPredCov θ u k) *
        θ.matAᵀ + θ.covW
    else kfPredCov θ u k

/-- Forward Kalman innovation covariance
$R_{e,t}(\hat{\theta}) = \hat{\Xi}_t P_{t \mid t-1} \hat{\Xi}_t^\top + \hat{S}_v$. -/
def kfInnovCov {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    Matrix ny ny ℝ := ProbabilityTheory.kalmanInnovCov (θ.xiAt (u t)) θ.covV (kfPredCov θ u t.1)

/-- Forward Kalman gain $K_t(\hat{\theta}) = P_{t \mid t-1} \hat{\Xi}_t^\top R_{e,t}^{-1}$. -/
def kfGain {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    Matrix nx ny ℝ := ProbabilityTheory.kalmanFilterGain (θ.xiAt (u t)) θ.covV (kfPredCov θ u t.1)

/-- Forward Kalman filtered error covariance
$P_{t \mid t}(\hat{\theta}) = (I - K_t \hat{\Xi}_t) P_{t \mid t-1}$. -/
def kfFiltCov {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    Matrix nx nx ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov (θ.xiAt (u t)) θ.covV (kfPredCov θ u t.1)

/-- Forward Kalman predicted (prior) state mean $\hat{x}_{t \mid t-1}(\hat{\theta})$,
initialized at $\hat{x}_{0 \mid -1} = \hat{\mu}_{x_0}$ before observing $y_0$. -/
def kfPredMean {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : ℕ → nx → ℝ
  | 0 => θ.meanX0
  | k + 1 => if hk : k < nD then
      let t : Fin nD := ⟨k, hk⟩
      let xFilt := kfPredMean θ u y k +
        kfGain θ u t *ᵥ (y t - θ.xiAt (u t) *ᵥ kfPredMean θ u y k - θ.matD *ᵥ u t)
      θ.matA *ᵥ xFilt + θ.matB *ᵥ u t
    else kfPredMean θ u y k

/-- Forward Kalman filtered state mean $\hat{x}_{t \mid t}(\hat{\theta}) = \hat{x}_{t \mid t-1} +
K_t (y_t - \hat{\Xi}_t \hat{x}_{t \mid t-1} - \hat{D} u_t)$, including $-\hat{D} u_t$. -/
def kfFiltMean {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (t : Fin nD) : nx → ℝ :=
  kfPredMean θ u y t.1 +
    kfGain θ u t *ᵥ (y t - θ.xiAt (u t) *ᵥ kfPredMean θ u y t.1 - θ.matD *ᵥ u t)

theorem kfInnovCov_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    kfInnovCov θ u t =
      ProbabilityTheory.kalmanInnovCov (θ.xiAt (u t)) θ.covV (kfPredCov θ u t.1) := rfl
theorem kfGain_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    kfGain θ u t =
      ProbabilityTheory.kalmanFilterGain (θ.xiAt (u t)) θ.covV (kfPredCov θ u t.1) := rfl
theorem kfFiltCov_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    kfFiltCov θ u t =
      ProbabilityTheory.kalmanMeasUpdateCov (θ.xiAt (u t)) θ.covV (kfPredCov θ u t.1) := rfl
theorem kfFiltMean_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (t : Fin nD) : kfFiltMean θ u y t = kfPredMean θ u y t.1 +
      kfGain θ u t *ᵥ (y t - θ.xiAt (u t) *ᵥ kfPredMean θ u y t.1 - θ.matD *ᵥ u t) := rfl

@[simp, grind =] theorem kfPredCov_zero {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) : kfPredCov θ u 0 = θ.covX0 := rfl

/-- One-step time update $P_{t+1 \mid t} = \hat{A} P_{t \mid t} \hat{A}^\top + \hat{S}_w$. -/
@[simp, grind =] theorem kfPredCov_succ {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) :
    kfPredCov θ u (t.1 + 1) = θ.matA * kfFiltCov θ u t * θ.matAᵀ + θ.covW := by
  simp [kfPredCov, t.isLt, kfFiltCov]

/-- Equivalence of `kfPredCov θ u (t.1 + 1)` with `ProbabilityTheory.kalmanTimeUpdateCov`. -/
theorem kfPredCov_succ_eq_kalmanTimeUpdateCov {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) : kfPredCov θ u (t.1 + 1) =
      ProbabilityTheory.kalmanTimeUpdateCov θ.matA (1 : Matrix nx nx ℝ) θ.covW
        (kfFiltCov θ u t) := by
  rw [kfPredCov_succ, ProbabilityTheory.kalmanTimeUpdateCov_def, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one]

@[simp, grind =] theorem kfPredMean_zero {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : kfPredMean θ u y 0 = θ.meanX0 := rfl

/-- One-step time update $\hat{x}_{t+1 \mid t} = \hat{A} \hat{x}_{t \mid t} + \hat{B} u_t$. -/
@[simp, grind =] theorem kfPredMean_succ {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (t : Fin nD) :
    kfPredMean θ u y (t.1 + 1) = θ.matA *ᵥ kfFiltMean θ u y t + θ.matB *ᵥ u t := by
  simp [kfPredMean, t.isLt, kfFiltMean]

@[simp, grind =] theorem kfInnovCov_apply {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) (i j : ny) : kfInnovCov θ u t i j =
      (θ.xiAt (u t) * kfPredCov θ u t.1 * (θ.xiAt (u t))ᵀ + θ.covV) i j := rfl
@[simp, grind =] theorem kfGain_apply {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) (i : nx) (j : ny) :
    kfGain θ u t i j = (kfPredCov θ u t.1 * (θ.xiAt (u t))ᵀ * (kfInnovCov θ u t)⁻¹) i j := rfl
@[simp, grind =] theorem kfFiltCov_apply {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) (i j : nx) : kfFiltCov θ u t i j =
      (((1 : Matrix nx nx ℝ) - kfGain θ u t * θ.xiAt (u t)) * kfPredCov θ u t.1) i j := rfl
@[simp, grind =] theorem kfFiltMean_apply {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (t : Fin nD) (i : nx) :
    kfFiltMean θ u y t i = kfPredMean θ u y t.1 i +
      (kfGain θ u t *ᵥ (y t - θ.xiAt (u t) *ᵥ kfPredMean θ u y t.1 - θ.matD *ᵥ u t)) i := rfl

/-- Backward RTS smoother gain $L_t(\hat{\theta}) = P_{t \mid t} \hat{A}^\top P_{t+1 \mid t}^{-1}$.
-/
def rtsGain {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    Matrix nx nx ℝ := kfFiltCov θ u t * θ.matAᵀ * (kfPredCov θ u (t.1 + 1))⁻¹

theorem rtsGain_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    rtsGain θ u t = kfFiltCov θ u t * θ.matAᵀ * (kfPredCov θ u (t.1 + 1))⁻¹ := rfl
@[simp, grind =] theorem rtsGain_apply {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (t : Fin nD) (i j : nx) :
    rtsGain θ u t i j = (kfFiltCov θ u t * θ.matAᵀ * (kfPredCov θ u (t.1 + 1))⁻¹) i j := rfl

/-- Backward RTS smoothed state mean $\hat{x}_{s \mid n_D}(\hat{\theta})$ on `Fin (nD + 1)`,
initialized at $\hat{x}_{n_D \mid n_D - 1}$ at `Fin.last nD`. -/
def rtsMean {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (s : Fin (nD + 1)) : nx → ℝ :=
  Fin.reverseInduction (kfPredMean θ u y nD)
    (fun t mSucc ↦ kfFiltMean θ u y t + rtsGain θ u t *ᵥ (mSucc - kfPredMean θ u y (t.1 + 1))) s

/-- Backward RTS smoothed state covariance $P_{s \mid n_D}(\hat{\theta})$ on `Fin (nD + 1)`,
initialized at $P_{n_D \mid n_D - 1}$ at `Fin.last nD`. -/
def rtsCov {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (s : Fin (nD + 1)) : Matrix nx nx ℝ :=
  Fin.reverseInduction (kfPredCov θ u nD) (fun t PSucc ↦
    kfFiltCov θ u t + rtsGain θ u t * (PSucc - kfPredCov θ u (t.1 + 1)) * (rtsGain θ u t)ᵀ) s

theorem rtsMean_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (s : Fin (nD + 1)) : rtsMean θ u y s =
      Fin.reverseInduction (kfPredMean θ u y nD) (fun t mSucc ↦
        kfFiltMean θ u y t + rtsGain θ u t *ᵥ (mSucc - kfPredMean θ u y (t.1 + 1))) s := rfl
theorem rtsCov_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (s : Fin (nD + 1)) : rtsCov θ u s = Fin.reverseInduction (kfPredCov θ u nD)
      (fun t PSucc ↦ kfFiltCov θ u t +
        rtsGain θ u t * (PSucc - kfPredCov θ u (t.1 + 1)) * (rtsGain θ u t)ᵀ) s := rfl

@[simp, grind =] theorem rtsMean_last {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : rtsMean θ u y (Fin.last nD) = kfPredMean θ u y nD :=
  Fin.reverseInduction_last
@[simp, grind =] theorem rtsMean_castSucc {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (t : Fin nD) : rtsMean θ u y t.castSucc =
      kfFiltMean θ u y t + rtsGain θ u t *ᵥ (rtsMean θ u y t.succ - kfPredMean θ u y (t.1 + 1)) :=
  Fin.reverseInduction_castSucc t
@[simp, grind =] theorem rtsCov_last {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    rtsCov θ u (Fin.last nD) = kfPredCov θ u nD := Fin.reverseInduction_last
@[simp, grind =] theorem rtsCov_castSucc {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (t : Fin nD) : rtsCov θ u t.castSucc = kfFiltCov θ u t +
      rtsGain θ u t * (rtsCov θ u t.succ - kfPredCov θ u (t.1 + 1)) * (rtsGain θ u t)ᵀ :=
  Fin.reverseInduction_castSucc t

/-- When $1 \le n_D$, at step $n_D - 1$ the RTS smoothed mean equals `kfFiltMean`. -/
theorem rtsMean_pred_last {nD : ℕ} (hnD : 1 ≤ nD) (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    rtsMean θ u y ⟨nD - 1, by omega⟩ = kfFiltMean θ u y ⟨nD - 1, by omega⟩ := by
  let t : Fin nD := ⟨nD - 1, by omega⟩
  rw [show (⟨nD - 1, by omega⟩ : Fin (nD + 1)) = t.castSucc from rfl, rtsMean_castSucc,
    show t.succ = Fin.last nD from Fin.ext (by simp [t]; omega),
    show t.1 + 1 = nD by simp [t]; omega, rtsMean_last, sub_self, Matrix.mulVec_zero, add_zero]

/-- When $1 \le n_D$, at step $n_D - 1$ the RTS smoothed covariance equals `kfFiltCov`. -/
theorem rtsCov_pred_last {nD : ℕ} (hnD : 1 ≤ nD) (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) : rtsCov θ u ⟨nD - 1, by omega⟩ = kfFiltCov θ u ⟨nD - 1, by omega⟩ := by
  let t : Fin nD := ⟨nD - 1, by omega⟩
  rw [show (⟨nD - 1, by omega⟩ : Fin (nD + 1)) = t.castSucc from rfl, rtsCov_castSucc,
    show t.succ = Fin.last nD from Fin.ext (by simp [t]; omega),
    show t.1 + 1 = nD by simp [t]; omega, rtsCov_last, sub_self, Matrix.mul_zero,
    Matrix.zero_mul, add_zero]

/-! ### 2. Positive Definiteness and Woodbury RTS Covariance Identity -/

/-- Forward predicted error covariance $P_{t \mid t-1}(\hat{\theta})$ is positive definite on
$\Theta$. -/
theorem kfPredCov_posDef {nD : ℕ} {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (t : ℕ) : (kfPredCov θ u t).PosDef := by
  induction t with
  | zero => exact FeasibleParams.covX0_posDef hθ
  | succ k ih =>
    simp only [kfPredCov]; split_ifs with hk
    · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (FeasibleParams.covW_posDef hθ).posSemidef_add
        ((ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef (θ.xiAt (u ⟨k, hk⟩)) ih
          (FeasibleParams.covV_posDef hθ)).posSemidef.mul_mul_conjTranspose_same θ.matA)
    · exact ih

/-- Forward innovation covariance $R_{e,t}(\hat{\theta})$ is positive definite on $\Theta$. -/
theorem kfInnovCov_posDef {nD : ℕ} {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) : (kfInnovCov θ u t).PosDef :=
  ProbabilityTheory.posDef_kalmanInnovCov (θ.xiAt (u t))
    (kfPredCov_posDef hθ u t.1).posSemidef (FeasibleParams.covV_posDef hθ)

/-- Forward filtered error covariance $P_{t \mid t}(\hat{\theta})$ is positive definite on
$\Theta$. -/
theorem kfFiltCov_posDef {nD : ℕ} {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) : (kfFiltCov θ u t).PosDef :=
  ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef (θ.xiAt (u t))
    (kfPredCov_posDef hθ u t.1) (FeasibleParams.covV_posDef hθ)

/-- Precision update identity $P_{t \mid t}^{-1} = P_{t \mid t-1}^{-1} + \hat{\Xi}_t^\top
\hat{S}_v^{-1} \hat{\Xi}_t$ for $\hat{\theta} \in \Theta$. -/
theorem kfFiltCov_inv_eq {nD : ℕ} {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) : (kfFiltCov θ u t)⁻¹ =
      (kfPredCov θ u t.1)⁻¹ + (θ.xiAt (u t))ᵀ * θ.covV⁻¹ * θ.xiAt (u t) :=
  ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision (θ.xiAt (u t))
    (kfPredCov_posDef hθ u t.1) (FeasibleParams.covV_posDef hθ)

/-- **Woodbury RTS Covariance Identity** (`sec_99_appendix.tex`, `\label{eq:P_t|nD}`):
$P_{t \mid n_D} = (P_{t \mid t}^{-1} + \hat{A}^\top \hat{S}_w^{-1} \hat{A})^{-1} +
L_t P_{t+1 \mid n_D} L_t^\top$. -/
theorem rtsCov_castSucc_eq_inv_add {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    rtsCov θ u t.castSucc = ((kfFiltCov θ u t)⁻¹ + θ.matAᵀ * θ.covW⁻¹ * θ.matA)⁻¹ +
      rtsGain θ u t * rtsCov θ u t.succ * (rtsGain θ u t)ᵀ := by
  set P := kfFiltCov θ u t; set Ppred := kfPredCov θ u (t.1 + 1); set L := rtsGain θ u t
  have hP : P.PosDef := kfFiltCov_posDef hθ u t
  have hSw : θ.covW.PosDef := FeasibleParams.covW_posDef hθ
  have hPpred : Ppred.PosDef := kfPredCov_posDef hθ u (t.1 + 1)
  have hW := hP.inv.woodbury_inv_eq_sub hSw.inv θ.matA
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.nonsing_inv_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
    Matrix.nonsing_inv_nonsing_inv θ.covW ((Matrix.isUnit_iff_isUnit_det _).mp hSw.isUnit)] at hW
  rw [show θ.covW + θ.matA * P * θ.matAᵀ = Ppred by
    rw [add_comm]; exact (kfPredCov_succ θ u t).symm] at hW
  have hLPpred : L * Ppred = P * θ.matAᵀ := by
    dsimp [L]; rw [rtsGain_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Ppred ((Matrix.isUnit_iff_isUnit_det _).mp hPpred.isUnit),
      Matrix.mul_one]
  have hLT : Lᵀ = Ppred⁻¹ * θ.matA * P := by
    dsimp [L]; rw [rtsGain_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      hPpred.isHermitian.isSymm.eq, hP.isHermitian.isSymm.eq, Matrix.mul_assoc]
  rw [rtsCov_castSucc, Matrix.mul_sub, Matrix.sub_mul, hW,
    show L * Ppred * Lᵀ = P * θ.matAᵀ * Ppred⁻¹ * θ.matA * P by
      rw [hLPpred, hLT]; simp only [Matrix.mul_assoc]]
  abel

/-- Every RTS smoothed state covariance $P_{s \mid n_D}(\hat{\theta})$ is positive definite for
all $\hat{\theta} \in \Theta$ and $s \in \{0, \dots, n_D\}$. -/
theorem rtsCov_posDef {nD : ℕ} {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny)
    (u : Fin nD → nu → ℝ) (s : Fin (nD + 1)) : (rtsCov θ u s).PosDef := by
  induction s using Fin.reverseInduction with
  | last => rw [rtsCov_last]; exact kfPredCov_posDef hθ u nD
  | cast t ih =>
    rw [rtsCov_castSucc_eq_inv_add hθ u t]
    have hprec : ((kfFiltCov θ u t)⁻¹ + θ.matAᵀ * θ.covW⁻¹ * θ.matA).PosDef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (kfFiltCov_posDef hθ u t).inv.woodbury_posDef (FeasibleParams.covW_posDef hθ).inv θ.matA
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (rtsGain θ u t)]
    exact hprec.inv.add_posSemidef (ih.posSemidef.mul_mul_conjTranspose_same (rtsGain θ u t))

end RecursionsAndPosDef

/-! ### 3. Exact Finite-Horizon Bayesian Optimality of the RTS Smoother -/

section GenericMatrixHelpers

private def splitLastEquiv (m : ℕ) (α : Type*) : (Fin m × α) ⊕ α ≃ Fin (m + 1) × α where
  toFun := Sum.elim (fun ⟨t, i⟩ ↦ (t.castSucc, i)) (fun i ↦ (Fin.last m, i))
  invFun := fun ⟨t, i⟩ ↦ if ht : t.1 < m then Sum.inl (⟨t.1, ht⟩, i) else Sum.inr i
  left_inv := by
    rintro (⟨t, i⟩ | i)
    · simp [t.isLt]
    · simp
  right_inv := fun ⟨t, i⟩ ↦ by
    by_cases ht : t.1 < m
    · simp [ht]
    · simp only [ht, ↓reduceDIte, Sum.elim_inr]
      exact Prod.ext (Fin.ext (by dsimp [Fin.last]; omega)) rfl

@[simp] private lemma splitLastEquiv_inl {m : ℕ} {α : Type*} (p : Fin m × α) :
    splitLastEquiv m α (Sum.inl p) = (p.1.castSucc, p.2) := rfl
@[simp] private lemma splitLastEquiv_inr {m : ℕ} {α : Type*} (i : α) :
    splitLastEquiv m α (Sum.inr i) = (Fin.last m, i) := rfl

private lemma submatrix_transpose_of_symm {α β γ : Type*} {P : Matrix α α ℝ}
    (hP : Pᵀ = P) (f : β → α) (g : γ → α) : (P.submatrix f g)ᵀ = P.submatrix g f := by
  rw [Matrix.transpose_submatrix, hP]

private def sliceMatrix {nx ι α : Type*} [DecidableEq ι] (s : ι) (H : Matrix α nx ℝ) :
    Matrix α (ι × nx) ℝ := Matrix.of fun i q ↦ if q.1 = s then H i q.2 else 0

private lemma sliceMatrix_mulVec {nx ι α : Type*} [Fintype nx] [Fintype ι] [DecidableEq ι] (s : ι)
    (H : Matrix α nx ℝ) (v : ι × nx → ℝ) : sliceMatrix s H *ᵥ v = H *ᵥ fun j ↦ v (s, j) := by
  ext i; simp only [sliceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s] <;> [simp; (intro _ _ hr; simp [hr]); simp]

private lemma sliceMatrix_mul_submatrix {nx ι α : Type*} [Fintype nx] [Fintype ι] [DecidableEq ι]
    (s r : ι) (H : Matrix α nx ℝ) (P : Matrix (ι × nx) (ι × nx) ℝ) :
    (sliceMatrix s H * P).submatrix id (fun j ↦ (r, j)) =
      H * P.submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) := by
  ext i j; simp only [sliceMatrix, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s] <;> [simp; (intro _ _ h; simp [h]); simp]

private lemma mul_sliceMatrix_transpose_submatrix {nx ι α : Type*} [Fintype nx] [Fintype ι]
    [DecidableEq ι] (r s : ι) (P : Matrix (ι × nx) (ι × nx) ℝ) (H : Matrix α nx ℝ) :
    (P * (sliceMatrix s H)ᵀ).submatrix (fun i ↦ (r, i)) id =
      P.submatrix (fun i ↦ (r, i)) (fun j ↦ (s, j)) * Hᵀ := by
  ext i k; simp only [sliceMatrix, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s] <;> [simp; (intro _ _ h; simp [h]); simp]

private lemma sliceMatrix_quad {nx ι α : Type*} [Fintype nx] [Fintype ι] [DecidableEq ι] (s : ι)
    (H : Matrix α nx ℝ) (P : Matrix (ι × nx) (ι × nx) ℝ) :
    sliceMatrix s H * P * (sliceMatrix s H)ᵀ =
      H * P.submatrix (fun i ↦ (s, i)) (fun j ↦ (s, j)) * Hᵀ := by
  ext i k; simp only [sliceMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.submatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [Finset.sum_eq_single s] <;> [simp; (intro _ _ h; simp [h]); simp]
  · intro _ _ h; simp [h]
  · simp

private lemma fromBlocks_inv_of_isUnit {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] {F₀ : Matrix κ₁ κ₁ ℝ} (B : Matrix κ₁ κ₂ ℝ)
    (C : Matrix κ₂ κ₁ ℝ) (D : Matrix κ₂ κ₂ ℝ) (hF₀ : IsUnit F₀)
    (hS : IsUnit (D - C * F₀⁻¹ * B)) : (Matrix.fromBlocks F₀ B C D)⁻¹ =
      let S := D - C * F₀⁻¹ * B
      Matrix.fromBlocks (F₀⁻¹ + F₀⁻¹ * B * S⁻¹ * C * F₀⁻¹) (-(F₀⁻¹ * B * S⁻¹))
        (-(S⁻¹ * C * F₀⁻¹)) S⁻¹ := by
  set S := D - C * F₀⁻¹ * B
  have hF₀R := Matrix.mul_nonsing_inv F₀ ((Matrix.isUnit_iff_isUnit_det F₀).mp hF₀)
  have hSR := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.fromBlocks_multiply]
  have h11 : F₀ * (F₀⁻¹ + F₀⁻¹ * B * S⁻¹ * C * F₀⁻¹) + B * -(S⁻¹ * C * F₀⁻¹) = 1 := by
    simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, hF₀R, Matrix.one_mul]
    simp only [Matrix.mul_assoc]; abel
  have h12 : F₀ * -(F₀⁻¹ * B * S⁻¹) + B * S⁻¹ = 0 := by
    simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hF₀R, Matrix.one_mul, neg_add_cancel]
  have h21 : C * (F₀⁻¹ + F₀⁻¹ * B * S⁻¹ * C * F₀⁻¹) + D * -(S⁻¹ * C * F₀⁻¹) = 0 := by
    have hD : (D - C * F₀⁻¹ * B) * (S⁻¹ * (C * F₀⁻¹)) = C * F₀⁻¹ := by
      change S * (S⁻¹ * (C * F₀⁻¹)) = C * F₀⁻¹; rw [← Matrix.mul_assoc S S⁻¹, hSR, Matrix.one_mul]
    calc C * (F₀⁻¹ + F₀⁻¹ * B * S⁻¹ * C * F₀⁻¹) + D * -(S⁻¹ * C * F₀⁻¹)
        = C * F₀⁻¹ - (D - C * F₀⁻¹ * B) * (S⁻¹ * (C * F₀⁻¹)) := by
          simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hD, sub_self]
  have h22 : C * -(F₀⁻¹ * B * S⁻¹) + D * S⁻¹ = 1 := by
    calc C * -(F₀⁻¹ * B * S⁻¹) + D * S⁻¹ = (D - C * F₀⁻¹ * B) * S⁻¹ := by
          simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 1 := hSR
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

private lemma sequential_gaussian_block_update {ι κ₁ κ₂ : Type*}
    [Fintype ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X : Matrix ι ι ℝ) (H₁ : Matrix κ₁ ι ℝ) (E : Matrix κ₂ ι ℝ)
    {F₀ : Matrix κ₁ κ₁ ℝ} (hF₀ : IsUnit F₀) {R₂ : Matrix κ₂ κ₂ ℝ}
    (P₀ : Matrix ι ι ℝ) (hP₀ : P₀ = X - X * H₁ᵀ * F₀⁻¹ * (H₁ * X))
    (hS : IsUnit (E * P₀ * Eᵀ + R₂)) (r₁ : κ₁ → ℝ) (r₂ : κ₂ → ℝ) :
    let B := H₁ * X * Eᵀ; let C := E * X * H₁ᵀ; let D := E * X * Eᵀ + R₂
    let S := E * P₀ * Eᵀ + R₂; let K := P₀ * Eᵀ * S⁻¹; let M := Matrix.fromBlocks F₀ B C D
    (X - X * (Matrix.fromRows H₁ E)ᵀ * M⁻¹ * (Matrix.fromRows H₁ E * X) = P₀ - K * E * P₀) ∧
      ((X * (Matrix.fromRows H₁ E)ᵀ * M⁻¹) *ᵥ Sum.elim r₁ r₂ =
        (X * H₁ᵀ * F₀⁻¹) *ᵥ r₁ + K *ᵥ (r₂ - E *ᵥ ((X * H₁ᵀ * F₀⁻¹) *ᵥ r₁))) := by
  intro B C D S K M
  have hS_eq : D - C * F₀⁻¹ * B = S := by
    dsimp [D, C, B, S]; simp only [hP₀, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hMinv : M⁻¹ = Matrix.fromBlocks (F₀⁻¹ + F₀⁻¹ * B * S⁻¹ * C * F₀⁻¹)
      (-(F₀⁻¹ * B * S⁻¹)) (-(S⁻¹ * C * F₀⁻¹)) S⁻¹ := by
    simpa only [M, hS_eq] using fromBlocks_inv_of_isUnit B C D hF₀ (hS_eq.symm ▸ hS)
  have hUFB : X * H₁ᵀ * F₀⁻¹ * B = (X - P₀) * Eᵀ := by
    dsimp [B]; simp only [hP₀, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hCFU : C * F₀⁻¹ * (H₁ * X) = E * (X - P₀) := by
    dsimp [C]; simp only [hP₀, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hGainCols : X * (Matrix.fromRows H₁ E)ᵀ * M⁻¹ =
      Matrix.fromCols (X * H₁ᵀ * F₀⁻¹ - K * C * F₀⁻¹) K := by
    rw [Matrix.transpose_fromRows, Matrix.mul_fromCols, hMinv, Matrix.fromCols_mul_fromBlocks]
    congr 1
    · rw [Matrix.mul_add, Matrix.mul_neg, show X * H₁ᵀ * (F₀⁻¹ * B * S⁻¹ * C * F₀⁻¹) =
        ((X - P₀) * Eᵀ) * S⁻¹ * C * F₀⁻¹ by rw [← hUFB]; simp only [Matrix.mul_assoc]]
      dsimp [K]; simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel
    · rw [Matrix.mul_neg, show X * H₁ᵀ * (F₀⁻¹ * B * S⁻¹) = (X - P₀) * Eᵀ * S⁻¹ by
        rw [← hUFB]; simp only [Matrix.mul_assoc]]
      dsimp [K]; simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel
  constructor
  · rw [hGainCols, Matrix.fromRows_mul, Matrix.fromCols_mul_fromRows, Matrix.sub_mul,
      show K * C * F₀⁻¹ * (H₁ * X) = K * E * (X - P₀) by
        calc K * C * F₀⁻¹ * (H₁ * X) = K * (C * F₀⁻¹ * (H₁ * X)) := by simp only [Matrix.mul_assoc]
          _ = K * E * (X - P₀) := by rw [hCFU]; simp only [Matrix.mul_assoc], hP₀]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
  · rw [hGainCols, Matrix.fromCols_mulVec_sumElim, Matrix.sub_mulVec,
      show (K * C * F₀⁻¹) *ᵥ r₁ = K *ᵥ (E *ᵥ ((X * H₁ᵀ * F₀⁻¹) *ᵥ r₁)) by
        dsimp [C]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc], Matrix.mulVec_sub]; abel

private lemma submatrix_inv_equiv_of_isUnit {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix β β ℝ} (hM : IsUnit M) (e : α ≃ β) :
    M⁻¹.submatrix e e = (M.submatrix e e)⁻¹ := by
  have hMR := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  symm; refine Matrix.inv_eq_right_inv ?_; ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, ← e.injective.eq_iff]
  rw [e.sum_comp (fun b ↦ M (e i) b * M⁻¹ b (e j))]
  exact congrFun (congrFun hMR (e i)) (e j)

private lemma finStateMeanAt_castSucc_eq {nx nu ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin (nD + 1) → nu → ℝ) {k : ℕ}
    (hk : k ≤ nD) : finStateMeanAt θ u k = finStateMeanAt θ (u ∘ Fin.castSucc) k := by
  rw [finStateMeanAt_def, finStateMeanAt_def]; congr 1
  refine Finset.sum_bij (fun (t : Fin (nD + 1)) ht ↦ (⟨t.1, ?_⟩ : Fin nD)) ?_ ?_ ?_ ?_
  · have hlt := (Finset.mem_filter.mp ht).2; omega
  · intro t ht; simpa using (Finset.mem_filter.mp ht).2
  · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin nD → ℕ) h)
  · intro t ht; exact ⟨t.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ht).2⟩, rfl⟩
  · intro _ _; rfl

end GenericMatrixHelpers

section BayesianOptimality
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

private def rtsCumGain {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (s : Fin (nD + 1)) : Matrix nx nx ℝ :=
  Fin.reverseInduction 1 (fun t GSucc ↦ rtsGain θ u t * GSucc) s

@[simp] private lemma rtsCumGain_last {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) :
    rtsCumGain θ u (Fin.last nD) = 1 := Fin.reverseInduction_last
@[simp] private lemma rtsCumGain_castSucc {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (t : Fin nD) :
    rtsCumGain θ u t.castSucc = rtsGain θ u t * rtsCumGain θ u t.succ :=
  Fin.reverseInduction_castSucc t

private lemma kfPredCov_castSucc_eq {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin (nD + 1) → nu → ℝ) {k : ℕ} (hk : k ≤ nD) :
    kfPredCov θ u k = kfPredCov θ (u ∘ Fin.castSucc) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < nD := Nat.lt_of_succ_le hk; have hm1 : m < nD + 1 := by omega
    simp only [kfPredCov, hm, hm1, ↓reduceDIte, Function.comp_apply]; rw [ih (Nat.le_of_lt hm)]; rfl

private lemma kfFiltCov_castSucc_eq {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin (nD + 1) → nu → ℝ) (t : Fin nD) :
    kfFiltCov θ u t.castSucc = kfFiltCov θ (u ∘ Fin.castSucc) t := by
  simp only [kfFiltCov, Fin.val_castSucc, Function.comp_apply,
    kfPredCov_castSucc_eq θ u (Nat.le_of_lt t.isLt)]

private lemma kfGain_castSucc_eq {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin (nD + 1) → nu → ℝ) (t : Fin nD) :
    kfGain θ u t.castSucc = kfGain θ (u ∘ Fin.castSucc) t := by
  simp only [kfGain, Fin.val_castSucc, Function.comp_apply,
    kfPredCov_castSucc_eq θ u (Nat.le_of_lt t.isLt)]

private lemma rtsGain_castSucc_eq {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin (nD + 1) → nu → ℝ) (t : Fin nD) :
    rtsGain θ u t.castSucc = rtsGain θ (u ∘ Fin.castSucc) t := by
  simp only [rtsGain, kfFiltCov_castSucc_eq, Fin.val_castSucc,
    kfPredCov_castSucc_eq θ u (Nat.succ_le_of_lt t.isLt)]

private lemma kfPredMean_castSucc_eq {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin (nD + 1) → nu → ℝ) (y : Fin (nD + 1) → ny → ℝ) {k : ℕ} (hk : k ≤ nD) :
    kfPredMean θ u y k = kfPredMean θ (u ∘ Fin.castSucc) (y ∘ Fin.castSucc) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < nD := Nat.lt_of_succ_le hk; have hm1 : m < nD + 1 := by omega
    simp only [kfPredMean, hm, hm1, ↓reduceDIte, Function.comp_apply]
    rw [show (⟨m, hm1⟩ : Fin (nD + 1)) = (⟨m, hm⟩ : Fin nD).castSucc from rfl,
      kfGain_castSucc_eq, ih (Nat.le_of_lt hm)]

private lemma kfFiltMean_castSucc_eq {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin (nD + 1) → nu → ℝ) (y : Fin (nD + 1) → ny → ℝ) (t : Fin nD) :
    kfFiltMean θ u y t.castSucc = kfFiltMean θ (u ∘ Fin.castSucc) (y ∘ Fin.castSucc) t := by
  simp only [kfFiltMean, Fin.val_castSucc, kfGain_castSucc_eq, Function.comp_apply,
    kfPredMean_castSucc_eq θ u y (Nat.le_of_lt t.isLt)]

private lemma rtsCumGain_castSucc_step {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin (nD + 1) → nu → ℝ) (s : Fin (nD + 1)) :
    rtsCumGain θ u s.castSucc =
      rtsCumGain θ (u ∘ Fin.castSucc) s * rtsGain θ u (Fin.last nD) := by
  induction s using Fin.reverseInduction with
  | last =>
    rw [rtsCumGain_last, Matrix.one_mul, rtsCumGain_castSucc,
      show (Fin.last nD : Fin (nD + 1)).succ = Fin.last (nD + 1) from Fin.ext (by simp),
      rtsCumGain_last, Matrix.mul_one]
  | cast t ih =>
    rw [rtsCumGain_castSucc (t := t.castSucc),
      show (t.castSucc : Fin (nD + 1)).succ = t.succ.castSucc from rfl, ih, rtsGain_castSucc_eq,
      rtsCumGain_castSucc, Matrix.mul_assoc]

private lemma posteriorStateMean_ofLp_eq {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    (posteriorStateMean θ u y).ofLp = fullTrajMeanX θ u +
      (fullTrajCovX θ nD * (fullObsBlockDiag θ u)ᵀ * (marginalCovY θ u)⁻¹) *ᵥ
        (stackVec y - marginalMeanY θ u) := by
  have hS₂₂ : ((completeDataCov θ u).submatrix Sum.inr Sum.inr).PosDef := by
    rw [completeDataCov_def]; exact marginalCovY_posDef hθ u
  rw [posteriorStateMean_def, EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂]
  have hlin : ∀ (M : Matrix (Fin (nD + 1) × nx) (Fin nD × ny) ℝ)
      (v : EuclideanSpace ℝ (Fin nD × ny)), (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp :=
    fun M v ↦ by simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M v
  rw [WithLp.ofLp_add, hlin, WithLp.ofLp_sub]; rfl

private lemma posteriorStateCov_eq_schur {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    posteriorStateCov θ u = fullTrajCovX θ nD -
      fullTrajCovX θ nD * (fullObsBlockDiag θ u)ᵀ * (marginalCovY θ u)⁻¹ *
        (fullObsBlockDiag θ u * fullTrajCovX θ nD) := by
  have hS₂₂ : ((completeDataCov θ u).submatrix Sum.inr Sum.inr).PosDef := by
    rw [completeDataCov_def]; exact marginalCovY_posDef hθ u
  rw [posteriorStateCov_def, Matrix.gaussianCondCov_of_posDef hS₂₂]; rfl

/-- Combined horizon-induction theorem proving all four exact Bayesian RTS properties
simultaneously: smoothed mean, diagonal covariance, lag-one cross-covariance, and right-edge
cross-covariance invariant. -/
private theorem rts_bayesian_optimality_induction (nD : ℕ) {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    (∀ s : Fin (nD + 1), (fun i ↦ (posteriorStateMean θ u y).ofLp (s, i)) = rtsMean θ u y s) ∧
      (∀ s : Fin (nD + 1),
        (posteriorStateCov θ u).submatrix (fun i ↦ (s, i)) (fun j ↦ (s, j)) = rtsCov θ u s) ∧
      (∀ t : Fin nD,
        (posteriorStateCov θ u).submatrix (fun i ↦ (t.succ, i)) (fun j ↦ (t.castSucc, j)) =
          rtsCov θ u t.succ * (rtsGain θ u t)ᵀ) ∧
      (∀ s : Fin (nD + 1),
        (posteriorStateCov θ u).submatrix (fun i ↦ (s, i)) (fun j ↦ (Fin.last nD, j)) =
          rtsCumGain θ u s * kfPredCov θ u nD) := by
  induction nD with
  | zero =>
    have hMean : (posteriorStateMean θ u y).ofLp = fullTrajMeanX θ u := by
      rw [posteriorStateMean_ofLp_eq hθ u y, show ((fullTrajCovX θ 0 * (fullObsBlockDiag θ u)ᵀ *
        (marginalCovY θ u)⁻¹) *ᵥ (stackVec y - marginalMeanY θ u)) = 0 by
        ext p; simp [Matrix.mulVec, dotProduct], add_zero]
    have hCov : posteriorStateCov θ u = fullTrajCovX θ 0 := by
      rw [posteriorStateCov_eq_schur hθ u, show fullTrajCovX θ 0 * (fullObsBlockDiag θ u)ᵀ *
        (marginalCovY θ u)⁻¹ * (fullObsBlockDiag θ u * fullTrajCovX θ 0) = 0 by
        ext p q; rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp, sub_zero]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun t ↦ Fin.elim0 t, fun s ↦ ?_⟩
    · rw [show s = Fin.last 0 from Fin.ext (by omega), rtsMean_last, kfPredMean_zero, hMean]
      ext i; simp [Fin.last]
    · rw [show s = Fin.last 0 from Fin.ext (by omega), rtsCov_last, kfPredCov_zero, hCov]
      ext i j; simp [Fin.last]
    · rw [show s = Fin.last 0 from Fin.ext (by omega), rtsCumGain_last, Matrix.one_mul,
        kfPredCov_zero, hCov]; ext i j; simp [Fin.last]
  | succ nD ih =>
    let u₀ : Fin nD → nu → ℝ := u ∘ Fin.castSucc; let y₀ : Fin nD → ny → ℝ := y ∘ Fin.castSucc
    let tLast : Fin (nD + 1) := Fin.last nD; let HLast : Matrix ny nx ℝ := θ.xiAt (u tLast)
    rcases ih u₀ y₀ with ⟨ihMean, ihDiag, ihLag, ihEdge⟩
    let X₀ := fullTrajCovX θ nD; let Ξ₀ := fullObsBlockDiag θ u₀
    let ELast : Matrix ny (Fin (nD + 1) × nx) ℝ := sliceMatrix tLast HLast
    let F₀ := marginalCovY θ u₀; let P₀ := posteriorStateCov θ u₀
    let m₀ := (posteriorStateMean θ u₀ y₀).ofLp; let eY := splitLastEquiv nD ny
    have hObs_sub : (obsBlockDiag θ u).submatrix eY id = Matrix.fromRows Ξ₀ ELast := by
      ext (⟨t, i⟩ | i) ⟨s, j⟩
      · dsimp [eY, Ξ₀, u₀]
      · dsimp [eY, ELast, sliceMatrix, tLast, HLast]; simp [eq_comm]
    have hCovY_sub : (trajCovY θ (nD + 1)).submatrix eY eY =
        Matrix.fromBlocks (trajCovY θ nD) 0 0 θ.covV := by
      ext (⟨t, i⟩ | i) (⟨r, j⟩ | j)
      · simp [eY, trajCovY_def, Matrix.kroneckerMap_apply, Matrix.one_apply]
      · simp [eY, trajCovY_def, Matrix.kroneckerMap_apply, (Fin.castSucc_lt_last t).ne]
      · simp [eY, trajCovY_def, Matrix.kroneckerMap_apply, (Fin.castSucc_lt_last r).ne']
      · simp [eY, trajCovY_def, Matrix.kroneckerMap_apply]
    have hMargCovY_sub : (marginalCovY θ u).submatrix eY eY = Matrix.fromBlocks F₀
        (Ξ₀ * X₀ * ELastᵀ) (ELast * X₀ * Ξ₀ᵀ) (ELast * X₀ * ELastᵀ + θ.covV) := by
      rw [marginalCovY_def, show trajCovX θ (nD + 1) = X₀ from rfl]
      change (obsBlockDiag θ u * X₀ * (obsBlockDiag θ u)ᵀ).submatrix eY eY +
        (trajCovY θ (nD + 1)).submatrix eY eY = _
      have hmul : (obsBlockDiag θ u * X₀ * (obsBlockDiag θ u)ᵀ).submatrix eY eY =
          Matrix.fromRows Ξ₀ ELast * X₀ * (Matrix.fromRows Ξ₀ ELast)ᵀ := by
        rw [← hObs_sub]; ext a b; simp [Matrix.mul_apply, Matrix.submatrix_apply]
      rw [hCovY_sub, hmul, Matrix.fromRows_mul, Matrix.transpose_fromRows,
        Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
      have hF₀_eq : Ξ₀ * X₀ * Ξ₀ᵀ + trajCovY θ nD = F₀ := by
        dsimp [F₀, Ξ₀, X₀]; rw [marginalCovY_def, fullObsBlockDiag_mul_fullTrajCovX_mul_transpose]
      simp only [hF₀_eq, add_zero]
    have hELast_P₀_ELast : ELast * P₀ * ELastᵀ + θ.covV = kfInnovCov θ u tLast := by
      rw [sliceMatrix_quad, ihDiag tLast, rtsCov_last, ← kfPredCov_castSucc_eq θ u le_rfl]; rfl
    let r₀ : Fin nD × ny → ℝ := stackVec y₀ - marginalMeanY θ u₀
    let rLast : ny → ℝ :=
      y tLast - (HLast *ᵥ (fun j ↦ fullTrajMeanX θ u₀ (tLast, j)) + θ.matD *ᵥ u tLast)
    have hRes_sub : (stackVec y - marginalMeanY θ u) ∘ eY = Sum.elim r₀ rLast := by
      ext (⟨t, i⟩ | i)
      · simp only [Function.comp_apply, eY, splitLastEquiv_inl, Sum.elim_inl, r₀, Pi.sub_apply,
          stackVec_apply, marginalMeanY_def, Pi.add_apply, obsBlockDiag_mulVec_apply,
          trajMeanX_apply, feedthroughBlockDiag_mulVec_stackVec, Fin.val_castSucc]
        rw [finStateMeanAt_castSucc_eq θ u (Nat.le_of_lt t.isLt)]; rfl
      · simp only [Function.comp_apply, eY, splitLastEquiv_inr, Sum.elim_inr, rLast, Pi.sub_apply,
          stackVec_apply, marginalMeanY_def, Pi.add_apply, obsBlockDiag_mulVec_apply,
          trajMeanX_apply, feedthroughBlockDiag_mulVec_stackVec, fullTrajMeanX_apply, tLast,
          Fin.val_last]
        rw [finStateMeanAt_castSucc_eq θ u le_rfl]
    obtain ⟨hSeqCov, hSeqMean⟩ := sequential_gaussian_block_update X₀ Ξ₀ ELast
      (marginalCovY_posDef hθ u₀).isUnit P₀ (posteriorStateCov_eq_schur hθ u₀)
      (hELast_P₀_ELast.symm ▸ (kfInnovCov_posDef hθ u tLast).isUnit) r₀ rLast
    let P_mid := X₀ - X₀ * (obsBlockDiag θ u)ᵀ * (marginalCovY θ u)⁻¹ * (obsBlockDiag θ u * X₀)
    let m_mid := fullTrajMeanX θ u₀ +
      (X₀ * (obsBlockDiag θ u)ᵀ * (marginalCovY θ u)⁻¹) *ᵥ (stackVec y - marginalMeanY θ u)
    let K_full : Matrix (Fin (nD + 1) × nx) ny ℝ := P₀ * ELastᵀ * (kfInnovCov θ u tLast)⁻¹
    have hGainReindex : X₀ * (obsBlockDiag θ u)ᵀ * (marginalCovY θ u)⁻¹ =
        (X₀ * (Matrix.fromRows Ξ₀ ELast)ᵀ * ((marginalCovY θ u).submatrix eY eY)⁻¹).submatrix
          id eY.symm := by
      rw [← submatrix_inv_equiv_of_isUnit (marginalCovY_posDef hθ u).isUnit eY, ← hObs_sub]
      ext p q; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← eY.sum_comp]; simp
    have hP_mid_eq : P_mid = P₀ - K_full * ELast * P₀ := by
      dsimp [P_mid]
      rw [show X₀ * (obsBlockDiag θ u)ᵀ * (marginalCovY θ u)⁻¹ * (obsBlockDiag θ u * X₀) =
          X₀ * (Matrix.fromRows Ξ₀ ELast)ᵀ * ((marginalCovY θ u).submatrix eY eY)⁻¹ *
            (Matrix.fromRows Ξ₀ ELast * X₀) by
        rw [hGainReindex, ← hObs_sub]; ext p q
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]; rw [← eY.sum_comp]; simp,
        hMargCovY_sub]
      simpa only [K_full, hELast_P₀_ELast] using hSeqCov
    have hm_mid_eq : m_mid = m₀ + K_full *ᵥ (y tLast - ELast *ᵥ m₀ - θ.matD *ᵥ u tLast) := by
      dsimp [m_mid]
      rw [show (X₀ * (obsBlockDiag θ u)ᵀ * (marginalCovY θ u)⁻¹) *ᵥ
          (stackVec y - marginalMeanY θ u) =
          (X₀ * (Matrix.fromRows Ξ₀ ELast)ᵀ * ((marginalCovY θ u).submatrix eY eY)⁻¹) *ᵥ
            Sum.elim r₀ rLast by
        rw [hGainReindex, ← hRes_sub]; ext p
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
        rw [← eY.sum_comp]; simp, hMargCovY_sub]
      have hseq := hSeqMean; simp only [hELast_P₀_ELast] at hseq
      change fullTrajMeanX θ u₀ + _ = _; rw [hseq]
      have hm₀_def : m₀ = fullTrajMeanX θ u₀ + (X₀ * Ξ₀ᵀ * F₀⁻¹) *ᵥ r₀ :=
        posteriorStateMean_ofLp_eq hθ u₀ y₀
      rw [show rLast - ELast *ᵥ ((X₀ * Ξ₀ᵀ * F₀⁻¹) *ᵥ r₀) =
          y tLast - ELast *ᵥ m₀ - θ.matD *ᵥ u tLast by
        rw [hm₀_def, Matrix.mulVec_add]; dsimp [ELast, rLast]
        simp only [sliceMatrix_mulVec, fullTrajMeanX_apply]; abel, ← add_assoc, ← hm₀_def]
    have hK_block (s : Fin (nD + 1)) :
        K_full.submatrix (fun i ↦ (s, i)) id = rtsCumGain θ u₀ s * kfGain θ u tLast := by
      change (P₀ * ELastᵀ).submatrix (fun i ↦ (s, i)) id * (kfInnovCov θ u tLast)⁻¹ = _
      rw [mul_sliceMatrix_transpose_submatrix, ihEdge s, ← kfPredCov_castSucc_eq θ u le_rfl]
      simp only [kfGain_def, ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
        kfInnovCov_def, Matrix.mul_assoc, tLast, HLast, Fin.val_last]
    have hEP₀_block (r : Fin (nD + 1)) : (ELast * P₀).submatrix id (fun j ↦ (r, j)) =
          HLast * kfPredCov θ u nD * (rtsCumGain θ u₀ r)ᵀ := by
      rw [sliceMatrix_mul_submatrix, ← submatrix_transpose_of_symm
          (posteriorStateCov_posDef hθ u₀).isHermitian.isSymm.eq
          (fun i : nx ↦ (r, i)) (fun j : nx ↦ (tLast, j)),
        ihEdge r, ← kfPredCov_castSucc_eq θ u le_rfl, Matrix.transpose_mul,
        (kfPredCov_posDef hθ u nD).isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hP_mid_block (s r : Fin (nD + 1)) :
        P_mid.submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) =
          P₀.submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) +
            rtsCumGain θ u₀ s * (kfFiltCov θ u tLast - kfPredCov θ u nD) *
              (rtsCumGain θ u₀ r)ᵀ := by
      rw [hP_mid_eq]
      change P₀.submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) -
        (K_full * ELast * P₀).submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) = _
      have hKHP : kfGain θ u tLast * HLast * kfPredCov θ u nD =
          kfPredCov θ u nD - kfFiltCov θ u tLast := by
        have hm := ProbabilityTheory.kalmanMeasUpdateCov_eq_sub HLast θ.covV (kfPredCov θ u nD)
        change kfFiltCov θ u tLast =
          kfPredCov θ u nD - kfGain θ u tLast * HLast * kfPredCov θ u nD at hm; rw [hm]; abel
      rw [show (K_full * ELast * P₀).submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) =
          K_full.submatrix (fun i ↦ (s, i)) id * (ELast * P₀).submatrix id (fun j ↦ (r, j)) by
        rw [Matrix.mul_assoc]; ext i j; simp [Matrix.mul_apply], hK_block s, hEP₀_block r]
      calc P₀.submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) -
            (rtsCumGain θ u₀ s * kfGain θ u tLast) *
              (HLast * kfPredCov θ u nD * (rtsCumGain θ u₀ r)ᵀ)
          = P₀.submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) -
              rtsCumGain θ u₀ s * (kfGain θ u tLast * HLast * kfPredCov θ u nD) *
                (rtsCumGain θ u₀ r)ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by simp only [hKHP, Matrix.mul_sub, Matrix.sub_mul]; abel
    have hm_mid_block (s : Fin (nD + 1)) : (fun i ↦ m_mid (s, i)) = rtsMean θ u₀ y₀ s +
          rtsCumGain θ u₀ s *ᵥ (kfFiltMean θ u y tLast - kfPredMean θ u y nD) := by
      have hEm₀ : ELast *ᵥ m₀ = HLast *ᵥ kfPredMean θ u y nD := by
        rw [sliceMatrix_mulVec, ihMean tLast, rtsMean_last, ← kfPredMean_castSucc_eq θ u y le_rfl]
      ext i; have hm_eval := congrFun hm_mid_eq (s, i); simp only [Pi.add_apply] at hm_eval ⊢
      rw [hm_eval]; dsimp [m₀]; rw [congrFun (ihMean s) i, hEm₀]
      change _ + ((K_full.submatrix (fun k ↦ (s, k)) id) *ᵥ _) i = _
      rw [hK_block s, ← Matrix.mulVec_mulVec, show kfGain θ u tLast *ᵥ
          (y tLast - HLast *ᵥ kfPredMean θ u y nD - θ.matD *ᵥ u tLast) =
          kfFiltMean θ u y tLast - kfPredMean θ u y nD by
        rw [kfFiltMean_def]; dsimp [tLast, HLast]; abel]
    let ALast : Matrix nx (Fin (nD + 1) × nx) ℝ := sliceMatrix tLast θ.matA
    let eX := splitLastEquiv (nD + 1) nx
    have hFullCov_inr (i : nx) (r : Fin (nD + 1)) (j : nx) :
        fullTrajCovX θ (nD + 1) (Fin.last (nD + 1), i) (r.castSucc, j) =
          (ALast * X₀) i (r, j) := by
      simp only [fullTrajCovX_apply, Fin.val_last, Fin.val_castSucc]
      rw [stateCovBlock_succ_left_of_le θ (Nat.le_of_lt_succ r.isLt)]
      exact (congrFun (congrFun (sliceMatrix_mul_submatrix tLast r θ.matA X₀) i) j).symm
    have hObsMul_inl : (fullTrajCovX θ (nD + 1) * (fullObsBlockDiag θ u)ᵀ).submatrix
        (fun p : Fin (nD + 1) × nx ↦ (p.1.castSucc, p.2)) id = X₀ * (obsBlockDiag θ u)ᵀ := by
      ext ⟨s, i⟩ r
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← eX.sum_comp]; simp only [Fintype.sum_sum_type, eX, splitLastEquiv_inl,
        splitLastEquiv_inr, fullObsBlockDiag_apply, (Fin.castSucc_lt_last r.1).ne, ↓reduceIte,
        mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun ⟨q, k⟩ _ ↦ ?_; simp [obsBlockDiag_apply]; rfl
    have hObsMul_inr : (fullTrajCovX θ (nD + 1) * (fullObsBlockDiag θ u)ᵀ).submatrix
        (fun i : nx ↦ (Fin.last (nD + 1), i)) id = ALast * X₀ * (obsBlockDiag θ u)ᵀ := by
      ext i r
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← eX.sum_comp]; simp only [Fintype.sum_sum_type, eX, splitLastEquiv_inl,
        splitLastEquiv_inr, fullObsBlockDiag_apply, (Fin.castSucc_lt_last r.1).ne, ↓reduceIte,
        mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun ⟨q, k⟩ _ ↦ ?_
      rw [hFullCov_inr]; simp only [obsBlockDiag_apply, Matrix.mul_apply, Fin.castSucc_inj]
    have hObsMul_inl_tr : (fullObsBlockDiag θ u * fullTrajCovX θ (nD + 1)).submatrix id
        (fun p : Fin (nD + 1) × nx ↦ (p.1.castSucc, p.2)) = obsBlockDiag θ u * X₀ := by
      rw [← Matrix.transpose_inj, Matrix.transpose_submatrix, Matrix.transpose_mul,
        fullTrajCovX_transpose, hObsMul_inl, Matrix.transpose_mul, fullTrajCovX_transpose]
    have hPostMean_inl (s : Fin (nD + 1)) (i : nx) :
        (posteriorStateMean θ u y).ofLp (s.castSucc, i) = m_mid (s, i) := by
      rw [posteriorStateMean_ofLp_eq hθ u y]
      simp only [Pi.add_apply, fullTrajMeanX_apply, Fin.val_castSucc]
      rw [finStateMeanAt_castSucc_eq θ u (Nat.le_of_lt_succ s.isLt)]
      let fInl := fun p : Fin (nD + 1) × nx ↦ (p.1.castSucc, p.2)
      change _ + (((fullTrajCovX θ (nD + 1) * (fullObsBlockDiag θ u)ᵀ).submatrix fInl id *
        (marginalCovY θ u)⁻¹) *ᵥ _) (s, i) = _
      rw [hObsMul_inl]; rfl
    have hPostMean_inr (i : nx) : (posteriorStateMean θ u y).ofLp (Fin.last (nD + 1), i) =
          (θ.matA *ᵥ (fun j ↦ m_mid (tLast, j)) + θ.matB *ᵥ u tLast) i := by
      rw [posteriorStateMean_ofLp_eq hθ u y]
      have hprior : fullTrajMeanX θ u (Fin.last (nD + 1), i) =
          (ALast *ᵥ fullTrajMeanX θ u₀ + θ.matB *ᵥ u tLast) i := by
        simp only [fullTrajMeanX_apply, Fin.val_last]
        have hsucc := finStateMeanAt_succ θ u tLast; simp only [tLast, Fin.val_last] at hsucc
        rw [hsucc, finStateMeanAt_castSucc_eq θ u le_rfl]
        dsimp [ALast, u₀, tLast]; rw [sliceMatrix_mulVec]; rfl
      simp only [Pi.add_apply]; rw [hprior]
      change _ + (((fullTrajCovX θ (nD + 1) * (fullObsBlockDiag θ u)ᵀ).submatrix
        (fun k : nx ↦ (Fin.last (nD + 1), k)) id * (marginalCovY θ u)⁻¹) *ᵥ _) i = _
      rw [hObsMul_inr, ← sliceMatrix_mulVec tLast θ.matA m_mid]; dsimp [m_mid, ALast]
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_add, Pi.add_apply]; ring
    have hPostCov_inl_inl (s r : Fin (nD + 1)) :
        (posteriorStateCov θ u).submatrix (fun i ↦ (s.castSucc, i)) (fun j ↦ (r.castSucc, j)) =
          P_mid.submatrix (fun i ↦ (s, i)) (fun j ↦ (r, j)) := by
      rw [posteriorStateCov_eq_schur hθ u]; ext i j
      let fInl := fun p : Fin (nD + 1) × nx ↦ (p.1.castSucc, p.2)
      change X₀ (s, i) (r, j) - (((fullTrajCovX θ (nD + 1) *
        (fullObsBlockDiag θ u)ᵀ).submatrix fInl id * (marginalCovY θ u)⁻¹ *
        (fullObsBlockDiag θ u * fullTrajCovX θ (nD + 1)).submatrix id fInl) (s, i) (r, j)) = _
      rw [hObsMul_inl, hObsMul_inl_tr]; rfl
    have hPostCov_inr_inl (r : Fin (nD + 1)) :
        (posteriorStateCov θ u).submatrix (fun i ↦ (Fin.last (nD + 1), i))
          (fun j ↦ (r.castSucc, j)) =
          θ.matA * P_mid.submatrix (fun i ↦ (tLast, i)) (fun j ↦ (r, j)) := by
      rw [← sliceMatrix_mul_submatrix tLast r θ.matA P_mid, posteriorStateCov_eq_schur hθ u]
      ext i j
      let fInl := fun p : Fin (nD + 1) × nx ↦ (p.1.castSucc, p.2)
      change fullTrajCovX θ (nD + 1) (Fin.last (nD + 1), i) (r.castSucc, j) -
        (((fullTrajCovX θ (nD + 1) * (fullObsBlockDiag θ u)ᵀ).submatrix
          (fun k : nx ↦ (Fin.last (nD + 1), k)) id * (marginalCovY θ u)⁻¹ *
          (fullObsBlockDiag θ u * fullTrajCovX θ (nD + 1)).submatrix id fInl) i (r, j)) = _
      rw [hFullCov_inr, hObsMul_inr, hObsMul_inl_tr]; dsimp [P_mid, ALast]
      rw [Matrix.mul_sub]; simp only [Matrix.sub_apply, Matrix.mul_assoc]
    have hPostCov_inr_inr : (posteriorStateCov θ u).submatrix (fun i ↦ (Fin.last (nD + 1), i))
          (fun j ↦ (Fin.last (nD + 1), j)) =
          θ.matA * P_mid.submatrix (fun i ↦ (tLast, i)) (fun j ↦ (tLast, j)) * θ.matAᵀ +
            θ.covW := by
      have hR_inr : (fullObsBlockDiag θ u * fullTrajCovX θ (nD + 1)).submatrix id
          (fun k : nx ↦ (Fin.last (nD + 1), k)) = obsBlockDiag θ u * X₀ * ALastᵀ := by
        rw [← Matrix.transpose_inj, Matrix.transpose_submatrix, Matrix.transpose_mul,
          fullTrajCovX_transpose, hObsMul_inr, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, fullTrajCovX_transpose, Matrix.mul_assoc]
      have hFullCov_diag : (fullTrajCovX θ (nD + 1)).submatrix (fun i ↦ (Fin.last (nD + 1), i))
          (fun j ↦ (Fin.last (nD + 1), j)) = ALast * X₀ * ALastᵀ + θ.covW := by
        rw [sliceMatrix_quad, show X₀.submatrix (fun i ↦ (tLast, i)) (fun j ↦ (tLast, j)) =
          stateCovBlock θ nD nD by ext i j; simp [X₀, tLast], ← stateCovBlock_succ_diag θ nD]
        ext i j; simp
      rw [← sliceMatrix_quad tLast θ.matA P_mid, posteriorStateCov_eq_schur hθ u]; ext i j
      let fInr := fun k : nx ↦ (Fin.last (nD + 1), k)
      change (fullTrajCovX θ (nD + 1)).submatrix fInr fInr i j -
        (((fullTrajCovX θ (nD + 1) * (fullObsBlockDiag θ u)ᵀ).submatrix fInr id *
          (marginalCovY θ u)⁻¹ *
          (fullObsBlockDiag θ u * fullTrajCovX θ (nD + 1)).submatrix id fInr) i j) = _
      rw [hFullCov_diag, hObsMul_inr, hR_inr]; dsimp [P_mid, ALast]
      rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.sub_apply, Matrix.mul_assoc]; ring
    have hm_mid_last : (fun i ↦ m_mid (tLast, i)) = kfFiltMean θ u y tLast := by
      rw [hm_mid_block tLast, rtsMean_last, rtsCumGain_last, Matrix.one_mulVec,
        ← kfPredMean_castSucc_eq θ u y le_rfl, add_sub_cancel]
    have hP_mid_last : P_mid.submatrix (fun i ↦ (tLast, i)) (fun j ↦ (tLast, j)) =
        kfFiltCov θ u tLast := by
      rw [hP_mid_block tLast tLast, ihDiag tLast, rtsCov_last, rtsCumGain_last, Matrix.one_mul,
        Matrix.transpose_one, Matrix.mul_one, ← kfPredCov_castSucc_eq θ u le_rfl, add_sub_cancel]
    have hm_mid_rts (s : Fin (nD + 1)) : (fun i ↦ m_mid (s, i)) = rtsMean θ u y s.castSucc := by
      induction s using Fin.reverseInduction with
      | last =>
        rw [hm_mid_last, rtsMean_castSucc (t := tLast),
          show tLast.succ = Fin.last (nD + 1) from Fin.ext (by simp [tLast]), rtsMean_last]
        simp [tLast]
      | cast t ih_s =>
        rw [hm_mid_block t.castSucc, rtsMean_castSucc, rtsCumGain_castSucc,
          ← Matrix.mulVec_mulVec, rtsMean_castSucc (t := t.castSucc),
          show (t.castSucc : Fin (nD + 1)).succ = t.succ.castSucc from rfl, ← ih_s,
          hm_mid_block t.succ, kfFiltMean_castSucc_eq, rtsGain_castSucc_eq]
        simp only [Fin.val_castSucc]; rw [kfPredMean_castSucc_eq θ u y (Nat.succ_le_of_lt t.isLt)]
        rw [show rtsMean θ u₀ y₀ t.succ +
            rtsCumGain θ u₀ t.succ *ᵥ (kfFiltMean θ u y tLast - kfPredMean θ u y nD) -
            kfPredMean θ u₀ y₀ (t.1 + 1) =
            (rtsMean θ u₀ y₀ t.succ - kfPredMean θ u₀ y₀ (t.1 + 1)) +
              rtsCumGain θ u₀ t.succ *ᵥ (kfFiltMean θ u y tLast - kfPredMean θ u y nD) by abel,
          Matrix.mulVec_add, add_assoc]
    have hP_mid_rts (s : Fin (nD + 1)) :
        P_mid.submatrix (fun i ↦ (s, i)) (fun j ↦ (s, j)) = rtsCov θ u s.castSucc := by
      induction s using Fin.reverseInduction with
      | last =>
        rw [hP_mid_last, rtsCov_castSucc (t := tLast),
          show tLast.succ = Fin.last (nD + 1) from Fin.ext (by simp [tLast]), rtsCov_last]
        simp [tLast]
      | cast t ih_s =>
        rw [hP_mid_block t.castSucc t.castSucc, ihDiag t.castSucc, rtsCov_castSucc,
          rtsCumGain_castSucc, Matrix.transpose_mul, rtsCov_castSucc (t := t.castSucc),
          show (t.castSucc : Fin (nD + 1)).succ = t.succ.castSucc from rfl, ← ih_s,
          hP_mid_block t.succ t.succ, ihDiag t.succ, kfFiltCov_castSucc_eq, rtsGain_castSucc_eq]
        simp only [Fin.val_castSucc]; rw [kfPredCov_castSucc_eq θ u (Nat.succ_le_of_lt t.isLt)]
        rw [show rtsCov θ u₀ t.succ +
            rtsCumGain θ u₀ t.succ * (kfFiltCov θ u tLast - kfPredCov θ u nD) *
              (rtsCumGain θ u₀ t.succ)ᵀ - kfPredCov θ u₀ (t.1 + 1) =
            (rtsCov θ u₀ t.succ - kfPredCov θ u₀ (t.1 + 1)) +
              rtsCumGain θ u₀ t.succ * (kfFiltCov θ u tLast - kfPredCov θ u nD) *
                (rtsCumGain θ u₀ t.succ)ᵀ by abel,
          Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc, add_assoc, u₀]
    have hPart1 : ∀ s' : Fin (nD + 2),
        (fun i ↦ (posteriorStateMean θ u y).ofLp (s', i)) = rtsMean θ u y s' := by
      refine Fin.lastCases ?_ fun s ↦ by rw [← hm_mid_rts s]; ext i; exact hPostMean_inl s i
      rw [rtsMean_last]
      have hkpred := kfPredMean_succ θ u y tLast; simp only [tLast, Fin.val_last] at hkpred
      rw [hkpred, ← hm_mid_last]; ext i; exact hPostMean_inr i
    have hPart2 : ∀ s' : Fin (nD + 2),
        (posteriorStateCov θ u).submatrix (fun i ↦ (s', i)) (fun j ↦ (s', j)) = rtsCov θ u s' := by
      refine Fin.lastCases ?_ fun s ↦ by rw [hPostCov_inl_inl s s, hP_mid_rts s]
      rw [rtsCov_last, hPostCov_inr_inr, hP_mid_last]
      simpa only [tLast, Fin.val_last] using (kfPredCov_succ θ u tLast).symm
    have hPart3 : ∀ t' : Fin (nD + 1),
        (posteriorStateCov θ u).submatrix (fun i ↦ (t'.succ, i)) (fun j ↦ (t'.castSucc, j)) =
          rtsCov θ u t'.succ * (rtsGain θ u t')ᵀ := by
      refine Fin.lastCases ?_ fun t ↦ ?_
      · change (posteriorStateCov θ u).submatrix (fun i ↦ (tLast.succ, i))
          (fun j ↦ (tLast.castSucc, j)) = rtsCov θ u tLast.succ * (rtsGain θ u tLast)ᵀ
        rw [show tLast.succ = Fin.last (nD + 1) from Fin.ext (by simp [tLast]),
          hPostCov_inr_inl tLast, hP_mid_last, rtsCov_last, rtsGain_def]
        set Ppred1 := kfPredCov θ u (nD + 1)
        have hPpred1 : Ppred1.PosDef := kfPredCov_posDef hθ u (nD + 1)
        simp only [tLast, Fin.val_last]
        change θ.matA * kfFiltCov θ u (Fin.last nD) =
          Ppred1 * (kfFiltCov θ u (Fin.last nD) * θ.matAᵀ * Ppred1⁻¹)ᵀ
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_nonsing_inv, hPpred1.isHermitian.isSymm.eq,
          (kfFiltCov_posDef hθ u tLast).isHermitian.isSymm.eq, ← Matrix.mul_assoc Ppred1 Ppred1⁻¹,
          Matrix.mul_nonsing_inv Ppred1 ((Matrix.isUnit_iff_isUnit_det _).mp hPpred1.isUnit),
          Matrix.one_mul]
      · rw [show (t.castSucc : Fin (nD + 1)).succ = t.succ.castSucc from rfl,
          hPostCov_inl_inl t.succ t.castSucc, hP_mid_block t.succ t.castSucc,
          ihLag t, rtsCumGain_castSucc, Matrix.transpose_mul, ← hP_mid_rts t.succ,
          hP_mid_block t.succ t.succ, ihDiag t.succ, rtsGain_castSucc_eq, Matrix.add_mul]
        simp only [Matrix.mul_assoc, u₀]
    have hPart4 : ∀ s' : Fin (nD + 2),
        (posteriorStateCov θ u).submatrix (fun i ↦ (s', i)) (fun j ↦ (Fin.last (nD + 1), j)) =
          rtsCumGain θ u s' * kfPredCov θ u (nD + 1) := by
      refine Fin.lastCases ?_ fun s ↦ ?_
      · rw [hPart2 (Fin.last (nD + 1)), rtsCov_last, rtsCumGain_last, Matrix.one_mul]
      · have hPsym : (posteriorStateCov θ u)ᵀ = posteriorStateCov θ u :=
          (posteriorStateCov_posDef hθ u).isHermitian.isSymm.eq
        have hPM_tr : (P_mid.submatrix (fun i ↦ (tLast, i)) (fun j ↦ (s, j)))ᵀ =
            P_mid.submatrix (fun i ↦ (s, i)) (fun j ↦ (tLast, j)) := by
          rw [← hPostCov_inl_inl tLast s, ← hPostCov_inl_inl s tLast]
          exact submatrix_transpose_of_symm hPsym _ _
        have hPM_edge : P_mid.submatrix (fun i ↦ (s, i)) (fun j ↦ (tLast, j)) =
            rtsCumGain θ u₀ s * kfFiltCov θ u tLast := by
          rw [hP_mid_block s tLast, ihEdge s, rtsCumGain_last, Matrix.transpose_one,
            Matrix.mul_one, ← kfPredCov_castSucc_eq θ u le_rfl, ← Matrix.mul_add, add_sub_cancel]
        have hL_mul : rtsGain θ u tLast * kfPredCov θ u (nD + 1) =
            kfFiltCov θ u tLast * θ.matAᵀ := by
          have hPpred1 : (kfPredCov θ u (nD + 1)).PosDef := kfPredCov_posDef hθ u (nD + 1)
          rw [rtsGain_def]; simp only [tLast, Fin.val_last]
          rw [Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPpred1.isUnit),
            Matrix.mul_one]
        rw [← submatrix_transpose_of_symm hPsym (fun i : nx ↦ (Fin.last (nD + 1), i))
            (fun j : nx ↦ (s.castSucc, j)),
          hPostCov_inr_inl s, Matrix.transpose_mul, hPM_tr, hPM_edge, rtsCumGain_castSucc_step]
        dsimp [u₀, tLast] at hL_mul ⊢; rw [Matrix.mul_assoc, ← hL_mul, Matrix.mul_assoc]
    exact ⟨hPart1, hPart2, hPart3, hPart4⟩

/-- **Exact Bayesian Optimality of the RTS Smoother Mean**: the conditional posterior mean of $x_s$
given $\mathbf{y}_{0:n_D-1}$ equals `rtsMean θ u y s i`. -/
theorem posteriorStateMean_eq_rtsMean {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (s : Fin (nD + 1)) (i : nx) : (posteriorStateMean θ u y).ofLp (s, i) = rtsMean θ u y s i :=
  congrFun ((rts_bayesian_optimality_induction nD hθ u y).1 s) i

/-- **Exact Bayesian Optimality of the RTS Smoother Covariance**: the $(s, s)$ diagonal block of
`posteriorStateCov θ u` equals `rtsCov θ u s`. -/
theorem posteriorStateCov_diag_eq_rtsCov {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (s : Fin (nD + 1)) :
    (posteriorStateCov θ u).submatrix (fun i ↦ (s, i)) (fun j ↦ (s, j)) = rtsCov θ u s :=
  (rts_bayesian_optimality_induction nD hθ u (fun _ _ ↦ 0)).2.1 s

/-- **Exact Bayesian Optimality of the RTS Lag-One Cross-Covariance**:
$\mathrm{Cov}(x_{t+1}, x_t \mid \mathbf{y}, \hat{\theta}, \mathbf{u}) = P_{t+1 \mid n_D} L_t^\top$.
-/
theorem posteriorStateCov_lagOne_eq_rtsCov_mul_rtsGain {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (t : Fin nD) :
    (posteriorStateCov θ u).submatrix (fun i ↦ (t.succ, i)) (fun j ↦ (t.castSucc, j)) =
      rtsCov θ u t.succ * (rtsGain θ u t)ᵀ :=
  (rts_bayesian_optimality_induction nD hθ u (fun _ _ ↦ 0)).2.2.1 t

/-- Transposed lag-one cross-covariance block
$\mathrm{Cov}(x_t, x_{t+1} \mid \mathbf{y}, \hat{\theta}, \mathbf{u}) = L_t P_{t+1 \mid n_D}$. -/
theorem posteriorStateCov_lagOne_transpose_eq_rtsGain_mul_rtsCov {nD : ℕ}
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ)
    (t : Fin nD) : (posteriorStateCov θ u).submatrix (fun i ↦ (t.castSucc, i))
      (fun j ↦ (t.succ, j)) = rtsGain θ u t * rtsCov θ u t.succ := by
  rw [← submatrix_transpose_of_symm (posteriorStateCov_posDef hθ u).isHermitian.isSymm.eq
      (fun i : nx ↦ (t.succ, i)) (fun j : nx ↦ (t.castSucc, j)),
    posteriorStateCov_lagOne_eq_rtsCov_mul_rtsGain hθ u t, Matrix.transpose_mul,
    Matrix.transpose_transpose, (rtsCov_posDef hθ u t.succ).isHermitian.isSymm.eq]

/-- At the final observed time $n_D - 1$ ($1 \le n_D$), the posterior state mean equals
`kfFiltMean`. -/
theorem posteriorStateMean_pred_last_eq_kfFiltMean {nD : ℕ} (hnD : 1 ≤ nD)
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) (i : nx) : (posteriorStateMean θ u y).ofLp (⟨nD - 1, by omega⟩, i) =
      kfFiltMean θ u y ⟨nD - 1, by omega⟩ i := by
  rw [posteriorStateMean_eq_rtsMean hθ u y, rtsMean_pred_last hnD]

/-- At the final observed time $n_D - 1$ ($1 \le n_D$), the posterior state covariance equals
`kfFiltCov`. -/
theorem posteriorStateCov_pred_last_eq_kfFiltCov {nD : ℕ} (hnD : 1 ≤ nD)
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) :
    (posteriorStateCov θ u).submatrix (fun i ↦ (⟨nD - 1, by omega⟩, i))
      (fun j ↦ (⟨nD - 1, by omega⟩, j)) = kfFiltCov θ u ⟨nD - 1, by omega⟩ := by
  rw [posteriorStateCov_diag_eq_rtsCov hθ u, rtsCov_pred_last hnD]

end BayesianOptimality

/-! ### 4. Source Discrepancy Counterexample for Prior Initialization and Feedthrough -/

/-- **Counterexample on genuine `FeasibleParams (Fin 1) (Fin 1) (Fin 1)`** (`sec_05_EM.tex`,
line 119 and `\label{eq:kalman filter}` line 123): for $A = 1$, $B = 0$, $C_0 = 1$, $C = 0$,
$D = 1$, $\mu_{x_0} = 0$, $S_{x_0} = S_w = S_v = 1$, $u_0 = 1$, and $y_0 = 3$, the true posterior
distribution of $x_0 \mid y_0$ has mean $1$ and variance $1/2$ (matching `kfFiltMean` and
`kfFiltCov`), whereas setting $(\hat{x}_{0 \mid 0}, P_{0 \mid 0}) = (\mu_{x_0}, S_{x_0}) = (0, 1)$
or omitting $-D u_0$ in the innovation (giving $\hat{x}_{0 \mid 0} = 3/2$) disagrees with the true
posterior moments. -/
theorem kalman_literal_prior_and_feedthrough_counterexample :
    let θ : ParamSpace (Fin 1) (Fin 1) (Fin 1) := ParamSpace.mk' 1 0 1 0 1 0 1 1 1
    let u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let y : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 3
    θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) ∧
      (posteriorStateMean θ u y).ofLp (0, 0) = 1 ∧ kfFiltMean θ u y 0 0 = 1 ∧
      posteriorStateCov θ u (0, 0) (0, 0) = 1 / 2 ∧ kfFiltCov θ u 0 0 0 = 1 / 2 ∧
      θ.meanX0 0 ≠ (posteriorStateMean θ u y).ofLp (0, 0) ∧
      θ.covX0 0 0 ≠ posteriorStateCov θ u (0, 0) (0, 0) ∧
      (kfPredMean θ u y 0 + kfGain θ u 0 *ᵥ (y 0 - θ.xiAt (u 0) *ᵥ kfPredMean θ u y 0)) 0 = 3 / 2 ∧
      (kfPredMean θ u y 0 + kfGain θ u 0 *ᵥ (y 0 - θ.xiAt (u 0) *ᵥ kfPredMean θ u y 0)) 0 ≠
        (posteriorStateMean θ u y).ofLp (0, 0) := by
  intro θ u y
  have hθ : θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) := by
    simp [θ, mem_feasibleParams_iff, Matrix.PosDef.one]
  have hXi : θ.xiAt (u 0) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [θ, ParamSpace.xiAt_def, obsMatrix_def]
  have hInnov : kfInnovCov θ u 0 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [hXi, θ]; norm_num
  have hInnovInv : (kfInnovCov θ u 0)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hInnov]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp
  have hGain : kfGain θ u 0 = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [kfGain_def, ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov, ← kfInnovCov_def,
      hInnovInv, hXi]
    ext i j; fin_cases i; fin_cases j; simp [θ]
  have hFiltMean : kfFiltMean θ u y 0 0 = 1 := by
    rw [kfFiltMean_apply, hGain]; simp [hXi, θ, u, y, Matrix.mulVec, dotProduct]; norm_num
  have hFiltCov : kfFiltCov θ u 0 0 0 = 1 / 2 := by
    rw [kfFiltCov_apply, hGain]; simp [hXi, θ]; norm_num
  have hPostMean : (posteriorStateMean θ u y).ofLp (0, 0) = 1 := by
    rw [← hFiltMean]; exact posteriorStateMean_pred_last_eq_kfFiltMean (le_refl 1) hθ u y 0
  have hPostCov : posteriorStateCov θ u (0, 0) (0, 0) = 1 / 2 := by
    rw [← hFiltCov]
    exact congrFun (congrFun (posteriorStateCov_pred_last_eq_kfFiltCov (le_refl 1) hθ u) 0) 0
  have hNoD : (kfPredMean θ u y 0 +
      kfGain θ u 0 *ᵥ (y 0 - θ.xiAt (u 0) *ᵥ kfPredMean θ u y 0)) 0 = 3 / 2 := by
    simp [hGain, hXi, θ, y, Matrix.mulVec, dotProduct]; norm_num
  refine ⟨hθ, hPostMean, hFiltMean, hPostCov, hFiltCov, ?_, ?_, hNoD, ?_⟩
  · rw [hPostMean]; simp [θ]
  · rw [hPostCov]; simp [θ]
  · rw [hNoD, hPostMean]; norm_num

/-! ### 5. Posterior First- and Second-Moment Bochner Integral Identities -/

/-- Elementwise `ContinuousENorm` aligned with `Matrix`'s default product topology. -/
@[instance_reducible]
scoped instance instContinuousENormMatrix {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n ℝ)
    Matrix.seminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n ℝ)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

section PosteriorMoments
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

/-- Gaussian measure instance for `posteriorStateLaw θ u y`. -/
instance instIsGaussianPosteriorStateLaw {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : IsGaussian (posteriorStateLaw θ u y) := by
  rw [posteriorStateLaw_def]; infer_instance

/-- Every coordinate `x.ofLp p` has finite second moment (`MemLp ... 2`) under
`posteriorStateLaw θ u y`. -/
theorem memLp_coord_posteriorStateLaw {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (p : Fin (nD + 1) × nx) :
    MemLp (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦ x.ofLp p) 2 (posteriorStateLaw θ u y) :=
  (EuclideanSpace.proj (𝕜 := ℝ) p).comp_memLp' IsGaussian.memLp_two_id

/-- Every single-step state slice `fun i ↦ x.ofLp (s, i)` is Bochner integrable under
`posteriorStateLaw θ u y`. -/
theorem integrable_stateSlice_posteriorStateLaw {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (s : Fin (nD + 1)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦ fun i ↦ x.ofLp (s, i))
      (posteriorStateLaw θ u y) :=
  integrable_pi_iff.mpr fun i ↦ (memLp_coord_posteriorStateLaw θ u y (s, i)).integrable one_le_two

/-- Every outer product `Matrix.vecMulVec (fun i ↦ x.ofLp (r, i)) (fun j ↦ x.ofLp (s, j))` is
Bochner integrable under `posteriorStateLaw θ u y`. -/
theorem integrable_vecMulVec_posteriorStateLaw {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (r s : Fin (nD + 1)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      Matrix.vecMulVec (fun i ↦ x.ofLp (r, i)) (fun j ↦ x.ofLp (s, j)))
      (posteriorStateLaw θ u y) :=
  integrable_pi_iff.mpr fun i ↦ integrable_pi_iff.mpr fun j ↦
    (memLp_coord_posteriorStateLaw θ u y (r, i)).integrable_mul
      (memLp_coord_posteriorStateLaw θ u y (s, j))

private lemma integral_coord_posteriorStateLaw {nD : ℕ} (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (p : Fin (nD + 1) × nx) :
    ∫ x, x.ofLp p ∂posteriorStateLaw θ u y = (posteriorStateMean θ u y).ofLp p := by
  rw [show (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦ x.ofLp p) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) p) from rfl,
    IsGaussian.integral_dual, posteriorStateLaw_def, integral_id_multivariateGaussian]; rfl

private lemma integral_vecMulVec_posteriorStateLaw_eq {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (r s : Fin (nD + 1)) : ∫ x, Matrix.vecMulVec (fun i ↦ x.ofLp (r, i)) (fun j ↦ x.ofLp (s, j))
        ∂posteriorStateLaw θ u y = Matrix.vecMulVec (rtsMean θ u y r) (rtsMean θ u y s) +
        (posteriorStateCov θ u).submatrix (fun i ↦ (r, i)) (fun j ↦ (s, j)) := by
  have hRowInt : ∀ i : nx, Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      fun j : nx ↦ x.ofLp (r, i) * x.ofLp (s, j)) (posteriorStateLaw θ u y) :=
    fun i ↦ integrable_pi_iff.mpr fun j ↦
      (memLp_coord_posteriorStateLaw θ u y (r, i)).integrable_mul
        (memLp_coord_posteriorStateLaw θ u y (s, j))
  ext i j
  change (∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      (fun a b : nx ↦ x.ofLp (r, a) * x.ofLp (s, b)) ∂posteriorStateLaw θ u y) i j = _
  rw [eval_integral hRowInt i, eval_integral (integrable_pi_iff.mp (hRowInt i)) j]
  simp only [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.submatrix_apply]
  have hcov : cov[fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦ x.ofLp (r, i),
      fun x ↦ x.ofLp (s, j); posteriorStateLaw θ u y] = posteriorStateCov θ u (r, i) (s, j) := by
    rw [posteriorStateLaw_def]
    exact covariance_eval_multivariateGaussian (posteriorStateCov_posDef hθ u).posSemidef
      (r, i) (s, j)
  have hsub := covariance_eq_sub (memLp_coord_posteriorStateLaw θ u y (r, i))
    (memLp_coord_posteriorStateLaw θ u y (s, j))
  simp only [Pi.mul_apply, integral_coord_posteriorStateLaw θ u y,
    posteriorStateMean_eq_rtsMean hθ u y] at hsub
  linarith

/-- **Posterior First-Moment Identity** (`sec_99_appendix.tex`, `\label{eq:expectation 1}`):
$\mathbb{E}[x_s \mid \mathbf{y}, \hat{\theta}, \mathbf{u}] = \hat{x}_{s \mid n_D}$. -/
theorem integral_posteriorStateLaw_eq_rtsMean {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (s : Fin (nD + 1)) : ∫ x, (fun i ↦ x.ofLp (s, i)) ∂posteriorStateLaw θ u y =
      rtsMean θ u y s := by
  have hInt := integrable_pi_iff.mp (integrable_stateSlice_posteriorStateLaw θ u y s)
  ext i
  rw [eval_integral hInt i, integral_coord_posteriorStateLaw θ u y (s, i),
    posteriorStateMean_eq_rtsMean hθ u y s i]

/-- **Posterior Same-Time Second-Moment Identity** (`sec_05_EM.tex`, `\label{eq:correlation}`;
`sec_99_appendix.tex`, `\label{eq:expectation 2}`):
$\mathbb{E}[x_s x_s^\top \mid \mathbf{y}, \hat{\theta}, \mathbf{u}] =
\hat{x}_{s \mid n_D} \hat{x}_{s \mid n_D}^\top + P_{s \mid n_D}$. -/
theorem integral_vecMulVec_self_posteriorStateLaw {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (s : Fin (nD + 1)) : ∫ x, Matrix.vecMulVec (fun i ↦ x.ofLp (s, i)) (fun j ↦ x.ofLp (s, j))
        ∂posteriorStateLaw θ u y =
      Matrix.vecMulVec (rtsMean θ u y s) (rtsMean θ u y s) + rtsCov θ u s := by
  rw [integral_vecMulVec_posteriorStateLaw_eq hθ u y s s, posteriorStateCov_diag_eq_rtsCov hθ u s]

/-- **Posterior Lag-One Second-Moment Identity** (`sec_05_EM.tex`, `\label{eq:correlation}`;
`sec_99_appendix.tex`, `\label{eq:expectation 3}`):
$\mathbb{E}[x_{t+1} x_t^\top \mid \mathbf{y}, \hat{\theta}, \mathbf{u}] =
\hat{x}_{t+1 \mid n_D} \hat{x}_{t \mid n_D}^\top + P_{t+1 \mid n_D} L_t^\top$. -/
theorem integral_vecMulVec_succ_posteriorStateLaw {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (t : Fin nD) : ∫ x, Matrix.vecMulVec (fun i ↦ x.ofLp (t.succ, i))
        (fun j ↦ x.ofLp (t.castSucc, j)) ∂posteriorStateLaw θ u y =
      Matrix.vecMulVec (rtsMean θ u y t.succ) (rtsMean θ u y t.castSucc) +
        rtsCov θ u t.succ * (rtsGain θ u t)ᵀ := by
  rw [integral_vecMulVec_posteriorStateLaw_eq hθ u y t.succ t.castSucc,
    posteriorStateCov_lagOne_eq_rtsCov_mul_rtsGain hθ u t]

/-- Transposed lag-one second-moment identity
$\mathbb{E}[x_t x_{t+1}^\top \mid \mathbf{y}, \hat{\theta}, \mathbf{u}] =
\hat{x}_{t \mid n_D} \hat{x}_{t+1 \mid n_D}^\top + L_t P_{t+1 \mid n_D}$. -/
theorem integral_vecMulVec_castSucc_succ_posteriorStateLaw {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (t : Fin nD) : ∫ x, Matrix.vecMulVec (fun i ↦ x.ofLp (t.castSucc, i))
        (fun j ↦ x.ofLp (t.succ, j)) ∂posteriorStateLaw θ u y =
      Matrix.vecMulVec (rtsMean θ u y t.castSucc) (rtsMean θ u y t.succ) +
        rtsGain θ u t * rtsCov θ u t.succ := by
  rw [integral_vecMulVec_posteriorStateLaw_eq hθ u y t.castSucc t.succ,
    posteriorStateCov_lagOne_transpose_eq_rtsGain_mul_rtsCov hθ u t]

end PosteriorMoments

end Papers.arxiv_2502_15667
