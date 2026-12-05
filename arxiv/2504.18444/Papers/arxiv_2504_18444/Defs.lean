module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinay Kanakeri, Aritra Mitra,
   "Boosting-Enabled Robust System Identification of Partially Observed LTI Systems Under
   Heavy-Tailed Noise", arXiv:2504.18444 (v1), https://arxiv.org/abs/2504.18444. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Statistics.Estimation.FrechetMean.GeometricMedian
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Problem Formulation and Boosting-Enabled Robust System Identification Algorithm

This module formalizes the partially observed discrete-time linear time-invariant (LTI) system
model, the Markov parameters and noise transfer matrices, the single-rollout and bucketed Toeplitz
data representations, the per-bucket ordinary least-squares (OLS) estimator, its Frobenius
least-squares optimality and error decomposition, and the Frobenius geometric-median boosting
estimator from Sections 1–3 of `arXiv:2504.18444v1`.

## Main declarations

- `Papers.arxiv_2504_18444.ltiState`, `Papers.arxiv_2504_18444.ltiOutput`:
  state and output trajectory recursion for the partially observed LTI system starting from zero
  initial state $x_0 = 0$ (Assumption 2).
- `Papers.arxiv_2504_18444.ltiState_eq_sum`, `Papers.arxiv_2504_18444.ltiOutput_eq_sum`:
  closed-form convolution representations of $x_t$ and $y_t$.
- `Papers.arxiv_2504_18444.markovParameters`, `Papers.arxiv_2504_18444.noiseTransferMatrix`:
  the first $T$ Markov parameters $G = [D, CB, CAB, \ldots, CA^{T-2}B] \in \mathbb{R}^{p \times mT}$
  and process-noise transfer matrix $F = [0, C, CA, \ldots, CA^{T-2}] \in \mathbb{R}^{p \times nT}$.
- `Papers.arxiv_2504_18444.rolloutOutputMatrix`,
  `Papers.arxiv_2504_18444.rolloutToeplitzMatrix`,
  `Papers.arxiv_2504_18444.rolloutStackVec`,
  `Papers.arxiv_2504_18444.rolloutOutputMatrix_eq`:
  single-rollout trajectory matrices $y^{(i)}, U^{(i)}, W^{(i)}, v^{(i)}$, stacked column vectors
  $\hat{u}_t^{(i)}$, and the linear rollout identity $y^{(i)} = G U^{(i)} + F W^{(i)} + v^{(i)}$.
- `Papers.arxiv_2504_18444.bucketOutputMatrix`,
  `Papers.arxiv_2504_18444.bucketInputMatrix`,
  `Papers.arxiv_2504_18444.bucketProcessNoiseMatrix`,
  `Papers.arxiv_2504_18444.bucketMeasNoiseMatrix`,
  `Papers.arxiv_2504_18444.bucketOutputMatrix_eq`:
  bucketed data matrices $Y_j, U_j, W_j, V_j$ and the bucket identity
  $Y_j = G U_j + F W_j + V_j$.
- `Papers.arxiv_2504_18444.rightPseudoInverse`,
  `Papers.arxiv_2504_18444.bucketOLSEstimator`,
  `Papers.arxiv_2504_18444.frobenius_norm_sq_bucket_residual_eq_sum`,
  `Papers.arxiv_2504_18444.frobenius_norm_sq_bucket_residual_le`,
  `Papers.arxiv_2504_18444.bucketOLSEstimator_sub_markovParameters`,
  `Papers.arxiv_2504_18444.spectralNorm_bucketOLSEstimator_sub_le`:
  the right pseudo-inverse $U_j^\dagger = U_j^\top (U_j U_j^\top)^{-1}$, bucket OLS estimator
  $\hat{G}_j = Y_j U_j^\dagger$, its Frobenius least-squares optimality, exact error representation
  $\hat{G}_j - G = (F W_j + V_j) U_j^\top (U_j U_j^\top)^{-1}$, and spectral-norm error bound.
- `Papers.arxiv_2504_18444.boostedMarkovEstimator`,
  `Papers.arxiv_2504_18444.boostedMarkovEstimator_mem_empiricalFrechetMedianSet`,
  `Papers.arxiv_2504_18444.sum_frobenius_norm_boostedMarkovEstimator_le`:
  Step 3 Frobenius geometric-median estimator $\hat{G} = \mathrm{Med}(\hat{G}_1, \ldots, \hat{G}_K)$
  and its global sum-of-Frobenius-distances optimality.

## Source correspondence

- `arXiv_V1.tex` (`arXiv:2504.18444v1`):
  - `\label{eqn:sys_model}` (L146–151, L185) and Assumption 2 (L192):
    `ltiState`, `ltiOutput`, `ltiState_zero`, `ltiState_succ`, `ltiState_eq_sum`,
    `ltiOutput_eq_sum`.
  - `\label{eqn:markov_parameters}` (L158–161) and L263:
    `markovParameters`, `noiseTransferMatrix`.
  - Section 3.1 (L249–276), `\label{eqn:U_j_def}`:
    `rolloutOutputMatrix`, `rolloutToeplitzMatrix`, `rolloutStackVec`,
    `rolloutOutputMatrix_eq`, `bucketOutputMatrix`, `bucketInputMatrix`,
    `bucketProcessNoiseMatrix`, `bucketMeasNoiseMatrix`, `bucketOutputMatrix_eq`,
    `rightPseudoInverse`, `bucketOLSEstimator`,
    `frobenius_norm_sq_bucket_residual_eq_sum`, `frobenius_norm_sq_bucket_residual_le`.
  - `\label{eqn:geo_median}` (L238–239):
    `boostedMarkovEstimator`, `boostedMarkovEstimator_mem_empiricalFrechetMedianSet`,
    `sum_frobenius_norm_boostedMarkovEstimator_le`.
  - `\label{eqn:g_error_sub_mul}` (L301–304):
    `bucketOLSEstimator_sub_markovParameters`, `spectralNorm_bucketOLSEstimator_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped Matrix BigOperators RealInnerProductSpace

namespace Papers.arxiv_2504_18444

/-! ### 1. LTI System Dynamics and Closed-Form Convolution (`eqn:sys_model`, Assumption 2) -/

section LTIDynamics

variable {n m p : ℕ}

/-- State trajectory $x_t \in \mathbb{R}^n$ of the discrete-time LTI system
$x_{t+1} = A x_t + B u_t + w_t$ starting from the zero initial state $x_0 = 0$
(Assumption 2 and `\label{eqn:sys_model}`). -/
def ltiState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => A *ᵥ ltiState A B u w t + B *ᵥ u t + w t

/-- Zero initial state $x_0 = 0$ (Assumption 2). -/
@[simp]
theorem ltiState_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) :
    ltiState A B u w 0 = 0 := by rfl

/-- One-step state transition $x_{t+1} = A x_t + B u_t + w_t$. -/
@[simp]
theorem ltiState_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    ltiState A B u w (t + 1) = A *ᵥ ltiState A B u w t + B *ᵥ u t + w t := by rfl

/-- Output trajectory $y_t = C x_t + D u_t + v_t \in \mathbb{R}^p$ of the discrete-time LTI
system. -/
def ltiOutput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) (t : ℕ) : Fin p → ℝ :=
  C *ᵥ ltiState A B u w t + D *ᵥ u t + v t

/-- Unfolding lemma for `ltiOutput`. -/
theorem ltiOutput_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) (t : ℕ) :
    ltiOutput A B C D u w v t = C *ᵥ ltiState A B u w t + D *ᵥ u t + v t := by rfl

/-- Pointwise evaluation of `ltiOutput`. -/
@[simp]
theorem ltiOutput_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) (t : ℕ) (r : Fin p) :
    ltiOutput A B C D u w v t r =
      (C *ᵥ ltiState A B u w t) r + (D *ᵥ u t) r + v t r := by rfl

/-- Closed-form convolution formula for the state trajectory from $x_0 = 0$ (Section 3.1, L249):
$x_t = \sum_{k=0}^{t-1} A^k (B u_{t-1-k} + w_{t-1-k})$. -/
theorem ltiState_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    ltiState A B u w t =
      ∑ k ∈ Finset.range t, (A ^ k) *ᵥ (B *ᵥ u (t - 1 - k) + w (t - 1 - k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ltiState_succ, ih, Finset.sum_range_succ', pow_zero, Matrix.one_mulVec,
      Nat.add_sub_cancel, Nat.sub_zero]
    have hmul :
        A *ᵥ ∑ k ∈ Finset.range t, (A ^ k) *ᵥ (B *ᵥ u (t - 1 - k) + w (t - 1 - k)) =
          ∑ k ∈ Finset.range t, (A ^ (1 + k)) *ᵥ (B *ᵥ u (t - (1 + k)) + w (t - (1 + k))) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : t - 1 - k = t - (1 + k) := by omega
      rw [Matrix.mulVec_mulVec, ← pow_succ', Nat.add_comm k 1, hsub]
    rw [hmul]
    abel_nf

/-- Closed-form convolution formula for the output trajectory from $x_0 = 0$ (Section 3.1, L250):
$y_t = \sum_{k=0}^{t-1} C A^k (B u_{t-1-k} + w_{t-1-k}) + D u_t + v_t$. -/
theorem ltiOutput_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ) (t : ℕ) :
    ltiOutput A B C D u w v t =
      (∑ k ∈ Finset.range t, (C * A ^ k) *ᵥ (B *ᵥ u (t - 1 - k) + w (t - 1 - k))) +
        D *ᵥ u t + v t := by
  rw [ltiOutput_def, ltiState_eq_sum, Matrix.mulVec_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_mulVec]

end LTIDynamics

/-! ### 2. Markov Parameters $G$, Noise Transfer Matrix $F$, and Single-Rollout Data Matrices -/

section RolloutMatrices

variable {n m p T : ℕ}

/-- The matrix $G = \begin{bmatrix} D & CB & CAB & \ldots & CA^{T-2}B \end{bmatrix} \in
\mathbb{R}^{p \times mT}$ of the first $T$ Markov parameters of the LTI system
(`\label{eqn:markov_parameters}`, L158–161), indexed by block column `(k, a) : Fin T × Fin m`. -/
def markovParameters (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℕ) :
    Matrix (Fin p) (Fin T × Fin m) ℝ :=
  Matrix.of fun r (ka : Fin T × Fin m) ↦
    if ka.1.1 = 0 then D r ka.2 else (C * A ^ (ka.1.1 - 1) * B) r ka.2

/-- Unfolding lemma for `markovParameters`. -/
theorem markovParameters_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℕ) :
    markovParameters A B C D T =
      Matrix.of fun r (ka : Fin T × Fin m) ↦
        if ka.1.1 = 0 then D r ka.2 else (C * A ^ (ka.1.1 - 1) * B) r ka.2 := by rfl

/-- Entrywise evaluation of `markovParameters`. -/
@[simp]
theorem markovParameters_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (r : Fin p) (ka : Fin T × Fin m) :
    markovParameters A B C D T r ka =
      if ka.1.1 = 0 then D r ka.2 else (C * A ^ (ka.1.1 - 1) * B) r ka.2 := by rfl

/-- The process-noise transfer matrix
$F = \begin{bmatrix} 0 & C & CA & \ldots & CA^{T-2} \end{bmatrix} \in \mathbb{R}^{p \times nT}$
(Section 3.1, L263), indexed by block column `(k, a) : Fin T × Fin n`. -/
def noiseTransferMatrix (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    Matrix (Fin p) (Fin T × Fin n) ℝ :=
  Matrix.of fun r (ka : Fin T × Fin n) ↦
    if ka.1.1 = 0 then 0 else (C * A ^ (ka.1.1 - 1)) r ka.2

/-- Unfolding lemma for `noiseTransferMatrix`. -/
theorem noiseTransferMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℕ) :
    noiseTransferMatrix A C T =
      Matrix.of fun r (ka : Fin T × Fin n) ↦
        if ka.1.1 = 0 then 0 else (C * A ^ (ka.1.1 - 1)) r ka.2 := by rfl

/-- Entrywise evaluation of `noiseTransferMatrix`. -/
@[simp]
theorem noiseTransferMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (r : Fin p) (ka : Fin T × Fin n) :
    noiseTransferMatrix A C T r ka =
      if ka.1.1 = 0 then 0 else (C * A ^ (ka.1.1 - 1)) r ka.2 := by rfl

/-- Single-rollout horizontal vector-sequence matrix
$\begin{bmatrix} z_0 & z_1 & \ldots & z_{T-1} \end{bmatrix} \in \mathbb{R}^{p \times T}$
used for $y^{(i)}$ and $v^{(i)}$ (Section 3.1, L252, L263). -/
def rolloutSeqMatrix (z : Fin T → Fin p → ℝ) : Matrix (Fin p) (Fin T) ℝ :=
  Matrix.of fun r t ↦ z t r

/-- Unfolding lemma for `rolloutSeqMatrix`. -/
theorem rolloutSeqMatrix_def (z : Fin T → Fin p → ℝ) :
    rolloutSeqMatrix z = Matrix.of fun r t ↦ z t r := by rfl

/-- Entrywise evaluation of `rolloutSeqMatrix`. -/
@[simp]
theorem rolloutSeqMatrix_apply (z : Fin T → Fin p → ℝ) (r : Fin p) (t : Fin T) :
    rolloutSeqMatrix z r t = z t r := by rfl

/-- Single-rollout output matrix
$y^{(i)} = \begin{bmatrix} y_0^{(i)} & y_1^{(i)} & \ldots & y_{T-1}^{(i)} \end{bmatrix}
\in \mathbb{R}^{p \times T}$ (Section 3.1, L252) generated by inputs `u`, process noise `w`, and
measurement noise `v` over horizon `T`. -/
def rolloutOutputMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin T → Fin m → ℝ) (w : Fin T → Fin n → ℝ) (v : Fin T → Fin p → ℝ) :
    Matrix (Fin p) (Fin T) ℝ :=
  Matrix.of fun r (t : Fin T) ↦
    ltiOutput A B C D
      (fun s ↦ if hs : s < T then u ⟨s, hs⟩ else 0)
      (fun s ↦ if hs : s < T then w ⟨s, hs⟩ else 0)
      (fun s ↦ if hs : s < T then v ⟨s, hs⟩ else 0)
      t.1 r

/-- Unfolding lemma for `rolloutOutputMatrix`. -/
theorem rolloutOutputMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin T → Fin m → ℝ) (w : Fin T → Fin n → ℝ) (v : Fin T → Fin p → ℝ) :
    rolloutOutputMatrix A B C D u w v =
      Matrix.of fun r (t : Fin T) ↦
        ltiOutput A B C D
          (fun s ↦ if hs : s < T then u ⟨s, hs⟩ else 0)
          (fun s ↦ if hs : s < T then w ⟨s, hs⟩ else 0)
          (fun s ↦ if hs : s < T then v ⟨s, hs⟩ else 0)
          t.1 r := by rfl

/-- Entrywise evaluation of `rolloutOutputMatrix`. -/
@[simp]
theorem rolloutOutputMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin T → Fin m → ℝ) (w : Fin T → Fin n → ℝ) (v : Fin T → Fin p → ℝ)
    (r : Fin p) (t : Fin T) :
    rolloutOutputMatrix A B C D u w v r t =
      ltiOutput A B C D
        (fun s ↦ if hs : s < T then u ⟨s, hs⟩ else 0)
        (fun s ↦ if hs : s < T then w ⟨s, hs⟩ else 0)
        (fun s ↦ if hs : s < T then v ⟨s, hs⟩ else 0)
        t.1 r := by rfl

/-- Upper-triangular block-Toeplitz rollout matrix $U^{(i)} \in \mathbb{R}^{mT \times T}$ (and
similarly $W^{(i)} \in \mathbb{R}^{nT \times T}$) from Section 3.1 (L253–263): block `(k, t)` is
$u_{t - k}^{(i)}$ for $k \le t$ and $0$ for $k > t$. -/
def rolloutToeplitzMatrix {d : ℕ} (u : Fin T → Fin d → ℝ) :
    Matrix (Fin T × Fin d) (Fin T) ℝ :=
  Matrix.of fun (ka : Fin T × Fin d) (t : Fin T) ↦
    if h : ka.1.1 ≤ t.1 then u ⟨t.1 - ka.1.1, by omega⟩ ka.2 else 0

/-- Unfolding lemma for `rolloutToeplitzMatrix`. -/
theorem rolloutToeplitzMatrix_def {d : ℕ} (u : Fin T → Fin d → ℝ) :
    rolloutToeplitzMatrix u =
      Matrix.of fun (ka : Fin T × Fin d) (t : Fin T) ↦
        if h : ka.1.1 ≤ t.1 then u ⟨t.1 - ka.1.1, by omega⟩ ka.2 else 0 := by rfl

/-- Entrywise evaluation of `rolloutToeplitzMatrix`. -/
@[simp]
theorem rolloutToeplitzMatrix_apply {d : ℕ} (u : Fin T → Fin d → ℝ)
    (ka : Fin T × Fin d) (t : Fin T) :
    rolloutToeplitzMatrix u ka t =
      if h : ka.1.1 ≤ t.1 then u ⟨t.1 - ka.1.1, by omega⟩ ka.2 else 0 := by rfl

/-- Stacked excitation column vector
$\hat{u}_t^{(i)} = \begin{bmatrix} (u_t^{(i)})^\top & \ldots & (u_0^{(i)})^\top & 0 & \ldots & 0
\end{bmatrix}^\top \in \mathbb{R}^{mT}$ at time step $t$ (Appendix B.1, L416–418), equal to the
$t$-th column of $U^{(i)}$. -/
def rolloutStackVec {d : ℕ} (u : Fin T → Fin d → ℝ) (t : Fin T) : Fin T × Fin d → ℝ :=
  fun ka ↦ rolloutToeplitzMatrix u ka t

/-- Unfolding lemma for `rolloutStackVec`. -/
theorem rolloutStackVec_def {d : ℕ} (u : Fin T → Fin d → ℝ) (t : Fin T) :
    rolloutStackVec u t = fun ka ↦ rolloutToeplitzMatrix u ka t := by rfl

/-- Pointwise evaluation of `rolloutStackVec`. -/
@[simp]
theorem rolloutStackVec_apply {d : ℕ} (u : Fin T → Fin d → ℝ) (t : Fin T) (ka : Fin T × Fin d) :
    rolloutStackVec u t ka =
      if h : ka.1.1 ≤ t.1 then u ⟨t.1 - ka.1.1, by omega⟩ ka.2 else 0 := by rfl

private lemma sum_fin_toeplitz_eq_range {d : ℕ} (H : ℕ → Matrix (Fin p) (Fin d) ℝ)
    (u : Fin T → Fin d → ℝ) (r : Fin p) (t : Fin T) :
    ∑ ka : Fin T × Fin d, H ka.1.1 r ka.2 * rolloutToeplitzMatrix u ka t =
      (H 0 *ᵥ u t) r +
        ∑ k ∈ Finset.range t.1,
          (H (k + 1) *ᵥ (if hs : t.1 - 1 - k < T then u ⟨t.1 - 1 - k, hs⟩ else 0)) r := by
  let g : ℕ → ℝ := fun k ↦
    ∑ a : Fin d, H k r a * (if h : k ≤ t.1 then u ⟨t.1 - k, by omega⟩ a else 0)
  have hprod :
      ∑ ka : Fin T × Fin d, H ka.1.1 r ka.2 * rolloutToeplitzMatrix u ka t =
        ∑ k : Fin T, g k.1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hprod, Fin.sum_univ_eq_sum_range g]
  have hsub :
      ∑ k ∈ Finset.range T, g k = ∑ k ∈ Finset.range (t.1 + 1), g k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hkT hkt ↦ ?_
    rw [Finset.mem_range] at hkt
    have hgt : ¬ k ≤ t.1 := by omega
    dsimp only [g]
    simp [hgt]
  have hg0 : g 0 = (H 0 *ᵥ u t) r := by
    dsimp only [g, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp
  rw [hsub, Finset.sum_range_succ', add_comm, hg0]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hle : k + 1 ≤ t.1 := by omega
  have hlt : t.1 - 1 - k < T := by omega
  have hsub_eq : t.1 - (k + 1) = t.1 - 1 - k := by omega
  change (∑ a : Fin d,
      H (k + 1) r a * (if h : k + 1 ≤ t.1 then u ⟨t.1 - (k + 1), by omega⟩ a else 0)) =
    ∑ a : Fin d, H (k + 1) r a * (if hs : t.1 - 1 - k < T then u ⟨t.1 - 1 - k, hs⟩ else 0) a
  simp only [hlt, ↓reduceDIte]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [hle, ↓reduceDIte]
  congr 2
  ext
  exact hsub_eq

/-- Compact single-rollout linear model representation (Section 3.1, L263):
$y^{(i)} = G U^{(i)} + F W^{(i)} + v^{(i)}$. -/
theorem rolloutOutputMatrix_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin T → Fin m → ℝ) (w : Fin T → Fin n → ℝ) (v : Fin T → Fin p → ℝ) :
    rolloutOutputMatrix A B C D u w v =
      markovParameters A B C D T * rolloutToeplitzMatrix u +
        noiseTransferMatrix A C T * rolloutToeplitzMatrix w +
        rolloutSeqMatrix v := by
  ext r t
  rw [rolloutOutputMatrix_apply, ltiOutput_eq_sum]
  simp only [Matrix.add_apply, Matrix.mul_apply, rolloutSeqMatrix_apply, Pi.add_apply,
    Finset.sum_apply]
  have hv : (if hs : t.1 < T then v ⟨t.1, hs⟩ else 0) r = v t r := by
    simp [t.2]
  rw [hv]
  congr 1
  have hu_t : (D *ᵥ (if hs : t.1 < T then u ⟨t.1, hs⟩ else 0)) r = (D *ᵥ u t) r := by
    simp [t.2]
  rw [hu_t]
  let HG : ℕ → Matrix (Fin p) (Fin m) ℝ :=
    fun k ↦ if k = 0 then D else C * A ^ (k - 1) * B
  let HF : ℕ → Matrix (Fin p) (Fin n) ℝ :=
    fun k ↦ if k = 0 then 0 else C * A ^ (k - 1)
  have hG_eq :
      ∑ ka : Fin T × Fin m, markovParameters A B C D T r ka * rolloutToeplitzMatrix u ka t =
        ∑ ka : Fin T × Fin m, HG ka.1.1 r ka.2 * rolloutToeplitzMatrix u ka t := by
    refine Finset.sum_congr rfl fun ka _ ↦ ?_
    congr 1
    dsimp only [HG]
    rw [markovParameters_apply]
    split_ifs <;> rfl
  have hF_eq :
      ∑ ka : Fin T × Fin n, noiseTransferMatrix A C T r ka * rolloutToeplitzMatrix w ka t =
        ∑ ka : Fin T × Fin n, HF ka.1.1 r ka.2 * rolloutToeplitzMatrix w ka t := by
    refine Finset.sum_congr rfl fun ka _ ↦ ?_
    congr 1
    dsimp only [HF]
    rw [noiseTransferMatrix_apply]
    split_ifs <;> rfl
  rw [hG_eq, hF_eq, sum_fin_toeplitz_eq_range HG u r t, sum_fin_toeplitz_eq_range HF w r t]
  have hHG0 : (HG 0 *ᵥ u t) r = (D *ᵥ u t) r := by simp [HG]
  have hHF0 : (HF 0 *ᵥ w t) r = 0 := by simp [HF]
  rw [hHG0, hHF0, zero_add]
  have hsum_add :
      (∑ k ∈ Finset.range t.1,
          (HG (k + 1) *ᵥ (if hs : t.1 - 1 - k < T then u ⟨t.1 - 1 - k, hs⟩ else 0)) r) +
        (∑ k ∈ Finset.range t.1,
          (HF (k + 1) *ᵥ (if hs : t.1 - 1 - k < T then w ⟨t.1 - 1 - k, hs⟩ else 0)) r) =
      ∑ k ∈ Finset.range t.1,
        ((C * A ^ k) *ᵥ
          (B *ᵥ (if hs : t.1 - 1 - k < T then u ⟨t.1 - 1 - k, hs⟩ else 0) +
            (if hs : t.1 - 1 - k < T then w ⟨t.1 - 1 - k, hs⟩ else 0))) r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [HG, HF]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec]
  linarith

end RolloutMatrices

/-! ### 3. Bucketing, Per-Bucket OLS Estimators, and Boosting via Geometric Median -/

section Algorithm

variable {n m p T M K : ℕ}

/-- Horizontal concatenation of $M$ rollout matrices in a bucket into a matrix indexed by
`(l, t) : Fin M × Fin T` (`\label{eqn:Y_j_def}`, L268–275). -/
def bucketConcatMatrix {I : Type*} (X : Fin M → Matrix I (Fin T) ℝ) :
    Matrix I (Fin M × Fin T) ℝ :=
  Matrix.of fun r (lt : Fin M × Fin T) ↦ X lt.1 r lt.2

/-- Unfolding lemma for `bucketConcatMatrix`. -/
theorem bucketConcatMatrix_def {I : Type*} (X : Fin M → Matrix I (Fin T) ℝ) :
    bucketConcatMatrix X = Matrix.of fun r (lt : Fin M × Fin T) ↦ X lt.1 r lt.2 := by rfl

/-- Entrywise evaluation of `bucketConcatMatrix`. -/
@[simp]
theorem bucketConcatMatrix_apply {I : Type*} (X : Fin M → Matrix I (Fin T) ℝ)
    (r : I) (lt : Fin M × Fin T) :
    bucketConcatMatrix X r lt = X lt.1 r lt.2 := by rfl

/-- Bucket output matrix $Y_j = \begin{bmatrix} y^{(1_j)} & \ldots & y^{(M_j)} \end{bmatrix}
\in \mathbb{R}^{p \times MT}$ (`\label{eqn:Y_j_def}`, L269–271). -/
def bucketOutputMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin M → Fin T → Fin m → ℝ) (w : Fin M → Fin T → Fin n → ℝ)
    (v : Fin M → Fin T → Fin p → ℝ) :
    Matrix (Fin p) (Fin M × Fin T) ℝ :=
  bucketConcatMatrix fun l ↦ rolloutOutputMatrix A B C D (u l) (w l) (v l)

/-- Unfolding lemma for `bucketOutputMatrix`. -/
theorem bucketOutputMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin M → Fin T → Fin m → ℝ) (w : Fin M → Fin T → Fin n → ℝ)
    (v : Fin M → Fin T → Fin p → ℝ) :
    bucketOutputMatrix A B C D u w v =
      bucketConcatMatrix fun l ↦ rolloutOutputMatrix A B C D (u l) (w l) (v l) := by rfl

/-- Entrywise evaluation of `bucketOutputMatrix`. -/
@[simp]
theorem bucketOutputMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin M → Fin T → Fin m → ℝ) (w : Fin M → Fin T → Fin n → ℝ)
    (v : Fin M → Fin T → Fin p → ℝ) (r : Fin p) (lt : Fin M × Fin T) :
    bucketOutputMatrix A B C D u w v r lt =
      rolloutOutputMatrix A B C D (u lt.1) (w lt.1) (v lt.1) r lt.2 := by rfl

/-- Bucket input matrix $U_j = \begin{bmatrix} U^{(1_j)} & \ldots & U^{(M_j)} \end{bmatrix}
\in \mathbb{R}^{mT \times MT}$ (`\label{eqn:U_j_def}`, L272–274). -/
def bucketInputMatrix (u : Fin M → Fin T → Fin m → ℝ) :
    Matrix (Fin T × Fin m) (Fin M × Fin T) ℝ :=
  bucketConcatMatrix fun l ↦ rolloutToeplitzMatrix (u l)

/-- Unfolding lemma for `bucketInputMatrix`. -/
theorem bucketInputMatrix_def (u : Fin M → Fin T → Fin m → ℝ) :
    bucketInputMatrix u = bucketConcatMatrix fun l ↦ rolloutToeplitzMatrix (u l) := by rfl

/-- Entrywise evaluation of `bucketInputMatrix`. -/
@[simp]
theorem bucketInputMatrix_apply (u : Fin M → Fin T → Fin m → ℝ)
    (ka : Fin T × Fin m) (lt : Fin M × Fin T) :
    bucketInputMatrix u ka lt = rolloutToeplitzMatrix (u lt.1) ka lt.2 := by rfl

/-- Bucket process-noise Toeplitz matrix
$W_j = \begin{bmatrix} W^{(1_j)} & \ldots & W^{(M_j)} \end{bmatrix}
\in \mathbb{R}^{nT \times MT}$ (Section 4, L301). -/
def bucketProcessNoiseMatrix (w : Fin M → Fin T → Fin n → ℝ) :
    Matrix (Fin T × Fin n) (Fin M × Fin T) ℝ :=
  bucketConcatMatrix fun l ↦ rolloutToeplitzMatrix (w l)

/-- Unfolding lemma for `bucketProcessNoiseMatrix`. -/
theorem bucketProcessNoiseMatrix_def (w : Fin M → Fin T → Fin n → ℝ) :
    bucketProcessNoiseMatrix w = bucketConcatMatrix fun l ↦ rolloutToeplitzMatrix (w l) := by rfl

/-- Entrywise evaluation of `bucketProcessNoiseMatrix`. -/
@[simp]
theorem bucketProcessNoiseMatrix_apply (w : Fin M → Fin T → Fin n → ℝ)
    (ka : Fin T × Fin n) (lt : Fin M × Fin T) :
    bucketProcessNoiseMatrix w ka lt = rolloutToeplitzMatrix (w lt.1) ka lt.2 := by rfl

/-- Bucket measurement-noise matrix
$V_j = \begin{bmatrix} v^{(1_j)} & \ldots & v^{(M_j)} \end{bmatrix}
\in \mathbb{R}^{p \times MT}$ (Section 4, L301). -/
def bucketMeasNoiseMatrix (v : Fin M → Fin T → Fin p → ℝ) :
    Matrix (Fin p) (Fin M × Fin T) ℝ :=
  bucketConcatMatrix fun l ↦ rolloutSeqMatrix (v l)

/-- Unfolding lemma for `bucketMeasNoiseMatrix`. -/
theorem bucketMeasNoiseMatrix_def (v : Fin M → Fin T → Fin p → ℝ) :
    bucketMeasNoiseMatrix v = bucketConcatMatrix fun l ↦ rolloutSeqMatrix (v l) := by rfl

/-- Entrywise evaluation of `bucketMeasNoiseMatrix`. -/
@[simp]
theorem bucketMeasNoiseMatrix_apply (v : Fin M → Fin T → Fin p → ℝ)
    (r : Fin p) (lt : Fin M × Fin T) :
    bucketMeasNoiseMatrix v r lt = v lt.1 lt.2 r := by rfl

/-- Bucket linear model equation $Y_j = G U_j + F W_j + V_j$ (Section 3.1, L263–276, L301). -/
theorem bucketOutputMatrix_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin M → Fin T → Fin m → ℝ) (w : Fin M → Fin T → Fin n → ℝ)
    (v : Fin M → Fin T → Fin p → ℝ) :
    bucketOutputMatrix A B C D u w v =
      markovParameters A B C D T * bucketInputMatrix u +
        noiseTransferMatrix A C T * bucketProcessNoiseMatrix w +
        bucketMeasNoiseMatrix v := by
  ext r lt
  rw [bucketOutputMatrix_apply, rolloutOutputMatrix_eq]
  simp [Matrix.mul_apply]

/-- Right pseudo-inverse $U^\dagger = U^\top (U U^\top)^{-1}$ of a wide matrix $U$
(Section 3.1, L276). -/
def rightPseudoInverse {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (U : Matrix I J ℝ) : Matrix J I ℝ :=
  Uᵀ * (U * Uᵀ)⁻¹

/-- Unfolding lemma for `rightPseudoInverse`. -/
theorem rightPseudoInverse_def {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (U : Matrix I J ℝ) :
    rightPseudoInverse U = Uᵀ * (U * Uᵀ)⁻¹ := by rfl

/-- When $U U^\top$ is invertible (`IsUnit (U * Uᵀ)`), $U U^\dagger = I$. -/
theorem mul_rightPseudoInverse {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {U : Matrix I J ℝ} (hU : IsUnit (U * Uᵀ)) :
    U * rightPseudoInverse U = 1 := by
  have hdet : IsUnit (U * Uᵀ).det := (Matrix.isUnit_iff_isUnit_det (U * Uᵀ)).mp hU
  rw [rightPseudoInverse_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (U * Uᵀ) hdet]

/-- When $U U^\top$ is invertible (`IsUnit (U * Uᵀ)`), $U^\dagger (U U^\top) = U^\top$. -/
theorem rightPseudoInverse_mul_mul_transpose {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {U : Matrix I J ℝ} (hU : IsUnit (U * Uᵀ)) :
    rightPseudoInverse U * (U * Uᵀ) = Uᵀ := by
  have hdet : IsUnit (U * Uᵀ).det := (Matrix.isUnit_iff_isUnit_det (U * Uᵀ)).mp hU
  rw [rightPseudoInverse_def, Matrix.mul_assoc Uᵀ,
    Matrix.nonsing_inv_mul (U * Uᵀ) hdet, Matrix.mul_one]

/-- Step 2 per-bucket ordinary least-squares (OLS) estimator
$\hat{G}_j = Y_j U_j^\dagger = Y_j U_j^\top (U_j U_j^\top)^{-1} \in \mathbb{R}^{p \times mT}$
(Section 3.1, L276). -/
def bucketOLSEstimator (Y : Matrix (Fin p) (Fin M × Fin T) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin M × Fin T) ℝ) :
    Matrix (Fin p) (Fin T × Fin m) ℝ :=
  Y * rightPseudoInverse U

/-- Unfolding lemma for `bucketOLSEstimator`. -/
theorem bucketOLSEstimator_def (Y : Matrix (Fin p) (Fin M × Fin T) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin M × Fin T) ℝ) :
    bucketOLSEstimator Y U = Y * rightPseudoInverse U := by rfl

/-- Exact OLS estimation error representation for bucket $j$ (Section 4, L301):
when $U_j U_j^\top$ is invertible,
$\hat{G}_j - G = (F W_j + V_j) U_j^\top (U_j U_j^\top)^{-1}$. -/
theorem bucketOLSEstimator_sub_markovParameters
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin M → Fin T → Fin m → ℝ) (w : Fin M → Fin T → Fin n → ℝ)
    (v : Fin M → Fin T → Fin p → ℝ)
    (hU : IsUnit (bucketInputMatrix u * (bucketInputMatrix u)ᵀ)) :
    bucketOLSEstimator (bucketOutputMatrix A B C D u w v) (bucketInputMatrix u) -
        markovParameters A B C D T =
      (noiseTransferMatrix A C T * bucketProcessNoiseMatrix w + bucketMeasNoiseMatrix v) *
        (bucketInputMatrix u)ᵀ * (bucketInputMatrix u * (bucketInputMatrix u)ᵀ)⁻¹ := by
  rw [bucketOLSEstimator_def, bucketOutputMatrix_eq,
    show markovParameters A B C D T * bucketInputMatrix u +
        noiseTransferMatrix A C T * bucketProcessNoiseMatrix w +
        bucketMeasNoiseMatrix v =
      markovParameters A B C D T * bucketInputMatrix u +
        (noiseTransferMatrix A C T * bucketProcessNoiseMatrix w + bucketMeasNoiseMatrix v) from
      add_assoc _ _ _,
    Matrix.add_mul, Matrix.mul_assoc (markovParameters A B C D T),
    mul_rightPseudoInverse hU, Matrix.mul_one, add_sub_cancel_left,
    rightPseudoInverse_def, ← Matrix.mul_assoc]

private lemma spectralNorm_error_decomp_le {I J K L : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype L]
    (F : Matrix I J ℝ) (W : Matrix J L ℝ) (V : Matrix I L ℝ) (U : Matrix K L ℝ) :
    spectralNorm ((F * W + V) * Uᵀ * (U * Uᵀ)⁻¹) ≤
      spectralNorm (U * Uᵀ)⁻¹ *
        (spectralNorm F * spectralNorm (W * Uᵀ) + spectralNorm (V * Uᵀ)) := by
  have h1 :
      spectralNorm ((F * W + V) * Uᵀ * (U * Uᵀ)⁻¹) ≤
        spectralNorm ((F * W + V) * Uᵀ) * spectralNorm (U * Uᵀ)⁻¹ :=
    spectralNorm_mul_le ((F * W + V) * Uᵀ) (U * Uᵀ)⁻¹
  have h2 : (F * W + V) * Uᵀ = F * (W * Uᵀ) + V * Uᵀ := by
    rw [Matrix.add_mul, Matrix.mul_assoc]
  have h3 :
      spectralNorm (F * (W * Uᵀ) + V * Uᵀ) ≤
        spectralNorm F * spectralNorm (W * Uᵀ) + spectralNorm (V * Uᵀ) := by
    linarith [spectralNorm_add_le (F * (W * Uᵀ)) (V * Uᵀ), spectralNorm_mul_le F (W * Uᵀ)]
  have h4 :
      spectralNorm ((F * W + V) * Uᵀ) * spectralNorm (U * Uᵀ)⁻¹ ≤
        (spectralNorm F * spectralNorm (W * Uᵀ) + spectralNorm (V * Uᵀ)) *
          spectralNorm (U * Uᵀ)⁻¹ := by
    rw [h2]
    exact mul_le_mul_of_nonneg_right h3 (spectralNorm_nonneg (U * Uᵀ)⁻¹)
  linarith [h1.trans h4]

/-- Submultiplicativity spectral-norm bound on the per-bucket OLS estimation error
(`\label{eqn:g_error_sub_mul}`, L302–304):
$\|\hat{G}_j - G\|_2 \le
\|(U_j U_j^\top)^{-1}\|_2 (\|F\|_2 \|W_j U_j^\top\|_2 + \|V_j U_j^\top\|_2)$. -/
theorem spectralNorm_bucketOLSEstimator_sub_le
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin M → Fin T → Fin m → ℝ) (w : Fin M → Fin T → Fin n → ℝ)
    (v : Fin M → Fin T → Fin p → ℝ)
    (hU : IsUnit (bucketInputMatrix u * (bucketInputMatrix u)ᵀ)) :
    spectralNorm
        (bucketOLSEstimator (bucketOutputMatrix A B C D u w v) (bucketInputMatrix u) -
          markovParameters A B C D T) ≤
      spectralNorm (bucketInputMatrix u * (bucketInputMatrix u)ᵀ)⁻¹ *
        (spectralNorm (noiseTransferMatrix A C T) *
            spectralNorm (bucketProcessNoiseMatrix w * (bucketInputMatrix u)ᵀ) +
          spectralNorm (bucketMeasNoiseMatrix v * (bucketInputMatrix u)ᵀ)) := by
  rw [bucketOLSEstimator_sub_markovParameters A B C D u w v hU]
  exact spectralNorm_error_decomp_le
    (noiseTransferMatrix A C T) (bucketProcessNoiseMatrix w)
    (bucketMeasNoiseMatrix v) (bucketInputMatrix u)

open scoped Matrix.Norms.Frobenius

/-- Equivalence of the bucketed Frobenius least-squares objective with the sum of per-rollout
Frobenius squared residuals (Section 3.1, L265 and L276):
$\|Y_j - \theta U_j\|_F^2 = \sum_{l \in \mathrm{Fin}\, M} \|y^{(l_j)} - \theta U^{(l_j)}\|_F^2$. -/
theorem frobenius_norm_sq_bucket_residual_eq_sum
    (y : Fin M → Matrix (Fin p) (Fin T) ℝ)
    (U : Fin M → Matrix (Fin T × Fin m) (Fin T) ℝ)
    (θ : Matrix (Fin p) (Fin T × Fin m) ℝ) :
    ‖bucketConcatMatrix y - θ * bucketConcatMatrix U‖ ^ 2 =
      ∑ l : Fin M, ‖y l - θ * U l‖ ^ 2 := by
  have hLHS :
      ‖bucketConcatMatrix y - θ * bucketConcatMatrix U‖ ^ 2 =
        ∑ r : Fin p, ∑ lt : Fin M × Fin T,
          ((bucketConcatMatrix y - θ * bucketConcatMatrix U) r lt) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul]
    simp [sq]
  have hRHS : ∀ l : Fin M,
      ‖y l - θ * U l‖ ^ 2 = ∑ r : Fin p, ∑ t : Fin T, ((y l - θ * U l) r t) ^ 2 := by
    intro l
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul]
    simp [sq]
  have hcomm :
      (∑ l : Fin M, ∑ r : Fin p, ∑ t : Fin T, ((y l - θ * U l) r t) ^ 2) =
        ∑ r : Fin p, ∑ l : Fin M, ∑ t : Fin T, ((y l - θ * U l) r t) ^ 2 :=
    Finset.sum_comm
  rw [hLHS, show (∑ l : Fin M, ‖y l - θ * U l‖ ^ 2) =
      ∑ l : Fin M, ∑ r : Fin p, ∑ t : Fin T, ((y l - θ * U l) r t) ^ 2 from
    Finset.sum_congr rfl fun l _ ↦ hRHS l, hcomm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [Matrix.mul_apply]

/-- Frobenius least-squares optimality of $\hat{G}_j = Y_j U_j^\dagger$ (Section 3.1, L265–276):
when $U_j U_j^\top$ is invertible, $\hat{G}_j$ minimizes $\theta \mapsto \|Y_j - \theta U_j\|_F^2$
over all $\theta \in \mathbb{R}^{p \times mT}$, with exact Pythagorean decomposition
$\|Y_j - \theta U_j\|_F^2 = \|Y_j - \hat{G}_j U_j\|_F^2 + \|(\hat{G}_j - \theta) U_j\|_F^2$. -/
theorem frobenius_norm_sq_bucket_residual_le
    (Y : Matrix (Fin p) (Fin M × Fin T) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin M × Fin T) ℝ)
    (hU : IsUnit (U * Uᵀ))
    (θ : Matrix (Fin p) (Fin T × Fin m) ℝ) :
    ‖Y - bucketOLSEstimator Y U * U‖ ^ 2 ≤ ‖Y - θ * U‖ ^ 2 := by
  let R : Matrix (Fin p) (Fin M × Fin T) ℝ := Y - bucketOLSEstimator Y U * U
  let Δ : Matrix (Fin p) (Fin M × Fin T) ℝ := (bucketOLSEstimator Y U - θ) * U
  have hsplit : Y - θ * U = R + Δ := by
    dsimp only [R, Δ]
    rw [Matrix.sub_mul, sub_add_sub_cancel]
  have hRU : R * Uᵀ = 0 := by
    dsimp only [R]
    rw [Matrix.sub_mul, bucketOLSEstimator_def, Matrix.mul_assoc Y, Matrix.mul_assoc Y,
      Matrix.mul_assoc (rightPseudoInverse U), rightPseudoInverse_mul_mul_transpose hU, sub_self]
  have horth : ⟪R, Δ⟫ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul]
    change (Rᵀ * Δ).trace = 0
    rw [Matrix.trace_mul_comm]
    have hΔR : Δ * Rᵀ = (bucketOLSEstimator Y U - θ) * (R * Uᵀ)ᵀ := by
      dsimp only [Δ]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hΔR, hRU, Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖Δ‖]

/-- Step 3 boosted Markov parameters estimator
$\hat{G} = \mathrm{Med}(\hat{G}_1, \ldots, \hat{G}_K) =
\arg\min_{\theta \in \mathbb{R}^{p \times mT}} \sum_{j \in [K]} \|\theta - \hat{G}_j\|_F$
computed as the empirical geometric median with respect to the Frobenius norm
(`\label{eqn:geo_median}`, L237–239). -/
def boostedMarkovEstimator [NeZero K]
    (G_hat : Fin K → Matrix (Fin p) (Fin T × Fin m) ℝ) :
    Matrix (Fin p) (Fin T × Fin m) ℝ :=
  empiricalGeometricMedian G_hat

/-- Unfolding lemma for `boostedMarkovEstimator`. -/
theorem boostedMarkovEstimator_def [NeZero K]
    (G_hat : Fin K → Matrix (Fin p) (Fin T × Fin m) ℝ) :
    boostedMarkovEstimator G_hat = empiricalGeometricMedian G_hat := by rfl

/-- `boostedMarkovEstimator G_hat` belongs to `empiricalFrechetMedianSet G_hat` with respect to
the Frobenius norm (`\label{eqn:geo_median}`, L238). -/
theorem boostedMarkovEstimator_mem_empiricalFrechetMedianSet [NeZero K]
    (G_hat : Fin K → Matrix (Fin p) (Fin T × Fin m) ℝ) :
    boostedMarkovEstimator G_hat ∈ empiricalFrechetMedianSet G_hat :=
  empiricalGeometricMedian_mem_empiricalFrechetMedianSet G_hat

/-- Global sum-of-Frobenius-norms optimality of `boostedMarkovEstimator`
(`\label{eqn:geo_median}`, L238):
$\sum_{j \in \mathrm{Fin}\, K} \|\hat{G} - \hat{G}_j\|_F \le
\sum_{j \in \mathrm{Fin}\, K} \|\theta - \hat{G}_j\|_F$. -/
theorem sum_frobenius_norm_boostedMarkovEstimator_le [NeZero K]
    (G_hat : Fin K → Matrix (Fin p) (Fin T × Fin m) ℝ)
    (θ : Matrix (Fin p) (Fin T × Fin m) ℝ) :
    ∑ j : Fin K, ‖boostedMarkovEstimator G_hat - G_hat j‖ ≤
      ∑ j : Fin K, ‖θ - G_hat j‖ := by
  rw [boostedMarkovEstimator_def]
  simpa [dist_eq_norm] using sum_dist_empiricalGeometricMedian_le G_hat θ

end Algorithm

end Papers.arxiv_2504_18444
