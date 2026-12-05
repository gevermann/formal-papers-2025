module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Esmzad, Farnaz Adib Yaghmaie,
   Hamidreza Modares, "Natural Gradient Descent for Control", arXiv:2503.06070 (v1),
   https://arxiv.org/abs/2503.06070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2503_06070.GaussianFisher

/-!
# Natural Gradient Descent Controller Design Using Stationary Covariance

This module formalizes Section 4.2 (Controller Design Using Stationary Covariance, Theorem 1
`\label{th:theorem1}`, Eqs. (17a)–(17d), and Eqs. (18)–(24)) of *Natural Gradient Descent for
Control* (`arXiv:2503.06070v1`):

1. **LMI synthesis system** (`\label{eq:theorem1}`, Eqs. (17a)–(17d)):
   - Linear parameterization constraint $A Y + B F = Y - 2 \alpha \Sigma$,
   - Block stability LMI $\begin{bmatrix} \lambda Y & (Y - 2\alpha \Sigma)^\top \\
     Y - 2\alpha \Sigma & Y \end{bmatrix} \succeq 0$ (`\label{eq:lmi_stability}`,
     `stabilityLMIBlock`),
   - Block covariance LMI $\begin{bmatrix} \Sigma - W & Y - 2\alpha \Sigma \\
     (Y - 2\alpha \Sigma)^\top & M \end{bmatrix} \succeq 0$ (`\label{eq:lmi_cov}`,
     `covarianceLMIBlock`),
   - Block coupling LMI $\begin{bmatrix} M & Y \\ Y^\top & \Sigma \end{bmatrix} \succeq 0$
     (`\label{eq:lmi_M}`, `couplingLMIBlock`),
   packaged in `IsNaturalGdLmiSolution`.
2. **Closed-loop parameterization, Schur complement equivalences, and $\lambda$-contractivity**
   (Eqs. (18)–(24), lines 292–343):
   - Equivalence of $A Y + B F = Y - 2 \alpha \Sigma$ with $A + B K = I - 2 \alpha \Sigma P$ for
     $K = F Y^{-1}$ and $P = Y^{-1}$, and identity between the closed-loop mean update and the
     state-space natural gradient descent update \eqref{eq:ngd_ss},
   - Schur complement equivalence between `stabilityLMIBlock`, Eq. (20)
     $(Y - 2\alpha \Sigma)^\top P (Y - 2\alpha \Sigma) \preceq \lambda Y$, and
     `IsLambdaContractive` ($(A + B K)^\top P (A + B K) \preceq \lambda P$),
   - Quadratic Lyapunov geometric decay $(A_{\mathrm{cl}}^k x)^\top P (A_{\mathrm{cl}}^k x) \le
     \lambda^k (x^\top P x)$ and Schur stability `(A + B * K).IsSchurStable` for $0 < \lambda < 1$,
   - Schur complement equivalences for `couplingLMIBlock` ($M \succeq Y \Sigma^{-1} Y$ and
     $M^{-1} \preceq P \Sigma P$, Eq. (23) `\label{eq:M_lmi}`) and `covarianceLMIBlock`
     ($\Sigma - W \succeq (Y - 2\alpha \Sigma) M^{-1} (Y - 2\alpha \Sigma)^\top$, Eq. (24)
     `\label{eq:closed_cov3}`), together with the stationary covariance factorization
     (Eqs. (21)–(22) `\label{eq:closed_cov}`).
3. **Theorem 1** (`theorem1_natural_gd_control`): full synthesis theorem
   establishing the natural gradient descent closed-loop representation, $\lambda$-contractivity,
   and asymptotic (Schur) stability of $A + B K$ with $K = F Y^{-1}$.

## Main declarations

- `Papers.arxiv_2503_06070.stabilityLMIBlock`,
  `Papers.arxiv_2503_06070.covarianceLMIBlock`,
  `Papers.arxiv_2503_06070.couplingLMIBlock`,
  `Papers.arxiv_2503_06070.IsNaturalGdLmiSolution`.
- `Papers.arxiv_2503_06070.feedbackGain`, `Papers.arxiv_2503_06070.lyapunovMatrix`,
  `Papers.arxiv_2503_06070.IsLambdaContractive`.
- `Papers.arxiv_2503_06070.IsNaturalGdLmiSolution.posDef_sig`,
  `Papers.arxiv_2503_06070.IsNaturalGdLmiSolution.posDef_Y`,
  `Papers.arxiv_2503_06070.IsNaturalGdLmiSolution.posDef_M`,
  `Papers.arxiv_2503_06070.IsNaturalGdLmiSolution.lam_nonneg`.
- `Papers.arxiv_2503_06070.closedLoopMatrix_eq_one_sub_of_abky`,
  `Papers.arxiv_2503_06070.closedLoopMean_eq_stateSpaceNaturalGdStep_of_abky`,
  `Papers.arxiv_2503_06070.closedLoopMean_eq_ngd_with_fisherInfoMatrix`,
  `Papers.arxiv_2503_06070.posSemidef_stabilityLMIBlock_iff`,
  `Papers.arxiv_2503_06070.posSemidef_stabilityLMIBlock_iff_isLambdaContractive`,
  `Papers.arxiv_2503_06070.IsLambdaContractive.isSchurStable`.
- `Papers.arxiv_2503_06070.posSemidef_couplingLMIBlock_iff`,
  `Papers.arxiv_2503_06070.posSemidef_couplingLMIBlock_iff_inv_le`,
  `Papers.arxiv_2503_06070.posSemidef_covarianceLMIBlock_iff`,
  `Papers.arxiv_2503_06070.posSemidef_covarianceLMIBlock_of_isStationaryClosedLoopCov`,
  `Papers.arxiv_2503_06070.theorem1_natural_gd_control`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2503.06070v1`), Section 4.2:
  - Theorem 1 (`\label{th:theorem1}`, lines 230–256):
    `stabilityLMIBlock`, `covarianceLMIBlock`, `couplingLMIBlock`, `IsNaturalGdLmiSolution`,
    `IsNaturalGdLmiSolution.posDef_sig`, `IsNaturalGdLmiSolution.posDef_Y`,
    `IsNaturalGdLmiSolution.posDef_M`, `feedbackGain`, `lyapunovMatrix`, `IsLambdaContractive`,
    `theorem1_natural_gd_control`.
  - Proof of Theorem 1, Eqs. (18)–(24) (`\label{eq:closed_cov}`, lines 292–343):
    `closedLoopMatrix_eq_one_sub_of_abky`, `abky_iff_closedLoopMatrix_eq`,
    `closedLoopMean_eq_stateSpaceNaturalGdStep_of_abky`,
    `closedLoopMean_eq_ngd_with_fisherInfoMatrix`,
    `posSemidef_stabilityLMIBlock_iff`,
    `posSemidef_stabilityLMIBlock_iff_isLambdaContractive`,
    `IsLambdaContractive.dotProduct_mulVec_le`,
    `IsLambdaContractive.pow_dotProduct_mulVec_le`,
    `IsLambdaContractive.isSchurStable`,
    `posSemidef_couplingLMIBlock_iff`,
    `posSemidef_couplingLMIBlock_iff_inv_le`,
    `exists_posSemidef_slack_of_couplingLMIBlock`,
    `posSemidef_covarianceLMIBlock_iff`,
    `closedLoopCovStep_eq_abky_mul_lyapunovMatrix`,
    `posSemidef_covarianceLMIBlock_of_isStationaryClosedLoopCov`.
-/

public section

namespace Papers.arxiv_2503_06070

noncomputable section

open Matrix

/-! ### Section 4.2: Block LMIs, Feedback Gain, and $\lambda$-Contractivity Definitions -/

section Definitions

variable {n m : Type*}

/-- The $2 \times 2$ block matrix
$\begin{bmatrix} \lambda Y & (Y - 2\alpha \Sigma)^\top \\ Y - 2\alpha \Sigma & Y \end{bmatrix}$
appearing in the stability LMI (17b). -/
def stabilityLMIBlock (lam α : ℝ) (Y Sig : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (lam • Y) (Y - (2 * α) • Sig)ᵀ (Y - (2 * α) • Sig) Y

/-- Definitional unfolding of `stabilityLMIBlock`. -/
theorem stabilityLMIBlock_def (lam α : ℝ) (Y Sig : Matrix n n ℝ) :
    stabilityLMIBlock lam α Y Sig =
      Matrix.fromBlocks (lam • Y) (Y - (2 * α) • Sig)ᵀ (Y - (2 * α) • Sig) Y := by rfl

/-- The $2 \times 2$ block matrix
$\begin{bmatrix} \Sigma - W & Y - 2\alpha \Sigma \\ (Y - 2\alpha \Sigma)^\top & M \end{bmatrix}$
appearing in the covariance LMI (17c). -/
def covarianceLMIBlock (α : ℝ) (W Y Sig M : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (Sig - W) (Y - (2 * α) • Sig) (Y - (2 * α) • Sig)ᵀ M

/-- Definitional unfolding of `covarianceLMIBlock`. -/
theorem covarianceLMIBlock_def (α : ℝ) (W Y Sig M : Matrix n n ℝ) :
    covarianceLMIBlock α W Y Sig M =
      Matrix.fromBlocks (Sig - W) (Y - (2 * α) • Sig) (Y - (2 * α) • Sig)ᵀ M := by rfl

/-- The $2 \times 2$ block matrix
$\begin{bmatrix} M & Y \\ Y^\top & \Sigma \end{bmatrix}$
appearing in the coupling LMI (17d). -/
def couplingLMIBlock (M Y Sig : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks M Y Yᵀ Sig

/-- Definitional unfolding of `couplingLMIBlock`. -/
theorem couplingLMIBlock_def (M Y Sig : Matrix n n ℝ) :
    couplingLMIBlock M Y Sig = Matrix.fromBlocks M Y Yᵀ Sig := by rfl

/-- Feasibility of a quadruple $(Y, F, \Sigma, M)$ for the linear matrix problem (17a)–(17d) of
Theorem 1. -/
def IsNaturalGdLmiSolution [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (W : Matrix n n ℝ) (α lam : ℝ) (Y : Matrix n n ℝ) (F : Matrix m n ℝ)
    (Sig M : Matrix n n ℝ) : Prop :=
  A * Y + B * F = Y - (2 * α) • Sig ∧
    (stabilityLMIBlock lam α Y Sig).PosSemidef ∧
    (covarianceLMIBlock α W Y Sig M).PosSemidef ∧
    (couplingLMIBlock M Y Sig).PosSemidef

/-- Definitional unfolding of `IsNaturalGdLmiSolution`. -/
theorem isNaturalGdLmiSolution_def [Fintype n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (W : Matrix n n ℝ) (α lam : ℝ) (Y : Matrix n n ℝ)
    (F : Matrix m n ℝ) (Sig M : Matrix n n ℝ) :
    IsNaturalGdLmiSolution A B W α lam Y F Sig M =
      (A * Y + B * F = Y - (2 * α) • Sig ∧
        (stabilityLMIBlock lam α Y Sig).PosSemidef ∧
        (covarianceLMIBlock α W Y Sig M).PosSemidef ∧
        (couplingLMIBlock M Y Sig).PosSemidef) := by rfl

/-- Simp characterization of `IsNaturalGdLmiSolution`. -/
@[simp, grind =]
theorem isNaturalGdLmiSolution_iff [Fintype n] [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {W : Matrix n n ℝ} {α lam : ℝ} {Y : Matrix n n ℝ}
    {F : Matrix m n ℝ} {Sig M : Matrix n n ℝ} :
    IsNaturalGdLmiSolution A B W α lam Y F Sig M ↔
      A * Y + B * F = Y - (2 * α) • Sig ∧
        (stabilityLMIBlock lam α Y Sig).PosSemidef ∧
        (covarianceLMIBlock α W Y Sig M).PosSemidef ∧
        (couplingLMIBlock M Y Sig).PosSemidef := by exact Iff.rfl

/-- Designed state-feedback controller gain $K = F Y^{-1}$ (Theorem 1, line 248). -/
def feedbackGain [Fintype n] [DecidableEq n] (F : Matrix m n ℝ) (Y : Matrix n n ℝ) :
    Matrix m n ℝ :=
  F * Y⁻¹

/-- Definitional unfolding of `feedbackGain`. -/
theorem feedbackGain_def [Fintype n] [DecidableEq n] (F : Matrix m n ℝ) (Y : Matrix n n ℝ) :
    feedbackGain F Y = F * Y⁻¹ := by rfl

/-- Quadratic Lyapunov cost matrix $P = Y^{-1}$ (Proof of Theorem 1, line 293). -/
def lyapunovMatrix [Fintype n] [DecidableEq n] (Y : Matrix n n ℝ) : Matrix n n ℝ :=
  Y⁻¹

/-- Definitional unfolding of `lyapunovMatrix`. -/
theorem lyapunovMatrix_def [Fintype n] [DecidableEq n] (Y : Matrix n n ℝ) :
    lyapunovMatrix Y = Y⁻¹ := by rfl

/-- $\lambda$-contractivity of a closed-loop transition matrix $A_{\mathrm{cl}}$ with respect to a
Lyapunov matrix $P$: $(A_{\mathrm{cl}})^\top P A_{\mathrm{cl}} \preceq \lambda P$, i.e.
$\lambda P - A_{\mathrm{cl}}^\top P A_{\mathrm{cl}} \succeq 0$ (Proof of Theorem 1, line 307). -/
def IsLambdaContractive [Fintype n] (lam : ℝ) (P Acl : Matrix n n ℝ) : Prop :=
  (lam • P - Aclᵀ * P * Acl).PosSemidef

/-- Definitional unfolding of `IsLambdaContractive`. -/
theorem isLambdaContractive_def [Fintype n] (lam : ℝ) (P Acl : Matrix n n ℝ) :
    IsLambdaContractive lam P Acl = (lam • P - Aclᵀ * P * Acl).PosSemidef := by rfl

/-- Simp characterization of `IsLambdaContractive`. -/
@[simp, grind =]
theorem isLambdaContractive_iff [Fintype n] {lam : ℝ} {P Acl : Matrix n n ℝ} :
    IsLambdaContractive lam P Acl ↔ (lam • P - Aclᵀ * P * Acl).PosSemidef := by exact Iff.rfl

end Definitions

/-! ### Proof Steps of Theorem 1: Parameterization, Schur Complements, and Stability -/

section ContractionStep

variable {n : Type*} [Fintype n]

/-- One-step quadratic Lyapunov contraction along state vectors under `IsLambdaContractive`:
$(A_{\mathrm{cl}} x)^\top P (A_{\mathrm{cl}} x) \le \lambda (x^\top P x)$. -/
theorem IsLambdaContractive.dotProduct_mulVec_le {lam : ℝ} {P Acl : Matrix n n ℝ}
    (h : IsLambdaContractive lam P Acl) (x : n → ℝ) :
    (Acl *ᵥ x) ⬝ᵥ (P *ᵥ (Acl *ᵥ x)) ≤ lam * (x ⬝ᵥ (P *ᵥ x)) := by
  have hnonneg := h.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec] at hnonneg
  rw [dotProduct_transpose_mulVec, dotProduct_comm (P *ᵥ (Acl *ᵥ x)) (Acl *ᵥ x)] at hnonneg
  linarith

end ContractionStep

section Theorem1ProofSteps

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Under $Y \succ 0$ and the linear design equation $A Y + B F = Y - 2 \alpha \Sigma$, the
closed-loop matrix with $K = F Y^{-1}$ satisfies
$A + B K = I - 2 \alpha \Sigma Y^{-1}$ (Proof of Theorem 1, lines 304 and 309). -/
theorem closedLoopMatrix_eq_one_sub_of_abky {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Y : Matrix n n ℝ} {F : Matrix m n ℝ} {Sig : Matrix n n ℝ} {α : ℝ}
    (hY : Y.PosDef) (habky : A * Y + B * F = Y - (2 * α) • Sig) :
    A + B * feedbackGain F Y = 1 - (2 * α) • (Sig * lyapunovMatrix Y) := by
  let _ := hY.isUnit.invertible
  rw [feedbackGain_def, lyapunovMatrix_def]
  calc
    A + B * (F * Y⁻¹) = (A * Y + B * F) * Y⁻¹ := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible Y, Matrix.mul_one,
        Matrix.mul_assoc]
    _ = (Y - (2 * α) • Sig) * Y⁻¹ := by rw [habky]
    _ = 1 - (2 * α) • (Sig * Y⁻¹) := by
      rw [Matrix.sub_mul, Matrix.mul_inv_of_invertible Y, Matrix.smul_mul]

/-- Exact equivalence between $A Y + B F = Y - 2 \alpha \Sigma$ and the
closed-loop natural gradient parameterization $A + B (F Y^{-1}) = I - 2 \alpha \Sigma Y^{-1}$
when $Y \succ 0$. -/
theorem abky_iff_closedLoopMatrix_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Y : Matrix n n ℝ} {F : Matrix m n ℝ} {Sig : Matrix n n ℝ} {α : ℝ}
    (hY : Y.PosDef) :
    A * Y + B * F = Y - (2 * α) • Sig ↔
      A + B * feedbackGain F Y = 1 - (2 * α) • (Sig * lyapunovMatrix Y) := by
  let _ := hY.isUnit.invertible
  refine ⟨closedLoopMatrix_eq_one_sub_of_abky hY, fun h ↦ ?_⟩
  rw [feedbackGain_def, lyapunovMatrix_def] at h
  calc
    A * Y + B * F = (A + B * (F * Y⁻¹)) * Y := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.inv_mul_of_invertible Y,
        Matrix.mul_one]
    _ = (1 - (2 * α) • (Sig * Y⁻¹)) * Y := by rw [h]
    _ = Y - (2 * α) • Sig := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.inv_mul_of_invertible Y, Matrix.mul_one]

/-- Under $Y \succ 0$, $\Sigma \succ 0$, $\Sigma_k \succeq 0$, and
$A Y + B F = Y - 2 \alpha \Sigma$, the closed-loop mean update $\mu_{k+1} = (A + B K) \mu_k$ with
$K = F Y^{-1}$ coincides with the preconditioned natural gradient descent update \eqref{eq:ngd_ss}
using $V(x_k) = \mathbb{E}[x_k^\top Y^{-1} x_k]$ and $G(\mu_k) = \Sigma^{-1}$
(Theorem 1, lines 248 and 295–300). -/
theorem closedLoopMean_eq_stateSpaceNaturalGdStep_of_abky {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ}
    {Sig Sig_k : Matrix n n ℝ} {α : ℝ}
    (hY : Y.PosDef) (hSig : Sig.PosDef) (hSigk : Sig_k.PosSemidef)
    (habky : A * Y + B * F = Y - (2 * α) • Sig) (μ : EuclideanSpace ℝ n) :
    (A + B * feedbackGain F Y).toEuclideanLin μ =
      stateSpaceNaturalGdStep α (fun _ ↦ Sig⁻¹) Sig_k
        (quadraticLyapunovCost (lyapunovMatrix Y)) μ := by
  have hPsymm : (lyapunovMatrix Y).IsSymm := by
    rw [lyapunovMatrix_def, ← isHermitian_iff_isSymm]
    exact hY.inv.isHermitian
  rw [closedLoopMatrix_eq_one_sub_of_abky hY habky,
    stateSpaceNaturalGdStep_quadraticLyapunovCost_eq_one_sub α hSig hSigk hPsymm μ]

/-- Under $Y \succ 0$, $\Sigma \succ 0$, $\Sigma_k \succeq 0$, and
$A Y + B F = Y - 2 \alpha \Sigma$, the closed-loop mean update $\mu_{k+1} = (A + B K) \mu_k$
coincides with the state-space natural gradient descent update \eqref{eq:ngd_ss} using the
Gaussian Fisher Information Matrix computed in Section 4.1 (`fisherInfoMatrix` of
`TauCeti.Probability.multivariateGaussianPDFReal`). -/
theorem closedLoopMean_eq_ngd_with_fisherInfoMatrix {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ}
    {Sig Sig_k : Matrix n n ℝ} {α : ℝ}
    (hY : Y.PosDef) (hSig : Sig.PosDef) (hSigk : Sig_k.PosSemidef)
    (habky : A * Y + B * F = Y - (2 * α) • Sig) (μ : EuclideanSpace ℝ n) :
    (A + B * feedbackGain F Y).toEuclideanLin μ =
      stateSpaceNaturalGdStep α
        (fisherInfoMatrix (fun m x ↦ TauCeti.Probability.multivariateGaussianPDFReal m Sig x))
        Sig_k (quadraticLyapunovCost (lyapunovMatrix Y)) μ := by
  have hPsymm : (lyapunovMatrix Y).IsSymm := by
    rw [lyapunovMatrix_def, ← isHermitian_iff_isSymm]
    exact hY.inv.isHermitian
  rw [closedLoopMatrix_eq_one_sub_of_abky hY habky,
    stateSpaceNaturalGdStep_quadraticLyapunovCost_with_fisherInfoMatrix α hSig hSigk hPsymm μ]

/-- **Schur complement characterization of the stability LMI (17b)** (Proof of Theorem 1, Eq. (20),
lines 310–313): for $Y \succ 0$,
$\begin{bmatrix} \lambda Y & (Y - 2\alpha \Sigma)^\top \\ Y - 2\alpha \Sigma & Y \end{bmatrix}
\succeq 0 \iff \lambda Y - (Y - 2\alpha \Sigma)^\top Y^{-1} (Y - 2\alpha \Sigma) \succeq 0$. -/
theorem posSemidef_stabilityLMIBlock_iff {lam α : ℝ} {Y Sig : Matrix n n ℝ}
    (hY : Y.PosDef) :
    (stabilityLMIBlock lam α Y Sig).PosSemidef ↔
      (lam • Y - (Y - (2 * α) • Sig)ᵀ * Y⁻¹ * (Y - (2 * α) • Sig)).PosSemidef := by
  let _ := hY.isUnit.invertible
  have h := hY.fromBlocks₂₂ (lam • Y) (Y - (2 * α) • Sig)ᵀ
  simpa only [stabilityLMIBlock_def, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose] using h

/-- **Equivalence between the stability LMI (17b) and $\lambda$-contractivity** (Proof of
Theorem 1, lines 305–313): under $Y \succ 0$ and $A Y + B F = Y - 2 \alpha \Sigma$, the block
stability LMI (17b) holds if and only if $A + B K$ with $K = F Y^{-1}$ is $\lambda$-contractive
with respect to $P = Y^{-1}$. -/
theorem posSemidef_stabilityLMIBlock_iff_isLambdaContractive {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ} {Sig : Matrix n n ℝ}
    {lam α : ℝ} (hY : Y.PosDef) (habky : A * Y + B * F = Y - (2 * α) • Sig) :
    (stabilityLMIBlock lam α Y Sig).PosSemidef ↔
      IsLambdaContractive lam (lyapunovMatrix Y) (A + B * feedbackGain F Y) := by
  let _ := hY.isUnit.invertible
  rw [posSemidef_stabilityLMIBlock_iff hY, isLambdaContractive_iff,
    closedLoopMatrix_eq_one_sub_of_abky hY habky, lyapunovMatrix_def]
  have hYsymm : Yᵀ = Y := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hY.isHermitian.eq
  have hAclY : (1 - (2 * α) • (Sig * Y⁻¹)) * Y = Y - (2 * α) • Sig := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible Y, Matrix.mul_one]
  have hconj :
      star Y * (lam • Y⁻¹ - (1 - (2 * α) • (Sig * Y⁻¹))ᵀ * Y⁻¹ *
        (1 - (2 * α) • (Sig * Y⁻¹))) * Y =
        lam • Y - (Y - (2 * α) • Sig)ᵀ * Y⁻¹ * (Y - (2 * α) • Sig) := by
    have hstar : star Y = Yᵀ := rfl
    rw [hstar, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : Yᵀ * (lam • Y⁻¹) * Y = lam • Y := by
      rw [hYsymm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_inv_of_invertible Y,
        Matrix.one_mul]
    have h2 :
        Yᵀ * ((1 - (2 * α) • (Sig * Y⁻¹))ᵀ * Y⁻¹ * (1 - (2 * α) • (Sig * Y⁻¹))) * Y =
          (Y - (2 * α) • Sig)ᵀ * Y⁻¹ * (Y - (2 * α) • Sig) := by
      calc
        Yᵀ * ((1 - (2 * α) • (Sig * Y⁻¹))ᵀ * Y⁻¹ * (1 - (2 * α) • (Sig * Y⁻¹))) * Y
            = ((1 - (2 * α) • (Sig * Y⁻¹)) * Y)ᵀ * Y⁻¹ *
                ((1 - (2 * α) • (Sig * Y⁻¹)) * Y) := by
          simp only [transpose_mul, Matrix.mul_assoc]
        _ = (Y - (2 * α) • Sig)ᵀ * Y⁻¹ * (Y - (2 * α) • Sig) := by rw [hAclY]
    rw [h1, h2]
  rw [← hconj]
  exact hY.isUnit.posSemidef_star_left_conjugate_iff

/-- Multi-step geometric decay of the quadratic Lyapunov function $V(x_k) = x_k^\top P x_k$ along
closed-loop trajectories $x_k = A_{\mathrm{cl}}^k x_0$:
$(A_{\mathrm{cl}}^k x_0)^\top P (A_{\mathrm{cl}}^k x_0) \le \lambda^k (x_0^\top P x_0)$. -/
theorem IsLambdaContractive.pow_dotProduct_mulVec_le {lam : ℝ} {P Acl : Matrix n n ℝ}
    (h : IsLambdaContractive lam P Acl) (hlam : 0 ≤ lam) (k : ℕ) (x₀ : n → ℝ) :
    ((Acl ^ k) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((Acl ^ k) *ᵥ x₀)) ≤ lam ^ k * (x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (Acl ^ (k + 1)) *ᵥ x₀ = Acl *ᵥ ((Acl ^ k) *ᵥ x₀) := by
      rw [pow_succ', mulVec_mulVec]
    rw [hstep, pow_succ']
    calc
      (Acl *ᵥ ((Acl ^ k) *ᵥ x₀)) ⬝ᵥ (P *ᵥ (Acl *ᵥ ((Acl ^ k) *ᵥ x₀)))
          ≤ lam * (((Acl ^ k) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((Acl ^ k) *ᵥ x₀))) :=
        h.dotProduct_mulVec_le _
      _ ≤ lam * (lam ^ k * (x₀ ⬝ᵥ (P *ᵥ x₀))) :=
        mul_le_mul_of_nonneg_left ih hlam
      _ = (lam * lam ^ k) * (x₀ ⬝ᵥ (P *ᵥ x₀)) := by ring

/-- **$\lambda$-contractivity with $\lambda < 1$ implies Schur stability** (Theorem 1, line 248:
"`\lambda`-contractive (and thus stable)"): if $P \succ 0$, $\lambda < 1$, and
$A_{\mathrm{cl}}^\top P A_{\mathrm{cl}} \preceq \lambda P$, then $A_{\mathrm{cl}}$ is Schur stable
(`Acl.IsSchurStable`). -/
theorem IsLambdaContractive.isSchurStable {lam : ℝ} {P Acl : Matrix n n ℝ}
    (h : IsLambdaContractive lam P Acl) (hP : P.PosDef) (hlam1 : lam < 1) :
    Acl.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  refine ⟨P, Matrix.steinLinearMap Acl P, hP, ?_, rfl⟩
  have hdecomp :
      Matrix.steinLinearMap Acl P = (lam • P - Aclᵀ * P * Acl) + (1 - lam) • P := by
    rw [Matrix.steinLinearMap_apply, sub_smul, one_smul]
    abel
  rw [hdecomp]
  exact Matrix.PosDef.posSemidef_add h (hP.smul (sub_pos.mpr hlam1))

/-- **Schur complement characterization of the coupling LMI (17d)** (Proof of Theorem 1, Eq.
(23), lines 326–330): for $\Sigma \succ 0$,
$\begin{bmatrix} M & Y \\ Y^\top & \Sigma \end{bmatrix} \succeq 0 \iff
M - Y \Sigma^{-1} Y^\top \succeq 0$. -/
theorem posSemidef_couplingLMIBlock_iff {M Y Sig : Matrix n n ℝ} (hSig : Sig.PosDef) :
    (couplingLMIBlock M Y Sig).PosSemidef ↔ (M - Y * Sig⁻¹ * Yᵀ).PosSemidef := by
  let _ := hSig.isUnit.invertible
  simpa only [couplingLMIBlock_def, conjTranspose_eq_transpose_of_trivial] using
    hSig.fromBlocks₂₂ M Y

/-- Symmetric-`Y` form of `posSemidef_couplingLMIBlock_iff` (Eq. (23)):
when $Y$ is symmetric and $\Sigma \succ 0$,
$\begin{bmatrix} M & Y \\ Y^\top & \Sigma \end{bmatrix} \succeq 0 \iff
M - Y \Sigma^{-1} Y \succeq 0$. -/
theorem posSemidef_couplingLMIBlock_iff_of_isSymm {M Y Sig : Matrix n n ℝ}
    (hY : Y.IsSymm) (hSig : Sig.PosDef) :
    (couplingLMIBlock M Y Sig).PosSemidef ↔ (M - Y * Sig⁻¹ * Y).PosSemidef := by
  rw [posSemidef_couplingLMIBlock_iff hSig, hY.eq]

/-- **Inverse-Loewner form of the coupling LMI (17d)** (Proof of Theorem 1, line 330:
"$M \succeq Y \Sigma^{-1} Y$ or equivalently $M^{-1} \preceq P \Sigma P$"):
for $Y \succ 0$ ($P = Y^{-1}$) and $M \succ 0$,
$\begin{bmatrix} M & Y \\ Y^\top & \Sigma \end{bmatrix} \succeq 0 \iff
P \Sigma P - M^{-1} \succeq 0$. -/
theorem posSemidef_couplingLMIBlock_iff_inv_le {M Y Sig : Matrix n n ℝ}
    (hY : Y.PosDef) (hM : M.PosDef) :
    (couplingLMIBlock M Y Sig).PosSemidef ↔
      (lyapunovMatrix Y * Sig * lyapunovMatrix Y - M⁻¹).PosSemidef := by
  let _ := hY.isUnit.invertible
  let _ := hM.isUnit.invertible
  have h1 : (couplingLMIBlock M Y Sig).PosSemidef ↔ (Sig - Yᵀ * M⁻¹ * Y).PosSemidef := by
    simpa only [couplingLMIBlock_def, conjTranspose_eq_transpose_of_trivial] using
      hM.fromBlocks₁₁ Y Sig
  rw [h1, lyapunovMatrix_def]
  have hYsymm : Yᵀ = Y := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hY.isHermitian.eq
  have hYinvSymm : (Y⁻¹)ᵀ = Y⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hY.inv.isHermitian.eq
  have hconj :
      star Y⁻¹ * (Sig - Yᵀ * M⁻¹ * Y) * Y⁻¹ = Y⁻¹ * Sig * Y⁻¹ - M⁻¹ := by
    have hstar : star Y⁻¹ = (Y⁻¹)ᵀ := rfl
    rw [hstar, hYinvSymm, hYsymm, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc
      Y⁻¹ * (Y * M⁻¹ * Y) * Y⁻¹ = (Y⁻¹ * Y) * M⁻¹ * (Y * Y⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = M⁻¹ := by
        rw [Matrix.inv_mul_of_invertible Y, Matrix.mul_inv_of_invertible Y, Matrix.one_mul,
          Matrix.mul_one]
  rw [← hconj]
  exact hY.inv.isUnit.posSemidef_star_left_conjugate_iff.symm

/-- **Positive semidefinite slack characterization of the coupling LMI (17d)** (Proof of Theorem 1,
line 330: "meaning that there exists a $\Pi \succeq 0$ such that $P \Sigma P - M^{-1} - \Pi = 0$"):
for $Y \succ 0$ ($P = Y^{-1}$) and $M \succ 0$, `couplingLMIBlock M Y Sig` is positive semidefinite
if and only if there exists $\Pi \succeq 0$ such that $P \Sigma P - M^{-1} - \Pi = 0$. -/
theorem exists_posSemidef_slack_of_couplingLMIBlock {M Y Sig : Matrix n n ℝ}
    (hY : Y.PosDef) (hM : M.PosDef) :
    (couplingLMIBlock M Y Sig).PosSemidef ↔
      ∃ Pi_mat : Matrix n n ℝ, Pi_mat.PosSemidef ∧
        lyapunovMatrix Y * Sig * lyapunovMatrix Y - M⁻¹ - Pi_mat = 0 := by
  rw [posSemidef_couplingLMIBlock_iff_inv_le hY hM]
  refine ⟨fun h ↦ ⟨_, h, sub_self _⟩, ?_⟩
  rintro ⟨Pi_mat, hPi, hEq⟩
  rwa [sub_eq_zero.mp hEq]

/-- **Schur complement characterization of the covariance LMI (17c)** (Proof of Theorem 1,
Eq. (24), lines 336–340): for $M \succ 0$,
$\begin{bmatrix} \Sigma - W & Y - 2\alpha \Sigma \\ (Y - 2\alpha \Sigma)^\top & M \end{bmatrix}
\succeq 0 \iff \Sigma - W - (Y - 2\alpha \Sigma) M^{-1} (Y - 2\alpha \Sigma)^\top \succeq 0$. -/
theorem posSemidef_covarianceLMIBlock_iff {α : ℝ} {W Y Sig M : Matrix n n ℝ}
    (hM : M.PosDef) :
    (covarianceLMIBlock α W Y Sig M).PosSemidef ↔
      (Sig - W - (Y - (2 * α) • Sig) * M⁻¹ * (Y - (2 * α) • Sig)ᵀ).PosSemidef := by
  let _ := hM.isUnit.invertible
  simpa only [covarianceLMIBlock_def, conjTranspose_eq_transpose_of_trivial] using
    hM.fromBlocks₂₂ (Sig - W) (Y - (2 * α) • Sig)

/-- **Closed-loop covariance factorization** (Proof of Theorem 1, Eq. (22), lines 321–324): for
$Y \succ 0$, $P = Y^{-1}$, and $K = F Y^{-1}$,
$(A + B K) \Sigma (A + B K)^\top + W = (A Y + B F) P \Sigma P (A Y + B F)^\top + W$. -/
theorem closedLoopCovStep_eq_abky_mul_lyapunovMatrix {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {W Y : Matrix n n ℝ} {F : Matrix m n ℝ} {Sig : Matrix n n ℝ}
    (hY : Y.PosDef) :
    closedLoopCovStep A B (feedbackGain F Y) W Sig =
      (A * Y + B * F) * (lyapunovMatrix Y * Sig * lyapunovMatrix Y) * (A * Y + B * F)ᵀ + W := by
  let _ := hY.isUnit.invertible
  have hYinvSymm : (Y⁻¹)ᵀ = Y⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hY.inv.isHermitian.eq
  have hAcl : A + B * feedbackGain F Y = (A * Y + B * F) * Y⁻¹ := by
    rw [feedbackGain_def, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible Y,
      Matrix.mul_one, Matrix.mul_assoc]
  rw [closedLoopCovStep_def, lyapunovMatrix_def, hAcl, transpose_mul, hYinvSymm]
  simp only [Matrix.mul_assoc]

/-- **Derivation of the covariance LMI (17c) from the stationary closed-loop covariance equation
(21) and coupling LMI (17d)** (Proof of Theorem 1, Eqs. (21)–(24), lines 318–340):
if $\Sigma = (A + B K) \Sigma (A + B K)^\top + W$ with $K = F Y^{-1}$,
$A Y + B F = Y - 2 \alpha \Sigma$, and $\begin{bmatrix} M & Y \\ Y^\top & \Sigma \end{bmatrix}
\succeq 0$ ($Y \succ 0, M \succ 0$), then the covariance LMI (17c)
$\begin{bmatrix} \Sigma - W & Y - 2\alpha \Sigma \\ (Y - 2\alpha \Sigma)^\top & M \end{bmatrix}
\succeq 0$ holds. -/
theorem posSemidef_covarianceLMIBlock_of_isStationaryClosedLoopCov {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {W Y : Matrix n n ℝ} {F : Matrix m n ℝ} {Sig M : Matrix n n ℝ}
    {α : ℝ} (hY : Y.PosDef) (hM : M.PosDef)
    (habky : A * Y + B * F = Y - (2 * α) • Sig)
    (hstat : IsStationaryClosedLoopCov A B (feedbackGain F Y) W Sig)
    (hM_lmi : (couplingLMIBlock M Y Sig).PosSemidef) :
    (covarianceLMIBlock α W Y Sig M).PosSemidef := by
  rw [posSemidef_covarianceLMIBlock_iff hM]
  obtain ⟨Pi_mat, hPi, hPi_eq⟩ :=
    (exists_posSemidef_slack_of_couplingLMIBlock hY hM).mp hM_lmi
  have hPSP : lyapunovMatrix Y * Sig * lyapunovMatrix Y = M⁻¹ + Pi_mat := by
    rw [sub_eq_zero] at hPi_eq
    rw [← hPi_eq]
    abel
  have hcov :
      Sig = (Y - (2 * α) • Sig) * (M⁻¹ + Pi_mat) * (Y - (2 * α) • Sig)ᵀ + W := by
    have h1 : Sig = closedLoopCovStep A B (feedbackGain F Y) W Sig :=
      (isStationaryClosedLoopCov_iff.mp hstat).symm
    rw [closedLoopCovStep_eq_abky_mul_lyapunovMatrix hY, habky, hPSP] at h1
    exact h1
  have hdiff :
      Sig - W - (Y - (2 * α) • Sig) * M⁻¹ * (Y - (2 * α) • Sig)ᵀ =
        (Y - (2 * α) • Sig) * Pi_mat * (Y - (2 * α) • Sig)ᵀ := by
    nth_rw 1 [hcov]
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hdiff]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hPi.mul_mul_conjTranspose_same (Y - (2 * α) • Sig)

/-- Conversely, when the coupling matrix $M$ attains the tight Schur complement
$M = Y \Sigma^{-1} Y$ ($Y \succ 0, \Sigma \succ 0$), the covariance LMI (17c) under (17a) is
equivalent to the closed-loop covariance upper bound
$\Sigma \succeq (A + B K) \Sigma (A + B K)^\top + W$. -/
theorem posSemidef_covarianceLMIBlock_tight_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {W Y : Matrix n n ℝ} {F : Matrix m n ℝ} {Sig : Matrix n n ℝ} {α : ℝ}
    (hY : Y.PosDef) (hSig : Sig.PosDef) (habky : A * Y + B * F = Y - (2 * α) • Sig) :
    (covarianceLMIBlock α W Y Sig (Y * Sig⁻¹ * Y)).PosSemidef ↔
      (Sig - closedLoopCovStep A B (feedbackGain F Y) W Sig).PosSemidef := by
  let _ := hY.isUnit.invertible
  let _ := hSig.isUnit.invertible
  have hYsymm : Yᵀ = Y := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hY.isHermitian.eq
  have hM : (Y * Sig⁻¹ * Y).PosDef := by
    have h1 := hSig.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hY.isUnit)
    simpa only [conjTranspose_eq_transpose_of_trivial, hYsymm] using h1
  let _ := hM.isUnit.invertible
  rw [posSemidef_covarianceLMIBlock_iff hM]
  have hMinv : (Y * Sig⁻¹ * Y)⁻¹ = lyapunovMatrix Y * Sig * lyapunovMatrix Y := by
    rw [lyapunovMatrix_def]
    apply Matrix.inv_eq_right_inv
    calc
      (Y * Sig⁻¹ * Y) * (Y⁻¹ * Sig * Y⁻¹)
          = Y * Sig⁻¹ * (Y * Y⁻¹) * Sig * Y⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Y * (Sig⁻¹ * Sig) * Y⁻¹ := by
        rw [Matrix.mul_inv_of_invertible Y, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.inv_mul_of_invertible Sig, Matrix.mul_one, Matrix.mul_inv_of_invertible Y]
  rw [hMinv, closedLoopCovStep_eq_abky_mul_lyapunovMatrix hY, habky, sub_add_eq_sub_sub,
    sub_right_comm]

end Theorem1ProofSteps

/-! ### Automatic Positive Definiteness from the Standing Noise Assumption and LMIs -/

section AutomaticPosDef

variable {n m : Type*}

private lemma posSemidef_fromBlocks_topLeft {A B C D : Matrix n n ℝ}
    (h : (Matrix.fromBlocks A B C D).PosSemidef) : A.PosSemidef := by
  have heq : (Matrix.fromBlocks A B C D).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
  rw [← heq]
  exact h.submatrix Sum.inl

private lemma posSemidef_fromBlocks_bottomRight {A B C D : Matrix n n ℝ}
    (h : (Matrix.fromBlocks A B C D).PosSemidef) : D.PosSemidef := by
  have heq : (Matrix.fromBlocks A B C D).submatrix Sum.inr Sum.inr = D := by ext i j; rfl
  rw [← heq]
  exact h.submatrix Sum.inr

variable [Fintype n]

/-- **Automatic positive definiteness of $\Sigma$**: from the standing noise covariance assumption
$W \succ 0$ (`ifacconf.tex:111`) and the covariance LMI (17c), $\Sigma - W \succeq 0$ and hence
$\Sigma \succ 0$. -/
theorem IsNaturalGdLmiSolution.posDef_sig [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {W : Matrix n n ℝ} {α lam : ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ}
    {Sig M : Matrix n n ℝ}
    (hsol : IsNaturalGdLmiSolution A B W α lam Y F Sig M) (hW : W.PosDef) :
    Sig.PosDef := by
  have hcov : (covarianceLMIBlock α W Y Sig M).PosSemidef := hsol.2.2.1
  rw [covarianceLMIBlock_def] at hcov
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hW (posSemidef_fromBlocks_topLeft hcov)

/-- **Automatic positive definiteness of $Y$**: from $W \succ 0$, $\alpha > 0$, and the LMIs
(17b)–(17c), any vector $v$ with $v^\top Y v = 0$ satisfies $0 \le -4 \alpha (v^\top \Sigma v)$ via
the test vector $(v, v)$ in (17b), forcing $v = 0$; hence $Y \succ 0$. -/
theorem IsNaturalGdLmiSolution.posDef_Y [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {W : Matrix n n ℝ} {α lam : ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ}
    {Sig M : Matrix n n ℝ}
    (hsol : IsNaturalGdLmiSolution A B W α lam Y F Sig M) (hW : W.PosDef) (hα : 0 < α) :
    Y.PosDef := by
  have hSig : Sig.PosDef := hsol.posDef_sig hW
  have hstab : (stabilityLMIBlock lam α Y Sig).PosSemidef := hsol.2.1
  rw [stabilityLMIBlock_def] at hstab
  have hYpsd : Y.PosSemidef := posSemidef_fromBlocks_bottomRight hstab
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hYpsd.1, fun v hv ↦ ?_⟩
  have hYv_nonneg : 0 ≤ v ⬝ᵥ (Y *ᵥ v) := by
    simpa only [star_trivial] using hYpsd.dotProduct_mulVec_nonneg v
  by_contra hle
  have hYv0 : v ⬝ᵥ (Y *ᵥ v) = 0 := le_antisymm (not_lt.mp hle) hYv_nonneg
  have hq : 0 ≤ (Sum.elim v v) ⬝ᵥ
      ((Matrix.fromBlocks (lam • Y) (Y - (2 * α) • Sig)ᵀ (Y - (2 * α) • Sig) Y) *ᵥ
        (Sum.elim v v)) := by
    simpa only [star_trivial] using hstab.dotProduct_mulVec_nonneg (Sum.elim v v)
  have htrans : v ⬝ᵥ ((Y - (2 * α) • Sig)ᵀ *ᵥ v) = v ⬝ᵥ ((Y - (2 * α) • Sig) *ᵥ v) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  have helim (x y u w : n → ℝ) : (Sum.elim x y) ⬝ᵥ (Sum.elim u w) = x ⬝ᵥ u + y ⬝ᵥ w := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hblock :
      (Sum.elim v v) ⬝ᵥ
        ((Matrix.fromBlocks (lam • Y) (Y - (2 * α) • Sig)ᵀ (Y - (2 * α) • Sig) Y) *ᵥ
          (Sum.elim v v)) =
        (lam + 3) * (v ⬝ᵥ (Y *ᵥ v)) - 4 * α * (v ⬝ᵥ (Sig *ᵥ v)) := by
    rw [Matrix.fromBlocks_mulVec, helim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, smul_mulVec,
      dotProduct_smul, smul_eq_mul, htrans, sub_mulVec, dotProduct_sub]
    ring
  rw [hblock, hYv0] at hq
  have hSigPos : 0 < v ⬝ᵥ (Sig *ᵥ v) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hSig).2 hv
  have h4pos : 0 < 4 * α * (v ⬝ᵥ (Sig *ᵥ v)) := by positivity
  linarith

/-- **Automatic positive definiteness of $M$**: from $W \succ 0$, $\alpha > 0$, and the LMIs
(17b)–(17d), $Y \succ 0$ and $\Sigma \succ 0$, so Schur complement on (17d) gives
$M \succeq Y \Sigma^{-1} Y^\top \succ 0$. -/
theorem IsNaturalGdLmiSolution.posDef_M [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {W : Matrix n n ℝ} {α lam : ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ}
    {Sig M : Matrix n n ℝ}
    (hsol : IsNaturalGdLmiSolution A B W α lam Y F Sig M) (hW : W.PosDef) (hα : 0 < α) :
    M.PosDef := by
  classical
  have hSig : Sig.PosDef := hsol.posDef_sig hW
  have hY : Y.PosDef := hsol.posDef_Y hW hα
  have hM_schur : (M - Y * Sig⁻¹ * Yᵀ).PosSemidef :=
    (posSemidef_couplingLMIBlock_iff hSig).mp hsol.2.2.2
  have hYSigY : (Y * Sig⁻¹ * Yᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hSig.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hY.isUnit)
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hYSigY hM_schur

/-- **Automatic nonnegativity of $\lambda$**: on a nonempty state space, any feasible solution to
(17a)–(17d) with $W \succ 0$ and $\alpha > 0$ satisfies $0 \le \lambda$. -/
theorem IsNaturalGdLmiSolution.lam_nonneg [Nonempty n] [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {W : Matrix n n ℝ} {α lam : ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ}
    {Sig M : Matrix n n ℝ}
    (hsol : IsNaturalGdLmiSolution A B W α lam Y F Sig M) (hW : W.PosDef) (hα : 0 < α) :
    0 ≤ lam := by
  classical
  have hY : Y.PosDef := hsol.posDef_Y hW hα
  have hstab : (stabilityLMIBlock lam α Y Sig).PosSemidef := hsol.2.1
  rw [stabilityLMIBlock_def] at hstab
  have hlamY : (lam • Y).PosSemidef := posSemidef_fromBlocks_topLeft hstab
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : n → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have he : e ≠ 0 := by
    intro h0
    have := congr_fun h0 i₀
    simp [e] at this
  have hYe : 0 < e ⬝ᵥ (Y *ᵥ e) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hY).2 he
  have hlamYe : 0 ≤ lam * (e ⬝ᵥ (Y *ᵥ e)) := by
    simpa only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul] using
      hlamY.dotProduct_mulVec_nonneg e
  exact nonneg_of_mul_nonneg_left hlamYe hYe

end AutomaticPosDef

/-! ### Main Theorem 1: Natural Gradient Descent Control Using Stationary Covariance -/

section MainTheorem1

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Theorem 1** (`\label{th:theorem1}`, Section 4.2, lines 230–256):
For the stochastic LTI system \eqref{eq:syst} with noise covariance $W \succ 0$, step size
$\alpha > 0$, and contraction factor $\lambda < 1$, let $(Y, F, \Sigma, M)$ be any feasible
solution to the linear matrix problem (17a)–(17d) (`IsNaturalGdLmiSolution A B W α lam Y F Sig M`).
(This strictly generalizes the paper statement by omitting the unused controllability and
$0 < \lambda$ conditions while deriving $Y \succ 0$, $\Sigma \succ 0$, and $M \succ 0$ directly
from $W \succ 0$, $\alpha > 0$, and the LMIs.)
Then, with feedback gain $K = F Y^{-1}$ (`feedbackGain F Y`) and Lyapunov cost matrix $P = Y^{-1}$
(`lyapunovMatrix Y`):
1. $Y \succ 0$, $\Sigma \succ 0$, and $M \succ 0$;
2. The closed-loop transition matrix admits the natural gradient parameterization
   $A + B K = I - 2 \alpha \Sigma Y^{-1}$;
3. For every mean vector $\mu_k$ and positive semidefinite state covariance $\Sigma_k \succeq 0$,
   the closed-loop mean update $\mu_{k+1} = (A + B K) \mu_k$ coincides with the preconditioned
   natural gradient descent update \eqref{eq:ngd_ss} with
   $V(x_k) = \mathbb{E}_{x_k \sim \mathcal{N}(\mu_k, \Sigma_k)}[x_k^\top Y^{-1} x_k]$ and the
   Gaussian Fisher Information Matrix $G(\mu_k) = \Sigma^{-1}$;
4. The closed-loop dynamics $A + B K$ is $\lambda$-contractive with respect to $P = Y^{-1}$
   (`IsLambdaContractive lam (lyapunovMatrix Y) (A + B * feedbackGain F Y)`);
5. The closed-loop dynamics $A + B K$ is asymptotically (Schur) stable
   (`(A + B * feedbackGain F Y).IsSchurStable`);
6. The Schur complement covariance inequalities $M - Y \Sigma^{-1} Y^\top \succeq 0$ (Eq. (23))
   and $\Sigma - W - (Y - 2\alpha \Sigma) M^{-1} (Y - 2\alpha \Sigma)^\top \succeq 0$ (Eq. (24))
   hold. -/
theorem theorem1_natural_gd_control {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {W : Matrix n n ℝ} {α lam : ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ}
    {Sig M : Matrix n n ℝ}
    (hW : W.PosDef) (hα : 0 < α) (hlam1 : lam < 1)
    (hsol : IsNaturalGdLmiSolution A B W α lam Y F Sig M) :
    Y.PosDef ∧
      Sig.PosDef ∧
      M.PosDef ∧
      A + B * feedbackGain F Y = 1 - (2 * α) • (Sig * lyapunovMatrix Y) ∧
      (∀ (μ : EuclideanSpace ℝ n) (Sig_k : Matrix n n ℝ), Sig_k.PosSemidef →
        (A + B * feedbackGain F Y).toEuclideanLin μ =
          stateSpaceNaturalGdStep α
            (fisherInfoMatrix
              (fun m x ↦ TauCeti.Probability.multivariateGaussianPDFReal m Sig x))
            Sig_k (quadraticLyapunovCost (lyapunovMatrix Y)) μ) ∧
      IsLambdaContractive lam (lyapunovMatrix Y) (A + B * feedbackGain F Y) ∧
      (A + B * feedbackGain F Y).IsSchurStable ∧
      (M - Y * Sig⁻¹ * Yᵀ).PosSemidef ∧
      (Sig - W - (Y - (2 * α) • Sig) * M⁻¹ * (Y - (2 * α) • Sig)ᵀ).PosSemidef := by
  have hSig : Sig.PosDef := hsol.posDef_sig hW
  have hY : Y.PosDef := hsol.posDef_Y hW hα
  have hM : M.PosDef := hsol.posDef_M hW hα
  rcases hsol with ⟨habky, hstab, hcov, hM_lmi⟩
  have hparam := closedLoopMatrix_eq_one_sub_of_abky hY habky
  have hcontr := (posSemidef_stabilityLMIBlock_iff_isLambdaContractive hY habky).mp hstab
  have hschur := hcontr.isSchurStable hY.inv hlam1
  have hM_schur := (posSemidef_couplingLMIBlock_iff hSig).mp hM_lmi
  have hcov_schur := (posSemidef_covarianceLMIBlock_iff hM).mp hcov
  refine ⟨hY, hSig, hM, hparam, ?_, hcontr, hschur, hM_schur, hcov_schur⟩
  intro μ Sig_k hSigk
  exact closedLoopMean_eq_ngd_with_fisherInfoMatrix hY hSig hSigk habky μ

end MainTheorem1

end

end Papers.arxiv_2503_06070
