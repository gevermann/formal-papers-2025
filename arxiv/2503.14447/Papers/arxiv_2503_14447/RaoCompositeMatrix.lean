module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Papers.arxiv_2503_14447.RaoSimpleTests

import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation

/-!
# Composite-Null Rao Projection Matrix Algebra, Statistic, and Section 4.2 Errata

This module defines the composite-null projection matrices `QMat`, `PMat`, restricted covariance
matrices `sigmaRMDPDEMat`, `sigmaRaoMat`, proves their symmetry, positive (semi)definiteness,
orthogonality/projection identities, and continuity in `(α, β)`, introduces the repaired
composite-null Rao-type test statistic `raoCompositeStat` along with its simple-null and classical
$\tau = 0$ reductions, and formalizes the Section 4.2 statement-discrepancy counterexamples.

## Main declarations

- **Projection & covariance matrix algebra**: `QMat`, `PMat`, `sigmaRMDPDEMat`, `sigmaRaoMat`,
  `posDef_M_transpose_inv_J_mul_M`, `isSymm_PMat`, `posSemidef_sigmaRMDPDEMat`,
  `QMat_transpose_mul_M_eq_one`, `PMat_mul_M_eq_zero`, `PMat_mul_JMat_add_QMat_mul_M_transpose`,
  `posDef_sigmaRaoMat`, `QMat_one_eq_one`, `sigmaRaoMat_one_eq_KMat`, `continuousAt_QMat`,
  `continuousAt_PMat`, `continuousAt_sigmaRMDPDEMat`, `continuousAt_sigmaRaoMat`.
- **Composite-null Rao statistic & reductions**: `raoCompositeStat`,
  `raoCompositeStat_eq_simple_of_one`, `raoCompositeStat_eq_classical_at_zero`.
- **Section 4.2 statement-discrepancy counterexamples**: `raoCompositePaper`,
  `raoCompositePaper_eq_raoSimpleJointPaper_of_one`,
  `not_tendstoInDistribution_raoCompositePaper_chiSquared_two`,
  `det_restricted_score_cov_zero_of_fin_one`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.2,
  lines 895–960): composite-null projection matrices $Q_\tau, P_\tau, \Sigma_\tau^{\mathrm{RMDPDE}},
  \Sigma_\tau^{\mathrm{Rao}}$, composite Rao statistic $R_n(\tilde{\theta}_\tau)$, and Section 4.2
  errata witnesses.

## Formalization Notes

* In Section 4.2 (line 941), the composite Rao statistic writes $K_\tau^{-1}$ inside the outer
  inverse $[Q_\tau^T K_\tau^{-1} Q_\tau]^{-1}$ instead of $[Q_\tau^T K_\tau Q_\tau]^{-1}$;
  refuted at $(\alpha_0, \beta_0, \tau) = (1, 5, 0)$ with $r = 2$, $M = I_2$ by
  `not_tendstoInDistribution_raoCompositePaper_chiSquared_two`.
* In Section 4.2 (line 933), the display claims
  $\sqrt{n}\,U_\tau(\tilde{\theta}_\tau) \to \mathcal{N}(0, K_\tau(\theta_0))$ at the restricted
  MDPDE; for $r = 1$, the true asymptotic covariance of the projected restricted score has
  determinant $0$ (`det_restricted_score_cov_zero_of_fin_one`), whereas $\det K_\tau(\theta_0) > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace Matrix MatrixOrder NNReal

/-! ### 1. Composite-Null Projection and Covariance Matrix Algebra -/

/-- Projection matrix $Q_\tau(\alpha, \beta) = J_\tau^{-1} M (M^T J_\tau^{-1} M)^{-1}$ for
composite-null constraint Jacobian $M \in \mathbb{R}^{2 \times r}$. -/
def QMat (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) : Matrix (Fin 2) (Fin r) ℝ :=
  (JMat τ α β)⁻¹ * M * (M.transpose * (JMat τ α β)⁻¹ * M)⁻¹

/-- Definitional unfolding of `QMat`. -/
theorem QMat_def (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    QMat τ α β M = (JMat τ α β)⁻¹ * M * (M.transpose * (JMat τ α β)⁻¹ * M)⁻¹ := by rfl

/-- Restricted inverse-information projection matrix
$P_\tau(\alpha, \beta) = J_\tau^{-1} - Q_\tau M^T J_\tau^{-1}$. -/
def PMat (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (JMat τ α β)⁻¹ - QMat τ α β M * M.transpose * (JMat τ α β)⁻¹

/-- Definitional unfolding of `PMat`. -/
theorem PMat_def (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    PMat τ α β M = (JMat τ α β)⁻¹ - QMat τ α β M * M.transpose * (JMat τ α β)⁻¹ := by rfl

/-- Asymptotic covariance matrix $\Sigma_\tau^{\mathrm{RMDPDE}} = P_\tau K_\tau P_\tau$ of the
restricted MDPDE. -/
def sigmaRMDPDEMat (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  PMat τ α β M * KMat τ α β * PMat τ α β M

/-- Definitional unfolding of `sigmaRMDPDEMat`. -/
theorem sigmaRMDPDEMat_def (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    sigmaRMDPDEMat τ α β M = PMat τ α β M * KMat τ α β * PMat τ α β M := by rfl

/-- Asymptotic covariance matrix $\Sigma_\tau^{\mathrm{Rao}} = Q_\tau^T K_\tau Q_\tau$ of the
projected score vector $Q_\tau^T \sqrt{n} U_\tau$. -/
def sigmaRaoMat (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (QMat τ α β M).transpose * KMat τ α β * QMat τ α β M

/-- Definitional unfolding of `sigmaRaoMat`. -/
theorem sigmaRaoMat_def (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    sigmaRaoMat τ α β M = (QMat τ α β M).transpose * KMat τ α β * QMat τ α β M := by rfl

/-- For full-column-rank `M : Matrix (Fin 2) (Fin r) ℝ`, `Mᵀ * JMat⁻¹ * M` is positive definite. -/
theorem posDef_M_transpose_inv_J_mul_M {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) {r : ℕ} {M : Matrix (Fin 2) (Fin r) ℝ}
    (hM : Function.Injective M.mulVec) :
    (M.transpose * (JMat τ α β)⁻¹ * M).PosDef := by
  have hJinv := (posDef_JMat hα hβ hτ hmom).inv
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hJinv.conjTranspose_mul_mul_same hM

private lemma isSymm_sub_proj_aux {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Jinv : Matrix m m ℝ} (hJinv : Jinv.IsSymm) (M : Matrix m n ℝ) :
    (Jinv - Jinv * M * (M.transpose * Jinv * M)⁻¹ * M.transpose * Jinv).IsSymm := by
  have hA : (M.transpose * Jinv * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hJinv.eq, Matrix.mul_assoc]
  have hterm : (Jinv * M * (M.transpose * Jinv * M)⁻¹ * M.transpose * Jinv).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hJinv.eq, hA.inv.eq]
    simp only [Matrix.mul_assoc]
  exact hJinv.sub hterm

/-- `PMat τ α β M` is symmetric for every `τ, α, β : ℝ` and `M : Matrix (Fin 2) (Fin r) ℝ`. -/
theorem isSymm_PMat (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    (PMat τ α β M).IsSymm := by
  rw [PMat_def, QMat_def]
  exact isSymm_sub_proj_aux (isSymm_JMat τ α β).inv M

/-- The RMDPDE asymptotic covariance matrix `sigmaRMDPDEMat τ α β M` is positive semidefinite. -/
theorem posSemidef_sigmaRMDPDEMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    (sigmaRMDPDEMat τ α β M).PosSemidef := by
  have hK := (posDef_KMat hα hβ hτ hmom).posSemidef
  have hP := isSymm_PMat τ α β M
  have hres := hK.conjTranspose_mul_mul_same (PMat τ α β M)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hP.eq, ← sigmaRMDPDEMat_def] using hres

/-- Left-inverse identity `QMatᵀ * M = 1` for full-column-rank `M`. -/
theorem QMat_transpose_mul_M_eq_one {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) {r : ℕ} {M : Matrix (Fin 2) (Fin r) ℝ}
    (hM : Function.Injective M.mulVec) :
    (QMat τ α β M).transpose * M = 1 := by
  have hJinv : ((JMat τ α β)⁻¹).IsSymm := (isSymm_JMat τ α β).inv
  have hA := posDef_M_transpose_inv_J_mul_M hα hβ hτ hmom hM
  have hA_symm : (M.transpose * (JMat τ α β)⁻¹ * M).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hu : IsUnit (M.transpose * (JMat τ α β)⁻¹ * M).det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [QMat_def, Matrix.transpose_mul, Matrix.transpose_mul, hJinv.eq, hA_symm.inv.eq]
  calc
    (M.transpose * (JMat τ α β)⁻¹ * M)⁻¹ * (M.transpose * (JMat τ α β)⁻¹) * M
        = (M.transpose * (JMat τ α β)⁻¹ * M)⁻¹ * (M.transpose * (JMat τ α β)⁻¹ * M) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ hu

/-- Orthogonality identity `PMat * M = 0` for full-column-rank `M`. -/
theorem PMat_mul_M_eq_zero {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) {r : ℕ} {M : Matrix (Fin 2) (Fin r) ℝ}
    (hM : Function.Injective M.mulVec) :
    PMat τ α β M * M = 0 := by
  have hA := posDef_M_transpose_inv_J_mul_M hα hβ hτ hmom hM
  have hu : IsUnit (M.transpose * (JMat τ α β)⁻¹ * M).det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [PMat_def, QMat_def, Matrix.sub_mul]
  have hterm :
      (JMat τ α β)⁻¹ * M * (M.transpose * (JMat τ α β)⁻¹ * M)⁻¹ * M.transpose * (JMat τ α β)⁻¹ *
          M = (JMat τ α β)⁻¹ * M := by
    calc
      (JMat τ α β)⁻¹ * M * (M.transpose * (JMat τ α β)⁻¹ * M)⁻¹ * M.transpose * (JMat τ α β)⁻¹ *
          M
          = (JMat τ α β)⁻¹ * M * ((M.transpose * (JMat τ α β)⁻¹ * M)⁻¹ *
              (M.transpose * (JMat τ α β)⁻¹ * M)) := by simp only [Matrix.mul_assoc]
      _ = (JMat τ α β)⁻¹ * M := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [hterm, sub_self]

/-- Resolution of the identity `PMat * JMat + QMat * Mᵀ = 1`. -/
theorem PMat_mul_JMat_add_QMat_mul_M_transpose {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    PMat τ α β M * JMat τ α β + QMat τ α β M * M.transpose = 1 := by
  have hu : IsUnit (JMat τ α β).det :=
    isUnit_iff_ne_zero.mpr (posDef_JMat hα hβ hτ hmom).det_pos.ne'
  rw [PMat_def, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hu, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sub_add_cancel]

/-- For full-column-rank `M`, the projected score covariance matrix `sigmaRaoMat τ α β M` is
positive definite. -/
theorem posDef_sigmaRaoMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {r : ℕ} {M : Matrix (Fin 2) (Fin r) ℝ}
    (hM : Function.Injective M.mulVec) :
    (sigmaRaoMat τ α β M).PosDef := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have hK := posDef_KMat hα hβ hτ hmom
  have hQ_inj : Function.Injective (QMat τ α β M).mulVec := by
    have hA := posDef_M_transpose_inv_J_mul_M hα hβ hτ hmom1 hM
    have hJinv := (posDef_JMat hα hβ hτ hmom1).inv
    rw [QMat_def]
    intro x y hxy
    simp only [← Matrix.mulVec_mulVec] at hxy
    exact hA.inv.mulVec_injective (hM (hJinv.mulVec_injective hxy))
  simpa only [sigmaRaoMat_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK.conjTranspose_mul_mul_same hQ_inj

/-- For `r = 2` and `M = 1`, `QMat τ α β 1 = 1`. -/
theorem QMat_one_eq_one {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    QMat τ α β (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hu : IsUnit (JMat τ α β).det :=
    isUnit_iff_ne_zero.mpr (posDef_JMat hα hβ hτ hmom).det_pos.ne'
  rw [QMat_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu]

/-- For `r = 2` and `M = 1`, `sigmaRaoMat τ α β 1 = KMat τ α β`. -/
theorem sigmaRaoMat_one_eq_KMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    sigmaRaoMat τ α β (1 : Matrix (Fin 2) (Fin 2) ℝ) = KMat τ α β := by
  rw [sigmaRaoMat_def, QMat_one_eq_one hα hβ hτ hmom, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one]

private lemma isOpen_param_moment (τ : ℝ) :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ 0 < 1 + τ - τ / p.2} := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + τ - τ / p.2) {p : ℝ × ℝ | 0 < p.2} := by
      intro p hp
      have hdiv : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + τ - τ / q.2) p := by
        fun_prop (disch := exact hp.ne')
      exact hdiv.continuousWithinAt
    exact hcont.isOpen_inter_preimage h2 isOpen_Ioi
  have heq : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} =
      {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.2 ∧ 0 < 1 + τ - τ / p.2} := by
    ext p; simp [dpdMomentCondition_iff]
  rw [heq]
  exact h1.inter h3

private lemma continuousAt_matrix_inv_of_det_ne_zero {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A : Matrix I₀ I₀ ℝ} (hA : A.det ≠ 0) : ContinuousAt Inv.inv A :=
  continuousAt_matrix_inv A ((continuousAt_inv₀ hA).congr
    (Eventually.of_forall fun x ↦ (Ring.inverse_eq_inv x).symm))

private lemma continuousAt_matrix_mul {X : Type*} [TopologicalSpace X] {l m n : Type*}
    [Fintype m] {f : X → Matrix l m ℝ} {g : X → Matrix m n ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ f y * g y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hf.prodMk hg)

private lemma continuousAt_matrix_sub {X : Type*} [TopologicalSpace X] {l m : Type*}
    {f g : X → Matrix l m ℝ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ f y - g y) x :=
  (continuous_fst.sub continuous_snd).continuousAt.comp (hf.prodMk hg)

private lemma continuousAt_JMat_local {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2) (α, β) :=
  (continuousOn_JMat hτ).continuousAt ((isOpen_param_moment τ).mem_nhds ⟨hα, hβ, hmom⟩)

private lemma continuousAt_KMat_local {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2) (α, β) :=
  (continuousOn_KMat hτ).continuousAt ((isOpen_param_moment (2 * τ)).mem_nhds ⟨hα, hβ, hmom⟩)

/-- Continuity of `p ↦ QMat τ p.1 p.2 (M p)` at `(α, β)` when `M` is continuous at `(α, β)` and
has full column rank at `(α, β)`. -/
theorem continuousAt_QMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) {r : ℕ} {M : ℝ × ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_cont : ContinuousAt M (α, β)) (hM_inj : Function.Injective (M (α, β)).mulVec) :
    ContinuousAt (fun p : ℝ × ℝ ↦ QMat τ p.1 p.2 (M p)) (α, β) := by
  have hJ := continuousAt_JMat_local hα hβ hτ hmom
  have hJinv : ContinuousAt (fun p : ℝ × ℝ ↦ (JMat τ p.1 p.2)⁻¹) (α, β) :=
    (continuousAt_matrix_inv_of_det_ne_zero (posDef_JMat hα hβ hτ hmom).det_pos.ne').comp
      (f := fun p : ℝ × ℝ ↦ JMat τ p.1 p.2) hJ
  have hMt : ContinuousAt (fun p : ℝ × ℝ ↦ (M p).transpose) (α, β) :=
    continuous_id.matrix_transpose.continuousAt.comp hM_cont
  have hGram : ContinuousAt (fun p : ℝ × ℝ ↦ (M p).transpose * (JMat τ p.1 p.2)⁻¹ * M p) (α, β) :=
    continuousAt_matrix_mul (continuousAt_matrix_mul hMt hJinv) hM_cont
  have hGram_det : ((M (α, β)).transpose * (JMat τ α β)⁻¹ * M (α, β)).det ≠ 0 :=
    (posDef_M_transpose_inv_J_mul_M hα hβ hτ hmom hM_inj).det_pos.ne'
  have hGram_inv :
      ContinuousAt (fun p : ℝ × ℝ ↦ ((M p).transpose * (JMat τ p.1 p.2)⁻¹ * M p)⁻¹) (α, β) :=
    (continuousAt_matrix_inv_of_det_ne_zero hGram_det).comp
      (f := fun p : ℝ × ℝ ↦ (M p).transpose * (JMat τ p.1 p.2)⁻¹ * M p) hGram
  simpa only [QMat_def] using
    continuousAt_matrix_mul (continuousAt_matrix_mul hJinv hM_cont) hGram_inv

/-- Continuity of `p ↦ PMat τ p.1 p.2 (M p)` at `(α, β)` when `M` is continuous at `(α, β)` and
has full column rank at `(α, β)`. -/
theorem continuousAt_PMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) {r : ℕ} {M : ℝ × ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_cont : ContinuousAt M (α, β)) (hM_inj : Function.Injective (M (α, β)).mulVec) :
    ContinuousAt (fun p : ℝ × ℝ ↦ PMat τ p.1 p.2 (M p)) (α, β) := by
  have hJ := continuousAt_JMat_local hα hβ hτ hmom
  have hJinv : ContinuousAt (fun p : ℝ × ℝ ↦ (JMat τ p.1 p.2)⁻¹) (α, β) :=
    (continuousAt_matrix_inv_of_det_ne_zero (posDef_JMat hα hβ hτ hmom).det_pos.ne').comp
      (f := fun p : ℝ × ℝ ↦ JMat τ p.1 p.2) hJ
  have hQ := continuousAt_QMat hα hβ hτ hmom hM_cont hM_inj
  have hMt : ContinuousAt (fun p : ℝ × ℝ ↦ (M p).transpose) (α, β) :=
    continuous_id.matrix_transpose.continuousAt.comp hM_cont
  simpa only [PMat_def] using
    continuousAt_matrix_sub hJinv (continuousAt_matrix_mul (continuousAt_matrix_mul hQ hMt) hJinv)

/-- Continuity of `p ↦ sigmaRMDPDEMat τ p.1 p.2 (M p)` at `(α, β)` when `M` is continuous at
`(α, β)` and has full column rank at `(α, β)`. -/
theorem continuousAt_sigmaRMDPDEMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {r : ℕ} {M : ℝ × ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_cont : ContinuousAt M (α, β)) (hM_inj : Function.Injective (M (α, β)).mulVec) :
    ContinuousAt (fun p : ℝ × ℝ ↦ sigmaRMDPDEMat τ p.1 p.2 (M p)) (α, β) := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have hP := continuousAt_PMat hα hβ hτ hmom1 hM_cont hM_inj
  have hK := continuousAt_KMat_local hα hβ hτ hmom
  simpa only [sigmaRMDPDEMat_def] using
    continuousAt_matrix_mul (continuousAt_matrix_mul hP hK) hP

/-- Continuity of `p ↦ sigmaRaoMat τ p.1 p.2 (M p)` at `(α, β)` when `M` is continuous at `(α, β)`
and has full column rank at `(α, β)`. -/
theorem continuousAt_sigmaRaoMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {r : ℕ} {M : ℝ × ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_cont : ContinuousAt M (α, β)) (hM_inj : Function.Injective (M (α, β)).mulVec) :
    ContinuousAt (fun p : ℝ × ℝ ↦ sigmaRaoMat τ p.1 p.2 (M p)) (α, β) := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have hQ := continuousAt_QMat hα hβ hτ hmom1 hM_cont hM_inj
  have hQt : ContinuousAt (fun p : ℝ × ℝ ↦ (QMat τ p.1 p.2 (M p)).transpose) (α, β) :=
    continuous_id.matrix_transpose.continuousAt.comp hQ
  have hK := continuousAt_KMat_local hα hβ hτ hmom
  simpa only [sigmaRaoMat_def] using
    continuousAt_matrix_mul (continuousAt_matrix_mul hQt hK) hQ

/-! ### 2. Composite-Null Rao-Type Test Statistic and Reductions -/

/-- Repaired composite-null Rao-type test statistic (Section 4.2, lines 938–946, with `KMat` inside
`sigmaRaoMat = Qᵀ K Q`):
$R_n(\tilde{\theta}_\tau) = n (Q_\tau^T U_\tau)^T (Q_\tau^T K_\tau Q_\tau)^{-1} (Q_\tau^T U_\tau)$.
-/
def raoCompositeStat (τ : ℝ) {r : ℕ} (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) {n : ℕ}
    (X : Fin n → ℝ) (α_tilde β_tilde : ℝ) : ℝ :=
  (n : ℝ) * ProbabilityTheory.mahalanobisForm
    (sigmaRaoMat τ α_tilde β_tilde (M α_tilde β_tilde))
    ((QMat τ α_tilde β_tilde (M α_tilde β_tilde)).transpose.toEuclideanLin
      (dpdScoreAvgVec τ α_tilde β_tilde X))

/-- Definitional unfolding of `raoCompositeStat`. -/
theorem raoCompositeStat_def (τ : ℝ) {r : ℕ} (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) {n : ℕ}
    (X : Fin n → ℝ) (α_tilde β_tilde : ℝ) :
    raoCompositeStat τ M X α_tilde β_tilde =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm
        (sigmaRaoMat τ α_tilde β_tilde (M α_tilde β_tilde))
        ((QMat τ α_tilde β_tilde (M α_tilde β_tilde)).transpose.toEuclideanLin
          (dpdScoreAvgVec τ α_tilde β_tilde X)) := by rfl

/-- For `r = 2` and `M = fun _ _ ↦ 1`, `raoCompositeStat` reduces to `raoSimpleJointStat`. -/
theorem raoCompositeStat_eq_simple_of_one {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) {n : ℕ} (X : Fin n → ℝ) :
    raoCompositeStat τ (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) X α β =
      raoSimpleJointStat τ α β X := by
  rw [raoCompositeStat_def, raoSimpleJointStat_def, QMat_one_eq_one hα hβ hτ hmom,
    sigmaRaoMat_one_eq_KMat hα hβ hτ hmom, Matrix.transpose_one]
  simp

/-- Classical Rao reduction at `τ = 0`: when the restricted MLE score satisfies the Lagrange
multiplier condition `dpdScoreAvgVec 0 α β X = (M α β).toEuclideanLin v`, `raoCompositeStat`
equals the classical score form `n * mahalanobisForm (JMat 0 α β) (dpdScoreAvgVec 0 α β X)`. -/
theorem raoCompositeStat_eq_classical_at_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {r : ℕ}
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) (hM : Function.Injective (M α β).mulVec) {n : ℕ}
    (X : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin r))
    (hscore : dpdScoreAvgVec 0 α β X = (M α β).toEuclideanLin v) :
    raoCompositeStat 0 M X α β =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm (JMat 0 α β) (dpdScoreAvgVec 0 α β X) := by
  have hmom0 := dpdMomentCondition_zero β
  have hJinv : ((JMat 0 α β)⁻¹).IsSymm := (isSymm_JMat 0 α β).inv
  have hA := posDef_M_transpose_inv_J_mul_M hα hβ le_rfl hmom0 hM
  have huA : IsUnit ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β).det :=
    isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have huJ : IsUnit (JMat 0 α β).det :=
    isUnit_iff_ne_zero.mpr (posDef_JMat hα hβ le_rfl hmom0).det_pos.ne'
  have hAsymm : ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hsig_eq : sigmaRaoMat 0 α β (M α β) =
      ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β)⁻¹ := by
    rw [sigmaRaoMat_def, KMat_zero, QMat_def, Matrix.transpose_mul, Matrix.transpose_mul,
      hJinv.eq, hAsymm.inv.eq]
    calc
      ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β)⁻¹ * ((M α β).transpose * (JMat 0 α β)⁻¹) *
          JMat 0 α β * ((JMat 0 α β)⁻¹ * M α β * ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β)⁻¹)
          = ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β)⁻¹ * (M α β).transpose *
              ((JMat 0 α β)⁻¹ * JMat 0 α β) * (JMat 0 α β)⁻¹ * M α β *
              ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β)⁻¹ *
            ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β) *
            ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ huJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ huA, Matrix.one_mul]
  have hQMu : (QMat 0 α β (M α β)).transpose.toEuclideanLin (dpdScoreAvgVec 0 α β X) = v := by
    rw [hscore]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      QMat_transpose_mul_M_eq_one hα hβ le_rfl hmom0 hM, Matrix.one_mulVec, WithLp.toLp_ofLp]
  rw [raoCompositeStat_def, hQMu, hsig_eq, ProbabilityTheory.mahalanobisForm_def,
    Matrix.nonsing_inv_nonsing_inv _ huA, hscore, ProbabilityTheory.mahalanobisForm_def]
  congr 1
  have h1 : ⟪v, ((M α β).transpose * (JMat 0 α β)⁻¹ * M α β).toEuclideanLin v⟫ =
      ⟪(M α β).toEuclideanLin v, (JMat 0 α β)⁻¹.toEuclideanLin ((M α β).toEuclideanLin v)⟫ := by
    rw [Matrix.mul_assoc, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      ← Matrix.toEuclideanLin, ← Matrix.toEuclideanLin,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  exact h1

/-! ### 3. Section 4.2 Statement-Discrepancy Counterexamples -/

/-- Literal displayed formula for $R_n(\tilde{\theta}_\tau)$ in Section 4.2 (line 941) of
`TestWaldLL.tex`, placing `(KMat)⁻¹` instead of `KMat` inside
the outer matrix inverse `[Qᵀ K⁻¹ Q]⁻¹`. -/
def raoCompositePaper (τ : ℝ) {r : ℕ} (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) {n : ℕ}
    (X : Fin n → ℝ) (α_tilde β_tilde : ℝ) : ℝ :=
  (n : ℝ) * ProbabilityTheory.mahalanobisForm
    ((QMat τ α_tilde β_tilde (M α_tilde β_tilde)).transpose *
      (KMat τ α_tilde β_tilde)⁻¹ * QMat τ α_tilde β_tilde (M α_tilde β_tilde))
    ((QMat τ α_tilde β_tilde (M α_tilde β_tilde)).transpose.toEuclideanLin
      (dpdScoreAvgVec τ α_tilde β_tilde X))

/-- Definitional unfolding of `raoCompositePaper`. -/
theorem raoCompositePaper_def (τ : ℝ) {r : ℕ} (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) {n : ℕ}
    (X : Fin n → ℝ) (α_tilde β_tilde : ℝ) :
    raoCompositePaper τ M X α_tilde β_tilde =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm
        ((QMat τ α_tilde β_tilde (M α_tilde β_tilde)).transpose *
          (KMat τ α_tilde β_tilde)⁻¹ * QMat τ α_tilde β_tilde (M α_tilde β_tilde))
        ((QMat τ α_tilde β_tilde (M α_tilde β_tilde)).transpose.toEuclideanLin
          (dpdScoreAvgVec τ α_tilde β_tilde X)) := by rfl

/-- For `r = 2` and `M = fun _ _ ↦ 1`, the literal printed composite Rao statistic
`raoCompositePaper` coincides with the un-inverted simple-null form `raoSimpleJointPaper`. -/
theorem raoCompositePaper_eq_raoSimpleJointPaper_of_one {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β (2 * τ)) {n : ℕ} (X : Fin n → ℝ) :
    raoCompositePaper τ (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) X α β =
      raoSimpleJointPaper τ α β X := by
  have hmom1 := dpdMomentCondition_of_le hβ hτ (by linarith) hmom
  have huK : IsUnit (KMat τ α β).det :=
    isUnit_iff_ne_zero.mpr (posDef_KMat hα hβ hτ hmom).det_pos.ne'
  rw [raoCompositePaper_def, raoSimpleJointPaper_def, QMat_one_eq_one hα hβ hτ hmom1,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    ProbabilityTheory.mahalanobisForm_eq_matrixQuadForm_inv,
    Matrix.nonsing_inv_nonsing_inv _ huK]
  simp

/-- At `(α₀, β₀, τ) = (1, 5, 0)` with `r = 2`, `M = fun _ _ ↦ 1`, and constant restricted
estimator `!₂[1, 5]`, the literal printed composite Rao statistic `raoCompositePaper` does not
converge in distribution to `chiSquaredMeasure 2`. -/
theorem not_tendstoInDistribution_raoCompositePaper_chiSquared_two {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.logLogisticMeasure 1 5) P)
    {W : Ω' → ℝ} (hW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure 2) P') :
    ¬ MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ raoCompositePaper 0 (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun i : Fin n ↦ X (i : ℕ) ω) ((!₂[(1 : ℝ), 5]) 0) ((!₂[(1 : ℝ), 5]) 1))
      Filter.atTop W (fun _ ↦ P) P' := by
  have hmom0 : dpdMomentCondition 5 (2 * 0) := by rw [mul_zero]; exact dpdMomentCondition_zero 5
  have hpt : (fun (n : ℕ) ω ↦ raoCompositePaper 0 (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun i : Fin n ↦ X (i : ℕ) ω) ((!₂[(1 : ℝ), 5]) 0) ((!₂[(1 : ℝ), 5]) 1)) =
      fun (n : ℕ) ω ↦ raoSimpleJointPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω) := by
    ext n ω
    change raoCompositePaper 0 (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun i : Fin n ↦ X (i : ℕ) ω) 1 5 = raoSimpleJointPaper 0 1 5 (fun i : Fin n ↦ X (i : ℕ) ω)
    exact raoCompositePaper_eq_raoSimpleJointPaper_of_one one_pos (by norm_num) le_rfl hmom0 _
  rw [hpt]
  exact not_tendstoInDistribution_raoSimpleJointPaper_chiSquared_two hindep hX hW

/-- Rank degeneracy of the restricted-score asymptotic covariance under a scalar composite null
(`r = 1`): for any `M : Matrix (Fin 2) (Fin 1) ℝ`, the projected score covariance
`(M * QMatᵀ) * KMat * (M * QMatᵀ)ᵀ` has determinant `0`, hence differs from `KMat τ α₀ β₀`
(which has strictly positive determinant), refuting the claim in Section 4.2 (line 933) that
$\sqrt{n} U_\tau(\tilde{\theta}_\tau)$ has asymptotic covariance $K_\tau(\theta_0)$. -/
theorem det_restricted_score_cov_zero_of_fin_one {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ)) (M : Matrix (Fin 2) (Fin 1) ℝ) :
    ((M * (QMat τ α₀ β₀ M).transpose) * KMat τ α₀ β₀ *
        (M * (QMat τ α₀ β₀ M).transpose).transpose).det = 0 ∧
      (M * (QMat τ α₀ β₀ M).transpose) * KMat τ α₀ β₀ *
        (M * (QMat τ α₀ β₀ M).transpose).transpose ≠ KMat τ α₀ β₀ := by
  have hdet_MQ : (M * (QMat τ α₀ β₀ M).transpose).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [Matrix.mul_apply]
    ring
  have hdet0 : ((M * (QMat τ α₀ β₀ M).transpose) * KMat τ α₀ β₀ *
      (M * (QMat τ α₀ β₀ M).transpose).transpose).det = 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, hdet_MQ, zero_mul, zero_mul]
  refine ⟨hdet0, fun heq ↦ ?_⟩
  have hpos := (posDef_KMat hα₀ hβ₀ hτ hmom).det_pos
  rw [← heq, hdet0] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2503_14447

end
