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
public import Papers.arxiv_2503_14447.InformationMatrices

/-!
# Composite-Null Wald Covariance Matrix, Test Statistics, and Borel Measurability

This module defines the composite-null Wald asymptotic covariance matrix, test statistics, classical
and simple-null reductions, and Borel measurability infrastructure for Section 3.2 of
`TestWaldLL.tex`:
1. `waldCompositeCovMat` ($\Sigma(\alpha, \beta) = M^T \Sigma_\tau(\alpha, \beta) M$), symmetry,
   strict positive definiteness for full-column-rank $M$, and continuity in $(\alpha, \beta)$.
2. `waldCompositeStat` ($W_n(\hat{\theta}_\tau)$) and `waldCompositeNullCovStat` (the
   null-evaluated plug-in covariance variant), their equivalence with
   `ProbabilityTheory.compositeWaldStat`, and reductions to the classical $\tau = 0$ Fisher Wald
   statistic and the simple-null joint, scale, and shape statistics.
3. Borel measurability of `JMat`, `KMat`, `sigmaMat`, `waldCompositeCovMat`,
   `ProbabilityTheory.mahalanobisForm`, and `waldCompositeStat`.

## Main declarations

- **Composite-null covariance & statistics**: `waldCompositeCovMat`,
  `isSymm_waldCompositeCovMat`, `posDef_waldCompositeCovMat`, `continuousAt_waldCompositeCovMat`,
  `waldCompositeStat`, `waldCompositeNullCovStat`, `waldCompositeStat_eq_compositeWaldStat`,
  `waldCompositeNullCovStat_eq_compositeWaldStat`.
- **Classical `τ = 0` & simple-null reductions**: `waldCompositeCovMat_zero`,
  `waldCompositeStat_zero`, `waldCompositeCovMat_one`, `waldCompositeStat_joint_simple`,
  `waldCompositeStat_scale_simple`, `waldCompositeStat_shape_simple`.
- **Borel measurability**: `measurable_matrix_inv_entry`, `measurable_JMat_entry`,
  `measurable_KMat_entry`, `measurable_sigmaMat_entry`, `measurable_waldCompositeCovMat_entry`,
  `measurable_mahalanobisForm_pair`, `measurable_waldCompositeStat`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 3.2,
  lines 456–520, eqs. `\label{W.Null}`–`\label{W1.5_2}`, Definition 2 / eq. `\label{W1.6}`, and
  line 513 remark).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace Matrix MatrixOrder NNReal

/-! ### 1. Composite-Null Wald Covariance Matrix and Test Statistics -/

/-- Asymptotic covariance matrix $\Sigma(\alpha, \beta) = M^T \Sigma_\tau(\alpha, \beta) M$
of $\sqrt{n}\,m(\hat{\alpha}_\tau, \hat{\beta}_\tau)$ for constraint Jacobian
$M \in \mathbb{R}^{2 \times r}$ (Section 3.2, Definition 2, eq. `W1.6`). -/
def waldCompositeCovMat (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  M.transpose * sigmaMat τ α β * M

/-- Definitional unfolding of `waldCompositeCovMat`. -/
theorem waldCompositeCovMat_def (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    waldCompositeCovMat τ α β M = M.transpose * sigmaMat τ α β * M := by rfl

/-- `waldCompositeCovMat τ α β M` is symmetric for every `τ, α, β : ℝ` and `M`. -/
theorem isSymm_waldCompositeCovMat (τ α β : ℝ) {r : ℕ} (M : Matrix (Fin 2) (Fin r) ℝ) :
    (waldCompositeCovMat τ α β M).IsSymm := by
  rw [waldCompositeCovMat_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_sigmaMat τ α β).eq, Matrix.mul_assoc]

/-- For full-column-rank `M : Matrix (Fin 2) (Fin r) ℝ`, `waldCompositeCovMat τ α β M` is
strictly positive definite. -/
theorem posDef_waldCompositeCovMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {r : ℕ} {M : Matrix (Fin 2) (Fin r) ℝ}
    (hM : Function.Injective M.mulVec) :
    (waldCompositeCovMat τ α β M).PosDef := by
  have hS := posDef_sigmaMat hα hβ hτ hmom
  simpa only [waldCompositeCovMat_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.conjTranspose_mul_mul_same hM

private lemma isOpen_param_moment (τ : ℝ) :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ 0 < 1 + τ - τ / p.2} := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + τ - τ / p.2) {p : ℝ × ℝ | 0 < p.2} := by
      intro p hp
      exact (show ContinuousAt (fun q : ℝ × ℝ ↦ 1 + τ - τ / q.2) p by
        fun_prop (disch := exact hp.ne')).continuousWithinAt
    exact hcont.isOpen_inter_preimage h2 isOpen_Ioi
  have heq : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ dpdMomentCondition p.2 τ} =
      {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.2 ∧ 0 < 1 + τ - τ / p.2} := by
    ext p; simp [dpdMomentCondition_iff]
  rw [heq]
  exact h1.inter h3

private lemma continuousAt_matrix_mul {X : Type*} [TopologicalSpace X] {l m n : Type*}
    [Fintype m] {f : X → Matrix l m ℝ} {g : X → Matrix m n ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ f y * g y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hf.prodMk hg)

private lemma continuousAt_sigmaMat_local {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ sigmaMat τ p.1 p.2) (α, β) :=
  (continuousOn_sigmaMat hτ).continuousAt ((isOpen_param_moment (2 * τ)).mem_nhds ⟨hα, hβ, hmom⟩)

/-- Continuity of `p ↦ waldCompositeCovMat τ p.1 p.2 (M p.1 p.2)` at `(α, β)` when `M` is
continuous at `(α, β)`. -/
theorem continuousAt_waldCompositeCovMat {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β (2 * τ)) {r : ℕ} {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α, β)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ waldCompositeCovMat τ p.1 p.2 (M p.1 p.2)) (α, β) := by
  have hMt : ContinuousAt (fun p : ℝ × ℝ ↦ (M p.1 p.2).transpose) (α, β) :=
    continuous_id.matrix_transpose.continuousAt.comp hM_cont
  have hS := continuousAt_sigmaMat_local hα hβ hτ hmom
  simpa only [waldCompositeCovMat_def] using
    continuousAt_matrix_mul (continuousAt_matrix_mul hMt hS) hM_cont

/-- Generalized composite-null Wald-type test statistic based on the MDPDE
$\hat{\theta}_\tau = (\hat{\alpha}_\tau, \hat{\beta}_\tau)$ (Section 3.2, Definition 2, eq. `W1.6`):
$W_n(\hat{\theta}_\tau) = n\, m(\hat{\theta}_\tau)^T \Sigma(\hat{\theta}_\tau)^{-1}
m(\hat{\theta}_\tau)$. -/
def waldCompositeStat (τ : ℝ) {r : ℕ}
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r))
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) (n : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n : ℝ) * ProbabilityTheory.mahalanobisForm
    (waldCompositeCovMat τ (θ_hat 0) (θ_hat 1) (M (θ_hat 0) (θ_hat 1))) (m θ_hat)

/-- Definitional unfolding of `waldCompositeStat`. -/
theorem waldCompositeStat_def (τ : ℝ) {r : ℕ}
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r))
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) (n : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    waldCompositeStat τ m M n θ_hat =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm
        (waldCompositeCovMat τ (θ_hat 0) (θ_hat 1) (M (θ_hat 0) (θ_hat 1))) (m θ_hat) := by rfl

/-- Null-evaluated plug-in covariance variant of the composite-null Wald-type test statistic
(Section 3.2, line 513 remark), evaluating $\Sigma(\alpha_0, \beta_0)$ at $(\alpha_0, \beta_0)$
rather than at the MDPDE $\hat{\theta}_\tau$. -/
def waldCompositeNullCovStat (τ α₀ β₀ : ℝ) {r : ℕ}
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r))
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) (n : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (n : ℝ) * ProbabilityTheory.mahalanobisForm
    (waldCompositeCovMat τ α₀ β₀ (M α₀ β₀)) (m θ_hat)

/-- Definitional unfolding of `waldCompositeNullCovStat`. -/
theorem waldCompositeNullCovStat_def (τ α₀ β₀ : ℝ) {r : ℕ}
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r))
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) (n : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    waldCompositeNullCovStat τ α₀ β₀ m M n θ_hat =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm
        (waldCompositeCovMat τ α₀ β₀ (M α₀ β₀)) (m θ_hat) := by rfl

/-- Under `m !₂[α₀, β₀] = 0`, `waldCompositeStat` matches `ProbabilityTheory.compositeWaldStat`
at rate `√n` with estimated covariance matrix `waldCompositeCovMat τ (θ_hat 0) (θ_hat 1) ...`. -/
theorem waldCompositeStat_eq_compositeWaldStat {Ω : Type*} (τ α₀ β₀ : ℝ) {r : ℕ}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)} (hnull : m !₂[α₀, β₀] = 0)
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) (n : ℕ)
    (θ_hat : Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    waldCompositeStat τ m M n (θ_hat ω) =
      ProbabilityTheory.compositeWaldStat √(n : ℝ) m !₂[α₀, β₀] θ_hat
        (fun ω' ↦ waldCompositeCovMat τ (θ_hat ω' 0) (θ_hat ω' 1)
          (M (θ_hat ω' 0) (θ_hat ω' 1))) ω := by
  rw [waldCompositeStat_def, ProbabilityTheory.compositeWaldStat_eq_mahalanobisForm,
    hnull, sub_zero, ProbabilityTheory.mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Under `m !₂[α₀, β₀] = 0`, `waldCompositeNullCovStat` matches
`ProbabilityTheory.compositeWaldStat` at rate `√n` with constant covariance matrix
`waldCompositeCovMat τ α₀ β₀ (M α₀ β₀)`. -/
theorem waldCompositeNullCovStat_eq_compositeWaldStat {Ω : Type*} (τ α₀ β₀ : ℝ) {r : ℕ}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)} (hnull : m !₂[α₀, β₀] = 0)
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) (n : ℕ)
    (θ_hat : Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    waldCompositeNullCovStat τ α₀ β₀ m M n (θ_hat ω) =
      ProbabilityTheory.compositeWaldStat √(n : ℝ) m !₂[α₀, β₀] θ_hat
        (fun _ ↦ waldCompositeCovMat τ α₀ β₀ (M α₀ β₀)) ω := by
  rw [waldCompositeNullCovStat_def, ProbabilityTheory.compositeWaldStat_eq_mahalanobisForm,
    hnull, sub_zero, ProbabilityTheory.mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg n)]

/-! ### 2. Classical `τ = 0` and Simple-Null Reductions -/

/-- At `τ = 0`, `waldCompositeCovMat 0 α β M` reduces to `Mᵀ * (JMat 0 α β)⁻¹ * M`. -/
theorem waldCompositeCovMat_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {r : ℕ}
    (M : Matrix (Fin 2) (Fin r) ℝ) :
    waldCompositeCovMat 0 α β M = M.transpose * (JMat 0 α β)⁻¹ * M := by
  rw [waldCompositeCovMat_def, sigmaMat_zero hα hβ]

/-- At `τ = 0`, `waldCompositeStat 0` reduces to the classical Fisher-information composite Wald
statistic `n * mahalanobisForm (Mᵀ * (JMat 0)⁻¹ * M) (m θ_hat)`. -/
theorem waldCompositeStat_zero {r : ℕ}
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r))
    (M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ) (n : ℕ)
    {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ_hat 0) (hθ1 : 0 < θ_hat 1) :
    waldCompositeStat 0 m M n θ_hat =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm
        ((M (θ_hat 0) (θ_hat 1)).transpose * (JMat 0 (θ_hat 0) (θ_hat 1))⁻¹ *
          M (θ_hat 0) (θ_hat 1)) (m θ_hat) := by
  rw [waldCompositeStat_def, waldCompositeCovMat_zero hθ0 hθ1]

/-- For `r = 2` and `M = 1`, `waldCompositeCovMat τ α β 1 = sigmaMat τ α β`. -/
theorem waldCompositeCovMat_one (τ α β : ℝ) :
    waldCompositeCovMat τ α β (1 : Matrix (Fin 2) (Fin 2) ℝ) = sigmaMat τ α β := by
  rw [waldCompositeCovMat_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Joint simple-null specialization (`r = 2`, `m θ = θ - !₂[α₀, β₀]`, `M = fun _ _ ↦ 1`):
`waldCompositeStat` reduces to `n * mahalanobisForm (sigmaMat τ (θ_hat 0) (θ_hat 1)) (θ_hat - θ₀)`.
-/
theorem waldCompositeStat_joint_simple (τ α₀ β₀ : ℝ) (n : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    waldCompositeStat τ (fun θ ↦ θ - !₂[α₀, β₀])
        (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) n θ_hat =
      (n : ℝ) * ProbabilityTheory.mahalanobisForm
        (sigmaMat τ (θ_hat 0) (θ_hat 1)) (θ_hat - !₂[α₀, β₀]) := by
  rw [waldCompositeStat_def, waldCompositeCovMat_one]

private lemma mahalanobisForm_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A 0 0 ≠ 0)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ProbabilityTheory.mahalanobisForm A x = (x 0) ^ 2 / A 0 0 := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(A 0 0)⁻¹]]
  have hAB : A * B = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [B, Matrix.mul_apply, mul_inv_cancel₀ hA]
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  rw [ProbabilityTheory.mahalanobisForm_def, hinv]
  simp only [B, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, div_eq_mul_inv]
  ring

/-- Scale simple-null specialization (`r = 1`, `m θ = !₂[θ 0 - α₀]`,
`M = fun _ _ ↦ Matrix.of ![![1], ![0]]`): `waldCompositeStat` reduces to
`n * (θ_hat 0 - α₀) ^ 2 / sigmaMat τ (θ_hat 0) (θ_hat 1) 0 0`. -/
theorem waldCompositeStat_scale_simple {τ α₀ : ℝ} (hτ : 0 ≤ τ) (n : ℕ)
    {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ_hat 0) (hθ1 : 0 < θ_hat 1)
    (hmom : dpdMomentCondition (θ_hat 1) (2 * τ)) :
    waldCompositeStat τ (fun θ ↦ !₂[θ 0 - α₀])
        (fun _ _ ↦ Matrix.of ![![(1 : ℝ)], ![0]]) n θ_hat =
      (n : ℝ) * (θ_hat 0 - α₀) ^ 2 / sigmaMat τ (θ_hat 0) (θ_hat 1) 0 0 := by
  have hcov : waldCompositeCovMat τ (θ_hat 0) (θ_hat 1) (Matrix.of ![![(1 : ℝ)], ![0]]) =
      Matrix.of ![![sigmaMat τ (θ_hat 0) (θ_hat 1) 0 0]] := by
    ext i j; fin_cases i; fin_cases j
    simp [waldCompositeCovMat_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hpos : 0 < sigmaMat τ (θ_hat 0) (θ_hat 1) 0 0 := by
    simpa using (posDef_sigmaMat hθ0 hθ1 hτ hmom).diag_pos (i := 0)
  rw [waldCompositeStat_def, hcov, mahalanobisForm_fin_one (by simpa using hpos.ne')]
  simp [mul_div_assoc]

/-- Shape simple-null specialization (`r = 1`, `m θ = !₂[θ 1 - β₀]`,
`M = fun _ _ ↦ Matrix.of ![![0], ![1]]`): `waldCompositeStat` reduces to
`n * (θ_hat 1 - β₀) ^ 2 / sigmaMat τ (θ_hat 0) (θ_hat 1) 1 1`. -/
theorem waldCompositeStat_shape_simple {τ β₀ : ℝ} (hτ : 0 ≤ τ) (n : ℕ)
    {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ_hat 0) (hθ1 : 0 < θ_hat 1)
    (hmom : dpdMomentCondition (θ_hat 1) (2 * τ)) :
    waldCompositeStat τ (fun θ ↦ !₂[θ 1 - β₀])
        (fun _ _ ↦ Matrix.of ![![(0 : ℝ)], ![1]]) n θ_hat =
      (n : ℝ) * (θ_hat 1 - β₀) ^ 2 / sigmaMat τ (θ_hat 0) (θ_hat 1) 1 1 := by
  have hcov : waldCompositeCovMat τ (θ_hat 0) (θ_hat 1) (Matrix.of ![![(0 : ℝ)], ![1]]) =
      Matrix.of ![![sigmaMat τ (θ_hat 0) (θ_hat 1) 1 1]] := by
    ext i j; fin_cases i; fin_cases j
    simp [waldCompositeCovMat_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hpos : 0 < sigmaMat τ (θ_hat 0) (θ_hat 1) 1 1 := by
    simpa using (posDef_sigmaMat hθ0 hθ1 hτ hmom).diag_pos (i := 1)
  rw [waldCompositeStat_def, hcov, mahalanobisForm_fin_one (by simpa using hpos.ne')]
  simp [mul_div_assoc]

/-! ### 3. Measurability of DPD Matrices and Composite-Null Test Statistics -/

private lemma measurable_polygamma (m : ℕ) : Measurable (Real.polygamma m) := by
  refine measurable_of_countable_not_continuousAt (Set.Countable.mono ?_
    (Set.countable_range fun k : ℕ ↦ -(k : ℝ)))
  intro x hx; by_contra hrange
  exact hx (Real.differentiableAt_polygamma m (x := x)
    fun k hk ↦ hrange ⟨k, by linarith⟩).continuousAt

private lemma measurable_digamma : Measurable Real.digamma := by
  simpa only [funext Real.polygamma_zero] using measurable_polygamma 0

private lemma measurable_beta_pair :
    Measurable (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta p.1 p.2) =
      fun p : ℝ × ℝ ↦ Real.Gamma p.1 * Real.Gamma p.2 / Real.Gamma (p.1 + p.2) := by
    ext p; rfl
  rw [heq]
  exact ((Real.measurable_Gamma.comp measurable_fst).mul
    (Real.measurable_Gamma.comp measurable_snd)).div
    (Real.measurable_Gamma.comp (measurable_fst.add measurable_snd))

private lemma measurable_llBetaP (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ llBetaP p.2 τ) := by
  simp only [llBetaP_def]
  exact (((measurable_snd.mul measurable_const).add measurable_const).add measurable_snd).div
    measurable_snd

private lemma measurable_llBetaQ (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ llBetaQ p.2 τ) := by
  simp only [llBetaQ_def]
  exact (((measurable_snd.mul measurable_const).sub measurable_const).add measurable_snd).div
    measurable_snd

private lemma measurable_beta_shift (τ dp dq : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.beta (llBetaP p.2 τ + dp) (llBetaQ p.2 τ + dq)) :=
  measurable_beta_pair.comp (((measurable_llBetaP τ).add measurable_const).prodMk
    ((measurable_llBetaQ τ).add measurable_const))

private lemma measurable_digamma_P (τ d : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ Real.digamma (llBetaP p.2 τ + d)) :=
  measurable_digamma.comp ((measurable_llBetaP τ).add measurable_const)

private lemma measurable_digamma_Q (τ d : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ Real.digamma (llBetaQ p.2 τ + d)) :=
  measurable_digamma.comp ((measurable_llBetaQ τ).add measurable_const)

private lemma measurable_trigamma_P (τ d : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ Real.polygamma 1 (llBetaP p.2 τ + d)) :=
  (measurable_polygamma 1).comp ((measurable_llBetaP τ).add measurable_const)

private lemma measurable_trigamma_Q (τ d : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ Real.polygamma 1 (llBetaQ p.2 τ + d)) :=
  (measurable_polygamma 1).comp ((measurable_llBetaQ τ).add measurable_const)

private lemma measurable_pow_ratio (a b : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ p.2 ^ a / p.1 ^ b) :=
  (measurable_snd.pow measurable_const).div (measurable_fst.pow measurable_const)

private lemma measurable_N_lin (τ c dq : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      c * (p.2 ^ (τ - 2) / p.1 ^ τ) *
        ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ + dq) *
        (Real.digamma (llBetaQ p.2 τ + dq) - Real.digamma (llBetaP p.2 τ))) := by
  have hpow := measurable_pow_ratio (τ - 2) τ
  have hb : Measurable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ + dq)) := by
    simpa only [add_zero] using measurable_beta_shift τ 0 dq
  have hdq := measurable_digamma_Q τ dq
  have hdp : Measurable (fun p : ℝ × ℝ ↦ Real.digamma (llBetaP p.2 τ)) := by
    simpa only [add_zero] using measurable_digamma_P τ 0
  fun_prop

private lemma measurable_N_quad (τ c dq : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      c * (p.2 ^ (τ - 2) / p.1 ^ τ) *
        ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ + dq) *
        ((Real.digamma (llBetaQ p.2 τ + dq) - Real.digamma (llBetaP p.2 τ)) ^ 2 +
          Real.polygamma 1 (llBetaQ p.2 τ + dq) + Real.polygamma 1 (llBetaP p.2 τ))) := by
  have hpow := measurable_pow_ratio (τ - 2) τ
  have hb : Measurable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ + dq)) := by
    simpa only [add_zero] using measurable_beta_shift τ 0 dq
  have hdq := measurable_digamma_Q τ dq
  have hdp : Measurable (fun p : ℝ × ℝ ↦ Real.digamma (llBetaP p.2 τ)) := by
    simpa only [add_zero] using measurable_digamma_P τ 0
  have htq := measurable_trigamma_Q τ dq
  have htp : Measurable (fun p : ℝ × ℝ ↦ Real.polygamma 1 (llBetaP p.2 τ)) := by
    simpa only [add_zero] using measurable_trigamma_P τ 0
  fun_prop

private lemma measurable_B_pure (τ c dp dq : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      c * (p.2 ^ τ / p.1 ^ (τ + 1)) *
        ProbabilityTheory.beta (llBetaP p.2 τ + dp) (llBetaQ p.2 τ + dq)) := by
  have hpow := measurable_pow_ratio τ (τ + 1)
  have hb := measurable_beta_shift τ dp dq
  fun_prop

private lemma measurable_B_diff (τ c dp dq : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      c * (p.2 ^ τ / p.1 ^ (τ + 1)) *
        ProbabilityTheory.beta (llBetaP p.2 τ + dp) (llBetaQ p.2 τ + dq) *
        (Real.digamma (llBetaQ p.2 τ + dq) - Real.digamma (llBetaP p.2 τ + dp))) := by
  have hbp := measurable_B_pure τ c dp dq
  have hdq := measurable_digamma_Q τ dq
  have hdp := measurable_digamma_P τ dp
  fun_prop

private lemma measurable_J11 (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ J11 τ p.1 p.2) := by
  simp only [J11_def]
  have hb : Measurable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ)) := by
    simpa only [add_zero] using measurable_beta_shift τ 0 0
  fun_prop

private lemma measurable_J22 (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ J22 τ p.1 p.2) := by
  have hN1 : Measurable (fun p : ℝ × ℝ ↦ N1 τ p.1 p.2) := by
    simp only [N1_def]
    have hpow := measurable_pow_ratio (τ - 2) τ
    have hb : Measurable (fun p : ℝ × ℝ ↦
        ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ)) := by
      simpa only [add_zero] using measurable_beta_shift τ 0 0
    fun_prop
  have hN2 : Measurable (fun p : ℝ × ℝ ↦ N2 τ p.1 p.2) := by
    simpa only [N2_def, add_zero] using measurable_N_lin τ 2 0
  have hN3 : Measurable (fun p : ℝ × ℝ ↦ N3 τ p.1 p.2) := by
    simpa only [N3_def] using measurable_N_lin τ (-4) 1
  have hN4 : Measurable (fun p : ℝ × ℝ ↦ N4 τ p.1 p.2) := by
    simpa only [N4_def, add_zero, one_mul] using measurable_N_quad τ 1 0
  have hN5 : Measurable (fun p : ℝ × ℝ ↦ N5 τ p.1 p.2) := by
    simpa only [N5_def] using measurable_N_quad τ (-4) 1
  have hN6 : Measurable (fun p : ℝ × ℝ ↦ N6 τ p.1 p.2) := by
    simpa only [N6_def] using measurable_N_quad τ 4 2
  simp only [J22_def]
  fun_prop

private lemma measurable_J12 (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ J12 τ p.1 p.2) := by
  have hB1 : Measurable (fun p : ℝ × ℝ ↦ B1 τ p.1 p.2) := by
    simpa only [B1_def, add_zero, one_mul] using measurable_B_pure τ 1 0 0
  have hB2 : Measurable (fun p : ℝ × ℝ ↦ B2 τ p.1 p.2) := by
    simpa only [B2_def, add_zero, one_mul] using measurable_B_diff τ 1 0 0
  have hB3 : Measurable (fun p : ℝ × ℝ ↦ B3 τ p.1 p.2) := by
    simpa only [B3_def, add_zero] using measurable_B_diff τ (-2) 0 1
  have hB4 : Measurable (fun p : ℝ × ℝ ↦ B4 τ p.1 p.2) := by
    simpa only [B4_def, add_zero] using measurable_B_pure τ (-2) 1 0
  have hB5 : Measurable (fun p : ℝ × ℝ ↦ B5 τ p.1 p.2) := by
    simpa only [B5_def, add_zero] using measurable_B_diff τ (-2) 1 0
  have hB6 : Measurable (fun p : ℝ × ℝ ↦ B6 τ p.1 p.2) := by
    simpa only [B6_def] using measurable_B_diff τ 4 1 1
  simp only [J12_def]
  fun_prop

private lemma measurable_xiAlpha (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ xiAlpha τ p.1 p.2) := by
  simp only [xiAlpha_def]
  have hb : Measurable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ)) := by
    simpa only [add_zero] using measurable_beta_shift τ 0 0
  fun_prop

private lemma measurable_xiBeta (τ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ xiBeta τ p.1 p.2) := by
  simp only [xiBeta_def]
  have hpow := measurable_pow_ratio (τ - 1) τ
  have hb : Measurable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.beta (llBetaP p.2 τ) (llBetaQ p.2 τ)) := by
    simpa only [add_zero] using measurable_beta_shift τ 0 0
  have hdq : Measurable (fun p : ℝ × ℝ ↦ Real.digamma (llBetaQ p.2 τ)) := by
    simpa only [add_zero] using measurable_digamma_Q τ 0
  have hdp : Measurable (fun p : ℝ × ℝ ↦ Real.digamma (llBetaP p.2 τ)) := by
    simpa only [add_zero] using measurable_digamma_P τ 0
  fun_prop

/-- Entrywise Borel measurability of the matrix inverse map `A ↦ A⁻¹ j k`. -/
theorem measurable_matrix_inv_entry {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] (j k : I₀) :
    Measurable (fun A : Matrix I₀ I₀ ℝ ↦ A⁻¹ j k) := by
  have hadj : Continuous (fun A : Matrix I₀ I₀ ℝ ↦ A.adjugate j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp continuous_id.matrix_adjugate)
  have heq : (fun A : Matrix I₀ I₀ ℝ ↦ A⁻¹ j k) = fun A ↦ (A.det)⁻¹ * A.adjugate j k := by
    ext A; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  exact heq ▸ continuous_id.matrix_det.measurable.inv.mul hadj.measurable

/-- Entrywise measurability helper for matrix multiplication `f * g`. -/
theorem measurable_matrix_mul_entry {X : Type*} [MeasurableSpace X] {l m n : ℕ}
    {f : X → Matrix (Fin l) (Fin m) ℝ} {g : X → Matrix (Fin m) (Fin n) ℝ}
    (hf : ∀ i j, Measurable (fun x ↦ f x i j))
    (hg : ∀ i j, Measurable (fun x ↦ g x i j)) (i : Fin l) (k : Fin n) :
    Measurable (fun x ↦ (f x * g x) i k) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hf i j).mul (hg j k)

/-- Entrywise Borel measurability of `JMat τ`. -/
theorem measurable_JMat_entry (τ : ℝ) (i j : Fin 2) :
    Measurable (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2 i j) := by
  fin_cases i <;> fin_cases j
  · change Measurable (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2 0 0)
    simpa only [JMat_zero_zero] using measurable_J11 τ
  · change Measurable (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2 0 1)
    simpa only [JMat_zero_one] using measurable_J12 τ
  · change Measurable (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2 1 0)
    simpa only [JMat_one_zero] using measurable_J12 τ
  · change Measurable (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2 1 1)
    simpa only [JMat_one_one] using measurable_J22 τ

/-- Entrywise Borel measurability of `KMat τ`. -/
theorem measurable_KMat_entry (τ : ℝ) (i j : Fin 2) :
    Measurable (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2 i j) := by
  have h11 := measurable_J11 (2 * τ); have h12 := measurable_J12 (2 * τ)
  have h22 := measurable_J22 (2 * τ)
  have hxa := measurable_xiAlpha τ; have hxb := measurable_xiBeta τ
  fin_cases i <;> fin_cases j
  · change Measurable (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2 0 0)
    simp only [KMat_zero_zero, K11_def]; fun_prop
  · change Measurable (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2 0 1)
    simp only [KMat_zero_one, K12_def]; fun_prop
  · change Measurable (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2 1 0)
    simp only [KMat_one_zero, K12_def]; fun_prop
  · change Measurable (fun p : ℝ × ℝ ↦ KMat τ p.1 p.2 1 1)
    simp only [KMat_one_one, K22_def]; fun_prop

/-- Entrywise Borel measurability of `sigmaMat τ`. -/
theorem measurable_sigmaMat_entry (τ : ℝ) (i j : Fin 2) :
    Measurable (fun p : ℝ × ℝ ↦ sigmaMat τ p.1 p.2 i j) := by
  have hJ : Measurable (fun p : ℝ × ℝ ↦ JMat τ p.1 p.2) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ measurable_JMat_entry τ a b
  have hJinv : ∀ a b : Fin 2, Measurable (fun p : ℝ × ℝ ↦ (JMat τ p.1 p.2)⁻¹ a b) :=
    fun a b ↦ (measurable_matrix_inv_entry a b).comp hJ
  have hJK := measurable_matrix_mul_entry hJinv (measurable_KMat_entry τ)
  simpa only [sigmaMat_def] using measurable_matrix_mul_entry hJK hJinv i j

/-- Entrywise Borel measurability of `waldCompositeCovMat τ p.1 p.2 (M p.1 p.2)`. -/
theorem measurable_waldCompositeCovMat_entry (τ : ℝ) {r : ℕ}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2)) (j k : Fin r) :
    Measurable (fun p : ℝ × ℝ ↦ waldCompositeCovMat τ p.1 p.2 (M p.1 p.2) j k) := by
  have hMe : ∀ a b, Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2 a b) :=
    fun a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hM_meas)
  have hMt : ∀ a b, Measurable (fun p : ℝ × ℝ ↦ (M p.1 p.2).transpose a b) :=
    fun a b ↦ hMe b a
  have hMtS := measurable_matrix_mul_entry hMt (measurable_sigmaMat_entry τ)
  simpa only [waldCompositeCovMat_def] using measurable_matrix_mul_entry hMtS hMe j k

/-- Joint Borel measurability of `x ↦ ProbabilityTheory.mahalanobisForm (A x) (y x)` from
entrywise measurability of `A` and measurability of `y`. -/
theorem measurable_mahalanobisForm_of_meas {X : Type*} [MeasurableSpace X] {r : ℕ}
    {A : X → Matrix (Fin r) (Fin r) ℝ} (hA : ∀ j k, Measurable (fun x ↦ A x j k))
    {y : X → EuclideanSpace ℝ (Fin r)} (hy : Measurable y) :
    Measurable (fun x ↦ ProbabilityTheory.mahalanobisForm (A x) (y x)) := by
  have heq : (fun x ↦ ProbabilityTheory.mahalanobisForm (A x) (y x)) =
      fun x ↦ ∑ j : Fin r, ∑ k : Fin r, y x j * y x k * (A x)⁻¹ j k := by
    ext x
    simp only [ProbabilityTheory.mahalanobisForm_def, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  have hA_meas : Measurable A :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ hA a b
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hyj : Measurable (fun x ↦ y x j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) j).measurable.comp hy
  have hyk : Measurable (fun x ↦ y x k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k).measurable.comp hy
  have hAinv : Measurable (fun x ↦ (A x)⁻¹ j k) := (measurable_matrix_inv_entry j k).comp hA_meas
  exact (hyj.mul hyk).mul hAinv

/-- Joint Borel measurability of `ProbabilityTheory.mahalanobisForm` on `Matrix × EuclideanSpace`.
-/
theorem measurable_mahalanobisForm_pair {r : ℕ} :
    Measurable (fun p : Matrix (Fin r) (Fin r) ℝ × EuclideanSpace ℝ (Fin r) ↦
      ProbabilityTheory.mahalanobisForm p.1 p.2) :=
  measurable_mahalanobisForm_of_meas (fun j k ↦ by
    change Measurable ((fun A : Fin r → Fin r → ℝ ↦ A j k) ∘
      fun p : Matrix (Fin r) (Fin r) ℝ × EuclideanSpace ℝ (Fin r) ↦ (p.1 : Fin r → Fin r → ℝ))
    exact ((measurable_pi_apply k).comp (measurable_pi_apply j)).comp measurable_fst)
    measurable_snd

/-- Borel measurability of `waldCompositeStat τ m M n` as a function of `θ`. -/
theorem measurable_waldCompositeStat (τ : ℝ) {r : ℕ}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)} (hm_meas : Measurable m)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_meas : Measurable (fun p : ℝ × ℝ ↦ M p.1 p.2)) (n : ℕ) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ waldCompositeStat τ m M n θ) := by
  have hp : Measurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0, θ 1)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hcov_pair : Measurable (fun p : ℝ × ℝ ↦ waldCompositeCovMat τ p.1 p.2 (M p.1 p.2)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦
      measurable_waldCompositeCovMat_entry τ hM_meas j k
  have hcov := hcov_pair.comp hp
  have hm := measurable_mahalanobisForm_pair.comp (hcov.prodMk hm_meas)
  have hfn : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ waldCompositeStat τ m M n θ) =
      fun θ ↦ (n : ℝ) * (((fun p : Matrix (Fin r) (Fin r) ℝ × EuclideanSpace ℝ (Fin r) ↦
        ProbabilityTheory.mahalanobisForm p.1 p.2) ∘
        fun a ↦ (((fun p : ℝ × ℝ ↦ waldCompositeCovMat τ p.1 p.2 (M p.1 p.2)) ∘
          fun θ' : EuclideanSpace ℝ (Fin 2) ↦ (θ'.ofLp 0, θ'.ofLp 1)) a, m a)) θ) := by
    funext θ
    simp only [waldCompositeStat_def, Function.comp_apply]
  rw [hfn]
  exact measurable_const.mul hm

end Papers.arxiv_2503_14447

end
