module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Anning Yang, Chenyi Huang,
   Xinrong Li, Wanquan Liu, "Enhancing Unsupervised Feature Selection via Double Sparsity
   Constrained Optimization", arXiv:2501.00726 (v1), https://arxiv.org/abs/2501.00726v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Papers.arxiv_2501_00726.Defs
import PaperLib.Analysis.Matrix.MetricProjection
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact Penalty Reformulation and Stationarity Equivalence on the Stiefel Manifold

Formalization of the smooth exact penalty reformulation for the Stiefel-manifold subproblem
`\eqref{sub-x}`, Algorithm 2, and the global minimizer and first-order
stationarity equivalence theorems (`\cite[Theorem 3.1, Theorem 3.2]{xiao2022class}`, `\eqref{KKTX}`)
from *Enhancing Unsupervised Feature Selection via Double Sparsity Constrained Optimization*
(`arXiv:2501.00726v1`).

## Main declarations
- `Papers.arxiv_2501_00726.stiefelSubObj`, `gradStiefelSubObj`, `hasFDerivAt_stiefelSubObj`:
  smooth proximal subproblem objective and exact Fréchet derivative.
- `Papers.arxiv_2501_00726.symmMultiplier`, `exactPenaltyTerm`, `exactPenaltyObj`,
  `approxPenaltyGrad`: symmetric multiplier $\Lambda(X)$, exact penalty $g(X)$, penalized
  objective $h(X) = l(X) + g(X)$, and approximate gradient $D(X)$ (`\eqref{penc-x}`–`\eqref{dx}`).
- `Papers.arxiv_2501_00726.frobBall`, `projFrobBall`, `penCfStep`,
  `projFrobBall_isMetricProj`: Frobenius ball $\mathcal{B}_\rho$, closed-form metric projection
  $\mathcal{P}_{\mathcal{B}_\rho}$, and Algorithm 2 update.
- `Papers.arxiv_2501_00726.exists_stiefel_approx_of_card_le`: thin-SVD orthogonal projection
  bounds on $\|X - X_{\mathrm{orth}}\|_{\mathrm{F}}^2$ and
  $\|X(X^\top X - I_m) - 2(X - X_{\mathrm{orth}})\|_{\mathrm{F}}$.
- `Papers.arxiv_2501_00726.exactPenaltyObj_isMinOn_iff`,
  `Papers.arxiv_2501_00726.neg_frobeniusDual_mem_limitingNormalCone_stiefelSet_iff`,
  `Papers.arxiv_2501_00726.stiefel_stationarity_iff_exactPenalty_stationarity`,
  `Papers.arxiv_2501_00726.stiefel_stationarity_of_exactPenalty_stationarity`,
  `Papers.arxiv_2501_00726.stiefel_stationarity_of_exactPenalty_isLocalMinOn`,
  `Papers.arxiv_2501_00726.stiefel_stationarity_of_exactPenalty_isMinOn`: global minimizer
  equivalence between `\eqref{penc-x}` and `\eqref{sub-x}`, exact first-order KKT
  equivalence on $\mathcal{M}$, and local/global minimizer stationarity corollaries.

## Source correspondence
- Section 3.2.1 (`PR.tex:304-380`, `\eqref{penc-x}`–`\eqref{xk-2}`, Algorithm 2 `\label{pencf}`):
  exact penalty function $g(X)$, multiplier $\Lambda(X)$, approximate gradient $D(X)$, and ball
  projection step.
- Section 3.3 (`PR.tex:459-468`, `\eqref{SCA1}`): norm and Lipschitz bounds on $\mathcal{B}_\rho$.
- Appendix (`PR.tex:1555-1562`, `\eqref{KKTX}`): first-order KKT equivalence on $\mathcal{M}$ and
  global-minimizer stationarity transfer.

## Formalization Notes
In the Appendix (`PR.tex:1555-1562`), any stationary point $X^*$ of `\eqref{penc-x}` with
$\beta \ge \max\{2(\lambda_0+\lambda_1), 2m\lambda_2\}$ is claimed to solve `\eqref{sub-x}`'s
stationarity condition (implying $X^* \in \mathcal{M}$) without assuming $X^* \in \mathcal{M}$
or a proximity/second-order qualification. Without such a hypothesis, interior stationary
points such as $X^* = 0 \notin \mathcal{M}$ can satisfy both $D(X^*) = 0$ and $\nabla h(X^*) = 0$
for every $\beta \in \mathbb{R}$. This module proves the true `↔` first-order equivalence on
$\mathcal{M}$ (together with the local-minimizer implication on $\mathcal{M}$ and global-minimizer
implication without pre-assuming $X^* \in \mathcal{M}$); see `Papers.arxiv_2501_00726.Errata`
and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_00726

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Smooth Subproblem Objective, Multiplier Matrix, and Exact Penalty -/

section ExactPenaltyDefs

variable {d m n : ℕ}

/-- The smooth proximal objective of the Stiefel subproblem `\eqref{sub-x}`:
$l(X) = f(X, Y^k, Z^k) + \tau_1 \|X - X^k\|_{\mathrm{F}}^2$. -/
noncomputable def stiefelSubObj (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  dscofsPenaltyObj A μ₁ μ₂ X Y_cur Z_cur + τ₁ * ‖X - X_cur‖ ^ 2

/-- Definitional unfolding of `stiefelSubObj`. -/
theorem stiefelSubObj_def (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X : Matrix (Fin d) (Fin m) ℝ) :
    stiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X =
      dscofsPenaltyObj A μ₁ μ₂ X Y_cur Z_cur + τ₁ * ‖X - X_cur‖ ^ 2 := by
  unfold stiefelSubObj; rfl

/-- Exact Frobenius gradient $\nabla l(X) = \nabla_X f(X, Y^k, Z^k) + 2\tau_1 (X - X^k)$ of
`stiefelSubObj`. -/
noncomputable def gradStiefelSubObj (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  gradX A μ₁ μ₂ X Y_cur Z_cur + (2 * τ₁) • (X - X_cur)

/-- Definitional unfolding of `gradStiefelSubObj`. -/
theorem gradStiefelSubObj_def (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X : Matrix (Fin d) (Fin m) ℝ) :
    gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X =
      gradX A μ₁ μ₂ X Y_cur Z_cur + (2 * τ₁) • (X - X_cur) := by
  unfold gradStiefelSubObj; rfl

/-- Exact Fréchet derivative of `stiefelSubObj` at `X`. -/
theorem hasFDerivAt_stiefelSubObj (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (stiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur)
      (frobeniusDual (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X)) X := by
  have h1 := hasFDerivAt_dscofsPenaltyObj_X A μ₁ μ₂ X Y_cur Z_cur
  have h2 := (hasFDerivAt_frobenius_norm_sq_sub_right X_cur X).const_mul τ₁
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (frobeniusDual (gradX A μ₁ μ₂ X Y_cur Z_cur) +
      τ₁ • frobeniusDual ((2 : ℝ) • (X - X_cur))) H =
    frobeniusDual (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X) H
  simp only [add_apply, smul_apply, smul_eq_mul, gradStiefelSubObj_def, frobeniusDual_apply,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul]
  ring

/-- The symmetric Lagrange multiplier matrix
$\Lambda(X) = \frac{1}{2}(X^\top G + G^\top X)$ from `\eqref{penc-l}`. -/
noncomputable def symmMultiplier (G X : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((1 / 2 : ℝ)) • (Xᵀ * G + Gᵀ * X)

/-- Definitional unfolding of `symmMultiplier`. -/
theorem symmMultiplier_def (G X : Matrix (Fin d) (Fin m) ℝ) :
    symmMultiplier G X = ((1 / 2 : ℝ)) • (Xᵀ * G + Gᵀ * X) := by
  unfold symmMultiplier; rfl

/-- `symmMultiplier G X` is symmetric: $(\Lambda(X))^\top = \Lambda(X)$. -/
@[simp]
theorem symmMultiplier_transpose (G X : Matrix (Fin d) (Fin m) ℝ) :
    (symmMultiplier G X)ᵀ = symmMultiplier G X := by
  simp [symmMultiplier, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    add_comm]

/-- The exact penalty term
$g(X) = -\frac{1}{2}\langle \Lambda(X), X^\top X - I_m\rangle +
\frac{\beta}{4}\|X^\top X - I_m\|_{\mathrm{F}}^2$ from `\eqref{penc-p}`. -/
noncomputable def exactPenaltyTerm (β : ℝ) (G X : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((symmMultiplier G X)ᵀ * (Xᵀ * X - 1)).trace + (β / 4) * ‖Xᵀ * X - 1‖ ^ 2

/-- Definitional unfolding of `exactPenaltyTerm`. -/
theorem exactPenaltyTerm_def (β : ℝ) (G X : Matrix (Fin d) (Fin m) ℝ) :
    exactPenaltyTerm β G X =
      -(1 / 2 : ℝ) * ((symmMultiplier G X)ᵀ * (Xᵀ * X - 1)).trace +
        (β / 4) * ‖Xᵀ * X - 1‖ ^ 2 := by
  unfold exactPenaltyTerm; rfl

/-- The exact penalty objective $h(X) = l(X) + g(X)$ from `\eqref{penc-x}`. -/
noncomputable def exactPenaltyObj (l : Matrix (Fin d) (Fin m) ℝ → ℝ)
    (gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ)
    (β : ℝ) (X : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  l X + exactPenaltyTerm β (gradL X) X

/-- Definitional unfolding of `exactPenaltyObj`. -/
theorem exactPenaltyObj_def (l : Matrix (Fin d) (Fin m) ℝ → ℝ)
    (gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ)
    (β : ℝ) (X : Matrix (Fin d) (Fin m) ℝ) :
    exactPenaltyObj l gradL β X = l X + exactPenaltyTerm β (gradL X) X := by
  unfold exactPenaltyObj; rfl

/-- The approximate gradient $D(X) = G - X \Lambda(X) + \beta X(X^\top X - I_m)$ from
`\eqref{dx}`. -/
noncomputable def approxPenaltyGrad (β : ℝ) (G X : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  G - X * symmMultiplier G X + β • (X * (Xᵀ * X - 1))

/-- Definitional unfolding of `approxPenaltyGrad`. -/
theorem approxPenaltyGrad_def (β : ℝ) (G X : Matrix (Fin d) (Fin m) ℝ) :
    approxPenaltyGrad β G X = G - X * symmMultiplier G X + β • (X * (Xᵀ * X - 1)) := by
  unfold approxPenaltyGrad; rfl

/-- `frobeniusDual G = 0` if and only if `G = 0`. -/
@[simp]
theorem frobeniusDual_eq_zero_iff {G : Matrix (Fin d) (Fin m) ℝ} :
    frobeniusDual G = 0 ↔ G = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have htr : (Gᵀ * G).trace = 0 := by
    simpa [frobeniusDual_apply] using congrArg (fun f ↦ f G) h
  have hsq : ‖G‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, htr]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end ExactPenaltyDefs

/-! ### 2. Frobenius Ball $\mathcal{B}_\rho$, Projection $\mathcal{P}_{\mathcal{B}_\rho}$,
and Algorithm 2 -/

section FrobeniusBallProjection

variable {d m : ℕ}

/-- The closed Frobenius ball $\mathcal{B}_\rho = \{X \in \mathbb{R}^{d \times m} \mid
\|X\|_{\mathrm{F}} \le \rho\}$ from Section 3.2.1 (`PR.tex:329`). -/
noncomputable def frobBall (d m : ℕ) (ρ : ℝ) : Set (Matrix (Fin d) (Fin m) ℝ) :=
  {X | ‖X‖ ≤ ρ}

/-- Definitional unfolding of `frobBall`. -/
theorem frobBall_def (d m : ℕ) (ρ : ℝ) :
    frobBall d m ρ = {X | ‖X‖ ≤ ρ} := by
  unfold frobBall; rfl

/-- Membership characterization for `frobBall`. -/
@[simp]
theorem mem_frobBall_iff {ρ : ℝ} {X : Matrix (Fin d) (Fin m) ℝ} :
    X ∈ frobBall d m ρ ↔ ‖X‖ ≤ ρ := Iff.rfl

/-- `frobBall d m ρ` coincides with `Metric.closedBall 0 ρ`. -/
theorem frobBall_eq_closedBall (d m : ℕ) (ρ : ℝ) :
    frobBall d m ρ = Metric.closedBall (0 : Matrix (Fin d) (Fin m) ℝ) ρ := by
  ext X
  simp [Metric.mem_closedBall, dist_zero_right]

/-- `frobBall d m ρ` is convex. -/
theorem convex_frobBall (d m : ℕ) (ρ : ℝ) : Convex ℝ (frobBall d m ρ) := by
  rw [frobBall_eq_closedBall]
  exact convex_closedBall 0 ρ

/-- The Euclidean / Frobenius ball projection $\mathcal{P}_{\mathcal{B}_\rho}$ from
`\eqref{xk-11}`–`\eqref{xk-2}`. -/
noncomputable def projFrobBall (ρ : ℝ) (X : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  if ‖X‖ > ρ then (ρ / ‖X‖) • X else X

/-- Definitional unfolding of `projFrobBall`. -/
theorem projFrobBall_def (ρ : ℝ) (X : Matrix (Fin d) (Fin m) ℝ) :
    projFrobBall ρ X = if ‖X‖ > ρ then (ρ / ‖X‖) • X else X := by
  unfold projFrobBall; rfl

/-- One iteration of Algorithm 2 (`\label{pencf}`, `\eqref{xk-1}`–`\eqref{xk-2}`):
$X^{k+1} = \mathcal{P}_{\mathcal{B}_\rho}(X^k - \eta D(X^k))$. -/
noncomputable def penCfStep (β ρ η : ℝ) (G X : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  projFrobBall ρ (X - η • approxPenaltyGrad β G X)

/-- Definitional unfolding of `penCfStep`. -/
theorem penCfStep_def (β ρ η : ℝ) (G X : Matrix (Fin d) (Fin m) ℝ) :
    penCfStep β ρ η G X = projFrobBall ρ (X - η • approxPenaltyGrad β G X) := by
  unfold penCfStep; rfl

/-- If $\sqrt{m} \le \rho$, then the Stiefel set $\mathcal{M}$ is contained in
$\mathcal{B}_\rho$. -/
theorem stiefelSet_subset_frobBall {ρ : ℝ} (hρ : Real.sqrt m ≤ ρ) :
    stiefelSet d m ⊆ frobBall d m ρ := by
  intro X hX
  rw [mem_frobBall_iff, ← Real.sqrt_sq (norm_nonneg X),
    frobenius_norm_sq_of_mem_stiefelSet hX]
  exact hρ

/-- For $\rho \ge 0$, `projFrobBall ρ X` lies in `frobBall d m ρ`. -/
theorem projFrobBall_mem_frobBall {ρ : ℝ} (hρ : 0 ≤ ρ) (X : Matrix (Fin d) (Fin m) ℝ) :
    projFrobBall ρ X ∈ frobBall d m ρ := by
  rw [projFrobBall_def, mem_frobBall_iff]
  split_ifs with hgt
  · have hX_pos : 0 < ‖X‖ := lt_of_le_of_lt hρ hgt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ hX_pos.le),
      div_mul_cancel₀ _ hX_pos.ne']
  · exact not_lt.mp hgt

/-- `projFrobBall ρ` fixes every point in `frobBall d m ρ`. -/
theorem projFrobBall_eq_self {ρ : ℝ} {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ frobBall d m ρ) :
    projFrobBall ρ X = X := by
  simp [projFrobBall_def, not_lt.mpr (mem_frobBall_iff.mp hX)]

/-- For $\rho \ge 0$, `projFrobBall ρ X` is a Frobenius metric projection of `X` onto
`frobBall d m ρ`. -/
theorem projFrobBall_isMetricProj {ρ : ℝ} (hρ : 0 ≤ ρ) (X : Matrix (Fin d) (Fin m) ℝ) :
    projFrobBall ρ X ∈ NormedSpace.metricProjSet (frobBall d m ρ) X := by
  have hne : (frobBall d m ρ).Nonempty := ⟨0, by simp [hρ]⟩
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le hne]
  refine ⟨projFrobBall_mem_frobBall hρ X, fun Z hZ ↦ ?_⟩
  rw [projFrobBall_def]
  split_ifs with hgt
  · have hX_pos : 0 < ‖X‖ := lt_of_le_of_lt hρ hgt
    have hcoeff : 0 ≤ 1 - ρ / ‖X‖ := sub_nonneg.mpr ((div_le_one hX_pos).mpr hgt.le)
    have hsub : X - (ρ / ‖X‖) • X = (1 - ρ / ‖X‖) • X := by
      rw [sub_smul, one_smul]
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hcoeff,
      sub_mul, one_mul, div_mul_cancel₀ _ hX_pos.ne']
    have hZ_le : ‖Z‖ ≤ ρ := mem_frobBall_iff.mp hZ
    linarith [norm_sub_norm_le X Z]
  · simp

/-- On the Stiefel set $\mathcal{M}$, the exact penalty term `exactPenaltyTerm β G X` vanishes. -/
theorem exactPenaltyTerm_eq_zero_of_mem_stiefelSet (β : ℝ) (G : Matrix (Fin d) (Fin m) ℝ)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ stiefelSet d m) :
    exactPenaltyTerm β G X = 0 := by
  have hortho : Xᵀ * X - 1 = 0 := sub_eq_zero.mpr (mem_stiefelSet_iff.mp hX)
  simp [exactPenaltyTerm_def, hortho]

/-- On the Stiefel set $\mathcal{M}$, `exactPenaltyObj l gradL β X` coincides with `l X`. -/
theorem exactPenaltyObj_eq_of_mem_stiefelSet (l : Matrix (Fin d) (Fin m) ℝ → ℝ)
    (gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ)
    (β : ℝ) {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ stiefelSet d m) :
    exactPenaltyObj l gradL β X = l X := by
  rw [exactPenaltyObj_def, exactPenaltyTerm_eq_zero_of_mem_stiefelSet β (gradL X) hX, add_zero]

/-- On the Stiefel set $\mathcal{M}$, `approxPenaltyGrad β G X` simplifies to
`G - X * symmMultiplier G X`. -/
theorem approxPenaltyGrad_eq_of_mem_stiefelSet (β : ℝ) (G : Matrix (Fin d) (Fin m) ℝ)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ stiefelSet d m) :
    approxPenaltyGrad β G X = G - X * symmMultiplier G X := by
  have hortho : Xᵀ * X - 1 = 0 := sub_eq_zero.mpr (mem_stiefelSet_iff.mp hX)
  simp [approxPenaltyGrad_def, hortho]

end FrobeniusBallProjection

/-! ### 3. Thin-SVD Orthogonal Approximation Bounds -/

section ThinSVDApproximation

private lemma norm_sq_mul_of_isOrthonormalCols {d m k : ℕ}
    {U : Matrix (Fin d) (Fin m) ℝ} (hU : U.IsOrthonormalCols)
    (M : Matrix (Fin m) (Fin k) ℝ) :
    ‖U * M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul (U * M),
    frobenius_norm_sq_eq_trace_transpose_mul M]
  have hmul : (U * M)ᵀ * (U * M) = Mᵀ * M := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
      Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]
  rw [hmul]

private lemma norm_sq_mul_transpose_of_isOrthonormalCols {d m r : ℕ}
    {V : Matrix (Fin m) (Fin r) ℝ} (hV : V.IsOrthonormalCols)
    (N : Matrix (Fin d) (Fin r) ℝ) :
    ‖N * Vᵀ‖ ^ 2 = ‖N‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul (N * Vᵀ),
    frobenius_norm_sq_eq_trace_transpose_mul N]
  have htr : ((N * Vᵀ)ᵀ * (N * Vᵀ)).trace = (Nᵀ * N).trace := by
    calc
      ((N * Vᵀ)ᵀ * (N * Vᵀ)).trace
        = ((V * Nᵀ) * (N * Vᵀ)).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ((N * Vᵀ) * (V * Nᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (N * (Vᵀ * V) * Nᵀ).trace := by simp [Matrix.mul_assoc]
      _ = (N * Nᵀ).trace := by
            rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one]
      _ = (Nᵀ * N).trace := Matrix.trace_mul_comm _ _
  rw [htr]

private lemma norm_sq_thinSVD_diag {d m r : ℕ}
    {U : Matrix (Fin d) (Fin r) ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (w : Fin r → ℝ) :
    ‖U * Matrix.diagonal w * Vᵀ‖ ^ 2 = ∑ k : Fin r, w k ^ 2 := by
  rw [norm_sq_mul_transpose_of_isOrthonormalCols hV,
    norm_sq_mul_of_isOrthonormalCols hU, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [hij.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Thin-SVD orthogonal approximation estimates (`\cite[Lemma 3.1]{xiao2022class}`): for any
$X \in \mathbb{R}^{d \times m}$ with $m \le d$, its polar/thin-SVD orthogonal factor
$X_{\mathrm{orth}} = U V^\top \in \mathcal{M}$ satisfies
$\|X - X_{\mathrm{orth}}\|_{\mathrm{F}}^2 \le \|X^\top X - I_m\|_{\mathrm{F}}^2$ and
$\|X(X^\top X - I_m) - 2(X - X_{\mathrm{orth}})\|_{\mathrm{F}} \le
(\|X\|_{\mathrm{F}} + 2)\|X^\top X - I_m\|_{\mathrm{F}}^2$. -/
theorem exists_stiefel_approx_of_card_le {d m : ℕ} (hm : m ≤ d)
    (X : Matrix (Fin d) (Fin m) ℝ) :
    ∃ X_orth ∈ stiefelSet d m,
      ‖X - X_orth‖ ^ 2 ≤ ‖Xᵀ * X - 1‖ ^ 2 ∧
        ‖X * (Xᵀ * X - 1) - 2 • (X - X_orth)‖ ≤ (‖X‖ + 2) * ‖Xᵀ * X - 1‖ ^ 2 := by
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin d) := by simpa using hm
  obtain ⟨U, V, hU, hV, hVVt, hSVD, _⟩ := Matrix.exists_thinSVD_of_card_le hcard X
  let σ : Fin (Fintype.card (Fin m)) → ℝ := fun k ↦ X.toEuclideanLin.singularValues k
  change X = U * Matrix.diagonal σ * Vᵀ at hSVD
  have hσ_nonneg : ∀ k : Fin (Fintype.card (Fin m)), 0 ≤ σ k :=
    fun k ↦ X.toEuclideanLin.singularValues_nonneg k
  let X_orth : Matrix (Fin d) (Fin m) ℝ := U * Vᵀ
  have hX_orth_mem : X_orth ∈ stiefelSet d m := by
    rw [mem_stiefelSet_iff, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, Matrix.isOrthonormalCols_iff.mp hU,
      Matrix.one_mul, hVVt]
  have hdiff_svd : X - X_orth = U * Matrix.diagonal (fun k ↦ σ k - 1) * Vᵀ := by
    rw [hSVD]
    ext i j
    simp [X_orth, Matrix.mul_apply, Matrix.diagonal_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hortho_err_svd : Xᵀ * X - 1 = V * Matrix.diagonal (fun k ↦ σ k ^ 2 - 1) * Vᵀ := by
    have hXtX : Xᵀ * X = V * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vᵀ := by
      rw [hSVD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc
        V * (Matrix.diagonal σ * Uᵀ) * ((U * Matrix.diagonal σ) * Vᵀ)
          = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
              rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2
              ext i j
              by_cases hij : i = j <;> simp [hij, sq]
    rw [hXtX]
    conv_lhs => rw [← hVVt]
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hrem_svd :
      X * (Xᵀ * X - 1) - 2 • (X - X_orth) =
        U * Matrix.diagonal (fun k ↦ σ k * (σ k ^ 2 - 1) - 2 * (σ k - 1)) * Vᵀ := by
    have hprod :
        X * (Xᵀ * X - 1) = U * Matrix.diagonal (fun k ↦ σ k * (σ k ^ 2 - 1)) * Vᵀ := by
      rw [hortho_err_svd, hSVD]
      calc
        (U * Matrix.diagonal σ) * Vᵀ * ((V * Matrix.diagonal (fun k ↦ σ k ^ 2 - 1)) * Vᵀ)
          = U * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal (fun k ↦ σ k ^ 2 - 1) * Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal σ * Matrix.diagonal (fun k ↦ σ k ^ 2 - 1)) * Vᵀ := by
              rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ σ k * (σ k ^ 2 - 1)) * Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
    have htwo : 2 • (X - X_orth) = U * Matrix.diagonal (fun k ↦ 2 * (σ k - 1)) * Vᵀ := by
      rw [hdiff_svd, two_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij, two_mul]
    rw [hprod, htwo, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hnorm_X_sq : ‖X‖ ^ 2 = ∑ k : Fin (Fintype.card (Fin m)), σ k ^ 2 := by
    rw [hSVD]
    exact norm_sq_thinSVD_diag hU hV σ
  have hnorm_diff_sq : ‖X - X_orth‖ ^ 2 = ∑ k : Fin (Fintype.card (Fin m)), (σ k - 1) ^ 2 := by
    rw [hdiff_svd]
    exact norm_sq_thinSVD_diag hU hV _
  have hnorm_err_sq : ‖Xᵀ * X - 1‖ ^ 2 = ∑ k : Fin (Fintype.card (Fin m)), (σ k ^ 2 - 1) ^ 2 := by
    rw [hortho_err_svd]
    exact norm_sq_thinSVD_diag hV hV _
  have hnorm_rem_sq :
      ‖X * (Xᵀ * X - 1) - 2 • (X - X_orth)‖ ^ 2 =
        ∑ k : Fin (Fintype.card (Fin m)), (σ k * (σ k ^ 2 - 1) - 2 * (σ k - 1)) ^ 2 := by
    rw [hrem_svd]
    exact norm_sq_thinSVD_diag hU hV _
  have hσ_le_norm : ∀ k : Fin (Fintype.card (Fin m)), σ k ≤ ‖X‖ := fun k ↦ by
    have hsq : σ k ^ 2 ≤ ‖X‖ ^ 2 := by
      rw [hnorm_X_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ j)) (Finset.mem_univ k)
    nlinarith [hσ_nonneg k, norm_nonneg X]
  refine ⟨X_orth, hX_orth_mem, ?_, ?_⟩
  · rw [hnorm_diff_sq, hnorm_err_sq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk1 : 1 ≤ (σ k + 1) ^ 2 := by nlinarith [hσ_nonneg k]
    have hfac : (σ k ^ 2 - 1) ^ 2 = (σ k - 1) ^ 2 * (σ k + 1) ^ 2 := by ring
    rw [hfac]
    nlinarith [sq_nonneg (σ k - 1)]
  · have hterm : ∀ k : Fin (Fintype.card (Fin m)),
        (σ k * (σ k ^ 2 - 1) - 2 * (σ k - 1)) ^ 2 ≤
          ((‖X‖ + 2) * (σ k ^ 2 - 1) ^ 2) ^ 2 := fun k ↦ by
      have hfac1 : σ k * (σ k ^ 2 - 1) - 2 * (σ k - 1) = (σ k - 1) ^ 2 * (σ k + 2) := by ring
      have hfac2 : (σ k ^ 2 - 1) ^ 2 = (σ k - 1) ^ 2 * (σ k + 1) ^ 2 := by ring
      have hk1 : 1 ≤ (σ k + 1) ^ 2 := by nlinarith [hσ_nonneg k]
      have hle_abs :
          (σ k - 1) ^ 2 * (σ k + 2) ≤ (‖X‖ + 2) * ((σ k - 1) ^ 2 * (σ k + 1) ^ 2) := by
        have h1 : (σ k - 1) ^ 2 * (σ k + 2) ≤ (σ k - 1) ^ 2 * (‖X‖ + 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hσ_le_norm k]) (sq_nonneg _)
        have h2 : (‖X‖ + 2) * (σ k - 1) ^ 2 ≤ (‖X‖ + 2) * ((σ k - 1) ^ 2 * (σ k + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hk1)
            (by linarith [norm_nonneg X])
        linarith
      rw [hfac1, hfac2]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hσ_nonneg k])),
          abs_of_nonneg (mul_nonneg (by linarith [norm_nonneg X])
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
        exact hle_abs)
    have hsum_sq :
        ∑ k : Fin (Fintype.card (Fin m)), ((σ k ^ 2 - 1) ^ 2) ^ 2 ≤
          (∑ k : Fin (Fintype.card (Fin m)), (σ k ^ 2 - 1) ^ 2) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ sq_nonneg _
    have hsq_bound :
        ‖X * (Xᵀ * X - 1) - 2 • (X - X_orth)‖ ^ 2 ≤
          ((‖X‖ + 2) * ‖Xᵀ * X - 1‖ ^ 2) ^ 2 := by
      calc
        ‖X * (Xᵀ * X - 1) - 2 • (X - X_orth)‖ ^ 2
          = ∑ k : Fin (Fintype.card (Fin m)),
              (σ k * (σ k ^ 2 - 1) - 2 * (σ k - 1)) ^ 2 := hnorm_rem_sq
        _ ≤ ∑ k : Fin (Fintype.card (Fin m)), ((‖X‖ + 2) * (σ k ^ 2 - 1) ^ 2) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (‖X‖ + 2) ^ 2 * ∑ k : Fin (Fintype.card (Fin m)), ((σ k ^ 2 - 1) ^ 2) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ ≤ (‖X‖ + 2) ^ 2 * (∑ k : Fin (Fintype.card (Fin m)), (σ k ^ 2 - 1) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
        _ = ((‖X‖ + 2) * ‖Xᵀ * X - 1‖ ^ 2) ^ 2 := by
            rw [hnorm_err_sq, mul_pow]
    have hrhs_nonneg : 0 ≤ (‖X‖ + 2) * ‖Xᵀ * X - 1‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (X * (Xᵀ * X - 1) - 2 • (X - X_orth))]

end ThinSVDApproximation

/-! ### 4. Global Minimizer and First-Order Stationarity Equivalence -/

section ExactPenaltyEquivalence

variable {d m : ℕ}

private lemma trace_symmMultiplier_transpose_mul_of_isSymm
    (G X : Matrix (Fin d) (Fin m) ℝ) {S : Matrix (Fin m) (Fin m) ℝ} (hS : Sᵀ = S) :
    ((symmMultiplier G X)ᵀ * S).trace = (Gᵀ * (X * S)).trace := by
  rw [symmMultiplier_transpose, symmMultiplier_def, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.add_mul, Matrix.trace_add, smul_eq_mul]
  have htr : ((Xᵀ * G) * S).trace = (Gᵀ * (X * S)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS, Matrix.trace_mul_comm S (Gᵀ * X), Matrix.mul_assoc]
  have hassoc : ((Gᵀ * X) * S).trace = (Gᵀ * (X * S)).trace := by
    simp [Matrix.mul_assoc]
  rw [htr, hassoc]
  ring

private lemma exactPenaltyObj_sub_ge_of_thinSVD
    {l : Matrix (Fin d) (Fin m) ℝ → ℝ}
    {gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ}
    {ρ lam₀ L_g β : ℝ} (hm : m ≤ d) (hρ : Real.sqrt m ≤ ρ) (hLg : 0 ≤ L_g)
    (hl : ∀ X ∈ frobBall d m ρ, HasFDerivAt l (frobeniusDual (gradL X)) X)
    (hbound : ∀ X ∈ frobBall d m ρ, ‖gradL X‖ ≤ lam₀)
    (hlip : ∀ X₁ ∈ frobBall d m ρ, ∀ X₂ ∈ frobBall d m ρ,
      ‖gradL X₁ - gradL X₂‖ ≤ L_g * ‖X₁ - X₂‖)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ frobBall d m ρ) :
    ∃ X_orth ∈ stiefelSet d m,
      (β / 4 - (1 / 2 : ℝ) * lam₀ * (ρ + 2) - L_g) * ‖Xᵀ * X - 1‖ ^ 2 ≤
        exactPenaltyObj l gradL β X - l X_orth := by
  obtain ⟨X_orth, hX_orth_mem, hdiff_le, hrem_le⟩ := exists_stiefel_approx_of_card_le hm X
  have hX_orth_ball : X_orth ∈ frobBall d m ρ := stiefelSet_subset_frobBall hρ hX_orth_mem
  let φ : Matrix (Fin d) (Fin m) ℝ → ℝ := fun Y ↦ l Y - frobeniusDual (gradL X) Y
  have hφ_deriv : ∀ Y ∈ frobBall d m ρ,
      HasFDerivWithinAt φ (frobeniusDual (gradL Y - gradL X)) (frobBall d m ρ) Y := by
    intro Y hY
    have hd : HasFDerivAt φ (frobeniusDual (gradL Y - gradL X)) Y := by
      convert (hl Y hY).sub (frobeniusDual (gradL X)).hasFDerivAt using 1
      ext H
      simp [frobeniusDual_apply, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
    exact hd.hasFDerivWithinAt
  let S_seg : Set (Matrix (Fin d) (Fin m) ℝ) := segment ℝ X_orth X
  have hS_sub : S_seg ⊆ frobBall d m ρ :=
    (convex_frobBall d m ρ).segment_subset hX_orth_ball hX
  have hφ_deriv : ∀ Y ∈ S_seg,
      HasFDerivWithinAt φ (frobeniusDual (gradL Y - gradL X)) S_seg Y := by
    intro Y hY
    have hd : HasFDerivAt φ (frobeniusDual (gradL Y - gradL X)) Y := by
      convert (hl Y (hS_sub hY)).sub (frobeniusDual (gradL X)).hasFDerivAt using 1
      ext H
      simp [frobeniusDual_apply, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
    exact hd.hasFDerivWithinAt
  have hφ_bound : ∀ Y ∈ S_seg,
      ‖frobeniusDual (gradL Y - gradL X)‖ ≤ L_g * ‖X - X_orth‖ := by
    intro Y hY
    rcases hY with ⟨a, b, ha, hb, hab, rfl⟩
    have hYX : (a • X_orth + b • X) - X = a • (X_orth - X) := by
      have hb' : b = 1 - a := by linarith
      rw [hb', sub_smul, one_smul, smul_sub]
      abel
    have ha_le : a ≤ 1 := by linarith
    have hnorm_YX : ‖(a • X_orth + b • X) - X‖ ≤ ‖X - X_orth‖ := by
      rw [hYX, norm_smul, Real.norm_of_nonneg ha, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) ha_le
    calc
      ‖frobeniusDual (gradL (a • X_orth + b • X) - gradL X)‖
        ≤ ‖gradL (a • X_orth + b • X) - gradL X‖ := norm_frobeniusDual_le _
      _ ≤ L_g * ‖(a • X_orth + b • X) - X‖ :=
          hlip _ (hS_sub ⟨a, b, ha, hb, hab, rfl⟩) X hX
      _ ≤ L_g * ‖X - X_orth‖ := mul_le_mul_of_nonneg_left hnorm_YX hLg
  have hmvt : ‖φ X_orth - φ X‖ ≤ L_g * ‖X - X_orth‖ ^ 2 := by
    have h := (convex_segment X_orth X).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hφ_deriv hφ_bound (right_mem_segment ℝ X_orth X) (left_mem_segment ℝ X_orth X)
    rw [norm_sub_rev X_orth X] at h
    nlinarith
  have hl_taylor :
      ((gradL X)ᵀ * (X - X_orth)).trace - L_g * ‖X - X_orth‖ ^ 2 ≤ l X - l X_orth := by
    have hle : φ X_orth - φ X ≤ ‖φ X_orth - φ X‖ := Real.le_norm_self _
    have hφ_eq : φ X_orth - φ X = l X_orth - l X + ((gradL X)ᵀ * (X - X_orth)).trace := by
      simp [φ, frobeniusDual_apply, Matrix.mul_sub, Matrix.trace_sub]
      ring
    linarith
  have hsymm_err : (Xᵀ * X - 1)ᵀ = Xᵀ * X - 1 := by
    simp [Matrix.transpose_sub, Matrix.transpose_mul]
  have hpen_tr :
      ((symmMultiplier (gradL X) X)ᵀ * (Xᵀ * X - 1)).trace =
        ((gradL X)ᵀ * (X * (Xᵀ * X - 1))).trace :=
    trace_symmMultiplier_transpose_mul_of_isSymm (gradL X) X hsymm_err
  have hcomb :
      ((gradL X)ᵀ * (X - X_orth)).trace -
          (1 / 2 : ℝ) * ((symmMultiplier (gradL X) X)ᵀ * (Xᵀ * X - 1)).trace =
        -(1 / 2 : ℝ) * ((gradL X)ᵀ * (X * (Xᵀ * X - 1) - 2 • (X - X_orth))).trace := by
    rw [hpen_tr]
    simp only [two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
    ring
  have hcs :
      ((gradL X)ᵀ * (X * (Xᵀ * X - 1) - 2 • (X - X_orth))).trace ≤
        lam₀ * ((ρ + 2) * ‖Xᵀ * X - 1‖ ^ 2) := by
    calc
      ((gradL X)ᵀ * (X * (Xᵀ * X - 1) - 2 • (X - X_orth))).trace
        ≤ |((gradL X)ᵀ * (X * (Xᵀ * X - 1) - 2 • (X - X_orth))).trace| := le_abs_self _
      _ ≤ ‖gradL X‖ * ‖X * (Xᵀ * X - 1) - 2 • (X - X_orth)‖ := abs_trace_transpose_mul_le _ _
      _ ≤ ‖gradL X‖ * ((‖X‖ + 2) * ‖Xᵀ * X - 1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem_le (norm_nonneg _)
      _ ≤ lam₀ * ((ρ + 2) * ‖Xᵀ * X - 1‖ ^ 2) := by
          have hG_le : ‖gradL X‖ ≤ lam₀ := hbound X hX
          have hX_le : ‖X‖ ≤ ρ := mem_frobBall_iff.mp hX
          have h1 : 0 ≤ (‖X‖ + 2) * ‖Xᵀ * X - 1‖ ^ 2 := by positivity
          have h2 : (‖X‖ + 2) * ‖Xᵀ * X - 1‖ ^ 2 ≤ (ρ + 2) * ‖Xᵀ * X - 1‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_right hG_le h1).trans
            (mul_le_mul_of_nonneg_left h2 (le_trans (norm_nonneg _) hG_le))
  have hLg_err : L_g * ‖X - X_orth‖ ^ 2 ≤ L_g * ‖Xᵀ * X - 1‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdiff_le hLg
  refine ⟨X_orth, hX_orth_mem, ?_⟩
  rw [exactPenaltyObj_def, exactPenaltyTerm_def]
  linarith

/-- Global minimizer equivalence between the exact penalty problem `\eqref{penc-x}` on
$\mathcal{B}_\rho$ and the Stiefel subproblem `\eqref{sub-x}` on $\mathcal{M}$
(`\cite[Theorem 3.2]{xiao2022class}`, `PR.tex:329`). -/
theorem exactPenaltyObj_isMinOn_iff
    {l : Matrix (Fin d) (Fin m) ℝ → ℝ}
    {gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ}
    {ρ lam₀ L_g β : ℝ} (hm : m ≤ d) (hρ : Real.sqrt m ≤ ρ) (hLg : 0 ≤ L_g)
    (hl : ∀ X ∈ frobBall d m ρ, HasFDerivAt l (frobeniusDual (gradL X)) X)
    (hbound : ∀ X ∈ frobBall d m ρ, ‖gradL X‖ ≤ lam₀)
    (hlip : ∀ X₁ ∈ frobBall d m ρ, ∀ X₂ ∈ frobBall d m ρ,
      ‖gradL X₁ - gradL X₂‖ ≤ L_g * ‖X₁ - X₂‖)
    (hβ : 2 * lam₀ * (ρ + 2) + 4 * L_g < β)
    {X_star : Matrix (Fin d) (Fin m) ℝ} (hX : X_star ∈ frobBall d m ρ) :
    IsMinOn (exactPenaltyObj l gradL β) (frobBall d m ρ) X_star ↔
      X_star ∈ stiefelSet d m ∧ IsMinOn l (stiefelSet d m) X_star := by
  have hc_pos : 0 < β / 4 - (1 / 2 : ℝ) * lam₀ * (ρ + 2) - L_g := by linarith
  constructor
  · intro hmin
    have hX_stiefel : X_star ∈ stiefelSet d m := by
      by_contra hnot
      have herr_ne : (X_star)ᵀ * X_star - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h1 ↦ hnot (mem_stiefelSet_iff.mpr h1)
      have herr_pos : 0 < ‖(X_star)ᵀ * X_star - 1‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr herr_ne)
      obtain ⟨X_orth, hX_orth_mem, hgap⟩ :=
        exactPenaltyObj_sub_ge_of_thinSVD (β := β) hm hρ hLg hl hbound hlip hX
      have hstrict :
          l X_orth < exactPenaltyObj l gradL β X_star := by
        have hpos_prod :
            0 < (β / 4 - (1 / 2 : ℝ) * lam₀ * (ρ + 2) - L_g) * ‖(X_star)ᵀ * X_star - 1‖ ^ 2 :=
          mul_pos hc_pos herr_pos
        linarith
      have hmin_orth :
          exactPenaltyObj l gradL β X_star ≤ exactPenaltyObj l gradL β X_orth :=
        hmin (stiefelSet_subset_frobBall hρ hX_orth_mem)
      rw [exactPenaltyObj_eq_of_mem_stiefelSet l gradL β hX_orth_mem] at hmin_orth
      linarith
    refine ⟨hX_stiefel, fun Y hY ↦ ?_⟩
    have hle : exactPenaltyObj l gradL β X_star ≤ exactPenaltyObj l gradL β Y :=
      hmin (stiefelSet_subset_frobBall hρ hY)
    rw [exactPenaltyObj_eq_of_mem_stiefelSet l gradL β hX_stiefel,
      exactPenaltyObj_eq_of_mem_stiefelSet l gradL β hY] at hle
    exact hle
  · rintro ⟨hX_stiefel, hmin_stiefel⟩ X hX_ball
    obtain ⟨X_orth, hX_orth_mem, hgap⟩ :=
      exactPenaltyObj_sub_ge_of_thinSVD (β := β) hm hρ hLg hl hbound hlip hX_ball
    have hnonneg :
        0 ≤ (β / 4 - (1 / 2 : ℝ) * lam₀ * (ρ + 2) - L_g) * ‖Xᵀ * X - 1‖ ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    have hle_orth : l X_star ≤ l X_orth := hmin_stiefel hX_orth_mem
    change exactPenaltyObj l gradL β X_star ≤ exactPenaltyObj l gradL β X
    rw [exactPenaltyObj_eq_of_mem_stiefelSet l gradL β hX_stiefel]
    linarith

/-- At any point $X^* \in \mathcal{M}$, the exact Fréchet derivative of `exactPenaltyObj l gradL β`
coincides with `frobeniusDual (gradL X^* - X^* * symmMultiplier (gradL X^*) X^*)`. -/
theorem hasFDerivAt_exactPenaltyObj_of_mem_stiefelSet
    {l : Matrix (Fin d) (Fin m) ℝ → ℝ}
    {gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ}
    (β : ℝ) {X_star : Matrix (Fin d) (Fin m) ℝ} (hX : X_star ∈ stiefelSet d m)
    (hl : HasFDerivAt l (frobeniusDual (gradL X_star)) X_star)
    (hgrad : DifferentiableAt ℝ gradL X_star) :
    HasFDerivAt (exactPenaltyObj l gradL β)
      (frobeniusDual (gradL X_star - X_star * symmMultiplier (gradL X_star) X_star)) X_star := by
  have hpen :
      HasFDerivAt (fun X ↦ exactPenaltyTerm β (gradL X) X)
        (frobeniusDual (-(X_star * symmMultiplier (gradL X_star) X_star))) X_star := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hortho : (X_star)ᵀ * X_star = 1 := mem_stiefelSet_iff.mp hX
    let Φ : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ :=
      fun H ↦ symmMultiplier (gradL (X_star + H)) (X_star + H)
    let Ψ : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ :=
      fun H ↦ (X_star + H)ᵀ * (X_star + H) - 1
    have hΨ_eq : ∀ H : Matrix (Fin d) (Fin m) ℝ,
        Ψ H = Hᵀ * X_star + (X_star)ᵀ * H + Hᵀ * H := fun H ↦ by
      simp [Ψ, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hortho, add_assoc]
    have hΨ_norm : ∀ H : Matrix (Fin d) (Fin m) ℝ,
        ‖Ψ H‖ ≤ (2 * ‖X_star‖ + ‖H‖) * ‖H‖ := fun H ↦ by
      rw [hΨ_eq]
      have h1 : ‖Hᵀ * X_star‖ ≤ ‖H‖ * ‖X_star‖ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          (by simpa [mul_pow] using frobenius_norm_sq_transpose_mul_le H X_star)
      have h2 : ‖(X_star)ᵀ * H‖ ≤ ‖X_star‖ * ‖H‖ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          (by simpa [mul_pow] using frobenius_norm_sq_transpose_mul_le X_star H)
      have h3 : ‖Hᵀ * H‖ ≤ ‖H‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
          ((frobenius_norm_sq_transpose_mul_le H H).trans_eq (by ring))
      calc
        ‖Hᵀ * X_star + (X_star)ᵀ * H + Hᵀ * H‖
          ≤ ‖Hᵀ * X_star + (X_star)ᵀ * H‖ + ‖Hᵀ * H‖ := norm_add_le _ _
        _ ≤ ‖Hᵀ * X_star‖ + ‖(X_star)ᵀ * H‖ + ‖Hᵀ * H‖ := by
            linarith [norm_add_le (Hᵀ * X_star) ((X_star)ᵀ * H)]
        _ ≤ ‖H‖ * ‖X_star‖ + ‖X_star‖ * ‖H‖ + ‖H‖ ^ 2 := by linarith
        _ = (2 * ‖X_star‖ + ‖H‖) * ‖H‖ := by ring
    have hΦ_cont : ContinuousAt Φ 0 := by
      have hx0 : ContinuousAt (fun H : Matrix (Fin d) (Fin m) ℝ ↦ X_star + H) 0 :=
        continuousAt_const.add continuousAt_id
      have hg_at : ContinuousAt gradL (X_star + 0) := by
        simpa using hgrad.continuousAt
      have hg0 : ContinuousAt (fun H ↦ gradL (X_star + H)) 0 := hg_at.comp hx0
      have hxT : ContinuousAt (fun H : Matrix (Fin d) (Fin m) ℝ ↦ (X_star + H)ᵀ) 0 :=
        (Continuous.matrix_transpose continuous_id).continuousAt.comp hx0
      have hgT : ContinuousAt (fun H : Matrix (Fin d) (Fin m) ℝ ↦ (gradL (X_star + H))ᵀ) 0 :=
        (Continuous.matrix_transpose continuous_id).continuousAt.comp hg0
      have hmulCont :
          Continuous (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦ p.1 * p.2) :=
        Continuous.matrix_mul continuous_fst continuous_snd
      exact ((hmulCont.continuousAt.comp (hxT.prodMk hg0)).add
        (hmulCont.continuousAt.comp (hgT.prodMk hx0))).const_smul (1 / 2 : ℝ)
    have hrem_eq : ∀ H : Matrix (Fin d) (Fin m) ℝ,
        exactPenaltyTerm β (gradL (X_star + H)) (X_star + H) -
            exactPenaltyTerm β (gradL X_star) X_star -
            frobeniusDual (-(X_star * symmMultiplier (gradL X_star) X_star)) H =
          -(1 / 2 : ℝ) * ((Φ H - Φ 0)ᵀ * Ψ H).trace -
            (1 / 2 : ℝ) * ((Φ 0)ᵀ * (Hᵀ * H)).trace + (β / 4) * ‖Ψ H‖ ^ 2 := fun H ↦ by
      rw [exactPenaltyTerm_eq_zero_of_mem_stiefelSet β (gradL X_star) hX, sub_zero,
        exactPenaltyTerm_def]
      have hΦ0 : Φ 0 = symmMultiplier (gradL X_star) X_star := by simp [Φ]
      have hΦ0T : (Φ 0)ᵀ = Φ 0 := by
        rw [hΦ0]
        exact symmMultiplier_transpose _ _
      have hlin :
          frobeniusDual (-(X_star * symmMultiplier (gradL X_star) X_star)) H =
            -(1 / 2 : ℝ) * ((Φ 0)ᵀ * (Hᵀ * X_star + (X_star)ᵀ * H)).trace := by
        rw [frobeniusDual_apply, ← hΦ0]
        have htr1 : ((Φ 0)ᵀ * (Hᵀ * X_star)).trace = ((Φ 0)ᵀ * ((X_star)ᵀ * H)).trace := by
          rw [hΦ0T, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hΦ0T, Matrix.trace_mul_comm (X_starᵀ * H) (Φ 0)]
        have htr2 : ((-(X_star * Φ 0))ᵀ * H).trace = -((Φ 0)ᵀ * ((X_star)ᵀ * H)).trace := by
          rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.transpose_mul,
            hΦ0T, Matrix.mul_assoc]
        rw [htr2, Matrix.mul_add, Matrix.trace_add, htr1]
        ring
      rw [hlin]
      change -(1 / 2 : ℝ) * ((Φ H)ᵀ * Ψ H).trace + (β / 4) * ‖Ψ H‖ ^ 2 -
        (-(1 / 2 : ℝ) * ((Φ 0)ᵀ * (Hᵀ * X_star + (X_star)ᵀ * H)).trace) = _
      have hsplit :
          ((Φ H)ᵀ * Ψ H).trace =
            ((Φ H - Φ 0)ᵀ * Ψ H).trace + ((Φ 0)ᵀ * (Hᵀ * X_star + (X_star)ᵀ * H)).trace +
              ((Φ 0)ᵀ * (Hᵀ * H)).trace := by
        have h1 : (Φ H)ᵀ = (Φ H - Φ 0)ᵀ + (Φ 0)ᵀ := by
          rw [← Matrix.transpose_add, sub_add_cancel]
        rw [h1]
        simp only [Matrix.add_mul, hΨ_eq, Matrix.mul_add, Matrix.trace_add]
        ring
      rw [hsplit]
      ring
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hΦ_tendsto : Filter.Tendsto (fun H ↦ ‖Φ H - Φ 0‖) (nhds 0) (nhds 0) := by
      simpa using (hΦ_cont.sub (continuousAt_const (y := Φ 0))).norm.tendsto
    have hball1 : ∀ᶠ H : Matrix (Fin d) (Fin m) ℝ in nhds 0, ‖H‖ ≤ 1 :=
      Filter.Eventually.mono
        (Metric.ball_mem_nhds (0 : Matrix (Fin d) (Fin m) ℝ) zero_lt_one) fun H hH ↦ by
          simpa [Metric.mem_ball, dist_zero_right] using hH.le
    have hM : 0 < 2 * ‖X_star‖ + 1 := by positivity
    have hΦ_small : ∀ᶠ H : Matrix (Fin d) (Fin m) ℝ in nhds 0,
        ‖Φ H - Φ 0‖ ≤ (2 * (c / 3)) / (2 * ‖X_star‖ + 1) :=
      hΦ_tendsto.eventually (ge_mem_nhds (div_pos (by positivity) hM))
    have hc1 : ∀ᶠ H : Matrix (Fin d) (Fin m) ℝ in nhds 0,
        |-(1 / 2 : ℝ) * ((Φ H - Φ 0)ᵀ * Ψ H).trace| ≤ (c / 3) * ‖H‖ := by
      filter_upwards [hball1, hΦ_small] with H hH1 hH2
      have hHB : ‖Φ H - Φ 0‖ * (2 * ‖X_star‖ + ‖H‖) ≤ 2 * (c / 3) := by
        calc
          ‖Φ H - Φ 0‖ * (2 * ‖X_star‖ + ‖H‖)
            ≤ ((2 * (c / 3)) / (2 * ‖X_star‖ + 1)) * (2 * ‖X_star‖ + 1) :=
              mul_le_mul hH2 (by linarith) (by positivity) (div_nonneg (by positivity) hM.le)
          _ = 2 * (c / 3) := div_mul_cancel₀ _ hM.ne'
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc
        (1 / 2 : ℝ) * |((Φ H - Φ 0)ᵀ * Ψ H).trace|
          ≤ (1 / 2 : ℝ) * (‖Φ H - Φ 0‖ * ‖Ψ H‖) :=
            mul_le_mul_of_nonneg_left (abs_trace_transpose_mul_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (‖Φ H - Φ 0‖ * ((2 * ‖X_star‖ + ‖H‖) * ‖H‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hΨ_norm H) (norm_nonneg _)) (by norm_num)
        _ = ((1 / 2 : ℝ) * (‖Φ H - Φ 0‖ * (2 * ‖X_star‖ + ‖H‖))) * ‖H‖ := by ring
        _ ≤ ((1 / 2 : ℝ) * (2 * (c / 3))) * ‖H‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hHB (by norm_num)) (norm_nonneg _)
        _ = (c / 3) * ‖H‖ := by ring
    let K2 : ℝ := (1 / 2 : ℝ) * ‖Φ 0‖ + 1
    have hK2 : 0 < K2 := by positivity
    have hball2 : ∀ᶠ H : Matrix (Fin d) (Fin m) ℝ in nhds 0, ‖H‖ < (c / 3) / K2 :=
      Filter.Eventually.mono
        (Metric.ball_mem_nhds (0 : Matrix (Fin d) (Fin m) ℝ)
          (div_pos (div_pos hc three_pos) hK2))
        fun H hH ↦ by simpa [Metric.mem_ball, dist_zero_right] using hH
    have hc2 : ∀ᶠ H : Matrix (Fin d) (Fin m) ℝ in nhds 0,
        |(1 / 2 : ℝ) * ((Φ 0)ᵀ * (Hᵀ * H)).trace| ≤ (c / 3) * ‖H‖ := by
      filter_upwards [hball2] with H hlt
      have htr : |((Φ 0)ᵀ * (Hᵀ * H)).trace| ≤ ‖Φ 0‖ * ‖H‖ ^ 2 := by
        calc
          |((Φ 0)ᵀ * (Hᵀ * H)).trace| ≤ ‖Φ 0‖ * ‖Hᵀ * H‖ := abs_trace_transpose_mul_le _ _
          _ ≤ ‖Φ 0‖ * ‖H‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
                ((frobenius_norm_sq_transpose_mul_le H H).trans_eq (by ring))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc
        (1 / 2 : ℝ) * |((Φ 0)ᵀ * (Hᵀ * H)).trace|
          ≤ (1 / 2 : ℝ) * (‖Φ 0‖ * ‖H‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htr (by norm_num)
        _ ≤ (K2 * ‖H‖) * ‖H‖ := by
            have hK2ge : (1 / 2 : ℝ) * ‖Φ 0‖ ≤ K2 := by dsimp [K2]; linarith
            nlinarith [sq_nonneg ‖H‖]
        _ ≤ (K2 * ((c / 3) / K2)) * ‖H‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlt.le hK2.le) (norm_nonneg _)
        _ = (c / 3) * ‖H‖ := by rw [mul_div_cancel₀ _ hK2.ne']
    let K3 : ℝ := |β / 4| * (2 * ‖X_star‖ + 1) ^ 2 + 1
    have hK3 : 0 < K3 := by positivity
    have hball3 : ∀ᶠ H : Matrix (Fin d) (Fin m) ℝ in nhds 0, ‖H‖ < (c / 3) / K3 :=
      Filter.Eventually.mono
        (Metric.ball_mem_nhds (0 : Matrix (Fin d) (Fin m) ℝ)
          (div_pos (div_pos hc three_pos) hK3))
        fun H hH ↦ by simpa [Metric.mem_ball, dist_zero_right] using hH
    have hc3 : ∀ᶠ H : Matrix (Fin d) (Fin m) ℝ in nhds 0,
        |(β / 4) * ‖Ψ H‖ ^ 2| ≤ (c / 3) * ‖H‖ := by
      filter_upwards [hball1, hball3] with H hH1 hlt
      have hΨ_sq : ‖Ψ H‖ ^ 2 ≤ (2 * ‖X_star‖ + 1) ^ 2 * ‖H‖ ^ 2 := by
        have hle1 : ‖Ψ H‖ ≤ (2 * ‖X_star‖ + 1) * ‖H‖ :=
          (hΨ_norm H).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        nlinarith [norm_nonneg (Ψ H), norm_nonneg X_star, norm_nonneg H]
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖Ψ H‖)]
      calc
        |β / 4| * ‖Ψ H‖ ^ 2
          ≤ |β / 4| * ((2 * ‖X_star‖ + 1) ^ 2 * ‖H‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hΨ_sq (abs_nonneg _)
        _ ≤ (K3 * ‖H‖) * ‖H‖ := by
            have hK3ge : |β / 4| * (2 * ‖X_star‖ + 1) ^ 2 ≤ K3 := by dsimp [K3]; linarith
            nlinarith [sq_nonneg ‖H‖]
        _ ≤ (K3 * ((c / 3) / K3)) * ‖H‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlt.le hK3.le) (norm_nonneg _)
        _ = (c / 3) * ‖H‖ := by rw [mul_div_cancel₀ _ hK3.ne']
    filter_upwards [hc1, hc2, hc3] with H h1 h2 h3
    rw [hrem_eq H, Real.norm_eq_abs]
    have htri1 := abs_add_le
      (-(1 / 2 : ℝ) * ((Φ H - Φ 0)ᵀ * Ψ H).trace - (1 / 2 : ℝ) * ((Φ 0)ᵀ * (Hᵀ * H)).trace)
      ((β / 4) * ‖Ψ H‖ ^ 2)
    have htri2 := abs_sub
      (-(1 / 2 : ℝ) * ((Φ H - Φ 0)ᵀ * Ψ H).trace)
      ((1 / 2 : ℝ) * ((Φ 0)ᵀ * (Hᵀ * H)).trace)
    linarith
  have hobj_eq : exactPenaltyObj l gradL β = fun X ↦ l X + exactPenaltyTerm β (gradL X) X :=
    funext (exactPenaltyObj_def l gradL β)
  rw [hobj_eq]
  convert hl.add hpen using 1
  rw [sub_eq_add_neg, frobeniusDual_add]

/-- Every matrix of the form `-(X^* * Λ)` with `X^* ∈ stiefelSet d m` and symmetric `Λ` belongs
to the Fréchet normal cone `VariationalAnalysis.frechetNormalCone (stiefelSet d m) X^*`. -/
theorem neg_frobeniusDual_mem_frechetNormalCone_stiefelSet
    {X_star : Matrix (Fin d) (Fin m) ℝ} (hX : X_star ∈ stiefelSet d m)
    (Λ : Matrix (Fin m) (Fin m) ℝ) (hΛ : Λᵀ = Λ) :
    -frobeniusDual (X_star * Λ) ∈
      VariationalAnalysis.frechetNormalCone (stiefelSet d m) X_star := by
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨hX, fun ε hε ↦ ?_⟩
  let C : ℝ := (1 / 2 : ℝ) * ‖Λ‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun Y hY hnorm ↦ ?_⟩
  set Δ : Matrix (Fin d) (Fin m) ℝ := Y - X_star
  have horthoX : (X_star)ᵀ * X_star = 1 := mem_stiefelSet_iff.mp hX
  have horthoY : Yᵀ * Y = 1 := mem_stiefelSet_iff.mp hY
  have hY_eq : Y = X_star + Δ := (add_sub_cancel X_star Y).symm
  have hquad : (X_star)ᵀ * Δ + Δᵀ * X_star = -(Δᵀ * Δ) := by
    have h1 : (X_star + Δ)ᵀ * (X_star + Δ) = 1 := hY_eq ▸ horthoY
    have h2 :
        (X_star + Δ)ᵀ * (X_star + Δ) =
          1 + ((X_star)ᵀ * Δ + Δᵀ * X_star) + Δᵀ * Δ := by
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, horthoX]
      abel
    rw [h2] at h1
    exact eq_neg_of_add_eq_zero_left (add_left_cancel (a := (1 : Matrix (Fin m) (Fin m) ℝ))
      (by simpa [add_assoc] using h1))
  have htr_symm : (Λ * (Δᵀ * X_star)).trace = (Λ * ((X_star)ᵀ * Δ)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hΛ, Matrix.trace_mul_comm ((X_star)ᵀ * Δ) Λ]
  have htr_pair :
      2 * ((X_star * Λ)ᵀ * Δ).trace = -(Λᵀ * (Δᵀ * Δ)).trace := by
    rw [Matrix.transpose_mul, hΛ, Matrix.mul_assoc]
    have hsum :
        (Λ * ((X_star)ᵀ * Δ)).trace + (Λ * (Δᵀ * X_star)).trace =
          (Λ * ((X_star)ᵀ * Δ + Δᵀ * X_star)).trace := by
      rw [← Matrix.trace_add, Matrix.mul_add]
    rw [htr_symm, ← two_mul] at hsum
    rw [hsum, hquad, Matrix.mul_neg, Matrix.trace_neg]
  have hbound_quad : (-frobeniusDual (X_star * Λ)) Δ ≤ C * ‖Δ‖ ^ 2 := by
    change -(frobeniusDual (X_star * Λ) Δ) ≤ C * ‖Δ‖ ^ 2
    rw [frobeniusDual_apply]
    have hcs : |((X_star * Λ)ᵀ * Δ).trace| ≤ (1 / 2 : ℝ) * ‖Λ‖ * ‖Δ‖ ^ 2 := by
      have habs : 2 * |((X_star * Λ)ᵀ * Δ).trace| = |(Λᵀ * (Δᵀ * Δ)).trace| := by
        have h := congrArg abs htr_pair
        rwa [abs_mul, abs_of_pos two_pos, abs_neg] at h
      have h1 : |(Λᵀ * (Δᵀ * Δ)).trace| ≤ ‖Λ‖ * ‖Δᵀ * Δ‖ := abs_trace_transpose_mul_le _ _
      have h2 : ‖Δᵀ * Δ‖ ≤ ‖Δ‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
          ((frobenius_norm_sq_transpose_mul_le Δ Δ).trans_eq (by ring))
      have h3 : ‖Λ‖ * ‖Δᵀ * Δ‖ ≤ ‖Λ‖ * ‖Δ‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      linarith
    have hle_abs : -((X_star * Λ)ᵀ * Δ).trace ≤ |((X_star * Λ)ᵀ * Δ).trace| := neg_le_abs _
    have hC_ge : (1 / 2 : ℝ) * ‖Λ‖ ≤ C := by dsimp [C]; linarith
    nlinarith [sq_nonneg ‖Δ‖]
  calc
    (-frobeniusDual (X_star * Λ)) (Y - X_star)
      ≤ C * ‖Δ‖ ^ 2 := hbound_quad
    _ = (C * ‖Δ‖) * ‖Δ‖ := by ring
    _ ≤ (C * (ε / C)) * ‖Δ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm.le hC.le) (norm_nonneg _)
    _ = ε * ‖Y - X_star‖ := by rw [mul_div_cancel₀ _ hC.ne']

private lemma frobenius_norm_mul_le {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hT : ‖Aᵀ‖ = ‖A‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm, ← frobenius_norm_sq_eq_trace_transpose_mul]
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    simpa [Matrix.transpose_transpose, hT, mul_pow] using frobenius_norm_sq_transpose_mul_le Aᵀ B
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma frobenius_norm_transpose_eq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_transpose,
    Matrix.trace_mul_comm, ← frobenius_norm_sq_eq_trace_transpose_mul]

private lemma symmMultiplier_tangent_proj_skew {u : Matrix (Fin d) (Fin m) ℝ}
    (hu : u ∈ stiefelSet d m) (W : Matrix (Fin d) (Fin m) ℝ) :
    uᵀ * (W - u * symmMultiplier W u) + (W - u * symmMultiplier W u)ᵀ * u = 0 := by
  have hortho : uᵀ * u = 1 := mem_stiefelSet_iff.mp hu
  rw [Matrix.mul_sub, ← Matrix.mul_assoc uᵀ u, hortho, Matrix.one_mul,
    Matrix.transpose_sub, Matrix.transpose_mul, symmMultiplier_transpose,
    Matrix.sub_mul, Matrix.mul_assoc _ uᵀ u, hortho, Matrix.mul_one, symmMultiplier_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  ring

private lemma add_smul_transpose_mul_self_sub_one {u T : Matrix (Fin d) (Fin m) ℝ}
    (hu : u ∈ stiefelSet d m) (htan : uᵀ * T + Tᵀ * u = 0) (t : ℝ) :
    (u + t • T)ᵀ * (u + t • T) - 1 = (t ^ 2) • (Tᵀ * T) := by
  have hortho : uᵀ * u = 1 := mem_stiefelSet_iff.mp hu
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    hortho, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, add_assoc 1]
  rw [add_sub_cancel_left, ← add_assoc, ← smul_add, htan, smul_zero, zero_add, smul_smul, ← sq]

private lemma stiefel_tangent_ortho_of_mem_frechetNormalCone {u T : Matrix (Fin d) (Fin m) ℝ}
    (hu : u ∈ stiefelSet d m) (htan : uᵀ * T + Tᵀ * u = 0)
    {η : FrobeniusDualSpace (Matrix (Fin d) (Fin m) ℝ)}
    (hη : η ∈ VariationalAnalysis.frechetNormalCone (stiefelSet d m) u) :
    η T = 0 := by
  have hm : m ≤ d := (stiefelSet_nonempty_iff d m).mp ⟨u, hu⟩
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hη
  have hone_side : ∀ T' : Matrix (Fin d) (Fin m) ℝ,
      uᵀ * T' + T'ᵀ * u = 0 → η T' ≤ 0 := by
    intro T' hT'
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let K : ℝ := ‖T'ᵀ * T'‖
    let C : ℝ := ‖T'‖ + K + 1
    have hK : 0 ≤ K := norm_nonneg _
    have hC : 0 < C := by positivity
    obtain ⟨δ, hδ, hstep⟩ := hη.2 (ε / (2 * C)) (by positivity)
    let t : ℝ := min 1 (min (δ / (2 * C)) (ε / (2 * (‖η‖ * K + 1))))
    have ht_pos : 0 < t := by positivity
    have ht_one : t ≤ 1 := min_le_left _ _
    have ht_delta : t ≤ δ / (2 * C) := (min_le_right _ _).trans (min_le_left _ _)
    have ht_eps : t ≤ ε / (2 * (‖η‖ * K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    let X_t : Matrix (Fin d) (Fin m) ℝ := u + t • T'
    obtain ⟨Y_t, hYt_mem, hYt_diff, _⟩ := exists_stiefel_approx_of_card_le hm X_t
    have hXt_err : ‖X_tᵀ * X_t - 1‖ = t ^ 2 * K := by
      rw [add_smul_transpose_mul_self_sub_one hu hT' t, norm_smul,
        Real.norm_of_nonneg (sq_nonneg t)]
    have hYt_Xt : ‖Y_t - X_t‖ ≤ t ^ 2 * K := by
      rw [norm_sub_rev]
      have hsq : ‖X_t - Y_t‖ ^ 2 ≤ (t ^ 2 * K) ^ 2 := by
        simpa [hXt_err] using hYt_diff
      nlinarith [norm_nonneg (X_t - Y_t), mul_nonneg (sq_nonneg t) hK]
    have hYt_diff_u : Y_t - u = t • T' + (Y_t - X_t) := by
      dsimp only [X_t]; abel
    have hYt_u : ‖Y_t - u‖ ≤ t * C := by
      have ht2 : t ^ 2 ≤ t := by nlinarith
      calc
        ‖Y_t - u‖ = ‖t • T' + (Y_t - X_t)‖ := by rw [hYt_diff_u]
        _ ≤ ‖t • T'‖ + ‖Y_t - X_t‖ := norm_add_le _ _
        _ ≤ t * ‖T'‖ + t ^ 2 * K := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
            exact add_le_add le_rfl hYt_Xt
        _ ≤ t * ‖T'‖ + t * K := by
            nlinarith [hK]
        _ ≤ t * C := by
            dsimp only [C]
            nlinarith [ht_pos]
    have hYt_lt : ‖Y_t - u‖ < δ := by
      have hle : t * C ≤ δ / 2 := by
        calc
          t * C ≤ (δ / (2 * C)) * C := mul_le_mul_of_nonneg_right ht_delta hC.le
          _ = δ / 2 := by field_simp [hC.ne']
      linarith
    have hcone := hstep Y_t hYt_mem hYt_lt
    have heval : η (Y_t - u) = t * η T' + η (Y_t - X_t) := by
      rw [hYt_diff_u, map_add, map_smul, smul_eq_mul]
    have hrem : |η (Y_t - X_t)| ≤ t * (ε / 2) := by
      have h1 : |η (Y_t - X_t)| ≤ ‖η‖ * ‖Y_t - X_t‖ := η.le_opNorm _
      have h2 : ‖η‖ * ‖Y_t - X_t‖ ≤ t ^ 2 * (‖η‖ * K) := by
        have hm1 := mul_le_mul_of_nonneg_left hYt_Xt (norm_nonneg η)
        linarith
      have ht2 : t * (‖η‖ * K) ≤ ε / 2 := by
        have hm1 : 0 < ‖η‖ * K + 1 := by positivity
        calc
          t * (‖η‖ * K) ≤ (ε / (2 * (‖η‖ * K + 1))) * (‖η‖ * K) :=
              mul_le_mul_of_nonneg_right ht_eps (by positivity)
          _ = (ε / 2) * ((‖η‖ * K) / (‖η‖ * K + 1)) := by field_simp [hm1.ne']
          _ ≤ (ε / 2) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hm1).2 (by linarith)) (by positivity)
          _ = ε / 2 := mul_one _
      calc
        |η (Y_t - X_t)| ≤ t ^ 2 * (‖η‖ * K) := h1.trans h2
        _ = t * (t * (‖η‖ * K)) := by ring
        _ ≤ t * (ε / 2) := mul_le_mul_of_nonneg_left ht2 ht_pos.le
    have hmain : (ε / (2 * C)) * ‖Y_t - u‖ ≤ t * (ε / 2) := by
      calc
        (ε / (2 * C)) * ‖Y_t - u‖ ≤ (ε / (2 * C)) * (t * C) :=
            mul_le_mul_of_nonneg_left hYt_u (by positivity)
        _ = t * (ε / 2) := by field_simp [hC.ne']
    have hprod : t * η T' ≤ t * ε := by
      have hrem_neg : -(η (Y_t - X_t)) ≤ |η (Y_t - X_t)| := neg_le_abs _
      linarith
    exact le_of_mul_le_mul_left hprod ht_pos
  have hle : η T ≤ 0 := hone_side T htan
  have hge : η (-T) ≤ 0 := by
    refine hone_side (-T) ?_
    rw [Matrix.mul_neg, Matrix.transpose_neg, Matrix.neg_mul, ← neg_add, htan, neg_zero]
  rw [map_neg] at hge
  linarith

private lemma stiefel_tangent_ortho_of_mem_limitingNormalCone
    {X_star T : Matrix (Fin d) (Fin m) ℝ}
    (htan : X_starᵀ * T + Tᵀ * X_star = 0)
    {ξ : FrobeniusDualSpace (Matrix (Fin d) (Fin m) ℝ)}
    (hξ : ξ ∈ VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star) :
    ξ T = 0 := by
  by_contra hne
  have hpos : 0 < |ξ T| := abs_pos.mpr hne
  rw [VariationalAnalysis.mem_limitingNormalCone_iff] at hξ
  obtain ⟨u_seq, η_seq, hη, hu_lim, hη_lim⟩ := hξ
  let M : ℝ := ‖ξ‖ + (‖X_star‖ + 1) * ‖T‖ + ‖T‖ + 1
  have hM : 0 < M := by positivity
  let δ₁ : ℝ := min 1 (|ξ T| / (4 * M))
  let δ₂ : ℝ := min 1 (|ξ T| / (4 * M ^ 2))
  have hη_ev : ∀ᶠ k in Filter.atTop, dist (η_seq k) ξ < δ₁ :=
    hη_lim.eventually (Metric.ball_mem_nhds ξ (by positivity))
  have hu_ev : ∀ᶠ k in Filter.atTop, dist (u_seq k) X_star < δ₂ :=
    hu_lim.eventually (Metric.ball_mem_nhds X_star (by positivity))
  obtain ⟨k, hk1, hk2⟩ := (hη_ev.and hu_ev).exists
  have huk_mem : u_seq k ∈ stiefelSet d m := by
    have hk := hη k
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hk
    exact hk.1
  let T_k : Matrix (Fin d) (Fin m) ℝ := T - u_seq k * symmMultiplier T (u_seq k)
  have hzero : η_seq k T_k = 0 :=
    stiefel_tangent_ortho_of_mem_frechetNormalCone huk_mem
      (symmMultiplier_tangent_proj_skew huk_mem T) (hη k)
  rw [dist_eq_norm] at hk1 hk2
  have hnorm_diff : ‖ξ - η_seq k‖ ≤ |ξ T| / (4 * M) := by
    rw [norm_sub_rev]
    exact hk1.le.trans (min_le_right _ _)
  have hnorm_ηk : ‖η_seq k‖ ≤ M := by
    have hle1 : ‖η_seq k - ξ‖ ≤ 1 := hk1.le.trans (min_le_left _ _)
    calc
      ‖η_seq k‖ = ‖(η_seq k - ξ) + ξ‖ := by congr 1; abel
      _ ≤ ‖η_seq k - ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ 1 + ‖ξ‖ := add_le_add hle1 le_rfl
      _ ≤ M := by
          dsimp [M]
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ‖X_star‖ + 1) (norm_nonneg T),
            norm_nonneg T]
  have hnorm_uk : ‖u_seq k‖ ≤ ‖X_star‖ + 1 := by
    have hle1 : ‖u_seq k - X_star‖ ≤ 1 := hk2.le.trans (min_le_left _ _)
    calc
      ‖u_seq k‖ = ‖(u_seq k - X_star) + X_star‖ := by congr 1; abel
      _ ≤ ‖u_seq k - X_star‖ + ‖X_star‖ := norm_add_le _ _
      _ ≤ 1 + ‖X_star‖ := add_le_add hle1 le_rfl
      _ = ‖X_star‖ + 1 := add_comm _ _
  have hsymm_eq :
      symmMultiplier T (u_seq k) =
        (1 / 2 : ℝ) • ((u_seq k - X_star)ᵀ * T + Tᵀ * (u_seq k - X_star)) := by
    rw [symmMultiplier_def]
    congr 1
    calc
      (u_seq k)ᵀ * T + Tᵀ * u_seq k
        = ((u_seq k - X_star) + X_star)ᵀ * T + Tᵀ * ((u_seq k - X_star) + X_star) := by
            simp [sub_add_cancel]
      _ = (u_seq k - X_star)ᵀ * T + Tᵀ * (u_seq k - X_star) + (X_starᵀ * T + Tᵀ * X_star) := by
            simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
            abel
      _ = (u_seq k - X_star)ᵀ * T + Tᵀ * (u_seq k - X_star) := by rw [htan, add_zero]
  have hsymm_le : ‖symmMultiplier T (u_seq k)‖ ≤ ‖T‖ * ‖u_seq k - X_star‖ := by
    rw [hsymm_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 : ‖(u_seq k - X_star)ᵀ * T‖ ≤ ‖u_seq k - X_star‖ * ‖T‖ := by
      calc
        ‖(u_seq k - X_star)ᵀ * T‖ ≤ ‖(u_seq k - X_star)ᵀ‖ * ‖T‖ := frobenius_norm_mul_le _ _
        _ = ‖u_seq k - X_star‖ * ‖T‖ := by rw [frobenius_norm_transpose_eq]
    have h2 : ‖Tᵀ * (u_seq k - X_star)‖ ≤ ‖T‖ * ‖u_seq k - X_star‖ := by
      calc
        ‖Tᵀ * (u_seq k - X_star)‖ ≤ ‖Tᵀ‖ * ‖u_seq k - X_star‖ := frobenius_norm_mul_le _ _
        _ = ‖T‖ * ‖u_seq k - X_star‖ := by rw [frobenius_norm_transpose_eq]
    have hadd := norm_add_le ((u_seq k - X_star)ᵀ * T) (Tᵀ * (u_seq k - X_star))
    linarith
  have hTk_le : ‖T - T_k‖ ≤ |ξ T| / (4 * M) := by
    have heq : T - T_k = u_seq k * symmMultiplier T (u_seq k) := by
      dsimp only [T_k]; abel
    have huk_diff : ‖u_seq k - X_star‖ ≤ |ξ T| / (4 * M ^ 2) := hk2.le.trans (min_le_right _ _)
    have hM_prod : (‖X_star‖ + 1) * ‖T‖ ≤ M := by
      dsimp [M]; linarith [norm_nonneg ξ, norm_nonneg T]
    calc
      ‖T - T_k‖ = ‖u_seq k * symmMultiplier T (u_seq k)‖ := by rw [heq]
      _ ≤ ‖u_seq k‖ * ‖symmMultiplier T (u_seq k)‖ := frobenius_norm_mul_le _ _
      _ ≤ (‖X_star‖ + 1) * (‖T‖ * ‖u_seq k - X_star‖) :=
          mul_le_mul hnorm_uk hsymm_le (norm_nonneg _) (by positivity)
      _ = ((‖X_star‖ + 1) * ‖T‖) * ‖u_seq k - X_star‖ := by ring
      _ ≤ M * (|ξ T| / (4 * M ^ 2)) :=
          mul_le_mul hM_prod huk_diff (norm_nonneg _) hM.le
      _ = |ξ T| / (4 * M) := by field_simp [hM.ne']
  have heq : ξ T = (ξ - η_seq k) T + η_seq k (T - T_k) := by
    rw [sub_apply, map_sub]
    linarith [hzero]
  have hb1 : |(ξ - η_seq k) T| ≤ |ξ T| / 4 := by
    have hop : |(ξ - η_seq k) T| ≤ ‖ξ - η_seq k‖ * ‖T‖ := (ξ - η_seq k).le_opNorm T
    have hTM : ‖T‖ ≤ M := by
      dsimp [M]
      linarith [norm_nonneg ξ, mul_nonneg (by positivity : (0 : ℝ) ≤ ‖X_star‖ + 1) (norm_nonneg T)]
    calc
      |(ξ - η_seq k) T| ≤ ‖ξ - η_seq k‖ * ‖T‖ := hop
      _ ≤ (|ξ T| / (4 * M)) * M := mul_le_mul hnorm_diff hTM (norm_nonneg _) (by positivity)
      _ = |ξ T| / 4 := by field_simp [hM.ne']
  have hb2 : |η_seq k (T - T_k)| ≤ |ξ T| / 4 := by
    have hop : |η_seq k (T - T_k)| ≤ ‖η_seq k‖ * ‖T - T_k‖ := (η_seq k).le_opNorm _
    calc
      |η_seq k (T - T_k)| ≤ ‖η_seq k‖ * ‖T - T_k‖ := hop
      _ ≤ M * (|ξ T| / (4 * M)) := mul_le_mul hnorm_ηk hTk_le (norm_nonneg _) hM.le
      _ = |ξ T| / 4 := by field_simp [hM.ne']
  have htri : |ξ T| ≤ |(ξ - η_seq k) T| + |η_seq k (T - T_k)| := heq ▸ abs_add_le _ _
  linarith

private lemma trace_symm_mul_skew_eq_zero {m : ℕ} {S K : Matrix (Fin m) (Fin m) ℝ}
    (hS : Sᵀ = S) (hK : Kᵀ = -K) :
    (S * K).trace = 0 := by
  have htr : (S * K).trace = -(S * K).trace := by
    calc
      (S * K).trace = ((S * K)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Kᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
      _ = ((-K) * S).trace := by rw [hS, hK]
      _ = -(K * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(S * K).trace := by rw [Matrix.trace_mul_comm]
  linarith

/-- Exact normal-cone membership characterization on the Stiefel manifold `stiefelSet d m`:
`-frobeniusDual G ∈ limitingNormalCone (stiefelSet d m) X^*` if and only if the Riemannian
gradient `G - X^* * symmMultiplier G X^*` vanishes. -/
theorem neg_frobeniusDual_mem_limitingNormalCone_stiefelSet_iff
    {X_star : Matrix (Fin d) (Fin m) ℝ} (hX : X_star ∈ stiefelSet d m)
    (G : Matrix (Fin d) (Fin m) ℝ) :
    -frobeniusDual G ∈ VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star ↔
      G - X_star * symmMultiplier G X_star = 0 := by
  constructor
  · intro hG
    let R : Matrix (Fin d) (Fin m) ℝ := G - X_star * symmMultiplier G X_star
    have htan : X_starᵀ * R + Rᵀ * X_star = 0 := symmMultiplier_tangent_proj_skew hX G
    have hzero : (-frobeniusDual G) R = 0 :=
      stiefel_tangent_ortho_of_mem_limitingNormalCone htan hG
    have hG_eq : G = R + X_star * symmMultiplier G X_star := by
      dsimp only [R]; abel
    have hskew : (X_starᵀ * R)ᵀ = -(X_starᵀ * R) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      exact eq_neg_of_add_eq_zero_right htan
    have hortho_tr : ((X_star * symmMultiplier G X_star)ᵀ * R).trace = 0 := by
      rw [Matrix.transpose_mul, symmMultiplier_transpose, Matrix.mul_assoc]
      exact trace_symm_mul_skew_eq_zero (symmMultiplier_transpose G X_star) hskew
    have hsq : ‖R‖ ^ 2 = 0 := by
      change -(frobeniusDual G R) = 0 at hzero
      rw [frobeniusDual_apply, hG_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
        hortho_tr, add_zero, ← frobenius_norm_sq_eq_trace_transpose_mul] at hzero
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hzero
    have hG_eq : G = X_star * symmMultiplier G X_star := sub_eq_zero.mp hzero
    rw [hG_eq]
    exact VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone (stiefelSet d m) X_star
      (neg_frobeniusDual_mem_frechetNormalCone_stiefelSet hX _ (symmMultiplier_transpose G X_star))

/-- Exact first-order stationarity equivalence on the Stiefel manifold `\mathcal{M}` inside the
interior of $\mathcal{B}_\rho$ ($\sqrt{m} < \rho$, `\cite[Theorem 3.1]{xiao2022class}`,
`\eqref{KKTX}`): when $X^* \in \mathcal{M}$ and $\sqrt{m} < \rho$, first-order stationarity for
`exactPenaltyObj l gradL β` on $\mathcal{B}_\rho$ is equivalent to $\nabla l(X^*) - X^*
\Lambda(X^*) = 0$ and $-\nabla l(X^*) \in \mathrm{N}_{\mathcal{M}}(X^*)$. Note that without
assuming $X^* \in \mathcal{M}$ (or a proximity/second-order qualification), interior stationary
points of `exactPenaltyObj` need not lie in $\mathcal{M}$ (see `README.md#formalization-notes`).
-/
theorem stiefel_stationarity_iff_exactPenalty_stationarity
    {gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ}
    {ρ β : ℝ} (hρ : Real.sqrt m < ρ)
    {X_star : Matrix (Fin d) (Fin m) ℝ} (hX : X_star ∈ stiefelSet d m) :
    -frobeniusDual (approxPenaltyGrad β (gradL X_star) X_star) ∈
        VariationalAnalysis.limitingNormalCone (frobBall d m ρ) X_star ↔
      gradL X_star - X_star * symmMultiplier (gradL X_star) X_star = 0 ∧
        -frobeniusDual (gradL X_star) ∈
          VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star := by
  have hnorm_X : ‖X_star‖ < ρ := by
    rw [← Real.sqrt_sq (norm_nonneg X_star), frobenius_norm_sq_of_mem_stiefelSet hX]
    exact hρ
  have hnhds : frobBall d m ρ ∈ nhds X_star := by
    rw [frobBall_eq_closedBall]
    exact Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_X))
      Metric.ball_subset_closedBall
  have hcone_zero : VariationalAnalysis.limitingNormalCone (frobBall d m ρ) X_star = {0} := by
    rw [VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
        (convex_frobBall d m ρ) (stiefelSet_subset_frobBall hρ.le hX),
      VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds hnhds]
  rw [hcone_zero, Set.mem_singleton_iff, neg_eq_zero,
    approxPenaltyGrad_eq_of_mem_stiefelSet β (gradL X_star) hX,
    frobeniusDual_eq_zero_iff,
    neg_frobeniusDual_mem_limitingNormalCone_stiefelSet_iff hX]
  tauto

/-- One-way first-order stationarity implication on $\mathcal{M}$ (`\eqref{KKTX}`,
`PR.tex:1555-1562`): if $X^* \in \mathcal{M}$ lies in the interior of $\mathcal{B}_\rho$
($\sqrt{m} < \rho$) and satisfies first-order stationarity for `exactPenaltyObj l gradL β` on
$\mathcal{B}_\rho$, then $\nabla l(X^*) - X^* \Lambda(X^*) = 0$ and
$-\nabla l(X^*) \in \mathrm{N}_{\mathcal{M}}(X^*)$. -/
theorem stiefel_stationarity_of_exactPenalty_stationarity
    {gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ}
    {ρ β : ℝ} (hρ : Real.sqrt m < ρ)
    {X_star : Matrix (Fin d) (Fin m) ℝ} (hX : X_star ∈ stiefelSet d m)
    (hstat : -frobeniusDual (approxPenaltyGrad β (gradL X_star) X_star) ∈
      VariationalAnalysis.limitingNormalCone (frobBall d m ρ) X_star) :
    gradL X_star - X_star * symmMultiplier (gradL X_star) X_star = 0 ∧
      -frobeniusDual (gradL X_star) ∈
        VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star :=
  (stiefel_stationarity_iff_exactPenalty_stationarity hρ hX).mp hstat

/-- One-way implication for local minimizers on $\mathcal{M}$: any local minimizer $X^* \in
\mathcal{M}$ of `exactPenaltyObj l gradL β` on $\mathcal{B}_\rho$ with $\sqrt{m} < \rho$ satisfies
KKT stationarity `-\mathrm{frobeniusDual}(\nabla l(X^*)) \in \mathrm{N}_{\mathcal{M}}(X^*)`
(`\eqref{KKTX}`). -/
theorem stiefel_stationarity_of_exactPenalty_isLocalMinOn
    {l : Matrix (Fin d) (Fin m) ℝ → ℝ}
    {gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ}
    {ρ β : ℝ} (hρ : Real.sqrt m < ρ)
    {X_star : Matrix (Fin d) (Fin m) ℝ} (hX : X_star ∈ stiefelSet d m)
    (hl : HasFDerivAt l (frobeniusDual (gradL X_star)) X_star)
    (hgrad : DifferentiableAt ℝ gradL X_star)
    (hmin : IsLocalMinOn (exactPenaltyObj l gradL β) (frobBall d m ρ) X_star) :
    gradL X_star - X_star * symmMultiplier (gradL X_star) X_star = 0 ∧
      -frobeniusDual (gradL X_star) ∈
        VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star := by
  have hfderiv := hasFDerivAt_exactPenaltyObj_of_mem_stiefelSet β hX hl hgrad
  rw [← approxPenaltyGrad_eq_of_mem_stiefelSet β (gradL X_star) hX] at hfderiv
  have hfrechet :=
    VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      (stiefelSet_subset_frobBall hρ.le hX) hmin hfderiv
  exact stiefel_stationarity_of_exactPenalty_stationarity hρ hX
    (VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone
      (frobBall d m ρ) X_star hfrechet)

/-- Global-minimizer feasibility and KKT stationarity transfer without pre-assuming
$X^* \in \mathcal{M}$: under the penalty threshold $2\lambda_0(\rho + 2) + 4 L_g < \beta$, any
global minimizer $X^* \in \mathcal{B}_\rho$ of `exactPenaltyObj l gradL β` automatically satisfies
$X^* \in \mathcal{M}$, minimizes $l$ on $\mathcal{M}$, and satisfies KKT stationarity
`\eqref{KKTX}`. -/
theorem stiefel_stationarity_of_exactPenalty_isMinOn
    {l : Matrix (Fin d) (Fin m) ℝ → ℝ}
    {gradL : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ}
    {ρ lam₀ L_g β : ℝ} (hm : m ≤ d) (hρ : Real.sqrt m ≤ ρ) (hLg : 0 ≤ L_g)
    (hl : ∀ X ∈ frobBall d m ρ, HasFDerivAt l (frobeniusDual (gradL X)) X)
    (hbound : ∀ X ∈ frobBall d m ρ, ‖gradL X‖ ≤ lam₀)
    (hlip : ∀ X₁ ∈ frobBall d m ρ, ∀ X₂ ∈ frobBall d m ρ,
      ‖gradL X₁ - gradL X₂‖ ≤ L_g * ‖X₁ - X₂‖)
    (hβ : 2 * lam₀ * (ρ + 2) + 4 * L_g < β)
    {X_star : Matrix (Fin d) (Fin m) ℝ} (hX : X_star ∈ frobBall d m ρ)
    (hmin : IsMinOn (exactPenaltyObj l gradL β) (frobBall d m ρ) X_star) :
    X_star ∈ stiefelSet d m ∧
      IsMinOn l (stiefelSet d m) X_star ∧
      gradL X_star - X_star * symmMultiplier (gradL X_star) X_star = 0 ∧
      -frobeniusDual (gradL X_star) ∈
        VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star := by
  obtain ⟨hX_stiefel, hmin_stiefel⟩ :=
    (exactPenaltyObj_isMinOn_iff hm hρ hLg hl hbound hlip hβ hX).mp hmin
  have hloc : IsLocalMinOn l (stiefelSet d m) X_star :=
    eventually_nhdsWithin_of_forall fun W hW ↦ hmin_stiefel hW
  have hkkt : -frobeniusDual (gradL X_star) ∈
      VariationalAnalysis.limitingNormalCone (stiefelSet d m) X_star :=
    VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone (stiefelSet d m) X_star
      (VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
        hX_stiefel hloc (hl X_star hX))
  have hriem := (neg_frobeniusDual_mem_limitingNormalCone_stiefelSet_iff hX_stiefel
    (gradL X_star)).mp hkkt
  exact ⟨hX_stiefel, hmin_stiefel, hriem, hkkt⟩

end ExactPenaltyEquivalence

end Papers.arxiv_2501_00726
