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

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Papers.arxiv_2501_00726.Defs
public import Papers.arxiv_2501_00726.Subproblems
public import Papers.arxiv_2501_00726.ExactPenalty

/-!
# Penalty Bounds, Sufficient Decrease, Boundedness, and Vanishing Steps

Formalization of the Section 3.3 norm and Lipschitz bounds `\eqref{SCA1}`, the global minimizer
bridge from Algorithm 2 (`\eqref{penc-x}`) to the Stiefel subproblem `\eqref{sub-x}`, the
composite objective $f + \delta_{\mathcal{M} \times \mathcal{S} \times \mathcal{R}}$, and
Theorem 1(a)–(c) from *Enhancing Unsupervised Feature Selection via Double
Sparsity Constrained Optimization* (`arXiv:2501.00726v1`).

## Main declarations
- `Papers.arxiv_2501_00726.lambda0`, `lambda1`, `lambda2`: supremum bounds `\eqref{SCA1}` on
  $\mathcal{B}_\rho$ with boundedness and `≥ 1` guarantees.
- `Papers.arxiv_2501_00726.exactPenalty_isMinOn_implies_subproblemXObj_isMinOn`: bridge
  showing global minimizers of `\eqref{penc-x}` on $\mathcal{B}_\rho$ solve `\eqref{sub-x}`.
- `Papers.arxiv_2501_00726.dscofsCompositeObj`: extended-real composite objective
  $f(X, Y, Z) + \delta_{\mathcal{M}}(X) + \delta_{\mathcal{S}}(Y) + \delta_{\mathcal{R}}(Z)$.
- `Papers.arxiv_2501_00726.IsDscofsAmaSeq.sweep_descent`, `antitone_penaltyObj`,
  `strict_descent_of_ne`, `tendsto_penaltyObj`, `composite_H1`: Theorem 1(a) sharp blockwise
  and full-sweep sufficient decrease (correcting the missing $\mu_1, \mu_2$ scaling factors).
- `Papers.arxiv_2501_00726.IsDscofsAmaSeq.isBounded`: Theorem 1(b) boundedness of iterates.
- `Papers.arxiv_2501_00726.IsDscofsAmaSeq.summable_step_sq`, `tendsto_step_zero`,
  `tendsto_frobenius_step_zero`: Theorem 1(c) summable squared steps and vanishing step sizes.

## Source correspondence
- Section 3.3 (`PR.tex:459-491`, `\eqref{SCA1}`, Theorem 1(a)–(c) `\label{Theor1}`):
  supremum bounds, descent, boundedness, and iterate differences.
- Appendix (`PR.tex:1427-1508`, `\eqref{fxyz-x}`, `\eqref{fxyz-xyz}`):
  blockwise decrease, sequence boundedness, and finite-sum argument.

## Formalization Notes
In `\eqref{fxyz-x}`, `\eqref{fxyz-xyz}`, and Theorem 1(a), the paper omits the factors $\mu_1$
and $\mu_2$ on the $Y$- and $Z$-proximal terms and states "strictly nonincreasing"; see
`Papers.arxiv_2501_00726.Convergence` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_00726

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Section 3.3 Bounds `\eqref{SCA1}` and Algorithm 2 to Algorithm 1 Bridge -/

section BoundsAndBridge

variable {d m n : ℕ}

private lemma frobenius_norm_mul_le {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg B))

/-- Difference formula for `gradStiefelSubObj` eliminating the anchor iterates `(X_cur, Y_cur,
Z_cur)`. -/
theorem gradStiefelSubObj_sub (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X₁ X₂ : Matrix (Fin d) (Fin m) ℝ) :
    gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁ -
        gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂ =
      (-2 : ℝ) • (A * Aᵀ * (X₁ - X₂)) + (2 * (μ₁ + μ₂ + τ₁)) • (X₁ - X₂) := by
  have hmul : A * Aᵀ * (X₁ - X₂) = A * Aᵀ * X₁ - A * Aᵀ * X₂ := Matrix.mul_sub _ _ _
  rw [gradStiefelSubObj_def, gradStiefelSubObj_def, gradX_def, gradX_def, hmul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Global Frobenius Lipschitz continuity of `gradStiefelSubObj` with explicit constant
$L_g = 2\|A\|_{\mathrm{F}}^2 + 2|\mu_1 + \mu_2 + \tau_1|$. -/
theorem norm_gradStiefelSubObj_sub_le (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X₁ X₂ : Matrix (Fin d) (Fin m) ℝ) :
    ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁ -
        gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂‖ ≤
      (2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) * ‖X₁ - X₂‖ := by
  rw [gradStiefelSubObj_sub]
  have hAAt : ‖A * Aᵀ‖ ≤ ‖A‖ ^ 2 := by
    have hT : ‖Aᵀ‖ = ‖A‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm, ← frobenius_norm_sq_eq_trace_transpose_mul]
    simpa [hT, sq] using frobenius_norm_mul_le A Aᵀ
  have h1 : ‖(-2 : ℝ) • (A * Aᵀ * (X₁ - X₂))‖ ≤ 2 * ‖A‖ ^ 2 * ‖X₁ - X₂‖ := by
    rw [norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num]
    calc
      2 * ‖A * Aᵀ * (X₁ - X₂)‖
        ≤ 2 * (‖A * Aᵀ‖ * ‖X₁ - X₂‖) :=
            mul_le_mul_of_nonneg_left (frobenius_norm_mul_le _ _) (by norm_num)
      _ ≤ 2 * (‖A‖ ^ 2 * ‖X₁ - X₂‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hAAt (norm_nonneg _)) (by norm_num)
      _ = 2 * ‖A‖ ^ 2 * ‖X₁ - X₂‖ := by ring
  have h2 : ‖(2 * (μ₁ + μ₂ + τ₁)) • (X₁ - X₂)‖ = 2 * |μ₁ + μ₂ + τ₁| * ‖X₁ - X₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, mul_assoc]
  calc
    ‖(-2 : ℝ) • (A * Aᵀ * (X₁ - X₂)) + (2 * (μ₁ + μ₂ + τ₁)) • (X₁ - X₂)‖
      ≤ ‖(-2 : ℝ) • (A * Aᵀ * (X₁ - X₂))‖ + ‖(2 * (μ₁ + μ₂ + τ₁)) • (X₁ - X₂)‖ :=
          norm_add_le _ _
    _ ≤ 2 * ‖A‖ ^ 2 * ‖X₁ - X₂‖ + 2 * |μ₁ + μ₂ + τ₁| * ‖X₁ - X₂‖ := add_le_add h1 h2.le
    _ = (2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) * ‖X₁ - X₂‖ := by ring

/-- Spectral-norm Lipschitz continuity of `gradStiefelSubObj`. -/
private lemma spectralNorm_gradStiefelSubObj_sub_le (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X₁ X₂ : Matrix (Fin d) (Fin m) ℝ) :
    Matrix.spectralNorm (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁ -
        gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂) ≤
      (2 * Matrix.spectralNorm A ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) * Matrix.spectralNorm (X₁ - X₂) := by
  rw [gradStiefelSubObj_sub]
  have h1 : Matrix.spectralNorm ((-2 : ℝ) • (A * Aᵀ * (X₁ - X₂))) ≤
      2 * Matrix.spectralNorm A ^ 2 * Matrix.spectralNorm (X₁ - X₂) := by
    rw [Matrix.spectralNorm_smul, show |(-2 : ℝ)| = 2 by norm_num]
    calc
      2 * Matrix.spectralNorm (A * Aᵀ * (X₁ - X₂))
        ≤ 2 * (Matrix.spectralNorm (A * Aᵀ) * Matrix.spectralNorm (X₁ - X₂)) :=
            mul_le_mul_of_nonneg_left (Matrix.spectralNorm_mul_le _ _) (by norm_num)
      _ = 2 * Matrix.spectralNorm A ^ 2 * Matrix.spectralNorm (X₁ - X₂) := by
            rw [Matrix.spectralNorm_mul_transpose_self]; ring
  have h2 : Matrix.spectralNorm ((2 * (μ₁ + μ₂ + τ₁)) • (X₁ - X₂)) =
      2 * |μ₁ + μ₂ + τ₁| * Matrix.spectralNorm (X₁ - X₂) := by
    rw [Matrix.spectralNorm_smul, abs_mul, abs_of_pos two_pos, mul_assoc]
  calc
    Matrix.spectralNorm ((-2 : ℝ) • (A * Aᵀ * (X₁ - X₂)) + (2 * (μ₁ + μ₂ + τ₁)) • (X₁ - X₂))
      ≤ Matrix.spectralNorm ((-2 : ℝ) • (A * Aᵀ * (X₁ - X₂))) +
          Matrix.spectralNorm ((2 * (μ₁ + μ₂ + τ₁)) • (X₁ - X₂)) :=
          Matrix.spectralNorm_add_le _ _
    _ ≤ 2 * Matrix.spectralNorm A ^ 2 * Matrix.spectralNorm (X₁ - X₂) +
          2 * |μ₁ + μ₂ + τ₁| * Matrix.spectralNorm (X₁ - X₂) := add_le_add h1 h2.le
    _ = (2 * Matrix.spectralNorm A ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) * Matrix.spectralNorm (X₁ - X₂) := by
          ring

/-- Uniform Frobenius norm bound on `gradStiefelSubObj` over `frobBall d m ρ`. -/
private lemma norm_gradStiefelSubObj_le_on_frobBall (A : Matrix (Fin d) (Fin n) ℝ)
    (μ₁ μ₂ τ₁ ρ : ℝ) (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ frobBall d m ρ) :
    ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X‖ ≤
      ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖ +
        (2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) * ρ := by
  let L_g : ℝ := 2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|
  have hL_nn : 0 ≤ L_g := by positivity
  have hdiff : ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X -
      gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖ ≤ L_g * ρ := by
    calc
      ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X -
          gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖
        ≤ L_g * ‖X - 0‖ := norm_gradStiefelSubObj_sub_le A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X 0
      _ = L_g * ‖X‖ := by rw [sub_zero]
      _ ≤ L_g * ρ := mul_le_mul_of_nonneg_left (mem_frobBall_iff.mp hX) hL_nn
  calc
    ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X‖
      = ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0 +
          (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X -
            gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0)‖ := by
          congr 1; abel
    _ ≤ ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖ +
          ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X -
            gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖ := norm_add_le _ _
    _ ≤ ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖ + L_g * ρ := by linarith

/-- Quantity $\lambda_0 = \sup_{X \in \mathcal{B}_\rho} \max\{1, \|\nabla l(X)\|_{\mathrm{F}}\}$
from `\eqref{SCA1}` (`PR.tex:462`), specialized to the Stiefel subproblem objective $l$. -/
noncomputable def lambda0 (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ X ∈ frobBall d m ρ,
    r = max 1 ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X‖}

/-- Definitional unfolding of `lambda0`. -/
theorem lambda0_def (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    lambda0 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur =
      sSup {r : ℝ | ∃ X ∈ frobBall d m ρ,
        r = max 1 ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X‖} := by
  unfold lambda0; rfl

/-- Quantity $\lambda_1 = \sup_{X \in \mathcal{B}_\rho} \max\{1, \|\Lambda(X)\|_{\mathrm{F}}\}$
from `\eqref{SCA1}` (`PR.tex:463`), with $\Lambda(X) = \frac{1}{2}(X^\top \nabla l(X) + \nabla
l(X)^\top X)$. -/
noncomputable def lambda1 (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ X ∈ frobBall d m ρ,
    r = max 1 ‖symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X) X‖}

/-- Definitional unfolding of `lambda1`. -/
theorem lambda1_def (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    lambda1 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur =
      sSup {r : ℝ | ∃ X ∈ frobBall d m ρ,
        r = max 1 ‖symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X) X‖} := by
  unfold lambda1; rfl

/-- Quantity $\lambda_2 = \sup_{X_1, X_2 \in \mathcal{B}_\rho}
\max\left\{1, \frac{\|\Lambda(X_1) - \Lambda(X_2)\|}{\|X_1 - X_2\|}\right\}$ from `\eqref{SCA1}`
(`PR.tex:464-465`) in spectral norm `Matrix.spectralNorm`. -/
noncomputable def lambda2 (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ X₁ ∈ frobBall d m ρ, ∃ X₂ ∈ frobBall d m ρ,
    let G₁ := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁
    let G₂ := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂
    r = max 1 (Matrix.spectralNorm (symmMultiplier G₁ X₁ - symmMultiplier G₂ X₂) /
      Matrix.spectralNorm (X₁ - X₂))}

/-- Definitional unfolding of `lambda2`. -/
theorem lambda2_def (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    lambda2 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur =
      sSup {r : ℝ | ∃ X₁ ∈ frobBall d m ρ, ∃ X₂ ∈ frobBall d m ρ,
        let G₁ := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁
        let G₂ := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂
        r = max 1 (Matrix.spectralNorm (symmMultiplier G₁ X₁ - symmMultiplier G₂ X₂) /
          Matrix.spectralNorm (X₁ - X₂))} := by
  unfold lambda2; rfl

private lemma bddAbove_lambda0_set (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    BddAbove {r : ℝ | ∃ X ∈ frobBall d m ρ,
      r = max 1 ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X‖} := by
  let M : ℝ := ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖ +
    (2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) * ρ
  refine ⟨max 1 M, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact max_le (le_max_left _ _)
    ((norm_gradStiefelSubObj_le_on_frobBall A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur hX).trans
      (le_max_right _ _))

private lemma bddAbove_lambda1_set (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    BddAbove {r : ℝ | ∃ X ∈ frobBall d m ρ,
      r = max 1 ‖symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X) X‖} := by
  let M_G : ℝ := ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖ +
    (2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) * ρ
  refine ⟨max 1 (max 0 ρ * max 0 M_G), ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hsymm : ∀ G : Matrix (Fin d) (Fin m) ℝ, ‖symmMultiplier G X‖ ≤ ‖X‖ * ‖G‖ := fun G ↦ by
    rw [symmMultiplier_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hXT : ‖Xᵀ‖ = ‖X‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm, ← frobenius_norm_sq_eq_trace_transpose_mul]
    have hGT : ‖Gᵀ‖ = ‖G‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm, ← frobenius_norm_sq_eq_trace_transpose_mul]
    have h1 : ‖Xᵀ * G‖ ≤ ‖X‖ * ‖G‖ := by simpa [hXT] using frobenius_norm_mul_le Xᵀ G
    have h2 : ‖Gᵀ * X‖ ≤ ‖G‖ * ‖X‖ := by simpa [hGT] using frobenius_norm_mul_le Gᵀ X
    have h3 : ‖Xᵀ * G + Gᵀ * X‖ ≤ 2 * (‖X‖ * ‖G‖) :=
      (norm_add_le _ _).trans (by linarith)
    linarith
  have hle : ‖symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X) X‖ ≤
      max 0 ρ * max 0 M_G := by
    refine (hsymm _).trans ?_
    exact mul_le_mul ((mem_frobBall_iff.mp hX).trans (le_max_right _ _))
      ((norm_gradStiefelSubObj_le_on_frobBall A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur hX).trans
        (le_max_right _ _))
      (norm_nonneg _) (le_max_left _ _)
  exact max_le (le_max_left _ _) (hle.trans (le_max_right _ _))

private lemma bddAbove_lambda2_set (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    BddAbove {r : ℝ | ∃ X₁ ∈ frobBall d m ρ, ∃ X₂ ∈ frobBall d m ρ,
      let G₁ := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁
      let G₂ := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂
      r = max 1 (Matrix.spectralNorm (symmMultiplier G₁ X₁ - symmMultiplier G₂ X₂) /
        Matrix.spectralNorm (X₁ - X₂))} := by
  let M_G : ℝ := max 0 (‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur 0‖ +
    (2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) * ρ)
  let L_s : ℝ := 2 * Matrix.spectralNorm A ^ 2 + 2 * |μ₁ + μ₂ + τ₁|
  let C : ℝ := M_G + max 0 ρ * L_s
  refine ⟨max 1 C, ?_⟩
  rintro _ ⟨X₁, hX₁, X₂, hX₂, rfl⟩
  let G₁ := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁
  let G₂ := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂
  let S : Matrix (Fin m) (Fin m) ℝ := (X₁ - X₂)ᵀ * G₁ + X₂ᵀ * (G₁ - G₂)
  have hsplit : symmMultiplier G₁ X₁ - symmMultiplier G₂ X₂ = (1 / 2 : ℝ) • (S + Sᵀ) := by
    rw [symmMultiplier_def, symmMultiplier_def, ← smul_sub]
    congr 1
    have hST : Sᵀ = G₁ᵀ * (X₁ - X₂) + (G₁ - G₂)ᵀ * X₂ := by
      simp [S, Matrix.transpose_add, Matrix.transpose_mul]
    rw [hST]
    dsimp only [S]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]
    abel
  have hspec_S : Matrix.spectralNorm (symmMultiplier G₁ X₁ - symmMultiplier G₂ X₂) ≤
      Matrix.spectralNorm S := by
    rw [hsplit, Matrix.spectralNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hadd := Matrix.spectralNorm_add_le S Sᵀ
    rw [Matrix.spectralNorm_transpose] at hadd
    linarith
  have hG1_le : Matrix.spectralNorm G₁ ≤ M_G :=
    (Matrix.spectralNorm_le_frobenius_norm G₁).trans
      ((norm_gradStiefelSubObj_le_on_frobBall A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur hX₁).trans
        (le_max_right _ _))
  have hX2_le : Matrix.spectralNorm X₂ ≤ max 0 ρ :=
    (Matrix.spectralNorm_le_frobenius_norm X₂).trans
      ((mem_frobBall_iff.mp hX₂).trans (le_max_right _ _))
  have hS_bound : Matrix.spectralNorm S ≤ C * Matrix.spectralNorm (X₁ - X₂) := by
    have h1 : Matrix.spectralNorm ((X₁ - X₂)ᵀ * G₁) ≤ M_G * Matrix.spectralNorm (X₁ - X₂) := by
      calc
        Matrix.spectralNorm ((X₁ - X₂)ᵀ * G₁)
          ≤ Matrix.spectralNorm (X₁ - X₂)ᵀ * Matrix.spectralNorm G₁ :=
              Matrix.spectralNorm_mul_le _ _
        _ = Matrix.spectralNorm (X₁ - X₂) * Matrix.spectralNorm G₁ := by
              rw [Matrix.spectralNorm_transpose]
        _ ≤ Matrix.spectralNorm (X₁ - X₂) * M_G :=
              mul_le_mul_of_nonneg_left hG1_le (Matrix.spectralNorm_nonneg _)
        _ = M_G * Matrix.spectralNorm (X₁ - X₂) := mul_comm _ _
    have h2 : Matrix.spectralNorm (X₂ᵀ * (G₁ - G₂)) ≤
        max 0 ρ * L_s * Matrix.spectralNorm (X₁ - X₂) := by
      calc
        Matrix.spectralNorm (X₂ᵀ * (G₁ - G₂))
          ≤ Matrix.spectralNorm X₂ᵀ * Matrix.spectralNorm (G₁ - G₂) :=
              Matrix.spectralNorm_mul_le _ _
        _ = Matrix.spectralNorm X₂ * Matrix.spectralNorm (G₁ - G₂) := by
              rw [Matrix.spectralNorm_transpose]
        _ ≤ max 0 ρ * (L_s * Matrix.spectralNorm (X₁ - X₂)) :=
              mul_le_mul hX2_le
                (spectralNorm_gradStiefelSubObj_sub_le A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁ X₂)
                (Matrix.spectralNorm_nonneg _) (le_max_left _ _)
        _ = max 0 ρ * L_s * Matrix.spectralNorm (X₁ - X₂) := by ring
    calc
      Matrix.spectralNorm S
        ≤ Matrix.spectralNorm ((X₁ - X₂)ᵀ * G₁) + Matrix.spectralNorm (X₂ᵀ * (G₁ - G₂)) :=
            Matrix.spectralNorm_add_le _ _
      _ ≤ M_G * Matrix.spectralNorm (X₁ - X₂) +
            max 0 ρ * L_s * Matrix.spectralNorm (X₁ - X₂) := add_le_add h1 h2
      _ = C * Matrix.spectralNorm (X₁ - X₂) := by dsimp [C]; ring
  have hdiv : Matrix.spectralNorm (symmMultiplier G₁ X₁ - symmMultiplier G₂ X₂) /
      Matrix.spectralNorm (X₁ - X₂) ≤ C := by
    by_cases h0 : Matrix.spectralNorm (X₁ - X₂) = 0
    · rw [h0, div_zero]
      have hMG : 0 ≤ M_G := le_max_left _ _
      have hLs : 0 ≤ L_s := by positivity
      have hr : 0 ≤ max 0 ρ := le_max_left _ _
      dsimp [C]
      positivity
    · have hpos : 0 < Matrix.spectralNorm (X₁ - X₂) :=
        lt_of_le_of_ne (Matrix.spectralNorm_nonneg _) (Ne.symm h0)
      exact (div_le_iff₀ hpos).mpr (hspec_S.trans hS_bound)
  exact max_le (le_max_left _ _) (hdiv.trans (le_max_right _ _))

/-- Whenever $0 \le \rho$, `1 ≤ lambda0 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur`. -/
theorem one_le_lambda0 {ρ : ℝ} (hρ : 0 ≤ ρ) (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    1 ≤ lambda0 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur := by
  have h0 : (0 : Matrix (Fin d) (Fin m) ℝ) ∈ frobBall d m ρ := by simp [hρ]
  exact (le_max_left _ _).trans
    (le_csSup (bddAbove_lambda0_set A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur) ⟨0, h0, rfl⟩)

/-- Whenever $0 \le \rho$, `1 ≤ lambda1 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur`. -/
theorem one_le_lambda1 {ρ : ℝ} (hρ : 0 ≤ ρ) (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    1 ≤ lambda1 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur := by
  have h0 : (0 : Matrix (Fin d) (Fin m) ℝ) ∈ frobBall d m ρ := by simp [hρ]
  exact (le_max_left _ _).trans
    (le_csSup (bddAbove_lambda1_set A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur) ⟨0, h0, rfl⟩)

/-- Whenever $0 \le \rho$, `1 ≤ lambda2 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur`. -/
theorem one_le_lambda2 {ρ : ℝ} (hρ : 0 ≤ ρ) (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    1 ≤ lambda2 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur := by
  have h0 : (0 : Matrix (Fin d) (Fin m) ℝ) ∈ frobBall d m ρ := by simp [hρ]
  exact (le_max_left _ _).trans
    (le_csSup (bddAbove_lambda2_set A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur) ⟨0, h0, 0, h0, rfl⟩)

/-- On $\mathcal{B}_\rho$, `‖gradStiefelSubObj ... X‖ ≤ lambda0 ...`. -/
theorem norm_gradStiefelSubObj_le_lambda0 (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ frobBall d m ρ) :
    ‖gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X‖ ≤
      lambda0 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur :=
  (le_max_right _ _).trans
    (le_csSup (bddAbove_lambda0_set A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur) ⟨X, hX, rfl⟩)

/-- On $\mathcal{B}_\rho$, `‖symmMultiplier (gradStiefelSubObj ... X) X‖ ≤ lambda1 ...`. -/
theorem norm_symmMultiplier_le_lambda1 (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ)
    {X : Matrix (Fin d) (Fin m) ℝ} (hX : X ∈ frobBall d m ρ) :
    ‖symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X) X‖ ≤
      lambda1 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur :=
  (le_max_right _ _).trans
    (le_csSup (bddAbove_lambda1_set A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur) ⟨X, hX, rfl⟩)

/-- On $\mathcal{B}_\rho$, `symmMultiplier (gradStiefelSubObj ... ·)` is `lambda2`-Lipschitz in
`Matrix.spectralNorm`. -/
theorem spectralNorm_symmMultiplier_sub_le_lambda2 (A : Matrix (Fin d) (Fin n) ℝ)
    (μ₁ μ₂ τ₁ ρ : ℝ) (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ)
    {X₁ X₂ : Matrix (Fin d) (Fin m) ℝ} (hX₁ : X₁ ∈ frobBall d m ρ)
    (hX₂ : X₂ ∈ frobBall d m ρ) :
    Matrix.spectralNorm
        (symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁) X₁ -
          symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂) X₂) ≤
      lambda2 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur * Matrix.spectralNorm (X₁ - X₂) := by
  by_cases hne : X₁ = X₂
  · simp [hne]
  · have hpos : 0 < Matrix.spectralNorm (X₁ - X₂) := by
      refine lt_of_le_of_ne (Matrix.spectralNorm_nonneg _) (Ne.symm fun h0 ↦ ?_)
      exact hne (sub_eq_zero.mp ((Matrix.spectralNorm_eq_zero_iff (X₁ - X₂)).mp h0))
    have hsup :
        Matrix.spectralNorm
            (symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁) X₁ -
              symmMultiplier (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₂) X₂) /
          Matrix.spectralNorm (X₁ - X₂) ≤
        lambda2 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur :=
      (le_max_right _ _).trans
        (le_csSup (bddAbove_lambda2_set A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur)
          ⟨X₁, hX₁, X₂, hX₂, rfl⟩)
    exact (div_le_iff₀ hpos).mp hsup

/-- Bridge between Algorithm 2 (`\eqref{penc-x}`) and Algorithm 1 (`\eqref{sub-x}`): any global
minimizer $X^*$ of `exactPenaltyObj` on $\mathcal{B}_\rho$ for $l = \mathrm{stiefelSubObj}$ with
$\sqrt{m} \le \rho$ and sufficiently large penalty $\beta$ satisfies $X^* \in \mathcal{M}$ and
minimizes `subproblemXObj` on $\mathcal{M}$. -/
theorem exactPenalty_isMinOn_implies_subproblemXObj_isMinOn
    (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ ρ β : ℝ)
    (X_cur Y_cur Z_cur X_star : Matrix (Fin d) (Fin m) ℝ)
    (hm : m ≤ d) (hρ : Real.sqrt m ≤ ρ) (hX : X_star ∈ frobBall d m ρ)
    (hβ : 2 * lambda0 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur * (ρ + 2) +
        4 * (2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) < β)
    (hmin : IsMinOn
      (exactPenaltyObj (stiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur)
        (gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur) β)
      (frobBall d m ρ) X_star) :
    X_star ∈ stiefelSet d m ∧
      IsMinOn (subproblemXObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur) (stiefelSet d m) X_star := by
  have heqv := exactPenaltyObj_isMinOn_iff (l := stiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur)
    (gradL := gradStiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur)
    (ρ := ρ) (lam₀ := lambda0 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur)
    (L_g := 2 * ‖A‖ ^ 2 + 2 * |μ₁ + μ₂ + τ₁|) (β := β)
    hm hρ (by positivity)
    (fun X _ ↦ hasFDerivAt_stiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X)
    (fun X hXb ↦ norm_gradStiefelSubObj_le_lambda0 A μ₁ μ₂ τ₁ ρ X_cur Y_cur Z_cur hXb)
    (fun X₁ _ X₂ _ ↦ norm_gradStiefelSubObj_sub_le A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X₁ X₂)
    hβ hX
  have hres := heqv.mp hmin
  refine ⟨hres.1, fun X hX_mem ↦ ?_⟩
  change subproblemXObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X_star ≤
    subproblemXObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X
  have h := hres.2 hX_mem
  change stiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X_star ≤
    stiefelSubObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X at h
  simpa only [stiefelSubObj_def, subproblemXObj_def] using h

end BoundsAndBridge

/-! ### 2. Composite Objective and Theorem 1(a)–(c) -/

section DescentBoundednessSteps

variable {d m n : ℕ}

/-- The extended-real composite objective (`PR.tex:1551`)
$F(X, Y, Z) = f(X, Y, Z) + \delta_{\mathcal{M}}(X) + \delta_{\mathcal{S}}(Y) +
\delta_{\mathcal{R}}(Z)$. -/
noncomputable def dscofsCompositeObj (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ : ℝ)
    (p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :
    EReal :=
  (dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2 : EReal) +
    (VariationalAnalysis.charIndicator (stiefelSet d m) p.1 +
      (VariationalAnalysis.charIndicator (entrySparseSet d m s) p.2.1 +
        VariationalAnalysis.charIndicator (rowSparseSet d m r) p.2.2))

/-- Definitional unfolding of `dscofsCompositeObj`. -/
theorem dscofsCompositeObj_def (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ : ℝ)
    (p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :
    dscofsCompositeObj A s r μ₁ μ₂ p =
      (dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2 : EReal) +
        (VariationalAnalysis.charIndicator (stiefelSet d m) p.1 +
          (VariationalAnalysis.charIndicator (entrySparseSet d m s) p.2.1 +
            VariationalAnalysis.charIndicator (rowSparseSet d m r) p.2.2)) := by
  unfold dscofsCompositeObj; rfl

/-- `dscofsCompositeObj` never takes `⊥`. -/
theorem dscofsCompositeObj_ne_bot (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ : ℝ)
    (p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :
    dscofsCompositeObj A s r μ₁ μ₂ p ≠ ⊥ := by
  rw [dscofsCompositeObj_def]
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    EReal.add_ne_bot_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot _ _,
      EReal.add_ne_bot_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot _ _,
        VariationalAnalysis.charIndicator_ne_bot _ _⟩⟩⟩

/-- On the feasible product set $\mathcal{M} \times \mathcal{S} \times \mathcal{R}$,
`dscofsCompositeObj` equals `(dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2 : EReal)`. -/
theorem dscofsCompositeObj_eq_coe_of_mem (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ : ℝ)
    {p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ}
    (hp : p ∈ stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r) :
    dscofsCompositeObj A s r μ₁ μ₂ p = (dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2 : EReal) := by
  rcases hp with ⟨hp1, hp2, hp3⟩
  rw [dscofsCompositeObj_def,
    VariationalAnalysis.charIndicator_of_mem hp1,
    VariationalAnalysis.charIndicator_of_mem hp2,
    VariationalAnalysis.charIndicator_of_mem hp3]
  simp

/-- Off the feasible product set $\mathcal{M} \times \mathcal{S} \times \mathcal{R}$,
`dscofsCompositeObj` takes value `⊤`. -/
theorem dscofsCompositeObj_eq_top_of_notMem (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ : ℝ)
    {p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ}
    (hp : p ∉ stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r) :
    dscofsCompositeObj A s r μ₁ μ₂ p = ⊤ := by
  rw [dscofsCompositeObj_def]
  have hind :
      VariationalAnalysis.charIndicator (stiefelSet d m) p.1 +
        (VariationalAnalysis.charIndicator (entrySparseSet d m s) p.2.1 +
          VariationalAnalysis.charIndicator (rowSparseSet d m r) p.2.2) = ⊤ := by
    by_cases h1 : p.1 ∈ stiefelSet d m
    · by_cases h2 : p.2.1 ∈ entrySparseSet d m s
      · have h3 : p.2.2 ∉ rowSparseSet d m r := fun h3 ↦ hp ⟨h1, h2, h3⟩
        rw [VariationalAnalysis.charIndicator_of_mem h1,
          VariationalAnalysis.charIndicator_of_mem h2,
          VariationalAnalysis.charIndicator_of_notMem h3]
        simp
      · rw [VariationalAnalysis.charIndicator_of_mem h1,
          VariationalAnalysis.charIndicator_of_notMem h2,
          EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
        simp
    · rw [VariationalAnalysis.charIndicator_of_notMem h1,
        EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.2
          ⟨VariationalAnalysis.charIndicator_ne_bot _ _,
            VariationalAnalysis.charIndicator_ne_bot _ _⟩)]
  rw [hind, EReal.coe_add_top]

/-- Equivalence between the summed indicator in `dscofsCompositeObj` and the product indicator
`charIndicator (stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r)`. -/
theorem dscofsCompositeObj_eq_add_charIndicator_prod (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ)
    (μ₁ μ₂ : ℝ)
    (p : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) :
    dscofsCompositeObj A s r μ₁ μ₂ p =
      (dscofsPenaltyObj A μ₁ μ₂ p.1 p.2.1 p.2.2 : EReal) +
        VariationalAnalysis.charIndicator
          (stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r) p := by
  by_cases hp : p ∈ stiefelSet d m ×ˢ entrySparseSet d m s ×ˢ rowSparseSet d m r
  · rw [dscofsCompositeObj_eq_coe_of_mem A s r μ₁ μ₂ hp,
      VariationalAnalysis.charIndicator_of_mem hp, add_zero]
  · rw [dscofsCompositeObj_eq_top_of_notMem A s r μ₁ μ₂ hp,
      VariationalAnalysis.charIndicator_of_notMem hp, EReal.coe_add_top]

/-- First block sufficient decrease (`\eqref{fxyz-x}` line 1):
$f(X^{k+1}, Y^k, Z^k) \le f(X^k, Y^k, Z^k) - \tau_1 \|X^{k+1} - X^k\|_{\mathrm{F}}^2$. -/
theorem IsDscofsAmaSeq.update_X_descent {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (k : ℕ) :
    dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y k) (Z k) ≤
      dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k) - τ₁ * ‖X (k + 1) - X k‖ ^ 2 := by
  have hmin := ((isDscofsAmaSeq_iff.mp hseq).2 k).1.2 (hseq.mem_stiefelSet k)
  change subproblemXObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k) (X (k + 1)) ≤
    subproblemXObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k) (X k) at hmin
  rw [subproblemXObj_def, subproblemXObj_self] at hmin
  linarith

/-- Second block sufficient decrease (sharp scaled form of `\eqref{fxyz-x}` line 2):
$f(X^{k+1}, Y^{k+1}, Z^k) \le f(X^{k+1}, Y^k, Z^k) - \mu_1 \tau_2 \|Y^{k+1} - Y^k\|_{\mathrm{F}}^2$
for $\mu_1 \ge 0$. -/
theorem IsDscofsAmaSeq.update_Y_descent {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (hμ₁ : 0 ≤ μ₁) (k : ℕ) :
    dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z k) ≤
      dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y k) (Z k) - (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 := by
  have hmin := ((isDscofsAmaSeq_iff.mp hseq).2 k).2.1.2 (hseq.mem_entrySparseSet k)
  change subproblemYObj τ₂ (X (k + 1)) (Y k) (Y (k + 1)) ≤
    subproblemYObj τ₂ (X (k + 1)) (Y k) (Y k) at hmin
  rw [subproblemYObj_def, subproblemYObj_self] at hmin
  have hmul := mul_le_mul_of_nonneg_left hmin hμ₁
  rw [dscofsPenaltyObj_def, dscofsPenaltyObj_def]
  linarith

/-- Third block sufficient decrease (sharp scaled form of `\eqref{fxyz-x}` line 3):
$f(X^{k+1}, Y^{k+1}, Z^{k+1}) \le f(X^{k+1}, Y^{k+1}, Z^k) -
\mu_2 \tau_3 \|Z^{k+1} - Z^k\|_{\mathrm{F}}^2$ for $\mu_2 \ge 0$. -/
theorem IsDscofsAmaSeq.update_Z_descent {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (hμ₂ : 0 ≤ μ₂) (k : ℕ) :
    dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1)) ≤
      dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z k) -
        (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 := by
  have hmin := ((isDscofsAmaSeq_iff.mp hseq).2 k).2.2.2 (hseq.mem_rowSparseSet k)
  change subproblemZObj τ₃ (X (k + 1)) (Z k) (Z (k + 1)) ≤
    subproblemZObj τ₃ (X (k + 1)) (Z k) (Z k) at hmin
  rw [subproblemZObj_def, subproblemZObj_self] at hmin
  have hmul := mul_le_mul_of_nonneg_left hmin hμ₂
  rw [dscofsPenaltyObj_def, dscofsPenaltyObj_def]
  linarith

/-- Theorem 1(a) (`PR.tex:485`, sharp form of `\eqref{fxyz-xyz}`): for $\mu_1, \mu_2 \ge 0$, every
full sweep satisfies
$$f(X^{k+1}, Y^{k+1}, Z^{k+1}) + \tau_1 \|X^{k+1} - X^k\|_{\mathrm{F}}^2 +
\mu_1 \tau_2 \|Y^{k+1} - Y^k\|_{\mathrm{F}}^2 + \mu_2 \tau_3 \|Z^{k+1} - Z^k\|_{\mathrm{F}}^2
\le f(X^k, Y^k, Z^k).$$ -/
theorem IsDscofsAmaSeq.sweep_descent {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (k : ℕ) :
    dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1)) +
        τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
        (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 ≤
      dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k) := by
  have hx := hseq.update_X_descent k
  have hy := hseq.update_Y_descent hμ₁ k
  have hz := hseq.update_Z_descent hμ₂ k
  linarith

/-- Theorem 1(a) monotonicity: when $\mu_1, \mu_2, \tau_1, \tau_2, \tau_3 \ge 0$, the objective
sequence $k \mapsto f(X^k, Y^k, Z^k)$ is antitone (nonincreasing). -/
theorem IsDscofsAmaSeq.antitone_penaltyObj {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ₃ : 0 ≤ τ₃) :
    Antitone fun k ↦ dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hs := hseq.sweep_descent hμ₁ hμ₂ k
  have h1 : 0 ≤ τ₁ * ‖X (k + 1) - X k‖ ^ 2 := mul_nonneg hτ₁ (sq_nonneg _)
  have h2 : 0 ≤ (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 :=
    mul_nonneg (mul_nonneg hμ₁ hτ₂) (sq_nonneg _)
  have h3 : 0 ≤ (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 :=
    mul_nonneg (mul_nonneg hμ₂ hτ₃) (sq_nonneg _)
  linarith

/-- Whenever $\mu_1, \mu_2, \tau_1, \tau_2, \tau_3 > 0$ and the iterate changes at step $k$,
the penalty objective decreases strictly: $f(X^{k+1}, Y^{k+1}, Z^{k+1}) < f(X^k, Y^k, Z^k)$. -/
theorem IsDscofsAmaSeq.strict_descent_of_ne {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃)
    {k : ℕ} (hne : (X (k + 1), Y (k + 1), Z (k + 1)) ≠ (X k, Y k, Z k)) :
    dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1)) <
      dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k) := by
  have hs := hseq.sweep_descent hμ₁.le hμ₂.le k
  have h1 : 0 ≤ τ₁ * ‖X (k + 1) - X k‖ ^ 2 := mul_nonneg hτ₁.le (sq_nonneg _)
  have h2 : 0 ≤ (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 :=
    mul_nonneg (mul_nonneg hμ₁.le hτ₂.le) (sq_nonneg _)
  have h3 : 0 ≤ (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 :=
    mul_nonneg (mul_nonneg hμ₂.le hτ₃.le) (sq_nonneg _)
  have hpos : 0 < τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
      (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 := by
    by_cases hX : X (k + 1) = X k
    · by_cases hY : Y (k + 1) = Y k
      · have hZ : Z (k + 1) ≠ Z k := fun hZ ↦ hne (Prod.ext hX (Prod.ext hY hZ))
        have hz_pos : 0 < (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 :=
          mul_pos (mul_pos hμ₂ hτ₃) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hZ)))
        linarith
      · have hy_pos : 0 < (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 :=
          mul_pos (mul_pos hμ₁ hτ₂) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hY)))
        linarith
    · have hx_pos : 0 < τ₁ * ‖X (k + 1) - X k‖ ^ 2 :=
        mul_pos hτ₁ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hX)))
      linarith
  linarith

/-- Convergence of the nonincreasing lower-bounded objective value sequence
`k ↦ dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k)`. -/
theorem IsDscofsAmaSeq.tendsto_penaltyObj {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ₃ : 0 ≤ τ₃) :
    ∃ c_star : ℝ,
      Tendsto (fun k ↦ dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k)) atTop (𝓝 c_star) := by
  refine ⟨⨅ k, dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k), tendsto_atTop_ciInf
    (hseq.antitone_penaltyObj hμ₁ hμ₂ hτ₁ hτ₂ hτ₃) ?_⟩
  refine ⟨-(m : ℝ) * ‖A‖ ^ 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact neg_card_mul_norm_sq_le_dscofsPenaltyObj A hμ₁ hμ₂ (hseq.mem_stiefelSet k) (Y k) (Z k)

/-- Condition (H1) sufficient decrease for `dscofsCompositeObj` in the product-space norm on
`Matrix × Matrix × Matrix`. -/
theorem IsDscofsAmaSeq.composite_H1 {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) :
    let a : ℝ := min τ₁ (min (μ₁ * τ₂) (μ₂ * τ₃))
    0 < a ∧ ∀ k : ℕ,
      dscofsCompositeObj A s r μ₁ μ₂ (X (k + 1), Y (k + 1), Z (k + 1)) +
          ((a * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2 : ℝ) : EReal) ≤
        dscofsCompositeObj A s r μ₁ μ₂ (X k, Y k, Z k) := by
  dsimp only
  let a : ℝ := min τ₁ (min (μ₁ * τ₂) (μ₂ * τ₃))
  have ha : 0 < a := lt_min hτ₁ (lt_min (mul_pos hμ₁ hτ₂) (mul_pos hμ₂ hτ₃))
  refine ⟨ha, fun k ↦ ?_⟩
  rw [dscofsCompositeObj_eq_coe_of_mem A s r μ₁ μ₂
      ⟨hseq.mem_stiefelSet (k + 1), hseq.mem_entrySparseSet (k + 1), hseq.mem_rowSparseSet (k + 1)⟩,
    dscofsCompositeObj_eq_coe_of_mem A s r μ₁ μ₂
      ⟨hseq.mem_stiefelSet k, hseq.mem_entrySparseSet k, hseq.mem_rowSparseSet k⟩,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hnorm_sq :
      ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2 ≤
        ‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2 := by
    change ‖(X (k + 1) - X k, (Y (k + 1) - Y k, Z (k + 1) - Z k))‖ ^ 2 ≤ _
    rw [Prod.norm_def, Prod.norm_def]
    rcases max_cases ‖X (k + 1) - X k‖ (max ‖Y (k + 1) - Y k‖ ‖Z (k + 1) - Z k‖) with
      ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax]
      linarith [sq_nonneg ‖Y (k + 1) - Y k‖, sq_nonneg ‖Z (k + 1) - Z k‖]
    · rw [hmax]
      rcases max_cases ‖Y (k + 1) - Y k‖ ‖Z (k + 1) - Z k‖ with ⟨hm2, _⟩ | ⟨hm2, _⟩
      · rw [hm2]
        linarith [sq_nonneg ‖X (k + 1) - X k‖, sq_nonneg ‖Z (k + 1) - Z k‖]
      · rw [hm2]
        linarith [sq_nonneg ‖X (k + 1) - X k‖, sq_nonneg ‖Y (k + 1) - Y k‖]
  have ha1 : a ≤ τ₁ := min_le_left _ _
  have ha2 : a ≤ μ₁ * τ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ μ₂ * τ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hmul_le :
      a * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2 ≤
        τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
          (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 := by
    calc
      a * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2
        ≤ a * (‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_sq ha.le
      _ = a * ‖X (k + 1) - X k‖ ^ 2 + a * ‖Y (k + 1) - Y k‖ ^ 2 + a * ‖Z (k + 1) - Z k‖ ^ 2 := by
            ring
      _ ≤ τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
            (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_right ha1 (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_right ha3 (sq_nonneg _)
  linarith [hseq.sweep_descent hμ₁.le hμ₂.le k]

/-- Theorem 1(b) (`PR.tex:486`): when $\mu_1, \mu_2 > 0$ and $\tau_1, \tau_2, \tau_3 \ge 0$, the
sequence `k ↦ (X k, Y k, Z k)` generated by Algorithm 1 is bounded in Frobenius norm. -/
theorem IsDscofsAmaSeq.isBounded {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ₃ : 0 ≤ τ₃) :
    Bornology.IsBounded (Set.range fun k ↦ (X k, Y k, Z k)) := by
  let f₀ : ℝ := dscofsPenaltyObj A μ₁ μ₂ (X 0) (Y 0) (Z 0)
  let B_XY : ℝ := (f₀ + (m : ℝ) * ‖A‖ ^ 2) / μ₁ + 1
  let B_XZ : ℝ := (f₀ + (m : ℝ) * ‖A‖ ^ 2) / μ₂ + 1
  let R : ℝ := ((m : ℝ) + 1) + max B_XY B_XZ
  refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hanti := hseq.antitone_penaltyObj hμ₁.le hμ₂.le hτ₁ hτ₂ hτ₃ (Nat.zero_le k)
  dsimp only at hanti
  have hpca := neg_card_mul_norm_sq_le_pcaObj A (hseq.mem_stiefelSet k)
  have hX_sq : ‖X k‖ ^ 2 = (m : ℝ) :=
    frobenius_norm_sq_of_mem_stiefelSet (hseq.mem_stiefelSet k)
  have hX_le : ‖X k‖ ≤ (m : ℝ) + 1 := by
    nlinarith [sq_nonneg (‖X k‖ - 1 / 2)]
  have hμ₁_sq : μ₁ * ‖X k - Y k‖ ^ 2 ≤ f₀ + (m : ℝ) * ‖A‖ ^ 2 := by
    have hnn : 0 ≤ μ₂ * ‖X k - Z k‖ ^ 2 := mul_nonneg hμ₂.le (sq_nonneg _)
    rw [dscofsPenaltyObj_def] at hanti
    dsimp [f₀]
    linarith
  have hμ₂_sq : μ₂ * ‖X k - Z k‖ ^ 2 ≤ f₀ + (m : ℝ) * ‖A‖ ^ 2 := by
    have hnn : 0 ≤ μ₁ * ‖X k - Y k‖ ^ 2 := mul_nonneg hμ₁.le (sq_nonneg _)
    rw [dscofsPenaltyObj_def] at hanti
    dsimp [f₀]
    linarith
  have hXY_sq : ‖X k - Y k‖ ^ 2 ≤ (f₀ + (m : ℝ) * ‖A‖ ^ 2) / μ₁ :=
    (le_div_iff₀ hμ₁).2 (by linarith)
  have hXZ_sq : ‖X k - Z k‖ ^ 2 ≤ (f₀ + (m : ℝ) * ‖A‖ ^ 2) / μ₂ :=
    (le_div_iff₀ hμ₂).2 (by linarith)
  have hXY_le : ‖X k - Y k‖ ≤ B_XY := by
    dsimp [B_XY]
    nlinarith [sq_nonneg (‖X k - Y k‖ - 1 / 2)]
  have hXZ_le : ‖X k - Z k‖ ≤ B_XZ := by
    dsimp [B_XZ]
    nlinarith [sq_nonneg (‖X k - Z k‖ - 1 / 2)]
  have hY_le : ‖Y k‖ ≤ R := by
    have htri : ‖Y k‖ ≤ ‖X k‖ + ‖X k - Y k‖ := by
      calc
        ‖Y k‖ = ‖X k - (X k - Y k)‖ := by congr 1; abel
        _ ≤ ‖X k‖ + ‖X k - Y k‖ := norm_sub_le _ _
    dsimp [R]
    linarith [le_max_left B_XY B_XZ]
  have hZ_le : ‖Z k‖ ≤ R := by
    have htri : ‖Z k‖ ≤ ‖X k‖ + ‖X k - Z k‖ := by
      calc
        ‖Z k‖ = ‖X k - (X k - Z k)‖ := by congr 1; abel
        _ ≤ ‖X k‖ + ‖X k - Z k‖ := norm_sub_le _ _
    dsimp [R]
    linarith [le_max_right B_XY B_XZ]
  have hX_R : ‖X k‖ ≤ R := by
    have hB_pos : 0 ≤ B_XY := by
      dsimp [B_XY]
      linarith [sq_nonneg ‖X k - Y k‖]
    dsimp [R]
    linarith [le_max_left B_XY B_XZ]
  change max ‖X k‖ (max ‖Y k‖ ‖Z k‖) ≤ R
  exact max_le hX_R (max_le hY_le hZ_le)

/-- Theorem 1(c) summability (`PR.tex:1491-1500`): the weighted squared step norms are summable
for $\mu_1, \mu_2 \ge 0$ and $\tau_1, \tau_2, \tau_3 \ge 0$. -/
theorem IsDscofsAmaSeq.summable_step_sq {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ₃ : 0 ≤ τ₃) :
    Summable fun k ↦
      τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
        (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 := by
  refine summable_of_sum_range_le
    (c := dscofsPenaltyObj A μ₁ μ₂ (X 0) (Y 0) (Z 0) + (m : ℝ) * ‖A‖ ^ 2)
    (fun k ↦ ?_) (fun N ↦ ?_)
  · have h1 : 0 ≤ τ₁ * ‖X (k + 1) - X k‖ ^ 2 := mul_nonneg hτ₁ (sq_nonneg _)
    have h2 : 0 ≤ (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hμ₁ hτ₂) (sq_nonneg _)
    have h3 : 0 ≤ (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hμ₂ hτ₃) (sq_nonneg _)
    linarith
  · have htel :
        ∑ k ∈ Finset.range N,
            (dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k) -
              dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1))) =
          dscofsPenaltyObj A μ₁ μ₂ (X 0) (Y 0) (Z 0) -
            dscofsPenaltyObj A μ₁ μ₂ (X N) (Y N) (Z N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hsum_le :
        ∑ k ∈ Finset.range N,
            (τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
              (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2) ≤
          ∑ k ∈ Finset.range N,
            (dscofsPenaltyObj A μ₁ μ₂ (X k) (Y k) (Z k) -
              dscofsPenaltyObj A μ₁ μ₂ (X (k + 1)) (Y (k + 1)) (Z (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hseq.sweep_descent hμ₁ hμ₂ k]
    have hlb := neg_card_mul_norm_sq_le_dscofsPenaltyObj A hμ₁ hμ₂
      (hseq.mem_stiefelSet N) (Y N) (Z N)
    linarith

/-- Theorem 1(c) (`PR.tex:487, 1502-1508`): when $\mu_1, \mu_2, \tau_1, \tau_2, \tau_3 > 0$,
consecutive iterate differences vanish in norm:
$\lim_{k \to \infty} \|(X^{k+1}, Y^{k+1}, Z^{k+1}) - (X^k, Y^k, Z^k)\| = 0$. -/
theorem IsDscofsAmaSeq.tendsto_step_zero {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) :
    Tendsto (fun k ↦ ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖) atTop (𝓝 0) := by
  let a : ℝ := min τ₁ (min (μ₁ * τ₂) (μ₂ * τ₃))
  have ha : 0 < a := lt_min hτ₁ (lt_min (mul_pos hμ₁ hτ₂) (mul_pos hμ₂ hτ₃))
  have hsum := hseq.summable_step_sq hμ₁.le hμ₂.le hτ₁.le hτ₂.le hτ₃.le
  have hlim_sum := hsum.tendsto_atTop_zero
  have hsq0 :
      Tendsto (fun k ↦ ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hlim_sum.const_mul a⁻¹)
    have hnorm_sq :
        a * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2 ≤
          τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
            (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 := by
      have ha1 : a ≤ τ₁ := min_le_left _ _
      have ha2 : a ≤ μ₁ * τ₂ := (min_le_right _ _).trans (min_le_left _ _)
      have ha3 : a ≤ μ₂ * τ₃ := (min_le_right _ _).trans (min_le_right _ _)
      have hsub_sq :
          ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2 ≤
            ‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2 := by
        change ‖(X (k + 1) - X k, (Y (k + 1) - Y k, Z (k + 1) - Z k))‖ ^ 2 ≤ _
        rw [Prod.norm_def, Prod.norm_def]
        rcases max_cases ‖X (k + 1) - X k‖ (max ‖Y (k + 1) - Y k‖ ‖Z (k + 1) - Z k‖) with
          ⟨hmax, _⟩ | ⟨hmax, _⟩
        · rw [hmax]; linarith [sq_nonneg ‖Y (k + 1) - Y k‖, sq_nonneg ‖Z (k + 1) - Z k‖]
        · rw [hmax]
          rcases max_cases ‖Y (k + 1) - Y k‖ ‖Z (k + 1) - Z k‖ with ⟨hm2, _⟩ | ⟨hm2, _⟩
          · rw [hm2]; linarith [sq_nonneg ‖X (k + 1) - X k‖, sq_nonneg ‖Z (k + 1) - Z k‖]
          · rw [hm2]; linarith [sq_nonneg ‖X (k + 1) - X k‖, sq_nonneg ‖Y (k + 1) - Y k‖]
      calc
        a * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2
          ≤ a * (‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsub_sq ha.le
        _ = a * ‖X (k + 1) - X k‖ ^ 2 + a * ‖Y (k + 1) - Y k‖ ^ 2 +
              a * ‖Z (k + 1) - Z k‖ ^ 2 := by ring
        _ ≤ τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
              (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 := by
              refine add_le_add (add_le_add ?_ ?_) ?_
              · exact mul_le_mul_of_nonneg_right ha1 (sq_nonneg _)
              · exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
              · exact mul_le_mul_of_nonneg_right ha3 (sq_nonneg _)
    calc
      ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2
        = a⁻¹ * (a * ‖(X (k + 1), Y (k + 1), Z (k + 1)) - (X k, Y k, Z k)‖ ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ a⁻¹ * (τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
            (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_sq (inv_nonneg.mpr ha.le)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Theorem 1(c) in Euclidean-Frobenius product norm:
$\lim_{k \to \infty} \sqrt{\|X^{k+1}-X^k\|_{\mathrm{F}}^2 + \|Y^{k+1}-Y^k\|_{\mathrm{F}}^2 +
\|Z^{k+1}-Z^k\|_{\mathrm{F}}^2} = 0$. -/
theorem IsDscofsAmaSeq.tendsto_frobenius_step_zero {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) :
    Tendsto
      (fun k ↦ Real.sqrt (‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2))
      atTop (𝓝 0) := by
  let a : ℝ := min τ₁ (min (μ₁ * τ₂) (μ₂ * τ₃))
  have ha : 0 < a := lt_min hτ₁ (lt_min (mul_pos hμ₁ hτ₂) (mul_pos hμ₂ hτ₃))
  have hsum := hseq.summable_step_sq hμ₁.le hμ₂.le hτ₁.le hτ₂.le hτ₃.le
  have hsq0 :
      Tendsto (fun k ↦ ‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
      (by simpa using hsum.tendsto_atTop_zero.const_mul a⁻¹)
    have hmul :
        a * (‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2) ≤
          τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
            (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2 := by
      have ha1 : a ≤ τ₁ := min_le_left _ _
      have ha2 : a ≤ μ₁ * τ₂ := (min_le_right _ _).trans (min_le_left _ _)
      have ha3 : a ≤ μ₂ * τ₃ := (min_le_right _ _).trans (min_le_right _ _)
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right ha1 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right ha3 (sq_nonneg _))
    calc
      ‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2
        = a⁻¹ * (a * (‖X (k + 1) - X k‖ ^ 2 + ‖Y (k + 1) - Y k‖ ^ 2 + ‖Z (k + 1) - Z k‖ ^ 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ a⁻¹ * (τ₁ * ‖X (k + 1) - X k‖ ^ 2 + (μ₁ * τ₂) * ‖Y (k + 1) - Y k‖ ^ 2 +
            (μ₂ * τ₃) * ‖Z (k + 1) - Z k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ha.le)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt

end DescentBoundednessSteps

end Papers.arxiv_2501_00726
