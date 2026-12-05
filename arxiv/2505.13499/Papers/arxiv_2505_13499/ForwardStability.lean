module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Optimal Control for Transformer
   Architectures: Enhancing Generalization, Robustness and Efficiency", arXiv:2505.13499 (v1),
   https://arxiv.org/abs/2505.13499v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_13499.Defs
public import Papers.arxiv_2505_13499.LossRegularity
public import Papers.arxiv_2505_13499.OptimalControlAndRegularity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Stable Forward Propagation and Distributional Robustness

Formalization of forward-propagation stability and Wasserstein distributional robustness for
`arXiv:2505.13499v1` under standard Lean axioms:

- **Matrix-domain losses, terminal flow maps, and model outputs**: `matrixRegressionOutput`,
  `matrixRegressionLoss`, `matrixClassificationOutput`, `matrixClassificationLoss`,
  `otTerminalVec`, `otTerminalMatrix`, `otRegressionOutputVec`, `otRegressionOutputMatrix`,
  `otClassificationOutputVec`, `otClassificationOutputMatrix`, and ODE realization
  `isHiddenTrajectory_optimalVelocityField_otTerminalVec`.
- **Joint input-target stability (`thm:stable_forward`)**: `norm_proxTerminal_sub_pair_le`,
  `stable_forward_abstract`, `thm_stable_forward_regression_vec`, `thm_stable_forward_regression`,
  `thm_stable_forward_classification_vec`, `thm_stable_forward_classification`,
  `lipschitzWith_otRegressionOutputVec`, and `lipschitzWith_otClassificationOutputVec`.
- **Regularization constants, blow-up, and unregularized instability (`eq:intro_stable`)**:
  `stabilityConstC`, `stabilityConstC'`, positivity, antitonicity in $\lambda$, limits as
  $\lambda \to \infty$ and $\lambda \downarrow T L^2$, and
  `exists_unbounded_forward_propagation_of_lam_zero`.
- **Wasserstein distributional robustness (`prop:wassersteinstab`)**: Euclidean $L^2$ bounds
  `thm_wasserstein_stab_l2_{abstract,regression,classification}` and $\ell^p$ (`PiLp`) bounds
  `thm_wasserstein_stab_lp_{abstract,regression,classification}` with `chat`.

## Source correspondence

- `main_arxiv_neurips2025.tex` (`arXiv:2505.13499v1`):
  Section 1, Section 4 & Appendix F.7,
  and Section 4 & Appendix H.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_13499

open Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. Matrix-Domain Terminal Losses, Terminal Flow Maps, and Model Outputs -/

section MatrixWrappers

variable {d n c : ℕ} (ψ_o : Matrix (Fin c) (Fin (d * n)) ℝ) (X : Matrix (Fin d) (Fin n) ℝ)
  (y : EuclideanSpace ℝ (Fin c))

/-- Matrix-domain linear regression output
$\hat{\mathbf{y}} = \boldsymbol{\psi}_o\,\mathrm{vec}(\mathbf{X})$. -/
def matrixRegressionOutput : EuclideanSpace ℝ (Fin c) :=
  regressionOutput ψ_o (vecFlatEquiv d n X)
theorem matrixRegressionOutput_def :
    matrixRegressionOutput ψ_o = fun X ↦ regressionOutput ψ_o (vecFlatEquiv d n X) := by rfl
@[simp] theorem matrixRegressionOutput_apply :
    matrixRegressionOutput ψ_o X = regressionOutput ψ_o (vecFlatEquiv d n X) := by rfl

/-- Matrix-domain MSE regression terminal loss
$G(\mathbf{X}, \mathbf{y}) = \frac{1}{2}\|\boldsymbol{\psi}_o\,\mathrm{vec}(\mathbf{X}) -
\mathbf{y}\|_2^2$. -/
def matrixRegressionLoss : ℝ := regressionLoss ψ_o (vecFlatEquiv d n X) y
theorem matrixRegressionLoss_def :
    matrixRegressionLoss ψ_o X y = regressionLoss ψ_o (vecFlatEquiv d n X) y := by rfl
@[simp] theorem matrixRegressionLoss_apply :
    matrixRegressionLoss ψ_o X y = regressionLoss ψ_o (vecFlatEquiv d n X) y := by rfl

/-- Matrix-domain softmax classification output
$\hat{\mathbf{y}} = \mathrm{Softmax}(\boldsymbol{\psi}_o\,\mathrm{vec}(\mathbf{X}))$. -/
def matrixClassificationOutput : EuclideanSpace ℝ (Fin c) :=
  classificationOutput ψ_o (vecFlatEquiv d n X)
theorem matrixClassificationOutput_def : matrixClassificationOutput ψ_o =
    fun X ↦ classificationOutput ψ_o (vecFlatEquiv d n X) := by rfl
@[simp] theorem matrixClassificationOutput_apply :
    matrixClassificationOutput ψ_o X = classificationOutput ψ_o (vecFlatEquiv d n X) := by rfl

/-- Matrix-domain softmax cross-entropy terminal loss on hidden-state matrices. -/
def matrixClassificationLoss : ℝ := classificationLoss ψ_o (vecFlatEquiv d n X) y
theorem matrixClassificationLoss_def :
    matrixClassificationLoss ψ_o X y = classificationLoss ψ_o (vecFlatEquiv d n X) y := by rfl
@[simp] theorem matrixClassificationLoss_apply :
    matrixClassificationLoss ψ_o X y = classificationLoss ψ_o (vecFlatEquiv d n X) y := by rfl

end MatrixWrappers

/-- Vectorized trained OT-Transformer terminal-state map $\mathbf{x}(0) \mapsto \mathbf{x}(T)$. -/
def otTerminalVec {m : ℕ} {Y : Type*} (G : EuclideanSpace ℝ (Fin m) → Y → ℝ)
    (lam T : ℝ) (y : Y) (x₀ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  proxTerminal G lam T y 0 x₀
theorem otTerminalVec_def {m : ℕ} {Y : Type*} (G : EuclideanSpace ℝ (Fin m) → Y → ℝ)
    (lam T : ℝ) (y : Y) : otTerminalVec G lam T y = proxTerminal G lam T y 0 := by rfl
@[simp] theorem otTerminalVec_apply {m : ℕ} {Y : Type*} (G : EuclideanSpace ℝ (Fin m) → Y → ℝ)
    (lam T : ℝ) (y : Y) (x₀ : EuclideanSpace ℝ (Fin m)) :
    otTerminalVec G lam T y x₀ = proxTerminal G lam T y 0 x₀ := by rfl

/-- Straight-line trajectory realization: the HJB optimal feedback velocity field
`optimalVelocityField` drives $\mathbf{x}_0$ at $s = 0$ to `otTerminalVec G lam T y x₀`
at $s = T$. -/
theorem isHiddenTrajectory_optimalVelocityField_otTerminalVec {m : ℕ} {Y : Type*}
    (G : EuclideanSpace ℝ (Fin m) → Y → ℝ) {lam T : ℝ} (y : Y)
    (x₀ : EuclideanSpace ℝ (Fin m)) (hlam : 0 < lam) (hT : 0 ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    let γ : ℝ → EuclideanSpace ℝ (Fin m) :=
      fun s ↦ x₀ + s • optimalVelocityField G lam T y x₀ 0
    IsHiddenTrajectory (optimalVelocityField G lam T y) 0 T x₀ γ ∧
      γ T = otTerminalVec G lam T y x₀ := by
  intro γ
  let Z := proxTerminal G lam T y 0 x₀; let g := gradient (fun W ↦ G W y) Z
  have hZ : Z + ((T - 0) / lam) • g = x₀ := proxTerminal_add_grad x₀ hlam hT hG_conv hG_c1
  have hγ_eq (s : ℝ) : γ s = Z + ((T - s) / lam) • g := by
    dsimp only [γ]; rw [optimalVelocityField_apply]
    change x₀ + s • (-(1 / lam)) • g = Z + ((T - s) / lam) • g
    rw [← hZ, add_assoc, smul_smul, ← add_smul]; congr 2; ring
  refine ⟨isHiddenTrajectory_iff.mpr ⟨by simp [γ],
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn, fun s hs ↦ ?_⟩,
    by rw [hγ_eq T, sub_self, zero_div, zero_smul, add_zero, otTerminalVec_apply]⟩
  have hprox := (proxTerminal_unique hlam hs.2 hG_conv hG_c1).mp (hγ_eq s).symm
  rw [show optimalVelocityField G lam T y (γ s) s = optimalVelocityField G lam T y x₀ 0 by
    rw [optimalVelocityField_apply, optimalVelocityField_apply, ← hprox]]
  simpa [γ] using (((hasDerivAt_id s).smul_const
    (optimalVelocityField G lam T y x₀ 0)).const_add x₀).hasDerivWithinAt

/-- Matrix-domain trained OT-Transformer terminal-state map
$\mathbf{X}(0) \mapsto \mathbf{X}(T)$. -/
def otTerminalMatrix {d n : ℕ} {Y : Type*} (G : EuclideanSpace ℝ (Fin (d * n)) → Y → ℝ)
    (lam T : ℝ) (y : Y) (X₀ : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  (vecFlatEquiv d n).symm (otTerminalVec G lam T y (vecFlatEquiv d n X₀))
theorem otTerminalMatrix_def {d n : ℕ} {Y : Type*} (G : EuclideanSpace ℝ (Fin (d * n)) → Y → ℝ)
    (lam T : ℝ) (y : Y) : otTerminalMatrix G lam T y =
      fun X₀ ↦ (vecFlatEquiv d n).symm (otTerminalVec G lam T y (vecFlatEquiv d n X₀)) := by rfl
@[simp] theorem otTerminalMatrix_apply {d n : ℕ} {Y : Type*}
    (G : EuclideanSpace ℝ (Fin (d * n)) → Y → ℝ) (lam T : ℝ) (y : Y)
    (X₀ : Matrix (Fin d) (Fin n) ℝ) : otTerminalMatrix G lam T y X₀ =
      (vecFlatEquiv d n).symm (otTerminalVec G lam T y (vecFlatEquiv d n X₀)) := by rfl

section OtVec

variable {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ) (lam T : ℝ) (y : EuclideanSpace ℝ (Fin c))

/-- Vectorized trained OT-Transformer regression output map. -/
def otRegressionOutputVec (x₀ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin c) :=
  regressionOutput ψ_o (otTerminalVec (regressionLoss ψ_o) lam T y x₀)
theorem otRegressionOutputVec_def : otRegressionOutputVec ψ_o lam T y =
    fun x₀ ↦ regressionOutput ψ_o (otTerminalVec (regressionLoss ψ_o) lam T y x₀) := by rfl
@[simp] theorem otRegressionOutputVec_apply (x₀ : EuclideanSpace ℝ (Fin m)) :
    otRegressionOutputVec ψ_o lam T y x₀ =
      regressionOutput ψ_o (otTerminalVec (regressionLoss ψ_o) lam T y x₀) := by rfl

/-- Vectorized trained OT-Transformer classification output map. -/
def otClassificationOutputVec (x₀ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin c) :=
  classificationOutput ψ_o (otTerminalVec (classificationLoss ψ_o) lam T y x₀)
theorem otClassificationOutputVec_def : otClassificationOutputVec ψ_o lam T y =
    fun x₀ ↦ classificationOutput ψ_o (otTerminalVec (classificationLoss ψ_o) lam T y x₀) := by rfl
@[simp] theorem otClassificationOutputVec_apply (x₀ : EuclideanSpace ℝ (Fin m)) :
    otClassificationOutputVec ψ_o lam T y x₀ =
      classificationOutput ψ_o (otTerminalVec (classificationLoss ψ_o) lam T y x₀) := by rfl

end OtVec

section OtMatrix

variable {d n c : ℕ} (ψ_o : Matrix (Fin c) (Fin (d * n)) ℝ) (lam T : ℝ)
  (y : EuclideanSpace ℝ (Fin c))

/-- Matrix-domain trained OT-Transformer regression output map. -/
def otRegressionOutputMatrix (X₀ : Matrix (Fin d) (Fin n) ℝ) : EuclideanSpace ℝ (Fin c) :=
  matrixRegressionOutput ψ_o (otTerminalMatrix (regressionLoss ψ_o) lam T y X₀)
theorem otRegressionOutputMatrix_def : otRegressionOutputMatrix ψ_o lam T y = fun X₀ ↦
    matrixRegressionOutput ψ_o (otTerminalMatrix (regressionLoss ψ_o) lam T y X₀) := by rfl
@[simp] theorem otRegressionOutputMatrix_apply (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otRegressionOutputMatrix ψ_o lam T y X₀ =
      matrixRegressionOutput ψ_o (otTerminalMatrix (regressionLoss ψ_o) lam T y X₀) := by rfl
theorem otRegressionOutputMatrix_eq_vec (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otRegressionOutputMatrix ψ_o lam T y X₀ =
      otRegressionOutputVec ψ_o lam T y (vecFlatEquiv d n X₀) := by
  rw [otRegressionOutputMatrix_apply, matrixRegressionOutput_apply, otTerminalMatrix_apply,
    LinearEquiv.apply_symm_apply, otRegressionOutputVec_apply]

/-- Matrix-domain trained OT-Transformer classification output map. -/
def otClassificationOutputMatrix (X₀ : Matrix (Fin d) (Fin n) ℝ) : EuclideanSpace ℝ (Fin c) :=
  matrixClassificationOutput ψ_o (otTerminalMatrix (classificationLoss ψ_o) lam T y X₀)
theorem otClassificationOutputMatrix_def : otClassificationOutputMatrix ψ_o lam T y = fun X₀ ↦
    matrixClassificationOutput ψ_o (otTerminalMatrix (classificationLoss ψ_o) lam T y X₀) := by rfl
@[simp] theorem otClassificationOutputMatrix_apply (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otClassificationOutputMatrix ψ_o lam T y X₀ =
      matrixClassificationOutput ψ_o
        (otTerminalMatrix (classificationLoss ψ_o) lam T y X₀) := by rfl
theorem otClassificationOutputMatrix_eq_vec (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otClassificationOutputMatrix ψ_o lam T y X₀ =
      otClassificationOutputVec ψ_o lam T y (vecFlatEquiv d n X₀) := by
  rw [otClassificationOutputMatrix_apply, matrixClassificationOutput_apply,
    otTerminalMatrix_apply, LinearEquiv.apply_symm_apply, otClassificationOutputVec_apply]

end OtMatrix

/-! ### 2. Abstract Proximal Stability and Theorem 2 (`thm:stable_forward`) -/

section ProxStability

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y]

/-- Terminal-state stability inequality: for $\lambda > T L^2$,
$\|Z_1 - Z_2\| \le (1 - T L^2 / \lambda)^{-1}(\|X_1 - X_2\| + (T L / \lambda)\|y_1 - y_2\|)$. -/
theorem norm_proxTerminal_sub_pair_le (G : E → Y → ℝ) (lam T L : ℝ) (y₁ y₂ : Y) (X₁ X₂ : E)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hlam_gt : T * L ^ 2 < lam)
    (hG_conv₁ : ConvexOn ℝ Set.univ (fun W ↦ G W y₁)) (hG_c1₁ : ContDiff ℝ 1 (fun W ↦ G W y₁))
    (hG_conv₂ : ConvexOn ℝ Set.univ (fun W ↦ G W y₂)) (hG_c1₂ : ContDiff ℝ 1 (fun W ↦ G W y₂))
    (hgrad_x : ∀ Z₁ Z₂ : E,
      ‖gradient (fun W ↦ G W y₁) Z₁ - gradient (fun W ↦ G W y₁) Z₂‖ ≤ L ^ 2 * ‖Z₁ - Z₂‖)
    (hgrad_y : ∀ Z : E,
      ‖gradient (fun W ↦ G W y₁) Z - gradient (fun W ↦ G W y₂) Z‖ ≤ L * ‖y₁ - y₂‖) :
    ‖proxTerminal G lam T y₁ 0 X₁ - proxTerminal G lam T y₂ 0 X₂‖ ≤
      (1 - T * L ^ 2 / lam)⁻¹ * (‖X₁ - X₂‖ + (T * L / lam) * ‖y₁ - y₂‖) := by
  have hlam : 0 < lam := lt_of_le_of_lt (mul_nonneg hT (pow_nonneg hL 2)) hlam_gt
  have hTL : 0 ≤ T / lam := div_nonneg hT hlam.le
  let Z₁ := proxTerminal G lam T y₁ 0 X₁; let Z₂ := proxTerminal G lam T y₂ 0 X₂
  let g₁ := gradient (fun W ↦ G W y₁) Z₁; let g₂ := gradient (fun W ↦ G W y₂) Z₂
  have h1 : Z₁ + (T / lam) • g₁ = X₁ := by
    simpa using proxTerminal_add_grad X₁ hlam hT hG_conv₁ hG_c1₁
  have h2 : Z₂ + (T / lam) • g₂ = X₂ := by
    simpa using proxTerminal_add_grad X₂ hlam hT hG_conv₂ hG_c1₂
  have hdiff : Z₁ - Z₂ = (X₁ - X₂) - (T / lam) • (g₁ - g₂) := by
    calc Z₁ - Z₂ = (Z₁ + (T / lam) • g₁) - (Z₂ + (T / lam) • g₂) - (T / lam) • (g₁ - g₂) := by
          rw [smul_sub]; abel
      _ = (X₁ - X₂) - (T / lam) • (g₁ - g₂) := by rw [h1, h2]
  have hg_bound : ‖g₁ - g₂‖ ≤ L ^ 2 * ‖Z₁ - Z₂‖ + L * ‖y₁ - y₂‖ := by
    have hsplit : g₁ - g₂ = (gradient (fun W ↦ G W y₁) Z₁ - gradient (fun W ↦ G W y₁) Z₂) +
        (gradient (fun W ↦ G W y₁) Z₂ - gradient (fun W ↦ G W y₂) Z₂) := by dsimp [g₁, g₂]; abel
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (hgrad_x Z₁ Z₂) (hgrad_y Z₂))
  have htri := norm_sub_le (X₁ - X₂) ((T / lam) • (g₁ - g₂))
  rw [← hdiff, norm_smul, Real.norm_of_nonneg hTL] at htri
  have hmul : (T / lam) * (L ^ 2 * ‖Z₁ - Z₂‖ + L * ‖y₁ - y₂‖) =
      (T * L ^ 2 / lam) * ‖Z₁ - Z₂‖ + (T * L / lam) * ‖y₁ - y₂‖ := by ring
  exact (le_inv_mul_iff₀ (sub_pos.mpr ((div_lt_one hlam).mpr hlam_gt))).mpr
    (by linarith [mul_le_mul_of_nonneg_left hg_bound hTL])

/-- Abstract joint forward-propagation stability estimate for `proxTerminal` composed with an
$L$-Lipschitz output map `g_o` when $\lambda > T L^2$. -/
theorem stable_forward_abstract {F : Type*} [NormedAddCommGroup F]
    (G : E → Y → ℝ) (g_o : E → F) (lam T L : ℝ) (y₁ y₂ : Y) (X₁ X₂ : E)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hlam_gt : T * L ^ 2 < lam)
    (hG_conv₁ : ConvexOn ℝ Set.univ (fun W ↦ G W y₁)) (hG_c1₁ : ContDiff ℝ 1 (fun W ↦ G W y₁))
    (hG_conv₂ : ConvexOn ℝ Set.univ (fun W ↦ G W y₂)) (hG_c1₂ : ContDiff ℝ 1 (fun W ↦ G W y₂))
    (hgrad_x : ∀ Z₁ Z₂ : E,
      ‖gradient (fun W ↦ G W y₁) Z₁ - gradient (fun W ↦ G W y₁) Z₂‖ ≤ L ^ 2 * ‖Z₁ - Z₂‖)
    (hgrad_y : ∀ Z : E,
      ‖gradient (fun W ↦ G W y₁) Z - gradient (fun W ↦ G W y₂) Z‖ ≤ L * ‖y₁ - y₂‖)
    (hg_o : ∀ Z₁ Z₂ : E, ‖g_o Z₁ - g_o Z₂‖ ≤ L * ‖Z₁ - Z₂‖) :
    ‖g_o (proxTerminal G lam T y₁ 0 X₁) - g_o (proxTerminal G lam T y₂ 0 X₂)‖ ≤
      (1 - T * L ^ 2 / lam)⁻¹ * (L * ‖X₁ - X₂‖ + (T * L ^ 2 / lam) * ‖y₁ - y₂‖) := by
  calc ‖g_o (proxTerminal G lam T y₁ 0 X₁) - g_o (proxTerminal G lam T y₂ 0 X₂)‖
      ≤ L * ‖proxTerminal G lam T y₁ 0 X₁ - proxTerminal G lam T y₂ 0 X₂‖ := hg_o _ _
    _ ≤ L * ((1 - T * L ^ 2 / lam)⁻¹ * (‖X₁ - X₂‖ + (T * L / lam) * ‖y₁ - y₂‖)) :=
          mul_le_mul_of_nonneg_left (norm_proxTerminal_sub_pair_le G lam T L y₁ y₂ X₁ X₂ hL hT
            hlam_gt hG_conv₁ hG_c1₁ hG_conv₂ hG_c1₂ hgrad_x hgrad_y) hL
    _ = (1 - T * L ^ 2 / lam)⁻¹ * (L * ‖X₁ - X₂‖ + (T * L ^ 2 / lam) * ‖y₁ - y₂‖) := by ring

end ProxStability

private lemma inv_sub_mul_nonneg {T L lam : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hlam : T * L ^ 2 < lam) : 0 ≤ (1 - T * L ^ 2 / lam)⁻¹ * L :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr
    ((div_lt_one (lt_of_le_of_lt (mul_nonneg hT (pow_nonneg hL 2)) hlam)).mpr hlam).le)) hL

/-- Theorem 2, vectorized regression
case for $\lambda > T L^2$ with $L = \|\boldsymbol{\psi}_o\|_2$. -/
theorem thm_stable_forward_regression_vec {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} (y₁ y₂ : EuclideanSpace ℝ (Fin c)) (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (hT : 0 ≤ T) (hlam : T * outputOpNorm ψ_o ^ 2 < lam) :
    let L := outputOpNorm ψ_o
    ‖otRegressionOutputVec ψ_o lam T y₁ x₁ - otRegressionOutputVec ψ_o lam T y₂ x₂‖ ≤
      (1 - T * L ^ 2 / lam)⁻¹ * (L * ‖x₁ - x₂‖ + (T * L ^ 2 / lam) * ‖y₁ - y₂‖) := by
  intro L
  rw [otRegressionOutputVec_apply, otRegressionOutputVec_apply,
    otTerminalVec_apply, otTerminalVec_apply]
  exact stable_forward_abstract (regressionLoss ψ_o) (regressionOutput ψ_o) lam T L y₁ y₂ x₁ x₂
    (outputOpNorm_nonneg ψ_o) hT hlam (convexOn_regressionLoss ψ_o y₁)
    ((contDiff_regressionLoss ψ_o y₁).of_le one_le_two) (convexOn_regressionLoss ψ_o y₂)
    ((contDiff_regressionLoss ψ_o y₂).of_le one_le_two)
    (fun Z₁ Z₂ ↦ (lemma_lipschitz_regression ψ_o Z₁ Z₁ Z₂ y₁ y₁ y₂).1)
    (fun Z ↦ (lemma_lipschitz_regression ψ_o Z Z Z y₁ y₁ y₂).2) (norm_regressionOutput_sub_le ψ_o)

/-- Theorem 2, matrix regression case
for $\lambda > T L^2$ with $L = \|\boldsymbol{\psi}_o\|_2$. -/
theorem thm_stable_forward_regression {d n c : ℕ} (ψ_o : Matrix (Fin c) (Fin (d * n)) ℝ)
    {lam T : ℝ} (y₁ y₂ : EuclideanSpace ℝ (Fin c)) (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ)
    (hT : 0 ≤ T) (hlam : T * outputOpNorm ψ_o ^ 2 < lam) :
    let L := outputOpNorm ψ_o
    ‖otRegressionOutputMatrix ψ_o lam T y₁ X₁ - otRegressionOutputMatrix ψ_o lam T y₂ X₂‖ ≤
      (1 - T * L ^ 2 / lam)⁻¹ *
        (L * frobeniusNorm (X₁ - X₂) + (T * L ^ 2 / lam) * ‖y₁ - y₂‖) := by
  intro L
  rw [otRegressionOutputMatrix_eq_vec, otRegressionOutputMatrix_eq_vec, ← norm_vecFlatEquiv,
    map_sub]
  exact thm_stable_forward_regression_vec ψ_o y₁ y₂ _ _ hT hlam

/-- Theorem 2, vectorized
classification / next-token prediction case on the probability simplex $\Delta^{c-1}$. -/
theorem thm_stable_forward_classification_vec {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin c)}
    (hy₁ : IsProbSimplexVec y₁) (hy₂ : IsProbSimplexVec y₂)
    (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (hT : 0 ≤ T) (hlam : T * outputOpNorm ψ_o ^ 2 < lam) :
    let L := outputOpNorm ψ_o
    ‖otClassificationOutputVec ψ_o lam T y₁ x₁ - otClassificationOutputVec ψ_o lam T y₂ x₂‖ ≤
      (1 - T * L ^ 2 / lam)⁻¹ * (L * ‖x₁ - x₂‖ + (T * L ^ 2 / lam) * ‖y₁ - y₂‖) := by
  intro L
  rw [otClassificationOutputVec_apply, otClassificationOutputVec_apply,
    otTerminalVec_apply, otTerminalVec_apply]
  exact stable_forward_abstract (classificationLoss ψ_o) (classificationOutput ψ_o) lam T L
    y₁ y₂ x₁ x₂ (outputOpNorm_nonneg ψ_o) hT hlam (convexOn_classificationLoss ψ_o hy₁)
    ((contDiff_classificationLoss ψ_o y₁).of_le one_le_two) (convexOn_classificationLoss ψ_o hy₂)
    ((contDiff_classificationLoss ψ_o y₂).of_le one_le_two)
    (fun Z₁ Z₂ ↦ (lemma_lipschitz_classification ψ_o Z₁ Z₁ Z₂ hy₁ hy₁ hy₂).1)
    (fun Z ↦ (lemma_lipschitz_classification ψ_o Z Z Z hy₁ hy₁ hy₂).2)
    (norm_classificationOutput_sub_le ψ_o)

/-- Theorem 2, matrix classification
case on the probability simplex $\Delta^{c-1}$. -/
theorem thm_stable_forward_classification {d n c : ℕ} (ψ_o : Matrix (Fin c) (Fin (d * n)) ℝ)
    {lam T : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin c)}
    (hy₁ : IsProbSimplexVec y₁) (hy₂ : IsProbSimplexVec y₂)
    (X₁ X₂ : Matrix (Fin d) (Fin n) ℝ) (hT : 0 ≤ T) (hlam : T * outputOpNorm ψ_o ^ 2 < lam) :
    let L := outputOpNorm ψ_o
    ‖otClassificationOutputMatrix ψ_o lam T y₁ X₁ -
        otClassificationOutputMatrix ψ_o lam T y₂ X₂‖ ≤
      (1 - T * L ^ 2 / lam)⁻¹ *
        (L * frobeniusNorm (X₁ - X₂) + (T * L ^ 2 / lam) * ‖y₁ - y₂‖) := by
  intro L; rw [otClassificationOutputMatrix_eq_vec, otClassificationOutputMatrix_eq_vec,
    ← norm_vecFlatEquiv, map_sub]
  exact thm_stable_forward_classification_vec ψ_o hy₁ hy₂ _ _ hT hlam

/-- Same-target Lipschitz continuity of the trained regression OT-Transformer map with constant
$L(1 - T L^2 / \lambda)^{-1}$. -/
theorem lipschitzWith_otRegressionOutputVec {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} (y : EuclideanSpace ℝ (Fin c)) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) :
    let L := outputOpNorm ψ_o
    LipschitzWith (Real.toNNReal ((1 - T * L ^ 2 / lam)⁻¹ * L))
      (otRegressionOutputVec ψ_o lam T y) := by
  intro L; refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_sub_mul_nonneg hT (outputOpNorm_nonneg ψ_o) hlam),
    dist_eq_norm, dist_eq_norm]
  simpa [mul_assoc] using thm_stable_forward_regression_vec ψ_o y y x₁ x₂ hT hlam

/-- Same-target Lipschitz continuity of the trained classification OT-Transformer map with constant
$L(1 - T L^2 / \lambda)^{-1}$ for any probability-simplex target $y \in \Delta^{c-1}$. -/
theorem lipschitzWith_otClassificationOutputVec {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} {y : EuclideanSpace ℝ (Fin c)} (hy : IsProbSimplexVec y) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) :
    let L := outputOpNorm ψ_o
    LipschitzWith (Real.toNNReal ((1 - T * L ^ 2 / lam)⁻¹ * L))
      (otClassificationOutputVec ψ_o lam T y) := by
  intro L; refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_sub_mul_nonneg hT (outputOpNorm_nonneg ψ_o) hlam),
    dist_eq_norm, dist_eq_norm]
  simpa [mul_assoc] using thm_stable_forward_classification_vec ψ_o hy hy x₁ x₂ hT hlam

/-! ### 3. Regularization Constants, Monotonicity, Blow-up, and Unregularized Instability -/

section StabilityConstants

variable (T L lam : ℝ)

/-- Input-perturbation stability constant $C = (1 - T L^2 / \lambda)^{-1} L$ in
`\label{eq:intro_stable}`. -/
def stabilityConstC : ℝ := (1 - T * L ^ 2 / lam)⁻¹ * L
theorem stabilityConstC_def : stabilityConstC T L lam = (1 - T * L ^ 2 / lam)⁻¹ * L := by rfl
@[simp] theorem stabilityConstC_apply :
    stabilityConstC T L lam = (1 - T * L ^ 2 / lam)⁻¹ * L := by rfl

/-- Target-perturbation stability constant $C' = (1 - T L^2 / \lambda)^{-1} (T L^2 / \lambda)$ in
`\label{eq:intro_stable}`. -/
def stabilityConstC' : ℝ := (1 - T * L ^ 2 / lam)⁻¹ * (T * L ^ 2 / lam)
theorem stabilityConstC'_def :
    stabilityConstC' T L lam = (1 - T * L ^ 2 / lam)⁻¹ * (T * L ^ 2 / lam) := by rfl
@[simp] theorem stabilityConstC'_apply :
    stabilityConstC' T L lam = (1 - T * L ^ 2 / lam)⁻¹ * (T * L ^ 2 / lam) := by rfl

end StabilityConstants

/-- Positivity of $C(T, L, \lambda)$ when $0 \le T$, $0 < L$, and $T L^2 < \lambda$. -/
theorem stabilityConstC_pos {T L lam : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (hlam : T * L ^ 2 < lam) :
    0 < stabilityConstC T L lam := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hT (pow_nonneg hL.le 2)) hlam
  rw [stabilityConstC_apply]
  exact mul_pos (inv_pos.mpr (sub_pos.mpr ((div_lt_one hlam_pos).mpr hlam))) hL

/-- Positivity of $C'(T, L, \lambda)$ when $0 < T$, $0 < L$, and $T L^2 < \lambda$. -/
theorem stabilityConstC'_pos {T L lam : ℝ} (hT : 0 < T) (hL : 0 < L) (hlam : T * L ^ 2 < lam) :
    0 < stabilityConstC' T L lam := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg hT.le (pow_nonneg hL.le 2)) hlam
  rw [stabilityConstC'_apply]
  exact mul_pos (inv_pos.mpr (sub_pos.mpr ((div_lt_one hlam_pos).mpr hlam)))
    (div_pos (mul_pos hT (sq_pos_of_pos hL)) hlam_pos)

/-- Monotone decrease of $C(T, L, \lambda)$ as regularization strength $\lambda$ increases. -/
theorem stabilityConstC_anti {T L lam₁ lam₂ : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hlam₁ : T * L ^ 2 < lam₁) (hle : lam₁ ≤ lam₂) :
    stabilityConstC T L lam₂ ≤ stabilityConstC T L lam₁ := by
  have h1 : 0 < lam₁ := lt_of_le_of_lt (mul_nonneg hT (pow_nonneg hL 2)) hlam₁
  have hdiv := div_le_div_of_nonneg_left (mul_nonneg hT (pow_nonneg hL 2)) h1 hle
  rw [stabilityConstC_apply, stabilityConstC_apply]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (sub_pos.mpr ((div_lt_one h1).mpr hlam₁)) (sub_le_sub_left hdiv 1)) hL

/-- Monotone decrease of $C'(T, L, \lambda)$ as regularization strength $\lambda$ increases. -/
theorem stabilityConstC'_anti {T L lam₁ lam₂ : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hlam₁ : T * L ^ 2 < lam₁) (hle : lam₁ ≤ lam₂) :
    stabilityConstC' T L lam₂ ≤ stabilityConstC' T L lam₁ := by
  have h1 : 0 < lam₁ := lt_of_le_of_lt (mul_nonneg hT (pow_nonneg hL 2)) hlam₁
  have hdiv := div_le_div_of_nonneg_left (mul_nonneg hT (pow_nonneg hL 2)) h1 hle
  have hsub_pos : 0 < 1 - T * L ^ 2 / lam₁ := sub_pos.mpr ((div_lt_one h1).mpr hlam₁)
  have hinv_le := inv_anti₀ hsub_pos (sub_le_sub_left hdiv 1)
  have hinv_nonneg : 0 ≤ (1 - T * L ^ 2 / lam₂)⁻¹ :=
    inv_nonneg.mpr (le_trans hsub_pos.le (sub_le_sub_left hdiv 1))
  have hdiv_nonneg : 0 ≤ T * L ^ 2 / lam₂ :=
    div_nonneg (mul_nonneg hT (pow_nonneg hL 2)) (lt_of_lt_of_le h1 hle).le
  rw [stabilityConstC'_apply, stabilityConstC'_apply]; gcongr

private lemma tendsto_inv_one_sub_atTop (a : ℝ) :
    Tendsto (fun lam : ℝ ↦ (1 - a / lam)⁻¹) atTop (𝓝 1) := by
  have hsub : Tendsto (fun lam : ℝ ↦ 1 - a / lam) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ)))
  simpa using hsub.inv₀ one_ne_zero

/-- As $\lambda \to \infty$, $C(T, L, \lambda) \to L$. -/
theorem tendsto_stabilityConstC_atTop (T L : ℝ) :
    Tendsto (stabilityConstC T L) atTop (𝓝 L) := by
  rw [show stabilityConstC T L = fun lam ↦ (1 - T * L ^ 2 / lam)⁻¹ * L from
    funext (stabilityConstC_def T L)]
  simpa using (tendsto_inv_one_sub_atTop (T * L ^ 2)).mul_const L

/-- As $\lambda \to \infty$, $C'(T, L, \lambda) \to 0$. -/
theorem tendsto_stabilityConstC'_atTop (T L : ℝ) :
    Tendsto (stabilityConstC' T L) atTop (𝓝 0) := by
  rw [show stabilityConstC' T L = fun lam ↦ (1 - T * L ^ 2 / lam)⁻¹ * (T * L ^ 2 / lam) from
    funext (stabilityConstC'_def T L)]
  simpa using (tendsto_inv_one_sub_atTop (T * L ^ 2)).mul
    ((tendsto_const_nhds (x := T * L ^ 2)).div_atTop (tendsto_id (α := ℝ)))

private lemma tendsto_sub_div_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun lam : ℝ ↦ 1 - a / lam) (𝓝[>] a) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun lam : ℝ ↦ 1 - a / lam) a :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id ha.ne')
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))
    rwa [show (1 : ℝ) - a / a = 0 by field_simp [ha.ne']; ring] at ht
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact sub_pos.mpr ((div_lt_one (lt_trans ha hlam)).mpr hlam)

/-- Blow-up of $C(T, L, \lambda)$ as $\lambda \downarrow T L^2$ when $T > 0$ and $L > 0$. -/
theorem tendsto_stabilityConstC_nhdsGT_atTop {T L : ℝ} (hT : 0 < T) (hL : 0 < L) :
    Tendsto (stabilityConstC T L) (𝓝[>] (T * L ^ 2)) atTop := by
  have hinv := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp
    (tendsto_sub_div_nhdsGT_zero (mul_pos hT (sq_pos_of_pos hL)))
  rw [show stabilityConstC T L = fun lam ↦ (1 - T * L ^ 2 / lam)⁻¹ * L from
    funext (stabilityConstC_def T L)]
  exact hinv.atTop_mul_const hL

/-- Blow-up of $C'(T, L, \lambda)$ as $\lambda \downarrow T L^2$ when $T > 0$ and $L > 0$. -/
theorem tendsto_stabilityConstC'_nhdsGT_atTop {T L : ℝ} (hT : 0 < T) (hL : 0 < L) :
    Tendsto (stabilityConstC' T L) (𝓝[>] (T * L ^ 2)) atTop := by
  have ha : 0 < T * L ^ 2 := mul_pos hT (sq_pos_of_pos hL)
  have hinv := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp (tendsto_sub_div_nhdsGT_zero ha)
  have hlim : Tendsto (fun lam : ℝ ↦ T * L ^ 2 / lam) (𝓝[>] (T * L ^ 2)) (𝓝 1) := by
    have hcont : ContinuousAt (fun lam : ℝ ↦ T * L ^ 2 / lam) (T * L ^ 2) :=
      continuousAt_const.div continuousAt_id ha.ne'
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (T * L ^ 2)))
    rwa [div_self ha.ne'] at ht
  rw [show stabilityConstC' T L = fun lam ↦ (1 - T * L ^ 2 / lam)⁻¹ * (T * L ^ 2 / lam) from
    funext (stabilityConstC'_def T L)]
  exact hinv.atTop_mul_pos zero_lt_one hlim

/-- Unregularized ($\lambda = 0$) unstable forward-propagation witness:
in the $d = n = c = 1$ regression problem with $T > 0$, $\boldsymbol{\psi}_o = (1)$, and
training datum $(\mathbf{x}_0 = 0, \mathbf{y} = 0)$, for every bound
$C_{\mathrm{bound}} \in \mathbb{R}$ and any $C' \in \mathbb{R}$, there is a smooth linear velocity
field $f(\mathbf{x}, t) = K \mathbf{x}$ whose unique trajectory from $0$ achieves the exact
$\lambda = 0$ global minimum $0$ of the control objective, while on test inputs $\mathbf{x}_1 = 0$,
$\mathbf{x}_2 = 1$ with $\mathbf{y}_1 = \mathbf{y}_2 = 0$, the terminal outputs violate
$\|\tilde{\mathbf{y}}_1 - \tilde{\mathbf{y}}_2\|_2 \le
C_{\mathrm{bound}}\|\mathbf{x}_1 - \mathbf{x}_2\|_2 + C'\|\mathbf{y}_1 - \mathbf{y}_2\|_2$. -/
theorem exists_unbounded_forward_propagation_of_lam_zero {T : ℝ} (hT : 0 < T)
    (C_bound C' : ℝ) :
    let ψ_o : Matrix (Fin 1) (Fin (1 * 1)) ℝ := Matrix.of fun _ _ ↦ 1
    let G := regressionLoss ψ_o
    ∃ K : ℝ,
      let f : EuclideanSpace ℝ (Fin (1 * 1)) → ℝ → EuclideanSpace ℝ (Fin (1 * 1)) :=
        fun x _ ↦ K • x
      let flow : EuclideanSpace ℝ (Fin (1 * 1)) → ℝ → EuclideanSpace ℝ (Fin (1 * 1)) :=
        fun x t ↦ Real.exp (K * t) • x
      ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin (1 * 1)) × ℝ ↦ f p.1 p.2) ∧
      (∀ x, IsHiddenTrajectory f 0 T x (flow x)) ∧
      (∀ x γ, IsHiddenTrajectory f 0 T x γ → ∀ t ∈ Set.Icc 0 T, γ t = flow x t) ∧
      controlSampleObjective G 0 0 T 0 (flow 0) (fun t ↦ f (flow 0 t) t) = 0 ∧
      (∀ γ u, 0 ≤ controlSampleObjective G 0 0 T 0 γ u) ∧
      outputOpNorm ψ_o = 1 ∧
      let x₁ : EuclideanSpace ℝ (Fin (1 * 1)) := vecFlatEquiv 1 1 0
      let x₂ : EuclideanSpace ℝ (Fin (1 * 1)) := vecFlatEquiv 1 1 1
      let y₁ : EuclideanSpace ℝ (Fin 1) := 0
      let y₂ : EuclideanSpace ℝ (Fin 1) := 0
      ‖x₁ - x₂‖ = 1 ∧
      C_bound * ‖x₁ - x₂‖ + C' * ‖y₁ - y₂‖ <
        ‖regressionOutput ψ_o (flow x₁ T) - regressionOutput ψ_o (flow x₂ T)‖ := by
  intro ψ_o G; refine ⟨(max C_bound 0 + 1) / T, ?_⟩; intro f flow
  let K : ℝ := (max C_bound 0 + 1) / T
  have hflow_deriv (x : EuclideanSpace ℝ (Fin (1 * 1))) (t : ℝ) :
      HasDerivAt (flow x) (f (flow x t) t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (K * s)) (Real.exp (K * t) * K) t := by
      simpa using ((hasDerivAt_id t).const_mul K).exp
    convert h1.smul_const x using 1
    dsimp only [f, flow]; rw [smul_smul, mul_comm K]
  have htraj (x : EuclideanSpace ℝ (Fin (1 * 1))) : IsHiddenTrajectory f 0 T x (flow x) :=
    isHiddenTrajectory_iff.mpr ⟨by simp [flow],
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        continuous_const).continuousOn, fun t _ ↦ (hflow_deriv x t).hasDerivWithinAt⟩
  have hunique (x : EuclideanSpace ℝ (Fin (1 * 1))) (γ : ℝ → EuclideanSpace ℝ (Fin (1 * 1)))
      (hγ : IsHiddenTrajectory f 0 T x γ) : ∀ t ∈ Set.Icc 0 T, γ t = flow x t := by
    obtain ⟨hγ0, _, hγ_deriv⟩ := isHiddenTrajectory_iff.mp hγ
    let g : ℝ → EuclideanSpace ℝ (Fin (1 * 1)) := fun s ↦ Real.exp (-(K * s)) • γ s
    have hg_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g 0 (Set.Icc 0 T) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(K * u)))
          (Real.exp (-(K * s)) * (-K)) s := by
        simpa using (((hasDerivAt_id s).const_mul K).neg).exp
      refine (hexp.hasDerivWithinAt.smul (hγ_deriv s hs)).congr_deriv ?_
      dsimp only [f, K]; rw [smul_smul, ← add_smul]; simp
    intro t ht
    have hgt : g t = g 0 := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hg_deriv s hs).differentiableWithinAt) (fun s hs ↦ by
        rw [(hg_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT s hs)]; simp)
      ht ⟨le_rfl, hT.le⟩
    dsimp only [g] at hgt; rw [mul_zero, neg_zero, Real.exp_zero, one_smul, hγ0] at hgt
    simpa [flow, smul_smul, ← Real.exp_add] using congr_arg (fun v ↦ Real.exp (K * t) • v) hgt
  let x₁ : EuclideanSpace ℝ (Fin (1 * 1)) := vecFlatEquiv 1 1 0
  let x₂ : EuclideanSpace ℝ (Fin (1 * 1)) := vecFlatEquiv 1 1 1
  have hx₁ : x₁ = 0 := map_zero (vecFlatEquiv 1 1)
  have hx₂_norm : ‖x₂‖ = 1 := by
    dsimp only [x₂]; rw [norm_vecFlatEquiv, ← sq_eq_sq₀ (frobeniusNorm_nonneg _) zero_le_one,
      frobeniusNorm_sq]; simp
  have hx_dist : ‖x₁ - x₂‖ = 1 := by rw [hx₁, zero_sub, norm_neg, hx₂_norm]
  have hψ_apply (x : EuclideanSpace ℝ (Fin (1 * 1))) : ‖outputLin ψ_o x‖ = ‖x‖ := by
    have hsq : ‖outputLin ψ_o x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [ψ_o, ofLp_outputLin_apply, Matrix.mulVec, dotProduct]
    nlinarith [norm_nonneg (outputLin ψ_o x), norm_nonneg x]
  have hop_norm : outputOpNorm ψ_o = 1 := by
    rw [outputOpNorm_eq_opNorm_outputLin]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      linarith [hψ_apply x]) ?_
    have hle := ContinuousLinearMap.le_opNorm (outputLin ψ_o) x₂
    rwa [hψ_apply, hx₂_norm, mul_one] at hle
  have hout :
      ‖regressionOutput ψ_o (flow x₁ T) - regressionOutput ψ_o (flow x₂ T)‖ = Real.exp (K * T) := by
    rw [show regressionOutput ψ_o (flow x₁ T) = 0 by simp [flow, hx₁, regressionOutput_apply],
      show regressionOutput ψ_o (flow x₂ T) = Real.exp (K * T) • outputLin ψ_o x₂ by
        dsimp only [flow]; rw [regressionOutput_apply, map_smul],
      zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      hψ_apply, hx₂_norm, mul_one]
  refine ⟨(contDiff_const (c := K)).smul contDiff_fst, htraj, hunique, ?_,
    fun γ u ↦ by rw [controlSampleObjective_apply]; linarith [regressionLoss_nonneg ψ_o (γ T) 0],
    hop_norm, hx_dist, ?_⟩
  · rw [controlSampleObjective_apply, show flow 0 T = 0 by simp [flow]]
    dsimp only [G]; rw [regressionLoss_apply, map_zero, sub_self, norm_zero]; ring
  · change C_bound * ‖x₁ - x₂‖ + C' * ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ < _
    rw [sub_self, norm_zero, mul_zero, add_zero, hx_dist, mul_one, hout]
    have hKT_eq : K * T = max C_bound 0 + 1 := div_mul_cancel₀ _ hT.ne'
    linarith [Real.add_one_le_exp (K * T), le_max_left C_bound 0]

/-! ### 4. Wasserstein Distributional Robustness (`prop:wassersteinstab`) -/

private lemma lipschitzWith_of_stable_forward_abstract {m c : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] (G : EuclideanSpace ℝ (Fin m) → Y → ℝ)
    (g_o : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c))
    (lam T L : ℝ) (y : Y) (hL : 0 ≤ L) (hT : 0 ≤ T) (hlam : T * L ^ 2 < lam)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hgrad_x : ∀ Z₁ Z₂ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun W ↦ G W y) Z₁ - gradient (fun W ↦ G W y) Z₂‖ ≤ L ^ 2 * ‖Z₁ - Z₂‖)
    (hg_o : ∀ Z₁ Z₂ : EuclideanSpace ℝ (Fin m), ‖g_o Z₁ - g_o Z₂‖ ≤ L * ‖Z₁ - Z₂‖) :
    LipschitzWith (Real.toNNReal ((1 - T * L ^ 2 / lam)⁻¹ * L))
      (fun x ↦ g_o (otTerminalVec G lam T y x)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_sub_mul_nonneg hT hL hlam), dist_eq_norm, dist_eq_norm]
  simpa [otTerminalVec_apply, mul_assoc] using stable_forward_abstract G g_o lam T L y y x₁ x₂
    hL hT hlam hG_conv hG_c1 hG_conv hG_c1 hgrad_x (fun Z ↦ by simp) hg_o

private lemma wassersteinEDist_l2_of_lipschitzWith {m c : ℕ} {K : ℝ} (hK : 0 ≤ K)
    {T_vec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c)}
    (hLip : LipschitzWith (Real.toNNReal K) T_vec)
    (p : ℝ≥0∞) (μ ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p (μ.map T_vec) (ν.map T_vec) ≤
      ENNReal.ofReal K * TauCeti.wassersteinEDist p μ ν := by
  have hpush := TauCeti.wassersteinEDist_map_le_mul (p := p) measurable_edist
    hLip.continuous.measurable hLip μ ν
  rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal K hK] at hpush

/-- Theorem 3, abstract Euclidean $L^2$ Wasserstein stability
for every $p \in [0, \infty]$. -/
theorem thm_wasserstein_stab_l2_abstract {m c : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (G : EuclideanSpace ℝ (Fin m) → Y → ℝ)
    (g_o : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c))
    (lam T L : ℝ) (y : Y) (hL : 0 ≤ L) (hT : 0 ≤ T) (hlam : T * L ^ 2 < lam)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hgrad_x : ∀ Z₁ Z₂ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun W ↦ G W y) Z₁ - gradient (fun W ↦ G W y) Z₂‖ ≤ L ^ 2 * ‖Z₁ - Z₂‖)
    (hg_o : ∀ Z₁ Z₂ : EuclideanSpace ℝ (Fin m), ‖g_o Z₁ - g_o Z₂‖ ≤ L * ‖Z₁ - Z₂‖)
    (p : ℝ≥0∞) (μ ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let T_vec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c) :=
      fun x ↦ g_o (otTerminalVec G lam T y x)
    TauCeti.wassersteinEDist p (μ.map T_vec) (ν.map T_vec) ≤
      ENNReal.ofReal ((1 - T * L ^ 2 / lam)⁻¹ * L) * TauCeti.wassersteinEDist p μ ν :=
  wassersteinEDist_l2_of_lipschitzWith (inv_sub_mul_nonneg hT hL hlam)
    (lipschitzWith_of_stable_forward_abstract G g_o lam T L y hL hT hlam
      hG_conv hG_c1 hgrad_x hg_o) p μ ν

/-- Theorem 3, Euclidean $L^2$ regression specialization. -/
theorem thm_wasserstein_stab_l2_regression {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} (y : EuclideanSpace ℝ (Fin c)) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) (p : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let L := outputOpNorm ψ_o
    TauCeti.wassersteinEDist p (μ.map (otRegressionOutputVec ψ_o lam T y))
      (ν.map (otRegressionOutputVec ψ_o lam T y)) ≤
      ENNReal.ofReal ((1 - T * L ^ 2 / lam)⁻¹ * L) * TauCeti.wassersteinEDist p μ ν :=
  wassersteinEDist_l2_of_lipschitzWith (inv_sub_mul_nonneg hT (outputOpNorm_nonneg ψ_o) hlam)
    (lipschitzWith_otRegressionOutputVec ψ_o y hT hlam) p μ ν

/-- Theorem 3, Euclidean $L^2$ classification specialization on
the probability simplex $\Delta^{c-1}$. -/
theorem thm_wasserstein_stab_l2_classification {m c : ℕ} (ψ_o : Matrix (Fin c) (Fin m) ℝ)
    {lam T : ℝ} {y : EuclideanSpace ℝ (Fin c)} (hy : IsProbSimplexVec y) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) (p : ℝ≥0∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let L := outputOpNorm ψ_o
    TauCeti.wassersteinEDist p (μ.map (otClassificationOutputVec ψ_o lam T y))
      (ν.map (otClassificationOutputVec ψ_o lam T y)) ≤
      ENNReal.ofReal ((1 - T * L ^ 2 / lam)⁻¹ * L) * TauCeti.wassersteinEDist p μ ν :=
  wassersteinEDist_l2_of_lipschitzWith (inv_sub_mul_nonneg hT (outputOpNorm_nonneg ψ_o) hlam)
    (lipschitzWith_otClassificationOutputVec ψ_o hy hT hlam) p μ ν

/-- Dimension-and-exponent norm-equivalence constant
$\hat{C}(p) = \max\bigl(1, \sqrt{d n}\, c^{1/p}\bigr) > 0$ in Theorem 3. -/
def chat (d n c : ℕ) (p : ℝ) : ℝ := max 1 (Real.sqrt (d * n) * (c : ℝ) ^ (1 / p))
theorem chat_def (d n c : ℕ) (p : ℝ) :
    chat d n c p = max 1 (Real.sqrt (d * n) * (c : ℝ) ^ (1 / p)) := by rfl
@[simp] theorem chat_apply (d n c : ℕ) (p : ℝ) :
    chat d n c p = max 1 (Real.sqrt (d * n) * (c : ℝ) ^ (1 / p)) := by rfl

/-- Strict positivity of `chat d n c p` for all dimensions and exponents. -/
theorem chat_pos (d n c : ℕ) (p : ℝ) : 0 < chat d n c p := by
  rw [chat_apply]; exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

private lemma norm_toLp_two_le_sqrt_mul {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x : PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ ℝ)) :
    ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin m))‖ ≤ Real.sqrt m * ‖x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hsq : ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ (m : ℝ) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin m, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2
      _ = (m : ℝ) * ‖x‖ ^ 2 := by simp
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg m),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma norm_toLp_ofReal_le_rpow_mul {c : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (z : EuclideanSpace ℝ (Fin c)) :
    ‖(WithLp.toLp (ENNReal.ofReal p) z.ofLp :
        PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ))‖ ≤ (c : ℝ) ^ (1 / p) * ‖z‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [PiLp.norm_eq_sum (by rwa [htoReal]), htoReal]
  have hsum : ∑ i : Fin c, ‖z.ofLp i‖ ^ p ≤ (c : ℝ) * ‖z‖ ^ p := by
    calc ∑ i : Fin c, ‖z.ofLp i‖ ^ p ≤ ∑ _i : Fin c, ‖z‖ ^ p :=
          Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le z i) hp_pos.le
      _ = (c : ℝ) * ‖z‖ ^ p := by simp
  calc (∑ i : Fin c, ‖z.ofLp i‖ ^ p) ^ (1 / p)
      ≤ ((c : ℝ) * ‖z‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum (one_div_nonneg.mpr hp_pos.le)
    _ = (c : ℝ) ^ (1 / p) * (‖z‖ ^ p) ^ (1 / p) :=
          Real.mul_rpow (Nat.cast_nonneg c) (Real.rpow_nonneg (norm_nonneg z) p)
    _ = (c : ℝ) ^ (1 / p) * ‖z‖ := by
          rw [← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma exists_wassersteinEDist_piLp_of_lipschitzWith {m c : ℕ} {p L lam T : ℝ}
    (hp : 1 ≤ p) (hT : 0 ≤ T) (hL : 0 ≤ L) (hlam : T * L ^ 2 < lam)
    {T_vec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c)}
    (hLip : LipschitzWith (Real.toNNReal ((1 - T * L ^ 2 / lam)⁻¹ * L)) T_vec)
    (Chat : ℝ) (hChat_pos : 0 < Chat)
    (hChat_eq : max 1 (Real.sqrt m * (c : ℝ) ^ (1 / p)) = Chat) :
    ∃ C_hat > 0,
      ∀ (μ ν : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ ℝ)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        let T_p : PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ ℝ) →
            PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ) :=
          fun x ↦ WithLp.toLp (ENNReal.ofReal p) (T_vec (WithLp.toLp 2 x.ofLp)).ofLp
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map T_p) (ν.map T_p) ≤
          ENNReal.ofReal (C_hat * L * (1 - T * L ^ 2 / lam)⁻¹) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν := by
  let K := (1 - T * L ^ 2 / lam)⁻¹ * L
  have hK : 0 ≤ K := inv_sub_mul_nonneg hT hL hlam
  have hChat_nonneg : 0 ≤ Chat := hChat_pos.le
  refine ⟨Chat, hChat_pos, fun μ ν _ _ ↦ ?_⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let T_p : PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ ℝ) →
      PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ) :=
    fun x ↦ WithLp.toLp (ENNReal.ofReal p) (T_vec (WithLp.toLp 2 x.ofLp)).ofLp
  have hLip_p : LipschitzWith (Real.toNNReal (Chat * K)) T_p := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal _ (mul_nonneg hChat_nonneg hK), dist_eq_norm, dist_eq_norm]
    let u₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x₁.ofLp
    let u₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x₂.ofLp
    have hvec_le : ‖T_vec u₁ - T_vec u₂‖ ≤ K * ‖u₁ - u₂‖ := by
      have hd := hLip.dist_le_mul u₁ u₂
      rwa [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm] at hd
    have h1 := norm_toLp_ofReal_le_rpow_mul hp (T_vec u₁ - T_vec u₂)
    have h2 := norm_toLp_two_le_sqrt_mul hp (x₁ - x₂)
    change ‖(WithLp.toLp (ENNReal.ofReal p) (T_vec u₁ - T_vec u₂).ofLp :
        PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ))‖ ≤ _
    calc ‖(WithLp.toLp (ENNReal.ofReal p) (T_vec u₁ - T_vec u₂).ofLp :
            PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ))‖
        ≤ (c : ℝ) ^ (1 / p) * ‖T_vec u₁ - T_vec u₂‖ := h1
      _ ≤ (c : ℝ) ^ (1 / p) * (K * ‖u₁ - u₂‖) :=
            mul_le_mul_of_nonneg_left hvec_le (Real.rpow_nonneg (Nat.cast_nonneg c) _)
      _ ≤ (c : ℝ) ^ (1 / p) * (K * (Real.sqrt m * ‖x₁ - x₂‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK)
              (Real.rpow_nonneg (Nat.cast_nonneg c) _)
      _ = (Real.sqrt m * (c : ℝ) ^ (1 / p)) * (K * ‖x₁ - x₂‖) := by ring
      _ ≤ Chat * (K * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_right
            (hChat_eq ▸ le_max_right 1 _) (mul_nonneg hK (norm_nonneg _))
      _ = Chat * K * ‖x₁ - x₂‖ := by ring
  have hmeas : Measurable T_p := (WithLp.measurable_toLp _ _).comp
    ((WithLp.measurable_ofLp _ _).comp (hLip.continuous.measurable.comp
      ((WithLp.measurable_toLp _ _).comp (WithLp.measurable_ofLp _ _))))
  have hpush := TauCeti.wassersteinEDist_map_le_mul (p := ENNReal.ofReal p)
    measurable_edist hmeas hLip_p μ ν
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (mul_nonneg hChat_nonneg hK),
    show Chat * K = Chat * L * (1 - T * L ^ 2 / lam)⁻¹ by dsimp [K]; ring] at hpush
  exact hpush

/-- Theorem 3, abstract $\ell^p$
$p$-Wasserstein stability for any $p \ge 1$. -/
theorem thm_wasserstein_stab_lp_abstract {m c : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (G : EuclideanSpace ℝ (Fin m) → Y → ℝ)
    (g_o : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin c))
    (lam T L : ℝ) (y : Y) (hL : 0 ≤ L) (hT : 0 ≤ T) (hlam : T * L ^ 2 < lam)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hgrad_x : ∀ Z₁ Z₂ : EuclideanSpace ℝ (Fin m),
      ‖gradient (fun W ↦ G W y) Z₁ - gradient (fun W ↦ G W y) Z₂‖ ≤ L ^ 2 * ‖Z₁ - Z₂‖)
    (hg_o : ∀ Z₁ Z₂ : EuclideanSpace ℝ (Fin m), ‖g_o Z₁ - g_o Z₂‖ ≤ L * ‖Z₁ - Z₂‖)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ Chat > 0,
      ∀ (μ ν : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ ℝ)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        let T_p : PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ ℝ) →
            PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ) :=
          fun x ↦ WithLp.toLp (ENNReal.ofReal p)
            (g_o (otTerminalVec G lam T y (WithLp.toLp 2 x.ofLp))).ofLp
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map T_p) (ν.map T_p) ≤
          ENNReal.ofReal (Chat * L * (1 - T * L ^ 2 / lam)⁻¹) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν :=
  exists_wassersteinEDist_piLp_of_lipschitzWith hp hT hL hlam
    (lipschitzWith_of_stable_forward_abstract G g_o lam T L y hL hT hlam hG_conv hG_c1 hgrad_x hg_o)
    _ (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) rfl

/-- Theorem 3, $\ell^p$
$p$-Wasserstein stability for regression OT-Transformers for any $p \ge 1$. -/
theorem thm_wasserstein_stab_lp_regression {d n c : ℕ}
    (ψ_o : Matrix (Fin c) (Fin (d * n)) ℝ) (lam T : ℝ)
    (y : EuclideanSpace ℝ (Fin c)) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ∃ Chat > 0,
      ∀ (μ ν : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        let L := outputOpNorm ψ_o
        let T_p : PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ) →
            PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ) :=
          fun x ↦ WithLp.toLp (ENNReal.ofReal p)
            (otRegressionOutputVec ψ_o lam T y (WithLp.toLp 2 x.ofLp)).ofLp
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map T_p) (ν.map T_p) ≤
          ENNReal.ofReal (Chat * L * (1 - T * L ^ 2 / lam)⁻¹) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν :=
  exists_wassersteinEDist_piLp_of_lipschitzWith hp hT (outputOpNorm_nonneg ψ_o) hlam
    (lipschitzWith_otRegressionOutputVec ψ_o y hT hlam) (chat d n c p) (chat_pos d n c p)
    (by rw [chat_apply, Nat.cast_mul])

/-- Theorem 3, $\ell^p$
$p$-Wasserstein stability for classification OT-Transformers for any $p \ge 1$ and any
probability-simplex target $y \in \Delta^{c-1}$. -/
theorem thm_wasserstein_stab_lp_classification {d n c : ℕ}
    (ψ_o : Matrix (Fin c) (Fin (d * n)) ℝ) (lam T : ℝ)
    {y : EuclideanSpace ℝ (Fin c)} (hy : IsProbSimplexVec y) (hT : 0 ≤ T)
    (hlam : T * outputOpNorm ψ_o ^ 2 < lam) (p : ℝ) (hp : 1 ≤ p) :
    ∃ Chat > 0,
      ∀ (μ ν : Measure (PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        let L := outputOpNorm ψ_o
        let T_p : PiLp (ENNReal.ofReal p) (fun _ : Fin (d * n) ↦ ℝ) →
            PiLp (ENNReal.ofReal p) (fun _ : Fin c ↦ ℝ) :=
          fun x ↦ WithLp.toLp (ENNReal.ofReal p)
            (otClassificationOutputVec ψ_o lam T y (WithLp.toLp 2 x.ofLp)).ofLp
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ.map T_p) (ν.map T_p) ≤
          ENNReal.ofReal (Chat * L * (1 - T * L ^ 2 / lam)⁻¹) *
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν :=
  exists_wassersteinEDist_piLp_of_lipschitzWith hp hT (outputOpNorm_nonneg ψ_o) hlam
    (lipschitzWith_otClassificationOutputVec ψ_o hy hT hlam) (chat d n c p) (chat_pos d n c p)
    (by rw [chat_apply, Nat.cast_mul])

end Papers.arxiv_2505_13499

end
