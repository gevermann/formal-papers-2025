module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, "The Coupling Strength Is a Scale
Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy",
arXiv:2512.01006 (v1), https://arxiv.org/abs/2512.01006. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2512_01006/README.md.
-/

public import Papers.arxiv_2512_01006.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Coupling-Strength Invariance of Trained Threshold Power-Law Reservoirs

This module formalizes the encoder/decoder/trajectory rescaling transformation, algebraic and
dynamical conjugacy of low-rank trained threshold power-law reservoirs, coupling-strength
independence of mean-squared test accuracy, preservation of both global and local optima across
coupling strengths, and coupling invariance of the achievable and infimal test-loss sets from
Wilten Nicola, *The Coupling Strength Is a Scale Parameter in Threshold Power-Law Reservoirs and
Does Not Influence Training Accuracy* (`arXiv:2512.01006v1`).

## Main declarations

- **Encoder, decoder, and trajectory rescaling maps**:
  - `Papers.arxiv_2512_01006.rescaledDecoder`, `Papers.arxiv_2512_01006.rescaledEncoder`,
    `Papers.arxiv_2512_01006.rescaledTrajectory`: explicit rescaling maps
    $\hat{\bm{\phi}} = (\bar{g}/g^*)^{k/(k-1)}\bm{\phi}$,
    $\hat{\bm{\eta}} = (g^*/\bar{g})^{1/(k-1)}\bm{\eta}$, and
    $\bm{y}(t) = (g^*/\bar{g})^{1/(k-1)}\bm{z}(t)$, together with identity and transitive
    composition laws (`Papers.arxiv_2512_01006.rescaledDecoder_self`,
    `Papers.arxiv_2512_01006.rescaledEncoder_self`,
    `Papers.arxiv_2512_01006.rescaledTrajectory_self`,
    `Papers.arxiv_2512_01006.rescaledDecoder_trans`,
    `Papers.arxiv_2512_01006.rescaledEncoder_trans`,
    `Papers.arxiv_2512_01006.rescaledTrajectory_trans`).
  - `Papers.arxiv_2512_01006.encoderDecoderScaleEquiv`: bundled $\mathbb{R}$-linear
    homeomorphism on encoder-decoder matrix pairs.
- **Algebraic and trajectory conjugacy of trained reservoirs**:
  - `Papers.arxiv_2512_01006.rescaledEncoder_mul_transpose_rescaledDecoder`,
    `Papers.arxiv_2512_01006.perturbedWeights_rescaled`: rank-$m$ feedback scaling
    $\hat{\bm{\eta}}\hat{\bm{\phi}}^T = (\bar{g}/g^*)\bm{\eta}\bm{\phi}^T$ and perturbed
    weight-matrix scaling for $k \ne 1$.
  - `Papers.arxiv_2512_01006.decodedOutput_rescaled_state`,
    `Papers.arxiv_2512_01006.decodedOutput_rescaledTrajectory`,
    `Papers.arxiv_2512_01006.testLoss_rescaled`: exact readout and test-loss invariance under
    state/decoder rescaling.
  - `Papers.arxiv_2512_01006.smul_trainedReservoirVecField_eq`,
    `Papers.arxiv_2512_01006.isTrainedReservoirSolOn_rescaled_iff`,
    `Papers.arxiv_2512_01006.isTrainedReservoirSol_rescaled_iff`: vector-field equivariance and
    exact solution conjugacy for $k \ne 1$ and $g^*, \bar{g} > 0$.
- **Coupling-strength independence of trained reservoir accuracy**:
  - `Papers.arxiv_2512_01006.theorem1_exists_rescaled_pair`,
    `Papers.arxiv_2512_01006.theorem1_exists_rescaled_encoder_decoder`,
    `Papers.arxiv_2512_01006.theorem1_exists_rescaled_of_continuousOn`: existence of a rescaled
    encoder/decoder pair and trajectory at any target coupling $\bar{g} > 0$ matching decoded
    output and test loss.
- **Global and local optimality preservation and infimum test-loss invariance**:
  - `Papers.arxiv_2512_01006.TrainedConfig`, `Papers.arxiv_2512_01006.validTrainedConfigs`,
    `Papers.arxiv_2512_01006.trainedConfigScaleEquiv`,
    `Papers.arxiv_2512_01006.configTestLoss`: topological configuration carrier on `[0, T]`, valid
    solution locus, continuous linear rescaling equivalence, and configuration test loss.
  - `Papers.arxiv_2512_01006.configTestLoss_eq_testLoss`,
    `Papers.arxiv_2512_01006.configTestLoss_trainedConfigScaleEquiv`,
    `Papers.arxiv_2512_01006.isMinOn_configTestLoss_iff`,
    `Papers.arxiv_2512_01006.isLocalMinOn_configTestLoss_iff`: exact preservation of global
    (`IsMinOn`) and local (`IsLocalMinOn`) optima across positive coupling strengths.
  - `Papers.arxiv_2512_01006.isTrainedReservoirSol_zero`,
    `Papers.arxiv_2512_01006.achievableTestLosses`,
    `Papers.arxiv_2512_01006.optimalTestLoss`,
    `Papers.arxiv_2512_01006.achievableTestLosses_eq`,
    `Papers.arxiv_2512_01006.achievableTestLosses_nonempty`,
    `Papers.arxiv_2512_01006.achievableTestLosses_bddBelow`,
    `Papers.arxiv_2512_01006.optimalTestLoss_nonneg`,
    `Papers.arxiv_2512_01006.optimalTestLoss_eq`: invariance, nonemptiness, nonnegativity, and
    equality of the infimal achievable test loss.

## Source correspondence

- Low-rank trained reservoir `\label{r2}` and mean-squared test loss `\label{test_loss}`
  (`openwork.tex`, lines 93–99): `Papers.arxiv_2512_01006.perturbedWeights_rescaled`,
  `Papers.arxiv_2512_01006.decodedOutput_rescaled_state`,
  `Papers.arxiv_2512_01006.testLoss_rescaled`.
- Theorem 1 (`openwork.tex`, lines 104–107) and proof via encoder/decoder rescaling `\label{tform}`
  (`openwork.tex`, lines 146–158): `Papers.arxiv_2512_01006.rescaledDecoder`,
  `Papers.arxiv_2512_01006.rescaledEncoder`, `Papers.arxiv_2512_01006.rescaledTrajectory`,
  `Papers.arxiv_2512_01006.encoderDecoderScaleEquiv`,
  `Papers.arxiv_2512_01006.smul_trainedReservoirVecField_eq`,
  `Papers.arxiv_2512_01006.isTrainedReservoirSolOn_rescaled_iff`,
  `Papers.arxiv_2512_01006.isTrainedReservoirSol_rescaled_iff`,
  `Papers.arxiv_2512_01006.theorem1_exists_rescaled_encoder_decoder`,
  `Papers.arxiv_2512_01006.theorem1_exists_rescaled_of_continuousOn`.
- Key point 3 following Theorem 1 on preservation of local and global optima and coupling
  independence of optimal accuracy (`openwork.tex`, line 109):
  `Papers.arxiv_2512_01006.TrainedConfig`, `Papers.arxiv_2512_01006.validTrainedConfigs`,
  `Papers.arxiv_2512_01006.trainedConfigScaleEquiv`,
  `Papers.arxiv_2512_01006.configTestLoss`,
  `Papers.arxiv_2512_01006.isMinOn_configTestLoss_iff`,
  `Papers.arxiv_2512_01006.isLocalMinOn_configTestLoss_iff`,
  `Papers.arxiv_2512_01006.achievableTestLosses`,
  `Papers.arxiv_2512_01006.optimalTestLoss`,
  `Papers.arxiv_2512_01006.achievableTestLosses_eq`,
  `Papers.arxiv_2512_01006.optimalTestLoss_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Real Set
open scoped Matrix Topology

namespace Papers.arxiv_2512_01006

/-! ## Encoder, Decoder, and Trajectory Rescaling Maps -/

/-- Rescaled linear decoder $\hat{\bm{\phi}} = (\bar{g}/g^*)^{k/(k-1)}\bm{\phi}$ mapping a decoder
at coupling strength $g^*$ to coupling strength $\bar{g}$. -/
noncomputable def rescaledDecoder (k gStar gBar : ℝ) {N m : ℕ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  (gBar / gStar) ^ (k / (k - 1)) • ϕ

/-- Defining formula for `Papers.arxiv_2512_01006.rescaledDecoder`. -/
theorem rescaledDecoder_def (k gStar gBar : ℝ) {N m : ℕ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) :
    rescaledDecoder k gStar gBar ϕ = (gBar / gStar) ^ (k / (k - 1)) • ϕ :=
  rfl

@[simp, grind =]
theorem rescaledDecoder_apply (k gStar gBar : ℝ) {N m : ℕ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) (i : Fin N) (l : Fin m) :
    rescaledDecoder k gStar gBar ϕ i l = (gBar / gStar) ^ (k / (k - 1)) * ϕ i l :=
  rfl

/-- Rescaled linear encoder $\hat{\bm{\eta}} = (g^*/\bar{g})^{1/(k-1)}\bm{\eta}$ mapping an encoder
at coupling strength $g^*$ to coupling strength $\bar{g}$. -/
noncomputable def rescaledEncoder (k gStar gBar : ℝ) {N m : ℕ}
    (η : Matrix (Fin N) (Fin m) ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  (gStar / gBar) ^ (1 / (k - 1)) • η

/-- Defining formula for `Papers.arxiv_2512_01006.rescaledEncoder`. -/
theorem rescaledEncoder_def (k gStar gBar : ℝ) {N m : ℕ}
    (η : Matrix (Fin N) (Fin m) ℝ) :
    rescaledEncoder k gStar gBar η = (gStar / gBar) ^ (1 / (k - 1)) • η :=
  rfl

@[simp, grind =]
theorem rescaledEncoder_apply (k gStar gBar : ℝ) {N m : ℕ}
    (η : Matrix (Fin N) (Fin m) ℝ) (i : Fin N) (l : Fin m) :
    rescaledEncoder k gStar gBar η i l = (gStar / gBar) ^ (1 / (k - 1)) * η i l :=
  rfl

/-- Rescaled neural current trajectory $\bm{y}(t) = (g^*/\bar{g})^{1/(k-1)}\bm{z}(t)$ mapping a
trajectory at coupling strength $g^*$ to coupling strength $\bar{g}$. -/
noncomputable def rescaledTrajectory (k gStar gBar : ℝ) {N : ℕ}
    (z : ℝ → Fin N → ℝ) : ℝ → Fin N → ℝ :=
  fun t ↦ (gStar / gBar) ^ (1 / (k - 1)) • z t

/-- Defining formula for `Papers.arxiv_2512_01006.rescaledTrajectory`. -/
theorem rescaledTrajectory_def (k gStar gBar : ℝ) {N : ℕ}
    (z : ℝ → Fin N → ℝ) :
    rescaledTrajectory k gStar gBar z = fun t ↦ (gStar / gBar) ^ (1 / (k - 1)) • z t :=
  rfl

@[simp, grind =]
theorem rescaledTrajectory_apply (k gStar gBar : ℝ) {N : ℕ}
    (z : ℝ → Fin N → ℝ) (t : ℝ) :
    rescaledTrajectory k gStar gBar z t = (gStar / gBar) ^ (1 / (k - 1)) • z t :=
  rfl

/-- At equal positive coupling strength $\bar{g} = g^* > 0$,
`Papers.arxiv_2512_01006.rescaledDecoder` is the identity map for every exponent
$k \in \mathbb{R}$. -/
theorem rescaledDecoder_self (k : ℝ) {gStar : ℝ} (hgStar : 0 < gStar) {N m : ℕ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) :
    rescaledDecoder k gStar gStar ϕ = ϕ := by
  rw [rescaledDecoder_def, div_self hgStar.ne', one_rpow, one_smul]

/-- At equal positive coupling strength $\bar{g} = g^* > 0$,
`Papers.arxiv_2512_01006.rescaledEncoder` is the identity map for every exponent
$k \in \mathbb{R}$. -/
theorem rescaledEncoder_self (k : ℝ) {gStar : ℝ} (hgStar : 0 < gStar) {N m : ℕ}
    (η : Matrix (Fin N) (Fin m) ℝ) :
    rescaledEncoder k gStar gStar η = η := by
  rw [rescaledEncoder_def, div_self hgStar.ne', one_rpow, one_smul]

/-- At equal positive coupling strength $\bar{g} = g^* > 0$,
`Papers.arxiv_2512_01006.rescaledTrajectory` is the identity map for every exponent
$k \in \mathbb{R}$. -/
theorem rescaledTrajectory_self (k : ℝ) {gStar : ℝ} (hgStar : 0 < gStar) {N : ℕ}
    (z : ℝ → Fin N → ℝ) :
    rescaledTrajectory k gStar gStar z = z := by
  ext t j
  simp [div_self hgStar.ne']

/-- Transitive composition law for `Papers.arxiv_2512_01006.rescaledDecoder` across positive
coupling strengths $g_1, g_2, g_3 > 0$ and arbitrary exponent $k \in \mathbb{R}$. -/
theorem rescaledDecoder_trans (k : ℝ) {g₁ g₂ g₃ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hg₃ : 0 < g₃) {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ) :
    rescaledDecoder k g₂ g₃ (rescaledDecoder k g₁ g₂ ϕ) = rescaledDecoder k g₁ g₃ ϕ := by
  rw [rescaledDecoder_def, rescaledDecoder_def, rescaledDecoder_def, smul_smul,
    ← mul_rpow (div_nonneg hg₃.le hg₂.le) (div_nonneg hg₂.le hg₁.le),
    div_mul_div_cancel₀ hg₂.ne']

/-- Transitive composition law for `Papers.arxiv_2512_01006.rescaledEncoder` across positive
coupling strengths $g_1, g_2, g_3 > 0$ and arbitrary exponent $k \in \mathbb{R}$. -/
theorem rescaledEncoder_trans (k : ℝ) {g₁ g₂ g₃ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hg₃ : 0 < g₃) {N m : ℕ} (η : Matrix (Fin N) (Fin m) ℝ) :
    rescaledEncoder k g₂ g₃ (rescaledEncoder k g₁ g₂ η) = rescaledEncoder k g₁ g₃ η := by
  rw [rescaledEncoder_def, rescaledEncoder_def, rescaledEncoder_def, smul_smul,
    ← mul_rpow (div_nonneg hg₂.le hg₃.le) (div_nonneg hg₁.le hg₂.le),
    mul_comm (g₂ / g₃) (g₁ / g₂), div_mul_div_cancel₀ hg₂.ne']

/-- Transitive composition law for `Papers.arxiv_2512_01006.rescaledTrajectory` across positive
coupling strengths $g_1, g_2, g_3 > 0$ and arbitrary exponent $k \in \mathbb{R}$. -/
theorem rescaledTrajectory_trans (k : ℝ) {g₁ g₂ g₃ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hg₃ : 0 < g₃) {N : ℕ} (z : ℝ → Fin N → ℝ) :
    rescaledTrajectory k g₂ g₃ (rescaledTrajectory k g₁ g₂ z) = rescaledTrajectory k g₁ g₃ z := by
  ext t j
  simp only [rescaledTrajectory_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← mul_rpow (div_nonneg hg₂.le hg₃.le) (div_nonneg hg₁.le hg₂.le),
    mul_comm (g₂ / g₃) (g₁ / g₂), div_mul_div_cancel₀ hg₂.ne']

/-- Continuous $\mathbb{R}$-linear equivalence on encoder-decoder matrix pairs $(\bm{\eta},
\bm{\phi})$ induced by rescaling between positive coupling strengths $g^* > 0$ and $\bar{g} > 0$. -/
noncomputable def encoderDecoderScaleEquiv (k gStar gBar : ℝ) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) (N m : ℕ) :
    (Matrix (Fin N) (Fin m) ℝ × Matrix (Fin N) (Fin m) ℝ) ≃L[ℝ]
      (Matrix (Fin N) (Fin m) ℝ × Matrix (Fin N) (Fin m) ℝ) where
  toFun p := (rescaledEncoder k gStar gBar p.1, rescaledDecoder k gStar gBar p.2)
  map_add' p q := by
    ext <;> simp [mul_add]
  map_smul' c p := by
    ext <;> simp [mul_left_comm]
  invFun p := (rescaledEncoder k gBar gStar p.1, rescaledDecoder k gBar gStar p.2)
  left_inv p := by
    ext1
    · exact (rescaledEncoder_trans k hgStar hgBar hgStar p.1).trans
        (rescaledEncoder_self k hgStar p.1)
    · exact (rescaledDecoder_trans k hgStar hgBar hgStar p.2).trans
        (rescaledDecoder_self k hgStar p.2)
  right_inv p := by
    ext1
    · exact (rescaledEncoder_trans k hgBar hgStar hgBar p.1).trans
        (rescaledEncoder_self k hgBar p.1)
    · exact (rescaledDecoder_trans k hgBar hgStar hgBar p.2).trans
        (rescaledDecoder_self k hgBar p.2)
  continuous_toFun :=
    (continuous_fst.const_smul ((gStar / gBar) ^ (1 / (k - 1)))).prodMk
      (continuous_snd.const_smul ((gBar / gStar) ^ (k / (k - 1))))
  continuous_invFun :=
    (continuous_fst.const_smul ((gBar / gStar) ^ (1 / (k - 1)))).prodMk
      (continuous_snd.const_smul ((gStar / gBar) ^ (k / (k - 1))))

@[simp, grind =]
theorem encoderDecoderScaleEquiv_apply (k gStar gBar : ℝ) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) (N m : ℕ)
    (p : Matrix (Fin N) (Fin m) ℝ × Matrix (Fin N) (Fin m) ℝ) :
    encoderDecoderScaleEquiv k gStar gBar hgStar hgBar N m p =
      (rescaledEncoder k gStar gBar p.1, rescaledDecoder k gStar gBar p.2) :=
  rfl

@[simp, grind =]
theorem encoderDecoderScaleEquiv_symm_apply (k gStar gBar : ℝ) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) (N m : ℕ)
    (p : Matrix (Fin N) (Fin m) ℝ × Matrix (Fin N) (Fin m) ℝ) :
    (encoderDecoderScaleEquiv k gStar gBar hgStar hgBar N m).symm p =
      (rescaledEncoder k gBar gStar p.1, rescaledDecoder k gBar gStar p.2) :=
  rfl

/-! ## Algebraic and Trajectory Conjugacy of Trained Reservoirs -/

/-- For non-ReLU exponent $k \ne 1$ and positive coupling strengths $g^*, \bar{g} > 0$, the
rescaled low-rank feedback outer product satisfies
$\hat{\bm{\eta}}\hat{\bm{\phi}}^T = (\bar{g}/g^*)\bm{\eta}\bm{\phi}^T$. -/
theorem rescaledEncoder_mul_transpose_rescaledDecoder {k gStar gBar : ℝ} (hk : k ≠ 1)
    (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ}
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) :
    rescaledEncoder k gStar gBar η * (rescaledDecoder k gStar gBar ϕ).transpose =
      (gBar / gStar) • (η * ϕ.transpose) := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hratio : 0 < gBar / gStar := div_pos hgBar hgStar
  have hscalar :
      (gStar / gBar) ^ (1 / (k - 1)) * (gBar / gStar) ^ (k / (k - 1)) = gBar / gStar := by
    have hinv : (gStar / gBar) ^ (1 / (k - 1)) = (gBar / gStar) ^ (-(1 / (k - 1))) := by
      rw [rpow_neg hratio.le, ← inv_rpow hratio.le, inv_div]
    have hexp : -(1 / (k - 1)) + k / (k - 1) = 1 := by
      field_simp [hk1]
      ring
    rw [hinv, ← rpow_add hratio, hexp, rpow_one]
  rw [rescaledEncoder_def, rescaledDecoder_def, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hscalar]

/-- For non-ReLU exponent $k \ne 1$ and positive coupling strengths $g^*, \bar{g} > 0$, the
low-rank perturbed weight matrix rescales homogeneously:
$\bar{g}\bm{\omega} + \hat{\bm{\eta}}\hat{\bm{\phi}}^T =
(\bar{g}/g^*)(g^*\bm{\omega} + \bm{\eta}\bm{\phi}^T)$. -/
theorem perturbedWeights_rescaled {k gStar gBar : ℝ} (hk : k ≠ 1) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) :
    perturbedWeights gBar ω (rescaledEncoder k gStar gBar η) (rescaledDecoder k gStar gBar ϕ) =
      (gBar / gStar) • perturbedWeights gStar ω η ϕ := by
  rw [perturbedWeights_def, perturbedWeights_def,
    rescaledEncoder_mul_transpose_rescaledDecoder hk hgStar hgBar, smul_add, smul_smul,
    div_mul_cancel₀ _ hgStar.ne']

/-- Pointwise invariance of the linearly decoded readout under simultaneous decoder and state
rescaling for positive coupling strengths $g^*, \bar{g} > 0$ and arbitrary exponent
$k \in \mathbb{R}$. -/
theorem decodedOutput_rescaled_state {k gStar gBar : ℝ} (hgStar : 0 < gStar) (hgBar : 0 < gBar)
    {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ) (z : Fin N → ℝ) :
    decodedOutput k (rescaledDecoder k gStar gBar ϕ) ((gStar / gBar) ^ (1 / (k - 1)) • z) =
      decodedOutput k ϕ z := by
  have hc : 0 < (gStar / gBar) ^ (1 / (k - 1)) := rpow_pos_of_pos (div_pos hgStar hgBar) _
  have hscalar :
      (gBar / gStar) ^ (k / (k - 1)) * ((gStar / gBar) ^ (1 / (k - 1))) ^ k = 1 := by
    rw [← rpow_mul (div_nonneg hgStar.le hgBar.le), one_div_mul_eq_div,
      ← mul_rpow (div_nonneg hgBar.le hgStar.le) (div_nonneg hgStar.le hgBar.le),
      div_mul_div_cancel₀ hgStar.ne', div_self hgBar.ne', one_rpow]
  rw [decodedOutput_def, decodedOutput_def, rescaledDecoder_def, Matrix.transpose_smul,
    firingRateVec_smul_of_pos hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hscalar,
    one_smul]

/-- Time-pointwise invariance of the linearly decoded readout along
`Papers.arxiv_2512_01006.rescaledTrajectory` for positive coupling strengths $g^*, \bar{g} > 0$
and arbitrary exponent $k \in \mathbb{R}$. -/
theorem decodedOutput_rescaledTrajectory {k gStar gBar : ℝ} (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ)
    (z : ℝ → Fin N → ℝ) (t : ℝ) :
    decodedOutput k (rescaledDecoder k gStar gBar ϕ) (rescaledTrajectory k gStar gBar z t) =
      decodedOutput k ϕ (z t) :=
  decodedOutput_rescaled_state hgStar hgBar ϕ (z t)

/-- Exact equivariance of `Papers.arxiv_2512_01006.trainedReservoirVecField` under encoder,
decoder, and state rescaling for non-ReLU exponent $k \ne 1$ and positive coupling strengths
$g^*, \bar{g} > 0$. -/
theorem smul_trainedReservoirVecField_eq {k gStar gBar : ℝ} (hk : k ≠ 1) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : Fin N → ℝ) :
    (gStar / gBar) ^ (1 / (k - 1)) • trainedReservoirVecField k gStar ω η ϕ z =
      trainedReservoirVecField k gBar ω (rescaledEncoder k gStar gBar η)
        (rescaledDecoder k gStar gBar ϕ) ((gStar / gBar) ^ (1 / (k - 1)) • z) := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hratio : 0 < gStar / gBar := div_pos hgStar hgBar
  have hc : 0 < (gStar / gBar) ^ (1 / (k - 1)) := rpow_pos_of_pos hratio _
  have hscalar :
      gBar / gStar * ((gStar / gBar) ^ (1 / (k - 1))) ^ k =
        (gStar / gBar) ^ (1 / (k - 1)) := by
    have hinv : gBar / gStar = (gStar / gBar) ^ (-1 : ℝ) := by
      rw [rpow_neg_one, inv_div]
    have hexp : -1 + k / (k - 1) = 1 / (k - 1) := by
      field_simp [hk1]
      ring
    rw [← rpow_mul hratio.le, one_div_mul_eq_div, hinv, ← rpow_add hratio, hexp]
  rw [trainedReservoirVecField_def, trainedReservoirVecField_def, reservoirVecField_def,
    reservoirVecField_def, one_smul, one_smul, perturbedWeights_rescaled hk hgStar hgBar,
    firingRateVec_smul_of_pos hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hscalar,
    smul_add, smul_neg]

private theorem isTrainedReservoirSolOn_rescaled {k gStar gBar : ℝ} (hk : k ≠ 1)
    (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {η ϕ : Matrix (Fin N) (Fin m) ℝ} {z : ℝ → Fin N → ℝ} {s : Set ℝ}
    (hz : IsTrainedReservoirSolOn k gStar ω η ϕ z s) :
    IsTrainedReservoirSolOn k gBar ω (rescaledEncoder k gStar gBar η)
      (rescaledDecoder k gStar gBar ϕ) (rescaledTrajectory k gStar gBar z) s := by
  rw [isTrainedReservoirSolOn_iff] at hz ⊢
  intro t ht
  rw [rescaledTrajectory_apply, ← smul_trainedReservoirVecField_eq hk hgStar hgBar ω η ϕ (z t)]
  exact HasDerivWithinAt.const_smul ((gStar / gBar) ^ (1 / (k - 1))) (hz t ht)

/-- Trajectory conjugacy of trained reservoirs on an arbitrary time set `s`: for $k \ne 1$ and
$g^*, \bar{g} > 0$, `z` solves the trained reservoir ODE at coupling $g^*$ on `s` if and only if
`Papers.arxiv_2512_01006.rescaledTrajectory k gStar gBar z` solves the rescaled trained reservoir
ODE at coupling $\bar{g}$ on `s`. -/
theorem isTrainedReservoirSolOn_rescaled_iff {k gStar gBar : ℝ} (hk : k ≠ 1)
    (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsTrainedReservoirSolOn k gStar ω η ϕ z s ↔
      IsTrainedReservoirSolOn k gBar ω (rescaledEncoder k gStar gBar η)
        (rescaledDecoder k gStar gBar ϕ) (rescaledTrajectory k gStar gBar z) s := by
  refine ⟨isTrainedReservoirSolOn_rescaled hk hgStar hgBar, fun hy ↦ ?_⟩
  have h := isTrainedReservoirSolOn_rescaled hk hgBar hgStar hy
  rwa [rescaledEncoder_trans k hgStar hgBar hgStar, rescaledEncoder_self k hgStar,
    rescaledDecoder_trans k hgStar hgBar hgStar, rescaledDecoder_self k hgStar,
    rescaledTrajectory_trans k hgStar hgBar hgStar, rescaledTrajectory_self k hgStar] at h

private theorem isTrainedReservoirSol_rescaled {k gStar gBar : ℝ} (hk : k ≠ 1)
    (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {η ϕ : Matrix (Fin N) (Fin m) ℝ} {z : ℝ → Fin N → ℝ}
    (hz : IsTrainedReservoirSol k gStar ω η ϕ z) :
    IsTrainedReservoirSol k gBar ω (rescaledEncoder k gStar gBar η)
      (rescaledDecoder k gStar gBar ϕ) (rescaledTrajectory k gStar gBar z) := by
  rw [isTrainedReservoirSol_iff] at hz ⊢
  intro t
  rw [rescaledTrajectory_apply, ← smul_trainedReservoirVecField_eq hk hgStar hgBar ω η ϕ (z t)]
  exact HasDerivAt.const_smul ((gStar / gBar) ^ (1 / (k - 1))) (hz t)

/-- Global trajectory conjugacy of trained reservoirs on $\mathbb{R}$: for $k \ne 1$ and
$g^*, \bar{g} > 0$, `z` globally solves the trained reservoir ODE at coupling $g^*$ if and only if
`Papers.arxiv_2512_01006.rescaledTrajectory k gStar gBar z` globally solves the rescaled trained
reservoir ODE at coupling $\bar{g}$. -/
theorem isTrainedReservoirSol_rescaled_iff {k gStar gBar : ℝ} (hk : k ≠ 1)
    (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ) :
    IsTrainedReservoirSol k gStar ω η ϕ z ↔
      IsTrainedReservoirSol k gBar ω (rescaledEncoder k gStar gBar η)
        (rescaledDecoder k gStar gBar ϕ) (rescaledTrajectory k gStar gBar z) := by
  refine ⟨isTrainedReservoirSol_rescaled hk hgStar hgBar, fun hy ↦ ?_⟩
  have h := isTrainedReservoirSol_rescaled hk hgBar hgStar hy
  rwa [rescaledEncoder_trans k hgStar hgBar hgStar, rescaledEncoder_self k hgStar,
    rescaledDecoder_trans k hgStar hgBar hgStar, rescaledDecoder_self k hgStar,
    rescaledTrajectory_trans k hgStar hgBar hgStar, rescaledTrajectory_self k hgStar] at h

/-- Exact invariance of `Papers.arxiv_2512_01006.testLoss` under simultaneous decoder and
trajectory rescaling for positive coupling strengths $g^*, \bar{g} > 0$ and arbitrary exponent
$k \in \mathbb{R}$ and horizon $T \in \mathbb{R}$. -/
theorem testLoss_rescaled {k T gStar gBar : ℝ} (hgStar : 0 < gStar) (hgBar : 0 < gBar)
    {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ) (x : ℝ → Fin m → ℝ) :
    testLoss k T (rescaledDecoder k gStar gBar ϕ) (rescaledTrajectory k gStar gBar z) x =
      testLoss k T ϕ z x := by
  rw [testLoss_def, testLoss_def]
  simp_rw [decodedOutput_rescaledTrajectory hgStar hgBar]

/-! ## Coupling-Strength Independence of Trained Reservoir Accuracy -/

/-- Theorem 1 (`openwork.tex`, lines 104–107): if a non-ReLU ($k \ne 1$) threshold power-law
reservoir is trained on supervisor `x` with encoder/decoder pair $(\bm{\eta}, \bm{\phi})$ at
coupling strength $g^* > 0$ along trajectory `z` on `[0, T]`, then for every $\bar{g} > 0$ there
exist an encoder/decoder pair $(\hat{\bm{\eta}}, \hat{\bm{\phi}})$ and trajectory `y` solving the
trained reservoir ODE at coupling $\bar{g}$ on `[0, T]` with identical pointwise decoded output
and identical test loss $L(\hat{\bm{\phi}}, \hat{\bm{\eta}}, \bar{g}, \bm{\omega}) =
L(\bm{\phi}, \bm{\eta}, g^*, \bm{\omega})$. -/
theorem theorem1_exists_rescaled_pair {k T gStar gBar : ℝ}
    (hk : k ≠ 1) (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (η ϕ : Matrix (Fin N) (Fin m) ℝ)
    {z : ℝ → Fin N → ℝ} (x : ℝ → Fin m → ℝ)
    (hz : IsTrainedReservoirSolOn k gStar ω η ϕ z (Set.Icc 0 T)) :
    ∃ (ηHat ϕHat : Matrix (Fin N) (Fin m) ℝ) (y : ℝ → Fin N → ℝ),
      IsTrainedReservoirSolOn k gBar ω ηHat ϕHat y (Set.Icc 0 T) ∧
      y 0 = (gStar / gBar) ^ (1 / (k - 1)) • z 0 ∧
      (∀ t, decodedOutput k ϕHat (y t) = decodedOutput k ϕ (z t)) ∧
      testLoss k T ϕHat y x = testLoss k T ϕ z x :=
  ⟨rescaledEncoder k gStar gBar η, rescaledDecoder k gStar gBar ϕ,
    rescaledTrajectory k gStar gBar z,
    (isTrainedReservoirSolOn_rescaled_iff hk hgStar hgBar ω η ϕ z (Icc 0 T)).mp hz,
    rfl, decodedOutput_rescaledTrajectory hgStar hgBar ϕ z,
    testLoss_rescaled hgStar hgBar ϕ z x⟩

/-- If a threshold power-law reservoir with non-ReLU exponent $k \ne 1$ is trained at coupling
strength $g^* > 0$ with encoder/decoder pair $(\bm{\eta}, \bm{\phi})$ and solution trajectory `z`
on `[0, T]` with interval-integrable squared readout errors against supervisor `x`, then for any
coupling strength $\bar{g} > 0$ there exist an encoder/decoder pair
$(\hat{\bm{\eta}}, \hat{\bm{\phi}})$ and a trajectory `y` solving the trained reservoir ODE at
coupling $\bar{g}$ on `[0, T]` with rescaled initial condition, identical decoded output,
interval-integrable squared readout errors, and identical mean-squared test loss. -/
theorem theorem1_exists_rescaled_encoder_decoder {k T gStar gBar : ℝ}
    (hk : k ≠ 1) (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (η ϕ : Matrix (Fin N) (Fin m) ℝ)
    {z : ℝ → Fin N → ℝ} (x : ℝ → Fin m → ℝ)
    (hz : IsTrainedReservoirSolOn k gStar ω η ϕ z (Set.Icc 0 T))
    (hInt : ∀ l : Fin m, IntervalIntegrable
      (fun t ↦ (decodedOutput k ϕ (z t) l - x t l) ^ 2) MeasureTheory.volume 0 T) :
    ∃ (ηHat ϕHat : Matrix (Fin N) (Fin m) ℝ) (y : ℝ → Fin N → ℝ),
      IsTrainedReservoirSolOn k gBar ω ηHat ϕHat y (Set.Icc 0 T) ∧
      y 0 = (gStar / gBar) ^ (1 / (k - 1)) • z 0 ∧
      (∀ t, decodedOutput k ϕHat (y t) = decodedOutput k ϕ (z t)) ∧
      (∀ l : Fin m, IntervalIntegrable
        (fun t ↦ (decodedOutput k ϕHat (y t) l - x t l) ^ 2) MeasureTheory.volume 0 T) ∧
      testLoss k T ϕHat y x = testLoss k T ϕ z x := by
  obtain ⟨ηHat, ϕHat, y, hy, hy0, hdec, hloss⟩ :=
    theorem1_exists_rescaled_pair hk hgStar hgBar ω η ϕ x hz
  refine ⟨ηHat, ϕHat, y, hy, hy0, hdec, fun l ↦ ?_, hloss⟩
  simpa only [hdec] using hInt l

/-- Specialization of `Papers.arxiv_2512_01006.theorem1_exists_rescaled_encoder_decoder` to
positive non-ReLU exponents $k > 0$, $k \ne 1$, horizon $T \ge 0$, and supervisors `x` continuous
on `[0, T]`, discharging interval integrability automatically from continuity of `z` and `x`. -/
theorem theorem1_exists_rescaled_of_continuousOn {k T gStar gBar : ℝ}
    (hk₀ : 0 < k) (hk : k ≠ 1) (hT : 0 ≤ T) (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (η ϕ : Matrix (Fin N) (Fin m) ℝ)
    {z : ℝ → Fin N → ℝ} {x : ℝ → Fin m → ℝ}
    (hz : IsTrainedReservoirSolOn k gStar ω η ϕ z (Set.Icc 0 T))
    (hx : ContinuousOn x (Set.Icc 0 T)) :
    ∃ (ηHat ϕHat : Matrix (Fin N) (Fin m) ℝ) (y : ℝ → Fin N → ℝ),
      IsTrainedReservoirSolOn k gBar ω ηHat ϕHat y (Set.Icc 0 T) ∧
      y 0 = (gStar / gBar) ^ (1 / (k - 1)) • z 0 ∧
      (∀ t, decodedOutput k ϕHat (y t) = decodedOutput k ϕ (z t)) ∧
      (∀ l : Fin m, IntervalIntegrable
        (fun t ↦ (decodedOutput k ϕHat (y t) l - x t l) ^ 2) MeasureTheory.volume 0 T) ∧
      testLoss k T ϕHat y x = testLoss k T ϕ z x :=
  theorem1_exists_rescaled_encoder_decoder hk hgStar hgBar ω η ϕ x hz
    (intervalIntegrable_sq_decodedOutput_sub hk₀ hT ϕ hz.continuousOn hx)

/-! ## Local and Global Optimality Preservation and Infimum Test-Loss Invariance -/

/-- Topological configuration space of continuous trained reservoir triples
$(\bm{\eta}, \bm{\phi}, \bm{z}|_{[0, T]})$ over `[0, T]`. -/
abbrev TrainedConfig (T : ℝ) (N m : ℕ) : Type :=
  Matrix (Fin N) (Fin m) ℝ × Matrix (Fin N) (Fin m) ℝ × C(Set.Icc 0 T, Fin N → ℝ)

/-- Subset of `Papers.arxiv_2512_01006.TrainedConfig T N m` consisting of configurations whose
continuous trajectory component agrees on `[0, T]` with a solution of the trained reservoir ODE at
coupling strength `g`. -/
def validTrainedConfigs (k T g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    Set (TrainedConfig T N m) :=
  {cfg | ∃ z : ℝ → Fin N → ℝ,
    IsTrainedReservoirSolOn k g ω cfg.1 cfg.2.1 z (Set.Icc 0 T) ∧
    ∀ t : Set.Icc 0 T, cfg.2.2 t = z t}

/-- Defining formula for `Papers.arxiv_2512_01006.validTrainedConfigs`. -/
theorem validTrainedConfigs_def (k T g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    validTrainedConfigs k T g (m := m) ω =
      {cfg : TrainedConfig T N m | ∃ z : ℝ → Fin N → ℝ,
        IsTrainedReservoirSolOn k g ω cfg.1 cfg.2.1 z (Set.Icc 0 T) ∧
        ∀ t : Set.Icc 0 T, cfg.2.2 t = z t} :=
  rfl

@[simp, grind =]
theorem mem_validTrainedConfigs_iff {k T g : ℝ} {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {cfg : TrainedConfig T N m} :
    cfg ∈ validTrainedConfigs k T g ω ↔
      ∃ z : ℝ → Fin N → ℝ,
        IsTrainedReservoirSolOn k g ω cfg.1 cfg.2.1 z (Set.Icc 0 T) ∧
        ∀ t : Set.Icc 0 T, cfg.2.2 t = z t :=
  Iff.rfl

private theorem continuousMap_scale_trans (k : ℝ) {T g₁ g₂ g₃ : ℝ} (hg₁ : 0 < g₁)
    (hg₂ : 0 < g₂) (hg₃ : 0 < g₃) {N : ℕ} (f : C(Set.Icc 0 T, Fin N → ℝ)) :
    (g₂ / g₃) ^ (1 / (k - 1)) • ((g₁ / g₂) ^ (1 / (k - 1)) • f) =
      (g₁ / g₃) ^ (1 / (k - 1)) • f := by
  rw [smul_smul, ← mul_rpow (div_nonneg hg₂.le hg₃.le) (div_nonneg hg₁.le hg₂.le),
    mul_comm (g₂ / g₃) (g₁ / g₂), div_mul_div_cancel₀ hg₂.ne']

private theorem continuousMap_scale_self (k : ℝ) {T gStar : ℝ} (hgStar : 0 < gStar) {N : ℕ}
    (f : C(Set.Icc 0 T, Fin N → ℝ)) :
    (gStar / gStar) ^ (1 / (k - 1)) • f = f := by
  rw [div_self hgStar.ne', one_rpow, one_smul]

/-- Continuous $\mathbb{R}$-linear equivalence on `Papers.arxiv_2512_01006.TrainedConfig T N m`
rescaling encoders by $(g^*/\bar{g})^{1/(k-1)}$, decoders by $(\bar{g}/g^*)^{k/(k-1)}$, and
continuous `[0, T]` trajectories by $(g^*/\bar{g})^{1/(k-1)}$ for positive coupling strengths
$g^*, \bar{g} > 0$. -/
noncomputable def trainedConfigScaleEquiv (k T gStar gBar : ℝ) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) (N m : ℕ) :
    TrainedConfig T N m ≃L[ℝ] TrainedConfig T N m where
  toFun cfg :=
    (rescaledEncoder k gStar gBar cfg.1,
      rescaledDecoder k gStar gBar cfg.2.1,
      (gStar / gBar) ^ (1 / (k - 1)) • cfg.2.2)
  map_add' a b := by
    refine Prod.ext ?_ (Prod.ext ?_ (smul_add _ a.2.2 b.2.2))
    · ext; simp [mul_add]
    · ext; simp [mul_add]
  map_smul' c a := by
    refine Prod.ext ?_ (Prod.ext ?_ (smul_comm _ c a.2.2))
    · ext; simp [mul_left_comm]
    · ext; simp [mul_left_comm]
  invFun cfg :=
    (rescaledEncoder k gBar gStar cfg.1,
      rescaledDecoder k gBar gStar cfg.2.1,
      (gBar / gStar) ^ (1 / (k - 1)) • cfg.2.2)
  left_inv cfg := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (rescaledEncoder_trans k hgStar hgBar hgStar cfg.1).trans
        (rescaledEncoder_self k hgStar cfg.1)
    · exact (rescaledDecoder_trans k hgStar hgBar hgStar cfg.2.1).trans
        (rescaledDecoder_self k hgStar cfg.2.1)
    · exact (continuousMap_scale_trans k hgStar hgBar hgStar cfg.2.2).trans
        (continuousMap_scale_self k hgStar cfg.2.2)
  right_inv cfg := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (rescaledEncoder_trans k hgBar hgStar hgBar cfg.1).trans
        (rescaledEncoder_self k hgBar cfg.1)
    · exact (rescaledDecoder_trans k hgBar hgStar hgBar cfg.2.1).trans
        (rescaledDecoder_self k hgBar cfg.2.1)
    · exact (continuousMap_scale_trans k hgBar hgStar hgBar cfg.2.2).trans
        (continuousMap_scale_self k hgBar cfg.2.2)
  continuous_toFun := by
    let smulMap : C(Set.Icc 0 T, Fin N → ℝ) →L[ℝ] C(Set.Icc 0 T, Fin N → ℝ) :=
      ContinuousLinearMap.compLeftContinuous ℝ (Set.Icc 0 T)
        (((gStar / gBar) ^ (1 / (k - 1))) • ContinuousLinearMap.id ℝ (Fin N → ℝ))
    exact (continuous_fst.const_smul ((gStar / gBar) ^ (1 / (k - 1)))).prodMk
      (((continuous_fst.comp continuous_snd).const_smul ((gBar / gStar) ^ (k / (k - 1)))).prodMk
        (smulMap.continuous.comp (continuous_snd.comp continuous_snd)))
  continuous_invFun := by
    let smulMap : C(Set.Icc 0 T, Fin N → ℝ) →L[ℝ] C(Set.Icc 0 T, Fin N → ℝ) :=
      ContinuousLinearMap.compLeftContinuous ℝ (Set.Icc 0 T)
        (((gBar / gStar) ^ (1 / (k - 1))) • ContinuousLinearMap.id ℝ (Fin N → ℝ))
    exact (continuous_fst.const_smul ((gBar / gStar) ^ (1 / (k - 1)))).prodMk
      (((continuous_fst.comp continuous_snd).const_smul ((gStar / gBar) ^ (k / (k - 1)))).prodMk
        (smulMap.continuous.comp (continuous_snd.comp continuous_snd)))

@[simp, grind =]
theorem trainedConfigScaleEquiv_apply (k T gStar gBar : ℝ) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) (N m : ℕ) (cfg : TrainedConfig T N m) :
    trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg =
      (rescaledEncoder k gStar gBar cfg.1,
        rescaledDecoder k gStar gBar cfg.2.1,
        (gStar / gBar) ^ (1 / (k - 1)) • cfg.2.2) :=
  rfl

@[simp, grind =]
theorem trainedConfigScaleEquiv_symm_apply (k T gStar gBar : ℝ) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) (N m : ℕ) (cfg : TrainedConfig T N m) :
    (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m).symm cfg =
      (rescaledEncoder k gBar gStar cfg.1,
        rescaledDecoder k gBar gStar cfg.2.1,
        (gBar / gStar) ^ (1 / (k - 1)) • cfg.2.2) :=
  rfl

private theorem mem_validTrainedConfigs_trainedConfigScaleEquiv {k T gStar gBar : ℝ}
    (hk : k ≠ 1) (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} {cfg : TrainedConfig T N m}
    (hcfg : cfg ∈ validTrainedConfigs k T gStar ω) :
    trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg ∈
      validTrainedConfigs k T gBar ω := by
  rcases hcfg with ⟨z, hz, heq⟩
  refine ⟨rescaledTrajectory k gStar gBar z,
    (isTrainedReservoirSolOn_rescaled_iff hk hgStar hgBar ω cfg.1 cfg.2.1 z (Icc 0 T)).mp hz,
    fun t ↦ ?_⟩
  simp [heq t]

/-- Membership invariance of `Papers.arxiv_2512_01006.validTrainedConfigs` under
`Papers.arxiv_2512_01006.trainedConfigScaleEquiv` for non-ReLU exponent $k \ne 1$ and positive
coupling strengths $g^*, \bar{g} > 0$. -/
theorem mem_validTrainedConfigs_trainedConfigScaleEquiv_iff {k T gStar gBar : ℝ}
    (hk : k ≠ 1) (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (cfg : TrainedConfig T N m) :
    trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg ∈
        validTrainedConfigs k T gBar ω ↔
      cfg ∈ validTrainedConfigs k T gStar ω := by
  refine ⟨fun h ↦ ?_, mem_validTrainedConfigs_trainedConfigScaleEquiv hk hgStar hgBar⟩
  have hsymm := mem_validTrainedConfigs_trainedConfigScaleEquiv hk hgBar hgStar h
  have heq :
      trainedConfigScaleEquiv k T gBar gStar hgBar hgStar N m
          (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg) = cfg :=
    (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m).symm_apply_apply cfg
  rwa [heq] at hsymm

/-- Mean-squared test loss evaluated on a bundled configuration
`cfg : Papers.arxiv_2512_01006.TrainedConfig T N m` against supervisor `x`. -/
noncomputable def configTestLoss (k T : ℝ) {N m : ℕ} (x : ℝ → Fin m → ℝ)
    (cfg : TrainedConfig T N m) : ℝ :=
  testLoss k T cfg.2.1 (Function.extend Subtype.val cfg.2.2 0) x

/-- Defining formula for `Papers.arxiv_2512_01006.configTestLoss`. -/
theorem configTestLoss_def (k T : ℝ) {N m : ℕ} (x : ℝ → Fin m → ℝ)
    (cfg : TrainedConfig T N m) :
    configTestLoss k T x cfg =
      testLoss k T cfg.2.1 (Function.extend Subtype.val cfg.2.2 0) x :=
  rfl

/-- On any nonnegative horizon $T \ge 0$, `Papers.arxiv_2512_01006.configTestLoss` coincides
with `Papers.arxiv_2512_01006.testLoss` for every ambient trajectory `z : ℝ → Fin N → ℝ` whose
restriction to `[0, T]` agrees with `cfg.2.2`. -/
theorem configTestLoss_eq_testLoss {k T : ℝ} (hT : 0 ≤ T) {N m : ℕ}
    (x : ℝ → Fin m → ℝ) (cfg : TrainedConfig T N m) {z : ℝ → Fin N → ℝ}
    (hz : ∀ t : Set.Icc 0 T, cfg.2.2 t = z t) :
    configTestLoss k T x cfg = testLoss k T cfg.2.1 z x := by
  rw [configTestLoss_def, testLoss_def, testLoss_def]
  refine Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  have hext : Function.extend Subtype.val cfg.2.2 0 t = z t := by
    calc Function.extend Subtype.val cfg.2.2 0 (⟨t, ht⟩ : Set.Icc 0 T).1
      _ = cfg.2.2 ⟨t, ht⟩ := Subtype.val_injective.extend_apply cfg.2.2 0 ⟨t, ht⟩
      _ = z t := hz ⟨t, ht⟩
  rw [hext]

/-- Exact invariance of `Papers.arxiv_2512_01006.configTestLoss` under
`Papers.arxiv_2512_01006.trainedConfigScaleEquiv` for positive coupling strengths
$g^*, \bar{g} > 0$ and arbitrary $k, T \in \mathbb{R}$. -/
theorem configTestLoss_trainedConfigScaleEquiv {k T gStar gBar : ℝ} (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N m : ℕ} (x : ℝ → Fin m → ℝ) (cfg : TrainedConfig T N m) :
    configTestLoss k T x (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg) =
      configTestLoss k T x cfg := by
  have hext :
      Function.extend Subtype.val ⇑((gStar / gBar) ^ (1 / (k - 1)) • cfg.2.2) 0 =
        rescaledTrajectory k gStar gBar (Function.extend Subtype.val ⇑cfg.2.2 0) := by
    ext t j
    by_cases ht : ∃ s : Set.Icc 0 T, s.1 = t
    · rcases ht with ⟨s, rfl⟩
      simp
    · simp [Function.extend_apply' _ _ _ ht]
  rw [configTestLoss_def, configTestLoss_def, trainedConfigScaleEquiv_apply, hext,
    testLoss_rescaled hgStar hgBar]

private theorem isMinOn_configTestLoss_pullback {k T gStar gBar : ℝ} (hk : k ≠ 1)
    (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin m → ℝ} {cfg : TrainedConfig T N m}
    (hmin : IsMinOn (configTestLoss k T x) (validTrainedConfigs k T gBar ω)
      (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg)) :
    IsMinOn (configTestLoss k T x) (validTrainedConfigs k T gStar ω) cfg := by
  intro c hc
  have hle :
      configTestLoss k T x (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg) ≤
        configTestLoss k T x (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m c) :=
    hmin ((mem_validTrainedConfigs_trainedConfigScaleEquiv_iff hk hgStar hgBar ω c).mpr hc)
  rwa [configTestLoss_trainedConfigScaleEquiv hgStar hgBar x cfg,
    configTestLoss_trainedConfigScaleEquiv hgStar hgBar x c] at hle

/-- Global optimum equivalence across coupling strengths: for non-ReLU exponent $k \ne 1$ and
positive coupling strengths $g^*, \bar{g} > 0$, a configuration `cfg` globally minimizes
`Papers.arxiv_2512_01006.configTestLoss k T x` over
`Papers.arxiv_2512_01006.validTrainedConfigs k T gStar ω` if and only if its rescaled image
globally minimizes `Papers.arxiv_2512_01006.configTestLoss k T x` over
`Papers.arxiv_2512_01006.validTrainedConfigs k T gBar ω`. -/
theorem isMinOn_configTestLoss_iff {k T gStar gBar : ℝ} (hk : k ≠ 1) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin m → ℝ) (cfg : TrainedConfig T N m) :
    IsMinOn (configTestLoss k T x) (validTrainedConfigs k T gStar ω) cfg ↔
      IsMinOn (configTestLoss k T x) (validTrainedConfigs k T gBar ω)
        (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg) := by
  refine ⟨fun hmin ↦ ?_, isMinOn_configTestLoss_pullback hk hgStar hgBar⟩
  have heq :
      trainedConfigScaleEquiv k T gBar gStar hgBar hgStar N m
          (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg) = cfg :=
    (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m).symm_apply_apply cfg
  exact isMinOn_configTestLoss_pullback hk hgBar hgStar (heq.symm ▸ hmin)

private theorem isLocalMinOn_configTestLoss_pullback {k T gStar gBar : ℝ} (hk : k ≠ 1)
    (hgStar : 0 < gStar) (hgBar : 0 < gBar) {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin m → ℝ} {cfg : TrainedConfig T N m}
    (hloc : IsLocalMinOn (configTestLoss k T x) (validTrainedConfigs k T gBar ω)
      (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg)) :
    IsLocalMinOn (configTestLoss k T x) (validTrainedConfigs k T gStar ω) cfg := by
  let e := trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m
  have hmaps : MapsTo e (validTrainedConfigs k T gStar ω) (validTrainedConfigs k T gBar ω) :=
    fun _ ↦ mem_validTrainedConfigs_trainedConfigScaleEquiv hk hgStar hgBar
  have htend :
      Tendsto e (𝓝[validTrainedConfigs k T gStar ω] cfg)
        (𝓝[validTrainedConfigs k T gBar ω] (e cfg)) :=
    e.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps
  filter_upwards [htend.eventually hloc] with c hc
  simpa only [e, configTestLoss_trainedConfigScaleEquiv hgStar hgBar] using hc

/-- Local optimum equivalence across coupling strengths: for non-ReLU exponent $k \ne 1$ and
positive coupling strengths $g^*, \bar{g} > 0$, a configuration `cfg` is a local minimum of
`Papers.arxiv_2512_01006.configTestLoss k T x` on
`Papers.arxiv_2512_01006.validTrainedConfigs k T gStar ω` if and only if its rescaled image is a
local minimum of `Papers.arxiv_2512_01006.configTestLoss k T x` on
`Papers.arxiv_2512_01006.validTrainedConfigs k T gBar ω`. -/
theorem isLocalMinOn_configTestLoss_iff {k T gStar gBar : ℝ} (hk : k ≠ 1) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin m → ℝ) (cfg : TrainedConfig T N m) :
    IsLocalMinOn (configTestLoss k T x) (validTrainedConfigs k T gStar ω) cfg ↔
      IsLocalMinOn (configTestLoss k T x) (validTrainedConfigs k T gBar ω)
        (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg) := by
  refine ⟨fun hloc ↦ ?_, isLocalMinOn_configTestLoss_pullback hk hgStar hgBar⟩
  have heq :
      trainedConfigScaleEquiv k T gBar gStar hgBar hgStar N m
          (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m cfg) = cfg :=
    (trainedConfigScaleEquiv k T gStar gBar hgStar hgBar N m).symm_apply_apply cfg
  exact isLocalMinOn_configTestLoss_pullback hk hgBar hgStar (heq.symm ▸ hloc)

/-- The constant non-firing equilibrium trajectory $\bm{z}(t) = 0$ globally solves the trained
reservoir ODE on $\mathbb{R}$ for every exponent $k$, coupling strength $g$, recurrent matrix
$\bm{\omega}$, encoder $\bm{\eta}$, and decoder $\bm{\phi}$. -/
theorem isTrainedReservoirSol_zero (k g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) :
    IsTrainedReservoirSol k g ω η ϕ 0 := by
  rw [isTrainedReservoirSol_iff]
  intro t
  rw [Pi.zero_apply, trainedReservoirVecField_def, reservoirVecField_zero]
  exact hasDerivAt_const t (0 : Fin N → ℝ)

/-- Set of all mean-squared test losses achievable over `[0, T]` by valid trained reservoir
trajectories across all encoder/decoder pairs $(\bm{\eta}, \bm{\phi})$ at coupling strength `g`. -/
def achievableTestLosses (k T g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin m → ℝ) : Set ℝ :=
  {L | ∃ (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ),
    IsTrainedReservoirSolOn k g ω η ϕ z (Set.Icc 0 T) ∧ L = testLoss k T ϕ z x}

/-- Defining formula for `Papers.arxiv_2512_01006.achievableTestLosses`. -/
theorem achievableTestLosses_def (k T g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin m → ℝ) :
    achievableTestLosses k T g ω x =
      {L | ∃ (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ),
        IsTrainedReservoirSolOn k g ω η ϕ z (Set.Icc 0 T) ∧ L = testLoss k T ϕ z x} :=
  rfl

@[simp, grind =]
theorem mem_achievableTestLosses_iff {k T g : ℝ} {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin m → ℝ} {L : ℝ} :
    L ∈ achievableTestLosses k T g ω x ↔
      ∃ (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ),
        IsTrainedReservoirSolOn k g ω η ϕ z (Set.Icc 0 T) ∧ L = testLoss k T ϕ z x :=
  Iff.rfl

/-- Infimal test loss $\inf \mathrm{achievableTestLosses}(k, T, g, \bm{\omega}, \bm{x})$ attainable
over all trained reservoir solutions on `[0, T]` at coupling strength `g`. -/
noncomputable def optimalTestLoss (k T g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin m → ℝ) : ℝ :=
  sInf (achievableTestLosses k T g ω x)

/-- Defining formula for `Papers.arxiv_2512_01006.optimalTestLoss`. -/
theorem optimalTestLoss_def (k T g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (x : ℝ → Fin m → ℝ) :
    optimalTestLoss k T g ω x = sInf (achievableTestLosses k T g ω x) :=
  rfl

private theorem achievableTestLosses_subset {k T g₁ g₂ : ℝ} (hk : k ≠ 1) (hg₁ : 0 < g₁)
    (hg₂ : 0 < g₂) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (x : ℝ → Fin m → ℝ) :
    achievableTestLosses k T g₁ ω x ⊆ achievableTestLosses k T g₂ ω x := by
  rintro L ⟨η, ϕ, z, hz, rfl⟩
  exact ⟨rescaledEncoder k g₁ g₂ η, rescaledDecoder k g₁ g₂ ϕ, rescaledTrajectory k g₁ g₂ z,
    (isTrainedReservoirSolOn_rescaled_iff hk hg₁ hg₂ ω η ϕ z (Icc 0 T)).mp hz,
    (testLoss_rescaled hg₁ hg₂ ϕ z x).symm⟩

/-- Exact equality of achievable test-loss sets across positive coupling strengths
$g^*, \bar{g} > 0$ for any non-ReLU exponent $k \ne 1$. -/
theorem achievableTestLosses_eq {k T gStar gBar : ℝ} (hk : k ≠ 1) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (x : ℝ → Fin m → ℝ) :
    achievableTestLosses k T gStar ω x = achievableTestLosses k T gBar ω x :=
  Subset.antisymm (achievableTestLosses_subset hk hgStar hgBar ω x)
    (achievableTestLosses_subset hk hgBar hgStar ω x)

/-- Nonemptiness of `Papers.arxiv_2512_01006.achievableTestLosses` on `[0, T]` for sublinear and
ReLU exponents $0 < k \le 1$ and horizon $T \ge 0$, witnessed via unconditional forward solution
existence. -/
theorem achievableTestLosses_nonempty {k T : ℝ} (hk₀ : 0 < k) (hk₁ : k ≤ 1) (hT : 0 ≤ T)
    (g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (x : ℝ → Fin m → ℝ) :
    (achievableTestLosses k T g ω x).Nonempty := by
  obtain ⟨z, -, hz⟩ := exists_isTrainedReservoirSolOn_Icc hk₀ hk₁ g ω 0 0 0 hT
  exact ⟨testLoss k T 0 z x, 0, 0, z, hz, rfl⟩

/-- Every achievable test loss on `[0, T]` is nonnegative when $k > 0$, $T \ge 0$, and the
supervisor `x` is continuous on `[0, T]`, so `Papers.arxiv_2512_01006.achievableTestLosses` is
bounded below by `0`. -/
theorem achievableTestLosses_bddBelow {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (g : ℝ)
    {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) {x : ℝ → Fin m → ℝ}
    (hx : ContinuousOn x (Set.Icc 0 T)) :
    BddBelow (achievableTestLosses k T g ω x) := by
  refine ⟨0, fun L ⟨η, ϕ, z, hz, hL⟩ ↦ ?_⟩
  rw [hL]
  exact testLoss_nonneg hT ϕ (intervalIntegrable_sq_decodedOutput_sub hk hT ϕ hz.continuousOn hx)

/-- Nonnegativity of the infimal achievable test loss `Papers.arxiv_2512_01006.optimalTestLoss`
for $k > 0$, $T \ge 0$, and any supervisor `x` continuous on `[0, T]`. -/
theorem optimalTestLoss_nonneg {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (g : ℝ)
    {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) {x : ℝ → Fin m → ℝ}
    (hx : ContinuousOn x (Set.Icc 0 T)) :
    0 ≤ optimalTestLoss k T g ω x := by
  rw [optimalTestLoss_def]
  refine le_csInf ⟨testLoss k T 0 0 x, 0, 0, 0,
    (isTrainedReservoirSol_zero k g ω 0 0).isTrainedReservoirSolOn (Icc 0 T), rfl⟩ ?_
  rintro L ⟨η, ϕ, z, hz, rfl⟩
  exact testLoss_nonneg hT ϕ (intervalIntegrable_sq_decodedOutput_sub hk hT ϕ hz.continuousOn hx)

/-- Coupling-strength independence of the infimal achievable test loss: for non-ReLU exponent
$k \ne 1$ and positive coupling strengths $g^*, \bar{g} > 0$, the optimal test loss at $g^*$ equals
the optimal test loss at $\bar{g}$. -/
theorem optimalTestLoss_eq {k T gStar gBar : ℝ} (hk : k ≠ 1) (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (x : ℝ → Fin m → ℝ) :
    optimalTestLoss k T gStar ω x = optimalTestLoss k T gBar ω x := by
  rw [optimalTestLoss_def, optimalTestLoss_def, achievableTestLosses_eq hk hgStar hgBar ω x]

end Papers.arxiv_2512_01006
