module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.HeisenbergHeat.WeightedPicard
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Heisenberg Gradient, Critical Exponents, Beta Kernels, and Power Nonlinearities

Foundational definitions and estimates for the semilinear heat equation with mixed local and
nonlocal power nonlinearities on the $n$-dimensional Heisenberg group (`arXiv:2507.16411`,
Zineb Sabbagh, Ahmad Z. Fino, and Mokhtar Kirane): horizontal Heisenberg gradient, Fujita-type
critical/scaled/dual/lifespan exponents and Kato exponent selection, Euler Beta time-convolution
identities, and signed power / power-Lipschitz nonlinearities on $C_0(X, \mathbb{R})$ and
$L^q(\mu)$.

## Main declarations

* `Papers.arxiv_2507_16411.heisenbergGrad`,
  `Papers.arxiv_2507_16411.heisenbergGrad_comp_mul_left`,
  `Papers.arxiv_2507_16411.heisenbergGrad_comp_dilation`,
  `Papers.arxiv_2507_16411.norm_heisenbergGrad_sq_eq`.
* `Papers.arxiv_2507_16411.HeisenbergMixedHeat.pGamma`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.p1Star`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.p1StarENNReal`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.p2Star`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.p2StarStar`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.p2Tilde`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.p1Tilde`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.pSc1`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.qScaled`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.lifespanExpNonlocal`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.lifespanExpLocal`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.lifespanExpDecay`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.exists_kato_exponent`.
* `Papers.arxiv_2507_16411.HeisenbergMixedHeat.integrableOn_Ioo_sub_rpow_mul_rpow`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.integral_Ioo_sub_rpow_mul_rpow`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.integrableOn_Ioo_memory_rpow`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.integral_Ioo_memory_rpow`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.integrableOn_Ioo_sub_rpow_mul_one_sub_div_pow`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.integral_Ioo_sub_rpow_mul_one_sub_div_pow`.
* `Papers.arxiv_2507_16411.HeisenbergMixedHeat.signedPower`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.strictMono_signedPower`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.monotone_signedPower`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.continuous_signedPower`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.abs_signedPower_sub_le`,
  `Papers.arxiv_2507_16411.HeisenbergMixedHeat.IsPowerLipschitz`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 1 (`\eqref{critexp}`, lines 203–216, Remark 1.1(a), Theorems 1.2–1.5, lines 244–261):
  critical, balanced, scaling, and lifespan exponents.
* Section 2.1 (`\eqref{48}`, line 292) & Section 2.3 (`\eqref{growth1}`, line 373): horizontal
  Heisenberg gradient $\nabla_{\mathbb{H}}$, signed power, and power-growth condition.
* Section 3 (`\eqref{estiA}`–`\eqref{estiD}`, `\eqref{estiJ}`–`\eqref{estiJ+}`, lines 426–503,
  615–618) & Section 4: Kato exponent selection, dual balance equivalences, and Beta kernels.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open _root_.HeisenbergGroupN

/-! ### 1. Horizontal Heisenberg Gradient -/

section HeisenbergGrad
variable {n : ℕ}

/-- The **horizontal Heisenberg gradient** $\nabla_{\mathrm{H}} f(\eta) = (X f(\eta), Y f(\eta))$
in $\mathbb{R}^n \times \mathbb{R}^n$ with Euclidean component norms. -/
noncomputable def heisenbergGrad (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 (fun j ↦ leftFieldX j f η), WithLp.toLp 2 (fun j ↦ leftFieldY j f η))
/-- Definitional unfolding of `heisenbergGrad`. -/
theorem heisenbergGrad_def (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    heisenbergGrad f η =
      (WithLp.toLp 2 (fun j ↦ leftFieldX j f η), WithLp.toLp 2 (fun j ↦ leftFieldY j f η)) := rfl
/-- Evaluation of the first horizontal component of `heisenbergGrad` at index `j`. -/
@[simp, grind =] theorem heisenbergGrad_fst_apply (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) (j : Fin n) : (heisenbergGrad f η).1 j = leftFieldX j f η := rfl
/-- Evaluation of the second horizontal component of `heisenbergGrad` at index `j`. -/
@[simp, grind =] theorem heisenbergGrad_snd_apply (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) (j : Fin n) : (heisenbergGrad f η).2 j = leftFieldY j f η := rfl
/-- Left-translation invariance $\nabla_{\mathrm{H}}(f \circ L_g)(\eta) =
(\nabla_{\mathrm{H}} f)(g \eta)$. -/
theorem heisenbergGrad_comp_mul_left (f : HeisenbergGroupN n → ℝ) (g η : HeisenbergGroupN n) :
    heisenbergGrad (fun ξ ↦ f (g * ξ)) η = heisenbergGrad f (g * η) := by
  ext j <;> simp [leftFieldX_comp_mul_left, leftFieldY_comp_mul_left]
/-- Anisotropic dilation scaling $\nabla_{\mathrm{H}}(f \circ \delta_r)(\eta) =
r \, (\nabla_{\mathrm{H}} f)(\delta_r \eta)$. -/
theorem heisenbergGrad_comp_dilation (r : ℝ) (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    heisenbergGrad (fun ξ ↦ f (dilation r ξ)) η = r • heisenbergGrad f (dilation r η) := by
  ext j <;> simp [leftFieldX_comp_dilation, leftFieldY_comp_dilation]
/-- Squared Euclidean horizontal norm expansion of `heisenbergGrad`. -/
theorem norm_heisenbergGrad_sq_eq (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    ‖(heisenbergGrad f η).1‖ ^ 2 + ‖(heisenbergGrad f η).2‖ ^ 2 =
      ∑ j : Fin n, (leftFieldX j f η ^ 2 + leftFieldY j f η ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

end HeisenbergGrad

/-! ### 2. Critical, Scaled, Dual, and Lifespan Exponents -/

namespace HeisenbergMixedHeat
section Exponents

/-- Memory-modified Fujita threshold $p_\gamma = 1 + 2(2 - \gamma) / (Q - 2 + 2\gamma)$. -/
noncomputable def pGamma (n : ℕ) (γ : ℝ) : ℝ :=
  1 + 2 * (2 - γ) / ((HeisenbergGroupN.homDimNat n : ℝ) - 2 + 2 * γ)
/-- Definitional unfolding of `HeisenbergMixedHeat.pGamma`. -/
theorem pGamma_def (n : ℕ) (γ : ℝ) :
    pGamma n γ = 1 + 2 * (2 - γ) / ((HeisenbergGroupN.homDimNat n : ℝ) - 2 + 2 * γ) := rfl
/-- Critical nonlocal Fujita-type exponent $p_1^* = \max\{1 / \gamma, p_\gamma\}$. -/
noncomputable def p1Star (n : ℕ) (γ : ℝ) : ℝ := max (1 / γ) (pGamma n γ)
/-- Definitional unfolding of `HeisenbergMixedHeat.p1Star`. -/
theorem p1Star_def (n : ℕ) (γ : ℝ) : p1Star n γ = max (1 / γ) (pGamma n γ) := rfl
/-- Extended critical nonlocal exponent $p_1^* \in [0, \infty]$ ($\infty$ at $\gamma = 0$). -/
noncomputable def p1StarENNReal (n : ℕ) (γ : ℝ) : ℝ≥0∞ :=
  if γ = 0 then ⊤ else ENNReal.ofReal (p1Star n γ)
/-- Definitional unfolding of `HeisenbergMixedHeat.p1StarENNReal`. -/
theorem p1StarENNReal_def (n : ℕ) (γ : ℝ) :
    p1StarENNReal n γ = if γ = 0 then ⊤ else ENNReal.ofReal (p1Star n γ) := rfl
/-- Classical local Fujita critical exponent $p_2^* = 1 + 2 / Q$ on $\mathbf{H}_n$. -/
noncomputable def p2Star (n : ℕ) : ℝ := 1 + 2 / (HeisenbergGroupN.homDimNat n : ℝ)
/-- Definitional unfolding of `HeisenbergMixedHeat.p2Star`. -/
theorem p2Star_def (n : ℕ) : p2Star n = 1 + 2 / (HeisenbergGroupN.homDimNat n : ℝ) := rfl
/-- Secondary local exponent threshold $p_2^{**}$ governing global small-data existence. -/
noncomputable def p2StarStar (n : ℕ) (γ : ℝ) : ℝ :=
  max ((γ - γ ^ 2 + 1) / (γ * (2 - γ)))
    (1 + 2 / ((HeisenbergGroupN.homDimNat n : ℝ) - 2 + 2 * γ))
/-- Definitional unfolding of `HeisenbergMixedHeat.p2StarStar`. -/
theorem p2StarStar_def (n : ℕ) (γ : ℝ) :
    p2StarStar n γ = max ((γ - γ ^ 2 + 1) / (γ * (2 - γ)))
      (1 + 2 / ((HeisenbergGroupN.homDimNat n : ℝ) - 2 + 2 * γ)) := rfl
/-- Balanced local exponent $\tilde{p}_2(\gamma, p_1) = (p_1 + 1 - \gamma) / (2 - \gamma)$. -/
noncomputable def p2Tilde (γ p₁ : ℝ) : ℝ := (p₁ + 1 - γ) / (2 - γ)
/-- Definitional unfolding of `HeisenbergMixedHeat.p2Tilde`. -/
theorem p2Tilde_def (γ p₁ : ℝ) : p2Tilde γ p₁ = (p₁ + 1 - γ) / (2 - γ) := rfl
/-- Inverse balanced nonlocal exponent $\tilde{p}_1(\gamma, p_2) = (p_2 - 1)(2 - \gamma) + 1$. -/
noncomputable def p1Tilde (γ p₂ : ℝ) : ℝ := (p₂ - 1) * (2 - γ) + 1
/-- Definitional unfolding of `HeisenbergMixedHeat.p1Tilde`. -/
theorem p1Tilde_def (γ p₂ : ℝ) : p1Tilde γ p₂ = (p₂ - 1) * (2 - γ) + 1 := rfl
/-- Scaling threshold $p_{\mathrm{sc}_1} = 1 + 2(2 - \gamma) / Q$ for nonlocal lifespan bounds. -/
noncomputable def pSc1 (n : ℕ) (γ : ℝ) : ℝ := 1 + 2 * (2 - γ) / (HeisenbergGroupN.homDimNat n : ℝ)
/-- Definitional unfolding of `HeisenbergMixedHeat.pSc1`. -/
theorem pSc1_def (n : ℕ) (γ : ℝ) :
    pSc1 n γ = 1 + 2 * (2 - γ) / (HeisenbergGroupN.homDimNat n : ℝ) := rfl
/-- Scale-invariant Lebesgue integrability exponent $q_{\mathrm{sc}}$. -/
noncomputable def qScaled (n : ℕ) (γ p₁ p₂ : ℝ) : ℝ :=
  if p2Tilde γ p₁ ≤ p₂ then (HeisenbergGroupN.homDimNat n : ℝ) * (p₁ - 1) / (2 * (2 - γ))
  else (HeisenbergGroupN.homDimNat n : ℝ) * (p₂ - 1) / 2
/-- Definitional unfolding of `HeisenbergMixedHeat.qScaled`. -/
theorem qScaled_def (n : ℕ) (γ p₁ p₂ : ℝ) :
    qScaled n γ p₁ p₂ =
      if p2Tilde γ p₁ ≤ p₂ then (HeisenbergGroupN.homDimNat n : ℝ) * (p₁ - 1) / (2 * (2 - γ))
      else (HeisenbergGroupN.homDimNat n : ℝ) * (p₂ - 1) / 2 := rfl
/-- Algebraic lifespan exponent $((2 - \gamma) / (p_1 - 1) - Q / 2)^{-1}$. -/
noncomputable def lifespanExpNonlocal (n : ℕ) (γ p₁ : ℝ) : ℝ :=
  ((2 - γ) / (p₁ - 1) - (HeisenbergGroupN.homDimNat n : ℝ) / 2)⁻¹
/-- Definitional unfolding of `HeisenbergMixedHeat.lifespanExpNonlocal`. -/
theorem lifespanExpNonlocal_def (n : ℕ) (γ p₁ : ℝ) :
    lifespanExpNonlocal n γ p₁ =
      ((2 - γ) / (p₁ - 1) - (HeisenbergGroupN.homDimNat n : ℝ) / 2)⁻¹ := rfl
/-- Algebraic lifespan exponent $(1 / (p_2 - 1) - Q / 2)^{-1}$ in the subcritical local regime. -/
noncomputable def lifespanExpLocal (n : ℕ) (p₂ : ℝ) : ℝ :=
  (1 / (p₂ - 1) - (HeisenbergGroupN.homDimNat n : ℝ) / 2)⁻¹
/-- Definitional unfolding of `HeisenbergMixedHeat.lifespanExpLocal`. -/
theorem lifespanExpLocal_def (n : ℕ) (p₂ : ℝ) :
    lifespanExpLocal n p₂ = (1 / (p₂ - 1) - (HeisenbergGroupN.homDimNat n : ℝ) / 2)⁻¹ := rfl
/-- Spatial-decay lifespan exponent $((2 - \gamma) / (p_1 - 1) - \kappa / 2)^{-1}$. -/
noncomputable def lifespanExpDecay (γ p₁ κ : ℝ) : ℝ := ((2 - γ) / (p₁ - 1) - κ / 2)⁻¹
/-- Definitional unfolding of `HeisenbergMixedHeat.lifespanExpDecay`. -/
theorem lifespanExpDecay_def (γ p₁ κ : ℝ) :
    lifespanExpDecay γ p₁ κ = ((2 - γ) / (p₁ - 1) - κ / 2)⁻¹ := rfl

private lemma homDimNat_pos (n : ℕ) : 0 < (HeisenbergGroupN.homDimNat n : ℝ) := by
  exact_mod_cast Nat.succ_pos _
private lemma homDimNat_sub_two_add_two_mul_pos {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ : 0 ≤ γ) :
    0 < (HeisenbergGroupN.homDimNat n : ℝ) - 2 + 2 * γ := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hQ : (HeisenbergGroupN.homDimNat n : ℝ) = ((2 * n + 2 : ℕ) : ℝ) := rfl
  rw [hQ]; push_cast; linarith

/-- At $\gamma = 0$, the extended nonlocal critical exponent equals $\infty$. -/
@[simp, grind =] theorem p1StarENNReal_zero (n : ℕ) : p1StarENNReal n 0 = ⊤ := by
  simp [p1StarENNReal_def]
/-- For $\gamma > 0$, `p1StarENNReal n γ` coincides with `ENNReal.ofReal (p1Star n γ)`. -/
theorem p1StarENNReal_of_pos (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    p1StarENNReal n γ = ENNReal.ofReal (p1Star n γ) := by simp [p1StarENNReal_def, hγ.ne']
/-- Characterization of $\mathrm{ofReal}(p_1) \le p_1^*(n, \gamma)$ across $\gamma \in [0, 1)$. -/
theorem ofReal_le_p1StarENNReal_iff {n : ℕ} {γ p₁ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ENNReal.ofReal p₁ ≤ p1StarENNReal n γ ↔ γ * p₁ ≤ 1 ∨ p₁ ≤ pGamma n γ := by
  rcases hγ₀.eq_or_lt with rfl | hγ_pos
  · simp
  · rw [p1StarENNReal_of_pos n hγ_pos]
    have hpstar_pos : 0 < p1Star n γ :=
      (zero_lt_one.trans ((one_lt_div hγ_pos).mpr hγ₁)).trans_le (le_max_left _ _)
    rw [ENNReal.ofReal_le_ofReal_iff hpstar_pos.le, p1Star_def, le_max_iff, le_div_iff₀' hγ_pos]
/-- Strict supercritical characterization $p_1^*(n, \gamma) < \mathrm{ofReal}(p_1)$ for
$\gamma \in [0, 1)$. -/
theorem p1StarENNReal_lt_ofReal_iff {n : ℕ} {γ p₁ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    p1StarENNReal n γ < ENNReal.ofReal p₁ ↔ 1 < γ * p₁ ∧ pGamma n γ < p₁ := by
  rw [← not_le, ofReal_le_p1StarENNReal_iff hγ₀ hγ₁, not_or, not_le, not_le]

/-- For $n \ge 1$ and $\gamma \in [0, 1)$, the threshold $p_\gamma$ strictly exceeds $1$. -/
theorem one_lt_pGamma {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    1 < pGamma n γ := by
  rw [pGamma_def, lt_add_iff_pos_right]
  exact div_pos (by linarith) (homDimNat_sub_two_add_two_mul_pos hn hγ₀)
/-- For $n \ge 1$ and $\gamma \in (0, 1)$, the critical nonlocal exponent $p_1^*$ exceeds $1$. -/
theorem one_lt_p1Star {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    1 < p1Star n γ := (one_lt_pGamma hn hγ₀.le hγ₁).trans_le (le_max_right _ _)
/-- The local Fujita exponent $p_2^* = 1 + 2 / Q$ strictly exceeds $1$. -/
theorem one_lt_p2Star (n : ℕ) : 1 < p2Star n := by
  rw [p2Star_def, lt_add_iff_pos_right]; exact div_pos zero_lt_two (homDimNat_pos n)
/-- Strict separation $p_2^* < p_2^{**}$ for $n \ge 1$ and $\gamma \in (0, 1)$. -/
theorem p2Star_lt_p2StarStar {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    p2Star n < p2StarStar n γ := by
  rw [p2Star_def, p2StarStar_def]; refine lt_of_lt_of_le ?_ (le_max_right _ _)
  have hlt : (HeisenbergGroupN.homDimNat n : ℝ) - 2 + 2 * γ <
      (HeisenbergGroupN.homDimNat n : ℝ) := by linarith
  linarith [div_lt_div_of_pos_left zero_lt_two (homDimNat_sub_two_add_two_mul_pos hn hγ₀.le) hlt]
/-- For $n \ge 1$ and $\gamma \in (0, 1)$, the secondary threshold $p_2^{**}$ exceeds $1$. -/
theorem one_lt_p2StarStar {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    1 < p2StarStar n γ := (one_lt_p2Star n).trans (p2Star_lt_p2StarStar hn hγ₀ hγ₁)
/-- For $\gamma < 2$, the nonlocal scaling exponent $p_{\mathrm{sc}_1}$ strictly exceeds $1$. -/
theorem one_lt_pSc1 (n : ℕ) {γ : ℝ} (hγ : γ < 2) : 1 < pSc1 n γ := by
  rw [pSc1_def, lt_add_iff_pos_right]; exact div_pos (by linarith) (homDimNat_pos n)
/-- Strict gap $p_{\mathrm{sc}_1} < p_\gamma$ for $n \ge 1$ and $\gamma \in [0, 1)$. -/
theorem pSc1_lt_pGamma {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    pSc1 n γ < pGamma n γ := by
  rw [pSc1_def, pGamma_def]
  have hlt : (HeisenbergGroupN.homDimNat n : ℝ) - 2 + 2 * γ <
      (HeisenbergGroupN.homDimNat n : ℝ) := by linarith
  linarith [div_lt_div_of_pos_left (by linarith : (0 : ℝ) < 2 * (2 - γ))
    (homDimNat_sub_two_add_two_mul_pos hn hγ₀) hlt]

/-- Left-inverse identity $\tilde{p}_2(\gamma, \tilde{p}_1(\gamma, p_2)) = p_2$ for $\gamma < 2$. -/
theorem p2Tilde_p1Tilde {γ p₂ : ℝ} (hγ : γ < 2) : p2Tilde γ (p1Tilde γ p₂) = p₂ := by
  rw [p2Tilde_def, p1Tilde_def]; field_simp [(by linarith : 2 - γ ≠ 0)]; ring
/-- Right-inverse identity $\tilde{p}_1(\gamma, \tilde{p}_2(\gamma, p_1)) = p_1$ for
$\gamma < 2$. -/
theorem p1Tilde_p2Tilde {γ p₁ : ℝ} (hγ : γ < 2) : p1Tilde γ (p2Tilde γ p₁) = p₁ := by
  rw [p1Tilde_def, p2Tilde_def]; field_simp [(by linarith : 2 - γ ≠ 0)]; ring
/-- Shifted difference formula $\tilde{p}_2(\gamma, p_1) - 1 = (p_1 - 1) / (2 - \gamma)$
for $\gamma < 2$. -/
theorem p2Tilde_sub_one {γ p₁ : ℝ} (hγ : γ < 2) : p2Tilde γ p₁ - 1 = (p₁ - 1) / (2 - γ) := by
  rw [p2Tilde_def]; field_simp [(by linarith : 2 - γ ≠ 0)]; ring
/-- For $\gamma < 2$ and $p_1 > 1$, the balanced local exponent exceeds $1$. -/
theorem one_lt_p2Tilde {γ p₁ : ℝ} (hγ : γ < 2) (hp₁ : 1 < p₁) : 1 < p2Tilde γ p₁ := by
  rw [← sub_pos, p2Tilde_sub_one hγ]; exact div_pos (sub_pos.mpr hp₁) (sub_pos.mpr hγ)
/-- For $\gamma < 2$ and $p_2 > 1$, the balanced nonlocal exponent exceeds $1$. -/
theorem one_lt_p1Tilde {γ p₂ : ℝ} (hγ : γ < 2) (hp₂ : 1 < p₂) : 1 < p1Tilde γ p₂ := by
  rw [p1Tilde_def, lt_add_iff_pos_left]; exact mul_pos (sub_pos.mpr hp₂) (sub_pos.mpr hγ)
/-- For $\gamma < 1$ and $p_1 > 1$, $\tilde{p}_2(\gamma, p_1) < p_1$. -/
theorem p2Tilde_lt_self {γ p₁ : ℝ} (hγ : γ < 1) (hp₁ : 1 < p₁) : p2Tilde γ p₁ < p₁ := by
  rw [p2Tilde_def, div_lt_iff₀ (by linarith : 0 < 2 - γ)]; nlinarith
/-- Order duality $p_2 < \tilde{p}_2(\gamma, p_1) \leftrightarrow \tilde{p}_1(\gamma, p_2) < p_1$
for $\gamma < 2$. -/
theorem lt_p2Tilde_iff_p1Tilde_lt {γ p₁ p₂ : ℝ} (hγ : γ < 2) :
    p₂ < p2Tilde γ p₁ ↔ p1Tilde γ p₂ < p₁ := by
  rw [p2Tilde_def, p1Tilde_def, lt_div_iff₀ (sub_pos.mpr hγ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Dual strict inequality $\tilde{p}_2(\gamma, p_1) < p_2 \leftrightarrow
p_1 < \tilde{p}_1(\gamma, p_2)$ for $\gamma < 2$. -/
theorem p2Tilde_lt_iff_lt_p1Tilde {γ p₁ p₂ : ℝ} (hγ : γ < 2) :
    p2Tilde γ p₁ < p₂ ↔ p₁ < p1Tilde γ p₂ := by
  rw [p2Tilde_def, p1Tilde_def, div_lt_iff₀ (sub_pos.mpr hγ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Non-strict order duality $\tilde{p}_2(\gamma, p_1) \le p_2 \leftrightarrow
p_1 \le \tilde{p}_1(\gamma, p_2)$ for $\gamma < 2$. -/
theorem p2Tilde_le_iff_le_p1Tilde {γ p₁ p₂ : ℝ} (hγ : γ < 2) :
    p2Tilde γ p₁ ≤ p₂ ↔ p₁ ≤ p1Tilde γ p₂ := by
  rw [← not_lt, ← not_lt, lt_p2Tilde_iff_p1Tilde_lt hγ]

/-- Exact balance identity $\tilde{p}_2(\gamma, p_1^*(n, \gamma)) = p_2^{**}(n, \gamma)$ for
$n \ge 1$ and $\gamma \in (0, 2)$. -/
theorem p2Tilde_p1Star_eq_p2StarStar {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ) (hγ₂ : γ < 2) :
    p2Tilde γ (p1Star n γ) = p2StarStar n γ := by
  have h2γ : 0 < 2 - γ := sub_pos.mpr hγ₂
  have hden := homDimNat_sub_two_add_two_mul_pos hn hγ₀.le
  have hmono : Monotone (p2Tilde γ) := fun a b hab ↦ by
    rw [p2Tilde_def, p2Tilde_def]; exact div_le_div_of_nonneg_right (by linarith) h2γ.le
  rw [p1Star_def, hmono.map_max, p2StarStar_def]; congr 1
  · rw [p2Tilde_def]; field_simp [hγ₀.ne', h2γ.ne']; ring
  · rw [p2Tilde_def, pGamma_def]; field_simp [h2γ.ne', hden.ne']; ring
/-- Inverse balance identity $\tilde{p}_1(\gamma, p_2^{**}(n, \gamma)) = p_1^*(n, \gamma)$
for $n \ge 1$ and $\gamma \in (0, 2)$. -/
theorem p1Tilde_p2StarStar_eq_p1Star {n : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ) (hγ₂ : γ < 2) :
    p1Tilde γ (p2StarStar n γ) = p1Star n γ := by
  rw [← p2Tilde_p1Star_eq_p2StarStar hn hγ₀ hγ₂, p1Tilde_p2Tilde hγ₂]
/-- Equivalence $p_1^*(n, \gamma) < p_1 \leftrightarrow
p_2^{**}(n, \gamma) < \tilde{p}_2(\gamma, p_1)$ for $n \ge 1$ and $\gamma \in (0, 1)$. -/
theorem p1Star_lt_iff_p2StarStar_lt_p2Tilde {n : ℕ} {γ p₁ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) : p1Star n γ < p₁ ↔ p2StarStar n γ < p2Tilde γ p₁ := by
  have hγ₂ : γ < 2 := by linarith
  rw [← p1Tilde_p2StarStar_eq_p1Star hn hγ₀ hγ₂, ← lt_p2Tilde_iff_p1Tilde_lt hγ₂]
/-- Equivalence $p_2^{**}(n, \gamma) < p_2 \leftrightarrow
p_1^*(n, \gamma) < \tilde{p}_1(\gamma, p_2)$ for $n \ge 1$ and $\gamma \in (0, 1)$. -/
theorem p2StarStar_lt_iff_p1Star_lt_p1Tilde {n : ℕ} {γ p₂ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) : p2StarStar n γ < p₂ ↔ p1Star n γ < p1Tilde γ p₂ := by
  have hγ₂ : γ < 2 := by linarith
  rw [← p2Tilde_p1Star_eq_p2StarStar hn hγ₀ hγ₂, p2Tilde_lt_iff_lt_p1Tilde hγ₂]

/-- Upper-branch evaluation of `qScaled` when $\tilde{p}_2(\gamma, p_1) \le p_2$. -/
theorem qScaled_of_ge {n : ℕ} {γ p₁ p₂ : ℝ} (h : p2Tilde γ p₁ ≤ p₂) :
    qScaled n γ p₁ p₂ = (HeisenbergGroupN.homDimNat n : ℝ) * (p₁ - 1) / (2 * (2 - γ)) :=
  ite_eq_left h
/-- Strict lower-branch evaluation of `qScaled` when $p_2 < \tilde{p}_2(\gamma, p_1)$. -/
theorem qScaled_of_lt {n : ℕ} {γ p₁ p₂ : ℝ} (h : p₂ < p2Tilde γ p₁) :
    qScaled n γ p₁ p₂ = (HeisenbergGroupN.homDimNat n : ℝ) * (p₂ - 1) / 2 :=
  ite_eq_right (not_le.mpr h)
/-- Lower-branch evaluation of `qScaled` on $p_2 \le \tilde{p}_2(\gamma, p_1)$ for $\gamma < 2$. -/
theorem qScaled_of_le {n : ℕ} {γ p₁ p₂ : ℝ} (hγ : γ < 2) (h : p₂ ≤ p2Tilde γ p₁) :
    qScaled n γ p₁ p₂ = (HeisenbergGroupN.homDimNat n : ℝ) * (p₂ - 1) / 2 := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [qScaled_of_ge le_rfl, p2Tilde_sub_one hγ]; field_simp [(by linarith : 2 - γ ≠ 0)]
  · exact qScaled_of_lt hlt

/-- In the supercritical regime $p_1 > p_1^*$ and $p_2 > p_2^{**}$ ($n \ge 1$, $\gamma \in (0, 1)$),
the scaled Lebesgue exponent satisfies $1 < q_{\mathrm{sc}}$. -/
theorem one_lt_qScaled {n : ℕ} {γ p₁ p₂ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : p1Star n γ < p₁) (hp₂ : p2StarStar n γ < p₂) : 1 < qScaled n γ p₁ p₂ := by
  have hQ : 0 < (HeisenbergGroupN.homDimNat n : ℝ) := homDimNat_pos n
  by_cases hge : p2Tilde γ p₁ ≤ p₂
  · rw [qScaled_of_ge hge]
    have hsc := ((pSc1_lt_pGamma hn hγ₀.le hγ₁).trans_le (le_max_right _ _)).trans hp₁
    rw [pSc1_def] at hsc
    have hmul := (div_lt_iff₀ hQ).mp
      (by linarith : 2 * (2 - γ) / (HeisenbergGroupN.homDimNat n : ℝ) < p₁ - 1)
    exact (one_lt_div (by linarith : 0 < 2 * (2 - γ))).mpr (by linarith)
  · rw [qScaled_of_lt (not_le.mp hge)]
    have hstar := (p2Star_lt_p2StarStar hn hγ₀ hγ₁).trans hp₂
    rw [p2Star_def] at hstar
    have hmul := (div_lt_iff₀ hQ).mp
      (by linarith : 2 / (HeisenbergGroupN.homDimNat n : ℝ) < p₂ - 1)
    exact (one_lt_div zero_lt_two).mpr (by linarith)

/-- Positivity of the nonlocal sub-scaling lifespan exponent for $1 < p_1 < p_{\mathrm{sc}_1}$. -/
theorem lifespanExpNonlocal_pos {n : ℕ} {γ p₁ : ℝ} (hp₁ : 1 < p₁) (hsc : p₁ < pSc1 n γ) :
    0 < lifespanExpNonlocal n γ p₁ := by
  rw [lifespanExpNonlocal_def, inv_pos, sub_pos, div_lt_div_iff₀ zero_lt_two (sub_pos.mpr hp₁)]
  rw [pSc1_def] at hsc
  linarith [(lt_div_iff₀ (homDimNat_pos n)).mp
    (by linarith : p₁ - 1 < 2 * (2 - γ) / (HeisenbergGroupN.homDimNat n : ℝ))]
/-- Positivity of the local subcritical lifespan exponent for $1 < p_2 < p_2^*$. -/
theorem lifespanExpLocal_pos {n : ℕ} {p₂ : ℝ} (hp₂ : 1 < p₂) (hsc : p₂ < p2Star n) :
    0 < lifespanExpLocal n p₂ := by
  rw [lifespanExpLocal_def, inv_pos, sub_pos, div_lt_div_iff₀ zero_lt_two (sub_pos.mpr hp₂)]
  rw [p2Star_def] at hsc
  linarith [(lt_div_iff₀ (homDimNat_pos n)).mp
    (by linarith : p₂ - 1 < 2 / (HeisenbergGroupN.homDimNat n : ℝ))]
/-- Positivity of the spatial-decay lifespan exponent for $p_1 > 1$ and
$\kappa < 2(2 - \gamma) / (p_1 - 1)$. -/
theorem lifespanExpDecay_pos {γ p₁ κ : ℝ} (hp₁ : 1 < p₁) (hκ : κ < 2 * (2 - γ) / (p₁ - 1)) :
    0 < lifespanExpDecay γ p₁ κ := by
  rw [lifespanExpDecay_def, inv_pos, sub_pos, div_lt_div_iff₀ zero_lt_two (sub_pos.mpr hp₁)]
  linarith [(lt_div_iff₀ (sub_pos.mpr hp₁)).mp hκ]

/-- **Kato fixed-point exponent selection** on the balanced line $p_2 = \tilde{p}_2(\gamma, p_1)$
for $n \ge 1$, $\gamma \in (0, 1)$, and $p_1 > p_1^*(n, \gamma)$. -/
theorem exists_kato_exponent {n : ℕ} {γ p₁ : ℝ} (hn : 1 ≤ n) (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) :
    let Q : ℝ := HeisenbergGroupN.homDimNat n
    let p₂ : ℝ := p2Tilde γ p₁
    let qsc : ℝ := qScaled n γ p₁ p₂
    ∃ q : ℝ,
      let β : ℝ := Q / (2 * qsc) - Q / (2 * q)
      let a₁ : ℝ := (Q / 2) * (p₁ / q - 1 / qsc)
      let a₂ : ℝ := (Q / 2) * (p₂ / q - 1 / qsc)
      p₁ ≤ q ∧ p₂ < q ∧ qsc < q ∧ Q * (p₁ - 1) / 2 < q ∧ q < p₂ * qsc ∧ q < p₁ * qsc ∧
        β = (2 - γ) / (p₁ - 1) - Q / (2 * q) ∧ β = 1 / (p₂ - 1) - Q / (2 * q) ∧
        (1 - γ) / (p₁ - 1) < β ∧ 0 < β ∧ p₁ * β < 1 ∧ p₂ * β < 1 ∧
        Q * (p₁ - 1) / (2 * q) + (p₁ - 1) * β + γ = 2 ∧
        Q * (p₂ - 1) / (2 * q) + (p₂ - 1) * β = 1 ∧
        (0 < a₁ ∧ a₁ < 1) ∧ (0 < a₂ ∧ a₂ < 1) ∧
        2 - a₁ - γ - β * p₁ = 0 ∧ 1 - a₂ - β * p₂ = 0 := by
  intro Q p₂ qsc
  have hQ : 0 < Q := homDimNat_pos n
  have hγ₂ : γ < 2 := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  have hp₁_one : 1 < p₁ := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁_one
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁_one
  have hp₂_one : 1 < p₂ := one_lt_p2Tilde hγ₂ hp₁_one
  have hp₂_pos : 0 < p₂ := zero_lt_one.trans hp₂_one
  have hp₂_sub : 0 < p₂ - 1 := sub_pos.mpr hp₂_one
  have hp₂_lt_p₁ : p₂ < p₁ := p2Tilde_lt_self hγ₁ hp₁_one
  let lo : ℝ := max 0 ((2 - γ) / (p₁ - 1) - 1 / p₁)
  let hi : ℝ := min (1 / (p₁ - 1)) (Q / (2 * p₁))
  have hlo_lt_u1 : (2 - γ) / (p₁ - 1) - 1 / p₁ < 1 / (p₁ - 1) := by
    have hγp₁ : 1 < γ * p₁ := (div_lt_iff₀' hγ₀).mp ((le_max_left _ _).trans_lt hp₁)
    have h1 : (1 - γ) / (p₁ - 1) < 1 / p₁ := by rw [div_lt_div_iff₀ hp₁_sub hp₁_pos]; linarith
    linarith [show (2 - γ) / (p₁ - 1) - 1 / (p₁ - 1) = (1 - γ) / (p₁ - 1) by ring]
  have hlo_lt_u2 : (2 - γ) / (p₁ - 1) - 1 / p₁ < Q / (2 * p₁) := by
    have hden := homDimNat_sub_two_add_two_mul_pos hn hγ₀.le
    have h_pG : pGamma n γ < p₁ := (le_max_right _ _).trans_lt hp₁
    rw [pGamma_def] at h_pG
    have hmul := (div_lt_iff₀ hden).mp (by linarith : 2 * (2 - γ) / (Q - 2 + 2 * γ) < p₁ - 1)
    have hrhs : Q / (2 * p₁) + 1 / p₁ = (Q + 2) / (2 * p₁) := by field_simp [hp₁_pos.ne']
    rw [sub_lt_iff_lt_add, hrhs, div_lt_div_iff₀ hp₁_sub (by positivity : 0 < 2 * p₁)]; nlinarith
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by positivity, by positivity⟩, ⟨hlo_lt_u1, hlo_lt_u2⟩⟩
  let x : ℝ := (lo + hi) / 2
  have hx_gt_lo : lo < x := by dsimp [x]; linarith
  have hx_lt_hi : x < hi := by dsimp [x]; linarith
  have hx_pos : 0 < x := (le_max_left _ _).trans_lt hx_gt_lo
  have hx_gt_L1 : (2 - γ) / (p₁ - 1) - 1 / p₁ < x := (le_max_right _ _).trans_lt hx_gt_lo
  have hx_lt_U1 : x < 1 / (p₁ - 1) := hx_lt_hi.trans_le (min_le_left _ _)
  have hx_lt_U2 : x < Q / (2 * p₁) := hx_lt_hi.trans_le (min_le_right _ _)
  let q : ℝ := Q / (2 * x)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hQ_div_2q : Q / (2 * q) = x := by dsimp [q]; field_simp [hQ.ne', hx_pos.ne']
  have hqsc_eq : qsc = Q * (p₁ - 1) / (2 * (2 - γ)) := qScaled_of_ge le_rfl
  have hqsc_pos : 0 < qsc := by rw [hqsc_eq]; positivity
  have hQ_div_2qsc : Q / (2 * qsc) = (2 - γ) / (p₁ - 1) := by
    rw [hqsc_eq]; field_simp [hQ.ne', hp₁_sub.ne', h2γ.ne']
  have hp₂_inv : 1 / (p₂ - 1) = (2 - γ) / (p₁ - 1) := by
    dsimp [p₂]; rw [p2Tilde_sub_one hγ₂]; field_simp [hp₁_sub.ne', h2γ.ne']
  refine ⟨q, ?_⟩; intro β a₁ a₂
  have h_p₁_lt_q : p₁ < q := by
    have h1 := (lt_div_iff₀' (by positivity : 0 < 2 * p₁)).mp hx_lt_U2
    dsimp [q]; rw [lt_div_iff₀ (by positivity : 0 < 2 * x)]; linarith
  have h_Qp₁_lt_q : Q * (p₁ - 1) / 2 < q := by
    have h1 := (lt_div_iff₀' hp₁_sub).mp hx_lt_U1
    dsimp [q]; rw [div_lt_div_iff₀ zero_lt_two (by positivity : 0 < 2 * x)]; nlinarith
  have h_qsc_lt_q : qsc < q := by
    have hlt : qsc < Q * (p₁ - 1) / 2 := by
      rw [hqsc_eq]
      exact div_lt_div_of_pos_left (by positivity) zero_lt_two (by linarith : (2 : ℝ) < 2 * (2 - γ))
    exact hlt.trans h_Qp₁_lt_q
  have hβ1 : β = (2 - γ) / (p₁ - 1) - Q / (2 * q) := by dsimp [β]; rw [hQ_div_2qsc]
  have hβ2 : β = 1 / (p₂ - 1) - Q / (2 * q) := by rw [hβ1, hp₂_inv]
  have hβ_gt : (1 - γ) / (p₁ - 1) < β := by
    rw [hβ1, hQ_div_2q]
    linarith [show (2 - γ) / (p₁ - 1) - 1 / (p₁ - 1) = (1 - γ) / (p₁ - 1) by ring]
  have hβ_pos : 0 < β := (div_pos (by linarith) hp₁_sub).trans hβ_gt
  have hp₁β : p₁ * β < 1 := (lt_div_iff₀' hp₁_pos).mp (by rw [hβ1, hQ_div_2q]; linarith)
  have hp₂β : p₂ * β < 1 := (mul_lt_mul_of_pos_right hp₂_lt_p₁ hβ_pos).trans hp₁β
  have hbal1 : Q * (p₁ - 1) / (2 * q) + (p₁ - 1) * β + γ = 2 := by
    rw [hβ1]; field_simp [hq_pos.ne', hp₁_sub.ne']; ring
  have hbal2 : Q * (p₂ - 1) / (2 * q) + (p₂ - 1) * β = 1 := by
    rw [hβ2]; field_simp [hq_pos.ne', hp₂_sub.ne']; ring
  have hbal_a1 : 2 - a₁ - γ - β * p₁ = 0 := by
    dsimp [a₁, β]
    have h1 : (Q / 2) * (p₁ / q - 1 / qsc) + (Q / (2 * qsc) - Q / (2 * q)) * p₁ =
        (p₁ - 1) * (Q / (2 * qsc)) := by field_simp [hq_pos.ne', hqsc_pos.ne']; ring
    linarith [show (p₁ - 1) * (Q / (2 * qsc)) = 2 - γ by
      rw [hQ_div_2qsc, mul_div_cancel₀ _ hp₁_sub.ne']]
  have hbal_a2 : 1 - a₂ - β * p₂ = 0 := by
    dsimp [a₂, β]
    have h1 : (Q / 2) * (p₂ / q - 1 / qsc) + (Q / (2 * qsc) - Q / (2 * q)) * p₂ =
        (p₂ - 1) * (Q / (2 * qsc)) := by field_simp [hq_pos.ne', hqsc_pos.ne']; ring
    linarith [show (p₂ - 1) * (Q / (2 * qsc)) = 1 by
      rw [hQ_div_2qsc, ← hp₂_inv, mul_div_cancel₀ _ hp₂_sub.ne']]
  have ha2_bounds : 0 < a₂ ∧ a₂ < 1 := ⟨by linarith, by linarith [mul_pos hβ_pos hp₂_pos]⟩
  have h_q_lt_p₂qsc : q < p₂ * qsc := by
    have hdiv := sub_pos.mp ((mul_pos_iff_of_pos_left (half_pos hQ)).mp
      (ha2_bounds.1 : 0 < (Q / 2) * (p₂ / q - 1 / qsc)))
    rw [div_lt_div_iff₀ hqsc_pos hq_pos, one_mul] at hdiv; linarith
  have h_q_lt_p₁qsc : q < p₁ * qsc :=
    h_q_lt_p₂qsc.trans (mul_lt_mul_of_pos_right hp₂_lt_p₁ hqsc_pos)
  have ha1_pos : 0 < a₁ :=
    mul_pos (half_pos hQ) (sub_pos.mpr (by rw [div_lt_div_iff₀ hqsc_pos hq_pos, one_mul]; linarith))
  exact ⟨h_p₁_lt_q.le, hp₂_lt_p₁.trans h_p₁_lt_q, h_qsc_lt_q, h_Qp₁_lt_q,
    h_q_lt_p₂qsc, h_q_lt_p₁qsc, hβ1, hβ2, hβ_gt, hβ_pos, hp₁β, hp₂β,
    hbal1, hbal2, ⟨ha1_pos, by have h1 := (div_lt_iff₀ hp₁_sub).mp hβ_gt; nlinarith⟩,
    ha2_bounds, hbal_a1, hbal_a2⟩

end Exponents

/-! ### 3. Euler Beta Time-Convolution Identities -/

section BetaConvolutions

/-- Integrability of $s \mapsto (t - s)^{-a} s^{-b}$ on $(0, t)$ for $a, b < 1$ and $t > 0$. -/
theorem integrableOn_Ioo_sub_rpow_mul_rpow {a b t : ℝ} (ha : a < 1) (hb : b < 1) (ht : 0 < t) :
    IntegrableOn (fun s ↦ (t - s) ^ (-a) * s ^ (-b)) (Ioo 0 t) := by
  have hint := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := t)
    (by linarith : -1 < -b) (by linarith : -1 < -a)
  refine IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hint)
    (fun s hs ↦ ?_) measurableSet_Ioo
  rw [sub_zero, abs_of_pos hs.1, abs_of_neg (sub_neg.mpr hs.2), neg_sub, mul_comm]

/-- Euler Beta evaluation on $(0, t)$ for $a, b < 1$ and $t > 0$. -/
theorem integral_Ioo_sub_rpow_mul_rpow {a b t : ℝ} (ha : a < 1) (hb : b < 1) (ht : 0 < t) :
    ∫ s in Ioo 0 t, (t - s) ^ (-a) * s ^ (-b) =
      ProbabilityTheory.beta (1 - a) (1 - b) * t ^ (1 - a - b) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun s ↦ (t - s) ^ (-a) * s ^ (-b)) (a := (0 : ℝ)) (b := 1) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hmul
  have hscale : ∫ s in (0 : ℝ)..t, (t - s) ^ (-a) * s ^ (-b) =
      t * ∫ u in (0 : ℝ)..1, (t - t * u) ^ (-a) * (t * u) ^ (-b) := by
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [hscale, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ u in Ioo (0 : ℝ) 1, (t - t * u) ^ (-a) * (t * u) ^ (-b) =
      t ^ (-a - b) * ∫ u in Ioo (0 : ℝ) 1, u ^ ((1 - b) - 1) * (1 - u) ^ ((1 - a) - 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [show t - t * u = t * (1 - u) by ring, Real.mul_rpow ht.le (sub_pos.mpr hu.2).le,
      Real.mul_rpow ht.le hu.1.le, show (-a - b : ℝ) = -a + (-b) by ring, Real.rpow_add ht,
      show (1 - b) - 1 = -b by ring, show (1 - a) - 1 = -a by ring]; ring
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
    ProbabilityTheory.beta_comm (1 - b) (1 - a)]
  have hpow : t * t ^ (-a - b) = t ^ (1 - a - b) := by
    calc t * t ^ (-a - b) = t ^ (1 : ℝ) * t ^ (-a - b) := by rw [Real.rpow_one]
      _ = t ^ (1 - a - b) := by rw [← Real.rpow_add ht]; congr 1; ring
  linear_combination ProbabilityTheory.beta (1 - a) (1 - b) * hpow

/-- Integrability of the iterated memory power integral on $(0, t)$. -/
theorem integrableOn_Ioo_memory_rpow {a γ b t : ℝ} (ha : a < 1) (hγ : γ < 1) (hb : b < 1)
    (hγb : γ + b < 2) (ht : 0 < t) :
    IntegrableOn
      (fun s ↦ (t - s) ^ (-a) * ∫ σ in Ioo 0 s, (s - σ) ^ (-γ) * σ ^ (-b)) (Ioo 0 t) := by
  have hγb' : γ + b - 1 < 1 := by linarith only [hγb]
  refine IntegrableOn.congr_fun ((integrableOn_Ioo_sub_rpow_mul_rpow ha hγb' ht).const_mul
    (ProbabilityTheory.beta (1 - γ) (1 - b))) (fun s hs ↦ ?_) measurableSet_Ioo
  rw [integral_Ioo_sub_rpow_mul_rpow hγ hb hs.1, show -(γ + b - 1) = 1 - γ - b by ring]; ring

/-- Iterated memory Euler Beta identity on $(0, t)$. -/
theorem integral_Ioo_memory_rpow {a γ b t : ℝ} (ha : a < 1) (hγ : γ < 1) (hb : b < 1)
    (hγb : γ + b < 2) (ht : 0 < t) :
    (∫ s in Ioo 0 t, (t - s) ^ (-a) * ∫ σ in Ioo 0 s, (s - σ) ^ (-γ) * σ ^ (-b)) =
      ProbabilityTheory.beta (1 - γ) (1 - b) *
        ProbabilityTheory.beta (1 - a) (2 - γ - b) * t ^ (2 - a - γ - b) := by
  have hγb' : γ + b - 1 < 1 := by linarith only [hγb]
  have hcongr : (∫ s in Ioo 0 t, (t - s) ^ (-a) * ∫ σ in Ioo 0 s, (s - σ) ^ (-γ) * σ ^ (-b)) =
      ProbabilityTheory.beta (1 - γ) (1 - b) *
        ∫ s in Ioo 0 t, (t - s) ^ (-a) * s ^ (-(γ + b - 1)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [integral_Ioo_sub_rpow_mul_rpow hγ hb hs.1, show -(γ + b - 1) = 1 - γ - b by ring]; ring
  rw [hcongr, integral_Ioo_sub_rpow_mul_rpow ha hγb' ht, show 1 - (γ + b - 1) = 2 - γ - b by ring,
    show 1 - a - (γ + b - 1) = 2 - a - γ - b by ring]; ring

/-- Integrability of the upper-tail capacity kernel on $(s, T)$. -/
theorem integrableOn_Ioo_sub_rpow_mul_one_sub_div_pow {γ T s : ℝ} (hγ : γ < 1) (m : ℕ)
    (hT : 0 < T) (hs : s ∈ Icc 0 T) :
    IntegrableOn (fun t ↦ (t - s) ^ (-γ) * (1 - t / T) ^ m) (Ioo s T) := by
  rcases hs.2.eq_or_lt with rfl | hlt
  · simp
  · let L : ℝ := T - s
    have hL : 0 < L := sub_pos.mpr hlt
    have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
      (integrableOn_Ioo_sub_rpow_mul_rpow (by linarith : -(m : ℝ) < 1) hγ hL)
    have hshift : IntervalIntegrable
        (fun t : ℝ ↦ (L - (t - s)) ^ (-(-(m : ℝ))) * (t - s) ^ (-γ)) volume s T := by
      simpa [L] using h0.comp_sub_right s
    refine IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp hshift).const_mul ((T ^ m)⁻¹))
      (fun t _ ↦ ?_) measurableSet_Ioo
    rw [show L - (t - s) = T - t by dsimp [L]; ring, neg_neg, Real.rpow_natCast,
      show 1 - t / T = (T - t) / T by field_simp [hT.ne'], div_pow]; ring

/-- Upper-tail Euler Beta capacity identity on $(s, T)$. -/
theorem integral_Ioo_sub_rpow_mul_one_sub_div_pow {γ T s : ℝ} (hγ : γ < 1) (m : ℕ)
    (hT : 0 < T) (hs : s ∈ Icc 0 T) :
    (∫ t in Ioo s T, (t - s) ^ (-γ) * (1 - t / T) ^ m) =
      ProbabilityTheory.beta (1 - γ) ((m : ℝ) + 1) * T ^ (1 - γ) *
        (1 - s / T) ^ ((m : ℝ) + 1 - γ) := by
  rcases hs.2.eq_or_lt with rfl | hlt
  · simp [div_self hT.ne', Real.zero_rpow (by linarith : (m : ℝ) + 1 - γ ≠ 0)]
  · let L : ℝ := T - s
    have hL : 0 < L := sub_pos.mpr hlt
    have hpull : (∫ t in Ioo s T, (t - s) ^ (-γ) * (1 - t / T) ^ m) =
        (T ^ m)⁻¹ * ∫ t in Ioo s T, (L - (t - s)) ^ (-(-(m : ℝ))) * (t - s) ^ (-γ) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [show L - (t - s) = T - t by dsimp [L]; ring, neg_neg, Real.rpow_natCast,
        show 1 - t / T = (T - t) / T by field_simp [hT.ne'], div_pow]; ring
    have hshift : (∫ t in Ioo s T, (L - (t - s)) ^ (-(-(m : ℝ))) * (t - s) ^ (-γ)) =
        ∫ u in Ioo 0 L, (L - u) ^ (-(-(m : ℝ))) * u ^ (-γ) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ (L - u) ^ (-(-(m : ℝ))) * u ^ (-γ)) s (a := s) (b := T)
      simp only [sub_self] at hcomp
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlt.le, ← intervalIntegral.integral_of_le hL.le]
      simpa [L] using hcomp
    rw [hpull, hshift, integral_Ioo_sub_rpow_mul_rpow (by linarith) hγ hL,
      show 1 - -↑m = (m : ℝ) + 1 by ring, ProbabilityTheory.beta_comm ((m : ℝ) + 1) (1 - γ)]
    have h1sT_pos : 0 < 1 - s / T := by
      rw [show 1 - s / T = L / T by dsimp [L]; field_simp [hT.ne']]; positivity
    rw [show L = T * (1 - s / T) by dsimp [L]; field_simp [hT.ne'],
      Real.mul_rpow hT.le h1sT_pos.le]
    have hT_pow : (T ^ m)⁻¹ * T ^ ((m : ℝ) + 1 - γ) = T ^ (1 - γ) := by
      rw [← Real.rpow_natCast T m, ← Real.rpow_neg hT.le, ← Real.rpow_add hT]; congr 1; ring
    linear_combination
      ProbabilityTheory.beta (1 - γ) ((m : ℝ) + 1) * (1 - s / T) ^ ((m : ℝ) + 1 - γ) * hT_pow

end BetaConvolutions

/-! ### 4. Signed Power Nonlinearity and Power-Growth Condition -/

section PowerNonlinearity

/-- The **signed power nonlinearity** $x \mapsto |x|^{p - 1} x$ on $\mathbb{R}$. -/
noncomputable def signedPower (p x : ℝ) : ℝ := |x| ^ (p - 1) * x
/-- Definitional unfolding of `HeisenbergMixedHeat.signedPower`. -/
theorem signedPower_def (p x : ℝ) : signedPower p x = |x| ^ (p - 1) * x := rfl
/-- `signedPower p` vanishes at $0$. -/
@[simp, grind =] theorem signedPower_zero (p : ℝ) : signedPower p 0 = 0 := by simp [signedPower_def]
/-- Oddness of `signedPower p`. -/
@[simp, grind =] theorem signedPower_neg (p x : ℝ) : signedPower p (-x) = -signedPower p x := by
  simp [signedPower_def]
/-- On $[0, \infty)$ with $p > 0$, `signedPower p x` coincides with $x^p$. -/
theorem signedPower_of_nonneg {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : signedPower p x = x ^ p := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hp.ne']
  · rw [signedPower_def, abs_of_pos hpos, ← Real.rpow_add_one hpos.ne', sub_add_cancel]
/-- Magnitude identity $|\,|x|^{p - 1} x\,| = |x|^p$ for $p > 1$. -/
theorem abs_signedPower {p : ℝ} (hp : 1 < p) (x : ℝ) : |signedPower p x| = |x| ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hp₀.ne']
  · have hpos : 0 < |x| := abs_pos.mpr hx
    rw [signedPower_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _),
      ← Real.rpow_add_one hpos.ne', sub_add_cancel]

/-- For $p > 1$, `signedPower p` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_signedPower {p : ℝ} (hp : 1 < p) : StrictMono (signedPower p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  intro u v huv
  rcases le_or_gt 0 u with hu | hu
  · rw [signedPower_of_nonneg hp₀ hu, signedPower_of_nonneg hp₀ (hu.trans huv.le)]
    exact Real.rpow_lt_rpow hu huv hp₀
  · rcases le_or_gt 0 v with hv | hv
    · have hpos : 0 < -u := neg_pos.mpr hu
      have h1 : 0 < signedPower p (-u) := by
        rw [signedPower_of_nonneg hp₀ hpos.le]; exact Real.rpow_pos_of_pos hpos p
      rw [signedPower_neg] at h1
      linarith [show 0 ≤ signedPower p v by
        rw [signedPower_of_nonneg hp₀ hv]; exact Real.rpow_nonneg hv p]
    · have hvu : 0 ≤ -v := (neg_pos.mpr hv).le
      have huv' : -v < -u := neg_lt_neg huv
      have hlt : signedPower p (-v) < signedPower p (-u) := by
        rw [signedPower_of_nonneg hp₀ hvu, signedPower_of_nonneg hp₀ (hvu.trans huv'.le)]
        exact Real.rpow_lt_rpow hvu huv' hp₀
      rw [signedPower_neg, signedPower_neg] at hlt; linarith
/-- For $p > 1$, `signedPower p` is monotone on $\mathbb{R}$. -/
theorem monotone_signedPower {p : ℝ} (hp : 1 < p) : Monotone (signedPower p) :=
  (strictMono_signedPower hp).monotone
/-- For $p > 1$, `signedPower p` is continuous on $\mathbb{R}$. -/
theorem continuous_signedPower {p : ℝ} (hp : 1 < p) : Continuous (signedPower p) :=
  (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp.le)).mul continuous_id

private lemma abs_signedPower_sub_le_of_opposite {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    |signedPower p (-a) - signedPower p b| ≤ p * |(-a) - b| * (|-a| ^ (p - 1) + |b| ^ (p - 1)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have ha_pow : a ^ p = a ^ (p - 1) * a := by
    rw [← signedPower_of_nonneg hp₀ ha, signedPower_def, abs_of_nonneg ha]
  have hb_pow : b ^ p = b ^ (p - 1) * b := by
    rw [← signedPower_of_nonneg hp₀ hb, signedPower_def, abs_of_nonneg hb]
  rw [signedPower_neg, signedPower_of_nonneg hp₀ ha, signedPower_of_nonneg hp₀ hb,
    show -a ^ p - b ^ p = -(a ^ p + b ^ p) by ring, abs_neg,
    abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)),
    show (-a) - b = -(a + b) by ring, abs_neg, abs_of_nonneg (add_nonneg ha hb),
    abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
  have hcross : a ^ p + b ^ p ≤ (a + b) * (a ^ (p - 1) + b ^ (p - 1)) := by
    rw [ha_pow, hb_pow]
    nlinarith [mul_nonneg ha (Real.rpow_nonneg hb (p - 1)),
      mul_nonneg hb (Real.rpow_nonneg ha (p - 1))]
  calc a ^ p + b ^ p ≤ 1 * ((a + b) * (a ^ (p - 1) + b ^ (p - 1))) := by simpa using hcross
    _ ≤ p * ((a + b) * (a ^ (p - 1) + b ^ (p - 1))) :=
      mul_le_mul_of_nonneg_right hp.le (by positivity)
    _ = p * (a + b) * (a ^ (p - 1) + b ^ (p - 1)) := by ring

/-- Global power-difference Lipschitz inequality for `signedPower p` ($p > 1$). -/
theorem abs_signedPower_sub_le {p : ℝ} (hp : 1 < p) (u v : ℝ) :
    |signedPower p u - signedPower p v| ≤ p * |u - v| * (|u| ^ (p - 1) + |v| ^ (p - 1)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rcases le_or_gt 0 u with hu | hu
  · rcases le_or_gt 0 v with hv | hv
    · rw [signedPower_of_nonneg hp₀ hu, signedPower_of_nonneg hp₀ hv,
        abs_of_nonneg hu, abs_of_nonneg hv]
      exact Real.abs_rpow_sub_rpow_le_of_nonneg hp hu hv
    · simpa [neg_neg, abs_sub_comm, add_comm] using
        abs_signedPower_sub_le_of_opposite hp (neg_pos.mpr hv).le hu
  · rcases le_or_gt 0 v with hv | hv
    · simpa [neg_neg] using abs_signedPower_sub_le_of_opposite hp (neg_pos.mpr hu).le hv
    · have hu' : 0 ≤ -u := (neg_pos.mpr hu).le
      have hv' : 0 ≤ -v := (neg_pos.mpr hv).le
      have h := Real.abs_rpow_sub_rpow_le_of_nonneg hp hv' hu'
      rw [← signedPower_of_nonneg hp₀ hv', ← signedPower_of_nonneg hp₀ hu', signedPower_neg,
        signedPower_neg, show -signedPower p v - -signedPower p u =
          signedPower p u - signedPower p v by ring, show -v - -u = u - v by ring, add_comm] at h
      simpa [abs_of_neg hu, abs_of_neg hv] using h

/-- Superlinear **power-difference Lipschitz condition** with constant $c \ge 0$ and exponent $p$.
-/
def IsPowerLipschitz (c p : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ c ∧ ∀ u v : ℝ, |f u - f v| ≤ c * |u - v| * (|u| ^ (p - 1) + |v| ^ (p - 1))
/-- Definitional unfolding of `HeisenbergMixedHeat.IsPowerLipschitz`. -/
theorem isPowerLipschitz_def (c p : ℝ) (f : ℝ → ℝ) :
    IsPowerLipschitz c p f =
      (0 ≤ c ∧ ∀ u v : ℝ, |f u - f v| ≤ c * |u - v| * (|u| ^ (p - 1) + |v| ^ (p - 1))) := rfl
/-- Equivalence characterization of `IsPowerLipschitz`. -/
@[simp, grind =] theorem isPowerLipschitz_iff {c p : ℝ} {f : ℝ → ℝ} :
    IsPowerLipschitz c p f ↔
      0 ≤ c ∧ ∀ u v : ℝ, |f u - f v| ≤ c * |u - v| * (|u| ^ (p - 1) + |v| ^ (p - 1)) := Iff.rfl
/-- For $p > 1$, the canonical signed power `signedPower p` satisfies `IsPowerLipschitz p p`. -/
theorem isPowerLipschitz_signedPower {p : ℝ} (hp : 1 < p) :
    IsPowerLipschitz p p (signedPower p) :=
  ⟨(zero_lt_one.trans hp).le, abs_signedPower_sub_le hp⟩
/-- The identically zero nonlinearity satisfies `IsPowerLipschitz 0 p`. -/
theorem isPowerLipschitz_zero (p : ℝ) : IsPowerLipschitz 0 p (fun _ ↦ 0) :=
  ⟨le_rfl, fun _ _ ↦ by simp⟩
/-- For $p > 1$, $x \mapsto -|x|^p$ satisfies `IsPowerLipschitz p p`. -/
theorem isPowerLipschitz_neg_abs_rpow {p : ℝ} (hp : 1 < p) :
    IsPowerLipschitz p p (fun x ↦ -|x| ^ p) := by
  refine ⟨(zero_lt_one.trans hp).le, fun u v ↦ ?_⟩
  rw [show -|u| ^ p - -|v| ^ p = -(|u| ^ p - |v| ^ p) by ring, abs_neg]
  exact Real.abs_abs_rpow_sub_abs_rpow_le hp

/-- Negative sharpness witness: for $p > 1$, $x \mapsto x$ fails `IsPowerLipschitz c p`. -/
theorem not_isPowerLipschitz_id {c p : ℝ} (hp : 1 < p) :
    ¬ IsPowerLipschitz c p (fun x ↦ x) := by
  rintro ⟨hc, hlip⟩
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hc1 : 0 < c + 1 := by linarith
  let u : ℝ := ((c + 1)⁻¹) ^ ((p - 1)⁻¹) / 2
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hpow_lt : u ^ (p - 1) < (c + 1)⁻¹ := by
    have h1 := Real.rpow_lt_rpow hu_pos.le (half_lt_self (by positivity)) hp1
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1.ne', Real.rpow_one] at h1
  have h0 := hlip u 0
  rw [sub_zero, abs_of_pos hu_pos, abs_zero, Real.zero_rpow hp1.ne', add_zero] at h0
  have hdiv : 1 ≤ c * u ^ (p - 1) := le_of_mul_le_mul_right (by linarith) hu_pos
  have hlt1 : c * u ^ (p - 1) < 1 := calc
    c * u ^ (p - 1) ≤ (c + 1) * u ^ (p - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu_pos.le _)
    _ < (c + 1) * (c + 1)⁻¹ := mul_lt_mul_of_pos_left hpow_lt hc1
    _ = 1 := mul_inv_cancel₀ hc1.ne'
  linarith

/-- Pointwise homogeneous power bound $|f(u)| \le c \, |u|^p$ for $p > 1$ when $f(0) = 0$. -/
theorem IsPowerLipschitz.abs_apply_le {c p : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf0 : f 0 = 0) (u : ℝ) :
    |f u| ≤ c * |u| ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rcases eq_or_ne u 0 with rfl | hu
  · simp [hf0, Real.zero_rpow hp₀.ne']
  · have hpos : 0 < |u| := abs_pos.mpr hu
    have h := hf.2 u 0
    rw [hf0, sub_zero, sub_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', add_zero,
      mul_assoc, ← Real.rpow_one_add' hpos.le (by linarith : 1 + (p - 1) ≠ 0), add_sub_cancel] at h
    exact h

/-- Every function obeying `IsPowerLipschitz c p` with $p > 1$ is continuous on $\mathbb{R}$. -/
theorem IsPowerLipschitz.continuous {c p : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) : Continuous f := by
  rw [Metric.continuous_iff]; intro u₀ ε hε
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hc1 : 0 < c + 1 := by linarith [hf.1]
  let M : ℝ := 2 * (c + 1) * (|u₀| + 1) ^ (p - 1)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun u hu ↦ ?_⟩
  have hu1 : |u - u₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hu (min_le_left _ _)
  have huε : |u - u₀| < ε / M := by simpa [Real.dist_eq] using lt_of_lt_of_le hu (min_le_right _ _)
  have habs_u : |u| ≤ |u₀| + 1 := by
    have htri := abs_add_le u₀ (u - u₀); rw [add_sub_cancel] at htri; linarith
  have hpow_u := Real.rpow_le_rpow (abs_nonneg u) habs_u hp1
  have hpow_u0 := Real.rpow_le_rpow (abs_nonneg u₀) (by linarith : |u₀| ≤ |u₀| + 1) hp1
  rw [Real.dist_eq]
  calc |f u - f u₀| ≤ c * |u - u₀| * (|u| ^ (p - 1) + |u₀| ^ (p - 1)) := hf.2 u u₀
    _ ≤ (c + 1) * |u - u₀| * (2 * (|u₀| + 1) ^ (p - 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (by linarith)
        (by positivity) (mul_nonneg hc1.le (abs_nonneg _))
    _ = M * |u - u₀| := by dsimp [M]; ring
    _ < M * (ε / M) := mul_lt_mul_of_pos_left huε hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

section ZeroAtInftyComp
variable {X : Type*} [TopologicalSpace X] {c p : ℝ} {f : ℝ → ℝ}

/-- Composition of $f$ ($p > 1$, $f(0) = 0$) with $u \in C_0(X, \mathbb{R})$ as an element of
$C_0(X, \mathbb{R})$. -/
noncomputable def IsPowerLipschitz.compZeroAtInfty (hf : IsPowerLipschitz c p f)
    (hp : 1 < p) (hf0 : f 0 = 0) (u : C₀(X, ℝ)) : C₀(X, ℝ) where
  toFun x := f (u x)
  continuous_toFun := (hf.continuous hp).comp (map_continuous u)
  zero_at_infty' := by
    have h0 := ((hf.continuous hp).tendsto 0).comp (zero_at_infty u); rwa [hf0] at h0
/-- Definitional unfolding of `IsPowerLipschitz.compZeroAtInfty`. -/
theorem IsPowerLipschitz.compZeroAtInfty_def (hf : IsPowerLipschitz c p f) (hp : 1 < p)
    (hf0 : f 0 = 0) (u : C₀(X, ℝ)) : (hf.compZeroAtInfty hp hf0 u : X → ℝ) = fun x ↦ f (u x) := rfl
/-- Pointwise evaluation of `IsPowerLipschitz.compZeroAtInfty`. -/
@[simp, grind =] theorem IsPowerLipschitz.compZeroAtInfty_apply
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf0 : f 0 = 0) (u : C₀(X, ℝ)) (x : X) :
    hf.compZeroAtInfty hp hf0 u x = f (u x) := rfl
/-- `IsPowerLipschitz.compZeroAtInfty` maps $0$ to $0$. -/
@[simp, grind =] theorem IsPowerLipschitz.compZeroAtInfty_zero
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf0 : f 0 = 0) :
    hf.compZeroAtInfty hp hf0 (0 : C₀(X, ℝ)) = 0 := by ext x; simp [hf0]

/-- Supremum norm bound $\|f \circ u\|_{C_0(X)} \le c \, \|u\|_{C_0(X)}^p$. -/
theorem IsPowerLipschitz.norm_compZeroAtInfty_le (hf : IsPowerLipschitz c p f)
    (hp : 1 < p) (hf0 : f 0 = 0) (u : C₀(X, ℝ)) : ‖hf.compZeroAtInfty hp hf0 u‖ ≤ c * ‖u‖ ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg hf.1 (Real.rpow_nonneg (norm_nonneg u) p))).mpr fun x ↦ ?_
  have hux : |u x| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm u.toBCF x
  rw [ZeroAtInftyContinuousMap.toBCF_apply, compZeroAtInfty_apply, Real.norm_eq_abs]
  exact (hf.abs_apply_le hp hf0 (u x)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hux hp₀.le) hf.1)

/-- Supremum norm Lipschitz bound on $C_0(X, \mathbb{R})$. -/
theorem IsPowerLipschitz.norm_compZeroAtInfty_sub_le (hf : IsPowerLipschitz c p f)
    (hp : 1 < p) (hf0 : f 0 = 0) (u v : C₀(X, ℝ)) :
    ‖hf.compZeroAtInfty hp hf0 u - hf.compZeroAtInfty hp hf0 v‖ ≤
      c * ‖u - v‖ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hR_nn := mul_nonneg (mul_nonneg hf.1 (norm_nonneg (u - v)))
    (add_nonneg (Real.rpow_nonneg (norm_nonneg u) (p - 1))
      (Real.rpow_nonneg (norm_nonneg v) (p - 1)))
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le hR_nn).mpr fun x ↦ ?_
  have huvx : |u x - v x| ≤ ‖u - v‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (u - v).toBCF x
  have hux : |u x| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm u.toBCF x
  have hvx : |v x| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm v.toBCF x
  calc ‖(hf.compZeroAtInfty hp hf0 u - hf.compZeroAtInfty hp hf0 v).toBCF x‖ =
        |f (u x) - f (v x)| := by simp [Real.norm_eq_abs]
    _ ≤ c * |u x - v x| * (|u x| ^ (p - 1) + |v x| ^ (p - 1)) := hf.2 (u x) (v x)
    _ ≤ c * ‖u - v‖ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left huvx hf.1)
        (add_le_add (Real.rpow_le_rpow (abs_nonneg _) hux hp1)
          (Real.rpow_le_rpow (abs_nonneg _) hvx hp1))
        (by positivity) (mul_nonneg hf.1 (norm_nonneg _))

end ZeroAtInftyComp

section LpComp
variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {c p q : ℝ} {f : ℝ → ℝ}

/-- Quantitative $L^q \to L^{q/p}$ Nemytskii seminorm bound for $1 < p \le q$ and $f(0) = 0$. -/
theorem IsPowerLipschitz.eLpNorm_comp_le {u : α → ℝ} (hf : IsPowerLipschitz c p f)
    (hp : 1 < p) (hpq : p ≤ q) (hf0 : f 0 = 0) (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun x ↦ f (u x)) (ENNReal.ofReal (q / p)) μ ≤
      ENNReal.ofReal c * eLpNorm u (ENNReal.ofReal q) μ ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq₀ : 0 < q := hp₀.trans_le hpq
  have hfu := (hf.continuous hp).comp_aestronglyMeasurable hu
  have hdom : eLpNorm (fun x ↦ f (u x)) (ENNReal.ofReal (q / p)) μ ≤
      eLpNorm (c • fun x ↦ ‖u x‖ ^ p) (ENNReal.ofReal (q / p)) μ := by
    refine eLpNorm_mono_ae hfu (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul, Real.norm_of_nonneg
      (mul_nonneg hf.1 (Real.rpow_nonneg (norm_nonneg _) p))]
    simpa [Real.norm_eq_abs] using hf.abs_apply_le hp hf0 (u x)
  calc eLpNorm (fun x ↦ f (u x)) (ENNReal.ofReal (q / p)) μ ≤
        eLpNorm (c • fun x ↦ ‖u x‖ ^ p) (ENNReal.ofReal (q / p)) μ := hdom
    _ = ENNReal.ofReal c * eLpNorm (fun x ↦ ‖u x‖ ^ p) (ENNReal.ofReal (q / p)) μ := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hf.1]
    _ = ENNReal.ofReal c * eLpNorm u (ENNReal.ofReal q) μ ^ p := by
      rw [eLpNorm_norm_rpow u hu hp₀,
        ← ENNReal.ofReal_mul (div_nonneg hq₀.le hp₀.le), div_mul_cancel₀ q hp₀.ne']
/-- Nemytskii $L^q \to L^{q/p}$ boundedness for $1 < p \le q$ and $f(0) = 0$. -/
theorem IsPowerLipschitz.memLp_comp {u : α → ℝ} (hf : IsPowerLipschitz c p f)
    (hp : 1 < p) (hpq : p ≤ q) (hf0 : f 0 = 0) (hu : MemLp u (ENNReal.ofReal q) μ) :
    MemLp (fun x ↦ f (u x)) (ENNReal.ofReal (q / p)) μ :=
  (hf.eLpNorm_comp_le hp hpq hf0 hu.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le hu.ne))

/-- Quantitative Hölder $L^{q/p}$ difference bound for power-Lipschitz nonlinearities
($1 < p \le q$). -/
theorem IsPowerLipschitz.eLpNorm_comp_sub_le {u v : α → ℝ} (hf : IsPowerLipschitz c p f)
    (hp : 1 < p) (hpq : p ≤ q) (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x ↦ f (u x) - f (v x)) (ENNReal.ofReal (q / p)) μ ≤
      ENNReal.ofReal c * eLpNorm (u - v) (ENNReal.ofReal q) μ *
        (eLpNorm u (ENNReal.ofReal q) μ ^ (p - 1) +
          eLpNorm v (ENNReal.ofReal q) μ ^ (p - 1)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq₀ : 0 < q := hp₀.trans_le hpq
  let cNN : ℝ≥0 := ⟨c, hf.1⟩
  have hHolder : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (q / (p - 1)))
      (ENNReal.ofReal (q / p)) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hq₀, ← ENNReal.ofReal_inv_of_pos (div_pos hq₀ hp1),
      ← ENNReal.ofReal_inv_of_pos (div_pos hq₀ hp₀),
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq₀.le) (inv_nonneg.mpr (div_pos hq₀ hp1).le)]
    congr 1; field_simp [hq₀.ne', hp1.ne', hp₀.ne']; ring⟩
  let g_u : α → ℝ := fun x ↦ ‖u x‖ ^ (p - 1)
  let g_v : α → ℝ := fun x ↦ ‖v x‖ ^ (p - 1)
  have hgu_meas := (Real.continuous_rpow_const hp1.le).comp_aestronglyMeasurable hu.norm
  have hgv_meas := (Real.continuous_rpow_const hp1.le).comp_aestronglyMeasurable hv.norm
  have hgu_norm : eLpNorm g_u (ENNReal.ofReal (q / (p - 1))) μ =
      eLpNorm u (ENNReal.ofReal q) μ ^ (p - 1) := by
    change eLpNorm (fun x ↦ ‖u x‖ ^ (p - 1)) (ENNReal.ofReal (q / (p - 1))) μ = _
    rw [eLpNorm_norm_rpow u hu hp1, ← ENNReal.ofReal_mul (div_nonneg hq₀.le hp1.le),
      div_mul_cancel₀ q hp1.ne']
  have hgv_norm : eLpNorm g_v (ENNReal.ofReal (q / (p - 1))) μ =
      eLpNorm v (ENNReal.ofReal q) μ ^ (p - 1) := by
    change eLpNorm (fun x ↦ ‖v x‖ ^ (p - 1)) (ENNReal.ofReal (q / (p - 1))) μ = _
    rw [eLpNorm_norm_rpow v hv hp1, ← ENNReal.ofReal_mul (div_nonneg hq₀.le hp1.le),
      div_mul_cancel₀ q hp1.ne']
  have hdiff_meas := ((hf.continuous hp).comp_aestronglyMeasurable hu).sub
    ((hf.continuous hp).comp_aestronglyMeasurable hv)
  have hprod_le : eLpNorm (fun x ↦ c * (u x - v x) * (g_u x + g_v x)) (ENNReal.ofReal (q / p)) μ ≤
      (cNN : ℝ≥0∞) * eLpNorm (u - v) (ENNReal.ofReal q) μ *
        eLpNorm (g_u + g_v) (ENNReal.ofReal (q / (p - 1))) μ := by
    have := hHolder
    refine eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := ENNReal.ofReal q)
      (q := ENNReal.ofReal (q / (p - 1))) (r := ENNReal.ofReal (q / p)) (f := u - v)
      (g := g_u + g_v) (fun a b : ℝ ↦ c * a * b) cNN (by fun_prop) (hu.sub hv)
      (hgu_meas.add hgv_meas) (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf.1]; exact le_rfl
  have hdom : eLpNorm (fun x ↦ f (u x) - f (v x)) (ENNReal.ofReal (q / p)) μ ≤
      eLpNorm (fun x ↦ c * (u x - v x) * (g_u x + g_v x)) (ENNReal.ofReal (q / p)) μ := by
    refine eLpNorm_mono_ae hdiff_meas (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ g_u x + g_v x :=
      add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf.1, abs_of_nonneg hnn]
    simpa [g_u, g_v, Real.norm_eq_abs] using hf.2 (u x) (v x)
  have hq1_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / (p - 1)) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (div_nonneg hq₀.le hp1.le),
      le_div_iff₀ hp1, one_mul, sub_le_iff_le_add]; linarith
  have hsum_le : eLpNorm (g_u + g_v) (ENNReal.ofReal (q / (p - 1))) μ ≤
      eLpNorm u (ENNReal.ofReal q) μ ^ (p - 1) + eLpNorm v (ENNReal.ofReal q) μ ^ (p - 1) := by
    rw [← hgu_norm, ← hgv_norm]; exact eLpNorm_add_le hq1_ge
  rw [show ENNReal.ofReal c = (cNN : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hf.1]
  refine (hdom.trans hprod_le).trans ?_; gcongr
/-- Hölder $L^{q/p}$ difference membership for $1 < p \le q$ and $u, v \in L^q(\mu)$. -/
theorem IsPowerLipschitz.memLp_comp_sub {u v : α → ℝ} (hf : IsPowerLipschitz c p f)
    (hp : 1 < p) (hpq : p ≤ q) (hu : MemLp u (ENNReal.ofReal q) μ)
    (hv : MemLp v (ENNReal.ofReal q) μ) :
    MemLp (fun x ↦ f (u x) - f (v x)) (ENNReal.ofReal (q / p)) μ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine (hf.eLpNorm_comp_sub_le hp hpq hu.aestronglyMeasurable hv.aestronglyMeasurable).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.sub hv))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hp1.le hu.ne,
      ENNReal.rpow_lt_top_of_nonneg hp1.le hv.ne⟩)

end LpComp
end PowerNonlinearity
end HeisenbergMixedHeat

end Papers.arxiv_2507_16411
