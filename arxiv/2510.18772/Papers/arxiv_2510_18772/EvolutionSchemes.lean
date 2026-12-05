module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hyperviscosity Scaling, Weighted Discrete $L^2_h$ Norm, and Discrete Evolution Matrices

Formalization of the hyperviscosity operator scaling, weighted discrete $L^2_h$ norm, and one-step
and multistep discrete evolution matrices from Section 3 (`\label{sec:hyperviscosity}`) and
Subsection 3.1.1 (`\label{sec:stability_gamma}`) of Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun,
and Gregor Kosec, *Adaptive hyperviscosity stabilisation for the RBF-FD method in solving
advection-dominated transport equations* (`arXiv:2510.18772`):

1. **Hyperviscosity sign, mesh scaling, and stabilised semidiscrete operator**:
   `hyperviscositySign`, universal Fourier symbol dissipation, `hyperviscosityGamma` ($\gamma(c) =
   c h^{2\alpha}$), Shankar's Nyquist scaling `nyquistGamma` ($\gamma = 2^{-2\alpha} h^{2\alpha}$),
   and `stabilisedDiffMatrix` ($\hat{D}_h = -D_h + (-1)^{\alpha+1}\gamma D_h^{\mathrm{hip}}$).
2. **Weighted discrete $L^2_h$ norm and operator-norm invariance**: `discreteL2Norm`,
   `complexDiscreteL2Norm`, `discreteOpNorm`, and $\|A\|_h = \|A\|_2$ (`discreteOpNorm_eq_opNorm`).
3. **Discrete evolution matrices and implicit Euler stability region**: `implicitEulerEvolution`,
   dissipative invertibility and contractivity, `implicitEulerStabilityRegion`, spectral mapping,
   `oneStepPolyEvolution`, `explicitRKPolyEvolution`, and lifted multistep block companion
   propagator `multistepEvolutionMatrix`.

## Main declarations

- `Papers.«arxiv-2510.18772».hyperviscositySign`,
  `Papers.«arxiv-2510.18772».hyperviscosityGamma`,
  `Papers.«arxiv-2510.18772».nyquistGamma`,
  `Papers.«arxiv-2510.18772».stabilisedDiffMatrix`.
- `Papers.«arxiv-2510.18772».discreteL2Norm`,
  `Papers.«arxiv-2510.18772».complexDiscreteL2Norm`,
  `Papers.«arxiv-2510.18772».discreteOpNorm`,
  `Papers.«arxiv-2510.18772».discreteOpNorm_eq_opNorm`.
- `Papers.«arxiv-2510.18772».implicitEulerEvolution`,
  `Papers.«arxiv-2510.18772».implicitEulerStabilityRegion`,
  `Papers.«arxiv-2510.18772».norm_le_one_on_spectrum_implicitEulerEvolution_iff`,
  `Papers.«arxiv-2510.18772».oneStepPolyEvolution`,
  `Papers.«arxiv-2510.18772».explicitRKPolyEvolution`,
  `Papers.«arxiv-2510.18772».multistepEvolutionMatrix`.

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`), Section
  `\label{sec:hyperviscosity}` and Subsection `\label{sec:stability_gamma}` (lines 238–293):
  - `\label{eq:hipscheme}`: `hyperviscositySign`, `hyperviscositySign_mul_neg_one_pow`,
    `hyperviscositySign_fourier_symbol`, `hyperviscositySign_fourier_symbol_nonpos`.
  - `\label{eq:semidiscrete_hyp}`, `\label{eq:advection_op}`: `stabilisedDiffMatrix`,
    `stabilisedDiffMatrix_hyperviscosityGamma`, `hasDerivAt_semidiscrete_hyperviscosity_iff`.
  - `\label{eq:c}`: `hyperviscosityGamma`, `nyquistGamma`, `nyquistGamma_eq_hyperviscosityGamma`.
  - `\label{eq:evolution_matrix}`, `\label{eq:dynamical_system_hv}`: `discreteL2Norm`,
    `discreteOpNorm`, `discreteOpNorm_eq_opNorm`, `mulVec_pow_of_succ_eq_mulVec`,
    `implicitEulerEvolution`, `implicitEulerStabilityRegion`,
    `norm_le_one_on_spectrum_implicitEulerEvolution_iff`, `oneStepPolyEvolution`,
    `explicitRKPolyEvolution`, `multistepEvolutionMatrix`, `liftedMultistepState_succ_eq_mulVec`.
-/

public section

namespace Papers.arxiv_2510_18772

open Filter NumericalAnalysis
open scoped Matrix Topology ENNReal NNReal Pointwise

/-! ### 1. Hyperviscosity Sign, $h^{2\alpha}$ Scaling, and Stabilised Semidiscrete Operator -/

section HyperviscosityScaling

/-- Alternating sign $(-1)^{\alpha + 1}$ multiplying $\Delta^\alpha$ so $(-1)^{\alpha + 1} \gamma
\Delta^\alpha$ is dissipative for all $\alpha \in \mathbb{N}$ and $\gamma \ge 0$. -/
def hyperviscositySign (α : ℕ) : ℝ := (-1 : ℝ) ^ (α + 1)

theorem hyperviscositySign_def (α : ℕ) : hyperviscositySign α = (-1 : ℝ) ^ (α + 1) := by rfl

@[simp, grind =] theorem hyperviscositySign_one : hyperviscositySign 1 = 1 := by
  norm_num [hyperviscositySign_def]

@[simp, grind =] theorem hyperviscositySign_two : hyperviscositySign 2 = -1 := by
  norm_num [hyperviscositySign_def]

@[simp, grind =] theorem hyperviscositySign_three : hyperviscositySign 3 = 1 := by
  norm_num [hyperviscositySign_def]

@[simp, grind =] theorem hyperviscositySign_four : hyperviscositySign 4 = -1 := by
  norm_num [hyperviscositySign_def]

/-- Exact sign-cancellation law $(-1)^{\alpha + 1} (-1)^\alpha = -1$. -/
@[simp, grind =] theorem hyperviscositySign_mul_neg_one_pow (α : ℕ) :
    hyperviscositySign α * (-1 : ℝ) ^ α = -1 := by
  rw [hyperviscositySign_def, ← pow_add, show α + 1 + α = 2 * α + 1 by omega,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Fourier-symbol identity $(-1)^{\alpha + 1} \gamma (-\xi^2)^\alpha = -\gamma \xi^{2\alpha}$. -/
theorem hyperviscositySign_fourier_symbol (α : ℕ) (γ ξ : ℝ) :
    hyperviscositySign α * γ * (-(ξ ^ 2)) ^ α = -γ * ξ ^ (2 * α) := by
  have hneg : (-(ξ ^ 2)) ^ α = (-1 : ℝ) ^ α * ξ ^ (2 * α) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  rw [hneg, show hyperviscositySign α * γ * ((-1 : ℝ) ^ α * ξ ^ (2 * α)) =
    (hyperviscositySign α * (-1 : ℝ) ^ α) * γ * ξ ^ (2 * α) by ring,
    hyperviscositySign_mul_neg_one_pow]; ring

/-- Universal Fourier dissipation: for $\alpha \in \mathbb{N}$, $\gamma \ge 0$, and real $\xi$,
`hyperviscositySign α * γ * (-(ξ ^ 2)) ^ α ≤ 0`. -/
theorem hyperviscositySign_fourier_symbol_nonpos (α : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (ξ : ℝ) :
    hyperviscositySign α * γ * (-(ξ ^ 2)) ^ α ≤ 0 := by
  rw [hyperviscositySign_fourier_symbol, pow_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (pow_nonneg (sq_nonneg ξ) α)

/-- Dimensionless mesh-scaled hyperviscosity coefficient $\gamma(c) = c h^{2\alpha}$. -/
def hyperviscosityGamma (α : ℕ) (c h : ℝ) : ℝ := c * h ^ (2 * α)

theorem hyperviscosityGamma_def (α : ℕ) (c h : ℝ) :
    hyperviscosityGamma α c h = c * h ^ (2 * α) := by rfl

@[simp, grind =] theorem hyperviscosityGamma_zero_left (α : ℕ) (h : ℝ) :
    hyperviscosityGamma α 0 h = 0 := by simp [hyperviscosityGamma_def]

/-- Nonnegativity of `hyperviscosityGamma α c h` when $c \ge 0$. -/
theorem hyperviscosityGamma_nonneg (α : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : ℝ) :
    0 ≤ hyperviscosityGamma α c h := by
  rw [hyperviscosityGamma_def, pow_mul]; exact mul_nonneg hc (pow_nonneg (sq_nonneg h) α)

/-- Strict positivity of `hyperviscosityGamma α c h` when $c > 0$ and $h \ne 0$. -/
theorem hyperviscosityGamma_pos (α : ℕ) {c h : ℝ} (hc : 0 < c) (hh : h ≠ 0) :
    0 < hyperviscosityGamma α c h := by
  rw [hyperviscosityGamma_def, pow_mul]; exact mul_pos hc (pow_pos (sq_pos_of_ne_zero hh) α)

/-- Monotonicity of `hyperviscosityGamma α c h` in $c$. -/
theorem hyperviscosityGamma_mono_left (α : ℕ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (h : ℝ) :
    hyperviscosityGamma α c₁ h ≤ hyperviscosityGamma α c₂ h := by
  rw [hyperviscosityGamma_def, hyperviscosityGamma_def, pow_mul]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (sq_nonneg h) α)

/-- Continuity of `c ↦ hyperviscosityGamma α c h`. -/
@[fun_prop] theorem continuous_hyperviscosityGamma_left (α : ℕ) (h : ℝ) :
    Continuous fun c ↦ hyperviscosityGamma α c h := by
  rw [funext fun c ↦ hyperviscosityGamma_def α c h]; fun_prop

/-- Shankar's Nyquist-wavenumber hyperviscosity coefficient $\gamma = 2^{-2\alpha} h^{2\alpha}$. -/
noncomputable def nyquistGamma (α : ℕ) (h : ℝ) : ℝ := (2 : ℝ) ^ (-(2 * α : ℤ)) * h ^ (2 * α)

theorem nyquistGamma_def (α : ℕ) (h : ℝ) :
    nyquistGamma α h = (2 : ℝ) ^ (-(2 * α : ℤ)) * h ^ (2 * α) := by rfl

/-- Shankar's Nyquist estimate is `hyperviscosityGamma` at $c = 2^{-2\alpha}$. -/
theorem nyquistGamma_eq_hyperviscosityGamma (α : ℕ) (h : ℝ) :
    nyquistGamma α h = hyperviscosityGamma α ((2 : ℝ) ^ (-(2 * α : ℤ))) h := by rfl

/-- Half-spacing power representation $\gamma_{\mathrm{Nyquist}}(\alpha, h) = (h / 2)^{2\alpha}$. -/
theorem nyquistGamma_eq_half_mul_pow (α : ℕ) (h : ℝ) : nyquistGamma α h = (h / 2) ^ (2 * α) := by
  have hzpow : (2 : ℝ) ^ (-(2 * α : ℤ)) = ((2 : ℝ) ^ (2 * α))⁻¹ := by
    rw [show (2 * α : ℤ) = ((2 * α : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
  rw [nyquistGamma_def, hzpow, div_pow, inv_mul_eq_div]

/-- Third-order ($\alpha = 3$) Nyquist hyperviscosity scaling $\gamma = 2^{-6} h^6$. -/
theorem nyquistGamma_three (h : ℝ) : nyquistGamma 3 h = (2 : ℝ) ^ (-6 : ℤ) * h ^ 6 := by
  rw [nyquistGamma_def]; norm_num

section StabilisedMatrix
variable {ν : Type*}

/-- Hyperviscosity-stabilised semidiscrete spatial operator
$\hat{D}_h = -D_h + (-1)^{\alpha + 1} \gamma D_h^{\mathrm{hip}}$. -/
def stabilisedDiffMatrix (α : ℕ) (γ : ℝ) (D_h D_hip : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  -D_h + ((-1 : ℝ) ^ (α + 1) * γ) • D_hip

theorem stabilisedDiffMatrix_def (α : ℕ) (γ : ℝ) (D_h D_hip : Matrix ν ν ℝ) :
    stabilisedDiffMatrix α γ D_h D_hip = -D_h + ((-1 : ℝ) ^ (α + 1) * γ) • D_hip := by rfl

/-- Representation of `stabilisedDiffMatrix` via `hyperviscositySign`. -/
theorem stabilisedDiffMatrix_eq_add_hyperviscositySign_smul (α : ℕ) (γ : ℝ)
    (D_h D_hip : Matrix ν ν ℝ) :
    stabilisedDiffMatrix α γ D_h D_hip = -D_h + (hyperviscositySign α * γ) • D_hip := by rfl

@[simp, grind =] theorem stabilisedDiffMatrix_apply (α : ℕ) (γ : ℝ) (D_h D_hip : Matrix ν ν ℝ)
    (i j : ν) :
    stabilisedDiffMatrix α γ D_h D_hip i j = -D_h i j + (-1 : ℝ) ^ (α + 1) * γ * D_hip i j := by rfl

@[simp, grind =] theorem stabilisedDiffMatrix_zero_gamma (α : ℕ) (D_h D_hip : Matrix ν ν ℝ) :
    stabilisedDiffMatrix α 0 D_h D_hip = -D_h := by simp [stabilisedDiffMatrix_def]

/-- Affine $c$-decomposition
$\hat{D}_h(\gamma(c)) = -D_h + c \cdot ((-1)^{\alpha+1} h^{2\alpha} D_h^{\mathrm{hip}})$. -/
theorem stabilisedDiffMatrix_hyperviscosityGamma (α : ℕ) (c h : ℝ) (D_h D_hip : Matrix ν ν ℝ) :
    stabilisedDiffMatrix α (hyperviscosityGamma α c h) D_h D_hip =
      -D_h + c • (((-1 : ℝ) ^ (α + 1) * h ^ (2 * α)) • D_hip) := by
  rw [stabilisedDiffMatrix_def, hyperviscosityGamma_def, smul_smul]; congr 2; ring

/-- Continuity of `γ ↦ stabilisedDiffMatrix α γ D_h D_hip`. -/
@[fun_prop] theorem continuous_stabilisedDiffMatrix_gamma (α : ℕ) (D_h D_hip : Matrix ν ν ℝ) :
    Continuous fun γ ↦ stabilisedDiffMatrix α γ D_h D_hip := by
  rw [funext fun γ ↦ stabilisedDiffMatrix_def α γ D_h D_hip]; fun_prop

@[simp, grind =] theorem stabilisedDiffMatrix_mulVec [Fintype ν] (α : ℕ) (γ : ℝ)
    (D_h D_hip : Matrix ν ν ℝ) (v : ν → ℝ) :
    stabilisedDiffMatrix α γ D_h D_hip *ᵥ v =
      -(D_h *ᵥ v) + ((-1 : ℝ) ^ (α + 1) * γ) • (D_hip *ᵥ v) := by
  rw [stabilisedDiffMatrix_def, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]

/-- Equivalence between the expanded semidiscrete hyperviscosity ODE and
$\partial_t u_h(t) = \hat{D}_h u_h(t)$. -/
theorem hasDerivAt_semidiscrete_hyperviscosity_iff [Fintype ν] (α : ℕ) (γ : ℝ)
    (D_h D_hip : Matrix ν ν ℝ) (u : ℝ → ν → ℝ) (t : ℝ) :
    HasDerivAt u (-(D_h *ᵥ u t) + ((-1 : ℝ) ^ (α + 1) * γ) • (D_hip *ᵥ u t)) t ↔
      HasDerivAt u (stabilisedDiffMatrix α γ D_h D_hip *ᵥ u t) t := by
  rw [stabilisedDiffMatrix_mulVec]

end StabilisedMatrix
end HyperviscosityScaling

/-! ### 2. Weighted Discrete $L^2_h$ Norm and Induced Operator-Norm Invariance -/

section DiscreteL2Norm
variable {ν : Type*} [Fintype ν]

/-- Weighted discrete $L^2_h$ norm
$\|u\|_h = \sqrt{\frac{|\Omega|}{|\nu|} \sum_{i \in \nu} u(x_i)^2}$. -/
noncomputable def discreteL2Norm (volΩ : ℝ) (u : ν → ℝ) : ℝ :=
  Real.sqrt ((volΩ / (Fintype.card ν : ℝ)) * ∑ i : ν, (u i) ^ 2)

theorem discreteL2Norm_def (volΩ : ℝ) (u : ν → ℝ) :
    discreteL2Norm volΩ u = Real.sqrt ((volΩ / (Fintype.card ν : ℝ)) * ∑ i : ν, (u i) ^ 2) := by rfl

/-- Complex counterpart $\sqrt{\frac{|\Omega|}{|\nu|} \sum_{i \in \nu} \|u_i\|^2}$ of
`discreteL2Norm`. -/
noncomputable def complexDiscreteL2Norm (volΩ : ℝ) (u : ν → ℂ) : ℝ :=
  Real.sqrt ((volΩ / (Fintype.card ν : ℝ)) * ∑ i : ν, ‖u i‖ ^ 2)

theorem complexDiscreteL2Norm_def (volΩ : ℝ) (u : ν → ℂ) :
    complexDiscreteL2Norm volΩ u =
      Real.sqrt ((volΩ / (Fintype.card ν : ℝ)) * ∑ i : ν, ‖u i‖ ^ 2) := by rfl

@[simp, grind =] theorem complexDiscreteL2Norm_ofReal (volΩ : ℝ) (u : ν → ℝ) :
    complexDiscreteL2Norm volΩ (Complex.ofReal ∘ u) = discreteL2Norm volΩ u := by
  rw [complexDiscreteL2Norm_def, discreteL2Norm_def]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `discreteL2Norm` is nonnegative for all `volΩ` and `u`. -/
theorem discreteL2Norm_nonneg (volΩ : ℝ) (u : ν → ℝ) : 0 ≤ discreteL2Norm volΩ u :=
  Real.sqrt_nonneg _

/-- `complexDiscreteL2Norm` is nonnegative for all `volΩ` and `u`. -/
theorem complexDiscreteL2Norm_nonneg (volΩ : ℝ) (u : ν → ℂ) : 0 ≤ complexDiscreteL2Norm volΩ u :=
  Real.sqrt_nonneg _

/-- Squared weighted discrete $L^2_h$ norm identity when $\mathrm{vol}\Omega \ge 0$. -/
theorem discreteL2Norm_sq {volΩ : ℝ} (hvol : 0 ≤ volΩ) (u : ν → ℝ) :
    discreteL2Norm volΩ u ^ 2 = (volΩ / (Fintype.card ν : ℝ)) * ∑ i : ν, (u i) ^ 2 :=
  Real.sq_sqrt <| mul_nonneg (div_nonneg hvol (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Bridge between `discreteL2Norm` and `l2GridNorm` for $\mathrm{vol}\Omega \ge 0$. -/
theorem discreteL2Norm_eq_sqrt_mul_l2GridNorm {volΩ : ℝ} (hvol : 0 ≤ volΩ) (u : ν → ℝ) :
    discreteL2Norm volΩ u = Real.sqrt (volΩ / (Fintype.card ν : ℝ)) * l2GridNorm u := by
  rw [discreteL2Norm_def, l2GridNorm_def, Real.sqrt_mul (div_nonneg hvol (Nat.cast_nonneg _))]

/-- Bridge between `discreteL2Norm` and `EuclideanSpace ℝ ν` for $\mathrm{vol}\Omega \ge 0$. -/
theorem discreteL2Norm_eq_sqrt_mul_euclideanNorm {volΩ : ℝ} (hvol : 0 ≤ volΩ) (u : ν → ℝ) :
    discreteL2Norm volΩ u =
      Real.sqrt (volΩ / (Fintype.card ν : ℝ)) * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ν)‖ := by
  rw [discreteL2Norm_eq_sqrt_mul_l2GridNorm hvol, l2GridNorm_eq_norm_euclideanSpace]

@[simp, grind =] theorem discreteL2Norm_zero (volΩ : ℝ) : discreteL2Norm volΩ (0 : ν → ℝ) = 0 := by
  simp [discreteL2Norm_def]

@[simp, grind =] theorem discreteL2Norm_neg (volΩ : ℝ) (u : ν → ℝ) :
    discreteL2Norm volΩ (-u) = discreteL2Norm volΩ u := by simp [discreteL2Norm_def]

@[simp, grind =] theorem discreteL2Norm_smul (volΩ c : ℝ) (u : ν → ℝ) :
    discreteL2Norm volΩ (c • u) = |c| * discreteL2Norm volΩ u := by
  rw [discreteL2Norm_def, discreteL2Norm_def, show (volΩ / (Fintype.card ν : ℝ)) *
      ∑ i : ν, (c • u) i ^ 2 = c ^ 2 * ((volΩ / (Fintype.card ν : ℝ)) * ∑ i : ν, (u i) ^ 2) by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `discreteL2Norm` when $\mathrm{vol}\Omega \ge 0$. -/
theorem discreteL2Norm_add_le {volΩ : ℝ} (hvol : 0 ≤ volΩ) (u v : ν → ℝ) :
    discreteL2Norm volΩ (u + v) ≤ discreteL2Norm volΩ u + discreteL2Norm volΩ v := by
  rw [discreteL2Norm_eq_sqrt_mul_l2GridNorm hvol, discreteL2Norm_eq_sqrt_mul_l2GridNorm hvol,
    discreteL2Norm_eq_sqrt_mul_l2GridNorm hvol, ← mul_add]
  exact mul_le_mul_of_nonneg_left (l2GridNorm_add_le u v) (Real.sqrt_nonneg _)

/-- Positive definiteness of `discreteL2Norm` when $\mathrm{vol}\Omega > 0$. -/
theorem discreteL2Norm_eq_zero_iff {volΩ : ℝ} (hvol : 0 < volΩ) (u : ν → ℝ) :
    discreteL2Norm volΩ u = 0 ↔ u = 0 := by
  rcases isEmpty_or_nonempty ν with hEmpty | hNonempty
  · exact ⟨fun _ ↦ Subsingleton.elim u 0, fun h ↦ by simp [h]⟩
  · have hpos := Real.sqrt_pos.mpr (div_pos hvol (Nat.cast_pos.mpr (Fintype.card_pos (α := ν))))
    rw [discreteL2Norm_eq_sqrt_mul_l2GridNorm hvol.le, mul_eq_zero,
      or_iff_right hpos.ne', l2GridNorm_eq_zero_iff]

/-- Strict positivity characterization of `discreteL2Norm` when $\mathrm{vol}\Omega > 0$. -/
theorem discreteL2Norm_pos_iff {volΩ : ℝ} (hvol : 0 < volΩ) (u : ν → ℝ) :
    0 < discreteL2Norm volΩ u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ hu ↦ hne (by simp [hu]), fun hne ↦ ⟨discreteL2Norm_nonneg volΩ u,
    fun h0 ↦ hne ((discreteL2Norm_eq_zero_iff hvol u).mp h0.symm)⟩⟩

/-- Induced discrete $L^2_h$ matrix operator norm
$\|A\|_h = \sup_{\|x\|_h \ne 0} \|A x\|_h / \|x\|_h$. -/
noncomputable def discreteOpNorm (volΩ : ℝ) (A : Matrix ν ν ℝ) : ℝ :=
  sSup {discreteL2Norm volΩ (A *ᵥ x) / discreteL2Norm volΩ x |
    (x : ν → ℝ) (_ : discreteL2Norm volΩ x ≠ 0)}

theorem discreteOpNorm_def (volΩ : ℝ) (A : Matrix ν ν ℝ) :
    discreteOpNorm volΩ A = sSup {discreteL2Norm volΩ (A *ᵥ x) / discreteL2Norm volΩ x |
      (x : ν → ℝ) (_ : discreteL2Norm volΩ x ≠ 0)} := by rfl

section EuclideanOpNormBridge
variable [DecidableEq ν]

/-- Submultiplicativity of `discreteL2Norm` under the Euclidean operator norm
($\mathrm{vol}\Omega \ge 0$). -/
theorem discreteL2Norm_mulVec_le_opNorm_mul {volΩ : ℝ} (hvol : 0 ≤ volΩ) (A : Matrix ν ν ℝ)
    (x : ν → ℝ) :
    discreteL2Norm volΩ (A *ᵥ x) ≤
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A‖ * discreteL2Norm volΩ x := by
  rw [discreteL2Norm_eq_sqrt_mul_euclideanNorm hvol, discreteL2Norm_eq_sqrt_mul_euclideanNorm hvol,
    ← Matrix.toEuclideanCLM_toLp (n := ν) (𝕜 := ℝ) A x]
  exact (mul_le_mul_of_nonneg_left
    ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 x))
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- **Operator-norm invariance theorem ($\|A\|_h = \|A\|_2$)**: on any nonempty finite node set
with $\mathrm{vol}\Omega > 0$, `discreteOpNorm volΩ A` equals the Euclidean operator norm of $A$. -/
theorem discreteOpNorm_eq_opNorm [Nonempty ν] {volΩ : ℝ} (hvol : 0 < volΩ) (A : Matrix ν ν ℝ) :
    discreteOpNorm volΩ A = ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A‖ := by
  let T := Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A
  let S : Set ℝ := {discreteL2Norm volΩ (A *ᵥ x) / discreteL2Norm volΩ x |
    (x : ν → ℝ) (_ : discreteL2Norm volΩ x ≠ 0)}
  have hc_pos := Real.sqrt_pos.mpr (div_pos hvol (Nat.cast_pos.mpr (Fintype.card_pos (α := ν))))
  obtain ⟨i₀⟩ := ‹Nonempty ν›; let x₀ : ν → ℝ := Pi.single i₀ 1
  have hx₀_ne := mt (discreteL2Norm_eq_zero_iff hvol x₀).mp
    (fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [x₀] using congr_fun h0 i₀))
  have hS_ub : ∀ r ∈ S, r ≤ ‖T‖ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (lt_of_le_of_ne (discreteL2Norm_nonneg volΩ x) (Ne.symm hx))).mpr
      (discreteL2Norm_mulVec_le_opNorm_mul hvol.le A x)
  have hS_bdd : BddAbove S := ⟨‖T‖, hS_ub⟩
  have hle : discreteOpNorm volΩ A ≤ ‖T‖ := by
    rw [discreteOpNorm_def]; exact csSup_le ⟨_, x₀, hx₀_ne, rfl⟩ hS_ub
  have h0_le : 0 ≤ discreteOpNorm volΩ A := by
    rw [discreteOpNorm_def]
    exact (div_nonneg (discreteL2Norm_nonneg _ _) (discreteL2Norm_nonneg _ _)).trans
      (le_csSup hS_bdd ⟨x₀, hx₀_ne, rfl⟩)
  refine le_antisymm hle (T.opNorm_le_bound h0_le fun v ↦ ?_)
  by_cases hv : v = 0
  · simp [hv]
  · have hdn_ne := mt (discreteL2Norm_eq_zero_iff hvol v.ofLp).mp
      (fun h0 ↦ hv (WithLp.ofLp_injective 2 h0))
    have hratio : ‖T v‖ / ‖v‖ =
        discreteL2Norm volΩ (A *ᵥ v.ofLp) / discreteL2Norm volΩ v.ofLp := by
      rw [discreteL2Norm_eq_sqrt_mul_euclideanNorm hvol.le,
        discreteL2Norm_eq_sqrt_mul_euclideanNorm hvol.le,
        ← Matrix.toEuclideanCLM_toLp (n := ν) (𝕜 := ℝ) A v.ofLp,
        WithLp.toLp_ofLp, mul_div_mul_left _ _ hc_pos.ne']
    rw [discreteOpNorm_def]
    exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp (hratio ▸ le_csSup hS_bdd ⟨v.ofLp, hdn_ne, rfl⟩)

end EuclideanOpNormBridge

/-- Submultiplicativity of `discreteL2Norm` under `discreteOpNorm` when `[Nonempty ν]` and
$\mathrm{vol}\Omega > 0$. -/
theorem discreteL2Norm_mulVec_le_discreteOpNorm_mul [Nonempty ν] {volΩ : ℝ} (hvol : 0 < volΩ)
    (A : Matrix ν ν ℝ) (x : ν → ℝ) :
    discreteL2Norm volΩ (A *ᵥ x) ≤ discreteOpNorm volΩ A * discreteL2Norm volΩ x := by
  classical
  rw [discreteOpNorm_eq_opNorm hvol A]; exact discreteL2Norm_mulVec_le_opNorm_mul hvol.le A x

/-- Submultiplicativity of `discreteOpNorm` under matrix multiplication when `[Nonempty ν]` and
$\mathrm{vol}\Omega > 0$. -/
theorem discreteOpNorm_mul_le [Nonempty ν] {volΩ : ℝ} (hvol : 0 < volΩ) (A B : Matrix ν ν ℝ) :
    discreteOpNorm volΩ (A * B) ≤ discreteOpNorm volΩ A * discreteOpNorm volΩ B := by
  classical
  rw [discreteOpNorm_eq_opNorm hvol (A * B), discreteOpNorm_eq_opNorm hvol A,
    discreteOpNorm_eq_opNorm hvol B, map_mul (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)) A B]
  exact norm_mul_le _ _

end DiscreteL2Norm

/-! ### 3. Discrete Evolution Matrices and Stability Regions -/

section DiscreteEvolution

/-- Linear recurrence: if $u_{n+1} = G u_n$ for all $n$, then $u_n = G^n u_0$ for all $n$. -/
theorem mulVec_pow_of_succ_eq_mulVec {ν R : Type*} [Fintype ν] [DecidableEq ν] [Semiring R]
    {G : Matrix ν ν R} {u : ℕ → ν → R} (hstep : ∀ n, u (n + 1) = G *ᵥ u n) (n : ℕ) :
    u n = (G ^ n) *ᵥ u 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [hstep k, ih, Matrix.mulVec_mulVec, ← pow_succ']

section ImplicitEuler
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Implicit (backward) Euler discrete evolution matrix $G_h = (I - \Delta t \, \hat{D}_h)^{-1}$. -/
noncomputable def implicitEulerEvolution (Δt : ℝ) (D_hat : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  (1 - Δt • D_hat)⁻¹

theorem implicitEulerEvolution_def (Δt : ℝ) (D_hat : Matrix ν ν ℝ) :
    implicitEulerEvolution Δt D_hat = (1 - Δt • D_hat)⁻¹ := by rfl

@[simp, grind =] theorem implicitEulerEvolution_zero_dt (D_hat : Matrix ν ν ℝ) :
    implicitEulerEvolution 0 D_hat = 1 := by simp [implicitEulerEvolution_def]

/-- Equivalence between $(I - \Delta t \, \hat{D}_h) u^{n+1} = u^n$ and $u^{n+1} = G_h u^n$ when
$I - \Delta t \, \hat{D}_h$ is nonsingular. -/
theorem implicitEuler_step_iff {Δt : ℝ} {D_hat : Matrix ν ν ℝ}
    (hu : IsUnit (1 - Δt • D_hat)) (u_next u_curr : ν → ℝ) :
    u_next - Δt • (D_hat *ᵥ u_next) = u_curr ↔
      u_next = implicitEulerEvolution Δt D_hat *ᵥ u_curr := by
  have hdet := (1 - Δt • D_hat).isUnit_iff_isUnit_det.mp hu
  rw [show u_next - Δt • (D_hat *ᵥ u_next) = (1 - Δt • D_hat) *ᵥ u_next by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec], implicitEulerEvolution_def]
  exact ⟨fun h ↦ by
      rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec],
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩

private lemma norm_le_norm_one_sub_smul_of_dissipative {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {D_hat : Matrix ν ν ℝ} (hdiss : ∀ v : ν → ℝ, v ⬝ᵥ (D_hat *ᵥ v) ≤ 0)
    (x : EuclideanSpace ℝ ν) :
    ‖x‖ ≤ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (1 - Δt • D_hat) x‖ := by
  open scoped RealInnerProductSpace in
  by_cases hx : x = 0
  · simp [hx]
  · have hinner : ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (1 - Δt • D_hat) x⟫ := by
      rw [Matrix.inner_toEuclideanCLM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hself : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      linarith [mul_nonpos_of_nonneg_of_nonpos hΔt (hdiss x.ofLp)]
    have hcs := hinner.trans
      (real_inner_le_norm x (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (1 - Δt • D_hat) x))
    rw [sq] at hcs; exact le_of_mul_le_mul_left hcs (norm_pos_iff.mpr hx)

/-- **Unconditional invertibility of implicit Euler for dissipative operators**: if $\Delta t \ge 0$
and $v^\top \hat{D}_h v \le 0$ for all $v \in \mathbb{R}^\nu$, then `IsUnit (1 - Δt • D_hat)`. -/
theorem isUnit_one_sub_smul_of_dissipative {Δt : ℝ} (hΔt : 0 ≤ Δt) {D_hat : Matrix ν ν ℝ}
    (hdiss : ∀ v : ν → ℝ, v ⬝ᵥ (D_hat *ᵥ v) ≤ 0) : IsUnit (1 - Δt • D_hat) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  let x : EuclideanSpace ℝ ν := WithLp.toLp 2 (u - v)
  have hTx : Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (1 - Δt • D_hat) x = 0 := by
    rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_sub, huv, sub_self, WithLp.toLp_zero]
  have hx0 := norm_le_zero_iff.mp <|
    (norm_le_norm_one_sub_smul_of_dissipative hΔt hdiss x).trans (by rw [hTx, norm_zero])
  exact sub_eq_zero.mp (congr_arg (WithLp.ofLp (p := 2)) hx0)

/-- **Unconditional Euclidean contractivity of implicit Euler for dissipative operators**: if
$\Delta t \ge 0$ and $v^\top \hat{D}_h v \le 0$ for all $v$, then
$\|(I - \Delta t \, \hat{D}_h)^{-1}\|_2 \le 1$. -/
theorem opNorm_implicitEulerEvolution_le_one_of_dissipative {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {D_hat : Matrix ν ν ℝ} (hdiss : ∀ v : ν → ℝ, v ⬝ᵥ (D_hat *ᵥ v) ≤ 0) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (implicitEulerEvolution Δt D_hat)‖ ≤ 1 := by
  have hu := isUnit_one_sub_smul_of_dissipative hΔt hdiss
  have hdet := isUnit_iff_ne_zero.mp ((1 - Δt • D_hat).isUnit_iff_isUnit_det.mp hu)
  let S := Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (implicitEulerEvolution Δt D_hat)
  refine S.opNorm_le_bound zero_le_one fun y ↦ ?_; rw [one_mul]
  exact (norm_le_norm_one_sub_smul_of_dissipative hΔt hdiss (S y)).trans_eq
    (congr_arg norm (Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet y))

/-- Weighted discrete $L^2_h$ contractivity of a dissipative implicit Euler step
($\mathrm{vol}\Omega \ge 0$). -/
theorem discreteL2Norm_implicitEulerEvolution_mulVec_le_of_dissipative {volΩ Δt : ℝ}
    (hvol : 0 ≤ volΩ) (hΔt : 0 ≤ Δt) {D_hat : Matrix ν ν ℝ}
    (hdiss : ∀ v : ν → ℝ, v ⬝ᵥ (D_hat *ᵥ v) ≤ 0) (u : ν → ℝ) :
    discreteL2Norm volΩ (implicitEulerEvolution Δt D_hat *ᵥ u) ≤ discreteL2Norm volΩ u := by
  refine (discreteL2Norm_mulVec_le_opNorm_mul hvol _ u).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (opNorm_implicitEulerEvolution_le_one_of_dissipative hΔt hdiss) (discreteL2Norm_nonneg volΩ u)

end ImplicitEuler

section ImplicitEulerStabilityRegion

/-- Shaded complex implicit Euler stability region
$\{z \in \mathbb{C} \mid 1 \le \|1 - \Delta t \, z\|\}$. -/
def implicitEulerStabilityRegion (Δt : ℝ) : Set ℂ := {z : ℂ | 1 ≤ ‖(1 : ℂ) - Δt * z‖}

theorem implicitEulerStabilityRegion_def (Δt : ℝ) :
    implicitEulerStabilityRegion Δt = {z : ℂ | 1 ≤ ‖(1 : ℂ) - Δt * z‖} := by rfl

@[simp, grind =] theorem mem_implicitEulerStabilityRegion_iff {Δt : ℝ} {z : ℂ} :
    z ∈ implicitEulerStabilityRegion Δt ↔ 1 ≤ ‖(1 : ℂ) - Δt * z‖ := by rfl

/-- $A$-stability of implicit Euler: for $\Delta t \ge 0$, the closed left half-plane lies inside
`implicitEulerStabilityRegion Δt`. -/
theorem leftHalfPlane_subset_implicitEulerStabilityRegion {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    {z : ℂ | z.re ≤ 0} ⊆ implicitEulerStabilityRegion Δt := by
  intro z hz; rw [mem_implicitEulerStabilityRegion_iff]
  have hre : 1 ≤ ((1 : ℂ) - Δt * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_nonpos_of_nonneg_of_nonpos hΔt hz]
  exact hre.trans (Complex.re_le_norm _)

private lemma map_ofReal_one {ν : Type*} [DecidableEq ν] :
    (1 : Matrix ν ν ℝ).map Complex.ofReal = (1 : Matrix ν ν ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_mul {ν : Type*} [Fintype ν] (A B : Matrix ν ν ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- **Spectral mapping theorem for `implicitEulerEvolution` and `implicitEulerStabilityRegion`**:
when `IsUnit (1 - Δt • D_hat)`, every complex eigenvalue of `implicitEulerEvolution Δt D_hat` has
modulus at most $1$ iff every complex eigenvalue of `D_hat` lies in
`implicitEulerStabilityRegion Δt`. -/
theorem norm_le_one_on_spectrum_implicitEulerEvolution_iff {ν : Type*} [Fintype ν] [DecidableEq ν]
    {Δt : ℝ} {D_hat : Matrix ν ν ℝ} (hu : IsUnit (1 - Δt • D_hat)) :
    (∀ μ ∈ spectrum ℂ ((implicitEulerEvolution Δt D_hat).map Complex.ofReal), ‖μ‖ ≤ 1) ↔
      ∀ z ∈ spectrum ℂ (D_hat.map Complex.ofReal), z ∈ implicitEulerStabilityRegion Δt := by
  rcases isEmpty_or_nonempty ν with hEmpty | hNonempty
  · simp [spectrum.of_subsingleton]
  set A : Matrix ν ν ℂ := D_hat.map Complex.ofReal
  set M : Matrix ν ν ℂ := 1 - (Δt : ℂ) • A
  set G : Matrix ν ν ℂ := (implicitEulerEvolution Δt D_hat).map Complex.ofReal
  have hsub_map : (1 - Δt • D_hat).map Complex.ofReal = M := by
    ext i j; by_cases hij : i = j <;> simp [M, A, hij]
  have hdetR := (1 - Δt • D_hat).isUnit_iff_isUnit_det.mp hu
  have hMG : M * G = 1 := by
    have h := congr_arg (Matrix.map · Complex.ofReal) (Matrix.mul_nonsing_inv _ hdetR)
    rwa [map_ofReal_mul, map_ofReal_one, hsub_map] at h
  have hGM : G * M = 1 := by
    have h := congr_arg (Matrix.map · Complex.ofReal) (Matrix.nonsing_inv_mul _ hdetR)
    rwa [map_ofReal_mul, map_ofReal_one, hsub_map] at h
  let uM : (Matrix ν ν ℂ)ˣ := ⟨M, G, hMG, hGM⟩
  have hAnon : (spectrum ℂ A).Nonempty := by
    have hT := spectrum.nonempty (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) A)
    have heq : spectrum ℂ (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) A) = spectrum ℂ A :=
      AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ)).toAlgEquiv A
    rwa [heq] at hT
  have hspecM : spectrum ℂ M = {(1 : ℂ)} - (Δt : ℂ) • spectrum ℂ A := by
    have h1 : (1 : Matrix ν ν ℂ) = algebraMap ℂ (Matrix ν ν ℂ) 1 := (map_one _).symm
    rw [show M = algebraMap ℂ _ 1 - (Δt : ℂ) • A by rw [← h1],
      ← spectrum.singleton_sub_eq, spectrum.smul_eq_smul (Δt : ℂ) A hAnon]
  have h0_notM : (0 : ℂ) ∉ spectrum ℂ M := fun h0 ↦
    spectrum.mem_iff.mp h0 (by rw [map_zero, zero_sub]; exact uM.isUnit.neg)
  refine ⟨fun hG z hz ↦ ?_, fun hA μ hμ ↦ ?_⟩
  · rw [mem_implicitEulerStabilityRegion_iff]
    have hw_mem : (1 : ℂ) - Δt * z ∈ spectrum ℂ M := by
      rw [hspecM]; exact Set.sub_mem_sub (Set.mem_singleton 1) ⟨z, hz, rfl⟩
    have hw_ne : (1 : ℂ) - Δt * z ≠ 0 := fun h0 ↦ h0_notM (h0 ▸ hw_mem)
    have hle := hG _ ((spectrum.inv₀_mem_inv_iff (a := uM)).mpr hw_mem)
    rw [norm_inv] at hle; exact (inv_le_one₀ (norm_pos_iff.mpr hw_ne)).mp hle
  · have hμ_inv : μ⁻¹ ∈ spectrum ℂ M := (spectrum.inv₀_mem_iff (a := uM)).mpr hμ
    have hμ0 : μ ≠ 0 := fun h0 ↦ h0_notM (by simpa [h0] using hμ_inv)
    rw [hspecM] at hμ_inv; rcases hμ_inv with ⟨_, h1, _, ⟨z, hz, rfl⟩, hsub⟩
    rw [Set.mem_singleton_iff.mp h1] at hsub
    have h1le : 1 ≤ ‖(1 : ℂ) - Δt * z‖ := hA z hz
    rw [show (1 : ℂ) - Δt * z = μ⁻¹ from hsub, norm_inv] at h1le
    exact (one_le_inv₀ (norm_pos_iff.mpr hμ0)).mp h1le

end ImplicitEulerStabilityRegion

section OneStepAndMultistepEvolution

/-- Ascending $k$-step lifted state vector $U^n_{(r, i)} = u_{n + r}(x_i)$ on `Fin k × ν`. -/
def liftedMultistepState {k : ℕ} {ν : Type*} (u : ℕ → ν → ℝ) (n : ℕ) : Fin k × ν → ℝ :=
  fun p ↦ u (n + p.1) p.2

theorem liftedMultistepState_def {k : ℕ} {ν : Type*} (u : ℕ → ν → ℝ) (n : ℕ) :
    liftedMultistepState (k := k) u n = fun p ↦ u (n + p.1) p.2 := by rfl

@[simp, grind =] theorem liftedMultistepState_apply {k : ℕ} {ν : Type*} (u : ℕ → ν → ℝ) (n : ℕ)
    (r : Fin k) (i : ν) : liftedMultistepState u n (r, i) = u (n + r) i := by rfl

section FiniteNodePropagators
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Polynomial one-step evolution matrix $G_h = \sum_{m=0}^s \xi_m (\Delta t \, \hat{D}_h)^m$. -/
def oneStepPolyEvolution (s : ℕ) (ξ : ℕ → ℝ) (Δt : ℝ) (D_hat : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ∑ m ∈ Finset.range (s + 1), ξ m • (Δt • D_hat) ^ m

theorem oneStepPolyEvolution_def (s : ℕ) (ξ : ℕ → ℝ) (Δt : ℝ) (D_hat : Matrix ν ν ℝ) :
    oneStepPolyEvolution s ξ Δt D_hat = ∑ m ∈ Finset.range (s + 1), ξ m • (Δt • D_hat) ^ m := by rfl

@[simp, grind =] theorem oneStepPolyEvolution_zero_dt (s : ℕ) (ξ : ℕ → ℝ) (D_hat : Matrix ν ν ℝ) :
    oneStepPolyEvolution s ξ 0 D_hat = ξ 0 • 1 := by
  rw [oneStepPolyEvolution_def, Finset.sum_range_succ']; simp [zero_pow]

/-- Explicit linear $s$-stage Taylor / Runge–Kutta evolution matrix
$G_h = \sum_{m=0}^s \frac{1}{m!} (\Delta t \, \hat{D}_h)^m$. -/
noncomputable def explicitRKPolyEvolution (s : ℕ) (Δt : ℝ) (D_hat : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  oneStepPolyEvolution s (fun m ↦ (m.factorial : ℝ)⁻¹) Δt D_hat

theorem explicitRKPolyEvolution_def (s : ℕ) (Δt : ℝ) (D_hat : Matrix ν ν ℝ) :
    explicitRKPolyEvolution s Δt D_hat =
      oneStepPolyEvolution s (fun m ↦ (m.factorial : ℝ)⁻¹) Δt D_hat := by rfl

@[simp, grind =] theorem explicitRKPolyEvolution_zero_stages (Δt : ℝ) (D_hat : Matrix ν ν ℝ) :
    explicitRKPolyEvolution 0 Δt D_hat = 1 := by
  simp [explicitRKPolyEvolution_def, oneStepPolyEvolution_def]

@[simp, grind =] theorem explicitRKPolyEvolution_zero_dt (s : ℕ) (D_hat : Matrix ν ν ℝ) :
    explicitRKPolyEvolution s 0 D_hat = 1 := by simp [explicitRKPolyEvolution_def]

/-- One-stage explicit Runge–Kutta coincides with forward Euler $I + \Delta t \, \hat{D}_h$. -/
theorem explicitRKPolyEvolution_one_stage (Δt : ℝ) (D_hat : Matrix ν ν ℝ) :
    explicitRKPolyEvolution 1 Δt D_hat = 1 + Δt • D_hat := by
  simp [explicitRKPolyEvolution_def, oneStepPolyEvolution_def, Finset.sum_range_succ]

/-- Lifted $k |\nu| \times k |\nu|$ block companion evolution matrix of a $k$-step linear
multistep method `M : LinearMultistep k` applied to $\partial_t u_h = \hat{D}_h u_h$. -/
noncomputable def multistepEvolutionMatrix {k : ℕ} (M : LinearMultistep k) (Δt : ℝ)
    (D_hat : Matrix ν ν ℝ) : Matrix (Fin k × ν) (Fin k × ν) ℝ :=
  Matrix.of fun p q ↦
    if (p.1 : ℕ) + 1 < k then
      if (q.1 : ℕ) = (p.1 : ℕ) + 1 then (1 : Matrix ν ν ℝ) p.2 q.2 else 0
    else
      ((M.alpha (Fin.last k) • (1 : Matrix ν ν ℝ) - (Δt * M.beta (Fin.last k)) • D_hat)⁻¹ *
        (-M.alpha (Fin.castSucc q.1) • (1 : Matrix ν ν ℝ) +
          (Δt * M.beta (Fin.castSucc q.1)) • D_hat)) p.2 q.2

theorem multistepEvolutionMatrix_def {k : ℕ} (M : LinearMultistep k) (Δt : ℝ)
    (D_hat : Matrix ν ν ℝ) : multistepEvolutionMatrix M Δt D_hat = Matrix.of fun p q ↦
      if (p.1 : ℕ) + 1 < k then
        if (q.1 : ℕ) = (p.1 : ℕ) + 1 then (1 : Matrix ν ν ℝ) p.2 q.2 else 0
      else
        ((M.alpha (Fin.last k) • (1 : Matrix ν ν ℝ) - (Δt * M.beta (Fin.last k)) • D_hat)⁻¹ *
          (-M.alpha (Fin.castSucc q.1) • (1 : Matrix ν ν ℝ) +
            (Δt * M.beta (Fin.castSucc q.1)) • D_hat)) p.2 q.2 := by rfl

/-- **Zero-step bridge to `LinearMultistep.companionMatrix`**: for normalized `M` ($\alpha_k = 1$)
at $\Delta t = 0$, `multistepEvolutionMatrix M 0 D_hat` reduces to $C_\rho \otimes I$. -/
theorem multistepEvolutionMatrix_zero_dt_apply {k : ℕ} {M : LinearMultistep k}
    (hM : M.IsNormalized) (D_hat : Matrix ν ν ℝ) (r s : Fin k) (i j : ν) :
    multistepEvolutionMatrix M 0 D_hat (r, i) (s, j) =
      M.companionMatrix r s * (1 : Matrix ν ν ℝ) i j := by
  rw [multistepEvolutionMatrix_def, Matrix.of_apply, LinearMultistep.companionMatrix_apply]
  split_ifs with hr hs <;> simp [LinearMultistep.isNormalized_iff.mp hM]

/-- **Lifted multistep evolution theorem**: when $\alpha_k I - \Delta t \beta_k \hat{D}_h$ is
invertible, any sequence $u$ satisfying the $k$-step update formula advances its lifted state by
`multistepEvolutionMatrix M Δt D_hat`. -/
theorem liftedMultistepState_succ_eq_mulVec {k : ℕ} (M : LinearMultistep k) {Δt : ℝ}
    {D_hat : Matrix ν ν ℝ}
    (hu : IsUnit (M.alpha (Fin.last k) • (1 : Matrix ν ν ℝ) -
      (Δt * M.beta (Fin.last k)) • D_hat))
    {u : ℕ → ν → ℝ} {n : ℕ}
    (hstep : ∑ j : Fin (k + 1),
      (M.alpha j • u (n + j) - (Δt * M.beta j) • (D_hat *ᵥ u (n + j))) = 0) :
    liftedMultistepState (k := k) u (n + 1) =
      multistepEvolutionMatrix M Δt D_hat *ᵥ liftedMultistepState (k := k) u n := by
  set L := M.alpha (Fin.last k) • (1 : Matrix ν ν ℝ) - (Δt * M.beta (Fin.last k)) • D_hat
  let B : Fin k → Matrix ν ν ℝ := fun s ↦
    -M.alpha (Fin.castSucc s) • (1 : Matrix ν ν ℝ) + (Δt * M.beta (Fin.castSucc s)) • D_hat
  have hdetL := L.isUnit_iff_isUnit_det.mp hu
  ext ⟨r, i⟩; rw [liftedMultistepState_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  by_cases hr : (r : ℕ) + 1 < k
  · let r1 : Fin k := ⟨(r : ℕ) + 1, hr⟩
    rw [Finset.sum_eq_single r1]
    · rw [Finset.sum_eq_single i]
      · simp only [multistepEvolutionMatrix_def, Matrix.of_apply, hr, ↓reduceIte, r1,
          Matrix.one_apply_eq, one_mul, liftedMultistepState_apply]
        rw [← Nat.add_assoc, Nat.add_right_comm]
      · intro j _ hj; simp [multistepEvolutionMatrix_def, hr, r1, Ne.symm hj]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro s _ hs; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (s : ℕ) ≠ (r : ℕ) + 1 := fun h ↦ hs (Fin.ext h)
      simp [multistepEvolutionMatrix_def, hr, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ r1))
  · have hlt : (r : ℕ) < k := r.isLt; have hnk : n + 1 + (r : ℕ) = n + k := by omega
    rw [Fin.sum_univ_castSucc] at hstep
    have hlead : L *ᵥ u (n + k) = ∑ s : Fin k, B s *ᵥ u (n + s) := by
      ext m; have hm := congr_fun hstep m
      simp only [Fin.val_castSucc, Fin.val_last, Pi.add_apply, Finset.sum_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, L, B, Matrix.sub_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec] at hm ⊢
      have hneg : (∑ s : Fin k, (-M.alpha (Fin.castSucc s) * u (n + s) m +
          Δt * M.beta (Fin.castSucc s) * (D_hat *ᵥ u (n + s)) m)) =
          -∑ s : Fin k, (M.alpha (Fin.castSucc s) * u (n + s) m -
            Δt * M.beta (Fin.castSucc s) * (D_hat *ᵥ u (n + s)) m) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hneg]; linear_combination hm
    have hsol : u (n + k) = ∑ s : Fin k, (L⁻¹ * B s) *ᵥ u (n + s) := by
      rw [← Matrix.one_mulVec (u (n + k)), ← Matrix.nonsing_inv_mul L hdetL,
        ← Matrix.mulVec_mulVec, hlead, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mulVec_mulVec _ _ _
    rw [hnk, congr_fun hsol i, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [multistepEvolutionMatrix_def, hr, L, B, Matrix.mulVec, dotProduct]

end FiniteNodePropagators
end OneStepAndMultistepEvolution
end DiscreteEvolution

end Papers.arxiv_2510_18772
