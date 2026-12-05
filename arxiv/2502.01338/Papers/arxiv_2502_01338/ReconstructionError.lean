module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Aslan, Tristan van Leeuwen, Allard
   Mosk, Palina Salanevich, "PtyGenography: using generative models for regularization of the
   phase retrieval problem", arXiv:2502.01338 (v1), https://arxiv.org/abs/2502.01338v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LipschitzQuotient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr

/-!
# Reconstruction Error Bounds and Bias Detection for Classical and Generative Inverse Problems

This module formalizes the inverse problem formulations, bi-Lipschitz distortion calculus,
reconstruction error bounds, and residual-based bias detection inequalities from Sections I, II,
II.A, and II.B of `arXiv:2502.01338v1`.

Given a measurement operator $\mathcal{A} : \mathbb{C}^n \to \mathbb{C}^m$, a generative prior
$\mathcal{G} : \mathbb{C}^k \to \mathbb{C}^n$, a ground-truth signal ${\bf f}_0 \in \mathbb{C}^n$,
and noisy observations ${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$, we compare:
1. the conventional least-squares estimator minimizing $\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2$, and
2. the generative least-squares estimator minimizing
   $\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|_2^2$ with reconstructed signal
   $\tilde{\bf f} = \mathcal{G}(\tilde{\bf z})$.

When $\mathcal{A}$, $\mathcal{G}$, and $\mathcal{A} \circ \mathcal{G}$ are symmetric bi-Lipschitz
maps (`BiLipschitzWith α α A`, `BiLipschitzWith β β G`, `BiLipschitzWith γ γ (A ∘ G)`), we prove
the step-by-step residual and latent-variable bounds leading to the reconstruction error estimates
$$\|\tilde{\bf f} - {\bf f}_0\|_2 \le 2\alpha \|\boldsymbol{\varepsilon}\|_2$$
for the conventional formulation and
$$\|\tilde{\bf f} - {\bf f}_0\|_2 \le
  (1 + 2\alpha\beta\gamma)\|\mathcal{G}({\bf z}_0) - {\bf f}_0\|_2 +
  2\beta\gamma \|\boldsymbol{\varepsilon}\|_2$$
for the generative formulation, together with the two-sided bias detection bounds
$$\alpha^{-1}(\tilde\rho - \sigma) \le \|\mathcal{G}(\tilde{\bf z}) - {\bf f}_0\|_2 \le
  \alpha(\tilde\rho + \sigma)$$
in terms of the observed residual
$\tilde\rho = \|\mathcal{A}(\mathcal{G}(\tilde{\bf z})) - {\bf y}\|_2$ and noise level
$\sigma = \|\boldsymbol{\varepsilon}\|_2$.

## Main declarations

- `Papers.arxiv_2502_01338.noisyMeasurement`: additive noise observation model
  ${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$.
- `Papers.arxiv_2502_01338.conventionalResidual`,
  `Papers.arxiv_2502_01338.conventionalObjective`,
  `Papers.arxiv_2502_01338.isMinOn_conventionalObjective_iff`: unsquared and squared conventional
  data-fidelity functionals and equivalence of their global minimizers.
- `Papers.arxiv_2502_01338.generativeResidual`,
  `Papers.arxiv_2502_01338.generativeObjective`,
  `Papers.arxiv_2502_01338.isMinOn_generativeObjective_iff`,
  `Papers.arxiv_2502_01338.generativeBias`,
  `Papers.arxiv_2502_01338.generativeBias_le`,
  `Papers.arxiv_2502_01338.generativeBias_eq_of_isMinOn`: unsquared and squared generative
  data-fidelity functionals, equivalence of their global minimizers, and infimal generative bias.
- `Papers.arxiv_2502_01338.biLipschitzWith_self_iff_norm_sub`,
  `Papers.arxiv_2502_01338.inv_mul_norm_sub_le_of_biLipschitzWith`,
  `Papers.arxiv_2502_01338.norm_sub_le_mul_of_biLipschitzWith`: normed-group specializations of
  symmetric bi-Lipschitz maps.
- `Papers.arxiv_2502_01338.conventional_residual_le_noise`,
  `Papers.arxiv_2502_01338.conventional_residual_lower_bound`,
  `Papers.arxiv_2502_01338.conventional_reconstruction_error_bound`,
  `Papers.arxiv_2502_01338.conventional_reconstruction_error_bound_sq`,
  `Papers.arxiv_2502_01338.conventional_reconstruction_error_bound_euclidean`: conventional
  error bound $\|\tilde{\bf f} - {\bf f}_0\|_2 \le 2\alpha \|\boldsymbol{\varepsilon}\|_2$ and its
  intermediate proof steps.
- `Papers.arxiv_2502_01338.generative_residual_le`,
  `Papers.arxiv_2502_01338.generative_latent_error_le_residual`,
  `Papers.arxiv_2502_01338.generative_latent_error_le`,
  `Papers.arxiv_2502_01338.generative_signal_error_le_of_latent`,
  `Papers.arxiv_2502_01338.generative_reconstruction_error_bound`,
  `Papers.arxiv_2502_01338.generative_reconstruction_error_bound_sq`,
  `Papers.arxiv_2502_01338.generative_reconstruction_error_bound_bias`,
  `Papers.arxiv_2502_01338.generative_reconstruction_error_bound_bias_sq`,
  `Papers.arxiv_2502_01338.generative_reconstruction_error_bound_euclidean`: generative
  reconstruction error bound and its three proof steps.
- `Papers.arxiv_2502_01338.generative_variance_term_lt_conventional`,
  `Papers.arxiv_2502_01338.generative_reconstruction_error_zero_bias`: variance-reduction
  comparison when $\beta\gamma < \alpha$ and zero-bias in-distribution specialization.
- `Papers.arxiv_2502_01338.defectSignal`,
  `Papers.arxiv_2502_01338.bias_lower_bound`,
  `Papers.arxiv_2502_01338.bias_upper_bound`,
  `Papers.arxiv_2502_01338.bias_detection_bounds`,
  `Papers.arxiv_2502_01338.bias_detection_bounds_euclidean`,
  `Papers.arxiv_2502_01338.bias_pos_of_residual_gt_noise`: defect model and two-sided residual
  bounds for detecting generative bias.

## Source correspondence

- `SampTA_PtyGenography.tex` (`arXiv:2502.01338v1`):
  - Equation (1) (`\label{eq: conventional}`, lines 100–102): `conventionalObjective`,
    `conventionalResidual`, `isMinOn_conventionalObjective_iff`.
  - Equation (2) (`\label{eq: generative}`, lines 113–115): `generativeObjective`,
    `generativeResidual`, `isMinOn_generativeObjective_iff`, `generativeBias`.
  - Section II bi-Lipschitz assumptions (`\label{method}`, lines 126–138):
    `biLipschitzWith_self_iff_norm_sub`, `inv_mul_norm_sub_le_of_biLipschitzWith`,
    `norm_sub_le_mul_of_biLipschitzWith`.
  - Section II.A Lemma 1 (`\label{sec: reconstruction error}`, lines 146–172):
    `conventional_residual_le_noise`, `conventional_residual_lower_bound`,
    `conventional_reconstruction_error_bound`, `conventional_reconstruction_error_bound_sq`,
    `conventional_reconstruction_error_bound_euclidean`.
  - Section II.A Lemma 2 (`\label{lem: generative bound}`, lines 174–208):
    `generative_residual_le`, `generative_latent_error_le_residual`, `generative_latent_error_le`,
    `generative_signal_error_le_of_latent`, `generative_reconstruction_error_bound`,
    `generative_reconstruction_error_bound_sq`, `generative_reconstruction_error_bound_bias`,
    `generative_reconstruction_error_bound_bias_sq`,
    `generative_reconstruction_error_bound_euclidean`.
  - Section II.A Remark 2 (lines 210–213): `generative_variance_term_lt_conventional`,
    `generative_reconstruction_error_zero_bias`.
  - Section II.B Bias detection (`\label{sec: bias}`, lines 215–223):
    `defectSignal`, `bias_lower_bound`, `bias_upper_bound`, `bias_detection_bounds`,
    `bias_detection_bounds_euclidean`, `bias_pos_of_residual_gt_noise`.

## Formalization Notes

None in Sections I, II.A, or II.B. See `README.md#formalization-notes` for a minor
proof-step note in Section II.C (Lemma 3).
-/

public section

namespace Papers.arxiv_2502_01338

open Function Set
open scoped NNReal

/-! ### Additive Noise Measurement Model and Classical / Generative Objectives -/

section MeasurementObjectives

variable {Z E F : Type*} [SeminormedAddCommGroup F]

/-- Additive noise measurement model ${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$
mapping a ground-truth signal `f₀` and noise vector `ε` to the observed measurement vector. -/
def noisyMeasurement (A : E → F) (f₀ : E) (ε : F) : F :=
  A f₀ + ε

/-- Definitional unfolding of `noisyMeasurement`. -/
theorem noisyMeasurement_def (A : E → F) (f₀ : E) (ε : F) :
    noisyMeasurement A f₀ ε = A f₀ + ε :=
  by rfl

/-- Pointwise evaluation of `noisyMeasurement`. -/
@[simp, grind =]
theorem noisyMeasurement_apply (A : E → F) (f₀ : E) (ε : F) :
    noisyMeasurement A f₀ ε = A f₀ + ε :=
  by rfl

/-- Difference between a forward evaluation `A f` and a noisy observation
`y = noisyMeasurement A f₀ ε`. -/
theorem sub_noisyMeasurement (A : E → F) (f f₀ : E) (ε : F) :
    A f - noisyMeasurement A f₀ ε = (A f - A f₀) - ε := by
  simp [noisyMeasurement, sub_sub]

/-- At the ground-truth signal `f₀`, the residual difference `A f₀ - noisyMeasurement A f₀ ε`
equals `-ε`. -/
theorem self_sub_noisyMeasurement (A : E → F) (f₀ : E) (ε : F) :
    A f₀ - noisyMeasurement A f₀ ε = -ε := by
  simp [noisyMeasurement]

/-- At the ground-truth signal `f₀`, the residual norm `‖A f₀ - noisyMeasurement A f₀ ε‖` equals
the noise norm `‖ε‖`. -/
theorem norm_self_sub_noisyMeasurement (A : E → F) (f₀ : E) (ε : F) :
    ‖A f₀ - noisyMeasurement A f₀ ε‖ = ‖ε‖ := by
  simp

/-- Unsquared data-fidelity residual $\|\mathcal{A}({\bf f}) - {\bf y}\|_2$ of the conventional
inverse problem formulation. -/
def conventionalResidual (A : E → F) (y : F) (f : E) : ℝ :=
  ‖A f - y‖

/-- Definitional unfolding of `conventionalResidual`. -/
theorem conventionalResidual_def (A : E → F) (y : F) (f : E) :
    conventionalResidual A y f = ‖A f - y‖ :=
  by rfl

/-- Pointwise evaluation of `conventionalResidual`. -/
@[simp, grind =]
theorem conventionalResidual_apply (A : E → F) (y : F) (f : E) :
    conventionalResidual A y f = ‖A f - y‖ :=
  by rfl

/-- Nonnegativity of `conventionalResidual`. -/
theorem conventionalResidual_nonneg (A : E → F) (y : F) (f : E) :
    0 ≤ conventionalResidual A y f :=
  norm_nonneg _

/-- Squared data-fidelity objective $\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2$ of the conventional
reconstruction problem. -/
def conventionalObjective (A : E → F) (y : F) (f : E) : ℝ :=
  ‖A f - y‖ ^ 2

/-- Definitional unfolding of `conventionalObjective`. -/
theorem conventionalObjective_def (A : E → F) (y : F) (f : E) :
    conventionalObjective A y f = ‖A f - y‖ ^ 2 :=
  by rfl

/-- Pointwise evaluation of `conventionalObjective`. -/
@[simp, grind =]
theorem conventionalObjective_apply (A : E → F) (y : F) (f : E) :
    conventionalObjective A y f = ‖A f - y‖ ^ 2 :=
  by rfl

/-- The squared conventional objective is the square of the conventional residual. -/
theorem conventionalObjective_eq_sq_residual (A : E → F) (y : F) (f : E) :
    conventionalObjective A y f = (conventionalResidual A y f) ^ 2 :=
  by rfl

/-- Global minimization of the squared conventional objective
$\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2$ on any subset `s` is equivalent to global minimization of
the unsquared residual $\|\mathcal{A}({\bf f}) - {\bf y}\|_2$ on `s`. -/
@[simp, grind =]
theorem isMinOn_conventionalObjective_iff {A : E → F} {y : F} {s : Set E} {fHat : E} :
    IsMinOn (conventionalObjective A y) s fHat ↔ IsMinOn (conventionalResidual A y) s fHat := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, conventionalObjective_apply,
    conventionalResidual_apply]
  refine forall₂_congr fun f _ ↦ ?_
  exact sq_le_sq.trans (by simp [abs_of_nonneg (norm_nonneg _)])

/-- Unsquared data-fidelity residual $\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|_2$ of the
generative inverse problem formulation. -/
def generativeResidual (A : E → F) (G : Z → E) (y : F) (z : Z) : ℝ :=
  ‖A (G z) - y‖

/-- Definitional unfolding of `generativeResidual`. -/
theorem generativeResidual_def (A : E → F) (G : Z → E) (y : F) (z : Z) :
    generativeResidual A G y z = ‖A (G z) - y‖ :=
  by rfl

/-- Pointwise evaluation of `generativeResidual`. -/
@[simp, grind =]
theorem generativeResidual_apply (A : E → F) (G : Z → E) (y : F) (z : Z) :
    generativeResidual A G y z = ‖A (G z) - y‖ :=
  by rfl

/-- The generative residual is the composition of `conventionalResidual A y` with `G`. -/
theorem generativeResidual_eq_comp (A : E → F) (G : Z → E) (y : F) (z : Z) :
    generativeResidual A G y z = conventionalResidual A y (G z) :=
  by rfl

/-- Squared data-fidelity objective $\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|_2^2$ of the
generative reconstruction problem. -/
def generativeObjective (A : E → F) (G : Z → E) (y : F) (z : Z) : ℝ :=
  ‖A (G z) - y‖ ^ 2

/-- Definitional unfolding of `generativeObjective`. -/
theorem generativeObjective_def (A : E → F) (G : Z → E) (y : F) (z : Z) :
    generativeObjective A G y z = ‖A (G z) - y‖ ^ 2 :=
  by rfl

/-- Pointwise evaluation of `generativeObjective`. -/
@[simp, grind =]
theorem generativeObjective_apply (A : E → F) (G : Z → E) (y : F) (z : Z) :
    generativeObjective A G y z = ‖A (G z) - y‖ ^ 2 :=
  by rfl

/-- The generative objective is the composition of `conventionalObjective A y` with `G`. -/
theorem generativeObjective_eq_comp (A : E → F) (G : Z → E) (y : F) (z : Z) :
    generativeObjective A G y z = conventionalObjective A y (G z) :=
  by rfl

/-- Global minimization of the squared generative objective
$\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|_2^2$ on any subset `s` is equivalent to global
minimization of the unsquared generative residual
$\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|_2$ on `s`. -/
@[simp, grind =]
theorem isMinOn_generativeObjective_iff {A : E → F} {G : Z → E} {y : F} {s : Set Z} {zHat : Z} :
    IsMinOn (generativeObjective A G y) s zHat ↔ IsMinOn (generativeResidual A G y) s zHat := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, generativeObjective_apply,
    generativeResidual_apply]
  refine forall₂_congr fun z _ ↦ ?_
  exact sq_le_sq.trans (by simp [abs_of_nonneg (norm_nonneg _)])

/-- For any global minimizer `fHat` of $\|\mathcal{A}({\bf f}) - {\bf y}\|$ and any candidate
signal `f`, when ${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$ we have
$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\| \le
\|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}_0)\| + \|\boldsymbol{\varepsilon}\|$. -/
theorem conventional_residual_le_add_noise {A : E → F} {f₀ fHat : E} {y ε : F}
    (hy : y = A f₀ + ε) (hfHat : IsMinOn (fun f ↦ ‖A f - y‖) univ fHat) (f : E) :
    ‖A fHat - y‖ ≤ ‖A f - A f₀‖ + ‖ε‖ := by
  have hmin : ‖A fHat - y‖ ≤ ‖A f - y‖ := isMinOn_univ_iff.mp hfHat f
  have htri : ‖A f - y‖ ≤ ‖A f - A f₀‖ + ‖ε‖ := by
    rw [hy, ← sub_sub]
    exact norm_sub_le (A f - A f₀) ε
  exact hmin.trans htri

/-- Residual upper bound at the ground truth ${\bf f} = {\bf f}_0$:
$\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\| \le \|\boldsymbol{\varepsilon}\|$ for any global
minimizer `fHat` of $\|\mathcal{A}({\bf f}) - {\bf y}\|$. -/
theorem conventional_residual_le_noise {A : E → F} {f₀ fHat : E} {y ε : F}
    (hy : y = A f₀ + ε) (hfHat : IsMinOn (fun f ↦ ‖A f - y‖) univ fHat) :
    ‖A fHat - y‖ ≤ ‖ε‖ := by
  simpa using conventional_residual_le_add_noise hy hfHat f₀

/-- When $\beta\gamma < \alpha$ and the noise vector $\boldsymbol{\varepsilon}$ has positive norm,
the variance term $2\beta\gamma \|\boldsymbol{\varepsilon}\|$ of the generative bound is strictly
smaller than the variance term $2\alpha \|\boldsymbol{\varepsilon}\|$ of the conventional bound. -/
theorem generative_variance_term_lt_conventional {α β γ : ℝ≥0} {ε : F}
    (hβγ : (β : ℝ) * (γ : ℝ) < (α : ℝ)) (hε : 0 < ‖ε‖) :
    2 * (β : ℝ) * (γ : ℝ) * ‖ε‖ < 2 * (α : ℝ) * ‖ε‖ := by
  nlinarith

end MeasurementObjectives

section GenerativeBiasDef

variable {Z E : Type*} [SeminormedAddCommGroup E]

/-- Infimal generative approximation bias $\inf_{{\bf z}} \|\mathcal{G}({\bf z}) - {\bf f}_0\|_2$
measuring the distance from a signal `f₀` to the range of the generative model `G`. -/
noncomputable def generativeBias (G : Z → E) (f₀ : E) : ℝ :=
  ⨅ z : Z, ‖G z - f₀‖

/-- Definitional unfolding of `generativeBias`. -/
theorem generativeBias_def (G : Z → E) (f₀ : E) :
    generativeBias G f₀ = ⨅ z : Z, ‖G z - f₀‖ :=
  by rfl

/-- Nonnegativity of `generativeBias`. -/
theorem generativeBias_nonneg (G : Z → E) (f₀ : E) :
    0 ≤ generativeBias G f₀ :=
  Real.iInf_nonneg fun _ ↦ norm_nonneg _

/-- The infimal generative bias is bounded above by the approximation error `‖G z - f₀‖` of any
latent vector `z`. -/
theorem generativeBias_le (G : Z → E) (f₀ : E) (z : Z) :
    generativeBias G f₀ ≤ ‖G z - f₀‖ :=
  ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ z

/-- Any global minimizer
${\bf z}_0 \in \mathrm{arg\,min}_{\bf z} \|\mathcal{G}({\bf z}) - {\bf f}_0\|$ attains the infimal
generative bias `generativeBias G f₀ = ‖G z₀ - f₀‖`. -/
theorem generativeBias_eq_of_isMinOn {G : Z → E} {f₀ : E} {z₀ : Z}
    (hz₀ : IsMinOn (fun z ↦ ‖G z - f₀‖) univ z₀) :
    generativeBias G f₀ = ‖G z₀ - f₀‖ := by
  have : Nonempty Z := ⟨z₀⟩
  have hbdd : BddBelow (range fun z : Z ↦ ‖G z - f₀‖) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · exact ciInf_le hbdd z₀
  · exact le_ciInf fun z ↦ isMinOn_univ_iff.mp hz₀ z

/-- Signal-plus-defect decomposition ${\bf f}_0 = \mathcal{G}({\bf z}_0) + \boldsymbol{\eta}$,
where $\mathcal{G}({\bf z}_0)$ is an ideal generative signal and $\boldsymbol{\eta}$ represents
signal imperfections or manufacturing defects. -/
def defectSignal (G : Z → E) (z₀ : Z) (η : E) : E :=
  G z₀ + η

/-- Definitional unfolding of `defectSignal`. -/
theorem defectSignal_def (G : Z → E) (z₀ : Z) (η : E) :
    defectSignal G z₀ η = G z₀ + η :=
  by rfl

/-- Pointwise evaluation of `defectSignal`. -/
@[simp, grind =]
theorem defectSignal_apply (G : Z → E) (z₀ : Z) (η : E) :
    defectSignal G z₀ η = G z₀ + η :=
  by rfl

/-- For a ground-truth signal ${\bf f}_0 = \mathcal{G}({\bf z}_0) + \boldsymbol{\eta}$, the
model-approximation deviation at ${\bf z}_0$ equals the defect norm $\|\boldsymbol{\eta}\|$. -/
theorem norm_gen_sub_defectSignal (G : Z → E) (z₀ : Z) (η : E) :
    ‖G z₀ - defectSignal G z₀ η‖ = ‖η‖ := by
  simp [defectSignal]

end GenerativeBiasDef

/-! ### Normed-Group Specializations of Symmetric Bi-Lipschitz Operators -/

section BiLipschitzNormed

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable {α : ℝ≥0} {A : E → F}

/-- On seminormed additive commutative groups, `BiLipschitzWith α α A` with `0 < α` is equivalent
to the two-sided norm inequality
$\alpha^{-1} \|{\bf f} - {\bf f}'\| \le \|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}')\| \le
\alpha \|{\bf f} - {\bf f}'\|$. -/
theorem biLipschitzWith_self_iff_norm_sub (hα : 0 < α) :
    BiLipschitzWith α α A ↔
      ∀ f f' : E, (α : ℝ)⁻¹ * ‖f - f'‖ ≤ ‖A f - A f'‖ ∧ ‖A f - A f'‖ ≤ (α : ℝ) * ‖f - f'‖ := by
  simp_rw [biLipschitzWith_self_iff_dist hα, dist_eq_norm]

/-- Lower norm-distortion bound $\alpha^{-1} \|{\bf f} - {\bf f}'\| \le
\|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}')\|$ for an $(\alpha, \alpha)$-bi-Lipschitz map with
`0 < α`. -/
theorem inv_mul_norm_sub_le_of_biLipschitzWith (hA : BiLipschitzWith α α A) (hα : 0 < α)
    (f f' : E) : (α : ℝ)⁻¹ * ‖f - f'‖ ≤ ‖A f - A f'‖ := by
  simpa only [dist_eq_norm] using hA.inv_mul_dist_le hα f f'

/-- Upper norm-distortion bound $\|{\bf f} - {\bf f}'\| \le
\alpha \|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}')\|$ in multiplied form for an
$(\alpha, \alpha)$-bi-Lipschitz map. -/
theorem norm_sub_le_mul_norm_sub_of_biLipschitzWith (hA : BiLipschitzWith α α A) (f f' : E) :
    ‖f - f'‖ ≤ (α : ℝ) * ‖A f - A f'‖ := by
  simpa only [dist_eq_norm] using (biLipschitzWith_iff_dist.mp hA f f').1

/-- Upper Lipschitz bound $\|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}')\| \le
\alpha \|{\bf f} - {\bf f}'\|$ for an $(\alpha, \alpha)$-bi-Lipschitz map. -/
theorem norm_sub_le_mul_of_biLipschitzWith (hA : BiLipschitzWith α α A) (f f' : E) :
    ‖A f - A f'‖ ≤ (α : ℝ) * ‖f - f'‖ := by
  simpa only [dist_eq_norm] using hA.dist_le_mul f f'

end BiLipschitzNormed

/-! ### Section II.A: Characterizing the Reconstruction Error (Lemma 1 and Lemma 2) -/

section ConventionalReconstructionError

variable {Z E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Reverse-triangle and bi-Lipschitz lower bound on the conventional residual:
$\alpha^{-1} \|\tilde{\bf f} - {\bf f}_0\| - \|\boldsymbol{\varepsilon}\| \le
\|\mathcal{A}(\tilde{\bf f}) - {\bf y}\|$. -/
theorem conventional_residual_lower_bound {α : ℝ≥0} {A : E → F} {f₀ fHat : E} {y ε : F}
    (hA : BiLipschitzWith α α A) (hα : 0 < α) (hy : y = A f₀ + ε) :
    (α : ℝ)⁻¹ * ‖fHat - f₀‖ - ‖ε‖ ≤ ‖A fHat - y‖ := by
  have h1 : (α : ℝ)⁻¹ * ‖fHat - f₀‖ ≤ ‖A fHat - A f₀‖ :=
    inv_mul_norm_sub_le_of_biLipschitzWith hA hα fHat f₀
  have h2 : ‖A fHat - A f₀‖ - ‖ε‖ ≤ ‖A fHat - y‖ := by
    rw [hy, ← sub_sub]
    exact norm_sub_norm_le (A fHat - A f₀) ε
  linarith

/-- Scaled reconstruction error bound for the conventional formulation:
$\alpha^{-1} \|\tilde{\bf f} - {\bf f}_0\| \le 2 \|\boldsymbol{\varepsilon}\|$. -/
theorem conventional_inv_mul_error_le_two_noise {α : ℝ≥0} {A : E → F} {f₀ fHat : E} {y ε : F}
    (hA : BiLipschitzWith α α A) (hα : 0 < α) (hy : y = A f₀ + ε)
    (hfHat : IsMinOn (fun f ↦ ‖A f - y‖) univ fHat) :
    (α : ℝ)⁻¹ * ‖fHat - f₀‖ ≤ 2 * ‖ε‖ := by
  have hup := conventional_residual_le_noise hy hfHat
  have hlo := conventional_residual_lower_bound hA hα (fHat := fHat) hy
  linarith

/-- Reconstruction error bound for the conventional inverse problem formulation: if
$\mathcal{A}$ is $(\alpha, \alpha)$-bi-Lipschitz, ${\bf y} = \mathcal{A}({\bf f}_0) +
\boldsymbol{\varepsilon}$, and `fHat` minimizes $\|\mathcal{A}({\bf f}) - {\bf y}\|$, then
$\|\tilde{\bf f} - {\bf f}_0\| \le 2\alpha \|\boldsymbol{\varepsilon}\|$. -/
theorem conventional_reconstruction_error_bound {α : ℝ≥0} {A : E → F} {f₀ fHat : E} {y ε : F}
    (hA : BiLipschitzWith α α A) (hy : y = A f₀ + ε)
    (hfHat : IsMinOn (fun f ↦ ‖A f - y‖) univ fHat) :
    ‖fHat - f₀‖ ≤ 2 * (α : ℝ) * ‖ε‖ := by
  have hup : ‖A fHat - y‖ ≤ ‖ε‖ := conventional_residual_le_noise hy hfHat
  have htri : ‖A fHat - A f₀‖ ≤ ‖A fHat - y‖ + ‖ε‖ := by
    have h2 : ‖A fHat - A f₀‖ - ‖ε‖ ≤ ‖A fHat - y‖ := by
      rw [hy, ← sub_sub]
      exact norm_sub_norm_le (A fHat - A f₀) ε
    linarith
  have hbilip : ‖fHat - f₀‖ ≤ (α : ℝ) * ‖A fHat - A f₀‖ :=
    norm_sub_le_mul_norm_sub_of_biLipschitzWith hA fHat f₀
  have hα_nonneg : (0 : ℝ) ≤ α := NNReal.coe_nonneg α
  calc
    ‖fHat - f₀‖ ≤ (α : ℝ) * ‖A fHat - A f₀‖ := hbilip
    _ ≤ (α : ℝ) * (‖A fHat - y‖ + ‖ε‖) := mul_le_mul_of_nonneg_left htri hα_nonneg
    _ ≤ (α : ℝ) * (‖ε‖ + ‖ε‖) := by gcongr
    _ = 2 * (α : ℝ) * ‖ε‖ := by ring

/-- Squared-objective reconstruction error bound for the conventional formulation: any global
minimizer `fHat` of the conventional squared objective $\|\mathcal{A}({\bf f}) - {\bf y}\|_2^2$
satisfies $\|\tilde{\bf f} - {\bf f}_0\| \le 2\alpha \|\boldsymbol{\varepsilon}\|$. -/
theorem conventional_reconstruction_error_bound_sq {α : ℝ≥0} {A : E → F} {f₀ fHat : E} {y ε : F}
    (hA : BiLipschitzWith α α A) (hy : y = A f₀ + ε)
    (hfHat : IsMinOn (conventionalObjective A y) univ fHat) :
    ‖fHat - f₀‖ ≤ 2 * (α : ℝ) * ‖ε‖ :=
  conventional_reconstruction_error_bound hA hy (isMinOn_conventionalObjective_iff.mp hfHat)

/-- Concrete specialization of the conventional reconstruction error bound to Euclidean spaces
$\mathcal{A} : \mathbb{C}^n \to \mathbb{C}^m$ (`EuclideanSpace ℂ (Fin n) →
EuclideanSpace ℂ (Fin m)`). -/
theorem conventional_reconstruction_error_bound_euclidean {n m : ℕ} {α : ℝ≥0}
    {A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {f₀ fHat : EuclideanSpace ℂ (Fin n)} {y ε : EuclideanSpace ℂ (Fin m)}
    (hA : BiLipschitzWith α α A) (hy : y = A f₀ + ε)
    (hfHat : IsMinOn (fun f ↦ ‖A f - y‖) univ fHat) :
    ‖fHat - f₀‖ ≤ 2 * (α : ℝ) * ‖ε‖ :=
  conventional_reconstruction_error_bound hA hy hfHat

/-- Residual upper bound for the generative inverse problem formulation: for any global minimizer
`zHat` of $\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|$ and any reference latent vector
${\bf z}_0$,
$\|\mathcal{A}(\mathcal{G}(\tilde{\bf z})) - {\bf y}\| \le
\alpha \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + \|\boldsymbol{\varepsilon}\|$. -/
theorem generative_residual_le {α : ℝ≥0} {A : E → F} {G : Z → E} {f₀ : E} {z₀ zHat : Z} {y ε : F}
    (hA : BiLipschitzWith α α A) (hy : y = A f₀ + ε)
    (hzHat : IsMinOn (fun z ↦ ‖A (G z) - y‖) univ zHat) :
    ‖A (G zHat) - y‖ ≤ (α : ℝ) * ‖G z₀ - f₀‖ + ‖ε‖ := by
  have hmin : ‖A (G zHat) - y‖ ≤ ‖A (G z₀) - y‖ := isMinOn_univ_iff.mp hzHat z₀
  have htri : ‖A (G z₀) - y‖ ≤ ‖A (G z₀) - A f₀‖ + ‖ε‖ := by
    rw [hy, ← sub_sub]
    exact norm_sub_le (A (G z₀) - A f₀) ε
  have hlip : ‖A (G z₀) - A f₀‖ ≤ (α : ℝ) * ‖G z₀ - f₀‖ :=
    norm_sub_le_mul_of_biLipschitzWith hA (G z₀) f₀
  linarith

end ConventionalReconstructionError

section GenerativeLatentSignalBound

variable {Z E : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup E]

/-- Triangle inequality and Lipschitz bound for $\mathcal{G}$ relating signal error
$\|\tilde{\bf f} - {\bf f}_0\|$ with $\tilde{\bf f} = \mathcal{G}(\tilde{\bf z})$ to latent error
$\|\tilde{\bf z} - {\bf z}_0\|$:
$\|\tilde{\bf f} - {\bf f}_0\| \le
\beta \|\tilde{\bf z} - {\bf z}_0\| + \|\mathcal{G}({\bf z}_0) - {\bf f}_0\|$. -/
theorem generative_signal_error_le_of_latent {β : ℝ≥0} {G : Z → E} {f₀ fHat : E} {z₀ zHat : Z}
    (hG : BiLipschitzWith β β G) (hfHat : fHat = G zHat) :
    ‖fHat - f₀‖ ≤ (β : ℝ) * ‖zHat - z₀‖ + ‖G z₀ - f₀‖ := by
  rw [hfHat]
  calc
    ‖G zHat - f₀‖ ≤ ‖G zHat - G z₀‖ + ‖G z₀ - f₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub (G zHat) (G z₀) f₀
    _ ≤ (β : ℝ) * ‖zHat - z₀‖ + ‖G z₀ - f₀‖ := by
      gcongr
      exact norm_sub_le_mul_of_biLipschitzWith hG zHat z₀

end GenerativeLatentSignalBound

section GenerativeReconstructionError

variable {Z E F : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F]

/-- Reverse-triangle and bi-Lipschitz lower bound on the generative residual in terms of the
latent distance $\|\tilde{\bf z} - {\bf z}_0\|$:
$\gamma^{-1} \|\tilde{\bf z} - {\bf z}_0\| \le
\|\mathcal{A}(\mathcal{G}(\tilde{\bf z})) - {\bf y}\| +
\alpha \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + \|\boldsymbol{\varepsilon}\|$. -/
theorem generative_latent_error_le_residual {α γ : ℝ≥0} {A : E → F} {G : Z → E} {f₀ : E}
    {z₀ zHat : Z} {y ε : F} (hA : BiLipschitzWith α α A) (hAG : BiLipschitzWith γ γ (A ∘ G))
    (hγ : 0 < γ) (hy : y = A f₀ + ε) :
    (γ : ℝ)⁻¹ * ‖zHat - z₀‖ ≤ ‖A (G zHat) - y‖ + (α : ℝ) * ‖G z₀ - f₀‖ + ‖ε‖ := by
  have h1 : (γ : ℝ)⁻¹ * ‖zHat - z₀‖ ≤ ‖A (G zHat) - A (G z₀)‖ :=
    inv_mul_norm_sub_le_of_biLipschitzWith hAG hγ zHat z₀
  have hsplit : A (G zHat) - A (G z₀) = (A (G zHat) - y) + (A f₀ - A (G z₀)) + ε := by
    rw [hy]
    abel
  have h2 : ‖A (G zHat) - A (G z₀)‖ ≤ ‖A (G zHat) - y‖ + ‖A (G z₀) - A f₀‖ + ‖ε‖ := by
    calc
      ‖A (G zHat) - A (G z₀)‖ = ‖(A (G zHat) - y) + (A f₀ - A (G z₀)) + ε‖ := by rw [hsplit]
      _ ≤ ‖(A (G zHat) - y) + (A f₀ - A (G z₀))‖ + ‖ε‖ := norm_add_le _ _
      _ ≤ ‖A (G zHat) - y‖ + ‖A f₀ - A (G z₀)‖ + ‖ε‖ := by
        linarith [norm_add_le (A (G zHat) - y) (A f₀ - A (G z₀))]
      _ = ‖A (G zHat) - y‖ + ‖A (G z₀) - A f₀‖ + ‖ε‖ := by rw [norm_sub_rev (A f₀) (A (G z₀))]
  have h3 : ‖A (G z₀) - A f₀‖ ≤ (α : ℝ) * ‖G z₀ - f₀‖ :=
    norm_sub_le_mul_of_biLipschitzWith hA (G z₀) f₀
  linarith

/-- Combined latent-space error bound for the generative estimator:
$\|\tilde{\bf z} - {\bf z}_0\| \le
2\alpha\gamma \|\mathcal{G}({\bf z}_0) - {\bf f}_0\| + 2\gamma \|\boldsymbol{\varepsilon}\|$. -/
theorem generative_latent_error_le {α γ : ℝ≥0} {A : E → F} {G : Z → E} {f₀ : E}
    {z₀ zHat : Z} {y ε : F} (hA : BiLipschitzWith α α A) (hAG : BiLipschitzWith γ γ (A ∘ G))
    (hy : y = A f₀ + ε) (hzHat : IsMinOn (fun z ↦ ‖A (G z) - y‖) univ zHat) :
    ‖zHat - z₀‖ ≤ 2 * (α : ℝ) * (γ : ℝ) * ‖G z₀ - f₀‖ + 2 * (γ : ℝ) * ‖ε‖ := by
  have hres : ‖A (G zHat) - y‖ ≤ (α : ℝ) * ‖G z₀ - f₀‖ + ‖ε‖ :=
    generative_residual_le hA hy hzHat
  have hsplit : A (G zHat) - A (G z₀) = (A (G zHat) - y) + (A f₀ - A (G z₀)) + ε := by
    rw [hy]
    abel
  have h2 : ‖A (G zHat) - A (G z₀)‖ ≤ ‖A (G zHat) - y‖ + ‖A (G z₀) - A f₀‖ + ‖ε‖ := by
    calc
      ‖A (G zHat) - A (G z₀)‖ = ‖(A (G zHat) - y) + (A f₀ - A (G z₀)) + ε‖ := by rw [hsplit]
      _ ≤ ‖(A (G zHat) - y) + (A f₀ - A (G z₀))‖ + ‖ε‖ := norm_add_le _ _
      _ ≤ ‖A (G zHat) - y‖ + ‖A f₀ - A (G z₀)‖ + ‖ε‖ := by
        linarith [norm_add_le (A (G zHat) - y) (A f₀ - A (G z₀))]
      _ = ‖A (G zHat) - y‖ + ‖A (G z₀) - A f₀‖ + ‖ε‖ := by rw [norm_sub_rev (A f₀) (A (G z₀))]
  have h3 : ‖A (G z₀) - A f₀‖ ≤ (α : ℝ) * ‖G z₀ - f₀‖ :=
    norm_sub_le_mul_of_biLipschitzWith hA (G z₀) f₀
  have hAG_up : ‖zHat - z₀‖ ≤ (γ : ℝ) * ‖A (G zHat) - A (G z₀)‖ :=
    norm_sub_le_mul_norm_sub_of_biLipschitzWith hAG zHat z₀
  have hsum : ‖A (G zHat) - A (G z₀)‖ ≤ 2 * (α : ℝ) * ‖G z₀ - f₀‖ + 2 * ‖ε‖ := by linarith
  have hγ_nonneg : (0 : ℝ) ≤ γ := NNReal.coe_nonneg γ
  calc
    ‖zHat - z₀‖ ≤ (γ : ℝ) * ‖A (G zHat) - A (G z₀)‖ := hAG_up
    _ ≤ (γ : ℝ) * (2 * (α : ℝ) * ‖G z₀ - f₀‖ + 2 * ‖ε‖) :=
      mul_le_mul_of_nonneg_left hsum hγ_nonneg
    _ = 2 * (α : ℝ) * (γ : ℝ) * ‖G z₀ - f₀‖ + 2 * (γ : ℝ) * ‖ε‖ := by ring

/-- Reconstruction error bound for the generative inverse problem formulation: if $\mathcal{A}$,
$\mathcal{G}$, and $\mathcal{A} \circ \mathcal{G}$ are symmetric bi-Lipschitz with constants
$\alpha, \beta, \gamma$, ${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$,
`zHat` minimizes $\|\mathcal{A}(\mathcal{G}({\bf z})) - {\bf y}\|$, and
`fHat = G zHat`, then for any reference latent vector ${\bf z}_0$,
$\|\tilde{\bf f} - {\bf f}_0\| \le
(1 + 2\alpha\beta\gamma)\|\mathcal{G}({\bf z}_0) - {\bf f}_0\| +
2\beta\gamma \|\boldsymbol{\varepsilon}\|$. -/
theorem generative_reconstruction_error_bound {α β γ : ℝ≥0} {A : E → F} {G : Z → E}
    {f₀ fHat : E} {z₀ zHat : Z} {y ε : F} (hA : BiLipschitzWith α α A)
    (hG : BiLipschitzWith β β G) (hAG : BiLipschitzWith γ γ (A ∘ G)) (hy : y = A f₀ + ε)
    (hzHat : IsMinOn (fun z ↦ ‖A (G z) - y‖) univ zHat) (hfHat : fHat = G zHat) :
    ‖fHat - f₀‖ ≤
      (1 + 2 * (α : ℝ) * (β : ℝ) * (γ : ℝ)) * ‖G z₀ - f₀‖ +
        2 * (β : ℝ) * (γ : ℝ) * ‖ε‖ := by
  have hstep3 := generative_signal_error_le_of_latent hG (f₀ := f₀) (z₀ := z₀) hfHat
  have hstep2 := generative_latent_error_le hA hAG (z₀ := z₀) hy hzHat
  have hβ_nonneg : (0 : ℝ) ≤ β := NNReal.coe_nonneg β
  calc
    ‖fHat - f₀‖ ≤ (β : ℝ) * ‖zHat - z₀‖ + ‖G z₀ - f₀‖ := hstep3
    _ ≤ (β : ℝ) * (2 * (α : ℝ) * (γ : ℝ) * ‖G z₀ - f₀‖ + 2 * (γ : ℝ) * ‖ε‖) +
          ‖G z₀ - f₀‖ := by gcongr
    _ = (1 + 2 * (α : ℝ) * (β : ℝ) * (γ : ℝ)) * ‖G z₀ - f₀‖ +
          2 * (β : ℝ) * (γ : ℝ) * ‖ε‖ := by ring

/-- Squared-objective reconstruction error bound for the generative formulation: any global
minimizer `zHat` of the generative squared objective $\|\mathcal{A}(\mathcal{G}({\bf z})) -
{\bf y}\|_2^2$ with $\tilde{\bf f} = \mathcal{G}(\tilde{\bf z})$ satisfies
$\|\tilde{\bf f} - {\bf f}_0\| \le
(1 + 2\alpha\beta\gamma)\|\mathcal{G}({\bf z}_0) - {\bf f}_0\| +
2\beta\gamma \|\boldsymbol{\varepsilon}\|$. -/
theorem generative_reconstruction_error_bound_sq {α β γ : ℝ≥0} {A : E → F} {G : Z → E}
    {f₀ fHat : E} {z₀ zHat : Z} {y ε : F} (hA : BiLipschitzWith α α A)
    (hG : BiLipschitzWith β β G) (hAG : BiLipschitzWith γ γ (A ∘ G)) (hy : y = A f₀ + ε)
    (hzHat : IsMinOn (generativeObjective A G y) univ zHat) (hfHat : fHat = G zHat) :
    ‖fHat - f₀‖ ≤
      (1 + 2 * (α : ℝ) * (β : ℝ) * (γ : ℝ)) * ‖G z₀ - f₀‖ +
        2 * (β : ℝ) * (γ : ℝ) * ‖ε‖ :=
  generative_reconstruction_error_bound hA hG hAG hy
    (isMinOn_generativeObjective_iff.mp hzHat) hfHat

/-- When ${\bf z}_0 \in \mathrm{arg\,min}_{\bf z} \|\mathcal{G}({\bf z}) - {\bf f}_0\|$ is a
best-approximating latent vector, the generative reconstruction error is bounded directly in terms
of the infimal bias `generativeBias G f₀`:
$\|\tilde{\bf f} - {\bf f}_0\| \le
(1 + 2\alpha\beta\gamma)\inf_{\bf z} \|\mathcal{G}({\bf z}) - {\bf f}_0\| +
2\beta\gamma \|\boldsymbol{\varepsilon}\|$. -/
theorem generative_reconstruction_error_bound_bias {α β γ : ℝ≥0} {A : E → F} {G : Z → E}
    {f₀ fHat : E} {z₀ zHat : Z} {y ε : F} (hA : BiLipschitzWith α α A)
    (hG : BiLipschitzWith β β G) (hAG : BiLipschitzWith γ γ (A ∘ G)) (hy : y = A f₀ + ε)
    (hzHat : IsMinOn (fun z ↦ ‖A (G z) - y‖) univ zHat) (hfHat : fHat = G zHat)
    (hz₀ : IsMinOn (fun z ↦ ‖G z - f₀‖) univ z₀) :
    ‖fHat - f₀‖ ≤
      (1 + 2 * (α : ℝ) * (β : ℝ) * (γ : ℝ)) * generativeBias G f₀ +
        2 * (β : ℝ) * (γ : ℝ) * ‖ε‖ := by
  rw [generativeBias_eq_of_isMinOn hz₀]
  exact generative_reconstruction_error_bound hA hG hAG hy hzHat hfHat

/-- Squared-objective and infimal-bias form of the generative reconstruction error bound. -/
theorem generative_reconstruction_error_bound_bias_sq {α β γ : ℝ≥0} {A : E → F} {G : Z → E}
    {f₀ fHat : E} {z₀ zHat : Z} {y ε : F} (hA : BiLipschitzWith α α A)
    (hG : BiLipschitzWith β β G) (hAG : BiLipschitzWith γ γ (A ∘ G)) (hy : y = A f₀ + ε)
    (hzHat : IsMinOn (generativeObjective A G y) univ zHat) (hfHat : fHat = G zHat)
    (hz₀ : IsMinOn (fun z ↦ ‖G z - f₀‖) univ z₀) :
    ‖fHat - f₀‖ ≤
      (1 + 2 * (α : ℝ) * (β : ℝ) * (γ : ℝ)) * generativeBias G f₀ +
        2 * (β : ℝ) * (γ : ℝ) * ‖ε‖ :=
  generative_reconstruction_error_bound_bias hA hG hAG hy
    (isMinOn_generativeObjective_iff.mp hzHat) hfHat hz₀

/-- Concrete specialization of the generative reconstruction error bound to the Euclidean spaces
$\mathcal{G} : \mathbb{C}^k \to \mathbb{C}^n$ and $\mathcal{A} : \mathbb{C}^n \to \mathbb{C}^m$. -/
theorem generative_reconstruction_error_bound_euclidean {k n m : ℕ} {α β γ : ℝ≥0}
    {A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n)}
    {f₀ fHat : EuclideanSpace ℂ (Fin n)} {z₀ zHat : EuclideanSpace ℂ (Fin k)}
    {y ε : EuclideanSpace ℂ (Fin m)} (hA : BiLipschitzWith α α A) (hG : BiLipschitzWith β β G)
    (hAG : BiLipschitzWith γ γ (A ∘ G)) (hy : y = A f₀ + ε)
    (hzHat : IsMinOn (fun z ↦ ‖A (G z) - y‖) univ zHat) (hfHat : fHat = G zHat) :
    ‖fHat - f₀‖ ≤
      (1 + 2 * (α : ℝ) * (β : ℝ) * (γ : ℝ)) * ‖G z₀ - f₀‖ +
        2 * (β : ℝ) * (γ : ℝ) * ‖ε‖ :=
  generative_reconstruction_error_bound hA hG hAG hy hzHat hfHat

/-! ### Section II.A Remark 2: Noise Amplification Comparison and In-Distribution Recovery -/

/-- In-distribution specialization of the generative error bound: when the ground-truth signal fits
the generative model exactly (${\bf f}_0 = \mathcal{G}({\bf z}_0)$), the bias term vanishes and
$\|\tilde{\bf f} - {\bf f}_0\| \le 2\beta\gamma \|\boldsymbol{\varepsilon}\|$. -/
theorem generative_reconstruction_error_zero_bias {α β γ : ℝ≥0} {A : E → F} {G : Z → E}
    {f₀ fHat : E} {z₀ zHat : Z} {y ε : F} (hA : BiLipschitzWith α α A)
    (hG : BiLipschitzWith β β G) (hAG : BiLipschitzWith γ γ (A ∘ G)) (hy : y = A f₀ + ε)
    (hzHat : IsMinOn (fun z ↦ ‖A (G z) - y‖) univ zHat) (hfHat : fHat = G zHat)
    (hfit : f₀ = G z₀) :
    ‖fHat - f₀‖ ≤ 2 * (β : ℝ) * (γ : ℝ) * ‖ε‖ := by
  have h := generative_reconstruction_error_bound hA hG hAG (z₀ := z₀) hy hzHat hfHat
  rw [← hfit, sub_self, norm_zero, mul_zero, zero_add] at h
  exact h

end GenerativeReconstructionError

/-! ### Section II.B: Detecting Bias -/

section DetectingBias

variable {Z E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Lower bound for the reconstruction bias $\|\mathcal{G}(\tilde{\bf z}) - {\bf f}_0\|$ in terms
of the residual $\tilde\rho = \|\mathcal{A}(\mathcal{G}(\tilde{\bf z})) - {\bf y}\|$ and the noise
level $\sigma = \|\boldsymbol{\varepsilon}\|$:
$\alpha^{-1}(\tilde\rho - \sigma) \le \|\mathcal{G}(\tilde{\bf z}) - {\bf f}_0\|$. -/
theorem bias_lower_bound {α : ℝ≥0} {A : E → F} {G : Z → E} {f₀ : E} {zHat : Z} {y ε : F}
    (hA : BiLipschitzWith α α A) (hα : 0 < α) (hy : y = A f₀ + ε) :
    (α : ℝ)⁻¹ * (‖A (G zHat) - y‖ - ‖ε‖) ≤ ‖G zHat - f₀‖ := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have htri : ‖A (G zHat) - y‖ - ‖ε‖ ≤ ‖A (G zHat) - A f₀‖ := by
    have h1 : ‖A (G zHat) - y‖ ≤ ‖A (G zHat) - A f₀‖ + ‖ε‖ := by
      rw [hy, ← sub_sub]
      exact norm_sub_le (A (G zHat) - A f₀) ε
    linarith
  have hlip : ‖A (G zHat) - A f₀‖ ≤ (α : ℝ) * ‖G zHat - f₀‖ :=
    norm_sub_le_mul_of_biLipschitzWith hA (G zHat) f₀
  have hcomb : ‖A (G zHat) - y‖ - ‖ε‖ ≤ (α : ℝ) * ‖G zHat - f₀‖ := htri.trans hlip
  exact (inv_mul_le_iff₀ hα').mpr hcomb

/-- Upper bound for the reconstruction bias $\|\mathcal{G}(\tilde{\bf z}) - {\bf f}_0\|$ in terms
of the residual $\tilde\rho = \|\mathcal{A}(\mathcal{G}(\tilde{\bf z})) - {\bf y}\|$ and the noise
level $\sigma = \|\boldsymbol{\varepsilon}\|$:
$\|\mathcal{G}(\tilde{\bf z}) - {\bf f}_0\| \le \alpha(\tilde\rho + \sigma)$. -/
theorem bias_upper_bound {α : ℝ≥0} {A : E → F} {G : Z → E} {f₀ : E} {zHat : Z} {y ε : F}
    (hA : BiLipschitzWith α α A) (hy : y = A f₀ + ε) :
    ‖G zHat - f₀‖ ≤ (α : ℝ) * (‖A (G zHat) - y‖ + ‖ε‖) := by
  have hbilip : ‖G zHat - f₀‖ ≤ (α : ℝ) * ‖A (G zHat) - A f₀‖ :=
    norm_sub_le_mul_norm_sub_of_biLipschitzWith hA (G zHat) f₀
  have htri : ‖A (G zHat) - A f₀‖ ≤ ‖A (G zHat) - y‖ + ‖ε‖ := by
    have h1 : ‖A (G zHat) - A f₀‖ - ‖ε‖ ≤ ‖A (G zHat) - y‖ := by
      rw [hy, ← sub_sub]
      exact norm_sub_norm_le (A (G zHat) - A f₀) ε
    linarith
  exact hbilip.trans (mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg α))

/-- Two-sided bias detection inequality in terms of the residual
$\tilde\rho = \|\mathcal{A}(\mathcal{G}(\tilde{\bf z})) - {\bf y}\|$ and noise level
$\sigma = \|\boldsymbol{\varepsilon}\|$:
$\alpha^{-1}(\tilde\rho - \sigma) \le \|\mathcal{G}(\tilde{\bf z}) - {\bf f}_0\| \le
\alpha(\tilde\rho + \sigma)$. -/
theorem bias_detection_bounds {α : ℝ≥0} {A : E → F} {G : Z → E} {f₀ : E} {zHat : Z} {y ε : F}
    (hA : BiLipschitzWith α α A) (hα : 0 < α) (hy : y = A f₀ + ε) {rhoHat σ : ℝ}
    (hrho : rhoHat = ‖A (G zHat) - y‖) (hσ : σ = ‖ε‖) :
    (α : ℝ)⁻¹ * (rhoHat - σ) ≤ ‖G zHat - f₀‖ ∧ ‖G zHat - f₀‖ ≤ (α : ℝ) * (rhoHat + σ) := by
  subst hrho hσ
  exact ⟨bias_lower_bound hA hα hy, bias_upper_bound hA hy⟩

/-- Concrete specialization of the two-sided bias detection inequality to Euclidean spaces
$\mathcal{G} : \mathbb{C}^k \to \mathbb{C}^n$ and $\mathcal{A} : \mathbb{C}^n \to \mathbb{C}^m$. -/
theorem bias_detection_bounds_euclidean {k n m : ℕ} {α : ℝ≥0}
    {A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin n)}
    {f₀ : EuclideanSpace ℂ (Fin n)} {zHat : EuclideanSpace ℂ (Fin k)}
    {y ε : EuclideanSpace ℂ (Fin m)} (hA : BiLipschitzWith α α A) (hα : 0 < α)
    (hy : y = A f₀ + ε) :
    (α : ℝ)⁻¹ * (‖A (G zHat) - y‖ - ‖ε‖) ≤ ‖G zHat - f₀‖ ∧
      ‖G zHat - f₀‖ ≤ (α : ℝ) * (‖A (G zHat) - y‖ + ‖ε‖) :=
  bias_detection_bounds hA hα hy rfl rfl

/-- Defect detection certificate: whenever the observed residual
$\tilde\rho = \|\mathcal{A}(\mathcal{G}(\tilde{\bf z})) - {\bf y}\|$ strictly exceeds the noise
level $\sigma = \|\boldsymbol{\varepsilon}\|$, the reconstruction bias
$\|\mathcal{G}(\tilde{\bf z}) - {\bf f}_0\|$ is strictly positive. -/
theorem bias_pos_of_residual_gt_noise {α : ℝ≥0} {A : E → F} {G : Z → E} {f₀ : E} {zHat : Z}
    {y ε : F} (hA : BiLipschitzWith α α A) (hα : 0 < α) (hy : y = A f₀ + ε)
    (hgt : ‖ε‖ < ‖A (G zHat) - y‖) :
    0 < ‖G zHat - f₀‖ := by
  have hlo := bias_lower_bound hA hα (G := G) (zHat := zHat) hy
  have hα' : (0 : ℝ) < (α : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hα)
  have hpos : 0 < (α : ℝ)⁻¹ * (‖A (G zHat) - y‖ - ‖ε‖) := mul_pos hα' (sub_pos.mpr hgt)
  exact hpos.trans_le hlo

end DetectingBias

end Papers.arxiv_2502_01338
