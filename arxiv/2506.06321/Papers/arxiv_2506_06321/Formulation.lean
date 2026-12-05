module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anju Anand, Emrah Akyol, "On the Interplay
   of Privacy, Persuasion and Quantization", arXiv:2506.06321 (v1),
   https://arxiv.org/abs/2506.06321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.GameTheory.Basic

/-!
# Problem Formulation: Strategic Communication, Privacy, and Bivariate Gaussian Source

This module formalizes the mathematical foundation of Anju Anand and Emrah Akyol,
*"On the Interplay of Privacy, Persuasion and Quantization"* (`arXiv:2506.06321v1`),
under standard Lean axioms.

## Main declarations

* **Classification of admissible encoding mappings**:
  * `IsNonRevealing`: an encoding map `g : X → T → Z` is non-revealing if it is constant
    (`∃ c : Z, ∀ x θ, g x θ = c`).
  * `IsFullyRevealing`: an encoding map `g : X → T → Z` is fully revealing with respect to a
    reference non-strategic quantizer `Q₀ : X → Z` if `∀ x θ, g x θ = Q₀ x`.
  * `IsPartiallyRevealing`: an encoding map `g : X → T → Z` is partially revealing with respect to
    `Q₀ : X → Z` if it is neither non-revealing nor fully revealing.
  * `isNonRevealing_or_isFullyRevealing_or_isPartiallyRevealing` and
    `not_isNonRevealing_and_isFullyRevealing`: exhaustiveness and mutual exclusivity of the three
    encoding classes.
  * `linearEncoder`: the scalar linear encoder `linearEncoder α x θ = x + α * θ`, together with
    `not_isNonRevealing_linearEncoder`, `isFullyRevealing_linearEncoder_id_iff`, and
    `isPartiallyRevealing_linearEncoder_id_iff`.
* **Bivariate jointly Gaussian source model**:
  * `bivariateGaussianMean`: the mean vector `(t₁, t₂) ∈ EuclideanSpace ℝ (Fin 2)`.
  * `bivariateGaussianCov`: the parameterized covariance matrix
    `σ₁² [[1, ρ r], [ρ r, r²]] : Matrix (Fin 2) (Fin 2) ℝ`.
  * `dotProduct_bivariateGaussianCov_mulVec`, `posSemidef_bivariateGaussianCov`, and
    `posDef_bivariateGaussianCov`: completion-of-squares quadratic form identity, positive
    semidefiniteness for `ρ ∈ [-1, 1]`, and positive definiteness for `σ₁ ≠ 0`, `r ≠ 0`,
    `ρ ∈ (-1, 1)`.
  * `bivariateGaussianMeasure` and `centeredBivariateGaussianMeasure`: the genuine bivariate
    Gaussian probability measures on `EuclideanSpace ℝ (Fin 2)` constructed via
    `ProbabilityTheory.multivariateGaussian`.
  * `sourceX` and `sourceTheta`: the canonical coordinate random variables on
    `EuclideanSpace ℝ (Fin 2)`, together with their `L²` integrability, expectations, variances,
    covariance, second-moment integrals, marginal `gaussianReal` laws, and independence at `ρ = 0`.
* **Three-player communication game, Stackelberg equilibrium, and MSE decomposition**:
  * `encoderMSE`, `decoderDistortion`, `eavesdropperDistortion`, `satisfiesPrivacyConstraint`, and
    `encoderLagrangian`: the mean-squared error objectives, privacy constraint `D_θ ≥ C`, and
    Lagrangian objective `D_E - λ D_θ`.
  * `IsDecoderBestResponse`, `IsEavesdropperBestResponse`, `IsStackelbergEquilibrium`,
    `strategicCommBilevelProgram`, and `isStackelbergEquilibrium_of_min_encoderLagrangian`:
    follower best responses, three-player Stackelberg equilibrium, bilevel program equivalence via
    `Optimization.Bilevel.BilevelProgram`, and Lagrangian sufficiency.
  * `transmittedMessage`, `decoderAction`, and `eavesdropperEstimate`: the composed channel random
    variables `Z = Q(X, θ)`, `Y = φ(Z)`, and `θ̂ = γ(Z)`.
  * `encoderMSE_eq_decoderDistortion_add` and `encoderMSE_eq_decoderDistortion_add_of_orthog`:
    the decomposition `𝔼[(X + θ - Y)²] = 𝔼[(X - Y)²] + 𝔼[θ²] + 2 𝔼[θ (X - Y)]`.

## Source correspondence

* Section I, lines 105–124: classification of admissible encoding mappings into non-revealing,
  fully revealing, and partially revealing classes.
* Section II-A, lines 148–154, Section III, lines 165–169, and Appendix A, lines 457–465:
  2-dimensional jointly Gaussian distribution `𝒩([t₁, t₂]ᵀ, σ₁² [[1, ρ r], [ρ r, r²]])` with
  `r = σ₂ / σ₁` (and centered specialization `t₁ = t₂ = 0`, `σ₁ = σ_X`, `σ₂ = σ_θ`).
* Section II-B, lines 158–162, Figure 1 (`comm_diag_privacy2.pdf`), and Section III-B, line 215:
  communication game diagram (noting Figure 1 specifies both `φ : 𝒵 → 𝒴` and `γ : 𝒵 → 𝒯` observe
  `Z`, correcting the minor typo `γ(θ)` at `CDC2025_arxiv.tex:159`), encoder/decoder/eavesdropper
  MSE objectives, privacy constraint `𝔼[(θ - θ̂)²] ≥ C`, Stackelberg equilibrium formulation, and
  encoder Lagrangian `𝔼[(X + θ - Y)²] - λ 𝔼[(θ - θ̂)²]`.
* Section IV, lines 357–364: decomposition of the encoder distortion into decoder distortion,
  bias second moment, and cross-correlation term.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal ProbabilityTheory MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2506_06321

/-!
### Admissible Encoding Mappings: Non-Revealing, Fully Revealing, and Partially Revealing
-/

section EncodingClassification

variable {X T Z : Type*}

/-- An encoding mapping `g : X → T → Z` is non-revealing if it transmits a fixed constant `c : Z`
regardless of the state `x` and private bias `θ`. -/
def IsNonRevealing (g : X → T → Z) : Prop :=
  ∃ c : Z, ∀ x θ, g x θ = c

theorem isNonRevealing_def (g : X → T → Z) :
    IsNonRevealing g = ∃ c : Z, ∀ x θ, g x θ = c := by rfl

@[simp, grind =]
theorem isNonRevealing_iff (g : X → T → Z) :
    IsNonRevealing g ↔ ∃ c : Z, ∀ x θ, g x θ = c := Iff.rfl

/-- An encoding mapping `g : X → T → Z` is fully revealing with respect to a reference
non-strategic quantizer `Q₀ : X → Z` if `g x θ = Q₀ x` for all `x` and `θ`. -/
def IsFullyRevealing (g : X → T → Z) (Q₀ : X → Z) : Prop :=
  ∀ x θ, g x θ = Q₀ x

theorem isFullyRevealing_def (g : X → T → Z) (Q₀ : X → Z) :
    IsFullyRevealing g Q₀ = ∀ x θ, g x θ = Q₀ x := by rfl

@[simp, grind =]
theorem isFullyRevealing_iff (g : X → T → Z) (Q₀ : X → Z) :
    IsFullyRevealing g Q₀ ↔ ∀ x θ, g x θ = Q₀ x := Iff.rfl

/-- An encoding mapping `g : X → T → Z` is partially revealing with respect to a reference
non-strategic quantizer `Q₀ : X → Z` if it is neither non-revealing nor fully revealing. -/
def IsPartiallyRevealing (g : X → T → Z) (Q₀ : X → Z) : Prop :=
  ¬ IsNonRevealing g ∧ ¬ IsFullyRevealing g Q₀

theorem isPartiallyRevealing_def (g : X → T → Z) (Q₀ : X → Z) :
    IsPartiallyRevealing g Q₀ = (¬ IsNonRevealing g ∧ ¬ IsFullyRevealing g Q₀) := by rfl

@[simp, grind =]
theorem isPartiallyRevealing_iff (g : X → T → Z) (Q₀ : X → Z) :
    IsPartiallyRevealing g Q₀ ↔ ¬ IsNonRevealing g ∧ ¬ IsFullyRevealing g Q₀ := Iff.rfl

/-- Every encoding mapping `g : X → T → Z` is non-revealing, fully revealing, or partially
revealing with respect to `Q₀`. -/
theorem isNonRevealing_or_isFullyRevealing_or_isPartiallyRevealing
    (g : X → T → Z) (Q₀ : X → Z) :
    IsNonRevealing g ∨ IsFullyRevealing g Q₀ ∨ IsPartiallyRevealing g Q₀ := by
  by_cases hN : IsNonRevealing g
  · exact Or.inl hN
  · by_cases hF : IsFullyRevealing g Q₀
    · exact Or.inr (Or.inl hF)
    · exact Or.inr (Or.inr ⟨hN, hF⟩)

/-- A partially revealing encoder is not non-revealing. -/
theorem IsPartiallyRevealing.not_isNonRevealing {g : X → T → Z} {Q₀ : X → Z}
    (h : IsPartiallyRevealing g Q₀) : ¬ IsNonRevealing g :=
  h.1

/-- A partially revealing encoder is not fully revealing. -/
theorem IsPartiallyRevealing.not_isFullyRevealing {g : X → T → Z} {Q₀ : X → Z}
    (h : IsPartiallyRevealing g Q₀) : ¬ IsFullyRevealing g Q₀ :=
  h.2

/-- A non-revealing encoder is not partially revealing. -/
theorem IsNonRevealing.not_isPartiallyRevealing {g : X → T → Z} {Q₀ : X → Z}
    (h : IsNonRevealing g) : ¬ IsPartiallyRevealing g Q₀ :=
  fun hp ↦ hp.1 h

/-- A fully revealing encoder is not partially revealing. -/
theorem IsFullyRevealing.not_isPartiallyRevealing {g : X → T → Z} {Q₀ : X → Z}
    (h : IsFullyRevealing g Q₀) : ¬ IsPartiallyRevealing g Q₀ :=
  fun hp ↦ hp.2 h

/-- When the bias alphabet `T` is nonempty and the reference quantizer `Q₀` takes at least two
distinct values, no encoding mapping can be simultaneously non-revealing and fully revealing. -/
theorem not_isNonRevealing_and_isFullyRevealing [Nonempty T] {g : X → T → Z} {Q₀ : X → Z}
    (hQ : ∃ x₁ x₂, Q₀ x₁ ≠ Q₀ x₂) :
    ¬ (IsNonRevealing g ∧ IsFullyRevealing g Q₀) := by
  rintro ⟨⟨c, hc⟩, hF⟩
  rcases hQ with ⟨x₁, x₂, hne⟩
  obtain ⟨θ₀⟩ := ‹Nonempty T›
  have h₁ : Q₀ x₁ = c := (hF x₁ θ₀).symm.trans (hc x₁ θ₀)
  have h₂ : Q₀ x₂ = c := (hF x₂ θ₀).symm.trans (hc x₂ θ₀)
  exact hne (h₁.trans h₂.symm)

/-- A constant encoder `(x, θ) ↦ c` is non-revealing. -/
theorem isNonRevealing_const (c : Z) :
    IsNonRevealing (fun (_ : X) (_ : T) ↦ c) :=
  ⟨c, fun _ _ ↦ rfl⟩

/-- The state-only encoder `(x, θ) ↦ Q₀ x` is fully revealing with respect to `Q₀`. -/
theorem isFullyRevealing_stateOnly (Q₀ : X → Z) :
    IsFullyRevealing (fun (x : X) (_ : T) ↦ Q₀ x) Q₀ :=
  fun _ _ ↦ rfl

/-- The scalar linear encoding mapping `Q(x, θ) = x + α θ` without rate constraints. -/
def linearEncoder (α : ℝ) (x θ : ℝ) : ℝ :=
  x + α * θ

theorem linearEncoder_def (α x θ : ℝ) :
    linearEncoder α x θ = x + α * θ := by rfl

@[simp, grind =]
theorem linearEncoder_apply (α x θ : ℝ) :
    linearEncoder α x θ = x + α * θ := by rfl

theorem linearEncoder_zero (x θ : ℝ) :
    linearEncoder 0 x θ = x := by
  simp [linearEncoder]

/-- The linear encoder `x + α θ` is never non-revealing for any real parameter `α`. -/
theorem not_isNonRevealing_linearEncoder (α : ℝ) :
    ¬ IsNonRevealing (linearEncoder α) := by
  rintro ⟨c, hc⟩
  have h0 : (0 : ℝ) = c := by simpa [linearEncoder] using hc 0 0
  have h1 : (1 : ℝ) = c := by simpa [linearEncoder] using hc 1 0
  linarith

/-- With respect to the unquantized identity reference `id : ℝ → ℝ`, the linear encoder
`x + α θ` is fully revealing if and only if `α = 0`. -/
theorem isFullyRevealing_linearEncoder_id_iff (α : ℝ) :
    IsFullyRevealing (linearEncoder α) id ↔ α = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    simp only [linearEncoder_apply, zero_add, mul_one, id_eq] at h01
    exact h01
  · rintro rfl x θ
    simp [linearEncoder]

/-- With respect to the unquantized identity reference `id : ℝ → ℝ`, the linear encoder
`x + α θ` is partially revealing if and only if `α ≠ 0`. -/
theorem isPartiallyRevealing_linearEncoder_id_iff (α : ℝ) :
    IsPartiallyRevealing (linearEncoder α) id ↔ α ≠ 0 := by
  rw [isPartiallyRevealing_iff, isFullyRevealing_linearEncoder_id_iff]
  exact and_iff_right (not_isNonRevealing_linearEncoder α)

end EncodingClassification

/-!
### Bivariate Jointly Gaussian Source Model
-/

section BivariateGaussianSource

/-- Mean vector `(t₁, t₂)ᵀ` in `EuclideanSpace ℝ (Fin 2)` for a bivariate Gaussian source. -/
noncomputable def bivariateGaussianMean (t₁ t₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![t₁, t₂]

theorem bivariateGaussianMean_def (t₁ t₂ : ℝ) :
    bivariateGaussianMean t₁ t₂ = toLp 2 ![t₁, t₂] := by rfl

@[simp]
theorem bivariateGaussianMean_zero (t₁ t₂ : ℝ) :
    bivariateGaussianMean t₁ t₂ 0 = t₁ := by rfl

@[simp]
theorem bivariateGaussianMean_one (t₁ t₂ : ℝ) :
    bivariateGaussianMean t₁ t₂ 1 = t₂ := by rfl

@[simp]
theorem bivariateGaussianMean_zero_zero :
    bivariateGaussianMean 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Covariance matrix `σ₁² [[1, ρ r], [ρ r, r²]]` of a bivariate Gaussian source `(X, θ)` with
first-coordinate variance `σ₁²`, standard-deviation ratio `r = σ₂ / σ₁`, and correlation
coefficient `ρ`. -/
def bivariateGaussianCov (σ₁ r ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then σ₁ ^ 2 else σ₁ ^ 2 * (ρ * r)
    else
      if j = 0 then σ₁ ^ 2 * (ρ * r) else σ₁ ^ 2 * r ^ 2

theorem bivariateGaussianCov_def (σ₁ r ρ : ℝ) :
    bivariateGaussianCov σ₁ r ρ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then σ₁ ^ 2 else σ₁ ^ 2 * (ρ * r)
        else
          if j = 0 then σ₁ ^ 2 * (ρ * r) else σ₁ ^ 2 * r ^ 2 := by rfl

@[simp]
theorem bivariateGaussianCov_zero_zero (σ₁ r ρ : ℝ) :
    bivariateGaussianCov σ₁ r ρ 0 0 = σ₁ ^ 2 := by rfl

@[simp]
theorem bivariateGaussianCov_zero_one (σ₁ r ρ : ℝ) :
    bivariateGaussianCov σ₁ r ρ 0 1 = σ₁ ^ 2 * (ρ * r) := by rfl

@[simp]
theorem bivariateGaussianCov_one_zero (σ₁ r ρ : ℝ) :
    bivariateGaussianCov σ₁ r ρ 1 0 = σ₁ ^ 2 * (ρ * r) := by rfl

@[simp]
theorem bivariateGaussianCov_one_one (σ₁ r ρ : ℝ) :
    bivariateGaussianCov σ₁ r ρ 1 1 = σ₁ ^ 2 * r ^ 2 := by rfl

/-- When `r = σ_θ / σ_X` with `σ_X ≠ 0`, the off-diagonal `(0, 1)` entry of
`bivariateGaussianCov σ_X (σ_θ / σ_X) ρ` equals `ρ * σ_X * σ_θ`. -/
theorem bivariateGaussianCov_zero_one_of_ratio {σ_X σ_θ ρ : ℝ} (hσ : σ_X ≠ 0) :
    bivariateGaussianCov σ_X (σ_θ / σ_X) ρ 0 1 = ρ * σ_X * σ_θ := by
  simp only [bivariateGaussianCov_zero_one]
  field_simp [hσ]

/-- When `r = σ_θ / σ_X` with `σ_X ≠ 0`, the off-diagonal `(1, 0)` entry of
`bivariateGaussianCov σ_X (σ_θ / σ_X) ρ` equals `ρ * σ_X * σ_θ`. -/
theorem bivariateGaussianCov_one_zero_of_ratio {σ_X σ_θ ρ : ℝ} (hσ : σ_X ≠ 0) :
    bivariateGaussianCov σ_X (σ_θ / σ_X) ρ 1 0 = ρ * σ_X * σ_θ := by
  simp only [bivariateGaussianCov_one_zero]
  field_simp [hσ]

/-- When `r = σ_θ / σ_X` with `σ_X ≠ 0`, the `(1, 1)` entry of
`bivariateGaussianCov σ_X (σ_θ / σ_X) ρ` equals `σ_θ ^ 2`. -/
theorem bivariateGaussianCov_one_one_of_ratio {σ_X σ_θ ρ : ℝ} (hσ : σ_X ≠ 0) :
    bivariateGaussianCov σ_X (σ_θ / σ_X) ρ 1 1 = σ_θ ^ 2 := by
  simp only [bivariateGaussianCov_one_one]
  field_simp [hσ]

/-- The covariance matrix `bivariateGaussianCov σ₁ r ρ` is symmetric. -/
@[simp]
theorem transpose_bivariateGaussianCov (σ₁ r ρ : ℝ) :
    (bivariateGaussianCov σ₁ r ρ).transpose = bivariateGaussianCov σ₁ r ρ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `bivariateGaussianCov σ₁ r ρ` is a symmetric matrix. -/
theorem isSymm_bivariateGaussianCov (σ₁ r ρ : ℝ) :
    (bivariateGaussianCov σ₁ r ρ).IsSymm :=
  transpose_bivariateGaussianCov σ₁ r ρ

/-- `bivariateGaussianCov σ₁ r ρ` is a Hermitian matrix over `ℝ`. -/
theorem isHermitian_bivariateGaussianCov (σ₁ r ρ : ℝ) :
    (bivariateGaussianCov σ₁ r ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_bivariateGaussianCov σ₁ r ρ

/-- Trace of the bivariate Gaussian covariance matrix: `σ₁² (1 + r²)`. -/
theorem trace_bivariateGaussianCov (σ₁ r ρ : ℝ) :
    (bivariateGaussianCov σ₁ r ρ).trace = σ₁ ^ 2 * (1 + r ^ 2) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, bivariateGaussianCov_zero_zero,
    bivariateGaussianCov_one_one]
  ring

/-- Determinant of the bivariate Gaussian covariance matrix: `σ₁⁴ r² (1 - ρ²)`. -/
theorem det_bivariateGaussianCov (σ₁ r ρ : ℝ) :
    (bivariateGaussianCov σ₁ r ρ).det = σ₁ ^ 4 * r ^ 2 * (1 - ρ ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [bivariateGaussianCov_zero_zero, bivariateGaussianCov_zero_one,
    bivariateGaussianCov_one_zero, bivariateGaussianCov_one_one]
  ring

/-- Completion-of-squares identity for the quadratic form associated with
`bivariateGaussianCov σ₁ r ρ`. -/
theorem dotProduct_bivariateGaussianCov_mulVec (σ₁ r ρ : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (bivariateGaussianCov σ₁ r ρ).mulVec x =
      σ₁ ^ 2 * ((x 0 + ρ * r * x 1) ^ 2 + (1 - ρ ^ 2) * r ^ 2 * (x 1) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, bivariateGaussianCov_zero_zero,
    bivariateGaussianCov_zero_one, bivariateGaussianCov_one_zero, bivariateGaussianCov_one_one]
  ring

/-- For any correlation coefficient `ρ ∈ [-1, 1]`, the covariance matrix
`bivariateGaussianCov σ₁ r ρ` is positive semidefinite. -/
theorem posSemidef_bivariateGaussianCov {σ₁ r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    (bivariateGaussianCov σ₁ r ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_bivariateGaussianCov σ₁ r ρ) fun x ↦ ?_
  have hstar : star x = x := rfl
  rw [hstar, dotProduct_bivariateGaussianCov_mulVec]
  have h1 : 0 ≤ 1 - ρ ^ 2 := by
    have : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)
  positivity

/-- For `σ₁ ≠ 0`, `r ≠ 0`, and `ρ ∈ (-1, 1)`, the covariance matrix
`bivariateGaussianCov σ₁ r ρ` is strictly positive definite. -/
theorem posDef_bivariateGaussianCov {σ₁ r ρ : ℝ} (hσ : σ₁ ≠ 0) (hr : r ≠ 0)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (bivariateGaussianCov σ₁ r ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_bivariateGaussianCov σ₁ r ρ) fun x hx ↦ ?_
  have hstar : star x = x := rfl
  rw [hstar, dotProduct_bivariateGaussianCov_mulVec]
  have hσ2 : 0 < σ₁ ^ 2 := sq_pos_of_ne_zero hσ
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have h1 : 0 < 1 - ρ ^ 2 := by
    have : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [this]
    exact mul_pos (by linarith) (by linarith)
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro hx0
      apply hx
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
    have hpos : 0 < (x 0 + ρ * r * x 1) ^ 2 + (1 - ρ ^ 2) * r ^ 2 * (x 1) ^ 2 := by
      rw [hx1]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_pos_of_ne_zero hx0
    exact mul_pos hσ2 hpos
  · have hx1_sq : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
    have hterm2 : 0 < (1 - ρ ^ 2) * r ^ 2 * (x 1) ^ 2 := mul_pos (mul_pos h1 hr2) hx1_sq
    have hpos : 0 < (x 0 + ρ * r * x 1) ^ 2 + (1 - ρ ^ 2) * r ^ 2 * (x 1) ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) hterm2
    exact mul_pos hσ2 hpos

/-- The bivariate Gaussian probability measure on `EuclideanSpace ℝ (Fin 2)` with mean `(t₁, t₂)`
and covariance matrix `bivariateGaussianCov σ₁ r ρ`. -/
noncomputable def bivariateGaussianMeasure (t₁ t₂ σ₁ r ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian (bivariateGaussianMean t₁ t₂) (bivariateGaussianCov σ₁ r ρ)

theorem bivariateGaussianMeasure_def (t₁ t₂ σ₁ r ρ : ℝ) :
    bivariateGaussianMeasure t₁ t₂ σ₁ r ρ =
      multivariateGaussian (bivariateGaussianMean t₁ t₂) (bivariateGaussianCov σ₁ r ρ) := by rfl

/-- The centered bivariate Gaussian probability measure on `EuclideanSpace ℝ (Fin 2)` with mean
`(0, 0)` and covariance matrix `bivariateGaussianCov σ_X r ρ`. -/
noncomputable def centeredBivariateGaussianMeasure (σ_X r ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  bivariateGaussianMeasure 0 0 σ_X r ρ

theorem centeredBivariateGaussianMeasure_def (σ_X r ρ : ℝ) :
    centeredBivariateGaussianMeasure σ_X r ρ = bivariateGaussianMeasure 0 0 σ_X r ρ := by rfl

theorem centeredBivariateGaussianMeasure_eq_multivariateGaussian (σ_X r ρ : ℝ) :
    centeredBivariateGaussianMeasure σ_X r ρ =
      multivariateGaussian 0 (bivariateGaussianCov σ_X r ρ) := by
  simp [centeredBivariateGaussianMeasure, bivariateGaussianMeasure]

instance isGaussian_bivariateGaussianMeasure (t₁ t₂ σ₁ r ρ : ℝ) :
    IsGaussian (bivariateGaussianMeasure t₁ t₂ σ₁ r ρ) := by
  unfold bivariateGaussianMeasure
  infer_instance

instance isProbabilityMeasure_bivariateGaussianMeasure (t₁ t₂ σ₁ r ρ : ℝ) :
    IsProbabilityMeasure (bivariateGaussianMeasure t₁ t₂ σ₁ r ρ) := by
  unfold bivariateGaussianMeasure
  infer_instance

instance isGaussian_centeredBivariateGaussianMeasure (σ_X r ρ : ℝ) :
    IsGaussian (centeredBivariateGaussianMeasure σ_X r ρ) := by
  unfold centeredBivariateGaussianMeasure
  infer_instance

instance isProbabilityMeasure_centeredBivariateGaussianMeasure (σ_X r ρ : ℝ) :
    IsProbabilityMeasure (centeredBivariateGaussianMeasure σ_X r ρ) := by
  unfold centeredBivariateGaussianMeasure
  infer_instance

/-- First canonical coordinate random variable `X(ω) = ω 0` on `EuclideanSpace ℝ (Fin 2)`,
representing the state of interest to the decoder. -/
def sourceX (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ω 0

theorem sourceX_def (ω : EuclideanSpace ℝ (Fin 2)) :
    sourceX ω = ω 0 := by rfl

@[simp, grind =]
theorem sourceX_apply (ω : EuclideanSpace ℝ (Fin 2)) :
    sourceX ω = ω 0 := by rfl

/-- Second canonical coordinate random variable `θ(ω) = ω 1` on `EuclideanSpace ℝ (Fin 2)`,
representing the encoder's private bias parameter. -/
def sourceTheta (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ω 1

theorem sourceTheta_def (ω : EuclideanSpace ℝ (Fin 2)) :
    sourceTheta ω = ω 1 := by rfl

@[simp, grind =]
theorem sourceTheta_apply (ω : EuclideanSpace ℝ (Fin 2)) :
    sourceTheta ω = ω 1 := by rfl

@[fun_prop]
theorem continuous_sourceX : Continuous sourceX :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

@[fun_prop]
theorem continuous_sourceTheta : Continuous sourceTheta :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

@[fun_prop]
theorem measurable_sourceX : Measurable sourceX :=
  continuous_sourceX.measurable

@[fun_prop]
theorem measurable_sourceTheta : Measurable sourceTheta :=
  continuous_sourceTheta.measurable

/-- `sourceX` belongs to `Lᵖ` for every finite exponent `p` under any Gaussian measure on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem memLp_sourceX {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsGaussian μ]
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp sourceX p μ :=
  IsGaussian.memLp_dual μ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p hp

/-- `sourceTheta` belongs to `Lᵖ` for every finite exponent `p` under any Gaussian measure on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem memLp_sourceTheta {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsGaussian μ]
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp sourceTheta p μ :=
  IsGaussian.memLp_dual μ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p hp

/-- `sourceX` is in `L²` under `centeredBivariateGaussianMeasure σ_X r ρ`. -/
theorem memLp_sourceX_two (σ_X r ρ : ℝ) :
    MemLp sourceX 2 (centeredBivariateGaussianMeasure σ_X r ρ) :=
  memLp_sourceX (by simp)

/-- `sourceTheta` is in `L²` under `centeredBivariateGaussianMeasure σ_X r ρ`. -/
theorem memLp_sourceTheta_two (σ_X r ρ : ℝ) :
    MemLp sourceTheta 2 (centeredBivariateGaussianMeasure σ_X r ρ) :=
  memLp_sourceTheta (by simp)

/-- `sourceX` is integrable under `centeredBivariateGaussianMeasure σ_X r ρ`. -/
theorem integrable_sourceX (σ_X r ρ : ℝ) :
    Integrable sourceX (centeredBivariateGaussianMeasure σ_X r ρ) :=
  (memLp_sourceX_two σ_X r ρ).integrable one_le_two

/-- `sourceTheta` is integrable under `centeredBivariateGaussianMeasure σ_X r ρ`. -/
theorem integrable_sourceTheta (σ_X r ρ : ℝ) :
    Integrable sourceTheta (centeredBivariateGaussianMeasure σ_X r ρ) :=
  (memLp_sourceTheta_two σ_X r ρ).integrable one_le_two

/-- Expected value of `sourceX` under `bivariateGaussianMeasure t₁ t₂ σ₁ r ρ` is `t₁`. -/
theorem integral_sourceX_bivariateGaussianMeasure (t₁ t₂ σ₁ r ρ : ℝ) :
    ∫ ω, sourceX ω ∂(bivariateGaussianMeasure t₁ t₂ σ₁ r ρ) = t₁ := by
  change ∫ ω, ω 0 ∂(multivariateGaussian (bivariateGaussianMean t₁ t₂)
    (bivariateGaussianCov σ₁ r ρ)) = t₁
  rw [TauCeti.Probability.integral_eval_multivariateGaussian, bivariateGaussianMean_zero]

/-- Expected value of `sourceTheta` under `bivariateGaussianMeasure t₁ t₂ σ₁ r ρ` is `t₂`. -/
theorem integral_sourceTheta_bivariateGaussianMeasure (t₁ t₂ σ₁ r ρ : ℝ) :
    ∫ ω, sourceTheta ω ∂(bivariateGaussianMeasure t₁ t₂ σ₁ r ρ) = t₂ := by
  change ∫ ω, ω 1 ∂(multivariateGaussian (bivariateGaussianMean t₁ t₂)
    (bivariateGaussianCov σ₁ r ρ)) = t₂
  rw [TauCeti.Probability.integral_eval_multivariateGaussian, bivariateGaussianMean_one]

/-- Expected value of `sourceX` under `centeredBivariateGaussianMeasure σ_X r ρ` is `0`. -/
theorem integral_sourceX (σ_X r ρ : ℝ) :
    ∫ ω, sourceX ω ∂(centeredBivariateGaussianMeasure σ_X r ρ) = 0 :=
  integral_sourceX_bivariateGaussianMeasure 0 0 σ_X r ρ

/-- Expected value of `sourceTheta` under `centeredBivariateGaussianMeasure σ_X r ρ` is `0`. -/
theorem integral_sourceTheta (σ_X r ρ : ℝ) :
    ∫ ω, sourceTheta ω ∂(centeredBivariateGaussianMeasure σ_X r ρ) = 0 :=
  integral_sourceTheta_bivariateGaussianMeasure 0 0 σ_X r ρ

/-- Variance of `sourceX` under `bivariateGaussianMeasure t₁ t₂ σ₁ r ρ` is `σ₁²` when
`ρ ∈ [-1, 1]`. -/
theorem variance_sourceX_bivariateGaussianMeasure {t₁ t₂ σ₁ r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    Var[sourceX; bivariateGaussianMeasure t₁ t₂ σ₁ r ρ] = σ₁ ^ 2 := by
  change Var[fun ω ↦ ω 0; multivariateGaussian (bivariateGaussianMean t₁ t₂)
    (bivariateGaussianCov σ₁ r ρ)] = σ₁ ^ 2
  rw [variance_eval_multivariateGaussian (posSemidef_bivariateGaussianCov hρ₁ hρ₂) 0,
    bivariateGaussianCov_zero_zero]

/-- Variance of `sourceTheta` under `bivariateGaussianMeasure t₁ t₂ σ₁ r ρ` is `σ₁² r²` when
`ρ ∈ [-1, 1]`. -/
theorem variance_sourceTheta_bivariateGaussianMeasure {t₁ t₂ σ₁ r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    Var[sourceTheta; bivariateGaussianMeasure t₁ t₂ σ₁ r ρ] = σ₁ ^ 2 * r ^ 2 := by
  change Var[fun ω ↦ ω 1; multivariateGaussian (bivariateGaussianMean t₁ t₂)
    (bivariateGaussianCov σ₁ r ρ)] = σ₁ ^ 2 * r ^ 2
  rw [variance_eval_multivariateGaussian (posSemidef_bivariateGaussianCov hρ₁ hρ₂) 1,
    bivariateGaussianCov_one_one]

/-- Covariance of `sourceX` and `sourceTheta` under `bivariateGaussianMeasure t₁ t₂ σ₁ r ρ` is
`σ₁² (ρ r)` when `ρ ∈ [-1, 1]`. -/
theorem covariance_sourceX_sourceTheta_bivariateGaussianMeasure {t₁ t₂ σ₁ r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    cov[sourceX, sourceTheta; bivariateGaussianMeasure t₁ t₂ σ₁ r ρ] = σ₁ ^ 2 * (ρ * r) := by
  change cov[fun ω ↦ ω 0, fun ω ↦ ω 1; multivariateGaussian (bivariateGaussianMean t₁ t₂)
    (bivariateGaussianCov σ₁ r ρ)] = σ₁ ^ 2 * (ρ * r)
  rw [covariance_eval_multivariateGaussian (posSemidef_bivariateGaussianCov hρ₁ hρ₂) 0 1,
    bivariateGaussianCov_zero_one]

/-- Variance of `sourceX` under `centeredBivariateGaussianMeasure σ_X r ρ` is `σ_X²` when
`ρ ∈ [-1, 1]`. -/
theorem variance_sourceX {σ_X r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    Var[sourceX; centeredBivariateGaussianMeasure σ_X r ρ] = σ_X ^ 2 :=
  variance_sourceX_bivariateGaussianMeasure hρ₁ hρ₂

/-- Variance of `sourceTheta` under `centeredBivariateGaussianMeasure σ_X r ρ` is `σ_X² r²` when
`ρ ∈ [-1, 1]`. -/
theorem variance_sourceTheta {σ_X r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    Var[sourceTheta; centeredBivariateGaussianMeasure σ_X r ρ] = σ_X ^ 2 * r ^ 2 :=
  variance_sourceTheta_bivariateGaussianMeasure hρ₁ hρ₂

/-- Covariance of `sourceX` and `sourceTheta` under `centeredBivariateGaussianMeasure σ_X r ρ` is
`σ_X² (ρ r)` when `ρ ∈ [-1, 1]`. -/
theorem covariance_sourceX_sourceTheta {σ_X r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    cov[sourceX, sourceTheta; centeredBivariateGaussianMeasure σ_X r ρ] = σ_X ^ 2 * (ρ * r) :=
  covariance_sourceX_sourceTheta_bivariateGaussianMeasure hρ₁ hρ₂

/-- Second moment `𝔼[X²] = σ_X²` under `centeredBivariateGaussianMeasure σ_X r ρ`. -/
theorem integral_sq_sourceX {σ_X r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    ∫ ω, (sourceX ω) ^ 2 ∂(centeredBivariateGaussianMeasure σ_X r ρ) = σ_X ^ 2 := by
  rw [← variance_of_integral_eq_zero measurable_sourceX.aemeasurable (integral_sourceX σ_X r ρ)]
  exact variance_sourceX hρ₁ hρ₂

/-- Second moment `𝔼[θ²] = σ_X² r²` under `centeredBivariateGaussianMeasure σ_X r ρ`. -/
theorem integral_sq_sourceTheta {σ_X r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    ∫ ω, (sourceTheta ω) ^ 2 ∂(centeredBivariateGaussianMeasure σ_X r ρ) = σ_X ^ 2 * r ^ 2 := by
  rw [← variance_of_integral_eq_zero measurable_sourceTheta.aemeasurable
    (integral_sourceTheta σ_X r ρ)]
  exact variance_sourceTheta hρ₁ hρ₂

/-- Cross moment `𝔼[X θ] = σ_X² (ρ r)` under `centeredBivariateGaussianMeasure σ_X r ρ`. -/
theorem integral_mul_sourceX_sourceTheta {σ_X r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    ∫ ω, sourceX ω * sourceTheta ω ∂(centeredBivariateGaussianMeasure σ_X r ρ) =
      σ_X ^ 2 * (ρ * r) := by
  have hcov := covariance_eq_sub (memLp_sourceX_two σ_X r ρ) (memLp_sourceTheta_two σ_X r ρ)
  rw [integral_sourceX, integral_sourceTheta, mul_zero, sub_zero] at hcov
  exact hcov.symm.trans (covariance_sourceX_sourceTheta hρ₁ hρ₂)

/-- Marginal projection onto `sourceX` preserves measure into `gaussianReal t₁ (σ₁ ^ 2).toNNReal`
when `ρ ∈ [-1, 1]`. -/
theorem measurePreserving_sourceX_bivariateGaussianMeasure {t₁ t₂ σ₁ r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    MeasurePreserving sourceX (bivariateGaussianMeasure t₁ t₂ σ₁ r ρ)
      (gaussianReal t₁ (σ₁ ^ 2).toNNReal) := by
  change MeasurePreserving (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0)
    (multivariateGaussian (bivariateGaussianMean t₁ t₂) (bivariateGaussianCov σ₁ r ρ))
    (gaussianReal t₁ (σ₁ ^ 2).toNNReal)
  simpa [bivariateGaussianMean_zero, bivariateGaussianCov_zero_zero] using
    (measurePreserving_eval_multivariateGaussian
      (μ := bivariateGaussianMean t₁ t₂) (posSemidef_bivariateGaussianCov hρ₁ hρ₂)
      (i := (0 : Fin 2)))

/-- Marginal pushforward law of `sourceX` under `bivariateGaussianMeasure t₁ t₂ σ₁ r ρ`. -/
theorem map_sourceX_bivariateGaussianMeasure {t₁ t₂ σ₁ r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    (bivariateGaussianMeasure t₁ t₂ σ₁ r ρ).map sourceX =
      gaussianReal t₁ (σ₁ ^ 2).toNNReal :=
  (measurePreserving_sourceX_bivariateGaussianMeasure hρ₁ hρ₂).map_eq

/-- Marginal projection onto `sourceTheta` preserves measure into
`gaussianReal t₂ (σ₁ ^ 2 * r ^ 2).toNNReal` when `ρ ∈ [-1, 1]`. -/
theorem measurePreserving_sourceTheta_bivariateGaussianMeasure {t₁ t₂ σ₁ r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    MeasurePreserving sourceTheta (bivariateGaussianMeasure t₁ t₂ σ₁ r ρ)
      (gaussianReal t₂ (σ₁ ^ 2 * r ^ 2).toNNReal) := by
  change MeasurePreserving (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 1)
    (multivariateGaussian (bivariateGaussianMean t₁ t₂) (bivariateGaussianCov σ₁ r ρ))
    (gaussianReal t₂ (σ₁ ^ 2 * r ^ 2).toNNReal)
  simpa [bivariateGaussianMean_one, bivariateGaussianCov_one_one] using
    (measurePreserving_eval_multivariateGaussian
      (μ := bivariateGaussianMean t₁ t₂) (posSemidef_bivariateGaussianCov hρ₁ hρ₂)
      (i := (1 : Fin 2)))

/-- Marginal pushforward law of `sourceTheta` under `bivariateGaussianMeasure t₁ t₂ σ₁ r ρ`. -/
theorem map_sourceTheta_bivariateGaussianMeasure {t₁ t₂ σ₁ r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    (bivariateGaussianMeasure t₁ t₂ σ₁ r ρ).map sourceTheta =
      gaussianReal t₂ (σ₁ ^ 2 * r ^ 2).toNNReal :=
  (measurePreserving_sourceTheta_bivariateGaussianMeasure hρ₁ hρ₂).map_eq

/-- Centered marginal pushforward law of `sourceX` is `gaussianReal 0 (σ_X ^ 2).toNNReal`. -/
theorem map_sourceX_centeredBivariateGaussianMeasure {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    (centeredBivariateGaussianMeasure σ_X r ρ).map sourceX =
      gaussianReal 0 (σ_X ^ 2).toNNReal :=
  map_sourceX_bivariateGaussianMeasure hρ₁ hρ₂

/-- Centered marginal pushforward law of `sourceTheta` is
`gaussianReal 0 (σ_X ^ 2 * r ^ 2).toNNReal`. -/
theorem map_sourceTheta_centeredBivariateGaussianMeasure {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    (centeredBivariateGaussianMeasure σ_X r ρ).map sourceTheta =
      gaussianReal 0 (σ_X ^ 2 * r ^ 2).toNNReal :=
  map_sourceTheta_bivariateGaussianMeasure hρ₁ hρ₂

/-- For uncorrelated jointly Gaussian sources (`ρ = 0`), `sourceX` and `sourceTheta` are
stochastically independent under `bivariateGaussianMeasure t₁ t₂ σ₁ r 0`. -/
theorem indepFun_sourceX_sourceTheta_of_rho_zero (t₁ t₂ σ₁ r : ℝ) :
    IndepFun sourceX sourceTheta (bivariateGaussianMeasure t₁ t₂ σ₁ r 0) := by
  let μ := bivariateGaussianMeasure t₁ t₂ σ₁ r 0
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hGauss : HasGaussianLaw (fun ω ↦ (sourceX ω, sourceTheta ω)) μ := by
    have hId : HasGaussianLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) μ :=
      IsGaussian.hasGaussianLaw_id
    simpa [L, sourceX, sourceTheta] using hId.map_fun L
  have hcov : cov[sourceX, sourceTheta; μ] = 0 := by
    simpa [μ] using
      covariance_sourceX_sourceTheta_bivariateGaussianMeasure (t₁ := t₁) (t₂ := t₂) (σ₁ := σ₁)
        (r := r) (ρ := 0) (by norm_num) (by norm_num)
  exact hGauss.indepFun_of_covariance_eq_zero hcov

/-- Under `centeredBivariateGaussianMeasure σ_X r 0`, `sourceX` and `sourceTheta` are
stochastically independent. -/
theorem indepFun_sourceX_sourceTheta_centered_of_rho_zero (σ_X r : ℝ) :
    IndepFun sourceX sourceTheta (centeredBivariateGaussianMeasure σ_X r 0) :=
  indepFun_sourceX_sourceTheta_of_rho_zero 0 0 σ_X r

end BivariateGaussianSource

/-!
### Three-Player Strategic Communication Game and MSE Decomposition
-/

section CommunicationGame

variable {Ω Z : Type*}

/-- Transmitted message random variable `Z(ω) = Q(X(ω), θ(ω))` produced by an encoder
`Q : ℝ → ℝ → Z` observing `(X, θ)`. -/
def transmittedMessage (Q : ℝ → ℝ → Z) (X θ : Ω → ℝ) (ω : Ω) : Z :=
  Q (X ω) (θ ω)

theorem transmittedMessage_def (Q : ℝ → ℝ → Z) (X θ : Ω → ℝ) (ω : Ω) :
    transmittedMessage Q X θ ω = Q (X ω) (θ ω) := by rfl

@[simp, grind =]
theorem transmittedMessage_apply (Q : ℝ → ℝ → Z) (X θ : Ω → ℝ) (ω : Ω) :
    transmittedMessage Q X θ ω = Q (X ω) (θ ω) := by rfl

/-- Decoder action random variable `Y(ω) = φ(Q(X(ω), θ(ω)))` produced by applying a decoder
mapping `φ : Z → ℝ` to the transmitted message `Z`. -/
def decoderAction (Q : ℝ → ℝ → Z) (φ : Z → ℝ) (X θ : Ω → ℝ) (ω : Ω) : ℝ :=
  φ (Q (X ω) (θ ω))

theorem decoderAction_def (Q : ℝ → ℝ → Z) (φ : Z → ℝ) (X θ : Ω → ℝ) (ω : Ω) :
    decoderAction Q φ X θ ω = φ (Q (X ω) (θ ω)) := by rfl

@[simp, grind =]
theorem decoderAction_apply (Q : ℝ → ℝ → Z) (φ : Z → ℝ) (X θ : Ω → ℝ) (ω : Ω) :
    decoderAction Q φ X θ ω = φ (Q (X ω) (θ ω)) := by rfl

theorem decoderAction_eq_comp (Q : ℝ → ℝ → Z) (φ : Z → ℝ) (X θ : Ω → ℝ) :
    decoderAction Q φ X θ = φ ∘ transmittedMessage Q X θ := by rfl

/-- Eavesdropper estimate random variable `θ̂(ω) = γ(Q(X(ω), θ(ω)))` produced by applying an
eavesdropper estimator `γ : Z → ℝ` to the intercepted message `Z`. -/
def eavesdropperEstimate (Q : ℝ → ℝ → Z) (γ : Z → ℝ) (X θ : Ω → ℝ) (ω : Ω) : ℝ :=
  γ (Q (X ω) (θ ω))

theorem eavesdropperEstimate_def (Q : ℝ → ℝ → Z) (γ : Z → ℝ) (X θ : Ω → ℝ) (ω : Ω) :
    eavesdropperEstimate Q γ X θ ω = γ (Q (X ω) (θ ω)) := by rfl

@[simp, grind =]
theorem eavesdropperEstimate_apply (Q : ℝ → ℝ → Z) (γ : Z → ℝ) (X θ : Ω → ℝ) (ω : Ω) :
    eavesdropperEstimate Q γ X θ ω = γ (Q (X ω) (θ ω)) := by rfl

theorem eavesdropperEstimate_eq_comp (Q : ℝ → ℝ → Z) (γ : Z → ℝ) (X θ : Ω → ℝ) :
    eavesdropperEstimate Q γ X θ = γ ∘ transmittedMessage Q X θ := by rfl

variable [MeasurableSpace Ω]

/-- Encoder persuasion mean-squared error `D_E = 𝔼[(X + θ - Y)²]`, measuring the deviation of the
decoder's action `Y` from the encoder's preferred target `X + θ`. -/
noncomputable def encoderMSE (μ : Measure Ω) (X θ Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω + θ ω - Y ω) ^ 2 ∂μ

theorem encoderMSE_def (μ : Measure Ω) (X θ Y : Ω → ℝ) :
    encoderMSE μ X θ Y = ∫ ω, (X ω + θ ω - Y ω) ^ 2 ∂μ := by rfl

/-- Decoder estimation mean-squared error `D_D = 𝔼[(X - Y)²]`, measuring the deviation of the
decoder's action `Y` from the true state `X`. -/
noncomputable def decoderDistortion (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - Y ω) ^ 2 ∂μ

theorem decoderDistortion_def (μ : Measure Ω) (X Y : Ω → ℝ) :
    decoderDistortion μ X Y = ∫ ω, (X ω - Y ω) ^ 2 ∂μ := by rfl

/-- Eavesdropper estimation mean-squared error `D_θ = 𝔼[(θ - θ̂)²]`, measuring the estimation error
of the eavesdropper's inference `θ̂` of the private bias `θ`. -/
noncomputable def eavesdropperDistortion (μ : Measure Ω) (θ θHat : Ω → ℝ) : ℝ :=
  ∫ ω, (θ ω - θHat ω) ^ 2 ∂μ

theorem eavesdropperDistortion_def (μ : Measure Ω) (θ θHat : Ω → ℝ) :
    eavesdropperDistortion μ θ θHat = ∫ ω, (θ ω - θHat ω) ^ 2 ∂μ := by rfl

/-- The privacy constraint `𝔼[(θ - θ̂)²] ≥ C` requiring the eavesdropper's mean-squared error to
be at least `C`. -/
def satisfiesPrivacyConstraint (μ : Measure Ω) (θ θHat : Ω → ℝ) (C : ℝ) : Prop :=
  C ≤ eavesdropperDistortion μ θ θHat

theorem satisfiesPrivacyConstraint_def (μ : Measure Ω) (θ θHat : Ω → ℝ) (C : ℝ) :
    satisfiesPrivacyConstraint μ θ θHat C = (C ≤ eavesdropperDistortion μ θ θHat) := by rfl

@[simp, grind =]
theorem satisfiesPrivacyConstraint_iff (μ : Measure Ω) (θ θHat : Ω → ℝ) (C : ℝ) :
    satisfiesPrivacyConstraint μ θ θHat C ↔ C ≤ eavesdropperDistortion μ θ θHat := Iff.rfl

/-- Encoder Lagrangian objective `𝔼[(X + θ - Y)²] - λ 𝔼[(θ - θ̂)²]`, balancing persuasion fidelity
against privacy leakage with multiplier `λ`. -/
noncomputable def encoderLagrangian (μ : Measure Ω) (X θ Y θHat : Ω → ℝ) (lam : ℝ) : ℝ :=
  encoderMSE μ X θ Y - lam * eavesdropperDistortion μ θ θHat

theorem encoderLagrangian_def (μ : Measure Ω) (X θ Y θHat : Ω → ℝ) (lam : ℝ) :
    encoderLagrangian μ X θ Y θHat lam =
      encoderMSE μ X θ Y - lam * eavesdropperDistortion μ θ θHat := by rfl

/-- The encoder persuasion MSE `encoderMSE μ X θ Y` is always non-negative. -/
theorem encoderMSE_nonneg (μ : Measure Ω) (X θ Y : Ω → ℝ) :
    0 ≤ encoderMSE μ X θ Y :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The decoder distortion `decoderDistortion μ X Y` is always non-negative. -/
theorem decoderDistortion_nonneg (μ : Measure Ω) (X Y : Ω → ℝ) :
    0 ≤ decoderDistortion μ X Y :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The eavesdropper distortion `eavesdropperDistortion μ θ θHat` is always non-negative. -/
theorem eavesdropperDistortion_nonneg (μ : Measure Ω) (θ θHat : Ω → ℝ) :
    0 ≤ eavesdropperDistortion μ θ θHat :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem encoderMSE_self (μ : Measure Ω) (X θ : Ω → ℝ) :
    encoderMSE μ X θ (fun ω ↦ X ω + θ ω) = 0 := by
  simp [encoderMSE]

@[simp]
theorem decoderDistortion_self (μ : Measure Ω) (X : Ω → ℝ) :
    decoderDistortion μ X X = 0 := by
  simp [decoderDistortion]

@[simp]
theorem eavesdropperDistortion_self (μ : Measure Ω) (θ : Ω → ℝ) :
    eavesdropperDistortion μ θ θ = 0 := by
  simp [eavesdropperDistortion]

@[simp]
theorem encoderMSE_zero_theta (μ : Measure Ω) (X Y : Ω → ℝ) :
    encoderMSE μ X (fun _ ↦ 0) Y = decoderDistortion μ X Y := by
  simp [encoderMSE, decoderDistortion]

@[simp]
theorem encoderLagrangian_zero (μ : Measure Ω) (X θ Y θHat : Ω → ℝ) :
    encoderLagrangian μ X θ Y θHat 0 = encoderMSE μ X θ Y := by
  simp [encoderLagrangian]

/-- Any non-positive privacy threshold `C ≤ 0` is automatically satisfied. -/
theorem satisfiesPrivacyConstraint_of_nonpos {μ : Measure Ω} {θ θHat : Ω → ℝ} {C : ℝ}
    (hC : C ≤ 0) :
    satisfiesPrivacyConstraint μ θ θHat C :=
  hC.trans (eavesdropperDistortion_nonneg μ θ θHat)

/-- Monotonicity of the privacy constraint in the threshold `C`. -/
theorem satisfiesPrivacyConstraint_mono {μ : Measure Ω} {θ θHat : Ω → ℝ} {C₁ C₂ : ℝ}
    (hC : C₁ ≤ C₂) (h : satisfiesPrivacyConstraint μ θ θHat C₂) :
    satisfiesPrivacyConstraint μ θ θHat C₁ :=
  hC.trans h

/-- When `λ ≥ 0` and the privacy constraint `D_θ ≥ C` holds, the encoder Lagrangian is bounded
above by `D_E - λ C`. -/
theorem encoderLagrangian_le_of_satisfiesPrivacyConstraint {μ : Measure Ω}
    {X θ Y θHat : Ω → ℝ} {lam C : ℝ} (hlam : 0 ≤ lam)
    (hC : satisfiesPrivacyConstraint μ θ θHat C) :
    encoderLagrangian μ X θ Y θHat lam ≤ encoderMSE μ X θ Y - lam * C := by
  unfold encoderLagrangian
  linarith [mul_le_mul_of_nonneg_left hC hlam]

/-- For fixed random variables `(X, θ, Y, θ̂)`, the encoder Lagrangian is antitone in the privacy
weight `λ` because `D_θ ≥ 0`. -/
theorem encoderLagrangian_antitone_lam {μ : Measure Ω} {X θ Y θHat : Ω → ℝ}
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    encoderLagrangian μ X θ Y θHat lam₂ ≤ encoderLagrangian μ X θ Y θHat lam₁ := by
  unfold encoderLagrangian
  have hD : 0 ≤ eavesdropperDistortion μ θ θHat := eavesdropperDistortion_nonneg μ θ θHat
  linarith [mul_le_mul_of_nonneg_right hlam hD]

/-- Decomposition of the encoder persuasion MSE into the decoder estimation distortion, the second
moment of the private bias `θ`, and the cross-correlation term `2 𝔼[θ (X - Y)]`:
`𝔼[(X + θ - Y)²] = 𝔼[(X - Y)²] + 𝔼[θ²] + 2 𝔼[θ (X - Y)]`. -/
theorem encoderMSE_eq_decoderDistortion_add {μ : Measure Ω} {X θ Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hθ : MemLp θ 2 μ) (hY : MemLp Y 2 μ) :
    encoderMSE μ X θ Y =
      decoderDistortion μ X Y + (∫ ω, (θ ω) ^ 2 ∂μ) + 2 * ∫ ω, θ ω * (X ω - Y ω) ∂μ := by
  have hXY : MemLp (fun ω ↦ X ω - Y ω) 2 μ := hX.sub hY
  have hint_XY2 : Integrable (fun ω ↦ (X ω - Y ω) ^ 2) μ := hXY.integrable_sq
  have hint_θ2 : Integrable (fun ω ↦ (θ ω) ^ 2) μ := hθ.integrable_sq
  have hint_sum : Integrable (fun ω ↦ (X ω - Y ω) ^ 2 + (θ ω) ^ 2) μ := hint_XY2.add hint_θ2
  have hint_cross : Integrable (fun ω ↦ θ ω * (X ω - Y ω)) μ := hθ.integrable_mul hXY
  have hint_cross2 : Integrable (fun ω ↦ 2 * (θ ω * (X ω - Y ω))) μ := hint_cross.const_mul 2
  have hpt : (fun ω ↦ (X ω + θ ω - Y ω) ^ 2) =
      fun ω ↦ ((X ω - Y ω) ^ 2 + (θ ω) ^ 2) + 2 * (θ ω * (X ω - Y ω)) := by
    ext ω
    ring
  rw [encoderMSE_def, decoderDistortion_def, hpt,
    integral_add hint_sum hint_cross2,
    integral_add hint_XY2 hint_θ2, integral_const_mul]

/-- When `θ` is orthogonal in `L²(μ)` to the decoder estimation error `X - Y`, the encoder
persuasion MSE decomposes additively as `𝔼[(X + θ - Y)²] = 𝔼[(X - Y)²] + 𝔼[θ²]`. -/
theorem encoderMSE_eq_decoderDistortion_add_of_orthog {μ : Measure Ω} {X θ Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hθ : MemLp θ 2 μ) (hY : MemLp Y 2 μ)
    (horth : ∫ ω, θ ω * (X ω - Y ω) ∂μ = 0) :
    encoderMSE μ X θ Y = decoderDistortion μ X Y + ∫ ω, (θ ω) ^ 2 ∂μ := by
  rw [encoderMSE_eq_decoderDistortion_add hX hθ hY, horth, mul_zero, add_zero]

/-- Under the centered bivariate Gaussian source law `centeredBivariateGaussianMeasure σ_X r ρ`
with `ρ ∈ [-1, 1]`, whenever `sourceTheta` is orthogonal to `sourceX - Y`, the encoder persuasion
MSE equals `decoderDistortion + σ_X² r²`. -/
theorem encoderMSE_centeredBivariateGaussian_eq_of_orthog {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1)
    {Y : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hY : MemLp Y 2 (centeredBivariateGaussianMeasure σ_X r ρ))
    (horth : ∫ ω, sourceTheta ω * (sourceX ω - Y ω)
      ∂(centeredBivariateGaussianMeasure σ_X r ρ) = 0) :
    encoderMSE (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta Y =
      decoderDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceX Y +
        σ_X ^ 2 * r ^ 2 := by
  rw [encoderMSE_eq_decoderDistortion_add_of_orthog (memLp_sourceX_two σ_X r ρ)
    (memLp_sourceTheta_two σ_X r ρ) hY horth, integral_sq_sourceTheta hρ₁ hρ₂]

/-!
### Stackelberg Equilibrium, Follower Best Responses, and Lagrangian Sufficiency
-/

/-- The decoder mapping `φ ∈ Φ` is a best response to encoder `Q` if it minimizes the decoder's
MSE distortion `𝔼[(X - φ(Q(X, θ)))²]` over `Φ`. -/
def IsDecoderBestResponse (μ : Measure Ω) (X θ : Ω → ℝ) (Q : ℝ → ℝ → Z)
    (Φ : Set (Z → ℝ)) (φ : Z → ℝ) : Prop :=
  φ ∈ Φ ∧ ∀ φ' ∈ Φ,
    decoderDistortion μ X (decoderAction Q φ X θ) ≤
      decoderDistortion μ X (decoderAction Q φ' X θ)

theorem isDecoderBestResponse_def (μ : Measure Ω) (X θ : Ω → ℝ) (Q : ℝ → ℝ → Z)
    (Φ : Set (Z → ℝ)) (φ : Z → ℝ) :
    IsDecoderBestResponse μ X θ Q Φ φ =
      (φ ∈ Φ ∧ ∀ φ' ∈ Φ,
        decoderDistortion μ X (decoderAction Q φ X θ) ≤
          decoderDistortion μ X (decoderAction Q φ' X θ)) := by rfl

@[simp, grind =]
theorem isDecoderBestResponse_iff (μ : Measure Ω) (X θ : Ω → ℝ) (Q : ℝ → ℝ → Z)
    (Φ : Set (Z → ℝ)) (φ : Z → ℝ) :
    IsDecoderBestResponse μ X θ Q Φ φ ↔
      φ ∈ Φ ∧ ∀ φ' ∈ Φ,
        decoderDistortion μ X (decoderAction Q φ X θ) ≤
          decoderDistortion μ X (decoderAction Q φ' X θ) := Iff.rfl

/-- The eavesdropper estimator `γ ∈ Γ` is a best response to encoder `Q` if it minimizes the
eavesdropper's MSE distortion `𝔼[(θ - γ(Q(X, θ)))²]` over `Γ`. -/
def IsEavesdropperBestResponse (μ : Measure Ω) (X θ : Ω → ℝ) (Q : ℝ → ℝ → Z)
    (Γ : Set (Z → ℝ)) (γ : Z → ℝ) : Prop :=
  γ ∈ Γ ∧ ∀ γ' ∈ Γ,
    eavesdropperDistortion μ θ (eavesdropperEstimate Q γ X θ) ≤
      eavesdropperDistortion μ θ (eavesdropperEstimate Q γ' X θ)

theorem isEavesdropperBestResponse_def (μ : Measure Ω) (X θ : Ω → ℝ) (Q : ℝ → ℝ → Z)
    (Γ : Set (Z → ℝ)) (γ : Z → ℝ) :
    IsEavesdropperBestResponse μ X θ Q Γ γ =
      (γ ∈ Γ ∧ ∀ γ' ∈ Γ,
        eavesdropperDistortion μ θ (eavesdropperEstimate Q γ X θ) ≤
          eavesdropperDistortion μ θ (eavesdropperEstimate Q γ' X θ)) := by rfl

@[simp, grind =]
theorem isEavesdropperBestResponse_iff (μ : Measure Ω) (X θ : Ω → ℝ) (Q : ℝ → ℝ → Z)
    (Γ : Set (Z → ℝ)) (γ : Z → ℝ) :
    IsEavesdropperBestResponse μ X θ Q Γ γ ↔
      γ ∈ Γ ∧ ∀ γ' ∈ Γ,
        eavesdropperDistortion μ θ (eavesdropperEstimate Q γ X θ) ≤
          eavesdropperDistortion μ θ (eavesdropperEstimate Q γ' X θ) := Iff.rfl

/-- Two-player follower utility profile `(φ, γ) ↦ (-D_D, -D_θ)` at a fixed encoder `Q`, bridging
Section II-B follower optimality to `GameTheory.IsBestResponseOn`. -/
noncomputable def followerGameUtility (μ : Measure Ω) (X θ : Ω → ℝ) (Q : ℝ → ℝ → Z)
    (i : Fin 2) (strat : Fin 2 → Z → ℝ) : ℝ :=
  if i = 0 then -decoderDistortion μ X (decoderAction Q (strat 0) X θ)
  else -eavesdropperDistortion μ θ (eavesdropperEstimate Q (strat 1) X θ)

/-- Decoder best-response optimality coincides with `GameTheory.IsBestResponseOn` for player `0`
in `followerGameUtility`. -/
theorem isDecoderBestResponse_iff_isBestResponseOn (μ : Measure Ω) (X θ : Ω → ℝ) (Q : ℝ → ℝ → Z)
    (Φ Γ : Set (Z → ℝ)) (φ γ : Z → ℝ) :
    IsDecoderBestResponse μ X θ Q Φ φ ↔
      GameTheory.IsBestResponseOn (fun i ↦ if i = 0 then Φ else Γ)
        (followerGameUtility μ X θ Q) 0 ![φ, γ] φ := by
  simp [IsDecoderBestResponse, GameTheory.isBestResponseOn_iff, followerGameUtility,
    neg_le_neg_iff]

/-- Eavesdropper best-response optimality coincides with `GameTheory.IsBestResponseOn` for player
`1` in `followerGameUtility`. -/
theorem isEavesdropperBestResponse_iff_isBestResponseOn (μ : Measure Ω) (X θ : Ω → ℝ)
    (Q : ℝ → ℝ → Z) (Φ Γ : Set (Z → ℝ)) (φ γ : Z → ℝ) :
    IsEavesdropperBestResponse μ X θ Q Γ γ ↔
      GameTheory.IsBestResponseOn (fun i ↦ if i = 0 then Φ else Γ)
        (followerGameUtility μ X θ Q) 1 ![φ, γ] γ := by
  simp [IsEavesdropperBestResponse, GameTheory.isBestResponseOn_iff, followerGameUtility,
    neg_le_neg_iff]

/-- Three-player Stackelberg equilibrium (Section II-B): the leader chooses an admissible encoder
`Q ∈ 𝒬` anticipating follower best responses `φ ∈ Φ` and `γ ∈ Γ`, satisfies the privacy
constraint `D_θ ≥ C`, and minimizes `D_E` among all privacy-feasible best-response triples. -/
def IsStackelbergEquilibrium (μ : Measure Ω) (X θ : Ω → ℝ) (𝒬 : Set (ℝ → ℝ → Z))
    (Φ Γ : Set (Z → ℝ)) (C : ℝ) (Q : ℝ → ℝ → Z) (φ γ : Z → ℝ) : Prop :=
  Q ∈ 𝒬 ∧
    IsDecoderBestResponse μ X θ Q Φ φ ∧
    IsEavesdropperBestResponse μ X θ Q Γ γ ∧
    satisfiesPrivacyConstraint μ θ (eavesdropperEstimate Q γ X θ) C ∧
    ∀ Q' ∈ 𝒬, ∀ φ' γ',
      IsDecoderBestResponse μ X θ Q' Φ φ' →
      IsEavesdropperBestResponse μ X θ Q' Γ γ' →
      satisfiesPrivacyConstraint μ θ (eavesdropperEstimate Q' γ' X θ) C →
      encoderMSE μ X θ (decoderAction Q φ X θ) ≤
        encoderMSE μ X θ (decoderAction Q' φ' X θ)

theorem isStackelbergEquilibrium_def (μ : Measure Ω) (X θ : Ω → ℝ) (𝒬 : Set (ℝ → ℝ → Z))
    (Φ Γ : Set (Z → ℝ)) (C : ℝ) (Q : ℝ → ℝ → Z) (φ γ : Z → ℝ) :
    IsStackelbergEquilibrium μ X θ 𝒬 Φ Γ C Q φ γ =
      (Q ∈ 𝒬 ∧
        IsDecoderBestResponse μ X θ Q Φ φ ∧
        IsEavesdropperBestResponse μ X θ Q Γ γ ∧
        satisfiesPrivacyConstraint μ θ (eavesdropperEstimate Q γ X θ) C ∧
        ∀ Q' ∈ 𝒬, ∀ φ' γ',
          IsDecoderBestResponse μ X θ Q' Φ φ' →
          IsEavesdropperBestResponse μ X θ Q' Γ γ' →
          satisfiesPrivacyConstraint μ θ (eavesdropperEstimate Q' γ' X θ) C →
          encoderMSE μ X θ (decoderAction Q φ X θ) ≤
            encoderMSE μ X θ (decoderAction Q' φ' X θ)) := by rfl

/-- Canonical bilevel optimization formulation of the three-player strategic communication game
using `Optimization.Bilevel.BilevelProgram`, with upper variable `Q` minimizing `D_E` subject to
`Q ∈ 𝒬` and `D_θ ≥ C`, and lower variable `(φ, γ)` minimizing `D_D + D_θ` over `Φ × Γ`. -/
noncomputable def strategicCommBilevelProgram (μ : Measure Ω) (X θ : Ω → ℝ)
    (𝒬 : Set (ℝ → ℝ → Z)) (Φ Γ : Set (Z → ℝ)) (C : ℝ) :
    Optimization.Bilevel.BilevelProgram (ℝ → ℝ → Z) ((Z → ℝ) × (Z → ℝ)) (Fin 2) (Fin 2) :=
  let _ := Classical.propDecidable
  { upperObj := fun Q fg ↦ encoderMSE μ X θ (decoderAction Q fg.1 X θ)
    lowerObj := fun Q fg ↦
      decoderDistortion μ X (decoderAction Q fg.1 X θ) +
        eavesdropperDistortion μ θ (eavesdropperEstimate Q fg.2 X θ)
    upperCon := fun p Q fg ↦
      if p = 0 then (if Q ∈ 𝒬 then 0 else 1)
      else C - eavesdropperDistortion μ θ (eavesdropperEstimate Q fg.2 X θ)
    lowerCon := fun q _ fg ↦
      if q = 0 then (if fg.1 ∈ Φ then 0 else 1) else (if fg.2 ∈ Γ then 0 else 1) }

private theorem mem_lowerFeasibleSet_strategicCommBilevelProgram_iff
    {μ : Measure Ω} {X θ : Ω → ℝ} {𝒬 : Set (ℝ → ℝ → Z)} {Φ Γ : Set (Z → ℝ)} {C : ℝ}
    {Q : ℝ → ℝ → Z} {fg : (Z → ℝ) × (Z → ℝ)} :
    fg ∈ (strategicCommBilevelProgram μ X θ 𝒬 Φ Γ C).lowerFeasibleSet Q ↔
      fg.1 ∈ Φ ∧ fg.2 ∈ Γ := by
  classical
  rw [Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff, Fin.forall_fin_two]
  dsimp [strategicCommBilevelProgram]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte, h10]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by by_contra h; simp only [h, ↓reduceIte] at h0; norm_num at h0,
      by by_contra h; simp only [h, ↓reduceIte] at h1; norm_num at h1⟩
  · rintro ⟨hφ, hγ⟩
    exact ⟨by simp [hφ], by simp [hγ]⟩

private theorem mem_constraintSet_strategicCommBilevelProgram_iff
    {μ : Measure Ω} {X θ : Ω → ℝ} {𝒬 : Set (ℝ → ℝ → Z)} {Φ Γ : Set (Z → ℝ)} {C : ℝ}
    {z : (ℝ → ℝ → Z) × ((Z → ℝ) × (Z → ℝ))} :
    z ∈ (strategicCommBilevelProgram μ X θ 𝒬 Φ Γ C).constraintSet ↔
      z.1 ∈ 𝒬 ∧
        satisfiesPrivacyConstraint μ θ (eavesdropperEstimate z.1 z.2.2 X θ) C ∧
        z.2.1 ∈ Φ ∧ z.2.2 ∈ Γ := by
  classical
  rw [Optimization.Bilevel.BilevelProgram.mem_constraintSet_iff,
    Fin.forall_fin_two, Fin.forall_fin_two, satisfiesPrivacyConstraint_iff]
  dsimp [strategicCommBilevelProgram]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte, h10]
  constructor
  · rintro ⟨⟨hQ, hC⟩, ⟨hφ, hγ⟩⟩
    exact ⟨by by_contra h; simp only [h, ↓reduceIte] at hQ; norm_num at hQ,
      by linarith,
      by by_contra h; simp only [h, ↓reduceIte] at hφ; norm_num at hφ,
      by by_contra h; simp only [h, ↓reduceIte] at hγ; norm_num at hγ⟩
  · rintro ⟨hQ, hC, hφ, hγ⟩
    exact ⟨⟨by simp [hQ], sub_nonpos.mpr hC⟩, ⟨by simp [hφ], by simp [hγ]⟩⟩

/-- The joint follower reaction set of `strategicCommBilevelProgram` consists precisely of pairs
`(φ, γ)` of simultaneous decoder and eavesdropper best responses. -/
theorem mem_reactionSet_strategicCommBilevelProgram_iff
    (μ : Measure Ω) (X θ : Ω → ℝ) (𝒬 : Set (ℝ → ℝ → Z)) (Φ Γ : Set (Z → ℝ)) (C : ℝ)
    (Q : ℝ → ℝ → Z) (φ γ : Z → ℝ) :
    (φ, γ) ∈ (strategicCommBilevelProgram μ X θ 𝒬 Φ Γ C).reactionSet Q ↔
      IsDecoderBestResponse μ X θ Q Φ φ ∧ IsEavesdropperBestResponse μ X θ Q Γ γ := by
  rw [Optimization.Bilevel.BilevelProgram.mem_reactionSet_iff,
    mem_lowerFeasibleSet_strategicCommBilevelProgram_iff]
  simp only [strategicCommBilevelProgram, IsDecoderBestResponse, IsEavesdropperBestResponse]
  constructor
  · rintro ⟨⟨hφ, hγ⟩, hmin⟩
    refine ⟨⟨hφ, fun φ' hφ' ↦ ?_⟩, ⟨hγ, fun γ' hγ' ↦ ?_⟩⟩
    · have h := hmin (φ', γ)
        (mem_lowerFeasibleSet_strategicCommBilevelProgram_iff.mpr ⟨hφ', hγ⟩)
      dsimp at h; linarith
    · have h := hmin (φ, γ')
        (mem_lowerFeasibleSet_strategicCommBilevelProgram_iff.mpr ⟨hφ, hγ'⟩)
      dsimp at h; linarith
  · rintro ⟨⟨hφ, hD⟩, ⟨hγ, hE⟩⟩
    refine ⟨⟨hφ, hγ⟩, fun fg hfg ↦ ?_⟩
    rcases mem_lowerFeasibleSet_strategicCommBilevelProgram_iff.mp hfg with ⟨hφ', hγ'⟩
    exact add_le_add (hD fg.1 hφ') (hE fg.2 hγ')

/-- Equivalence between `IsStackelbergEquilibrium` and optimistic bilevel optimality of
`strategicCommBilevelProgram`. -/
theorem isOptimisticOptimum_strategicCommBilevelProgram_iff
    (μ : Measure Ω) (X θ : Ω → ℝ) (𝒬 : Set (ℝ → ℝ → Z)) (Φ Γ : Set (Z → ℝ)) (C : ℝ)
    (Q : ℝ → ℝ → Z) (φ γ : Z → ℝ) :
    (strategicCommBilevelProgram μ X θ 𝒬 Φ Γ C).IsOptimisticOptimum (Q, (φ, γ)) ↔
      IsStackelbergEquilibrium μ X θ 𝒬 Φ Γ C Q φ γ := by
  rw [Optimization.Bilevel.BilevelProgram.isOptimisticOptimum_iff,
    Optimization.Bilevel.BilevelProgram.mem_inducibleRegion_iff,
    mem_constraintSet_strategicCommBilevelProgram_iff,
    mem_reactionSet_strategicCommBilevelProgram_iff]
  simp only [IsStackelbergEquilibrium]
  constructor
  · rintro ⟨⟨⟨hQ, hC, _, _⟩, ⟨hD, hE⟩⟩, hmin⟩
    refine ⟨hQ, hD, hE, hC, fun Q' hQ' φ' γ' hD' hE' hC' ↦ ?_⟩
    refine hmin (Q', (φ', γ')) ?_
    rw [Optimization.Bilevel.BilevelProgram.mem_inducibleRegion_iff,
      mem_constraintSet_strategicCommBilevelProgram_iff,
      mem_reactionSet_strategicCommBilevelProgram_iff]
    exact ⟨⟨hQ', hC', hD'.1, hE'.1⟩, ⟨hD', hE'⟩⟩
  · rintro ⟨hQ, hD, hE, hC, hmin⟩
    refine ⟨⟨⟨hQ, hC, hD.1, hE.1⟩, ⟨hD, hE⟩⟩, ?_⟩
    rintro ⟨Q', ⟨φ', γ'⟩⟩ hw
    rw [Optimization.Bilevel.BilevelProgram.mem_inducibleRegion_iff,
      mem_constraintSet_strategicCommBilevelProgram_iff,
      mem_reactionSet_strategicCommBilevelProgram_iff] at hw
    rcases hw with ⟨⟨hQ', hC', _, _⟩, ⟨hD', hE'⟩⟩
    exact hmin Q' hQ' φ' γ' hD' hE' hC'

/-- Lagrangian sufficiency for the three-player Stackelberg game: any triple `(Q, φ, γ)` with
follower best responses that minimizes `encoderLagrangian ... lam` (`lam ≥ 0`), satisfies the
privacy constraint `D_θ ≥ C`, and satisfies complementary slackness `lam * (D_θ - C) = 0` is a
privacy-constrained Stackelberg equilibrium. -/
theorem isStackelbergEquilibrium_of_min_encoderLagrangian
    {μ : Measure Ω} {X θ : Ω → ℝ} {𝒬 : Set (ℝ → ℝ → Z)} {Φ Γ : Set (Z → ℝ)} {C lam : ℝ}
    {Q : ℝ → ℝ → Z} {φ γ : Z → ℝ}
    (hlam : 0 ≤ lam) (hQ : Q ∈ 𝒬)
    (hD : IsDecoderBestResponse μ X θ Q Φ φ)
    (hE : IsEavesdropperBestResponse μ X θ Q Γ γ)
    (hC : satisfiesPrivacyConstraint μ θ (eavesdropperEstimate Q γ X θ) C)
    (hCS : lam * (eavesdropperDistortion μ θ (eavesdropperEstimate Q γ X θ) - C) = 0)
    (hmin : ∀ Q' ∈ 𝒬, ∀ φ' γ',
      IsDecoderBestResponse μ X θ Q' Φ φ' →
      IsEavesdropperBestResponse μ X θ Q' Γ γ' →
      encoderLagrangian μ X θ (decoderAction Q φ X θ)
        (eavesdropperEstimate Q γ X θ) lam ≤
      encoderLagrangian μ X θ (decoderAction Q' φ' X θ)
        (eavesdropperEstimate Q' γ' X θ) lam) :
    IsStackelbergEquilibrium μ X θ 𝒬 Φ Γ C Q φ γ := by
  refine ⟨hQ, hD, hE, hC, fun Q' hQ' φ' γ' hD' hE' hC' ↦ ?_⟩
  have hLag := hmin Q' hQ' φ' γ' hD' hE'
  have hLagQ : encoderLagrangian μ X θ (decoderAction Q φ X θ)
      (eavesdropperEstimate Q γ X θ) lam =
      encoderMSE μ X θ (decoderAction Q φ X θ) - lam * C := by
    rw [encoderLagrangian_def]
    linarith [hCS]
  have hLagQ' := encoderLagrangian_le_of_satisfiesPrivacyConstraint (μ := μ)
    (X := X) (θ := θ) (Y := decoderAction Q' φ' X θ)
    (θHat := eavesdropperEstimate Q' γ' X θ) hlam hC'
  linarith

/-- Bilevel optimistic-optimum formulation of Lagrangian sufficiency. -/
theorem isOptimisticOptimum_strategicCommBilevelProgram_of_min_encoderLagrangian
    {μ : Measure Ω} {X θ : Ω → ℝ} {𝒬 : Set (ℝ → ℝ → Z)} {Φ Γ : Set (Z → ℝ)} {C lam : ℝ}
    {Q : ℝ → ℝ → Z} {φ γ : Z → ℝ}
    (hlam : 0 ≤ lam) (hQ : Q ∈ 𝒬)
    (hD : IsDecoderBestResponse μ X θ Q Φ φ)
    (hE : IsEavesdropperBestResponse μ X θ Q Γ γ)
    (hC : satisfiesPrivacyConstraint μ θ (eavesdropperEstimate Q γ X θ) C)
    (hCS : lam * (eavesdropperDistortion μ θ (eavesdropperEstimate Q γ X θ) - C) = 0)
    (hmin : ∀ Q' ∈ 𝒬, ∀ φ' γ',
      IsDecoderBestResponse μ X θ Q' Φ φ' →
      IsEavesdropperBestResponse μ X θ Q' Γ γ' →
      encoderLagrangian μ X θ (decoderAction Q φ X θ)
        (eavesdropperEstimate Q γ X θ) lam ≤
      encoderLagrangian μ X θ (decoderAction Q' φ' X θ)
        (eavesdropperEstimate Q' γ' X θ) lam) :
    (strategicCommBilevelProgram μ X θ 𝒬 Φ Γ C).IsOptimisticOptimum (Q, (φ, γ)) :=
  (isOptimisticOptimum_strategicCommBilevelProgram_iff μ X θ 𝒬 Φ Γ C Q φ γ).mpr
    (isStackelbergEquilibrium_of_min_encoderLagrangian hlam hQ hD hE hC hCS hmin)

end CommunicationGame

end Papers.arxiv_2506_06321
