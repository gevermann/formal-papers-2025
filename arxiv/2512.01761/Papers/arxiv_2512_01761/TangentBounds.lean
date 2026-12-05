module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian Tangent Minorants, Majorants, and First Integral Bounds (`arXiv:2512.01761` Sections 1–2)

Formalization of Sections 1 and 2 of Solal Martin, Emilie Chouzenoux, and Víctor Elvira,
*A novel sequential method for building upper and lower bounds of moments of distributions*
(`arXiv:2512.01761v2`) under standard Lean axioms, covering unnormalized log-densities, moment
integrals, Gaussian densities, tangent minorants and majorants, majorant/minorant curvature
assumptions, all five benchmark potentials (including counterexamples and repaired curvature for
the hyperbolic potential), automatic derivative continuity and integrability, and
single-tangency-point integral bounds.

## Main declarations

- **Problem statement & densities**: `unnormLogDensity`, `momentIntegral`, `normConst`,
  `monomialFun`, `funPosPart`, `funNegPart`, `gaussDensity`, `IsTangentMinorantAt`,
  `IsTangentMajorantAt`.
- **Curvature assumptions & structural properties**: `HasMajorantCurvature`,
  `HasMinorantCurvature`, `hasMajorantCurvature_of_lipschitzWith_deriv`,
  `HasMajorantCurvature.sum`, `continuous_deriv_of_curvatures`.
- **Benchmark potentials**: `quadPotential`, `hyperbolicPotential`, `huberPotential`,
  `huberCurvature`, `logisticPotential`, `logisticPsi`, `cauchyPotential`, `cauchyCurvature`,
  together with their derivative and curvature theorems and counterexamples for the printed
  hyperbolic formula.
- **Gaussian tangent approximations & first integral bounds**: `minorantSigma`, `minorantMean`,
  `minorantScale`, `gaussMinorant`, `majorantSigma`, `majorantMean`, `majorantScale`,
  `gaussMajorant`, `isTangentMinorantAt_gaussMinorant`, `isTangentMajorantAt_gaussMajorant`,
  `singleLowerBound`, `singleUpperBound`, `singleLowerBound_le_momentIntegral`,
  `momentIntegral_le_singleUpperBound`,
  `sSup_singleLowerBound_le_momentIntegral_le_sInf_singleUpperBound`.

## Source correspondence

- Section 1 (`01_Problem_Statement.tex`): `\eqref{integral_interest}`, `\eqref{eq:boundsgene}`,
  `\eqref{eq:monomial}`.
- Section 2.1 (`02a_intro_gaussbound.tex`): `\eqref{eq_minor}`, `\eqref{eq_major}`, and Gaussian
  density `g(x; \mu, \sigma)`.
- Section 2.2 (`02b_minorant_gaussbound.tex`): Assumption `\ref{assump1}`, descent lemma, sum
  stability, Table `\ref{tab:Assumption1}`, Lemma `\ref{lem:ass1}`.
- Section 2.3 (`02c_majorant_gaussbound.tex`): Assumption `\ref{assump2}`, strong convexity
  criteria, Lemma `\ref{lem:ass2}`.
- Section 2.4 (`02d_discussion_gaussbound.tex`): `\eqref{eq_majmin0}`, positive/negative part
  decomposition, `\eqref{eq:bound_I}`, `\eqref{eq:bound1}`.

## Formalization notes

In Table 1 (`02b_minorant_gaussbound.tex`, line 27), the hyperbolic potential
`\phi(x) = (1 + x^2 / \delta^2)^{1/2}` is listed with derivative
`(x / \delta^2) (1 + x^2 / \delta^2)^{-3/2}` and curvature
`\beta(t) = \delta^{-2} (1 + t^2 / \delta^2)^{-3/2}`; the exponent `-3/2` should be `-1/2`.
See `not_hasMajorantCurvature_hyperbolicPotential_printed` and
`hasMajorantCurvature_hyperbolicPotential` for counterexamples and the sharp repaired statement.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_01761
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
/-! ### Section 1: Problem Statement, Positive/Negative Parts, and Gaussian Density -/
section ProblemStatement

/-- Unnormalized density `\pi(x) = \exp(-\phi(x))` associated to a potential `\phi`. -/
@[expose] def unnormLogDensity (φ : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-φ x)
theorem unnormLogDensity_def (φ : ℝ → ℝ) : unnormLogDensity φ = fun x ↦ Real.exp (-φ x) := by rfl
@[grind =] theorem unnormLogDensity_apply (φ : ℝ → ℝ) (x : ℝ) :
    unnormLogDensity φ x = Real.exp (-φ x) := by rfl
/-- `unnormLogDensity φ x` is strictly positive everywhere. -/
theorem unnormLogDensity_pos (φ : ℝ → ℝ) (x : ℝ) : 0 < unnormLogDensity φ x := Real.exp_pos (-φ x)
/-- `unnormLogDensity φ x` is everywhere nonnegative. -/
theorem unnormLogDensity_nonneg (φ : ℝ → ℝ) (x : ℝ) :
    0 ≤ unnormLogDensity φ x := (unnormLogDensity_pos φ x).le
/-- Unnormalized moment integral `\mathcal{I} = \int_{\mathbb{R}} f(x) \exp(-\phi(x)) \, dx`. -/
@[expose] def momentIntegral (f φ : ℝ → ℝ) : ℝ := ∫ x : ℝ, f x * unnormLogDensity φ x
theorem momentIntegral_def (f φ : ℝ → ℝ) :
    momentIntegral f φ = ∫ x : ℝ, f x * unnormLogDensity φ x := by rfl
/-- Normalization constant `\mathcal{Z} = \int_{\mathbb{R}} \exp(-\phi(x)) \, dx`. -/
def normConst (φ : ℝ → ℝ) : ℝ := ∫ x : ℝ, unnormLogDensity φ x
theorem normConst_def (φ : ℝ → ℝ) : normConst φ = ∫ x : ℝ, unnormLogDensity φ x := by rfl
/-- For `f = 1`, `momentIntegral` equals `normConst`. -/
@[simp, grind =] theorem momentIntegral_const_one (φ : ℝ → ℝ) :
    momentIntegral (fun _ ↦ 1) φ = normConst φ := by simp [momentIntegral_def, normConst_def]
/-- Monomial test function `x \mapsto x^k` for `k \in \mathbb{N}`. -/
def monomialFun (k : ℕ) (x : ℝ) : ℝ := x ^ k
theorem monomialFun_def (k : ℕ) : monomialFun k = fun x : ℝ ↦ x ^ k := by rfl
@[grind =] theorem monomialFun_apply (k : ℕ) (x : ℝ) : monomialFun k x = x ^ k := by rfl
/-- For `k = 0`, the monomial moment integral equals `normConst`. -/
@[simp, grind =] theorem momentIntegral_monomialFun_zero (φ : ℝ → ℝ) :
    momentIntegral (monomialFun 0) φ = normConst φ := by
  simp [momentIntegral_def, normConst_def, monomialFun_apply]
/-- Pointwise positive part `f^+(x) = \max(f(x), 0)`, abbreviating Mathlib's `posPart`. -/
abbrev funPosPart (f : ℝ → ℝ) : ℝ → ℝ := f⁺
theorem funPosPart_def (f : ℝ → ℝ) : funPosPart f = fun x ↦ max (f x) 0 := rfl
@[grind =] theorem funPosPart_apply (f : ℝ → ℝ) (x : ℝ) :
    funPosPart f x = max (f x) 0 := Pi.posPart_apply f x
/-- Pointwise negative part `f^-(x) = \max(-f(x), 0)`, abbreviating Mathlib's `negPart`. -/
abbrev funNegPart (f : ℝ → ℝ) : ℝ → ℝ := f⁻
theorem funNegPart_def (f : ℝ → ℝ) : funNegPart f = fun x ↦ max (-f x) 0 := rfl
@[grind =] theorem funNegPart_apply (f : ℝ → ℝ) (x : ℝ) :
    funNegPart f x = max (-f x) 0 := Pi.negPart_apply f x
/-- `funPosPart f x` is nonnegative. -/
theorem funPosPart_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ funPosPart f x := posPart_nonneg (f x)
/-- `funNegPart f x` is nonnegative. -/
theorem funNegPart_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ funNegPart f x := negPart_nonneg (f x)
/-- Decomposition `f^+(x) - f^-(x) = f(x)`. -/
theorem funPosPart_sub_funNegPart (f : ℝ → ℝ) (x : ℝ) : funPosPart f x - funNegPart f x = f x :=
  posPart_sub_negPart (f x)
/-- Decomposition `f^+(x) + f^-(x) = |f(x)|`. -/
theorem funPosPart_add_funNegPart (f : ℝ → ℝ) (x : ℝ) :
    funPosPart f x + funNegPart f x = |f x| :=
  posPart_add_negPart (f x)
/-- Univariate Gaussian pdf `(2\pi\sigma^2)^{-1/2} \exp(-(x-\mu)^2/(2\sigma^2))`,
abbreviating Mathlib's `ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩`. -/
abbrev gaussDensity (μ σ : ℝ) : ℝ → ℝ := gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩
theorem gaussDensity_def (μ σ : ℝ) : gaussDensity μ σ =
    fun x ↦ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) :=
  gaussianPDFReal_def μ ⟨σ ^ 2, sq_nonneg σ⟩
@[grind =] theorem gaussDensity_apply (μ σ x : ℝ) : gaussDensity μ σ x =
    (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := rfl
/-- Identification of `gaussDensity μ σ` with `gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem gaussDensity_eq_gaussianPDFReal (μ σ x : ℝ) :
    gaussDensity μ σ x = gaussianPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) x := rfl
/-- For `0 < σ`, `gaussDensity μ σ x` is strictly positive everywhere. -/
theorem gaussDensity_pos {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) : 0 < gaussDensity μ σ x :=
  gaussianPDFReal_pos μ ⟨σ ^ 2, sq_nonneg σ⟩ x (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne'))
/-- `gaussDensity μ σ x` is everywhere nonnegative. -/
theorem gaussDensity_nonneg (μ σ x : ℝ) : 0 ≤ gaussDensity μ σ x :=
  gaussianPDFReal_nonneg μ ⟨σ ^ 2, sq_nonneg σ⟩ x
/-- Reflection identity `gaussDensity μ σ (-x) = gaussDensity (-μ) σ x`. -/
theorem gaussDensity_neg (μ σ x : ℝ) : gaussDensity μ σ (-x) = gaussDensity (-μ) σ x := by
  simp only [gaussDensity_apply]; congr 2; ring_nf
/-- Continuity of `x ↦ gaussDensity μ σ x`. -/
@[continuity, fun_prop] theorem continuous_gaussDensity (μ σ : ℝ) :
    Continuous (gaussDensity μ σ) := by rw [gaussDensity_def]; fun_prop
/-- Lebesgue integrability of `x ↦ gaussDensity μ σ x` for `0 < σ`. -/
theorem integrable_gaussDensity {σ : ℝ} (_hσ : 0 < σ) (μ : ℝ) : Integrable (gaussDensity μ σ) :=
  integrable_gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩
/-- Normalization `∫ x, gaussDensity μ σ x = 1` when `0 < σ`. -/
theorem integral_gaussDensity_eq_one {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x : ℝ, gaussDensity μ σ x = 1 :=
  integral_gaussianPDFReal_eq_one μ (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne'))
/-- Every absolute moment `|x|^k` is integrable against `gaussDensity μ σ` when `0 < σ`. -/
theorem integrable_abs_pow_mul_gaussDensity {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * gaussDensity μ σ x) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have hnormpow : Integrable (fun x : ℝ ↦ ‖x‖ ^ k) (gaussianReal μ v) := by
    simpa using (memLp_id_gaussianReal (k : ℝ≥0) (μ := μ) (v := v)).integrable_norm_pow'
  have hwith : Integrable (fun x : ℝ ↦ |x| ^ k) (volume.withDensity (gaussianPDF μ v)) := by
    rw [← gaussianReal_of_var_ne_zero μ hv]; simpa only [Real.norm_eq_abs] using hnormpow
  rw [integrable_withDensity_iff (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hwith
  refine hwith.congr (ae_of_all _ fun x ↦ ?_)
  simp only [toReal_gaussianPDF, mul_comm (|x| ^ k)]
  rw [gaussDensity_eq_gaussianPDFReal]
/-- Function `b` is a tangent minorant to `π` at `t` if `∀ x, b x ≤ π x` and `b t = π t`. -/
@[expose] def IsTangentMinorantAt (b π : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x : ℝ, b x ≤ π x) ∧ b t = π t
theorem isTangentMinorantAt_def (b π : ℝ → ℝ) (t : ℝ) :
    IsTangentMinorantAt b π t = ((∀ x : ℝ, b x ≤ π x) ∧ b t = π t) := rfl
@[grind =] theorem isTangentMinorantAt_iff (b π : ℝ → ℝ) (t : ℝ) :
    IsTangentMinorantAt b π t ↔ (∀ x : ℝ, b x ≤ π x) ∧ b t = π t := Iff.rfl
/-- Function `b` is a tangent majorant to `π` at `t` if `∀ x, π x ≤ b x` and `b t = π t`. -/
@[expose] def IsTangentMajorantAt (b π : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x : ℝ, π x ≤ b x) ∧ b t = π t
theorem isTangentMajorantAt_def (b π : ℝ → ℝ) (t : ℝ) :
    IsTangentMajorantAt b π t = ((∀ x : ℝ, π x ≤ b x) ∧ b t = π t) := rfl
@[grind =] theorem isTangentMajorantAt_iff (b π : ℝ → ℝ) (t : ℝ) :
    IsTangentMajorantAt b π t ↔ (∀ x : ℝ, π x ≤ b x) ∧ b t = π t := Iff.rfl

end ProblemStatement
/-! ### Section 2: Majorant and Minorant Curvature Assumptions -/
section CurvatureAssumptions
/-- Quadratic majorant curvature condition: `φ` is differentiable on `ℝ`, `0 < β t`, and
`φ x ≤ φ t + deriv φ t * (x - t) + β t / 2 * (x - t) ^ 2` for all `t, x`. -/
@[expose] def HasMajorantCurvature (φ β : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ (∀ t : ℝ, 0 < β t) ∧
    ∀ t x : ℝ, φ x ≤ φ t + deriv φ t * (x - t) + β t / 2 * (x - t) ^ 2
theorem hasMajorantCurvature_def (φ β : ℝ → ℝ) : HasMajorantCurvature φ β =
    (Differentiable ℝ φ ∧ (∀ t : ℝ, 0 < β t) ∧
      ∀ t x : ℝ, φ x ≤ φ t + deriv φ t * (x - t) + β t / 2 * (x - t) ^ 2) := rfl
@[grind =] theorem hasMajorantCurvature_iff (φ β : ℝ → ℝ) : HasMajorantCurvature φ β ↔
    Differentiable ℝ φ ∧ (∀ t : ℝ, 0 < β t) ∧
      ∀ t x : ℝ, φ x ≤ φ t + deriv φ t * (x - t) + β t / 2 * (x - t) ^ 2 := Iff.rfl
/-- Equivalence between `∃ β, HasMajorantCurvature φ β` and the pointwise existential form. -/
theorem exists_hasMajorantCurvature_iff (φ : ℝ → ℝ) :
    (∃ β : ℝ → ℝ, HasMajorantCurvature φ β) ↔ Differentiable ℝ φ ∧
      ∀ t : ℝ, ∃ b > 0, ∀ x : ℝ, φ x ≤ φ t + deriv φ t * (x - t) + b / 2 * (x - t) ^ 2 :=
  ⟨fun ⟨β, hφ, hβ, hb⟩ ↦ ⟨hφ, fun t ↦ ⟨β t, hβ t, hb t⟩⟩,
    fun ⟨hφ, hex⟩ ↦ by choose β hβ hb using hex; exact ⟨β, hφ, hβ, hb⟩⟩
/-- Quadratic minorant curvature condition: `φ` is differentiable on `ℝ`, `0 < ν t`, and
`φ t + deriv φ t * (x - t) + ν t / 2 * (x - t) ^ 2 ≤ φ x` for all `t, x`. -/
@[expose] def HasMinorantCurvature (φ ν : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ (∀ t : ℝ, 0 < ν t) ∧
    ∀ t x : ℝ, φ t + deriv φ t * (x - t) + ν t / 2 * (x - t) ^ 2 ≤ φ x
theorem hasMinorantCurvature_def (φ ν : ℝ → ℝ) : HasMinorantCurvature φ ν =
    (Differentiable ℝ φ ∧ (∀ t : ℝ, 0 < ν t) ∧
      ∀ t x : ℝ, φ t + deriv φ t * (x - t) + ν t / 2 * (x - t) ^ 2 ≤ φ x) := rfl
@[grind =] theorem hasMinorantCurvature_iff (φ ν : ℝ → ℝ) : HasMinorantCurvature φ ν ↔
    Differentiable ℝ φ ∧ (∀ t : ℝ, 0 < ν t) ∧
      ∀ t x : ℝ, φ t + deriv φ t * (x - t) + ν t / 2 * (x - t) ^ 2 ≤ φ x := Iff.rfl
/-- Equivalence between `∃ ν, HasMinorantCurvature φ ν` and the pointwise existential form. -/
theorem exists_hasMinorantCurvature_iff (φ : ℝ → ℝ) :
    (∃ ν : ℝ → ℝ, HasMinorantCurvature φ ν) ↔ Differentiable ℝ φ ∧
      ∀ t : ℝ, ∃ n > 0, ∀ x : ℝ, φ t + deriv φ t * (x - t) + n / 2 * (x - t) ^ 2 ≤ φ x :=
  ⟨fun ⟨ν, hφ, hν, hb⟩ ↦ ⟨hφ, fun t ↦ ⟨ν t, hν t, hb t⟩⟩,
    fun ⟨hφ, hex⟩ ↦ by choose ν hν hb using hex; exact ⟨ν, hφ, hν, hb⟩⟩
/-- Increasing `β` pointwise preserves `HasMajorantCurvature`. -/
theorem HasMajorantCurvature.mono {φ β β' : ℝ → ℝ} (h : HasMajorantCurvature φ β)
    (hle : ∀ t : ℝ, β t ≤ β' t) : HasMajorantCurvature φ β' :=
  ⟨h.1, fun t ↦ lt_of_lt_of_le (h.2.1 t) (hle t),
    fun t x ↦ (h.2.2 t x).trans (by gcongr; exact hle t)⟩
/-- Decreasing positive `ν` pointwise preserves `HasMinorantCurvature`. -/
theorem HasMinorantCurvature.mono {φ ν ν' : ℝ → ℝ} (h : HasMinorantCurvature φ ν)
    (hpos : ∀ t : ℝ, 0 < ν' t) (hle : ∀ t : ℝ, ν' t ≤ ν t) : HasMinorantCurvature φ ν' :=
  ⟨h.1, hpos, fun t x ↦ le_trans (by gcongr; exact hle t) (h.2.2 t x)⟩
/-- Constant potentials satisfy `HasMajorantCurvature` with any positive curvature function. -/
theorem hasMajorantCurvature_const (c : ℝ) {β : ℝ → ℝ} (hβ : ∀ t : ℝ, 0 < β t) :
    HasMajorantCurvature (fun _ ↦ c) β := by
  refine ⟨differentiable_const c, hβ, fun t x ↦ ?_⟩
  simp only [deriv_const', zero_mul, add_zero, le_add_iff_nonneg_right]
  exact mul_nonneg (div_nonneg (hβ t).le zero_le_two) (sq_nonneg _)
/-- Adding a constant preserves `HasMajorantCurvature`. -/
theorem HasMajorantCurvature.add_const {φ β : ℝ → ℝ} (h : HasMajorantCurvature φ β) (c : ℝ) :
    HasMajorantCurvature (fun x ↦ φ x + c) β := by
  refine ⟨h.1.add (differentiable_const c), h.2.1, fun t x ↦ ?_⟩
  rw [show deriv (fun y ↦ φ y + c) t = deriv φ t by simp]; linarith [h.2.2 t x]
/-- Scaling by `0 < c` scales majorant curvature by `c`. -/
theorem HasMajorantCurvature.const_mul {φ β : ℝ → ℝ} (h : HasMajorantCurvature φ β) {c : ℝ}
    (hc : 0 < c) : HasMajorantCurvature (fun x ↦ c * φ x) (fun t ↦ c * β t) := by
  refine ⟨h.1.const_mul c, fun t ↦ mul_pos hc (h.2.1 t), fun t x ↦ ?_⟩
  rw [show deriv (fun y ↦ c * φ y) t = c * deriv φ t by simp]; nlinarith [h.2.2 t x]
/-- Precomposition `x ↦ φ (a * x)` for `a ≠ 0` scales majorant curvature by `a ^ 2`. -/
theorem HasMajorantCurvature.comp_mul_left {φ β : ℝ → ℝ} (h : HasMajorantCurvature φ β) {a : ℝ}
    (ha : a ≠ 0) : HasMajorantCurvature (fun x ↦ φ (a * x)) (fun t ↦ a ^ 2 * β (a * t)) := by
  refine ⟨h.1.comp (differentiable_id.const_mul a),
    fun t ↦ mul_pos (sq_pos_of_ne_zero ha) (h.2.1 (a * t)), fun t x ↦ ?_⟩
  have hderiv : deriv (fun y ↦ φ (a * y)) t = a * deriv φ (a * t) := by
    have hmul : HasDerivAt (fun y : ℝ ↦ a * y) a t := by simpa using (hasDerivAt_id t).const_mul a
    exact ((h.1 (a * t)).hasDerivAt.comp t hmul).deriv.trans (mul_comm _ _)
  rw [hderiv]; have hbd := h.2.2 (a * t) (a * x)
  have h1 : a * deriv φ (a * t) * (x - t) = deriv φ (a * t) * (a * x - a * t) := by ring
  have h2 : a ^ 2 * β (a * t) / 2 * (x - t) ^ 2 = β (a * t) / 2 * (a * x - a * t) ^ 2 := by ring
  linarith
/-- Binary sum stability of `HasMajorantCurvature`. -/
theorem HasMajorantCurvature.add {φ₁ φ₂ β₁ β₂ : ℝ → ℝ}
    (h₁ : HasMajorantCurvature φ₁ β₁) (h₂ : HasMajorantCurvature φ₂ β₂) :
    HasMajorantCurvature (fun x ↦ φ₁ x + φ₂ x) (fun t ↦ β₁ t + β₂ t) := by
  refine ⟨h₁.1.add h₂.1, fun t ↦ add_pos (h₁.2.1 t) (h₂.2.1 t), fun t x ↦ ?_⟩
  have hd : deriv (fun y ↦ φ₁ y + φ₂ y) t = deriv φ₁ t + deriv φ₂ t :=
    ((h₁.1 t).hasDerivAt.add (h₂.1 t).hasDerivAt).deriv
  rw [hd]; linarith [h₁.2.2 t x, h₂.2.2 t x]
/-- Finite-sum stability of `HasMajorantCurvature` over a nonempty `Finset`. -/
theorem HasMajorantCurvature.sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {φ β : ι → ℝ → ℝ} (h : ∀ j ∈ s, HasMajorantCurvature (φ j) (β j)) :
    HasMajorantCurvature (fun x ↦ ∑ j ∈ s, φ j x) (fun t ↦ ∑ j ∈ s, β j t) := by
  refine ⟨fun x ↦ (HasDerivAt.fun_sum fun j hj ↦ ((h j hj).1 x).hasDerivAt).differentiableAt,
    fun t ↦ Finset.sum_pos (fun j hj ↦ (h j hj).2.1 t) hs, fun t x ↦ ?_⟩
  rw [(HasDerivAt.fun_sum fun j hj ↦ ((h j hj).1 t).hasDerivAt).deriv, Finset.sum_mul,
    Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj ↦ (h j hj).2.2 t x

private lemma nonneg_of_hasDerivAt_sign_around {g g' : ℝ → ℝ} {t : ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (hg0 : g t = 0)
    (hright : ∀ s : ℝ, t ≤ s → 0 ≤ g' s) (hleft : ∀ s : ℝ, s ≤ t → g' s ≤ 0) (x : ℝ) :
    0 ≤ g x := by
  rcases le_total t x with htx | hxt
  · have hm : MonotoneOn g (Ici t) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t)
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ (hg s).hasDerivWithinAt)
      (fun s hs ↦ hright s (le_of_lt (by simpa [interior_Ici] using hs)))
    exact hg0 ▸ hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr htx) htx
  · have ha : AntitoneOn g (Iic t) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic t)
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ (hg s).hasDerivWithinAt)
      (fun s hs ↦ hleft s (le_of_lt (by simpa [interior_Iic] using hs)))
    exact hg0 ▸ ha (mem_Iic.mpr hxt) (mem_Iic.mpr le_rfl) hxt

private lemma hasDerivAt_quad_approx (a b c t s : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a + b * (y - t) + c / 2 * (y - t) ^ 2) (b + c * (s - t)) s := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a + b * (y - t)) b s := by
    simpa using (((hasDerivAt_id s).sub_const t).const_mul b).const_add a
  have h2 : HasDerivAt (fun y : ℝ ↦ c / 2 * (y - t) ^ 2) (c * (s - t)) s := by
    refine (((hasDerivAt_id s).sub_const t).pow 2 |>.const_mul (c / 2)).congr_deriv ?_
    change c / 2 * (2 * (s - t) ^ (2 - 1) * 1) = c * (s - t); ring
  exact h1.add h2
/-- One-dimensional descent lemma: if `φ` is differentiable with `L`-Lipschitz derivative and
`∀ t, 0 < β t ∧ (L : ℝ) ≤ β t`, then `HasMajorantCurvature φ β`. -/
theorem hasMajorantCurvature_of_lipschitzWith_deriv {φ β : ℝ → ℝ} {L : ℝ≥0}
    (hφ : Differentiable ℝ φ) (hlip : LipschitzWith L (deriv φ))
    (hβ : ∀ t : ℝ, 0 < β t ∧ (L : ℝ) ≤ β t) : HasMajorantCurvature φ β := by
  refine ⟨hφ, fun t ↦ (hβ t).1, fun t x ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ φ t + deriv φ t * (s - t) + (L : ℝ) / 2 * (s - t) ^ 2 - φ s
  let g' : ℝ → ℝ := fun s ↦ deriv φ t + (L : ℝ) * (s - t) - deriv φ s
  have hgr : ∀ s : ℝ, t ≤ s → 0 ≤ g' s := fun s hts ↦ by
    have hd : |deriv φ s - deriv φ t| ≤ (L : ℝ) * (s - t) := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] using hlip.dist_le_mul s t
    dsimp [g']; linarith [(abs_le.mp hd).2]
  have hgl : ∀ s : ℝ, s ≤ t → g' s ≤ 0 := fun s hst ↦ by
    have hd : |deriv φ t - deriv φ s| ≤ (L : ℝ) * (t - s) := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] using hlip.dist_le_mul t s
    dsimp [g']; linarith [(abs_le.mp hd).2]
  have hn := nonneg_of_hasDerivAt_sign_around
    (fun s ↦ (hasDerivAt_quad_approx (φ t) (deriv φ t) (L : ℝ) t s).sub (hφ s).hasDerivAt)
    (show g t = 0 by simp [g]) hgr hgl x
  have hbL : φ x ≤ φ t + deriv φ t * (x - t) + (L : ℝ) / 2 * (x - t) ^ 2 := by
    dsimp [g] at hn; linarith
  exact hbL.trans (by gcongr; exact (hβ t).2)
/-- Twice-differentiable criterion for `HasMajorantCurvature`: `0 < β_max` and
`∀ x, deriv (deriv φ) x ≤ β_max` imply `HasMajorantCurvature φ (fun _ ↦ β_max)`. -/
theorem hasMajorantCurvature_of_deriv2_le {φ : ℝ → ℝ} {β_max : ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ)) (hpos : 0 < β_max)
    (hbound : ∀ x : ℝ, deriv (deriv φ) x ≤ β_max) : HasMajorantCurvature φ (fun _ ↦ β_max) := by
  refine ⟨hφ, fun _ ↦ hpos, fun t x ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ φ t + deriv φ t * (s - t) + β_max / 2 * (s - t) ^ 2 - φ s
  let g' : ℝ → ℝ := fun s ↦ deriv φ t + β_max * (s - t) - deriv φ s
  have hg'_d : ∀ s : ℝ, HasDerivAt g' (β_max - deriv (deriv φ) s) s := fun s ↦ by
    have h1 : HasDerivAt (fun s ↦ deriv φ t + β_max * (s - t)) β_max s := by
      simpa using (((hasDerivAt_id s).sub_const t).const_mul β_max).const_add (deriv φ t)
    exact h1.sub (hφ' s).hasDerivAt
  have hm : Monotone g' := monotone_of_hasDerivAt_nonneg hg'_d fun s ↦ sub_nonneg.mpr (hbound s)
  have hn := nonneg_of_hasDerivAt_sign_around
    (fun s ↦ (hasDerivAt_quad_approx (φ t) (deriv φ t) β_max t s).sub (hφ s).hasDerivAt)
    (show g t = 0 by simp [g]) (fun s hs ↦ (by simp [g'] : g' t = 0) ▸ hm hs)
    (fun s hs ↦ (by simp [g'] : g' t = 0) ▸ hm hs) x
  dsimp [g] at hn; linarith
/-- Twice-differentiable criterion for `HasMinorantCurvature`: `0 < ν_min` and
`∀ x, ν_min ≤ deriv (deriv φ) x` imply `HasMinorantCurvature φ (fun _ ↦ ν_min)`. -/
theorem hasMinorantCurvature_of_deriv2_ge {φ : ℝ → ℝ} {ν_min : ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ)) (hpos : 0 < ν_min)
    (hbound : ∀ x : ℝ, ν_min ≤ deriv (deriv φ) x) : HasMinorantCurvature φ (fun _ ↦ ν_min) := by
  refine ⟨hφ, fun _ ↦ hpos, fun t x ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ φ s - (φ t + deriv φ t * (s - t) + ν_min / 2 * (s - t) ^ 2)
  let g' : ℝ → ℝ := fun s ↦ deriv φ s - (deriv φ t + ν_min * (s - t))
  have hg'_d : ∀ s : ℝ, HasDerivAt g' (deriv (deriv φ) s - ν_min) s := fun s ↦
    (hφ' s).hasDerivAt.sub (by
      simpa using (((hasDerivAt_id s).sub_const t).const_mul ν_min).const_add (deriv φ t))
  have hm : Monotone g' := monotone_of_hasDerivAt_nonneg hg'_d fun s ↦ sub_nonneg.mpr (hbound s)
  have hn := nonneg_of_hasDerivAt_sign_around
    (fun s ↦ (hφ s).hasDerivAt.sub (hasDerivAt_quad_approx (φ t) (deriv φ t) ν_min t s))
    (show g t = 0 by simp [g]) (fun s hs ↦ (by simp [g'] : g' t = 0) ▸ hm hs)
    (fun s hs ↦ (by simp [g'] : g' t = 0) ▸ hm hs) x
  dsimp [g] at hn; linarith
/-- Strong convexity on `ℝ` with `0 < m` and differentiability imply
`HasMinorantCurvature φ (fun _ ↦ m)`. -/
theorem hasMinorantCurvature_of_strongConvexOn {φ : ℝ → ℝ} {m : ℝ}
    (hφ : Differentiable ℝ φ) (hm : 0 < m) (hsc : StrongConvexOn Set.univ m φ) :
    HasMinorantCurvature φ (fun _ ↦ m) := by
  refine ⟨hφ, fun _ ↦ hm, fun t x ↦ ?_⟩
  have h1 := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ t) (mem_univ x)
    (hφ t).hasFDerivAt.hasFDerivWithinAt
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm, Real.norm_eq_abs, sq_abs] at h1; exact h1

private lemma convexOn_univ_tangent_le {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hconv : ConvexOn ℝ Set.univ φ) (t x : ℝ) :
    φ t + deriv φ t * (x - t) ≤ φ x := by
  have h1 := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
    (mem_univ t) (mem_univ x) (hφ t).hasFDerivAt.hasFDerivWithinAt
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm] at h1; linarith
/-- Any differentiable function `φ` satisfying `HasMinorantCurvature` has monotone derivative. -/
theorem HasMinorantCurvature.monotone_deriv {φ ν : ℝ → ℝ} (h : HasMinorantCurvature φ ν) :
    Monotone (deriv φ) := by
  intro t x htx; rcases eq_or_lt_of_le htx with rfl | hlt
  · exact le_rfl
  · have h1 := h.2.2 t x; have h2 := h.2.2 x t
    have hn1 : 0 ≤ ν t / 2 * (x - t) ^ 2 :=
      mul_nonneg (div_nonneg (h.2.1 t).le zero_le_two) (sq_nonneg _)
    have hn2 : 0 ≤ ν x / 2 * (t - x) ^ 2 :=
      mul_nonneg (div_nonneg (h.2.1 x).le zero_le_two) (sq_nonneg _)
    have hprod : 0 ≤ (deriv φ x - deriv φ t) * (x - t) := by nlinarith
    by_contra hgt; rw [not_le] at hgt
    have : (deriv φ x - deriv φ t) * (x - t) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hgt) (sub_pos.mpr hlt)
    linarith
/-- Any differentiable function `φ` satisfying `HasMinorantCurvature` is globally convex on `ℝ`. -/
theorem HasMinorantCurvature.convexOn_univ {φ ν : ℝ → ℝ} (h : HasMinorantCurvature φ ν) :
    ConvexOn ℝ Set.univ φ := Monotone.convexOn_univ_of_deriv h.1 h.monotone_deriv
/-- Sum of a differentiable convex function `φ₀` and `a * x ^ 2` (`0 < a`) has minorant
curvature `2 * a`. -/
theorem hasMinorantCurvature_convex_add_mul_sq {φ₀ : ℝ → ℝ} {a : ℝ}
    (hφ₀ : Differentiable ℝ φ₀) (hconv : ConvexOn ℝ Set.univ φ₀) (ha : 0 < a) :
    HasMinorantCurvature (fun x ↦ φ₀ x + a * x ^ 2) (fun _ ↦ 2 * a) := by
  refine ⟨hφ₀.add ((differentiable_id.pow 2).const_mul a), fun _ ↦ mul_pos two_pos ha, fun t x ↦ ?_⟩
  have hderiv : deriv (fun y ↦ φ₀ y + a * y ^ 2) t = deriv φ₀ t + 2 * a * t := by
    have hsq : HasDerivAt (fun y : ℝ ↦ a * y ^ 2) (2 * a * t) t := by
      refine (((hasDerivAt_id t).pow 2).const_mul a).congr_deriv ?_
      change a * (2 * t ^ (2 - 1) * 1) = 2 * a * t; ring
    exact ((hφ₀ t).hasDerivAt.add hsq).deriv
  rw [hderiv]; have htan := convexOn_univ_tangent_le hφ₀ hconv t x
  linarith [show a * t ^ 2 + 2 * a * t * (x - t) + (2 * a) / 2 * (x - t) ^ 2 = a * x ^ 2 by ring]
/-- Adding a differentiable convex function preserves `HasMinorantCurvature`. -/
theorem HasMinorantCurvature.add_convex {φ₁ φ₂ ν : ℝ → ℝ} (h₁ : HasMinorantCurvature φ₁ ν)
    (hφ₂ : Differentiable ℝ φ₂) (hconv : ConvexOn ℝ Set.univ φ₂) :
    HasMinorantCurvature (fun x ↦ φ₁ x + φ₂ x) ν := by
  refine ⟨h₁.1.add hφ₂, h₁.2.1, fun t x ↦ ?_⟩
  have hd : deriv (fun y ↦ φ₁ y + φ₂ y) t = deriv φ₁ t + deriv φ₂ t :=
    ((h₁.1 t).hasDerivAt.add (hφ₂ t).hasDerivAt).deriv
  rw [hd]; linarith [h₁.2.2 t x, convexOn_univ_tangent_le hφ₂ hconv t x]
/-- Finite-sum stability of `HasMinorantCurvature`: a finite sum of differentiable convex
functions where `j₀ ∈ s` satisfies `HasMinorantCurvature (φ j₀) ν` has curvature `ν`. -/
theorem hasMinorantCurvature_sum_of_convex {ι : Type*} (s : Finset ι) {j₀ : ι} (hj₀ : j₀ ∈ s)
    {φ : ι → ℝ → ℝ} {ν : ℝ → ℝ} (hdiff : ∀ j ∈ s, Differentiable ℝ (φ j))
    (hconv : ∀ j ∈ s, ConvexOn ℝ Set.univ (φ j)) (hmin : HasMinorantCurvature (φ j₀) ν) :
    HasMinorantCurvature (fun x ↦ ∑ j ∈ s, φ j x) ν := by
  classical
  refine ⟨fun x ↦ (HasDerivAt.fun_sum fun j hj ↦ ((hdiff j hj) x).hasDerivAt).differentiableAt,
    hmin.2.1, fun t x ↦ ?_⟩
  rw [(HasDerivAt.fun_sum fun j hj ↦ ((hdiff j hj) t).hasDerivAt).deriv, Finset.sum_mul]
  have hpoint : ∀ j ∈ s, φ j t + deriv (φ j) t * (x - t) +
      (if j = j₀ then ν t / 2 * (x - t) ^ 2 else 0) ≤ φ j x := fun j hj ↦ by
    split_ifs with hjeq
    · subst hjeq; exact hmin.2.2 t x
    · rw [add_zero]; exact convexOn_univ_tangent_le (hdiff j hj) (hconv j hj) t x
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h] at hsum; linarith
/-- Quantitative local Lipschitz bound for `deriv φ` under simultaneous `HasMajorantCurvature`
and `HasMinorantCurvature`: `|deriv φ y - deriv φ t| ≤ 2 * β t * |y - t|`. -/
theorem abs_deriv_sub_deriv_le_of_curvatures {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν) (t y : ℝ) :
    |deriv φ y - deriv φ t| ≤ 2 * β t * |y - t| := by
  by_cases hyt : y = t
  · subst hyt; simp
  · have h1 := hν.2.2 t y; have h2 := hν.2.2 y (t + 2 * (y - t))
    have h3 := hβ.2.2 t (t + 2 * (y - t))
    have hn1 : 0 ≤ ν t / 2 * (y - t) ^ 2 :=
      mul_nonneg (div_nonneg (hν.2.1 t).le zero_le_two) (sq_nonneg _)
    have hn2 : 0 ≤ ν y / 2 * (t + 2 * (y - t) - y) ^ 2 :=
      mul_nonneg (div_nonneg (hν.2.1 y).le zero_le_two) (sq_nonneg _)
    have hprod : (deriv φ y - deriv φ t) * (y - t) ≤ 2 * β t * (y - t) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (deriv φ y - deriv φ t) * (y - t) := by
      rcases lt_or_gt_of_ne hyt with hlt | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hν.monotone_deriv hlt.le)) (sub_nonpos.mpr hlt.le)
      · exact mul_nonneg (sub_nonneg.mpr (hν.monotone_deriv hgt.le)) (sub_nonneg.mpr hgt.le)
    rw [← abs_of_nonneg hnonneg, abs_mul] at hprod
    have hsq : |y - t| ^ 2 = (y - t) ^ 2 := sq_abs (y - t)
    rw [← hsq, sq] at hprod
    exact le_of_mul_le_mul_right (by linarith) (abs_pos.mpr (sub_ne_zero.mpr hyt))
/-- Automatic derivative continuity under simultaneous `HasMajorantCurvature` and
`HasMinorantCurvature`. -/
theorem continuous_deriv_of_curvatures {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν) : Continuous (deriv φ) := by
  rw [continuous_iff_continuousAt]; intro t; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε / (2 * β t), div_pos hε (mul_pos two_pos (hβ.2.1 t)), fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |deriv φ y - deriv φ t| ≤ 2 * β t * |y - t| := abs_deriv_sub_deriv_le_of_curvatures hβ hν t y
    _ < 2 * β t * (ε / (2 * β t)) := mul_lt_mul_of_pos_left hy (mul_pos two_pos (hβ.2.1 t))
    _ = ε := mul_div_cancel₀ ε (mul_pos two_pos (hβ.2.1 t)).ne'
end CurvatureAssumptions
/-! ### Section 3: Benchmark Potentials, Hyperbolic Erratum, and Sharp Bounds -/
section BenchmarkPotentials
/-- Quadratic potential `\phi(x) = x^2 / 2`. -/
def quadPotential (x : ℝ) : ℝ := x ^ 2 / 2
theorem quadPotential_def : quadPotential = fun x : ℝ ↦ x ^ 2 / 2 := by rfl
@[grind =] theorem quadPotential_apply (x : ℝ) : quadPotential x = x ^ 2 / 2 := by rfl
/-- Differentiability of `quadPotential`. -/
theorem differentiable_quadPotential : Differentiable ℝ quadPotential := by
  rw [quadPotential_def]; fun_prop
/-- First derivative of `quadPotential`: `\dot{\phi}(x) = x`. -/
@[simp, grind =] theorem deriv_quadPotential (x : ℝ) : deriv quadPotential x = x := by
  refine ((((hasDerivAt_id x).pow 2).div_const 2).congr_deriv ?_).deriv
  change (2 * x ^ (2 - 1) * 1) / 2 = x; ring
/-- `quadPotential` satisfies `HasMajorantCurvature` with constant curvature `1`. -/
theorem hasMajorantCurvature_quadPotential : HasMajorantCurvature quadPotential (fun _ ↦ 1) := by
  refine ⟨differentiable_quadPotential, fun _ ↦ one_pos, fun t x ↦ ?_⟩
  simp only [quadPotential_apply, deriv_quadPotential]
  linarith [show x ^ 2 / 2 = t ^ 2 / 2 + t * (x - t) + 1 / 2 * (x - t) ^ 2 by ring]
/-- `quadPotential` satisfies `HasMinorantCurvature` with constant curvature `1`. -/
theorem hasMinorantCurvature_quadPotential : HasMinorantCurvature quadPotential (fun _ ↦ 1) := by
  refine ⟨differentiable_quadPotential, fun _ ↦ one_pos, fun t x ↦ ?_⟩
  simp only [quadPotential_apply, deriv_quadPotential]
  linarith [show x ^ 2 / 2 = t ^ 2 / 2 + t * (x - t) + 1 / 2 * (x - t) ^ 2 by ring]
/-- Hyperbolic potential `\phi(x) = \sqrt{1 + x^2 / \delta^2}`. -/
def hyperbolicPotential (δ x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2 / δ ^ 2)
theorem hyperbolicPotential_def (δ : ℝ) :
    hyperbolicPotential δ = fun x ↦ Real.sqrt (1 + x ^ 2 / δ ^ 2) := by rfl
@[grind =] theorem hyperbolicPotential_apply (δ x : ℝ) :
    hyperbolicPotential δ x = Real.sqrt (1 + x ^ 2 / δ ^ 2) := by rfl
/-- Power-form equivalence `hyperbolicPotential δ x = (1 + x ^ 2 / δ ^ 2) ^ (1 / 2 : ℝ)`. -/
theorem hyperbolicPotential_eq_rpow (δ x : ℝ) :
    hyperbolicPotential δ x = (1 + x ^ 2 / δ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [hyperbolicPotential_apply, Real.sqrt_eq_rpow]

private lemma one_add_sq_div_sq_pos (δ x : ℝ) : 0 < 1 + x ^ 2 / δ ^ 2 := by positivity
private lemma hasDerivAt_hyperbolicPotential_aux {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (hyperbolicPotential δ) ((x / δ ^ 2) * (1 + x ^ 2 / δ ^ 2) ^ (-(1 : ℝ) / 2)) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2 / δ ^ 2) (2 * x / δ ^ 2) x := by
    refine (((hasDerivAt_id x).pow 2).div_const (δ ^ 2) |>.const_add 1).congr_deriv ?_
    change (2 * x ^ (2 - 1) * 1) / δ ^ 2 = 2 * x / δ ^ 2; ring
  refine (HasDerivAt.sqrt hinner (one_add_sq_div_sq_pos δ x).ne').congr_deriv ?_
  have hpow : (Real.sqrt (1 + x ^ 2 / δ ^ 2))⁻¹ = (1 + x ^ 2 / δ ^ 2) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (one_add_sq_div_sq_pos δ x).le]; congr 1; ring
  have hδ2 : δ ^ 2 ≠ 0 := (pow_pos hδ 2).ne'
  rw [div_eq_mul_inv, mul_inv, ← hpow]; field_simp [hδ2]
/-- Differentiability of `hyperbolicPotential δ` when `0 < δ`. -/
theorem differentiable_hyperbolicPotential {δ : ℝ} (hδ : 0 < δ) :
    Differentiable ℝ (hyperbolicPotential δ) :=
  fun x ↦ (hasDerivAt_hyperbolicPotential_aux hδ x).differentiableAt
/-- First derivative of `hyperbolicPotential δ` when `0 < δ`:
`\dot{\phi}(x) = (x / \delta^2) (1 + x^2 / \delta^2)^{-1/2}` (exponent `-1/2`). -/
theorem deriv_hyperbolicPotential {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (hyperbolicPotential δ) x = (x / δ ^ 2) * (1 + x ^ 2 / δ ^ 2) ^ (-(1 : ℝ) / 2) :=
  (hasDerivAt_hyperbolicPotential_aux hδ x).deriv

private lemma five_rpow_neg_one_half : (5 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 5)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
private lemma five_rpow_neg_three_halves : (5 : ℝ) ^ (-(3 / 2 : ℝ)) = (5 * Real.sqrt 5)⁻¹ := by
  rw [show -(3 / 2 : ℝ) = -((1 : ℝ) + 1 / 2) by ring, Real.rpow_neg (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
/-- Counterexample showing that the curvature candidate `(1 + t ^ 2) ^ (-3 / 2)` with exponent
`-3/2` fails `HasMajorantCurvature` for `hyperbolicPotential 1` (witnessed at `t = 2, x = 0`). -/
theorem not_hasMajorantCurvature_hyperbolicPotential_printed :
    ¬ HasMajorantCurvature (hyperbolicPotential 1)
        (fun t ↦ (1 : ℝ) ^ (-2 : ℝ) * (1 + t ^ 2 / 1 ^ 2) ^ (-(3 : ℝ) / 2)) := by
  rintro ⟨_, _, hbound⟩; have h0 := hbound 2 0
  have hderiv2 : deriv (hyperbolicPotential 1) 2 = 2 * (5 : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [deriv_hyperbolicPotential one_pos]; norm_num
  have hcalc : hyperbolicPotential 1 2 + deriv (hyperbolicPotential 1) 2 * (0 - 2) +
      ((1 : ℝ) ^ (-2 : ℝ) * (1 + (2 : ℝ) ^ 2 / 1 ^ 2) ^ (-(3 : ℝ) / 2)) / 2 * (0 - 2) ^ 2 =
      7 / (5 * Real.sqrt 5) := by
    rw [show hyperbolicPotential 1 2 = Real.sqrt 5 by norm_num [hyperbolicPotential_apply], hderiv2]
    norm_num [five_rpow_neg_one_half, five_rpow_neg_three_halves]
    have hsq5 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hs5ne := (Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)).ne'
    field_simp; nlinarith [hsq5]
  rw [show hyperbolicPotential 1 0 = 1 by norm_num [hyperbolicPotential_apply], hcalc] at h0
  have hlt : 7 < 5 * Real.sqrt 5 := by
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num),
      Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)]
  have hdiv : 7 / (5 * Real.sqrt 5) < 1 :=
    (div_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))).mpr hlt
  linarith
/-- Counterexample showing that the candidate derivative expression `(x / 1 ^ 2) * (1 + x ^ 2) ^
(-3 / 2)` with exponent `-3/2` disagrees with `deriv (hyperbolicPotential 1) 1`. -/
theorem deriv_hyperbolicPotential_one_ne_printed :
    deriv (hyperbolicPotential 1) 1 ≠
      ((1 : ℝ) / 1 ^ 2) * (1 + 1 ^ 2 / 1 ^ 2) ^ (-(3 : ℝ) / 2) := by
  rw [deriv_hyperbolicPotential one_pos]; norm_num
  have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have h3 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
    rw [show -(3 / 2 : ℝ) = -((1 : ℝ) + 1 / 2) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h1, h3]; intro heq; have hinv := congrArg Inv.inv heq; rw [inv_inv, inv_inv] at hinv
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
/-- Even when the `-3/2`-exponent slope expression `(t / 1 ^ 2) * (1 + t ^ 2) ^ (-3 / 2)` is paired
with the `-3/2`-exponent curvature, the quadratic upper bound fails for `hyperbolicPotential 1`
(witnessed at `t = 2, x = 3`). -/
theorem not_quadraticBound_hyperbolicPotential_printed_slope :
    ¬ (∀ t x : ℝ, hyperbolicPotential 1 x ≤ hyperbolicPotential 1 t +
        ((t / 1 ^ 2) * (1 + t ^ 2 / 1 ^ 2) ^ (-(3 : ℝ) / 2)) * (x - t) +
        ((1 : ℝ) ^ (-2 : ℝ) * (1 + t ^ 2 / 1 ^ 2) ^ (-(3 : ℝ) / 2)) / 2 * (x - t) ^ 2) := by
  intro h; have h23 := h 2 3
  have hrhs : hyperbolicPotential 1 2 +
      ((2 / 1 ^ 2) * (1 + (2 : ℝ) ^ 2 / 1 ^ 2) ^ (-(3 : ℝ) / 2)) * (3 - 2) +
      ((1 : ℝ) ^ (-2 : ℝ) * (1 + (2 : ℝ) ^ 2 / 1 ^ 2) ^ (-(3 : ℝ) / 2)) / 2 * (3 - 2) ^ 2 =
      11 / (2 * Real.sqrt 5) := by
    rw [show hyperbolicPotential 1 2 = Real.sqrt 5 by norm_num [hyperbolicPotential_apply]]
    norm_num [five_rpow_neg_three_halves]
    have hsq5 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hs5ne := (Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)).ne'
    field_simp; nlinarith [hsq5]
  have hphi3 : hyperbolicPotential 1 3 = Real.sqrt 10 := by norm_num [hyperbolicPotential_apply]
  rw [hphi3, hrhs] at h23
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : Real.sqrt 10 * (2 * Real.sqrt 5) ≤ 11 := (le_div_iff₀ (by positivity)).mp h23
  have hsq : (Real.sqrt 10 * (2 * Real.sqrt 5)) ^ 2 ≤ 11 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  nlinarith [mul_pow (Real.sqrt 10) (2 * Real.sqrt 5) 2, mul_pow 2 (Real.sqrt 5) 2]
/-- Sharp repaired curvature theorem for the hyperbolic potential (`0 < δ`):
`\phi(x) = \sqrt{1 + x^2 / \delta^2}` satisfies `HasMajorantCurvature` with
`\beta(t) = \delta^{-2} (1 + t^2 / \delta^2)^{-1/2}`. -/
theorem hasMajorantCurvature_hyperbolicPotential {δ : ℝ} (hδ : 0 < δ) :
    HasMajorantCurvature (hyperbolicPotential δ)
      (fun t ↦ δ ^ (-2 : ℝ) * (1 + t ^ 2 / δ ^ 2) ^ (-(1 : ℝ) / 2)) := by
  refine ⟨differentiable_hyperbolicPotential hδ, fun t ↦ by positivity, fun t x ↦ ?_⟩
  rw [deriv_hyperbolicPotential hδ]
  set ux := Real.sqrt (1 + x ^ 2 / δ ^ 2); set ut := Real.sqrt (1 + t ^ 2 / δ ^ 2)
  have hut_pos : 0 < ut := Real.sqrt_pos.mpr (one_add_sq_div_sq_pos δ t)
  have hux_sq : ux ^ 2 = 1 + x ^ 2 / δ ^ 2 := Real.sq_sqrt (one_add_sq_div_sq_pos δ x).le
  have hut_sq : ut ^ 2 = 1 + t ^ 2 / δ ^ 2 := Real.sq_sqrt (one_add_sq_div_sq_pos δ t).le
  have hrpow : (1 + t ^ 2 / δ ^ 2) ^ (-(1 : ℝ) / 2) = ut⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (one_add_sq_div_sq_pos δ t).le, ← Real.sqrt_eq_rpow]
  have hδ2 : δ ^ (-2 : ℝ) = (δ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ.le, Real.rpow_natCast]
  rw [hyperbolicPotential_apply, hyperbolicPotential_apply, hrpow, hδ2]
  have hnum : 2 * ut * (ut + t / δ ^ 2 * ut⁻¹ * (x - t) +
      (δ ^ 2)⁻¹ * ut⁻¹ / 2 * (x - t) ^ 2) = ux ^ 2 + ut ^ 2 := by
    have hut_ne : ut ≠ 0 := hut_pos.ne'; have hδ_ne : δ ^ 2 ≠ 0 := (pow_pos hδ 2).ne'
    field_simp
    have halg : 2 * (ut ^ 2 * δ ^ 2) + 2 * t * (x - t) + (x - t) ^ 2 =
        ux ^ 2 * δ ^ 2 + ut ^ 2 * δ ^ 2 := by rw [hux_sq, hut_sq]; field_simp; ring
    linarith
  have hdiff : 2 * ut * ux ≤ 2 * ut * (ut + t / δ ^ 2 * ut⁻¹ * (x - t) +
      (δ ^ 2)⁻¹ * ut⁻¹ / 2 * (x - t) ^ 2) := by rw [hnum]; nlinarith [sq_nonneg (ux - ut)]
  have hgoal := le_of_mul_le_mul_left hdiff (mul_pos two_pos hut_pos)
  simpa only [hyperbolicPotential_apply, hrpow, hδ2] using hgoal
/-- Huber potential `\phi(x) = x^2` for `|x| < \delta` and `2\delta|x| - \delta^2` otherwise. -/
def huberPotential (δ x : ℝ) : ℝ := if |x| < δ then x ^ 2 else 2 * δ * |x| - δ ^ 2
theorem huberPotential_def (δ : ℝ) :
    huberPotential δ = fun x ↦ if |x| < δ then x ^ 2 else 2 * δ * |x| - δ ^ 2 := by rfl
@[grind =] theorem huberPotential_apply (δ x : ℝ) :
    huberPotential δ x = if |x| < δ then x ^ 2 else 2 * δ * |x| - δ ^ 2 := by rfl
/-- Huber curvature `\beta(t) = 2` for `|t| < \delta` and `2 \delta |t|^{-1}` otherwise. -/
def huberCurvature (δ t : ℝ) : ℝ := if |t| < δ then 2 else 2 * δ * |t|⁻¹
theorem huberCurvature_def (δ : ℝ) :
    huberCurvature δ = fun t ↦ if |t| < δ then 2 else 2 * δ * |t|⁻¹ := by rfl
@[grind =] theorem huberCurvature_apply (δ t : ℝ) :
    huberCurvature δ t = if |t| < δ then 2 else 2 * δ * |t|⁻¹ := by rfl

private lemma huberPotential_neg (δ x : ℝ) : huberPotential δ (-x) = huberPotential δ x := by
  simp only [huberPotential_apply, abs_neg, neg_sq]
private lemma huberPotential_eq_on_Icc (δ : ℝ) {x : ℝ} (hx : x ∈ Icc (-δ) δ) :
    huberPotential δ x = x ^ 2 := by
  rw [huberPotential_apply]; split_ifs with hlt
  · rfl
  · have heq : |x| = δ := le_antisymm (abs_le.mpr hx) (not_lt.mp hlt)
    rw [heq, ← sq_abs x, heq]; ring
private lemma huberPotential_eq_on_Ici {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    huberPotential δ x = 2 * δ * x - δ ^ 2 := by
  rw [huberPotential_apply, abs_of_nonneg (hδ.le.trans hx), ite_eq_right_iff]; intro hlt; linarith
private lemma hasDerivWithinAt_sq (x : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) (2 * x) s x := by
  refine ((hasDerivWithinAt_id x s).pow 2).congr_deriv ?_
  change 2 * x ^ (2 - 1) * 1 = 2 * x; ring

private lemma hasDerivAt_huberPotential_aux {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    HasDerivAt (huberPotential δ) (if x < δ then 2 * x else 2 * δ) x := by
  rcases lt_trichotomy x δ with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact (hasDerivWithinAt_univ.mp (hasDerivWithinAt_sq x univ)).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds (by linarith) hlt) fun y hy ↦
        huberPotential_eq_on_Icc δ ⟨hy.1.le, hy.2.le⟩)
  · subst heq; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
    have hl : HasDerivWithinAt (huberPotential x) (2 * x) (Iic x) x := by
      have hev : (fun y : ℝ ↦ huberPotential x y) =ᶠ[𝓝[≤] x] fun y : ℝ ↦ y ^ 2 := by
        filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds
          (eventually_ge_nhds (show -x < x by linarith))) self_mem_nhdsWithin] with y hy
        exact huberPotential_eq_on_Icc x ⟨hy.1, hy.2⟩
      exact (hasDerivWithinAt_sq x (Iic x)).congr_of_eventuallyEq hev
        (huberPotential_eq_on_Icc x ⟨by linarith, le_rfl⟩)
    have hr : HasDerivWithinAt (huberPotential x) (2 * x) (Ici x) x :=
      ((((hasDerivWithinAt_id x (Ici x)).const_mul (2 * x)).sub_const (x ^ 2)).congr_deriv
        (by ring)).congr (fun y hy ↦ huberPotential_eq_on_Ici hδ hy)
          (huberPotential_eq_on_Ici hδ le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
    have hd : HasDerivAt (fun y : ℝ ↦ 2 * δ * y - δ ^ 2) (2 * δ) x :=
      (((hasDerivAt_id x).const_mul (2 * δ)).sub_const (δ ^ 2)).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq
      (Eventually.mono (eventually_ge_nhds hgt) fun y hy ↦ huberPotential_eq_on_Ici hδ hy)
/-- First derivative formula (`HasDerivAt`) for `huberPotential δ` when `0 < δ`. -/
theorem hasDerivAt_huberPotential {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (huberPotential δ) (if |x| < δ then 2 * x else 2 * δ * Real.sign x) x := by
  rcases le_or_gt 0 x with hx | hx
  · have h := hasDerivAt_huberPotential_aux hδ hx
    rw [abs_of_nonneg hx]; split_ifs with hlt
    · rwa [ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh] at h
    · rw [ite_eq_right_iff.mpr fun nh ↦ absurd nh hlt] at h
      simpa [Real.sign_of_pos (hδ.trans_le (not_lt.mp hlt))] using h
  · have h := (hasDerivAt_huberPotential_aux hδ (neg_pos.mpr hx).le).comp x (hasDerivAt_neg x)
    have hcomp : huberPotential δ ∘ Neg.neg = huberPotential δ := funext (huberPotential_neg δ)
    rw [hcomp] at h; rw [abs_of_neg hx, Real.sign_of_neg hx]; split_ifs with hlt
    · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh] at h; exact h.congr_deriv (by ring)
    · rw [ite_eq_right_iff.mpr fun nh ↦ absurd nh hlt] at h; exact h.congr_deriv (by ring)
/-- Differentiability of `huberPotential δ` when `0 < δ`. -/
theorem differentiable_huberPotential {δ : ℝ} (hδ : 0 < δ) :
    Differentiable ℝ (huberPotential δ) := fun x ↦ (hasDerivAt_huberPotential hδ x).differentiableAt
/-- First derivative of `huberPotential δ` when `0 < δ`. -/
theorem deriv_huberPotential {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (huberPotential δ) x = if |x| < δ then 2 * x else 2 * δ * Real.sign x :=
  (hasDerivAt_huberPotential hδ x).deriv
/-- Continuity of `huberCurvature δ` when `0 < δ`. -/
theorem continuous_huberCurvature {δ : ℝ} (hδ : 0 < δ) : Continuous (huberCurvature δ) := by
  have hleft : ContinuousOn (huberCurvature δ) (Iic (-δ)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 2 * δ * (-t)⁻¹) (Iic (-δ)) :=
      continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_neg fun t ht ↦ by
        have htneg := lt_of_le_of_lt ht (neg_lt_zero.mpr hδ); linarith)
    refine hcont.congr fun t ht ↦ ?_
    have htneg := lt_of_le_of_lt ht (neg_lt_zero.mpr hδ)
    rw [huberCurvature_apply, abs_of_neg htneg, ite_eq_right_iff]; intro h; linarith [mem_Iic.mp ht]
  have hmid : ContinuousOn (huberCurvature δ) (Icc (-δ) δ) := by
    refine (continuousOn_const (c := (2 : ℝ))).congr fun t ht ↦ ?_
    rw [huberCurvature_apply]; split_ifs with hlt
    · rfl
    · have heq : |t| = δ := le_antisymm (abs_le.mpr ht) (not_lt.mp hlt)
      rw [heq]; field_simp [hδ.ne']
  have hright : ContinuousOn (huberCurvature δ) (Ici δ) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 2 * δ * t⁻¹) (Ici δ) :=
      continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ (hδ.trans_le ht).ne')
    refine hcont.congr fun t ht ↦ ?_
    rw [huberCurvature_apply, abs_of_pos (hδ.trans_le ht), ite_eq_right_iff]
    intro h; linarith [mem_Ici.mp ht]
  rw [← continuousOn_univ, show (univ : Set ℝ) = (Iic (-δ) ∪ Icc (-δ) δ) ∪ Ici δ by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    rcases le_total x (-δ) with hx1 | hx1
    · exact Or.inl (Or.inl hx1)
    · rcases le_total x δ with hx2 | hx2
      · exact Or.inl (Or.inr ⟨hx1, hx2⟩)
      · exact Or.inr hx2]
  exact (hleft.union_of_isClosed hmid isClosed_Iic isClosed_Icc).union_of_isClosed hright
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
/-- `huberPotential δ` satisfies `HasMajorantCurvature` with `huberCurvature δ` when `0 < δ`. -/
theorem hasMajorantCurvature_huberPotential {δ : ℝ} (hδ : 0 < δ) :
    HasMajorantCurvature (huberPotential δ) (huberCurvature δ) := by
  refine ⟨differentiable_huberPotential hδ, fun t ↦ ?_, fun t x ↦ ?_⟩
  · rw [huberCurvature_apply]; split_ifs with ht
    · exact two_pos
    · have htp : 0 < |t| := hδ.trans_le (not_lt.mp ht); positivity
  · wlog ht0 : 0 ≤ t generalizing t x
    · have hmain := this (-t) (-x) (neg_nonneg.mpr (not_le.mp ht0).le)
      have hdneg : deriv (huberPotential δ) (-t) = -deriv (huberPotential δ) t := by
        rw [deriv_huberPotential hδ, deriv_huberPotential hδ, abs_neg, Real.sign_neg]
        split_ifs <;> ring
      have hcneg : huberCurvature δ (-t) = huberCurvature δ t := by
        simp only [huberCurvature_apply, abs_neg]
      rw [huberPotential_neg, huberPotential_neg, hdneg, hcneg] at hmain; linarith [hmain]
    rw [deriv_huberPotential hδ, huberCurvature_apply, huberPotential_apply]
    by_cases ht : t < δ
    · have hta : |t| < δ := by rwa [abs_of_nonneg ht0]
      simp only [hta, ↓reduceIte, huberPotential_apply]
      rw [show t ^ 2 + 2 * t * (x - t) + 2 / 2 * (x - t) ^ 2 = x ^ 2 by ring]; split_ifs with hx
      · exact le_rfl
      · have hdx : δ ≤ |x| := not_lt.mp hx; nlinarith [sq_nonneg (|x| - δ), sq_abs x]
    · have htp : δ ≤ t := not_lt.mp ht; have htpos : 0 < t := hδ.trans_le htp
      simp only [abs_of_nonneg ht0, ht, ↓reduceIte, Real.sign_of_pos htpos, mul_one,
        huberPotential_apply]
      rw [show 2 * δ * t - δ ^ 2 + 2 * δ * (x - t) + (2 * δ * t⁻¹) / 2 * (x - t) ^ 2 =
          2 * δ * x - δ ^ 2 + δ * t⁻¹ * (x - t) ^ 2 by ring]
      split_ifs with hx
      · have hgap : (2 * δ * x - δ ^ 2 + δ * t⁻¹ * (x - t) ^ 2) - x ^ 2 =
            (t - δ) * (t * δ - x ^ 2) * t⁻¹ := by field_simp [htpos.ne']; ring
        have hax : x ^ 2 < δ ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
        have hnonneg : 0 ≤ (t - δ) * (t * δ - x ^ 2) * t⁻¹ :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr htp) (by nlinarith)) (inv_nonneg.mpr htpos.le)
        linarith
      · rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0]
          linarith [mul_nonneg (mul_nonneg hδ.le (inv_nonneg.mpr htpos.le)) (sq_nonneg (x - t))]
        · rw [abs_of_neg hx0]
          have hgap : (2 * δ * x - δ ^ 2 + δ * t⁻¹ * (x - t) ^ 2) - (2 * δ * (-x) - δ ^ 2) =
              δ * t⁻¹ * (x + t) ^ 2 := by field_simp [htpos.ne']; ring
          linarith [mul_nonneg (mul_nonneg hδ.le (inv_nonneg.mpr htpos.le)) (sq_nonneg (x + t))]
/-- Logistic potential `\phi(x) = \log(1 + e^x)`. -/
def logisticPotential (x : ℝ) : ℝ := Real.log (1 + Real.exp x)
theorem logisticPotential_def : logisticPotential = fun x ↦ Real.log (1 + Real.exp x) := by rfl
@[grind =] theorem logisticPotential_apply (x : ℝ) :
    logisticPotential x = Real.log (1 + Real.exp x) := by rfl
/-- Differentiability of `logisticPotential`. -/
theorem differentiable_logisticPotential : Differentiable ℝ logisticPotential :=
  fun x ↦ (Real.hasDerivAt_log_one_add_exp x).differentiableAt
/-- First derivative of `logisticPotential`: `\dot{\phi}(x) = e^x / (1 + e^x)`. -/
theorem deriv_logisticPotential (x : ℝ) :
    deriv logisticPotential x = Real.exp x / (1 + Real.exp x) := by
  have hd := (Real.hasDerivAt_log_one_add_exp x).deriv
  change deriv logisticPotential x = Real.sigmoid x at hd
  rw [hd, Real.sigmoid_def, Real.exp_neg]; field_simp; ring
/-- Logistic curvature `\psi(t)` equal to `1/4` at `0` and `t⁻¹ ((1 + e⁻ᵗ)⁻¹ - 1/2)` elsewhere. -/
def logisticPsi (t : ℝ) : ℝ := if t = 0 then 1 / 4 else t⁻¹ * ((1 + Real.exp (-t))⁻¹ - 1 / 2)
theorem logisticPsi_def :
    logisticPsi = fun t ↦ if t = 0 then 1 / 4 else t⁻¹ * ((1 + Real.exp (-t))⁻¹ - 1 / 2) := by rfl
@[simp, grind =] theorem logisticPsi_zero : logisticPsi 0 = 1 / 4 := by simp [logisticPsi_def]
/-- Evaluation of `logisticPsi t` away from `0`. -/
theorem logisticPsi_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    logisticPsi t = t⁻¹ * ((1 + Real.exp (-t))⁻¹ - 1 / 2) := by simp [logisticPsi_def, ht]

private lemma sigmoid_sub_half_eq_tanh_div_two (t : ℝ) :
    (1 + Real.exp (-t))⁻¹ - 1 / 2 = Real.tanh (t / 2) / 2 := by
  rw [Real.tanh_eq]
  have hpos1 : 0 < 1 + Real.exp (-t) := by positivity
  have hpos2 : 0 < Real.exp (t / 2) + Real.exp (-(t / 2)) := by positivity
  have hexp : Real.exp (-t) * Real.exp (t / 2) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hpos1.ne', hpos2.ne']; nlinarith [hexp, hexp2, Real.exp_pos (t / 2)]

private lemma logisticPsi_eq_tanh {t : ℝ} (ht : t ≠ 0) :
    logisticPsi t = Real.tanh (t / 2) / (2 * t) := by
  rw [logisticPsi_of_ne_zero ht, sigmoid_sub_half_eq_tanh_div_two]; ring
/-- Symmetry `logisticPsi (-t) = logisticPsi t`. -/
theorem logisticPsi_neg (t : ℝ) : logisticPsi (-t) = logisticPsi t := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [logisticPsi_eq_tanh (neg_ne_zero.mpr ht), logisticPsi_eq_tanh ht, neg_div,
      Real.tanh_neg]; ring
/-- Strict positivity `0 < logisticPsi t` for all `t : ℝ`. -/
theorem logisticPsi_pos (t : ℝ) : 0 < logisticPsi t := by
  by_cases ht : t = 0
  · subst ht; norm_num
  · rw [logisticPsi_eq_tanh ht]; rcases lt_or_gt_of_ne ht with hlt | hgt
    · exact div_pos_of_neg_of_neg (Real.tanh_neg_iff.mpr (by linarith)) (by linarith)
    · exact div_pos (by simpa [Real.tanh_zero] using Real.tanh_strictMono (half_pos hgt))
        (by linarith)

private lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  have hnonneg : ∀ s : ℝ, 0 ≤ 1 - 1 / Real.cosh s ^ 2 := fun s ↦ by
    rw [← Real.one_sub_tanh_sq]
    have hlt : Real.tanh s ^ 2 ≤ 1 := by
      have h1 := Real.neg_one_lt_tanh s; have h2 := Real.tanh_lt_one s; nlinarith
    have hsq := Real.one_sub_tanh_sq s; nlinarith
  have hm := monotone_of_hasDerivAt_nonneg (f := fun s ↦ s - Real.tanh s)
    (fun s ↦ (hasDerivAt_id s).sub (Real.hasDerivAt_tanh s)) hnonneg
  have hle : (0 : ℝ) - Real.tanh 0 ≤ u - Real.tanh u := hm hu
  rw [Real.tanh_zero, sub_zero] at hle; linarith
/-- Upper bound `logisticPsi t ≤ 1 / 4` for all `t : ℝ`. -/
theorem logisticPsi_le (t : ℝ) : logisticPsi t ≤ 1 / 4 := by
  wlog ht : 0 ≤ t generalizing t
  · rw [← logisticPsi_neg]; exact this (-t) (neg_nonneg.mpr (not_le.mp ht).le)
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [logisticPsi_eq_tanh hpos.ne']
    have hle := tanh_le_self_of_nonneg (half_pos hpos).le
    rw [div_le_iff₀ (by positivity)]; linarith
/-- Continuity of `logisticPsi` on `ℝ`. -/
theorem continuous_logisticPsi : Continuous logisticPsi := by
  rw [continuous_iff_continuousAt]; intro t; by_cases ht : t = 0
  · subst ht
    have hslope : Tendsto (slope Real.tanh 0) (𝓝[≠] 0) (𝓝 (1 : ℝ)) := by
      have h0 : HasDerivAt Real.tanh 1 0 := by simpa [Real.cosh_zero] using Real.hasDerivAt_tanh 0
      exact h0.tendsto_slope
    have hhalf_c : Continuous (fun x : ℝ ↦ x / 2) := continuous_id.div_const 2
    have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hhalf_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by norm_num))
        (eventually_nhdsWithin_of_forall fun x hx ↦ div_ne_zero hx two_ne_zero)
    have hlim : Tendsto (fun x : ℝ ↦ (slope Real.tanh 0 (x / 2)) / 4) (𝓝[≠] 0) (𝓝 (1 / 4 : ℝ)) :=
      (hslope.comp hhalf).div_const 4
    have heq : (fun x : ℝ ↦ (slope Real.tanh 0 (x / 2)) / 4) =ᶠ[𝓝[≠] 0] logisticPsi := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [logisticPsi_eq_tanh hx, slope_def_field, sub_zero, Real.tanh_zero, sub_zero]
      field_simp; ring
    exact continuousAt_iff_punctured_nhds.mpr (by rw [logisticPsi_zero]; exact hlim.congr' heq)
  · have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
    have hcont : ContinuousAt (fun s : ℝ ↦ s⁻¹ * ((1 + Real.exp (-s))⁻¹ - 1 / 2)) t :=
      (continuousAt_inv₀ ht).mul (ContinuousAt.sub
        (((continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousAt).inv₀
          hden) continuousAt_const)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs; exact (logisticPsi_of_ne_zero hs).symm

private lemma concaveOn_Ici_tanh : ConcaveOn ℝ (Ici 0) Real.tanh := by
  have hsinh : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.sinh u := fun u hu ↦ by
    rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -u ≤ u by linarith)]
  have hcosh_mono : MonotoneOn Real.cosh (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ ↦ Real.continuous_cosh.continuousWithinAt)
      (fun u _ ↦ (Real.hasDerivAt_cosh u).hasDerivWithinAt)
      (fun u hu ↦ hsinh u (by simpa [interior_Ici] using hu : (0 : ℝ) < u).le)
  have hderiv_anti : AntitoneOn (deriv Real.tanh) (interior (Ici 0)) := by
    intro a ha b hb hab; rw [Real.deriv_tanh, Real.deriv_tanh]
    have hle := hcosh_mono (interior_subset ha) (interior_subset hb) hab
    have ha_pos := Real.cosh_pos a; have hsq : Real.cosh a ^ 2 ≤ Real.cosh b ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (sq_pos_of_pos ha_pos) hsq
  exact hderiv_anti.concaveOn_of_deriv (convex_Ici 0) Real.continuous_tanh.continuousOn
    (fun u _ ↦ (Real.hasDerivAt_tanh u).differentiableAt.differentiableWithinAt)

private lemma antitoneOn_Ioi_tanh_div : AntitoneOn (fun u : ℝ ↦ Real.tanh u / u) (Ioi 0) := by
  have h := concaveOn_Ici_tanh.antitoneOn_slope_gt (mem_Ici.mpr le_rfl)
  refine (h.mono fun u hu ↦ ⟨(mem_Ioi.mp hu).le, hu⟩).congr ?_
  intro u _; simp [slope_def_field, Real.tanh_zero]

private lemma logisticPotential_neg (x : ℝ) :
    logisticPotential (-x) = -x + logisticPotential x := by
  rw [logisticPotential_apply, logisticPotential_apply]
  have hpos : 0 < 1 + Real.exp x := by positivity
  have heq : 1 + Real.exp (-x) = Real.exp (-x) * (1 + Real.exp x) := by
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
  rw [heq, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]

private lemma tanh_secant_nonneg_of_le {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) :
    0 ≤ (Real.tanh a / a) * u - Real.tanh u := by
  have hu := ha.trans_le hau
  have hle : Real.tanh u ≤ (Real.tanh a / a) * u := by
    rw [← div_le_iff₀ hu]; exact antitoneOn_Ioi_tanh_div ha hu hau
  linarith

private lemma tanh_secant_nonpos_of_le {a u : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) :
    (Real.tanh a / a) * u - Real.tanh u ≤ 0 := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp [Real.tanh_zero]
  · have ha := hupos.trans_le hua
    have hle : (Real.tanh a / a) * u ≤ Real.tanh u := by
      rw [← le_div_iff₀ hupos]; exact antitoneOn_Ioi_tanh_div hupos ha hua
    linarith

private lemma hasMajorantCurvature_logisticPotential_pos {t : ℝ} (htpos : 0 < t) (x : ℝ) :
    logisticPotential x ≤ logisticPotential t + deriv logisticPotential t * (x - t) +
      logisticPsi t / 2 * (x - t) ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ logisticPotential t + deriv logisticPotential t * (s - t) +
    logisticPsi t / 2 * (s - t) ^ 2 - logisticPotential s
  let g' : ℝ → ℝ := fun s ↦ deriv logisticPotential t + logisticPsi t * (s - t) -
    deriv logisticPotential s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    (hasDerivAt_quad_approx (logisticPotential t) (deriv logisticPotential t)
      (logisticPsi t) t s).sub (differentiable_logisticPotential s).hasDerivAt
  have hg'_eq : ∀ s : ℝ,
      g' s = (Real.tanh (t / 2) / (t / 2) * (s / 2) - Real.tanh (s / 2)) / 2 := by
    intro s
    have hd_tanh : ∀ y : ℝ, deriv logisticPotential y = 1 / 2 + Real.tanh (y / 2) / 2 := fun y ↦ by
      rw [deriv_logisticPotential, ← sigmoid_sub_half_eq_tanh_div_two]
      have hsig : Real.exp y / (1 + Real.exp y) = (1 + Real.exp (-y))⁻¹ := by
        rw [Real.exp_neg]; field_simp; ring
      rw [hsig]; ring
    dsimp [g']; rw [logisticPsi_eq_tanh htpos.ne', hd_tanh t, hd_tanh s]
    field_simp [htpos.ne']; ring
  have hg_t : g t = 0 := by simp [g]
  have hg_neg_t : g (-t) = 0 := by
    have hd_t : deriv logisticPotential t = (1 + Real.exp (-t))⁻¹ := by
      rw [deriv_logisticPotential, Real.exp_neg]; field_simp; ring
    rw [show g (-t) = logisticPotential t + deriv logisticPotential t * (-t - t) +
      logisticPsi t / 2 * (-t - t) ^ 2 - logisticPotential (-t) from rfl,
      logisticPotential_neg t, logisticPsi_of_ne_zero htpos.ne', hd_t]
    field_simp [htpos.ne']; ring
  have hg_nonneg : 0 ≤ g x := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rcases le_total t x with htx | hxt
      · exact hg_t ▸ (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t)
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [hg'_eq]; exact div_nonneg (tanh_secant_nonneg_of_le (half_pos htpos)
              (by linarith [(by simpa [interior_Ici] using hs : t < s)])) zero_le_two))
          (mem_Ici.mpr le_rfl) (mem_Ici.mpr htx) htx
      · exact hg_t ▸ (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).hasDerivWithinAt)
          (fun s hs ↦ by
            let hm : s ∈ Ioo 0 t := by simpa [interior_Icc] using hs
            rw [hg'_eq]; exact div_nonpos_of_nonpos_of_nonneg
              (tanh_secant_nonpos_of_le (half_pos hm.1).le (by linarith [hm.2])) zero_le_two))
          ⟨hx0, hxt⟩ ⟨htpos.le, le_rfl⟩ hxt
    · rcases le_total (-t) x with htx | hxt
      · exact hg_neg_t ▸ (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-t) 0)
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).hasDerivWithinAt)
          (fun s hs ↦ by
            let hm : s ∈ Ioo (-t) 0 := by simpa [interior_Icc] using hs
            rw [hg'_eq]
            have hneg := tanh_secant_nonpos_of_le (half_pos (neg_pos.mpr hm.2)).le
              (show (-s) / 2 ≤ t / 2 by linarith [hm.1])
            have halg : Real.tanh (t / 2) / (t / 2) * (s / 2) - Real.tanh (s / 2) =
                -(Real.tanh (t / 2) / (t / 2) * (-s / 2) - Real.tanh (-s / 2)) := by
              rw [show s / 2 = -(-s / 2) by ring, Real.tanh_neg]; ring
            rw [halg]; linarith)) ⟨le_rfl, (neg_lt_zero.mpr htpos).le⟩ ⟨htx, hx0.le⟩ htx
      · exact hg_neg_t ▸ (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic (-t))
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [hg'_eq]
            have hpos := tanh_secant_nonneg_of_le (half_pos htpos)
              (show t / 2 ≤ -s / 2 by linarith [(by simpa [interior_Iic] using hs : s < -t)])
            have halg : Real.tanh (t / 2) / (t / 2) * (s / 2) - Real.tanh (s / 2) =
                -(Real.tanh (t / 2) / (t / 2) * (-s / 2) - Real.tanh (-s / 2)) := by
              rw [show s / 2 = -(-s / 2) by ring, Real.tanh_neg]; ring
            rw [halg]; linarith)) (mem_Iic.mpr hxt) (mem_Iic.mpr le_rfl) hxt
  have hg_val : 0 ≤ logisticPotential t + deriv logisticPotential t * (x - t) +
      logisticPsi t / 2 * (x - t) ^ 2 - logisticPotential x := hg_nonneg
  linarith
/-- `logisticPotential` satisfies `HasMajorantCurvature` with `logisticPsi`. -/
theorem hasMajorantCurvature_logisticPotential :
    HasMajorantCurvature logisticPotential logisticPsi := by
  refine ⟨differentiable_logisticPotential, logisticPsi_pos, fun t x ↦ ?_⟩
  rcases lt_trichotomy t 0 with htneg | rfl | htpos
  · have hmain := hasMajorantCurvature_logisticPotential_pos (neg_pos.mpr htneg) (-x)
    have hd_neg : deriv logisticPotential (-t) = 1 - deriv logisticPotential t := by
      rw [deriv_logisticPotential, deriv_logisticPotential, Real.exp_neg]; field_simp; ring
    rw [logisticPotential_neg x, logisticPotential_neg t, hd_neg, logisticPsi_neg] at hmain
    linarith
  · rw [logisticPotential_apply, logisticPotential_apply, deriv_logisticPotential, logisticPsi_zero]
    norm_num
    have hcosh := Real.cosh_le_exp_half_sq (x / 2)
    have h2 : 1 + Real.exp x = 2 * Real.exp (x / 2) * Real.cosh (x / 2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      have h2' : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    rw [h2, Real.log_mul (by positivity) (Real.cosh_pos _).ne',
      Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    have hlogc : Real.log (Real.cosh (x / 2)) ≤ (x / 2) ^ 2 / 2 :=
      (Real.log_le_log (Real.cosh_pos _) hcosh).trans_eq (Real.log_exp _)
    linarith
  · exact hasMajorantCurvature_logisticPotential_pos htpos x
/-- Cauchy potential `\phi(x) = \log(1 + x^2 / \delta^2)`. -/
def cauchyPotential (δ x : ℝ) : ℝ := Real.log (1 + x ^ 2 / δ ^ 2)
theorem cauchyPotential_def (δ : ℝ) :
    cauchyPotential δ = fun x ↦ Real.log (1 + x ^ 2 / δ ^ 2) := by rfl
@[grind =] theorem cauchyPotential_apply (δ x : ℝ) :
    cauchyPotential δ x = Real.log (1 + x ^ 2 / δ ^ 2) := by rfl
/-- Cauchy curvature `\beta(t) = 2 (t^2 + \delta^2)^{-1}`. -/
def cauchyCurvature (δ t : ℝ) : ℝ := 2 * (t ^ 2 + δ ^ 2)⁻¹
theorem cauchyCurvature_def (δ : ℝ) : cauchyCurvature δ = fun t ↦ 2 * (t ^ 2 + δ ^ 2)⁻¹ := by rfl
@[grind =] theorem cauchyCurvature_apply (δ t : ℝ) :
    cauchyCurvature δ t = 2 * (t ^ 2 + δ ^ 2)⁻¹ := by rfl
/-- Continuity of `cauchyCurvature δ` when `0 < δ`. -/
theorem continuous_cauchyCurvature {δ : ℝ} (hδ : 0 < δ) : Continuous (cauchyCurvature δ) := by
  rw [cauchyCurvature_def]
  exact Continuous.mul continuous_const (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity)

private lemma hasDerivAt_cauchyPotential_aux {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (cauchyPotential δ) (2 * x * (x ^ 2 + δ ^ 2)⁻¹) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2 / δ ^ 2) (2 * x / δ ^ 2) x := by
    refine (((hasDerivAt_id x).pow 2).div_const (δ ^ 2) |>.const_add 1).congr_deriv ?_
    change (2 * x ^ (2 - 1) * 1) / δ ^ 2 = 2 * x / δ ^ 2; ring
  refine (hinner.log (one_add_sq_div_sq_pos δ x).ne').congr_deriv ?_
  have hδ2 : δ ^ 2 ≠ 0 := (pow_pos hδ 2).ne'; have hpos : x ^ 2 + δ ^ 2 ≠ 0 := by positivity
  field_simp; ring
/-- Differentiability of `cauchyPotential δ` when `0 < δ`. -/
theorem differentiable_cauchyPotential {δ : ℝ} (hδ : 0 < δ) :
    Differentiable ℝ (cauchyPotential δ) :=
  fun x ↦ (hasDerivAt_cauchyPotential_aux hδ x).differentiableAt
/-- First derivative of `cauchyPotential δ` when `0 < δ`:
`\dot{\phi}(x) = 2x (x^2 + \delta^2)^{-1}`. -/
theorem deriv_cauchyPotential {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (cauchyPotential δ) x = 2 * x * (x ^ 2 + δ ^ 2)⁻¹ :=
  (hasDerivAt_cauchyPotential_aux hδ x).deriv
/-- `cauchyPotential δ` satisfies `HasMajorantCurvature` with `cauchyCurvature δ` when `0 < δ`. -/
theorem hasMajorantCurvature_cauchyPotential {δ : ℝ} (hδ : 0 < δ) :
    HasMajorantCurvature (cauchyPotential δ) (cauchyCurvature δ) := by
  refine ⟨differentiable_cauchyPotential hδ, fun t ↦ by
    rw [cauchyCurvature_apply]; positivity, fun t x ↦ ?_⟩
  rw [cauchyPotential_apply, cauchyPotential_apply, deriv_cauchyPotential hδ, cauchyCurvature_apply]
  have hpos_x := one_add_sq_div_sq_pos δ x; have hpos_t := one_add_sq_div_sq_pos δ t
  have hlog : Real.log (1 + x ^ 2 / δ ^ 2) - Real.log (1 + t ^ 2 / δ ^ 2) ≤
      (1 + x ^ 2 / δ ^ 2) / (1 + t ^ 2 / δ ^ 2) - 1 := by
    rw [← Real.log_div hpos_x.ne' hpos_t.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hpos_x hpos_t)
  have hident : (1 + x ^ 2 / δ ^ 2) / (1 + t ^ 2 / δ ^ 2) - 1 =
      2 * t * (t ^ 2 + δ ^ 2)⁻¹ * (x - t) + 2 * (t ^ 2 + δ ^ 2)⁻¹ / 2 * (x - t) ^ 2 := by
    have hδ2 : δ ^ 2 ≠ 0 := (pow_pos hδ 2).ne'
    have htd : t ^ 2 + δ ^ 2 ≠ 0 := by positivity
    have h1t : 1 + t ^ 2 / δ ^ 2 ≠ 0 := hpos_t.ne'
    field_simp; ring
  linarith

end BenchmarkPotentials

/-! ### Section 4: Gaussian Tangent Minorants, Majorants, Integrability, and First Bounds -/
section GaussianBounds
/-- Standard deviation `\underline{\sigma}(t) = 1 / \sqrt{\beta(t)}` of the Gaussian minorant. -/
def minorantSigma (β : ℝ → ℝ) (t : ℝ) : ℝ := 1 / Real.sqrt (β t)
theorem minorantSigma_def (β : ℝ → ℝ) : minorantSigma β = fun t ↦ 1 / Real.sqrt (β t) := by rfl
@[grind =] theorem minorantSigma_apply (β : ℝ → ℝ) (t : ℝ) :
    minorantSigma β t = 1 / Real.sqrt (β t) := by rfl
/-- Mean `\underline{u}(t) = t - \underline{\sigma}(t)^2 \dot{\phi}(t)` of the minorant. -/
def minorantMean (φ β : ℝ → ℝ) (t : ℝ) : ℝ := t - minorantSigma β t ^ 2 * deriv φ t
theorem minorantMean_def (φ β : ℝ → ℝ) :
    minorantMean φ β = fun t ↦ t - minorantSigma β t ^ 2 * deriv φ t := by rfl
@[grind =] theorem minorantMean_apply (φ β : ℝ → ℝ) (t : ℝ) :
    minorantMean φ β t = t - minorantSigma β t ^ 2 * deriv φ t := by rfl
/-- Scale factor `\underline{C}(t)` of the Gaussian minorant. -/
def minorantScale (φ β : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (2 * Real.pi * minorantSigma β t ^ 2) *
  Real.exp (-φ t + minorantSigma β t ^ 2 / 2 * deriv φ t ^ 2)
theorem minorantScale_def (φ β : ℝ → ℝ) : minorantScale φ β = fun t ↦
    Real.sqrt (2 * Real.pi * minorantSigma β t ^ 2) *
      Real.exp (-φ t + minorantSigma β t ^ 2 / 2 * deriv φ t ^ 2) := by rfl
@[grind =] theorem minorantScale_apply (φ β : ℝ → ℝ) (t : ℝ) : minorantScale φ β t =
    Real.sqrt (2 * Real.pi * minorantSigma β t ^ 2) *
      Real.exp (-φ t + minorantSigma β t ^ 2 / 2 * deriv φ t ^ 2) := by rfl
/-- Unnormalized Gaussian tangent minorant `\underline{b}(x; t)`. -/
def gaussMinorant (φ β : ℝ → ℝ) (t x : ℝ) : ℝ :=
  minorantScale φ β t * gaussDensity (minorantMean φ β t) (minorantSigma β t) x
theorem gaussMinorant_def (φ β : ℝ → ℝ) (t : ℝ) : gaussMinorant φ β t =
    fun x ↦ minorantScale φ β t * gaussDensity (minorantMean φ β t) (minorantSigma β t) x := by
  rfl
@[grind =] theorem gaussMinorant_apply (φ β : ℝ → ℝ) (t x : ℝ) : gaussMinorant φ β t x =
    minorantScale φ β t * gaussDensity (minorantMean φ β t) (minorantSigma β t) x := by rfl
/-- Standard deviation `\overline{\sigma}(t) = 1 / \sqrt{\nu(t)}` of the Gaussian majorant. -/
def majorantSigma (ν : ℝ → ℝ) (t : ℝ) : ℝ := 1 / Real.sqrt (ν t)
theorem majorantSigma_def (ν : ℝ → ℝ) : majorantSigma ν = fun t ↦ 1 / Real.sqrt (ν t) := by rfl
@[grind =] theorem majorantSigma_apply (ν : ℝ → ℝ) (t : ℝ) :
    majorantSigma ν t = 1 / Real.sqrt (ν t) := by rfl
/-- Mean `\overline{u}(t) = t - \overline{\sigma}(t)^2 \dot{\phi}(t)` of the majorant. -/
def majorantMean (φ ν : ℝ → ℝ) (t : ℝ) : ℝ := t - majorantSigma ν t ^ 2 * deriv φ t
theorem majorantMean_def (φ ν : ℝ → ℝ) :
    majorantMean φ ν = fun t ↦ t - majorantSigma ν t ^ 2 * deriv φ t := by rfl
@[grind =] theorem majorantMean_apply (φ ν : ℝ → ℝ) (t : ℝ) :
    majorantMean φ ν t = t - majorantSigma ν t ^ 2 * deriv φ t := by rfl
/-- Scale factor `\overline{C}(t)` of the Gaussian majorant. -/
def majorantScale (φ ν : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (2 * Real.pi * majorantSigma ν t ^ 2) *
  Real.exp (-φ t + majorantSigma ν t ^ 2 / 2 * deriv φ t ^ 2)
theorem majorantScale_def (φ ν : ℝ → ℝ) : majorantScale φ ν = fun t ↦
    Real.sqrt (2 * Real.pi * majorantSigma ν t ^ 2) *
      Real.exp (-φ t + majorantSigma ν t ^ 2 / 2 * deriv φ t ^ 2) := by rfl
@[grind =] theorem majorantScale_apply (φ ν : ℝ → ℝ) (t : ℝ) : majorantScale φ ν t =
    Real.sqrt (2 * Real.pi * majorantSigma ν t ^ 2) *
      Real.exp (-φ t + majorantSigma ν t ^ 2 / 2 * deriv φ t ^ 2) := by rfl
/-- Unnormalized Gaussian tangent majorant `\overline{b}(x; t)`. -/
def gaussMajorant (φ ν : ℝ → ℝ) (t x : ℝ) : ℝ :=
  majorantScale φ ν t * gaussDensity (majorantMean φ ν t) (majorantSigma ν t) x
theorem gaussMajorant_def (φ ν : ℝ → ℝ) (t : ℝ) : gaussMajorant φ ν t =
    fun x ↦ majorantScale φ ν t * gaussDensity (majorantMean φ ν t) (majorantSigma ν t) x := by
  rfl
@[grind =] theorem gaussMajorant_apply (φ ν : ℝ → ℝ) (t x : ℝ) : gaussMajorant φ ν t x =
    majorantScale φ ν t * gaussDensity (majorantMean φ ν t) (majorantSigma ν t) x := by rfl
/-- Positivity of `minorantSigma β t` when `0 < β t`. -/
theorem minorantSigma_pos {β : ℝ → ℝ} {t : ℝ} (hβ : 0 < β t) : 0 < minorantSigma β t := by
  rw [minorantSigma_apply]; positivity
/-- Variance identity `minorantSigma β t ^ 2 = (β t)⁻¹` when `0 < β t`. -/
theorem minorantSigma_sq {β : ℝ → ℝ} {t : ℝ} (hβ : 0 < β t) :
    minorantSigma β t ^ 2 = (β t)⁻¹ := by
  rw [minorantSigma_apply, one_div, inv_pow, Real.sq_sqrt hβ.le]
/-- Positivity of `minorantScale φ β t` when `0 < β t`. -/
theorem minorantScale_pos (φ : ℝ → ℝ) {β : ℝ → ℝ} {t : ℝ} (hβ : 0 < β t) :
    0 < minorantScale φ β t := by
  rw [minorantScale_apply]; have hσ := minorantSigma_pos hβ; have hpi := Real.pi_pos; positivity
/-- Positivity of `gaussMinorant φ β t x` when `0 < β t`. -/
theorem gaussMinorant_pos (φ : ℝ → ℝ) {β : ℝ → ℝ} {t : ℝ} (hβ : 0 < β t) (x : ℝ) :
    0 < gaussMinorant φ β t x :=
  mul_pos (minorantScale_pos φ hβ) (gaussDensity_pos (minorantSigma_pos hβ) _ x)
/-- Nonnegativity of `gaussMinorant φ β t x`. -/
theorem gaussMinorant_nonneg (φ β : ℝ → ℝ) (t x : ℝ) : 0 ≤ gaussMinorant φ β t x := by
  rw [gaussMinorant_apply, minorantScale_apply]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (gaussDensity_nonneg _ _ _)
/-- Positivity of `majorantSigma ν t` when `0 < ν t`. -/
theorem majorantSigma_pos {ν : ℝ → ℝ} {t : ℝ} (hν : 0 < ν t) : 0 < majorantSigma ν t := by
  rw [majorantSigma_apply]; positivity
/-- Variance identity `majorantSigma ν t ^ 2 = (ν t)⁻¹` when `0 < ν t`. -/
theorem majorantSigma_sq {ν : ℝ → ℝ} {t : ℝ} (hν : 0 < ν t) :
    majorantSigma ν t ^ 2 = (ν t)⁻¹ := by
  rw [majorantSigma_apply, one_div, inv_pow, Real.sq_sqrt hν.le]
/-- Positivity of `majorantScale φ ν t` when `0 < ν t`. -/
theorem majorantScale_pos (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t : ℝ} (hν : 0 < ν t) :
    0 < majorantScale φ ν t := by
  rw [majorantScale_apply]; have hσ := majorantSigma_pos hν; have hpi := Real.pi_pos; positivity
/-- Positivity of `gaussMajorant φ ν t x` when `0 < ν t`. -/
theorem gaussMajorant_pos (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t : ℝ} (hν : 0 < ν t) (x : ℝ) :
    0 < gaussMajorant φ ν t x :=
  mul_pos (majorantScale_pos φ hν) (gaussDensity_pos (majorantSigma_pos hν) _ x)
/-- Nonnegativity of `gaussMajorant φ ν t x`. -/
theorem gaussMajorant_nonneg (φ ν : ℝ → ℝ) (t x : ℝ) : 0 ≤ gaussMajorant φ ν t x := by
  rw [gaussMajorant_apply, majorantScale_apply]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (gaussDensity_nonneg _ _ _)

private lemma unnormGaussian_eq_exp_quadratic (φ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (t x : ℝ) :
    (Real.sqrt (2 * Real.pi * (1 / Real.sqrt c) ^ 2) *
      Real.exp (-φ t + (1 / Real.sqrt c) ^ 2 / 2 * deriv φ t ^ 2)) *
      gaussDensity (t - (1 / Real.sqrt c) ^ 2 * deriv φ t) (1 / Real.sqrt c) x =
      Real.exp (-(φ t + deriv φ t * (x - t) + c / 2 * (x - t) ^ 2)) := by
  have hsq : (1 / Real.sqrt c) ^ 2 = c⁻¹ := by rw [one_div, inv_pow, Real.sq_sqrt hc.le]
  have hpi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (1 / Real.sqrt c) ^ 2) := by rw [hsq]; positivity
  rw [gaussDensity_apply]
  have hcancel : (Real.sqrt (2 * Real.pi * (1 / Real.sqrt c) ^ 2) *
      Real.exp (-φ t + (1 / Real.sqrt c) ^ 2 / 2 * deriv φ t ^ 2)) *
      ((Real.sqrt (2 * Real.pi * (1 / Real.sqrt c) ^ 2))⁻¹ *
        Real.exp (-(x - (t - (1 / Real.sqrt c) ^ 2 * deriv φ t)) ^ 2 /
          (2 * (1 / Real.sqrt c) ^ 2))) =
      Real.exp (-φ t + (1 / Real.sqrt c) ^ 2 / 2 * deriv φ t ^ 2) *
        Real.exp (-(x - (t - (1 / Real.sqrt c) ^ 2 * deriv φ t)) ^ 2 /
          (2 * (1 / Real.sqrt c) ^ 2)) := by have hne := hsqrt_pos.ne'; field_simp
  rw [hcancel, ← Real.exp_add]; congr 1; rw [hsq]; field_simp [hc.ne']; ring
/-- Closed-form exponential identity for `gaussMinorant` when `0 < β t`. -/
theorem gaussMinorant_eq_exp (φ : ℝ → ℝ) {β : ℝ → ℝ} {t : ℝ} (hβ : 0 < β t) (x : ℝ) :
    gaussMinorant φ β t x = Real.exp (-(φ t + deriv φ t * (x - t) + β t / 2 * (x - t) ^ 2)) := by
  simpa [gaussMinorant_apply, minorantScale_apply, minorantMean_apply, minorantSigma_apply] using
    unnormGaussian_eq_exp_quadratic φ hβ t x
/-- Closed-form exponential identity for `gaussMajorant` when `0 < ν t`. -/
theorem gaussMajorant_eq_exp (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t : ℝ} (hν : 0 < ν t) (x : ℝ) :
    gaussMajorant φ ν t x = Real.exp (-(φ t + deriv φ t * (x - t) + ν t / 2 * (x - t) ^ 2)) := by
  simpa [gaussMajorant_apply, majorantScale_apply, majorantMean_apply, majorantSigma_apply] using
    unnormGaussian_eq_exp_quadratic φ hν t x
/-- Pointwise minorant inequality `\underline{b}(x; t) \le \pi(x)` under
`HasMajorantCurvature φ β`. -/
theorem gaussMinorant_le_unnormLogDensity {φ β : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (t x : ℝ) : gaussMinorant φ β t x ≤ unnormLogDensity φ x := by
  rw [gaussMinorant_eq_exp φ (hβ.2.1 t) x, unnormLogDensity_apply]
  exact Real.exp_le_exp.mpr (neg_le_neg (hβ.2.2 t x))
/-- Tangency equality `\underline{b}(t; t) = \pi(t)` when `0 < β t`. -/
theorem gaussMinorant_self (φ : ℝ → ℝ) {β : ℝ → ℝ} {t : ℝ} (hβ : 0 < β t) :
    gaussMinorant φ β t t = unnormLogDensity φ t := by
  rw [gaussMinorant_eq_exp φ hβ t, unnormLogDensity_apply]; simp
/-- `gaussMinorant φ β t` is a tangent minorant to `unnormLogDensity φ` at `t`. -/
theorem isTangentMinorantAt_gaussMinorant {φ β : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (t : ℝ) :
    IsTangentMinorantAt (gaussMinorant φ β t) (unnormLogDensity φ) t :=
  ⟨gaussMinorant_le_unnormLogDensity hβ t, gaussMinorant_self φ (hβ.2.1 t)⟩
/-- Pointwise majorant inequality `\pi(x) \le \overline{b}(x; t)` under
`HasMinorantCurvature φ ν`. -/
theorem unnormLogDensity_le_gaussMajorant {φ ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν) (t x : ℝ) : unnormLogDensity φ x ≤ gaussMajorant φ ν t x := by
  rw [gaussMajorant_eq_exp φ (hν.2.1 t) x, unnormLogDensity_apply]
  exact Real.exp_le_exp.mpr (neg_le_neg (hν.2.2 t x))
/-- Tangency equality `\overline{b}(t; t) = \pi(t)` when `0 < ν t`. -/
theorem gaussMajorant_self (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t : ℝ} (hν : 0 < ν t) :
    gaussMajorant φ ν t t = unnormLogDensity φ t := by
  rw [gaussMajorant_eq_exp φ hν t, unnormLogDensity_apply]; simp
/-- `gaussMajorant φ ν t` is a tangent majorant to `unnormLogDensity φ` at `t`. -/
theorem isTangentMajorantAt_gaussMajorant {φ ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν) (t : ℝ) :
    IsTangentMajorantAt (gaussMajorant φ ν t) (unnormLogDensity φ) t :=
  ⟨unnormLogDensity_le_gaussMajorant hν t, gaussMajorant_self φ (hν.2.1 t)⟩
/-- Continuity of `x ↦ gaussMinorant φ β t x`. -/
@[continuity, fun_prop] theorem continuous_gaussMinorant (φ β : ℝ → ℝ) (t : ℝ) :
    Continuous (gaussMinorant φ β t) := by
  rw [gaussMinorant_def]; exact continuous_const.mul (continuous_gaussDensity _ _)
/-- Continuity of `x ↦ gaussMajorant φ ν t x`. -/
@[continuity, fun_prop] theorem continuous_gaussMajorant (φ ν : ℝ → ℝ) (t : ℝ) :
    Continuous (gaussMajorant φ ν t) := by
  rw [gaussMajorant_def]; exact continuous_const.mul (continuous_gaussDensity _ _)
/-- Polynomially bounded `AEStronglyMeasurable` functions are integrable against `gaussDensity μ σ`
when `0 < σ`. -/
theorem integrable_mul_gaussDensity_of_abs_le {σ : ℝ} (hσ : 0 < σ) (μ : ℝ)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ f x * gaussDensity μ σ x) := by
  have hdom : Integrable (fun x : ℝ ↦ C * (gaussDensity μ σ x + |x| ^ k * gaussDensity μ σ x)) :=
    ((integrable_gaussDensity hσ μ).add (integrable_abs_pow_mul_gaussDensity hσ μ k)).const_mul C
  refine hdom.mono' (hf.mul (continuous_gaussDensity μ σ).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg μ σ x)]
  calc |f x| * gaussDensity μ σ x ≤ C * (1 + |x| ^ k) * gaussDensity μ σ x :=
        mul_le_mul_of_nonneg_right (hbound x) (gaussDensity_nonneg μ σ x)
    _ = C * (gaussDensity μ σ x + |x| ^ k * gaussDensity μ σ x) := by ring

private lemma aestronglyMeasurable_funPosPart {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (funPosPart f) volume :=
  ((continuous_id : Continuous (fun x : ℝ ↦ x)).max continuous_const).comp_aestronglyMeasurable hf
private lemma aestronglyMeasurable_funNegPart {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (funNegPart f) volume :=
  (continuous_neg.max continuous_const).comp_aestronglyMeasurable hf
private lemma funPosPart_abs_le {f : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) (x : ℝ) :
    |funPosPart f x| ≤ C * (1 + |x| ^ k) := by
  rw [abs_of_nonneg (funPosPart_nonneg f x), funPosPart_apply]
  exact (max_le (le_abs_self (f x)) (abs_nonneg (f x))).trans (hbound x)
private lemma funNegPart_abs_le {f : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) (x : ℝ) :
    |funNegPart f x| ≤ C * (1 + |x| ^ k) := by
  rw [abs_of_nonneg (funNegPart_nonneg f x), funNegPart_apply]
  exact (max_le (neg_le_abs (f x)) (abs_nonneg (f x))).trans (hbound x)
private lemma integrable_mul_scale_gaussDensity {σ : ℝ} (hσ : 0 < σ) (μ c : ℝ)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |g x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ g x * (c * gaussDensity μ σ x)) := by
  have h0 := (integrable_mul_gaussDensity_of_abs_le hσ μ hg hbound).const_mul c
  exact h0.congr (ae_of_all _ fun x ↦ by dsimp only; ring)
/-- Automatic integrability of `f * unnormLogDensity φ` under `HasMinorantCurvature φ ν`. -/
theorem integrable_mul_unnormLogDensity {φ ν : ℝ → ℝ} (hν : HasMinorantCurvature φ ν)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ f x * unnormLogDensity φ x) := by
  have hmaj : Integrable (fun x : ℝ ↦ |f x| * gaussMajorant φ ν 0 x) :=
    integrable_mul_scale_gaussDensity (majorantSigma_pos (hν.2.1 0)) (majorantMean φ ν 0)
      (majorantScale φ ν 0) (continuous_abs.comp_aestronglyMeasurable hf)
      fun x ↦ by simpa only [abs_abs] using hbound x
  have hpi_meas : AEStronglyMeasurable (unnormLogDensity φ) volume :=
    (Real.continuous_exp.comp hν.1.continuous.neg).aestronglyMeasurable
  refine hmaj.mono' (hf.mul hpi_meas) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unnormLogDensity_nonneg φ x)]
  exact mul_le_mul_of_nonneg_left (unnormLogDensity_le_gaussMajorant hν 0 x) (abs_nonneg _)
/-- Automatic integrability of `funPosPart f * gaussMinorant φ β t` for `0 < β t`. -/
theorem integrable_funPosPart_mul_gaussMinorant (φ : ℝ → ℝ) {β : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β t) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ funPosPart f x * gaussMinorant φ β t x) :=
  integrable_mul_scale_gaussDensity (minorantSigma_pos hβ) (minorantMean φ β t)
    (minorantScale φ β t) (aestronglyMeasurable_funPosPart hf) (funPosPart_abs_le hbound)
/-- Automatic integrability of `funPosPart f * gaussMajorant φ ν t` for `0 < ν t`. -/
theorem integrable_funPosPart_mul_gaussMajorant (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t : ℝ}
    (hν : 0 < ν t) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ funPosPart f x * gaussMajorant φ ν t x) :=
  integrable_mul_scale_gaussDensity (majorantSigma_pos hν) (majorantMean φ ν t)
    (majorantScale φ ν t) (aestronglyMeasurable_funPosPart hf) (funPosPart_abs_le hbound)
/-- Automatic integrability of `funNegPart f * gaussMinorant φ β t` for `0 < β t`. -/
theorem integrable_funNegPart_mul_gaussMinorant (φ : ℝ → ℝ) {β : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β t) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ funNegPart f x * gaussMinorant φ β t x) :=
  integrable_mul_scale_gaussDensity (minorantSigma_pos hβ) (minorantMean φ β t)
    (minorantScale φ β t) (aestronglyMeasurable_funNegPart hf) (funNegPart_abs_le hbound)
/-- Automatic integrability of `funNegPart f * gaussMajorant φ ν t` for `0 < ν t`. -/
theorem integrable_funNegPart_mul_gaussMajorant (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t : ℝ}
    (hν : 0 < ν t) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Integrable (fun x : ℝ ↦ funNegPart f x * gaussMajorant φ ν t x) :=
  integrable_mul_scale_gaussDensity (majorantSigma_pos hν) (majorantMean φ ν t)
    (majorantScale φ ν t) (aestronglyMeasurable_funNegPart hf) (funNegPart_abs_le hbound)
/-- Polynomial bound `|P.eval x| ≤ C * (1 + |x| ^ P.natDegree)` for every `P : Polynomial ℝ`. -/
theorem exists_abs_polynomial_eval_le (P : Polynomial ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, |P.eval x| ≤ C * (1 + |x| ^ P.natDegree) := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|, fun x ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i|
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |x| ^ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (1 + |x| ^ P.natDegree) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases le_or_gt |x| 1 with hx1 | hx1
        · exact (pow_le_one₀ (abs_nonneg x) hx1).trans (le_add_of_nonneg_right (by positivity))
        · exact (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
            (le_add_of_nonneg_left zero_le_one)
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (1 + |x| ^ P.natDegree) := by
        rw [← Finset.sum_mul]
/-- Monomial `monomialFun k` satisfies `|monomialFun k x| ≤ 1 * (1 + |x| ^ k)`. -/
theorem abs_monomialFun_le (k : ℕ) (x : ℝ) : |monomialFun k x| ≤ 1 * (1 + |x| ^ k) := by
  rw [monomialFun_apply, abs_pow, one_mul]; exact le_add_of_nonneg_left zero_le_one
/-- Integrability of `monomialFun k x * unnormLogDensity φ x` under `HasMinorantCurvature`. -/
theorem integrable_monomialFun_mul_unnormLogDensity {φ ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν) (k : ℕ) :
    Integrable (fun x : ℝ ↦ monomialFun k x * unnormLogDensity φ x) :=
  integrable_mul_unnormLogDensity hν (continuous_pow k).aestronglyMeasurable (abs_monomialFun_le k)
/-- Integrability of `P.eval x * unnormLogDensity φ x` under `HasMinorantCurvature`. -/
theorem integrable_polynomial_eval_mul_unnormLogDensity {φ ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν) (P : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ P.eval x * unnormLogDensity φ x) := by
  obtain ⟨C, hC⟩ := exists_abs_polynomial_eval_le P
  exact integrable_mul_unnormLogDensity hν P.continuous.aestronglyMeasurable hC
/-- Single-tangency-point lower bound `\underline{\mathcal{I}}(t)`. -/
def singleLowerBound (f φ β ν : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x : ℝ, funPosPart f x * gaussMinorant φ β t x) -
    ∫ x : ℝ, funNegPart f x * gaussMajorant φ ν t x
theorem singleLowerBound_def (f φ β ν : ℝ → ℝ) :
    singleLowerBound f φ β ν = fun t ↦ (∫ x : ℝ, funPosPart f x * gaussMinorant φ β t x) -
      ∫ x : ℝ, funNegPart f x * gaussMajorant φ ν t x := by rfl
@[grind =] theorem singleLowerBound_apply (f φ β ν : ℝ → ℝ) (t : ℝ) :
    singleLowerBound f φ β ν t = (∫ x : ℝ, funPosPart f x * gaussMinorant φ β t x) -
      ∫ x : ℝ, funNegPart f x * gaussMajorant φ ν t x := by rfl
/-- Single-tangency-point upper bound `\overline{\mathcal{I}}(t)`. -/
def singleUpperBound (f φ β ν : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x : ℝ, funPosPart f x * gaussMajorant φ ν t x) -
    ∫ x : ℝ, funNegPart f x * gaussMinorant φ β t x
theorem singleUpperBound_def (f φ β ν : ℝ → ℝ) :
    singleUpperBound f φ β ν = fun t ↦ (∫ x : ℝ, funPosPart f x * gaussMajorant φ ν t x) -
      ∫ x : ℝ, funNegPart f x * gaussMinorant φ β t x := by rfl
@[grind =] theorem singleUpperBound_apply (f φ β ν : ℝ → ℝ) (t : ℝ) :
    singleUpperBound f φ β ν t = (∫ x : ℝ, funPosPart f x * gaussMajorant φ ν t x) -
      ∫ x : ℝ, funNegPart f x * gaussMinorant φ β t x := by rfl
/-- Factored form of `singleLowerBound` in terms of scales and `gaussDensity`. -/
theorem singleLowerBound_eq_scale_mul (f φ β ν : ℝ → ℝ) (t : ℝ) :
    singleLowerBound f φ β ν t = minorantScale φ β t *
        (∫ x : ℝ, funPosPart f x * gaussDensity (minorantMean φ β t) (minorantSigma β t) x) -
      majorantScale φ ν t *
        (∫ x : ℝ, funNegPart f x * gaussDensity (majorantMean φ ν t) (majorantSigma ν t) x) := by
  have h1 : (∫ x : ℝ, funPosPart f x * gaussMinorant φ β t x) = minorantScale φ β t *
      ∫ x : ℝ, funPosPart f x * gaussDensity (minorantMean φ β t) (minorantSigma β t) x := by
    simp only [gaussMinorant_apply]; simp_rw [mul_left_comm (funPosPart f _), integral_const_mul]
  have h2 : (∫ x : ℝ, funNegPart f x * gaussMajorant φ ν t x) = majorantScale φ ν t *
      ∫ x : ℝ, funNegPart f x * gaussDensity (majorantMean φ ν t) (majorantSigma ν t) x := by
    simp only [gaussMajorant_apply]; simp_rw [mul_left_comm (funNegPart f _), integral_const_mul]
  rw [singleLowerBound_apply, h1, h2]
/-- Factored form of `singleUpperBound` in terms of scales and `gaussDensity`. -/
theorem singleUpperBound_eq_scale_mul (f φ β ν : ℝ → ℝ) (t : ℝ) :
    singleUpperBound f φ β ν t = majorantScale φ ν t *
        (∫ x : ℝ, funPosPart f x * gaussDensity (majorantMean φ ν t) (majorantSigma ν t) x) -
      minorantScale φ β t *
        (∫ x : ℝ, funNegPart f x * gaussDensity (minorantMean φ β t) (minorantSigma β t) x) := by
  have h1 : (∫ x : ℝ, funPosPart f x * gaussMajorant φ ν t x) = majorantScale φ ν t *
      ∫ x : ℝ, funPosPart f x * gaussDensity (majorantMean φ ν t) (majorantSigma ν t) x := by
    simp only [gaussMajorant_apply]; simp_rw [mul_left_comm (funPosPart f _), integral_const_mul]
  have h2 : (∫ x : ℝ, funNegPart f x * gaussMinorant φ β t x) = minorantScale φ β t *
      ∫ x : ℝ, funNegPart f x * gaussDensity (minorantMean φ β t) (minorantSigma β t) x := by
    simp only [gaussMinorant_apply]; simp_rw [mul_left_comm (funNegPart f _), integral_const_mul]
  rw [singleUpperBound_apply, h1, h2]

private lemma momentIntegral_eq_pos_sub_neg {φ ν : ℝ → ℝ} (hν : HasMinorantCurvature φ ν)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    momentIntegral f φ = (∫ x : ℝ, funPosPart f x * unnormLogDensity φ x) -
      ∫ x : ℝ, funNegPart f x * unnormLogDensity φ x := by
  have hp := integrable_mul_unnormLogDensity hν (aestronglyMeasurable_funPosPart hf)
    (funPosPart_abs_le hbound)
  have hn := integrable_mul_unnormLogDensity hν (aestronglyMeasurable_funNegPart hf)
    (funNegPart_abs_le hbound)
  rw [momentIntegral_def, ← integral_sub hp hn]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [← sub_mul, funPosPart_sub_funNegPart])
/-- First lower bound `\underline{\mathcal{I}}(t) \le \mathcal{I}` for every `t : ℝ`. -/
theorem singleLowerBound_le_momentIntegral {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) (t : ℝ) :
    singleLowerBound f φ β ν t ≤ momentIntegral f φ := by
  rw [singleLowerBound_apply, momentIntegral_eq_pos_sub_neg hν hf hbound]
  have h1 := integrable_funPosPart_mul_gaussMinorant φ (hβ.2.1 t) hf hbound
  have h2 := integrable_mul_unnormLogDensity hν (aestronglyMeasurable_funPosPart hf)
    (funPosPart_abs_le hbound)
  have h3 := integrable_mul_unnormLogDensity hν (aestronglyMeasurable_funNegPart hf)
    (funNegPart_abs_le hbound)
  have h4 := integrable_funNegPart_mul_gaussMajorant φ (hν.2.1 t) hf hbound
  exact sub_le_sub (integral_mono h1 h2 fun x ↦ mul_le_mul_of_nonneg_left
    (gaussMinorant_le_unnormLogDensity hβ t x) (funPosPart_nonneg f x))
    (integral_mono h3 h4 fun x ↦ mul_le_mul_of_nonneg_left
    (unnormLogDensity_le_gaussMajorant hν t x) (funNegPart_nonneg f x))
/-- First upper bound `\mathcal{I} \le \overline{\mathcal{I}}(t)` for every `t : ℝ`. -/
theorem momentIntegral_le_singleUpperBound {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) (t : ℝ) :
    momentIntegral f φ ≤ singleUpperBound f φ β ν t := by
  rw [singleUpperBound_apply, momentIntegral_eq_pos_sub_neg hν hf hbound]
  have h1 := integrable_mul_unnormLogDensity hν (aestronglyMeasurable_funPosPart hf)
    (funPosPart_abs_le hbound)
  have h2 := integrable_funPosPart_mul_gaussMajorant φ (hν.2.1 t) hf hbound
  have h3 := integrable_funNegPart_mul_gaussMinorant φ (hβ.2.1 t) hf hbound
  have h4 := integrable_mul_unnormLogDensity hν (aestronglyMeasurable_funNegPart hf)
    (funNegPart_abs_le hbound)
  exact sub_le_sub (integral_mono h1 h2 fun x ↦ mul_le_mul_of_nonneg_left
    (unnormLogDensity_le_gaussMajorant hν t x) (funPosPart_nonneg f x))
    (integral_mono h3 h4 fun x ↦ mul_le_mul_of_nonneg_left
    (gaussMinorant_le_unnormLogDensity hβ t x) (funNegPart_nonneg f x))
/-- Boundedness above of the family `t ↦ singleLowerBound f φ β ν t`. -/
theorem bddAbove_range_singleLowerBound {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    BddAbove (Set.range (singleLowerBound f φ β ν)) :=
  ⟨momentIntegral f φ, by
    rintro _ ⟨t, rfl⟩; exact singleLowerBound_le_momentIntegral hβ hν hf hbound t⟩
/-- Boundedness below of the family `t ↦ singleUpperBound f φ β ν t`. -/
theorem bddBelow_range_singleUpperBound {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    BddBelow (Set.range (singleUpperBound f φ β ν)) :=
  ⟨momentIntegral f φ, by
    rintro _ ⟨t, rfl⟩; exact momentIntegral_le_singleUpperBound hβ hν hf hbound t⟩
/-- Supremum/infimum sandwich
`\sup_t \underline{\mathcal{I}}(t) \le \mathcal{I} \le \inf_t \overline{\mathcal{I}}(t)`. -/
theorem sSup_singleLowerBound_le_momentIntegral_le_sInf_singleUpperBound {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    sSup (Set.range (singleLowerBound f φ β ν)) ≤ momentIntegral f φ ∧
      momentIntegral f φ ≤ sInf (Set.range (singleUpperBound f φ β ν)) :=
  ⟨csSup_le (Set.range_nonempty _) (fun _ ⟨t, ht⟩ ↦
      ht ▸ singleLowerBound_le_momentIntegral hβ hν hf hbound t),
    le_csInf (Set.range_nonempty _) (fun _ ⟨t, ht⟩ ↦
      ht ▸ momentIntegral_le_singleUpperBound hβ hν hf hbound t)⟩
/-- Specialization of the supremum/infimum bounds to monomial test functions `monomialFun k`. -/
theorem sSup_singleLowerBound_monomialFun_le_momentIntegral {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν) (k : ℕ) :
    sSup (Set.range (singleLowerBound (monomialFun k) φ β ν)) ≤
        momentIntegral (monomialFun k) φ ∧
      momentIntegral (monomialFun k) φ ≤
        sInf (Set.range (singleUpperBound (monomialFun k) φ β ν)) :=
  sSup_singleLowerBound_le_momentIntegral_le_sInf_singleUpperBound hβ hν
    (continuous_pow k).aestronglyMeasurable (abs_monomialFun_le k)
/-- Specialization of the supremum/infimum bounds to polynomial test functions
`P : Polynomial ℝ`. -/
theorem sSup_singleLowerBound_polynomial_le_momentIntegral {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν) (P : Polynomial ℝ) :
    sSup (Set.range (singleLowerBound (fun x ↦ P.eval x) φ β ν)) ≤
        momentIntegral (fun x ↦ P.eval x) φ ∧
      momentIntegral (fun x ↦ P.eval x) φ ≤
        sInf (Set.range (singleUpperBound (fun x ↦ P.eval x) φ β ν)) := by
  obtain ⟨C, hC⟩ := exists_abs_polynomial_eval_le P
  exact sSup_singleLowerBound_le_momentIntegral_le_sInf_singleUpperBound hβ hν
    P.continuous.aestronglyMeasurable hC

end GaussianBounds

end Papers.arxiv_2512_01761
