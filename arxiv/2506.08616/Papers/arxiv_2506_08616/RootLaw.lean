module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Fageot, Peva Blanchard, Gilles
   Bareilles, Lê-Nguyên Hoang, "Generalizing while preserving monotonicity in comparison-based
   preference learning models", arXiv:2506.08616, https://arxiv.org/abs/2506.08616. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Root Laws and Cumulant-Generating Functions for Generalized Bradley-Terry Models

This module formalizes root laws and the analytical properties of their cumulant-generating
functions under standard Lean axioms for Generalized Bradley-Terry (GBT) preference learning
models.

In a GBT model over an admissible comparison set $R \subseteq \mathbb{R}$, comparisons between two
alternatives $a$ and $b$ with score difference $\theta_{ab} = \theta_a - \theta_b$ follow the
exponentially tilted family $p(r \mid \theta_{ab}) \propto f(r) \exp(r \theta_{ab})$, where the
root law $f$ is a symmetric probability distribution concentrated on $R$ with finite exponential
moments of all real orders. Symmetry of $f$ around zero reflects the equivalence
$(a, b, r) \simeq (b, a, -r)$ at equal scores $\theta_{ab} = 0$ and characterizes invariance of
the per-sample GBT loss $\Phi_f(\theta_{ab}) - r \theta_{ab}$ under sample exchange.

## Main declarations

* `Papers.arxiv_2506_08616.cgfReal`: Cumulant-generating function
  $\theta \mapsto \log \int e^{\theta r} \, d\mu(r)$ of a real measure $\mu$, together with real
  analyticity, $C^\infty$ smoothness, first and second derivative identities via exponentially
  tilted measures, convexity on $\mathbb{R}$, and almost-everywhere range bounds on its derivative.
* `Papers.arxiv_2506_08616.RootLaw`: Structure bundling a symmetric probability measure on $R$
  with finite exponential moments of all real orders, along with `RootLaw.phi`,
  `RootLaw.phiDeriv`, `RootLaw.phiSecondDeriv`, parity identities, smoothness, convexity, and
  supremum bounds `f.phiDeriv θ ≤ m` when $m$ is greatest in $R$.
* `Papers.arxiv_2506_08616.bernoulliRootLaw`, `Papers.arxiv_2506_08616.bernoulliIccRootLaw`:
  Classical Bradley-Terry symmetric Bernoulli root law on $\{-1, 1\}$ (and lifted to $[-1, 1]$),
  with $\Phi_f(\theta) = \log \cosh \theta$ and $\Phi_f'(\theta) = \tanh \theta$.
* `Papers.arxiv_2506_08616.uniformIccRootLaw`: Continuous uniform root law
  $\frac{1}{2}\mathbf{1}_{[-1, 1]}$ on $[-1, 1]$.
* `Papers.arxiv_2506_08616.gaussianRootLaw`: Standard Gaussian root law $\mathcal{N}(0, 1)$ on
  $\mathbb{R}$, with $\Phi_f(\theta) = \theta^2 / 2$, $\Phi_f'(\theta) = \theta$, and
  $\Phi_f''(\theta) = 1$.
* `Papers.arxiv_2506_08616.diracZeroRootLaw`: Degenerate point-mass root law $\delta_0$ on
  $\{0\}$, witnessing sharpness of the nonnegativity bound $0 \le \Phi_f''(\theta)$.

## Source correspondence

* Root law $f$, cumulant-generating function $\Phi_f$, and GBT negative log-likelihood loss:
  `monotonicity.tex`, lines 12–19 and 120–156.
* Exchange invariance of the GBT loss, smoothness of $\Phi_f$, nonnegativity of $\Phi_f''$, and
  derivative upper bound $r - \Phi_f'(\theta^*_{ab}) \ge 0$ at $r = \max R$:
  `heat.tex`, lines 16–20 and 72–118.
* Uniform root law $\frac{1}{2}\mathbf{1}_{[-1, 1]}$ on $[-1, 1]$:
  `experiments.tex`, line 62.
* Standard Gaussian root law on $\mathbb{R}$:
  `app_counterexamples.tex`, line 13.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory ContDiff

namespace Papers.arxiv_2506_08616

/-! ### General cumulant-generating function toolkit on `ℝ` -/

/-- When a measure `μ` on `ℝ` has finite exponential moments of all real orders, the exponential
integrability domain `integrableExpSet id μ` is all of `ℝ`. -/
theorem integrableExpSet_id_eq_univ {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) :
    integrableExpSet id μ = univ := by
  ext θ
  simpa [integrableExpSet] using h_exp θ

private lemma interior_integrableExpSet_id_eq_univ {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) :
    interior (integrableExpSet id μ) = univ := by
  rw [integrableExpSet_id_eq_univ h_exp, interior_univ]

private lemma mem_interior_integrableExpSet_id {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) (θ : ℝ) :
    θ ∈ interior (integrableExpSet id μ) := by
  rw [interior_integrableExpSet_id_eq_univ h_exp]
  exact mem_univ θ

/-- The cumulant-generating function `θ ↦ log (∫ r, exp (θ * r) ∂μ)` of the identity random
variable on `ℝ` under a measure `μ`. -/
noncomputable def cgfReal (μ : Measure ℝ) (θ : ℝ) : ℝ :=
  cgf id μ θ

theorem cgfReal_def (μ : Measure ℝ) (θ : ℝ) :
    cgfReal μ θ = cgf id μ θ := rfl

theorem cgfReal_eq_log_mgf (μ : Measure ℝ) (θ : ℝ) :
    cgfReal μ θ = log (mgf id μ θ) := rfl

@[simp, grind =]
theorem cgfReal_zero (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    cgfReal μ 0 = 0 :=
  cgf_zero

/-- If `μ` has finite exponential moments of all real orders, `cgfReal μ` is real-analytic at
every point of `ℝ`. -/
theorem analyticAt_cgfReal {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) (θ : ℝ) :
    AnalyticAt ℝ (cgfReal μ) θ :=
  analyticAt_cgf (mem_interior_integrableExpSet_id h_exp θ)

/-- If `μ` has finite exponential moments of all real orders, `cgfReal μ` is real-analytic on a
neighborhood of every point in `ℝ`. -/
theorem analyticOnNhd_cgfReal {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) :
    AnalyticOnNhd ℝ (cgfReal μ) univ :=
  fun θ _ ↦ analyticAt_cgfReal h_exp θ

/-- If `μ` has finite exponential moments of all real orders, `cgfReal μ` is smooth (`C^∞`) on
`ℝ`. -/
theorem contDiff_cgfReal {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) :
    ContDiff ℝ ∞ (cgfReal μ) :=
  (analyticOnNhd_cgfReal h_exp).contDiff

/-- First derivative of `cgfReal μ` at `θ` as the expectation of `id` under the exponentially
tilted measure `μ.tilted (θ * id ·)`. -/
theorem deriv_cgfReal {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) (θ : ℝ) :
    deriv (cgfReal μ) θ = (μ.tilted (θ * id ·))[id] :=
  (integral_tilted_mul_self (mem_interior_integrableExpSet_id h_exp θ)).symm

/-- Explicit integral ratio formula `(∫ r, r * exp (θ * r) ∂μ) / mgf id μ θ` for the first
derivative of `cgfReal μ`. -/
theorem deriv_cgfReal_eq_div_mgf {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) (θ : ℝ) :
    deriv (cgfReal μ) θ = (∫ r, r * exp (θ * r) ∂μ) / mgf id μ θ := by
  have h : cgfReal μ = cgf id μ := rfl
  rw [h, deriv_cgf (mem_interior_integrableExpSet_id h_exp θ)]
  rfl

/-- Second derivative of `cgfReal μ` at `θ` as the variance of `id` under the exponentially tilted
measure `μ.tilted (θ * id ·)`. -/
theorem iteratedDeriv_two_cgfReal {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) (θ : ℝ) :
    deriv (deriv (cgfReal μ)) θ = variance id (μ.tilted (θ * id ·)) := by
  have h := (variance_tilted_mul (mem_interior_integrableExpSet_id h_exp θ)).symm
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

/-- The second derivative of `cgfReal μ` is nonnegative everywhere on `ℝ`. -/
theorem deriv_deriv_cgfReal_nonneg {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) (θ : ℝ) :
    0 ≤ deriv (deriv (cgfReal μ)) θ := by
  rw [iteratedDeriv_two_cgfReal h_exp θ]
  exact variance_nonneg _ _

/-- The first derivative of `cgfReal μ` is monotone on `ℝ`. -/
theorem monotone_deriv_cgfReal {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) :
    Monotone (deriv (cgfReal μ)) := by
  have hdiff : Differentiable ℝ (deriv (cgfReal μ)) :=
    ((contDiff_cgfReal h_exp).iterate_deriv 1).differentiable (by simp)
  exact monotone_of_deriv_nonneg hdiff (deriv_deriv_cgfReal_nonneg h_exp)

/-- When `μ` has finite exponential moments of all real orders, `cgfReal μ` is convex on `ℝ`. -/
theorem convexOn_univ_cgfReal {μ : Measure ℝ}
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ) :
    ConvexOn ℝ univ (cgfReal μ) :=
  (monotone_deriv_cgfReal h_exp).convexOn_univ_of_deriv
    ((contDiff_cgfReal h_exp).differentiable (by simp))

/-- If `r ≤ m` `μ`-almost everywhere for a probability measure `μ` with all real exponential
moments, then `deriv (cgfReal μ) θ ≤ m` for every `θ ∈ ℝ`. -/
theorem deriv_cgfReal_le_of_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ)
    {m : ℝ} (hm : ∀ᵐ r ∂μ, r ≤ m) (θ : ℝ) :
    deriv (cgfReal μ) θ ≤ m := by
  rw [deriv_cgfReal h_exp θ]
  have : IsProbabilityMeasure (μ.tilted (fun x ↦ θ * x)) :=
    isProbabilityMeasure_tilted (h_exp θ)
  have hint : Integrable id (μ.tilted (θ * id ·)) :=
    memLp_one_iff_integrable.mp
      (memLp_tilted_mul (mem_interior_integrableExpSet_id h_exp θ) 1)
  have hm_tilted : ∀ᵐ r ∂(μ.tilted (θ * id ·)), id r ≤ m :=
    tilted_absolutelyContinuous μ (θ * id ·) hm
  calc
    (μ.tilted (θ * id ·))[id] ≤ ∫ _, m ∂(μ.tilted (θ * id ·)) :=
      integral_mono_ae hint (integrable_const m) hm_tilted
    _ = m := by simp

/-- If `m ≤ r` `μ`-almost everywhere for a probability measure `μ` with all real exponential
moments, then `m ≤ deriv (cgfReal μ) θ` for every `θ ∈ ℝ`. -/
theorem le_deriv_cgfReal_of_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ)
    {m : ℝ} (hm : ∀ᵐ r ∂μ, m ≤ r) (θ : ℝ) :
    m ≤ deriv (cgfReal μ) θ := by
  rw [deriv_cgfReal h_exp θ]
  have : IsProbabilityMeasure (μ.tilted (fun x ↦ θ * x)) :=
    isProbabilityMeasure_tilted (h_exp θ)
  have hint : Integrable id (μ.tilted (θ * id ·)) :=
    memLp_one_iff_integrable.mp
      (memLp_tilted_mul (mem_interior_integrableExpSet_id h_exp θ) 1)
  have hm_tilted : ∀ᵐ r ∂(μ.tilted (θ * id ·)), m ≤ id r :=
    tilted_absolutelyContinuous μ (θ * id ·) hm
  calc
    m = ∫ _, m ∂(μ.tilted (θ * id ·)) := by simp
    _ ≤ (μ.tilted (θ * id ·))[id] :=
      integral_mono_ae (integrable_const m) hint hm_tilted

/-- If `μ` is concentrated on `R` and `m` is an upper bound of `R`, then
`deriv (cgfReal μ) θ ≤ m` for every `θ ∈ ℝ`. -/
theorem deriv_cgfReal_le_of_mem_upperBounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ)
    {R : Set ℝ} (hR : ∀ᵐ r ∂μ, r ∈ R) {m : ℝ} (hm : m ∈ upperBounds R) (θ : ℝ) :
    deriv (cgfReal μ) θ ≤ m :=
  deriv_cgfReal_le_of_ae_le h_exp (hR.mono fun _ hr ↦ hm hr) θ

/-- If `μ` is concentrated on `R` and `m` is the greatest element of `R`, then
`deriv (cgfReal μ) θ ≤ m` for every `θ ∈ ℝ`. -/
theorem deriv_cgfReal_le_of_isGreatest {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_exp : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) μ)
    {R : Set ℝ} (hR : ∀ᵐ r ∂μ, r ∈ R) {m : ℝ} (hm : IsGreatest R m) (θ : ℝ) :
    deriv (cgfReal μ) θ ≤ m :=
  deriv_cgfReal_le_of_mem_upperBounds h_exp hR hm.2 θ

/-! ### Generalized Bradley-Terry root laws -/

/-- A root law on an admissible comparison set `R ⊆ ℝ` in a Generalized Bradley-Terry model:
a symmetric probability distribution concentrated on `R` with finite exponential moments of all
real orders. Symmetry around zero (`Measure.map Neg.neg measure = measure`) expresses that at
equal scores `θ_a = θ_b`, opposite comparison outcomes `(a, b, r)` and `(b, a, -r)` have identical
distribution, ensuring `Φ_f(-θ) = Φ_f(θ)` and exchange invariance of the GBT loss. -/
structure RootLaw (R : Set ℝ) where
  /-- Underlying probability measure on `ℝ`. -/
  measure : Measure ℝ
  /-- The root law is a probability measure. -/
  isProbability : IsProbabilityMeasure measure
  /-- The root law is concentrated on the admissible comparison set `R`. -/
  ae_mem : ∀ᵐ r ∂measure, r ∈ R
  /-- The root law is symmetric around zero (`r` and `-r` have equal law at equal scores). -/
  map_neg_eq : Measure.map Neg.neg measure = measure
  /-- Finite exponential moments of all real orders. -/
  integrable_exp_mul : ∀ θ : ℝ, Integrable (fun r : ℝ ↦ exp (θ * r)) measure

instance {R : Set ℝ} (f : RootLaw R) : IsProbabilityMeasure f.measure :=
  f.isProbability

@[ext]
theorem RootLaw.ext {R : Set ℝ} {f₁ f₂ : RootLaw R} (h : f₁.measure = f₂.measure) :
    f₁ = f₂ := by
  cases f₁
  cases f₂
  cases h
  rfl

namespace RootLaw

variable {R : Set ℝ} (f : RootLaw R)

/-- Push a root law on `R` forward along a set inclusion `R ⊆ R'`. -/
def mono {R' : Set ℝ} (h : R ⊆ R') (f : RootLaw R) : RootLaw R' where
  measure := f.measure
  isProbability := by exact f.isProbability
  ae_mem := by exact f.ae_mem.mono fun _ hr ↦ h hr
  map_neg_eq := by exact f.map_neg_eq
  integrable_exp_mul := by exact f.integrable_exp_mul

@[simp, grind =]
theorem mono_measure {R' : Set ℝ} (h : R ⊆ R') :
    (f.mono h).measure = f.measure := rfl

/-- Cumulant-generating function `Φ_f(θ) = log ∫ exp(θ r) df(r)` of a root law `f`. -/
noncomputable def phi (θ : ℝ) : ℝ :=
  cgf id f.measure θ

theorem phi_def (θ : ℝ) : f.phi θ = cgf id f.measure θ := rfl

theorem phi_eq_cgfReal (θ : ℝ) : f.phi θ = cgfReal f.measure θ := rfl

theorem phi_eq_log_mgf (θ : ℝ) : f.phi θ = log (mgf id f.measure θ) := rfl

/-- First derivative `Φ'_f` of the cumulant-generating function of `f`. -/
noncomputable def phiDeriv (θ : ℝ) : ℝ :=
  deriv f.phi θ

theorem phiDeriv_def (θ : ℝ) : f.phiDeriv θ = deriv f.phi θ := rfl

/-- Second derivative `Φ''_f` of the cumulant-generating function of `f`. -/
noncomputable def phiSecondDeriv (θ : ℝ) : ℝ :=
  deriv (deriv f.phi) θ

theorem phiSecondDeriv_def (θ : ℝ) : f.phiSecondDeriv θ = deriv (deriv f.phi) θ := rfl

@[simp, grind =]
theorem deriv_phi : deriv f.phi = f.phiDeriv := rfl

@[simp, grind =]
theorem deriv_phiDeriv : deriv f.phiDeriv = f.phiSecondDeriv := rfl

@[simp, grind =]
theorem mono_phi {R' : Set ℝ} (h : R ⊆ R') : (f.mono h).phi = f.phi := rfl

@[simp, grind =]
theorem mono_phiDeriv {R' : Set ℝ} (h : R ⊆ R') : (f.mono h).phiDeriv = f.phiDeriv := rfl

@[simp, grind =]
theorem mono_phiSecondDeriv {R' : Set ℝ} (h : R ⊆ R') :
    (f.mono h).phiSecondDeriv = f.phiSecondDeriv := rfl

@[simp, grind =]
theorem phi_zero : f.phi 0 = 0 :=
  cgf_zero

/-- Even symmetry `Φ_f(-θ) = Φ_f(θ)` of the cumulant-generating function of a root law. -/
@[simp, grind =]
theorem phi_neg (θ : ℝ) : f.phi (-θ) = f.phi θ := by
  rw [phi_def, ← cgf_neg, cgf]
  have hmap : mgf id (f.measure.map Neg.neg) θ = mgf Neg.neg f.measure θ :=
    congr_fun (mgf_id_map measurable_neg.aemeasurable) θ
  have hneg : (-id : ℝ → ℝ) = Neg.neg := rfl
  rw [hneg, ← hmap, f.map_neg_eq]
  rfl

/-- Real analyticity of `Φ_f` on `ℝ`. -/
theorem analyticOnNhd_phi : AnalyticOnNhd ℝ f.phi univ :=
  analyticOnNhd_cgfReal f.integrable_exp_mul

/-- Smoothness (`C^∞`) of `Φ_f` on `ℝ`. -/
@[fun_prop]
theorem contDiff_phi : ContDiff ℝ ∞ f.phi :=
  contDiff_cgfReal f.integrable_exp_mul

/-- Smoothness (`C^∞`) of `Φ'_f` on `ℝ`. -/
@[fun_prop]
theorem contDiff_phiDeriv : ContDiff ℝ ∞ f.phiDeriv :=
  f.contDiff_phi.iterate_deriv 1

/-- Smoothness (`C^∞`) of `Φ''_f` on `ℝ`. -/
@[fun_prop]
theorem contDiff_phiSecondDeriv : ContDiff ℝ ∞ f.phiSecondDeriv :=
  f.contDiff_phi.iterate_deriv 2

@[fun_prop]
theorem differentiable_phi : Differentiable ℝ f.phi :=
  f.contDiff_phi.differentiable (by simp)

@[fun_prop]
theorem differentiable_phiDeriv : Differentiable ℝ f.phiDeriv :=
  f.contDiff_phiDeriv.differentiable (by simp)

@[fun_prop]
theorem differentiable_phiSecondDeriv : Differentiable ℝ f.phiSecondDeriv :=
  f.contDiff_phiSecondDeriv.differentiable (by simp)

@[fun_prop]
theorem continuous_phi : Continuous f.phi :=
  f.contDiff_phi.continuous

@[fun_prop]
theorem continuous_phiDeriv : Continuous f.phiDeriv :=
  f.contDiff_phiDeriv.continuous

@[fun_prop]
theorem continuous_phiSecondDeriv : Continuous f.phiSecondDeriv :=
  f.contDiff_phiSecondDeriv.continuous

/-- `Φ_f` has derivative `Φ'_f(θ)` at every `θ ∈ ℝ`. -/
theorem hasDerivAt_phi (θ : ℝ) : HasDerivAt f.phi (f.phiDeriv θ) θ :=
  (f.differentiable_phi θ).hasDerivAt

/-- `Φ'_f` has derivative `Φ''_f(θ)` at every `θ ∈ ℝ`. -/
theorem hasDerivAt_phiDeriv (θ : ℝ) : HasDerivAt f.phiDeriv (f.phiSecondDeriv θ) θ :=
  (f.differentiable_phiDeriv θ).hasDerivAt

/-- Odd symmetry `Φ'_f(-θ) = -Φ'_f(θ)` of the first derivative of `Φ_f`. -/
@[simp, grind =]
theorem phiDeriv_neg (θ : ℝ) : f.phiDeriv (-θ) = -f.phiDeriv θ := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ f.phi (-t)) (f.phiDeriv (-θ) * (-1)) θ :=
    (f.hasDerivAt_phi (-θ)).comp θ (hasDerivAt_neg θ)
  have heq : (fun t : ℝ ↦ f.phi (-t)) = f.phi := funext f.phi_neg
  rw [heq] at hcomp
  have huniq := hcomp.unique (f.hasDerivAt_phi θ)
  linarith

@[simp, grind =]
theorem phiDeriv_zero : f.phiDeriv 0 = 0 := by
  have h := f.phiDeriv_neg 0
  simp only [neg_zero] at h
  linarith

/-- Even symmetry `Φ''_f(-θ) = Φ''_f(θ)` of the second derivative of `Φ_f`. -/
@[simp, grind =]
theorem phiSecondDeriv_neg (θ : ℝ) : f.phiSecondDeriv (-θ) = f.phiSecondDeriv θ := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ f.phiDeriv (-t)) (f.phiSecondDeriv (-θ) * (-1)) θ :=
    (f.hasDerivAt_phiDeriv (-θ)).comp θ (hasDerivAt_neg θ)
  have heq : (fun t : ℝ ↦ f.phiDeriv (-t)) = fun t : ℝ ↦ -f.phiDeriv t :=
    funext f.phiDeriv_neg
  rw [heq] at hcomp
  have huniq := hcomp.unique (f.hasDerivAt_phiDeriv θ).neg
  linarith

/-- Representation of `Φ'_f(θ)` as the expectation under the tilted measure
`f.measure.tilted (θ * id ·)`. -/
theorem phiDeriv_eq_integral_tilted (θ : ℝ) :
    f.phiDeriv θ = (f.measure.tilted (θ * id ·))[id] :=
  deriv_cgfReal f.integrable_exp_mul θ

/-- Representation of `Φ''_f(θ)` as the variance under the tilted measure
`f.measure.tilted (θ * id ·)`. -/
theorem phiSecondDeriv_eq_variance_tilted (θ : ℝ) :
    f.phiSecondDeriv θ = variance id (f.measure.tilted (θ * id ·)) :=
  iteratedDeriv_two_cgfReal f.integrable_exp_mul θ

/-- Nonnegativity `0 ≤ Φ''_f(θ)` of the second derivative of `Φ_f`. -/
theorem phiSecondDeriv_nonneg (θ : ℝ) : 0 ≤ f.phiSecondDeriv θ :=
  deriv_deriv_cgfReal_nonneg f.integrable_exp_mul θ

/-- Monotonicity of `Φ'_f` on `ℝ`. -/
theorem monotone_phiDeriv : Monotone f.phiDeriv :=
  monotone_deriv_cgfReal f.integrable_exp_mul

/-- Convexity of `Φ_f` on `ℝ`. -/
theorem convexOn_univ_phi : ConvexOn ℝ univ f.phi :=
  convexOn_univ_cgfReal f.integrable_exp_mul

/-- Upper bound `Φ'_f(θ) ≤ m` whenever `m` is an upper bound of `R`. -/
theorem phiDeriv_le_of_mem_upperBounds {m : ℝ} (hm : m ∈ upperBounds R) (θ : ℝ) :
    f.phiDeriv θ ≤ m :=
  deriv_cgfReal_le_of_mem_upperBounds f.integrable_exp_mul f.ae_mem hm θ

/-- Upper bound `Φ'_f(θ) ≤ m` whenever `m` is the greatest element of `R`. -/
theorem phiDeriv_le_of_isGreatest {m : ℝ} (hm : IsGreatest R m) (θ : ℝ) :
    f.phiDeriv θ ≤ m :=
  f.phiDeriv_le_of_mem_upperBounds hm.2 θ

/-- Nonnegativity `0 ≤ m - Φ'_f(θ)` at the maximum `m` of `R`, controlling the sign of the append
perturbation derivative in GBT models. -/
theorem sub_phiDeriv_nonneg_of_isGreatest {m : ℝ} (hm : IsGreatest R m) (θ : ℝ) :
    0 ≤ m - f.phiDeriv θ :=
  sub_nonneg.mpr (f.phiDeriv_le_of_isGreatest hm θ)

/-- Lower bound `m ≤ Φ'_f(θ)` whenever `m` is a lower bound of `R`. -/
theorem le_phiDeriv_of_mem_lowerBounds {m : ℝ} (hm : m ∈ lowerBounds R) (θ : ℝ) :
    m ≤ f.phiDeriv θ :=
  le_deriv_cgfReal_of_ae_le f.integrable_exp_mul (f.ae_mem.mono fun _ hr ↦ hm hr) θ

/-- Lower bound `-m ≤ Φ'_f(θ)` when `m` is greatest in a zero-symmetric comparison set `R`. -/
theorem neg_le_phiDeriv_of_isGreatest {m : ℝ} (hm : IsGreatest R m)
    (hR : ∀ r, r ∈ R ↔ -r ∈ R) (θ : ℝ) :
    -m ≤ f.phiDeriv θ := by
  refine f.le_phiDeriv_of_mem_lowerBounds ?_ θ
  intro r hr
  have hneg : -r ≤ m := hm.2 ((hR r).mp hr)
  linarith

/-- Symmetric magnitude bound `|Φ'_f(θ)| ≤ m` whenever `m` is greatest in `R`. -/
theorem abs_phiDeriv_le_of_isGreatest {m : ℝ} (hm : IsGreatest R m) (θ : ℝ) :
    |f.phiDeriv θ| ≤ m := by
  refine abs_le.mpr ⟨?_, f.phiDeriv_le_of_isGreatest hm θ⟩
  have h := f.phiDeriv_le_of_isGreatest hm (-θ)
  rw [f.phiDeriv_neg] at h
  linarith

/-- Per-sample exchange invariance of the GBT negative log-likelihood term `Φ_f(θ) - r θ` under
simultaneously negating `θ` and `r`. -/
theorem sampleLoss_neg (r θ : ℝ) :
    f.phi (-θ) - (-r) * (-θ) = f.phi θ - r * θ := by
  rw [f.phi_neg, neg_mul_neg]

end RootLaw

/-! ### Exchange invariance characterization and asymmetric counterexample -/

/-- A per-sample loss `Φ(θ) - r θ` is invariant under exchanging `(θ, r)` with `(-θ, -r)` for all
`r, θ ∈ ℝ` if and only if `Φ` is an even function. -/
theorem sampleLoss_exchange_invariant_iff_even (Φ : ℝ → ℝ) :
    (∀ r θ : ℝ, Φ (-θ) - (-r) * (-θ) = Φ θ - r * θ) ↔ ∀ θ : ℝ, Φ (-θ) = Φ θ := by
  constructor
  · intro h θ
    have h0 := h 0 θ
    linarith
  · intro h r θ
    rw [h θ, neg_mul_neg]

/-- An asymmetric probability law with finite exponential moments on `{-1, 1}`, such as the point
mass `Measure.dirac 1`, has cumulant-generating function `cgfReal (Measure.dirac 1) θ = θ` and
violates exchange invariance of `Φ(θ) - r θ`. -/
theorem cgfReal_dirac_one_not_exchange_invariant :
    cgfReal (Measure.dirac (1 : ℝ)) (-1) - (-(0 : ℝ)) * (-1) ≠
      cgfReal (Measure.dirac (1 : ℝ)) 1 - (0 : ℝ) * 1 := by
  norm_num [cgfReal, cgf, mgf_dirac']

/-! ### Concrete root laws -/

/-- Degenerate point-mass root law `δ_0` on `{0}`. -/
noncomputable def diracZeroRootLaw : RootLaw ({0} : Set ℝ) where
  measure := Measure.dirac 0
  isProbability := by infer_instance
  ae_mem := by simp
  map_neg_eq := by simp [Measure.map_dirac' measurable_neg]
  integrable_exp_mul := by
    intro θ
    simp [integrable_dirac]

@[simp, grind =]
theorem diracZeroRootLaw_phi (θ : ℝ) : diracZeroRootLaw.phi θ = 0 := by
  simp [RootLaw.phi, diracZeroRootLaw, cgf, mgf_dirac']

@[simp, grind =]
theorem diracZeroRootLaw_phiDeriv (θ : ℝ) : diracZeroRootLaw.phiDeriv θ = 0 := by
  rw [RootLaw.phiDeriv_def, funext diracZeroRootLaw_phi]
  exact deriv_const θ 0

@[simp, grind =]
theorem diracZeroRootLaw_phiSecondDeriv (θ : ℝ) : diracZeroRootLaw.phiSecondDeriv θ = 0 := by
  rw [RootLaw.phiSecondDeriv_def, RootLaw.deriv_phi, funext diracZeroRootLaw_phiDeriv]
  exact deriv_const θ 0

/-- Symmetric Bernoulli (Rademacher) measure `1/2 δ_{-1} + 1/2 δ_1` underlying the classical
Bradley-Terry model on `{-1, 1}`. -/
noncomputable def bernoulliRootMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

instance : IsProbabilityMeasure bernoulliRootMeasure where
  measure_univ := by
    simp only [bernoulliRootMeasure, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Classical Bradley-Terry root law on `{-1, 1}` with equal mass `1/2` at `-1` and `1`. -/
noncomputable def bernoulliRootLaw : RootLaw ({-1, 1} : Set ℝ) where
  measure := bernoulliRootMeasure
  isProbability := by infer_instance
  ae_mem := by
    simp only [bernoulliRootMeasure, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (by simp) _⟩
  map_neg_eq := by
    rw [bernoulliRootMeasure, Measure.map_add _ _ measurable_neg,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg]
    exact add_comm _ _
  integrable_exp_mul := by
    intro θ
    have h1 : Integrable (fun r : ℝ ↦ exp (θ * r)) (Measure.dirac (-1 : ℝ)) := by
      simp [integrable_dirac]
    have h2 : Integrable (fun r : ℝ ↦ exp (θ * r)) (Measure.dirac (1 : ℝ)) := by
      simp [integrable_dirac]
    exact (h1.smul_measure (by norm_num)).add_measure (h2.smul_measure (by norm_num))

/-- Classical Bradley-Terry symmetric Bernoulli root law viewed as a root law on `[-1, 1]`. -/
noncomputable def bernoulliIccRootLaw : RootLaw (Icc (-1 : ℝ) 1) :=
  bernoulliRootLaw.mono (by
    intro r hr
    simp only [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> norm_num)

theorem mgf_id_bernoulliRootMeasure (θ : ℝ) :
    mgf id bernoulliRootMeasure θ = cosh θ := by
  have h1 : Integrable (fun r : ℝ ↦ exp (θ * id r)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (by simp [integrable_dirac] :
      Integrable (fun r : ℝ ↦ exp (θ * id r)) (Measure.dirac (-1 : ℝ))).smul_measure (by norm_num)
  have h2 : Integrable (fun r : ℝ ↦ exp (θ * id r)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (by simp [integrable_dirac] :
      Integrable (fun r : ℝ ↦ exp (θ * id r)) (Measure.dirac (1 : ℝ))).smul_measure (by norm_num)
  rw [bernoulliRootMeasure, mgf_add_measure h1 h2, mgf_smul_measure, mgf_smul_measure,
    mgf_dirac', mgf_dirac', cosh_eq]
  simp [ENNReal.toReal_inv]
  ring

@[simp, grind =]
theorem bernoulliRootLaw_phi (θ : ℝ) :
    bernoulliRootLaw.phi θ = log (cosh θ) := by
  have hmeas : bernoulliRootLaw.measure = bernoulliRootMeasure := rfl
  rw [RootLaw.phi_eq_log_mgf, hmeas, mgf_id_bernoulliRootMeasure]

@[simp, grind =]
theorem bernoulliRootLaw_phiDeriv (θ : ℝ) :
    bernoulliRootLaw.phiDeriv θ = tanh θ := by
  rw [RootLaw.phiDeriv_def, funext bernoulliRootLaw_phi]
  have hd : HasDerivAt (fun t : ℝ ↦ log (cosh t)) (sinh θ / cosh θ) θ :=
    (hasDerivAt_cosh θ).log (cosh_pos θ).ne'
  rw [hd.deriv, tanh_eq_sinh_div_cosh]

@[simp, grind =]
theorem bernoulliRootLaw_phiSecondDeriv (θ : ℝ) :
    bernoulliRootLaw.phiSecondDeriv θ = (cosh θ)⁻¹ ^ 2 := by
  rw [RootLaw.phiSecondDeriv_def, RootLaw.deriv_phi, funext bernoulliRootLaw_phiDeriv]
  have hd : HasDerivAt tanh ((cosh θ * cosh θ - sinh θ * sinh θ) / cosh θ ^ 2) θ := by
    rw [funext tanh_eq_sinh_div_cosh]
    exact (hasDerivAt_sinh θ).div (hasDerivAt_cosh θ) (cosh_pos θ).ne'
  rw [hd.deriv]
  have hsq : cosh θ * cosh θ - sinh θ * sinh θ = 1 := by
    simpa [sq] using cosh_sq_sub_sinh_sq θ
  rw [hsq, inv_pow, one_div]

/-- Strict positivity `0 < Φ''_f(θ)` for the classical Bradley-Terry Bernoulli root law. -/
theorem bernoulliRootLaw_phiSecondDeriv_pos (θ : ℝ) :
    0 < bernoulliRootLaw.phiSecondDeriv θ := by
  rw [bernoulliRootLaw_phiSecondDeriv]
  positivity

/-- Strict convexity of `Φ_f(θ) = log (cosh θ)` on `ℝ` for the Bernoulli root law. -/
theorem strictConvexOn_univ_bernoulliRootLaw_phi :
    StrictConvexOn ℝ univ bernoulliRootLaw.phi := by
  refine StrictMono.strictConvexOn_univ_of_deriv bernoulliRootLaw.continuous_phi ?_
  exact strictMono_of_deriv_pos (fun θ ↦ by
    rw [RootLaw.deriv_phi, RootLaw.deriv_phiDeriv]
    exact bernoulliRootLaw_phiSecondDeriv_pos θ)

/-- Continuous uniform probability measure `(1/2) 1_{[-1, 1]}` on `[-1, 1]`. -/
noncomputable def uniformIccRootMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure uniformIccRootMeasure where
  measure_univ := by
    simp only [uniformIccRootMeasure, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Icc, smul_eq_mul, one_div]
    have htwo : (1 - (-1 : ℝ)) = 2 := by norm_num
    rw [htwo, ENNReal.ofReal_ofNat]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Continuous uniform root law `(1/2) 1_{[-1, 1]}` on `[-1, 1]`. -/
noncomputable def uniformIccRootLaw : RootLaw (Icc (-1 : ℝ) 1) where
  measure := uniformIccRootMeasure
  isProbability := by infer_instance
  ae_mem := by
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  map_neg_eq := by
    ext s hs
    rw [uniformIccRootMeasure, Measure.map_smul _ measurable_neg.aemeasurable]
    simp only [smul_apply, Measure.map_apply measurable_neg hs,
      Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
    congr 1
    have hpre : Neg.neg ⁻¹' s ∩ Icc (-1 : ℝ) 1 = Neg.neg ⁻¹' (s ∩ Icc (-1 : ℝ) 1) := by
      ext r
      simp only [mem_inter_iff, mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
      Measure.map_neg_eq_self]
  integrable_exp_mul := by
    intro θ
    exact integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
      (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _)

/-- Standard Gaussian root law `N(0, 1)` on `ℝ`. -/
noncomputable def gaussianRootLaw : RootLaw univ where
  measure := gaussianReal 0 1
  isProbability := by infer_instance
  ae_mem := by exact Filter.Eventually.of_forall fun _ ↦ mem_univ _
  map_neg_eq := by simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  integrable_exp_mul := by exact integrable_exp_mul_gaussianReal

@[simp, grind =]
theorem gaussianRootLaw_phi (θ : ℝ) :
    gaussianRootLaw.phi θ = θ ^ 2 / 2 := by
  have hmeas : gaussianRootLaw.measure = gaussianReal 0 1 := rfl
  rw [RootLaw.phi_eq_log_mgf, hmeas, mgf_id_gaussianReal]
  simp [log_exp]

@[simp, grind =]
theorem gaussianRootLaw_phiDeriv (θ : ℝ) :
    gaussianRootLaw.phiDeriv θ = θ := by
  rw [RootLaw.phiDeriv_def, funext gaussianRootLaw_phi]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * θ ^ (2 - 1)) / 2) θ :=
    ((hasDerivAt_pow 2 θ).div_const 2)
  rw [hd.deriv]
  ring

@[simp, grind =]
theorem gaussianRootLaw_phiSecondDeriv (θ : ℝ) :
    gaussianRootLaw.phiSecondDeriv θ = 1 := by
  rw [RootLaw.phiSecondDeriv_def, RootLaw.deriv_phi, funext gaussianRootLaw_phiDeriv]
  exact deriv_id θ

/-- Strict convexity of `Φ_f(θ) = θ^2 / 2` on `ℝ` for the Gaussian root law. -/
theorem strictConvexOn_univ_gaussianRootLaw_phi :
    StrictConvexOn ℝ univ gaussianRootLaw.phi := by
  refine StrictMono.strictConvexOn_univ_of_deriv gaussianRootLaw.continuous_phi ?_
  rw [RootLaw.deriv_phi, funext gaussianRootLaw_phiDeriv]
  exact strictMono_id

end Papers.arxiv_2506_08616
