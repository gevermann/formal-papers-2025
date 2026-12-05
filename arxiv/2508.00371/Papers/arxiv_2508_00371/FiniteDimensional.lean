module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Bauer, Alice Le Brigant, Cy Maor, "A Riemannian viewpoint on the Amari-Cencov
alpha-connections and Proudman-Johnson equations", arXiv:2508.00371 (v1),
https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-Dimensional Parametric Statistical Models (`arXiv:2508.00371v1`, Section 4.3)

Formalization of the general coordinate framework and the location-family example of Section 4.3
(`Finite dimensional statistical models`, lines 1035–1082 of
`alpha_v2.tex`) of Martin Bauer, Alice Le Brigant, and Cy Maor,
*A Riemannian viewpoint on the Amari-Čencov $\alpha$-connections and Proudman-Johnson equations*
(`arXiv:2508.00371v1`), proved under standard Lean axioms:

- **Parametric Fisher–Rao metric and $\alpha$-connections on $\Theta \subseteq \mathbb{R}^d$**:
  coordinate partial derivatives `partialDeriv` and higher-derivative symmetry/Leibniz helpers,
  log-density `logDensity`, Fisher–Rao matrix `paramFisherRao`, first- and second-kind
  $\alpha$-Christoffel symbols `paramAlphaChristoffelFirst` and `paramAlphaChristoffelSecond`,
  coordinate metric compatibility `IsMetricCompatibleCoord`, torsion-freeness
  `IsTorsionFreeCoord`, Levi-Civita property `IsLeviCivitaCoord`, coordinate Riemann curvature
  tensor `coordCurvature`, and the metric-curvature skew-symmetry identity
  `coordCurvature_metricCompatible_skew`.
- **Location families on $\mathbb{R}^d$**: `locationDensity`, Euclidean Fisher–Rao metric
  `paramFisherRao_locationDensity`, constant diagonal $\alpha$-Christoffel symbols
  `paramAlphaChristoffelFirst_locationDensity` and `paramAlphaChristoffelSecond_locationDensity`,
  vanishing curvature `coordCurvature_locationDensity`, explicit global Riemannian metric
  `locationAlphaMetric` with Levi-Civita verification `isLeviCivitaCoord_locationAlphaMetric` for
  all $\alpha \in \mathbb{R}$, and unconditional instantiation on the standard Gumbel density
  `gumbelDensity` (where $r = 1$ and $c_\alpha = \alpha$).

Exponential families and the two-dimensional metricity dichotomy of Section 4.3 (lines 1084–1210)
are formalized in `Papers.arxiv_2508_00371.ExponentialFamily`.

## Main declarations

- `Papers.arxiv_2508_00371.partialDeriv`, `Papers.arxiv_2508_00371.logDensity`,
  `Papers.arxiv_2508_00371.paramFisherRao`,
  `Papers.arxiv_2508_00371.paramAlphaChristoffelFirst`,
  `Papers.arxiv_2508_00371.paramAlphaChristoffelSecond`.
- `Papers.arxiv_2508_00371.IsMetricCompatibleCoord`,
  `Papers.arxiv_2508_00371.IsTorsionFreeCoord`,
  `Papers.arxiv_2508_00371.IsLeviCivitaCoord`,
  `Papers.arxiv_2508_00371.coordCurvature`,
  `Papers.arxiv_2508_00371.coordCurvature_metricCompatible_skew`,
  `Papers.arxiv_2508_00371.IsLeviCivitaCoord.coordCurvature_skew`.
- `Papers.arxiv_2508_00371.locationDensity`,
  `Papers.arxiv_2508_00371.locationFisherScalar`,
  `Papers.arxiv_2508_00371.locationChristoffelConst`,
  `Papers.arxiv_2508_00371.locationAlphaMetric`,
  `Papers.arxiv_2508_00371.paramFisherRao_locationDensity`,
  `Papers.arxiv_2508_00371.integrable_paramAlphaChristoffelFirst_locationDensity`,
  `Papers.arxiv_2508_00371.paramAlphaChristoffelFirst_locationDensity`,
  `Papers.arxiv_2508_00371.paramAlphaChristoffelSecond_locationDensity`,
  `Papers.arxiv_2508_00371.coordCurvature_locationDensity`,
  `Papers.arxiv_2508_00371.isLeviCivitaCoord_locationAlphaMetric`.
- `Papers.arxiv_2508_00371.gumbelDensity`,
  `Papers.arxiv_2508_00371.integral_gumbelDensity`,
  `Papers.arxiv_2508_00371.integrable_fisher_gumbelDensity`,
  `Papers.arxiv_2508_00371.integrable_hess_gumbelDensity`,
  `Papers.arxiv_2508_00371.integrable_christoffel_gumbelDensity`,
  `Papers.arxiv_2508_00371.locationFisherScalar_gumbelDensity`,
  `Papers.arxiv_2508_00371.locationChristoffelConst_gumbelDensity`,
  `Papers.arxiv_2508_00371.isLeviCivitaCoord_locationAlphaMetric_gumbelDensity`.

## Source correspondence

- `alpha_v2.tex` (`arXiv:2508.00371v1`, Section 4.3, lines
  1035–1082):
  - Definition (Fisher–Rao metric and $\alpha$-connections on $\Theta$, lines 1042–1051):
    `logDensity`, `paramFisherRao`, `paramAlphaChristoffelFirst`, `paramAlphaChristoffelSecond`,
    `IsMetricCompatibleCoord`, `IsTorsionFreeCoord`, `IsLeviCivitaCoord`, `coordCurvature`,
    `coordCurvature_metricCompatible_skew`.
  - Example (`\label{ex:finite-dim}`, lines 1055–1082): `locationDensity`,
    `locationFisherScalar`, `locationChristoffelConst`, `paramFisherRao_locationDensity`,
    `paramAlphaChristoffelFirst_locationDensity`, `paramAlphaChristoffelSecond_locationDensity`,
    `coordCurvature_locationDensity`, `locationAlphaMetric`,
    `isLeviCivitaCoord_locationAlphaMetric`, `gumbelDensity`,
    `isLeviCivitaCoord_locationAlphaMetric_gumbelDensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

/-! ### Coordinate Partial Derivatives -/

section CoordinateCalculus

variable {d : ℕ}

/-- The `i`-th coordinate partial derivative of `f : (Fin d → ℝ) → ℝ` at `θ`. -/
def partialDeriv (i : Fin d) (f : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  fderiv ℝ f θ (Pi.single i 1)

/-- Definitional equality for `partialDeriv`. -/
theorem partialDeriv_def (i : Fin d) (f : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    partialDeriv i f θ = fderiv ℝ f θ (Pi.single i 1) := by
  rw [partialDeriv]

@[simp, grind =]
theorem partialDeriv_apply (i : Fin d) (f : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    partialDeriv i f θ = fderiv ℝ f θ (Pi.single i 1) := by
  rw [partialDeriv]

/-- Coordinate partial derivatives agree at `θ` whenever two functions agree near `θ`. -/
theorem partialDeriv_congr_eventuallyEq {f g : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (i : Fin d) (h : f =ᶠ[𝓝 θ] g) : partialDeriv i f θ = partialDeriv i g θ := by
  simp only [partialDeriv_apply, h.fderiv_eq]

/-- Coordinate partial derivative of a constant function vanishes. -/
theorem partialDeriv_const (i : Fin d) (c : ℝ) (θ : Fin d → ℝ) :
    partialDeriv i (fun _ ↦ c) θ = 0 := by
  simp [partialDeriv_apply]

/-- Coordinate partial derivative of the `j`-th coordinate projection. -/
theorem partialDeriv_coord (i j : Fin d) (θ : Fin d → ℝ) :
    partialDeriv i (fun y : Fin d → ℝ ↦ y j) θ = if i = j then 1 else 0 := by
  have hhas : HasFDerivAt (fun y : Fin d → ℝ ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ) j) θ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt
  rw [partialDeriv_apply, hhas.fderiv, ContinuousLinearMap.proj_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Coordinate partial derivative of a sum of differentiable functions. -/
theorem partialDeriv_add {f g : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (i : Fin d) (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    partialDeriv i (fun y ↦ f y + g y) θ = partialDeriv i f θ + partialDeriv i g θ := by
  simp only [partialDeriv_apply, fderiv_fun_add hf hg, add_apply]

/-- Coordinate partial derivative of a difference of differentiable functions. -/
theorem partialDeriv_sub {f g : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (i : Fin d) (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    partialDeriv i (fun y ↦ f y - g y) θ = partialDeriv i f θ - partialDeriv i g θ := by
  simp only [partialDeriv_apply, fderiv_fun_sub hf hg, sub_apply]

/-- Coordinate partial derivative of a negated function. -/
theorem partialDeriv_neg (i : Fin d) (f : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    partialDeriv i (fun y ↦ -f y) θ = -partialDeriv i f θ := by
  simp only [partialDeriv_apply, fderiv_fun_neg, neg_apply]

/-- Coordinate partial derivative commutes with constant scalar multiplication. -/
theorem partialDeriv_const_mul (i : Fin d) (c : ℝ) (f : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    partialDeriv i (fun y ↦ c * f y) θ = c * partialDeriv i f θ := by
  have hfun : (fun y ↦ c * f y) = c • f := funext fun y ↦ (smul_eq_mul c (f y)).symm
  rw [partialDeriv_apply, hfun, congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) θ]
  simp [partialDeriv_apply]

/-- Leibniz product rule for `partialDeriv`. -/
theorem partialDeriv_mul {f g : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (i : Fin d) (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    partialDeriv i (fun y ↦ f y * g y) θ =
      partialDeriv i f θ * g θ + f θ * partialDeriv i g θ := by
  simp only [partialDeriv_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Quotient rule for `partialDeriv`. -/
theorem partialDeriv_div {f g : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (i : Fin d) (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (hg0 : g θ ≠ 0) :
    partialDeriv i (fun y ↦ f y / g y) θ =
      (partialDeriv i f θ * g θ - f θ * partialDeriv i g θ) / (g θ) ^ 2 := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g θ ^ 2)⁻¹) • fderiv ℝ g θ) θ :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt θ hg.hasFDerivAt
  have hdiv : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [hdiv, partialDeriv_mul i hf hinv.differentiableAt,
    partialDeriv_apply (f := fun y ↦ (g y)⁻¹),
    hinv.fderiv, smul_apply, smul_eq_mul, ← partialDeriv_apply]
  field_simp
  ring

/-- Coordinate partial derivative of a finite sum of differentiable functions. -/
theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ}
    {θ : Fin d → ℝ} (i : Fin d) (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) θ) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) θ = ∑ k ∈ s, partialDeriv i (f k) θ := by
  simp only [partialDeriv_apply, fderiv_fun_sum hf, sum_apply]

/-- Chain rule for `Real.exp` composed with a function on `Fin d → ℝ`. -/
theorem partialDeriv_exp {f : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (i : Fin d) (hf : DifferentiableAt ℝ f θ) :
    partialDeriv i (fun y ↦ Real.exp (f y)) θ = Real.exp (f θ) * partialDeriv i f θ := by
  have hhas : HasFDerivAt (fun y ↦ Real.exp (f y)) (Real.exp (f θ) • fderiv ℝ f θ) θ :=
    (Real.hasDerivAt_exp (f θ)).comp_hasFDerivAt θ hf.hasFDerivAt
  rw [partialDeriv_apply, hhas.fderiv, smul_apply, smul_eq_mul, partialDeriv_apply]

/-- Chain rule for `Real.log` composed with a nonvanishing function on `Fin d → ℝ`. -/
theorem partialDeriv_log {f : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (i : Fin d) (hf : DifferentiableAt ℝ f θ) (hf0 : f θ ≠ 0) :
    partialDeriv i (fun y ↦ Real.log (f y)) θ = partialDeriv i f θ / f θ := by
  have hhas : HasFDerivAt (fun y ↦ Real.log (f y)) ((f θ)⁻¹ • fderiv ℝ f θ) θ :=
    (Real.hasDerivAt_log hf0).comp_hasFDerivAt θ hf.hasFDerivAt
  rw [partialDeriv_apply, hhas.fderiv, smul_apply, smul_eq_mul, div_eq_inv_mul,
    partialDeriv_apply]

/-- Taking a coordinate partial derivative lowers `ContDiffOn` regularity by `1` on an open
set. -/
theorem contDiffOn_partialDeriv {m n : ℕ∞ω} {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hf : ContDiffOn ℝ n f Θ) (hΘ : IsOpen Θ) (hmn : m + 1 ≤ n) (i : Fin d) :
    ContDiffOn ℝ m (partialDeriv i f) Θ :=
  (hf.fderiv_of_isOpen hΘ hmn).clm_apply contDiffOn_const

/-- Pointwise differentiability on an open domain from `ContDiffOn` of order `≥ 1`. -/
theorem differentiableAt_of_contDiffOn {n : ℕ∞ω} {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hf : ContDiffOn ℝ n f Θ) (hΘ : IsOpen Θ) (hn : 1 ≤ n) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) :
    DifferentiableAt ℝ f θ :=
  (hf.contDiffAt (hΘ.mem_nhds hθ)).differentiableAt (by
    intro h0; rw [h0] at hn; exact absurd hn (by norm_num))

/-- Symmetry of second coordinate partial derivatives for a `C²` function on an open set. -/
theorem partialDeriv_comm_of_contDiffOn {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hf : ContDiffOn ℝ 2 f Θ) (hΘ : IsOpen Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) θ = partialDeriv j (partialDeriv i f) θ := by
  have hfc : ContDiffAt ℝ 2 f θ := hf.contDiffAt (hΘ.mem_nhds hθ)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) θ :=
    (hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hstep : ∀ a b : Fin d, partialDeriv a (partialDeriv b f) θ =
      fderiv ℝ (fderiv ℝ f) θ (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    have heval := congrArg (fun L ↦ L (Pi.single a (1 : ℝ)))
      (fderiv_clm_apply hf' (differentiableAt_const (c := (Pi.single b (1 : ℝ) : Fin d → ℝ))))
    rw [partialDeriv_apply, show partialDeriv b f = fun y ↦ fderiv ℝ f y (Pi.single b 1) from rfl,
      heval]
    simp
  rw [hstep i j, hstep j i]
  exact (hfc.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- Symmetry of the outer two indices in third coordinate partial derivatives on an open set. -/
theorem partialDeriv_three_comm_fst_snd {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hf : ContDiffOn ℝ 3 f Θ) (hΘ : IsOpen Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k : Fin d) :
    partialDeriv i (partialDeriv j (partialDeriv k f)) θ =
      partialDeriv j (partialDeriv i (partialDeriv k f)) θ :=
  partialDeriv_comm_of_contDiffOn (contDiffOn_partialDeriv hf hΘ (by norm_num) k) hΘ hθ i j

/-- Symmetry of the inner two indices in third coordinate partial derivatives on an open set. -/
theorem partialDeriv_three_comm_snd_thd {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hf : ContDiffOn ℝ 3 f Θ) (hΘ : IsOpen Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k : Fin d) :
    partialDeriv i (partialDeriv j (partialDeriv k f)) θ =
      partialDeriv i (partialDeriv k (partialDeriv j f)) θ := by
  refine partialDeriv_congr_eventuallyEq i ?_
  filter_upwards [hΘ.mem_nhds hθ] with θ' hθ'
  exact partialDeriv_comm_of_contDiffOn (hf.of_le (by norm_num)) hΘ hθ' j k

/-- Symmetry of the outer two indices in fourth coordinate partial derivatives on an open set. -/
theorem partialDeriv_four_comm_fst_snd {f : (Fin d → ℝ) → ℝ} {Θ : Set (Fin d → ℝ)}
    (hf : ContDiffOn ℝ 4 f Θ) (hΘ : IsOpen Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k l : Fin d) :
    partialDeriv i (partialDeriv j (partialDeriv k (partialDeriv l f))) θ =
      partialDeriv j (partialDeriv i (partialDeriv k (partialDeriv l f))) θ := by
  have hk : ContDiffOn ℝ 2 (partialDeriv k (partialDeriv l f)) Θ :=
    contDiffOn_partialDeriv (m := 2)
      (contDiffOn_partialDeriv (m := 3) hf hΘ (by norm_num) l) hΘ (by norm_num) k
  exact partialDeriv_comm_of_contDiffOn hk hΘ hθ i j

end CoordinateCalculus

/-! ### Parametric Fisher–Rao Metric and $\alpha$-Connections -/

section ParametricDefinitions

variable {n d : ℕ}

/-- Log-density `\ell(x, \theta) = \log p(x, \theta)` of a parametric family `p`. -/
def logDensity (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) : ℝ :=
  Real.log (p x θ)

/-- Definitional equality for `logDensity`. -/
theorem logDensity_def (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) :
    logDensity p x θ = Real.log (p x θ) := by
  rw [logDensity]

@[simp, grind =]
theorem logDensity_apply (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ) (x : Fin n → ℝ) (θ : Fin d → ℝ) :
    logDensity p x θ = Real.log (p x θ) := by
  rw [logDensity]

/-- Fisher–Rao metric matrix
`G_{ij}(\theta) = E_\theta[\partial_i \ell(X,\theta) \partial_j \ell(X,\theta)]`
on the parameter space `Fin d → ℝ`. -/
def paramFisherRao (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ x : Fin n → ℝ,
      partialDeriv i (logDensity p x) θ * partialDeriv j (logDensity p x) θ * p x θ

/-- Definitional equality for `paramFisherRao`. -/
theorem paramFisherRao_def (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    paramFisherRao p θ =
      Matrix.of fun i j ↦
        ∫ x : Fin n → ℝ,
          partialDeriv i (logDensity p x) θ * partialDeriv j (logDensity p x) θ * p x θ := by
  rw [paramFisherRao]

@[simp, grind =]
theorem paramFisherRao_apply (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ)
    (i j : Fin d) :
    paramFisherRao p θ i j =
      ∫ x : Fin n → ℝ,
        partialDeriv i (logDensity p x) θ * partialDeriv j (logDensity p x) θ * p x θ := by
  rw [paramFisherRao_def, Matrix.of_apply]

/-- Symmetry of the parametric Fisher–Rao matrix. -/
theorem paramFisherRao_isSymm (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    (paramFisherRao p θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, paramFisherRao_apply]
  congr 1 with x
  ring

/-- Christoffel symbols of the first kind `\Gamma^{(\alpha)}_{ij,k}(\theta)` of the parametric
`\alpha`-connection on `Fin d → ℝ`. -/
def paramAlphaChristoffelFirst (α : ℝ) (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (i j k : Fin d) : ℝ :=
  ∫ x : Fin n → ℝ,
    (partialDeriv i (partialDeriv j (logDensity p x)) θ +
      ((1 - α) / 2) * partialDeriv i (logDensity p x) θ *
        partialDeriv j (logDensity p x) θ) *
      partialDeriv k (logDensity p x) θ * p x θ

/-- Definitional equality for `paramAlphaChristoffelFirst`. -/
theorem paramAlphaChristoffelFirst_def (α : ℝ) (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (i j k : Fin d) :
    paramAlphaChristoffelFirst α p θ i j k =
      ∫ x : Fin n → ℝ,
        (partialDeriv i (partialDeriv j (logDensity p x)) θ +
          ((1 - α) / 2) * partialDeriv i (logDensity p x) θ *
            partialDeriv j (logDensity p x) θ) *
          partialDeriv k (logDensity p x) θ * p x θ := by
  rw [paramAlphaChristoffelFirst]

@[simp, grind =]
theorem paramAlphaChristoffelFirst_apply (α : ℝ) (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (i j k : Fin d) :
    paramAlphaChristoffelFirst α p θ i j k =
      ∫ x : Fin n → ℝ,
        (partialDeriv i (partialDeriv j (logDensity p x)) θ +
          ((1 - α) / 2) * partialDeriv i (logDensity p x) θ *
            partialDeriv j (logDensity p x) θ) *
          partialDeriv k (logDensity p x) θ * p x θ := by
  rw [paramAlphaChristoffelFirst]

/-- Christoffel symbols of the second kind `\Gamma^{(\alpha)}{}^k_{ij}(\theta)` obtained by
raising the third index with `(paramFisherRao p θ)⁻¹`. -/
def paramAlphaChristoffelSecond (α : ℝ) (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (i j k : Fin d) : ℝ :=
  ∑ m : Fin d, paramAlphaChristoffelFirst α p θ i j m * (paramFisherRao p θ)⁻¹ m k

/-- Definitional equality for `paramAlphaChristoffelSecond`. -/
theorem paramAlphaChristoffelSecond_def (α : ℝ) (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (i j k : Fin d) :
    paramAlphaChristoffelSecond α p θ i j k =
      ∑ m : Fin d, paramAlphaChristoffelFirst α p θ i j m * (paramFisherRao p θ)⁻¹ m k := by
  rw [paramAlphaChristoffelSecond]

@[simp, grind =]
theorem paramAlphaChristoffelSecond_apply (α : ℝ) (p : (Fin n → ℝ) → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (i j k : Fin d) :
    paramAlphaChristoffelSecond α p θ i j k =
      ∑ m : Fin d, paramAlphaChristoffelFirst α p θ i j m * (paramFisherRao p θ)⁻¹ m k := by
  rw [paramAlphaChristoffelSecond]

end ParametricDefinitions

/-! ### Coordinate Metric Compatibility, Torsion, Levi-Civita Property, and Curvature -/

section CoordinateGeometry

variable {d : ℕ}

/-- Coordinate metric compatibility of an affine connection `\Gamma` with a matrix-valued tensor
`g` on `Θ`: `\partial_i g_{jk} = \sum_m \Gamma_{ij}^m g_{mk} + \sum_m \Gamma_{ik}^m g_{jm}`. -/
def IsMetricCompatibleCoord (Θ : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ i j k : Fin d,
    partialDeriv i (fun θ' ↦ g θ' j k) θ =
      ∑ m : Fin d, Γ θ i j m * g θ m k + ∑ m : Fin d, Γ θ i k m * g θ j m

/-- Definitional equality for `IsMetricCompatibleCoord`. -/
theorem isMetricCompatibleCoord_def (Θ : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) :
    IsMetricCompatibleCoord Θ g Γ =
      (∀ θ ∈ Θ, ∀ i j k : Fin d,
        partialDeriv i (fun θ' ↦ g θ' j k) θ =
          ∑ m : Fin d, Γ θ i j m * g θ m k + ∑ m : Fin d, Γ θ i k m * g θ j m) := by
  rw [IsMetricCompatibleCoord]

@[simp, grind =]
theorem isMetricCompatibleCoord_iff (Θ : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) :
    IsMetricCompatibleCoord Θ g Γ ↔
      ∀ θ ∈ Θ, ∀ i j k : Fin d,
        partialDeriv i (fun θ' ↦ g θ' j k) θ =
          ∑ m : Fin d, Γ θ i j m * g θ m k + ∑ m : Fin d, Γ θ i k m * g θ j m := by
  rw [IsMetricCompatibleCoord]

/-- Coordinate torsion-freeness of an affine connection `\Gamma` on `Θ`:
`\Gamma_{ij}^k = \Gamma_{ji}^k`. -/
def IsTorsionFreeCoord (Θ : Set (Fin d → ℝ))
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ i j k : Fin d, Γ θ i j k = Γ θ j i k

/-- Definitional equality for `IsTorsionFreeCoord`. -/
theorem isTorsionFreeCoord_def (Θ : Set (Fin d → ℝ))
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) :
    IsTorsionFreeCoord Θ Γ = (∀ θ ∈ Θ, ∀ i j k : Fin d, Γ θ i j k = Γ θ j i k) := by
  rw [IsTorsionFreeCoord]

@[simp, grind =]
theorem isTorsionFreeCoord_iff (Θ : Set (Fin d → ℝ))
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) :
    IsTorsionFreeCoord Θ Γ ↔ ∀ θ ∈ Θ, ∀ i j k : Fin d, Γ θ i j k = Γ θ j i k := by
  rw [IsTorsionFreeCoord]

/-- Coordinate Levi-Civita property: `g` is a `C²` symmetric positive-definite Riemannian metric
on `Θ` and `\Gamma` is metric-compatible with `g` and torsion-free on `Θ`. -/
def IsLeviCivitaCoord (Θ : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) : Prop :=
  (∀ i j, ContDiffOn ℝ 2 (fun θ ↦ g θ i j) Θ) ∧
    (∀ θ ∈ Θ, (g θ).PosDef) ∧
    IsMetricCompatibleCoord Θ g Γ ∧
    IsTorsionFreeCoord Θ Γ

/-- Definitional equality for `IsLeviCivitaCoord`. -/
theorem isLeviCivitaCoord_def (Θ : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) :
    IsLeviCivitaCoord Θ g Γ =
      ((∀ i j, ContDiffOn ℝ 2 (fun θ ↦ g θ i j) Θ) ∧
        (∀ θ ∈ Θ, (g θ).PosDef) ∧
        IsMetricCompatibleCoord Θ g Γ ∧
        IsTorsionFreeCoord Θ Γ) := by
  rw [IsLeviCivitaCoord]

@[simp, grind =]
theorem isLeviCivitaCoord_iff (Θ : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) :
    IsLeviCivitaCoord Θ g Γ ↔
      (∀ i j, ContDiffOn ℝ 2 (fun θ ↦ g θ i j) Θ) ∧
        (∀ θ ∈ Θ, (g θ).PosDef) ∧
        IsMetricCompatibleCoord Θ g Γ ∧
        IsTorsionFreeCoord Θ Γ := by
  rw [IsLeviCivitaCoord]

/-- Coordinate Riemann curvature tensor `R_{ijk}^l(\theta)` of an affine connection `\Gamma`. -/
def coordCurvature (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (θ : Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  partialDeriv i (fun θ' ↦ Γ θ' j k l) θ - partialDeriv j (fun θ' ↦ Γ θ' i k l) θ +
    ∑ m : Fin d, (Γ θ i m l * Γ θ j k m - Γ θ j m l * Γ θ i k m)

/-- Definitional equality for `coordCurvature`. -/
theorem coordCurvature_def (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (θ : Fin d → ℝ) (i j k l : Fin d) :
    coordCurvature Γ θ i j k l =
      partialDeriv i (fun θ' ↦ Γ θ' j k l) θ - partialDeriv j (fun θ' ↦ Γ θ' i k l) θ +
        ∑ m : Fin d, (Γ θ i m l * Γ θ j k m - Γ θ j m l * Γ θ i k m) := by
  rw [coordCurvature]

@[simp, grind =]
theorem coordCurvature_apply (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (θ : Fin d → ℝ) (i j k l : Fin d) :
    coordCurvature Γ θ i j k l =
      partialDeriv i (fun θ' ↦ Γ θ' j k l) θ - partialDeriv j (fun θ' ↦ Γ θ' i k l) θ +
        ∑ m : Fin d, (Γ θ i m l * Γ θ j k m - Γ θ j m l * Γ θ i k m) := by
  rw [coordCurvature]

private lemma partialDeriv_partialDeriv_metricCompatible {Θ : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    (hΘ : IsOpen Θ)
    (hg_smooth : ∀ a b, ContDiffOn ℝ 2 (fun θ ↦ g θ a b) Θ)
    (hΓ_smooth : ∀ a b c, ContDiffOn ℝ 1 (fun θ ↦ Γ θ a b c) Θ)
    (hcompat : IsMetricCompatibleCoord Θ g Γ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k l : Fin d) :
    partialDeriv i (partialDeriv j (fun θ' ↦ g θ' k l)) θ =
      ∑ m : Fin d,
        (partialDeriv i (fun θ' ↦ Γ θ' j k m) θ * g θ m l +
          Γ θ j k m * partialDeriv i (fun θ' ↦ g θ' m l) θ) +
      ∑ m : Fin d,
        (partialDeriv i (fun θ' ↦ Γ θ' j l m) θ * g θ k m +
          Γ θ j l m * partialDeriv i (fun θ' ↦ g θ' k m) θ) := by
  have heq : partialDeriv j (fun θ' ↦ g θ' k l) =ᶠ[𝓝 θ]
      fun θ' ↦ ∑ m : Fin d, Γ θ' j k m * g θ' m l +
        ∑ m : Fin d, Γ θ' j l m * g θ' k m := by
    filter_upwards [hΘ.mem_nhds hθ] with θ' hθ'
    exact hcompat θ' hθ' j k l
  rw [partialDeriv_congr_eventuallyEq i heq]
  have hdΓ : ∀ a b c, DifferentiableAt ℝ (fun θ' ↦ Γ θ' a b c) θ := fun a b c ↦
    differentiableAt_of_contDiffOn (hΓ_smooth a b c) hΘ le_rfl hθ
  have hdg : ∀ a b, DifferentiableAt ℝ (fun θ' ↦ g θ' a b) θ := fun a b ↦
    differentiableAt_of_contDiffOn (hg_smooth a b) hΘ (by norm_num) hθ
  have hdiff1 : DifferentiableAt ℝ (fun θ' ↦ ∑ m : Fin d, Γ θ' j k m * g θ' m l) θ :=
    DifferentiableAt.fun_sum fun m _ ↦ (hdΓ j k m).mul (hdg m l)
  have hdiff2 : DifferentiableAt ℝ (fun θ' ↦ ∑ m : Fin d, Γ θ' j l m * g θ' k m) θ :=
    DifferentiableAt.fun_sum fun m _ ↦ (hdΓ j l m).mul (hdg k m)
  have hsum1 := partialDeriv_finset_sum (f := fun m θ' ↦ Γ θ' j k m * g θ' m l)
    Finset.univ i fun m _ ↦ (hdΓ j k m).mul (hdg m l)
  have hsum2 := partialDeriv_finset_sum (f := fun m θ' ↦ Γ θ' j l m * g θ' k m)
    Finset.univ i fun m _ ↦ (hdΓ j l m).mul (hdg k m)
  rw [partialDeriv_add i hdiff1 hdiff2, hsum1, hsum2]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ partialDeriv_mul i (hdΓ j k m) (hdg m l)
  · refine Finset.sum_congr rfl fun m _ ↦ partialDeriv_mul i (hdΓ j l m) (hdg k m)

/-- **Metric-curvature skew-symmetry identity**: if `Γ` is `C¹` on open `Θ` and compatible with a
`C²` symmetric matrix field `g`, then `g(R(∂_i, ∂_j)∂_k, ∂_l) + g(R(∂_i, ∂_j)∂_l, ∂_k) = 0`. -/
theorem coordCurvature_metricCompatible_skew {Θ : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    (hΘ : IsOpen Θ)
    (hg_smooth : ∀ a b, ContDiffOn ℝ 2 (fun θ ↦ g θ a b) Θ)
    (hg_symm : ∀ θ ∈ Θ, (g θ).IsSymm)
    (hΓ_smooth : ∀ a b c, ContDiffOn ℝ 1 (fun θ ↦ Γ θ a b c) Θ)
    (hcompat : IsMetricCompatibleCoord Θ g Γ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k l : Fin d) :
    ∑ m : Fin d, coordCurvature Γ θ i j k m * g θ m l +
      ∑ m : Fin d, coordCurvature Γ θ i j l m * g θ m k = 0 := by
  have hcomm : partialDeriv i (partialDeriv j (fun θ' ↦ g θ' k l)) θ -
      partialDeriv j (partialDeriv i (fun θ' ↦ g θ' k l)) θ = 0 := by
    rw [partialDeriv_comm_of_contDiffOn (hg_smooth k l) hΘ hθ i j, sub_self]
  have h1 := partialDeriv_partialDeriv_metricCompatible hΘ hg_smooth hΓ_smooth hcompat hθ i j k l
  have h2 := partialDeriv_partialDeriv_metricCompatible hΘ hg_smooth hΓ_smooth hcompat hθ j i k l
  have hsym : ∀ a b, g θ a b = g θ b a := fun a b ↦ congrFun (congrFun (hg_symm θ hθ) b) a
  have hc1 : ∀ a b c d1,
      ∑ m : Fin d, Γ θ b c m * partialDeriv a (fun θ' ↦ g θ' m d1) θ =
        ∑ m : Fin d, ∑ r : Fin d, Γ θ b c m * Γ θ a m r * g θ r d1 +
          ∑ m : Fin d, ∑ r : Fin d, Γ θ b c m * Γ θ a d1 r * g θ m r := fun a b c d1 ↦ by
    simp_rw [hcompat θ hθ a _ d1, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hc2 : ∀ a b c d1,
      ∑ m : Fin d, Γ θ b d1 m * partialDeriv a (fun θ' ↦ g θ' c m) θ =
        ∑ m : Fin d, ∑ r : Fin d, Γ θ b d1 m * Γ θ a c r * g θ r m +
          ∑ m : Fin d, ∑ r : Fin d, Γ θ b d1 m * Γ θ a m r * g θ c r := fun a b c d1 ↦ by
    simp_rw [hcompat θ hθ a c _, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hcross1 :
      ∑ m : Fin d, ∑ r : Fin d, Γ θ j k m * Γ θ i l r * g θ m r =
        ∑ m : Fin d, ∑ r : Fin d, Γ θ i l m * Γ θ j k r * g θ r m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hsym m r]; ring
  have hcross2 :
      ∑ m : Fin d, ∑ r : Fin d, Γ θ i k m * Γ θ j l r * g θ m r =
        ∑ m : Fin d, ∑ r : Fin d, Γ θ j l m * Γ θ i k r * g θ r m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hsym m r]; ring
  have hreidx : ∀ a b c d1,
      ∑ m : Fin d, ∑ r : Fin d, Γ θ b c m * Γ θ a m r * g θ r d1 =
        ∑ m : Fin d, (∑ r : Fin d, Γ θ a r m * Γ θ b c r) * g θ m d1 := fun a b c d1 ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hreidx2 : ∀ a b c d1,
      ∑ m : Fin d, ∑ r : Fin d, Γ θ b d1 m * Γ θ a m r * g θ c r =
        ∑ m : Fin d, (∑ r : Fin d, Γ θ a r m * Γ θ b d1 r) * g θ m c := fun a b c d1 ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hsym c r]; ring
  have hcurv_exp : ∀ c d1 : Fin d,
      ∑ m : Fin d, coordCurvature Γ θ i j c m * g θ m d1 =
        ∑ m : Fin d, partialDeriv i (fun θ' ↦ Γ θ' j c m) θ * g θ m d1 -
        ∑ m : Fin d, partialDeriv j (fun θ' ↦ Γ θ' i c m) θ * g θ m d1 +
        ∑ m : Fin d, (∑ r : Fin d, Γ θ i r m * Γ θ j c r) * g θ m d1 -
        ∑ m : Fin d, (∑ r : Fin d, Γ θ j r m * Γ θ i c r) * g θ m d1 := fun c d1 ↦ by
    simp only [coordCurvature_apply, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul]
    ring_nf
  have hsymk : ∀ m : Fin d, g θ k m = g θ m k := fun m ↦ hsym k m
  rw [h1, h2] at hcomm
  simp_rw [Finset.sum_add_distrib, hc1, hc2, hreidx, hreidx2] at hcomm
  rw [hcross1, hcross2] at hcomm
  simp_rw [hsymk] at hcomm
  rw [hcurv_exp k l, hcurv_exp l k]
  linarith [hcomm]

/-- Curvature skew-symmetry for a Levi-Civita connection `Γ` of `g` on open `Θ` when `Γ` is
`C¹`. -/
theorem IsLeviCivitaCoord.coordCurvature_skew {Θ : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    (hΘ : IsOpen Θ) (hlc : IsLeviCivitaCoord Θ g Γ)
    (hΓ_smooth : ∀ a b c, ContDiffOn ℝ 1 (fun θ ↦ Γ θ a b c) Θ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i j k l : Fin d) :
    ∑ m : Fin d, coordCurvature Γ θ i j k m * g θ m l +
      ∑ m : Fin d, coordCurvature Γ θ i j l m * g θ m k = 0 :=
  coordCurvature_metricCompatible_skew hΘ hlc.1
    (fun θ' hθ' ↦ (hlc.2.1 θ' hθ').isHermitian) hΓ_smooth hlc.2.2.1 hθ i j k l

end CoordinateGeometry

/-! ### Location Families on $\mathbb{R}^d$ and Flat $\alpha$-Connections -/

section LocationFamily

variable {d : ℕ}

/-- Density `p(x, \theta) = \prod_{i=1}^d q(x_i - \theta_i)` of the `d`-dimensional i.i.d.
location model generated by a one-dimensional density `q : ℝ → ℝ`. -/
def locationDensity (q : ℝ → ℝ) (x θ : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, q (x i - θ i)

/-- Definitional equality for `locationDensity`. -/
theorem locationDensity_def (q : ℝ → ℝ) (x θ : Fin d → ℝ) :
    locationDensity q x θ = ∏ i : Fin d, q (x i - θ i) := by
  rw [locationDensity]

@[simp, grind =]
theorem locationDensity_apply (q : ℝ → ℝ) (x θ : Fin d → ℝ) :
    locationDensity q x θ = ∏ i : Fin d, q (x i - θ i) := by
  rw [locationDensity]

/-- One-dimensional Fisher information scalar `r = \int ((\log q)'(y))^2 q(y)\,dy` of a base
density `q`. -/
def locationFisherScalar (q : ℝ → ℝ) : ℝ :=
  ∫ y : ℝ, (deriv (Real.log ∘ q) y) ^ 2 * q y

/-- Definitional equality for `locationFisherScalar`. -/
theorem locationFisherScalar_def (q : ℝ → ℝ) :
    locationFisherScalar q = ∫ y : ℝ, (deriv (Real.log ∘ q) y) ^ 2 * q y := by
  rw [locationFisherScalar]

/-- Constant diagonal first-kind `\alpha`-Christoffel scalar
`- \int ((\log q)''(y) + \frac{1-\alpha}{2} ((\log q)'(y))^2) (\log q)'(y) q(y)\,dy`
of the location model. -/
def locationChristoffelConst (α : ℝ) (q : ℝ → ℝ) : ℝ :=
  -∫ y : ℝ,
    (deriv (deriv (Real.log ∘ q)) y + ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) *
      deriv (Real.log ∘ q) y * q y

/-- Definitional equality for `locationChristoffelConst`. -/
theorem locationChristoffelConst_def (α : ℝ) (q : ℝ → ℝ) :
    locationChristoffelConst α q =
      -∫ y : ℝ,
        (deriv (deriv (Real.log ∘ q)) y + ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) *
          deriv (Real.log ∘ q) y * q y := by
  rw [locationChristoffelConst]

/-- Global diagonal Riemannian metric on `Fin d → ℝ` whose Levi-Civita connection coincides with
the parametric `\alpha`-connection of `locationDensity q`. -/
def locationAlphaMetric (α : ℝ) (q : ℝ → ℝ) (θ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦
    locationFisherScalar q *
      Real.exp (2 * (locationChristoffelConst α q / locationFisherScalar q) * θ i)

/-- Definitional equality for `locationAlphaMetric`. -/
theorem locationAlphaMetric_def (α : ℝ) (q : ℝ → ℝ) (θ : Fin d → ℝ) :
    locationAlphaMetric α q θ =
      Matrix.diagonal fun i ↦
        locationFisherScalar q *
          Real.exp (2 * (locationChristoffelConst α q / locationFisherScalar q) * θ i) := by
  rw [locationAlphaMetric]

@[simp, grind =]
theorem locationAlphaMetric_apply (α : ℝ) (q : ℝ → ℝ) (θ : Fin d → ℝ) (i j : Fin d) :
    locationAlphaMetric α q θ i j =
      if i = j then
        locationFisherScalar q *
          Real.exp (2 * (locationChristoffelConst α q / locationFisherScalar q) * θ i)
      else 0 := by
  rw [locationAlphaMetric_def, Matrix.diagonal_apply]

/-- Strict positivity of `locationDensity q` when `q` is strictly positive everywhere. -/
theorem locationDensity_pos {q : ℝ → ℝ} (hq_pos : ∀ y, 0 < q y) (x θ : Fin d → ℝ) :
    0 < locationDensity q x θ := by
  rw [locationDensity_apply]
  exact Finset.prod_pos fun i _ ↦ hq_pos (x i - θ i)

/-- Normalization `\int p(x, \theta)\,dx = 1` of the `d`-dimensional location density. -/
theorem integral_locationDensity {q : ℝ → ℝ} (hq_one : ∫ y : ℝ, q y = 1) (θ : Fin d → ℝ) :
    ∫ x : Fin d → ℝ, locationDensity q x θ = 1 := by
  simp_rw [locationDensity_apply]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (fun i y ↦ q (y - θ i))]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [MeasureTheory.integral_sub_right_eq_self q (θ i), hq_one]

private lemma partialDeriv_comp_sub_coord {g : ℝ → ℝ} (x θ : Fin d → ℝ) (i m : Fin d)
    (hg : DifferentiableAt ℝ g (x m - θ m)) :
    partialDeriv i (fun θ' : Fin d → ℝ ↦ g (x m - θ' m)) θ =
      if i = m then -deriv g (x m - θ m) else 0 := by
  let zL : (Fin d → ℝ) →L[ℝ] ℝ := 0
  have hcoord : HasFDerivAt (fun θ' : Fin d → ℝ ↦ x m - θ' m)
      (zL - ContinuousLinearMap.proj (R := ℝ) m) θ :=
    HasFDerivAt.fun_sub (hasFDerivAt_const (x m) θ)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).hasFDerivAt)
  have hcomp : HasFDerivAt (fun θ' : Fin d → ℝ ↦ g (x m - θ' m))
      (deriv g (x m - θ m) • (zL - ContinuousLinearMap.proj (R := ℝ) m)) θ :=
    hg.hasDerivAt.comp_hasFDerivAt θ hcoord
  rw [partialDeriv_apply, hcomp.fderiv, smul_apply, sub_apply]
  simp only [zL, zero_apply, zero_sub, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  by_cases him : i = m
  · subst him; simp
  · simp [him]

private lemma contDiff_log_comp_of_pos {n : ℕ∞ω} {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ n q) (hq_pos : ∀ y, 0 < q y) :
    ContDiff ℝ n (Real.log ∘ q) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact (Real.contDiffAt_log.mpr (hq_pos y).ne').comp y hq_smooth.contDiffAt

private lemma partialDeriv_logDensity_locationDensity {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y)
    (x θ : Fin d → ℝ) (i : Fin d) :
    partialDeriv i (logDensity (locationDensity q) x) θ =
      -deriv (Real.log ∘ q) (x i - θ i) := by
  have hlog_eq : logDensity (locationDensity q) x =
      fun θ' : Fin d → ℝ ↦ ∑ m : Fin d, (Real.log ∘ q) (x m - θ' m) := by
    ext θ'
    rw [logDensity_apply, locationDensity_apply,
      Real.log_prod fun m _ ↦ (hq_pos (x m - θ' m)).ne']
    rfl
  have hlog_c3 : ContDiff ℝ 3 (Real.log ∘ q) := contDiff_log_comp_of_pos hq_smooth hq_pos
  have hdiff : ∀ m ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun θ' : Fin d → ℝ ↦ (Real.log ∘ q) (x m - θ' m)) θ := fun m _ ↦
    DifferentiableAt.comp (g := Real.log ∘ q) (f := fun θ' : Fin d → ℝ ↦ x m - θ' m) θ
      ((hlog_c3.differentiable (by norm_num)) (x m - θ m))
      (DifferentiableAt.fun_sub (differentiableAt_const (x m))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).differentiableAt))
  rw [hlog_eq, partialDeriv_finset_sum Finset.univ i hdiff]
  simp_rw [fun m ↦ partialDeriv_comp_sub_coord x θ i m
    ((hlog_c3.differentiable (by norm_num)) (x m - θ m))]
  simp

private lemma partialDeriv_partialDeriv_logDensity_locationDensity {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y)
    (x θ : Fin d → ℝ) (i j : Fin d) :
    partialDeriv i (partialDeriv j (logDensity (locationDensity q) x)) θ =
      if i = j then deriv (deriv (Real.log ∘ q)) (x i - θ i) else 0 := by
  have h1 : partialDeriv j (logDensity (locationDensity q) x) =
      fun θ' : Fin d → ℝ ↦ -deriv (Real.log ∘ q) (x j - θ' j) :=
    funext fun θ' ↦ partialDeriv_logDensity_locationDensity hq_smooth hq_pos x θ' j
  have hlog_c2 : ContDiff ℝ ((1 : ℕ) + 1) (Real.log ∘ q) :=
    (contDiff_log_comp_of_pos hq_smooth hq_pos).of_le (by norm_num)
  have hd_s : Differentiable ℝ (deriv (Real.log ∘ q)) :=
    (contDiff_succ_iff_deriv.mp hlog_c2).2.2.differentiable one_ne_zero
  rw [h1, partialDeriv_neg, partialDeriv_comp_sub_coord x θ i j (hd_s (x j - θ j))]
  by_cases hij : i = j <;> simp [hij]

private lemma score_mul_eq_deriv {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y) (y : ℝ) :
    deriv (Real.log ∘ q) y * q y = deriv q y := by
  have hq_diff : Differentiable ℝ q := hq_smooth.differentiable (by norm_num)
  have hd : HasDerivAt (Real.log ∘ q) (deriv q y / q y) y := by
    simpa [Function.comp_def, div_eq_inv_mul] using
      (Real.hasDerivAt_log (hq_pos y).ne').comp y (hq_diff y).hasDerivAt
  rw [hd.deriv, div_mul_cancel₀ _ (hq_pos y).ne']

private lemma integrable_score_mul {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y) (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y) :
    Integrable fun y : ℝ ↦ deriv (Real.log ∘ q) y * q y := by
  have hq_int : Integrable q :=
    Integrable.of_integral_ne_zero (by rw [hq_one]; exact one_ne_zero)
  have hpoint := score_mul_eq_deriv hq_smooth hq_pos
  have hdom : Integrable (fun y : ℝ ↦ ((deriv (Real.log ∘ q) y) ^ 2 * q y + q y) / 2) :=
    (hq_fisher.add hq_int).div_const 2
  have hderiv_int : Integrable (deriv q) := by
    refine hdom.mono' (hq_smooth.continuous_deriv (by norm_num)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, ← hpoint y, abs_mul, abs_of_pos (hq_pos y)]
    have ham : |deriv (Real.log ∘ q) y| ≤ ((deriv (Real.log ∘ q) y) ^ 2 + 1) / 2 := by
      nlinarith [sq_nonneg (|deriv (Real.log ∘ q) y| - 1), sq_abs (deriv (Real.log ∘ q) y)]
    nlinarith [hq_pos y]
  simpa only [hpoint] using hderiv_int

private lemma integral_score_mul_eq_zero {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y) (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y) :
    ∫ y : ℝ, deriv (Real.log ∘ q) y * q y = 0 := by
  have hq_int : Integrable q :=
    Integrable.of_integral_ne_zero (by rw [hq_one]; exact one_ne_zero)
  have hpoint := score_mul_eq_deriv hq_smooth hq_pos
  simp_rw [hpoint]
  exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
    (fun y ↦ (hq_smooth.differentiable (by norm_num) y).hasDerivAt)
    (by simpa only [hpoint] using integrable_score_mul hq_smooth hq_pos hq_one hq_fisher) hq_int

private lemma integral_two_factors_locationDensity (f g q : ℝ → ℝ) (θ : Fin d → ℝ) (i j : Fin d) :
    (∫ x : Fin d → ℝ, f (x i - θ i) * g (x j - θ j) * ∏ m : Fin d, q (x m - θ m)) =
      ∏ m : Fin d,
        ∫ y : ℝ, (if m = i then f y else 1) * (if m = j then g y else 1) * q y := by
  have hprod : ∀ x : Fin d → ℝ,
      f (x i - θ i) * g (x j - θ j) * ∏ m : Fin d, q (x m - θ m) =
        ∏ m : Fin d,
          ((if m = i then f (x m - θ m) else 1) *
            (if m = j then g (x m - θ m) else 1) * q (x m - θ m)) := fun x ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun m y ↦ (if m = i then f (y - θ m) else 1) * (if m = j then g (y - θ m) else 1) *
      q (y - θ m))]
  exact Finset.prod_congr rfl fun m _ ↦ MeasureTheory.integral_sub_right_eq_self
    (fun y ↦ (if m = i then f y else 1) * (if m = j then g y else 1) * q y) (θ m)

/-- The Fisher–Rao matrix of a `d`-dimensional location family is constant and Euclidean:
`G(\theta) = r \cdot I_d` with `r = locationFisherScalar q`. -/
theorem paramFisherRao_locationDensity {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y)
    (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y)
    (θ : Fin d → ℝ) :
    paramFisherRao (locationDensity q) θ =
      locationFisherScalar q • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [paramFisherRao_apply]
  simp_rw [partialDeriv_logDensity_locationDensity hq_smooth hq_pos, locationDensity_apply]
  rw [integral_two_factors_locationDensity
    (fun y ↦ -deriv (Real.log ∘ q) y) (fun y ↦ -deriv (Real.log ∘ q) y) q θ i j]
  have hzero := integral_score_mul_eq_zero hq_smooth hq_pos hq_one hq_fisher
  by_cases hij : i = j
  · subst hij
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hrest : ∏ m ∈ Finset.univ.erase i,
        (∫ y : ℝ, (if m = i then -deriv (Real.log ∘ q) y else 1) *
          (if m = i then -deriv (Real.log ∘ q) y else 1) * q y) = 1 :=
      Finset.prod_eq_one fun m hm ↦ by simp [Finset.ne_of_mem_erase hm, hq_one]
    rw [hrest, mul_one, locationFisherScalar_def]
    congr 1 with y
    ring
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte, hij, mul_one]
    have heq : (fun y : ℝ ↦ -deriv (Real.log ∘ q) y * q y) =
        fun y : ℝ ↦ -(deriv (Real.log ∘ q) y * q y) := funext fun y ↦ by ring
    rw [heq, integral_neg, hzero, neg_zero]

private lemma integral_split_coord_location {n : ℕ} (F : Fin (n + 1) → ℝ → ℝ)
    (hF : ∀ m : Fin (n + 1), Integrable (F m))
    (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (∫ x : Fin (n + 1) → ℝ, ∏ m : Fin (n + 1), F m (x m - θ m)) =
      (∫ y : ℝ, F i y) *
        ∫ w : Fin n → ℝ, ∏ m : Fin n, F (i.succAbove m) (w m - θ (i.succAbove m)) := by
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm
  have hem : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm _
  have hcomp : (∫ x : Fin (n + 1) → ℝ, ∏ m : Fin (n + 1), F m (x m - θ m)) =
      ∫ z : ℝ × (Fin n → ℝ),
        F i (z.1 - θ i) *
          ∏ m : Fin n, F (i.succAbove m) (z.2 m - θ (i.succAbove m)) := by
    rw [← hem.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_succAbove _ i]
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hprod : Integrable (fun z : ℝ × (Fin n → ℝ) ↦
      F i (z.1 - θ i) * ∏ m : Fin n, F (i.succAbove m) (z.2 m - θ (i.succAbove m)))
      (volume.prod volume) :=
    ((hF i).comp_sub_right (θ i)).mul_prod
      (MeasureTheory.Integrable.fintype_prod fun m ↦ (hF (i.succAbove m)).comp_sub_right _)
  rw [hcomp, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod]
  simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
    MeasureTheory.integral_sub_right_eq_self]

private def locationChrFactor (α : ℝ) (q : ℝ → ℝ) (i j k m : Fin d) (y : ℝ) : ℝ :=
  if i = j then
    if i = k then
      (if m = i then -((deriv (deriv (Real.log ∘ q)) y +
        ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) * deriv (Real.log ∘ q) y) else 1) * q y
    else
      (if m = i then deriv (deriv (Real.log ∘ q)) y +
        ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2 else 1) *
        (if m = k then -deriv (Real.log ∘ q) y else 1) * q y
  else
    (if m = i then -deriv (Real.log ∘ q) y else 1) *
      (if m = j then -deriv (Real.log ∘ q) y else 1) *
      (if m = k then -deriv (Real.log ∘ q) y else 1) * q y

private lemma locationChrFactor_prod_eq (α : ℝ) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y)
    (θ : Fin d → ℝ) (i j k : Fin d) (x : Fin d → ℝ) :
    (partialDeriv i (partialDeriv j (logDensity (locationDensity q) x)) θ +
      ((1 - α) / 2) * partialDeriv i (logDensity (locationDensity q) x) θ *
        partialDeriv j (logDensity (locationDensity q) x) θ) *
      partialDeriv k (logDensity (locationDensity q) x) θ * locationDensity q x θ =
    (if i = j then 1 else (1 - α) / 2) *
      ∏ m : Fin d, locationChrFactor α q i j k m (x m - θ m) := by
  rw [partialDeriv_partialDeriv_logDensity_locationDensity hq_smooth hq_pos,
    partialDeriv_logDensity_locationDensity hq_smooth hq_pos,
    partialDeriv_logDensity_locationDensity hq_smooth hq_pos,
    partialDeriv_logDensity_locationDensity hq_smooth hq_pos, locationDensity_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      simp only [locationChrFactor, ↓reduceIte, one_mul, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.mem_univ]
      ring
    · simp only [locationChrFactor, hik, ↓reduceIte, one_mul, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.mem_univ]
      ring
  · simp only [locationChrFactor, hij, ↓reduceIte, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ]
    ring

private lemma integrable_locationChrFactor (α : ℝ) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y) (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y)
    (hq_hess : Integrable fun y : ℝ ↦ deriv (deriv (Real.log ∘ q)) y * q y)
    (hq_christoffel : Integrable fun y : ℝ ↦
      (deriv (deriv (Real.log ∘ q)) y + ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) *
        deriv (Real.log ∘ q) y * q y)
    (i j k m : Fin d) :
    Integrable (locationChrFactor α q i j k m) := by
  have hq_int : Integrable q :=
    Integrable.of_integral_ne_zero (by rw [hq_one]; exact one_ne_zero)
  have hscore_int : Integrable fun y : ℝ ↦ deriv (Real.log ∘ q) y * q y :=
    integrable_score_mul hq_smooth hq_pos hq_one hq_fisher
  have hcongr {f : ℝ → ℝ} (hf : Integrable f)
      (h : ∀ y, locationChrFactor α q i j k m y = f y) :
      Integrable (locationChrFactor α q i j k m) := by rwa [funext h]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      by_cases hmi : m = i
      · exact hcongr hq_christoffel.neg fun y ↦ by simp [locationChrFactor, hmi]
      · exact hcongr hq_int fun y ↦ by simp [locationChrFactor, hmi]
    · by_cases hmi : m = i
      · exact hcongr (hq_hess.add (hq_fisher.const_mul ((1 - α) / 2))) fun y ↦ by
          subst hmi; simp [locationChrFactor, hik]; ring
      · by_cases hmk : m = k
        · subst hmk; exact hcongr hscore_int.neg fun y ↦ by simp [locationChrFactor, hik, hmi]
        · exact hcongr hq_int fun y ↦ by simp [locationChrFactor, hik, hmi, hmk]
  · by_cases hmi : m = i
    · subst hmi
      by_cases hmk : m = k
      · subst hmk; exact hcongr hq_fisher fun y ↦ by
          simp only [locationChrFactor, hij, ↓reduceIte]; ring
      · exact hcongr hscore_int.neg fun y ↦ by simp [locationChrFactor, hij, hmk]
    · by_cases hmj : m = j
      · subst hmj
        by_cases hmk : m = k
        · subst hmk; exact hcongr hq_fisher fun y ↦ by
            simp only [locationChrFactor, hij, ↓reduceIte, hmi, one_mul]; ring
        · exact hcongr hscore_int.neg fun y ↦ by simp [locationChrFactor, hij, hmi, hmk]
      · by_cases hmk : m = k
        · subst hmk; exact hcongr hscore_int.neg fun y ↦ by simp [locationChrFactor, hij, hmi, hmj]
        · exact hcongr hq_int fun y ↦ by simp [locationChrFactor, hij, hmi, hmj, hmk]

/-- Integrability of the `d`-dimensional integrand defining
`paramAlphaChristoffelFirst α (locationDensity q) θ i j k`. -/
theorem integrable_paramAlphaChristoffelFirst_locationDensity (α : ℝ) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y) (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y)
    (hq_hess : Integrable fun y : ℝ ↦ deriv (deriv (Real.log ∘ q)) y * q y)
    (hq_christoffel : Integrable fun y : ℝ ↦
      (deriv (deriv (Real.log ∘ q)) y + ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) *
        deriv (Real.log ∘ q) y * q y)
    (θ : Fin d → ℝ) (i j k : Fin d) :
    Integrable fun x : Fin d → ℝ ↦
      (partialDeriv i (partialDeriv j (logDensity (locationDensity q) x)) θ +
        ((1 - α) / 2) * partialDeriv i (logDensity (locationDensity q) x) θ *
          partialDeriv j (logDensity (locationDensity q) x) θ) *
        partialDeriv k (logDensity (locationDensity q) x) θ * locationDensity q x θ := by
  simp_rw [locationChrFactor_prod_eq α hq_smooth hq_pos]
  exact (MeasureTheory.Integrable.fintype_prod fun m ↦
    (integrable_locationChrFactor α hq_smooth hq_pos hq_one hq_fisher hq_hess hq_christoffel
      i j k m).comp_sub_right (θ m)).const_mul _

/-- First-kind `\alpha`-Christoffel symbols of a `d`-dimensional location family: equal to the
`\theta`-independent constant `locationChristoffelConst α q` when `i = j = k`, and `0`
otherwise. -/
theorem paramAlphaChristoffelFirst_locationDensity (α : ℝ) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y) (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y)
    (hq_hess : Integrable fun y : ℝ ↦ deriv (deriv (Real.log ∘ q)) y * q y)
    (hq_christoffel : Integrable fun y : ℝ ↦
      (deriv (deriv (Real.log ∘ q)) y + ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) *
        deriv (Real.log ∘ q) y * q y)
    (θ : Fin d → ℝ) (i j k : Fin d) :
    paramAlphaChristoffelFirst α (locationDensity q) θ i j k =
      if i = j ∧ j = k then locationChristoffelConst α q else 0 := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    rw [paramAlphaChristoffelFirst_apply]
    simp_rw [locationChrFactor_prod_eq α hq_smooth hq_pos, MeasureTheory.integral_const_mul]
    have hF := integrable_locationChrFactor α hq_smooth hq_pos hq_one hq_fisher hq_hess
      hq_christoffel i j k
    have hzero : ∫ y : ℝ, deriv (Real.log ∘ q) y * q y = 0 :=
      integral_score_mul_eq_zero hq_smooth hq_pos hq_one hq_fisher
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul]
      by_cases hik : i = k
      · subst hik
        simp only [and_self, ↓reduceIte]
        rw [integral_split_coord_location _ hF θ i]
        have hdiag : ∫ y : ℝ, locationChrFactor α q i i i i y =
            locationChristoffelConst α q := by
          rw [locationChristoffelConst_def, ← integral_neg]
          congr 1 with y; simp only [locationChrFactor, ↓reduceIte]; ring
        have hrest : ∫ w : Fin n → ℝ, ∏ m : Fin n,
            locationChrFactor α q i i i (i.succAbove m) (w m - θ (i.succAbove m)) = 1 := by
          rw [show (fun w : Fin n → ℝ ↦ ∏ m : Fin n, locationChrFactor α q i i i
              (i.succAbove m) (w m - θ (i.succAbove m))) =
            fun w ↦ locationDensity q w (fun m ↦ θ (i.succAbove m)) from funext fun w ↦ by
              simp [locationDensity_apply, locationChrFactor, Fin.succAbove_ne i]]
          exact integral_locationDensity hq_one _
        rw [hdiag, hrest, mul_one]
      · simp only [hik, and_false, ↓reduceIte]
        rw [integral_split_coord_location _ hF θ k]
        have hk : ∫ y : ℝ, locationChrFactor α q i i k k y = 0 := by
          rw [← neg_zero, ← hzero, ← integral_neg]
          congr 1 with y; simp only [locationChrFactor, ↓reduceIte, hik, Ne.symm hik, one_mul]; ring
        rw [hk, zero_mul]
    · simp only [hij, false_and, ↓reduceIte]
      let r : Fin (n + 1) := if i = k then j else i
      rw [integral_split_coord_location _ hF θ r]
      have hr_zero : ∫ y : ℝ, locationChrFactor α q i j k r y = 0 := by
        rw [← neg_zero, ← hzero, ← integral_neg]
        congr 1 with y
        by_cases hik : i = k
        · have hjk : j ≠ k := fun h ↦ hij (hik.trans h.symm)
          have hr_eq : r = j := by simp [r, hik]
          rw [hr_eq]; simp [locationChrFactor, hij, Ne.symm hij, hjk]
        · have hr_eq : r = i := by simp [r, hik]
          rw [hr_eq]; simp [locationChrFactor, hij, hik]
      rw [hr_zero, zero_mul, mul_zero]

/-- Second-kind `\alpha`-Christoffel symbols of a `d`-dimensional location family when
`0 < locationFisherScalar q`. -/
theorem paramAlphaChristoffelSecond_locationDensity (α : ℝ) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y)
    (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y)
    (hq_hess : Integrable fun y : ℝ ↦ deriv (deriv (Real.log ∘ q)) y * q y)
    (hq_christoffel : Integrable fun y : ℝ ↦
      (deriv (deriv (Real.log ∘ q)) y + ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) *
        deriv (Real.log ∘ q) y * q y)
    (hr : 0 < locationFisherScalar q)
    (θ : Fin d → ℝ) (i j k : Fin d) :
    paramAlphaChristoffelSecond α (locationDensity q) θ i j k =
      if i = j ∧ j = k then locationChristoffelConst α q / locationFisherScalar q else 0 := by
  have hG_inv : (paramFisherRao (locationDensity q) θ)⁻¹ =
      (locationFisherScalar q)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [paramFisherRao_locationDensity hq_smooth hq_pos hq_one hq_fisher]
    refine Matrix.inv_eq_right_inv ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  rw [paramAlphaChristoffelSecond_apply, hG_inv]
  simp_rw [paramAlphaChristoffelFirst_locationDensity α hq_smooth hq_pos hq_one hq_fisher hq_hess
      hq_christoffel,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · by_cases h : i = j ∧ j = k <;> simp [h, div_eq_mul_inv]
  · intro m _ hmk; simp [hmk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Vanishing of the coordinate Riemann curvature tensor of the `\alpha`-connection on a
`d`-dimensional location family for every `\alpha : ℝ`. -/
theorem coordCurvature_locationDensity (α : ℝ) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y)
    (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y)
    (hq_hess : Integrable fun y : ℝ ↦ deriv (deriv (Real.log ∘ q)) y * q y)
    (hq_christoffel : Integrable fun y : ℝ ↦
      (deriv (deriv (Real.log ∘ q)) y + ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) *
        deriv (Real.log ∘ q) y * q y)
    (hr : 0 < locationFisherScalar q)
    (θ : Fin d → ℝ) (i j k l : Fin d) :
    coordCurvature (paramAlphaChristoffelSecond α (locationDensity q)) θ i j k l = 0 := by
  have hΓ : ∀ θ' : Fin d → ℝ, ∀ a b c : Fin d,
      paramAlphaChristoffelSecond α (locationDensity q) θ' a b c =
        if a = b ∧ b = c then locationChristoffelConst α q / locationFisherScalar q else 0 :=
    paramAlphaChristoffelSecond_locationDensity α hq_smooth hq_pos hq_one hq_fisher hq_hess
      hq_christoffel hr
  rw [coordCurvature_apply]
  have hconst : ∀ a b c : Fin d,
      (fun θ' : Fin d → ℝ ↦ paramAlphaChristoffelSecond α (locationDensity q) θ' a b c) =
        fun _ ↦ if a = b ∧ b = c then
          locationChristoffelConst α q / locationFisherScalar q else 0 :=
    fun a b c ↦ funext fun θ' ↦ hΓ θ' a b c
  rw [hconst j k l, hconst i k l, partialDeriv_const, partialDeriv_const, sub_self, zero_add]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [hΓ θ i m l, hΓ θ j m l, hΓ θ j k m, hΓ θ i k m]
  split_ifs <;> grind

/-- For every `\alpha : ℝ`, `paramAlphaChristoffelSecond α (locationDensity q)` is globally the
Levi-Civita connection of the diagonal Riemannian metric `locationAlphaMetric α q` on
`Fin d → ℝ`. -/
theorem isLeviCivitaCoord_locationAlphaMetric (α : ℝ) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ 3 q) (hq_pos : ∀ y, 0 < q y)
    (hq_one : ∫ y : ℝ, q y = 1)
    (hq_fisher : Integrable fun y : ℝ ↦ (deriv (Real.log ∘ q) y) ^ 2 * q y)
    (hq_hess : Integrable fun y : ℝ ↦ deriv (deriv (Real.log ∘ q)) y * q y)
    (hq_christoffel : Integrable fun y : ℝ ↦
      (deriv (deriv (Real.log ∘ q)) y + ((1 - α) / 2) * (deriv (Real.log ∘ q) y) ^ 2) *
        deriv (Real.log ∘ q) y * q y)
    (hr : 0 < locationFisherScalar q) :
    IsLeviCivitaCoord (d := d) Set.univ (locationAlphaMetric α q)
      (paramAlphaChristoffelSecond α (locationDensity q)) := by
  let r := locationFisherScalar q
  let γ := locationChristoffelConst α q / locationFisherScalar q
  refine (isLeviCivitaCoord_iff (d := d) Set.univ (locationAlphaMetric α q)
    (paramAlphaChristoffelSecond α (locationDensity q))).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij
      rw [show (fun θ : Fin d → ℝ ↦ locationAlphaMetric α q θ i i) =
        fun θ ↦ r * Real.exp (2 * γ * θ i) from funext fun θ ↦ by simp [r, γ]]
      exact (by fun_prop : ContDiff ℝ 2 (fun θ : Fin d → ℝ ↦ r * Real.exp (2 * γ * θ i))).contDiffOn
    · rw [show (fun θ : Fin d → ℝ ↦ locationAlphaMetric α q θ i j) = fun _ ↦ 0 from
        funext fun θ ↦ by simp [hij]]
      exact contDiffOn_const
  · intro θ _
    rw [locationAlphaMetric_def]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)) fun v hv ↦ ?_
    rcases Function.ne_iff.mp hv with ⟨i₀, hi₀⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hw : 0 ≤ r * Real.exp (2 * γ * θ i) := mul_nonneg hr.le (Real.exp_pos _).le
      nlinarith [sq_nonneg (v i)]
    · have hw : 0 < r * Real.exp (2 * γ * θ i₀) := mul_pos hr (Real.exp_pos _)
      have hv2 : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
      linarith [mul_pos hw hv2]
  · rw [isMetricCompatibleCoord_iff]
    intro θ _ i j k
    have hΓ : ∀ a b m : Fin d,
        paramAlphaChristoffelSecond α (locationDensity q) θ a b m =
          if a = b ∧ b = m then γ else 0 := fun a b m ↦
      paramAlphaChristoffelSecond_locationDensity α hq_smooth hq_pos hq_one hq_fisher hq_hess
        hq_christoffel hr θ a b m
    simp_rw [hΓ]
    by_cases hjk : j = k
    · subst hjk
      have hgfun : (fun θ' : Fin d → ℝ ↦ locationAlphaMetric α q θ' j j) =
          fun θ' ↦ r * Real.exp (2 * γ * θ' j) :=
        funext fun θ' ↦ by simp [r, γ]
      have hd_lin : DifferentiableAt ℝ (fun θ' : Fin d → ℝ ↦ 2 * γ * θ' j) θ := by fun_prop
      rw [hgfun, partialDeriv_const_mul, partialDeriv_exp i hd_lin,
        partialDeriv_const_mul, partialDeriv_coord,
        Finset.sum_eq_single j, Finset.sum_eq_single j]
      · by_cases hij : i = j
        · subst hij; simp only [and_self, ↓reduceIte, locationAlphaMetric_apply]; ring
        · simp [hij]
      · intro m _ hmj; simp [Ne.symm hmj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro m _ hmj; simp [hmj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · have hgfun : (fun θ' : Fin d → ℝ ↦ locationAlphaMetric α q θ' j k) = fun _ ↦ 0 :=
        funext fun θ' ↦ by simp [hjk]
      rw [hgfun, partialDeriv_const]
      have hs1 : ∑ m : Fin d,
          (if i = j ∧ j = m then γ else 0) * locationAlphaMetric α q θ m k = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by split_ifs with h <;> [simp [← h.2, hjk]; simp]
      have hs2 : ∑ m : Fin d,
          (if i = k ∧ k = m then γ else 0) * locationAlphaMetric α q θ j m = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by split_ifs with h <;> [simp [← h.2, hjk]; simp]
      rw [hs1, hs2, add_zero]
  · rw [isTorsionFreeCoord_iff]
    intro θ _ i j k
    simp_rw [paramAlphaChristoffelSecond_locationDensity α hq_smooth hq_pos hq_one hq_fisher
      hq_hess hq_christoffel hr]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]

end LocationFamily

/-! ### Standard Gumbel Location-Family Witness -/

section GumbelWitness

/-- Standard Gumbel density `q(y) = \exp(-y - \exp(-y))` on `ℝ`, instantiating all hypotheses of
the `d`-dimensional location-family model. -/
def gumbelDensity (y : ℝ) : ℝ :=
  Real.exp (-y - Real.exp (-y))

/-- Definitional equality for `gumbelDensity`. -/
theorem gumbelDensity_def (y : ℝ) :
    gumbelDensity y = Real.exp (-y - Real.exp (-y)) := by
  rw [gumbelDensity]

@[simp, grind =]
theorem gumbelDensity_apply (y : ℝ) :
    gumbelDensity y = Real.exp (-y - Real.exp (-y)) := by
  rw [gumbelDensity]

/-- Strict positivity of `gumbelDensity`. -/
theorem gumbelDensity_pos (y : ℝ) : 0 < gumbelDensity y := by
  rw [gumbelDensity_apply]
  exact Real.exp_pos _

/-- Smoothness (`C^∞`) of `gumbelDensity`. -/
theorem contDiff_gumbelDensity {n : ℕ∞ω} (hn : n ≤ ∞) : ContDiff ℝ n gumbelDensity := by
  have htop : ContDiff ℝ ∞ gumbelDensity := by
    change ContDiff ℝ ∞ (fun y : ℝ ↦ Real.exp (-y - Real.exp (-y)))
    fun_prop
  exact htop.of_le hn

private lemma integrable_and_integral_of_hasDerivAt_of_nonneg {F f : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ y : ℝ, HasDerivAt F (f y) y)
    (hnonneg : ∀ y : ℝ, 0 ≤ f y)
    (hbot : Tendsto F atBot (𝓝 a))
    (htop : Tendsto F atTop (𝓝 b)) :
    Integrable f ∧ ∫ y : ℝ, f y = b - a := by
  have hIoi : IntegrableOn f (Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun y _ ↦ hderiv y)
      (fun y _ ↦ hnonneg y) htop
  have hneg_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ F (-x)) (-f (-x)) x := fun x _ ↦
    ((hderiv (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  have hneg_Ioi : IntegrableOn (fun x ↦ f (-x)) (Ioi 0) := by
    have h1 := MeasureTheory.integrableOn_Ioi_deriv_of_nonpos' hneg_deriv
      (fun x _ ↦ neg_nonpos.mpr (hnonneg (-x))) (hbot.comp tendsto_neg_atTop_atBot)
    exact h1.neg.congr_fun (fun x _ ↦ neg_neg (f (-x))) measurableSet_Ioi
  have hIio : IntegrableOn f (Iio 0) := by simpa using hneg_Ioi.comp_neg
  have hIic : IntegrableOn f (Iic 0) := by
    rwa [integrableOn_Iic_iff_integrableOn_Iio]
  have hint : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  exact ⟨hint, MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop⟩

private def gumbelAntideriv : ℕ → ℝ → ℝ
  | 0, y => Real.exp (-Real.exp (-y))
  | k + 1, y =>
      ((k + 1 : ℕ) : ℝ) * gumbelAntideriv k y +
        (Real.exp (-y)) ^ (k + 1) * Real.exp (-Real.exp (-y))

private lemma hasDerivAt_gumbelAntideriv (k : ℕ) (y : ℝ) :
    HasDerivAt (gumbelAntideriv k) ((Real.exp (-y)) ^ k * gumbelDensity y) y := by
  have hdu : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-y) * -1) y :=
    (hasDerivAt_neg y).exp
  have hdE : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.exp (-t)))
      (Real.exp (-Real.exp (-y)) * -(Real.exp (-y) * -1)) y :=
    (HasDerivAt.neg hdu).exp
  induction k with
  | zero =>
    change HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.exp (-t)))
      ((Real.exp (-y)) ^ 0 * gumbelDensity y) y
    refine hdE.congr_deriv ?_
    rw [pow_zero, one_mul, gumbelDensity_apply, sub_eq_add_neg, Real.exp_add]
    ring
  | succ k ih =>
    change HasDerivAt
      (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * gumbelAntideriv k t +
        (Real.exp (-t)) ^ (k + 1) * Real.exp (-Real.exp (-t)))
      ((Real.exp (-y)) ^ (k + 1) * gumbelDensity y) y
    have hpow_d := HasDerivAt.fun_pow hdu (k + 1)
    refine ((ih.const_mul ((k + 1 : ℕ) : ℝ)).add (hpow_d.mul hdE)).congr_deriv ?_
    rw [Nat.add_sub_cancel, gumbelDensity_apply, sub_eq_add_neg, Real.exp_add]
    push_cast
    ring

private lemma tendsto_gumbelAntideriv_atBot (k : ℕ) :
    Tendsto (gumbelAntideriv k) atBot (𝓝 0) := by
  have hu_top : Tendsto (fun y : ℝ ↦ Real.exp (-y)) atBot atTop :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  induction k with
  | zero =>
    change Tendsto (fun y : ℝ ↦ Real.exp (-Real.exp (-y))) atBot (𝓝 0)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu_top)
  | succ k ih =>
    change Tendsto
      (fun y : ℝ ↦ ((k + 1 : ℕ) : ℝ) * gumbelAntideriv k y +
        (Real.exp (-y)) ^ (k + 1) * Real.exp (-Real.exp (-y))) atBot (𝓝 0)
    have h2 : Tendsto (fun y : ℝ ↦ (Real.exp (-y)) ^ (k + 1) * Real.exp (-Real.exp (-y)))
        atBot (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp hu_top
    simpa using (ih.const_mul ((k + 1 : ℕ) : ℝ)).add h2

private lemma tendsto_gumbelAntideriv_atTop (k : ℕ) :
    Tendsto (gumbelAntideriv k) atTop (𝓝 (k.factorial : ℝ)) := by
  have hu0 : Tendsto (fun y : ℝ ↦ Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hE1 : Tendsto (fun y : ℝ ↦ Real.exp (-Real.exp (-y))) atTop (𝓝 1) := by
    have h1 := (Real.continuous_exp.tendsto (-0)).comp hu0.neg
    simpa [Function.comp_def] using h1
  induction k with
  | zero =>
    simpa [gumbelAntideriv] using hE1
  | succ k ih =>
    change Tendsto
      (fun y : ℝ ↦ ((k + 1 : ℕ) : ℝ) * gumbelAntideriv k y +
        (Real.exp (-y)) ^ (k + 1) * Real.exp (-Real.exp (-y)))
      atTop (𝓝 ((k + 1).factorial : ℝ))
    have h2 : Tendsto (fun y : ℝ ↦ (Real.exp (-y)) ^ (k + 1) * Real.exp (-Real.exp (-y)))
        atTop (𝓝 (0 ^ (k + 1) * 1)) := (hu0.pow (k + 1)).mul hE1
    have hsum := (ih.const_mul ((k + 1 : ℕ) : ℝ)).add h2
    have hlim : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) + 0 ^ (k + 1) * 1 =
        ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, zero_pow (Nat.succ_ne_zero k), zero_mul, add_zero]
    rw [hlim] at hsum
    exact hsum

private lemma gumbel_exp_moment (k : ℕ) :
    Integrable (fun y : ℝ ↦ (Real.exp (-y)) ^ k * gumbelDensity y) ∧
      ∫ y : ℝ, (Real.exp (-y)) ^ k * gumbelDensity y = (k.factorial : ℝ) := by
  have h := integrable_and_integral_of_hasDerivAt_of_nonneg
    (hasDerivAt_gumbelAntideriv k)
    (fun y ↦ mul_nonneg (pow_nonneg (Real.exp_pos _).le k) (gumbelDensity_pos y).le)
    (tendsto_gumbelAntideriv_atBot k)
    (tendsto_gumbelAntideriv_atTop k)
  simpa using h

private lemma deriv_log_gumbelDensity :
    deriv (Real.log ∘ gumbelDensity) = fun y : ℝ ↦ Real.exp (-y) - 1 := by
  have hlog : Real.log ∘ gumbelDensity = fun y : ℝ ↦ -y - Real.exp (-y) := by
    ext y; simp [gumbelDensity_apply]
  rw [hlog]
  ext y
  have hd : HasDerivAt (fun t : ℝ ↦ -t - Real.exp (-t)) (-1 - Real.exp (-y) * -1) y :=
    (hasDerivAt_neg y).sub (hasDerivAt_neg y).exp
  rw [hd.deriv]; ring

private lemma deriv_deriv_log_gumbelDensity :
    deriv (deriv (Real.log ∘ gumbelDensity)) = fun y : ℝ ↦ -Real.exp (-y) := by
  rw [deriv_log_gumbelDensity]
  ext y
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) - 1) (Real.exp (-y) * -1 - 0) y :=
    (hasDerivAt_neg y).exp.sub (hasDerivAt_const y 1)
  rw [hd.deriv]; ring

/-- Unit normalization `\int gumbelDensity = 1`. -/
theorem integral_gumbelDensity : ∫ y : ℝ, gumbelDensity y = 1 := by
  simpa using (gumbel_exp_moment 0).2

/-- Integrability of the Fisher-information integrand for `gumbelDensity`. -/
theorem integrable_fisher_gumbelDensity :
    Integrable fun y : ℝ ↦ (deriv (Real.log ∘ gumbelDensity) y) ^ 2 * gumbelDensity y := by
  have heq : (fun y : ℝ ↦ (deriv (Real.log ∘ gumbelDensity) y) ^ 2 * gumbelDensity y) =
      fun y : ℝ ↦ (Real.exp (-y)) ^ 2 * gumbelDensity y -
        2 * ((Real.exp (-y)) ^ 1 * gumbelDensity y) + (Real.exp (-y)) ^ 0 * gumbelDensity y := by
    ext y; rw [deriv_log_gumbelDensity]; ring
  rw [heq]
  exact ((gumbel_exp_moment 2).1.sub ((gumbel_exp_moment 1).1.const_mul 2)).add
    (gumbel_exp_moment 0).1

/-- Integrability of the second-order log-Hessian integrand for `gumbelDensity`. -/
theorem integrable_hess_gumbelDensity :
    Integrable fun y : ℝ ↦ deriv (deriv (Real.log ∘ gumbelDensity)) y * gumbelDensity y := by
  have heq : (fun y : ℝ ↦ deriv (deriv (Real.log ∘ gumbelDensity)) y * gumbelDensity y) =
      fun y : ℝ ↦ -((Real.exp (-y)) ^ 1 * gumbelDensity y) := by
    ext y; rw [congrFun deriv_deriv_log_gumbelDensity y]; ring
  rw [heq]
  exact (gumbel_exp_moment 1).1.neg

private lemma gumbel_christoffel_integrand_eq (α y : ℝ) :
    (deriv (deriv (Real.log ∘ gumbelDensity)) y +
        ((1 - α) / 2) * (deriv (Real.log ∘ gumbelDensity) y) ^ 2) *
      deriv (Real.log ∘ gumbelDensity) y * gumbelDensity y =
    ((((1 - α) / 2) * ((Real.exp (-y)) ^ 3 * gumbelDensity y) +
        (-1 - 3 * ((1 - α) / 2)) * ((Real.exp (-y)) ^ 2 * gumbelDensity y)) +
        (1 + 3 * ((1 - α) / 2)) * ((Real.exp (-y)) ^ 1 * gumbelDensity y)) -
      ((1 - α) / 2) * ((Real.exp (-y)) ^ 0 * gumbelDensity y) := by
  rw [congrFun deriv_deriv_log_gumbelDensity y, congrFun deriv_log_gumbelDensity y]; ring

/-- Integrability of the third-order Christoffel integrand for `gumbelDensity`. -/
theorem integrable_christoffel_gumbelDensity (α : ℝ) :
    Integrable fun y : ℝ ↦
      (deriv (deriv (Real.log ∘ gumbelDensity)) y +
          ((1 - α) / 2) * (deriv (Real.log ∘ gumbelDensity) y) ^ 2) *
        deriv (Real.log ∘ gumbelDensity) y * gumbelDensity y := by
  simp_rw [gumbel_christoffel_integrand_eq α]
  exact (((((gumbel_exp_moment 3).1.const_mul _).add ((gumbel_exp_moment 2).1.const_mul _)).add
    ((gumbel_exp_moment 1).1.const_mul _)).sub ((gumbel_exp_moment 0).1.const_mul _))

/-- The Fisher information scalar of `gumbelDensity` equals `1`. -/
theorem locationFisherScalar_gumbelDensity : locationFisherScalar gumbelDensity = 1 := by
  rw [locationFisherScalar_def]
  have h2 := gumbel_exp_moment 2
  have h1 := gumbel_exp_moment 1
  have h0 := gumbel_exp_moment 0
  have heq : ∀ y : ℝ, (deriv (Real.log ∘ gumbelDensity) y) ^ 2 * gumbelDensity y =
      ((Real.exp (-y)) ^ 2 * gumbelDensity y -
        2 * ((Real.exp (-y)) ^ 1 * gumbelDensity y)) +
        (Real.exp (-y)) ^ 0 * gumbelDensity y := fun y ↦ by
    rw [congrFun deriv_log_gumbelDensity y]; ring
  simp_rw [heq]
  have hsub : Integrable (fun y : ℝ ↦ (Real.exp (-y)) ^ 2 * gumbelDensity y -
      2 * ((Real.exp (-y)) ^ 1 * gumbelDensity y)) := h2.1.sub (h1.1.const_mul 2)
  rw [MeasureTheory.integral_add hsub h0.1,
    MeasureTheory.integral_sub h2.1 (h1.1.const_mul 2),
    MeasureTheory.integral_const_mul, h2.2, h1.2, h0.2]
  norm_num

/-- The diagonal first-kind `\alpha`-Christoffel constant of `gumbelDensity` equals `\alpha`. -/
theorem locationChristoffelConst_gumbelDensity (α : ℝ) :
    locationChristoffelConst α gumbelDensity = α := by
  rw [locationChristoffelConst_def]
  have h3 := gumbel_exp_moment 3
  have h2 := gumbel_exp_moment 2
  have h1 := gumbel_exp_moment 1
  have h0 := gumbel_exp_moment 0
  simp_rw [gumbel_christoffel_integrand_eq α]
  have hi3 := h3.1.const_mul ((1 - α) / 2)
  have hi2 := h2.1.const_mul (-1 - 3 * ((1 - α) / 2))
  have hi1 := h1.1.const_mul (1 + 3 * ((1 - α) / 2))
  have hi0 := h0.1.const_mul ((1 - α) / 2)
  have hi32 : Integrable fun y : ℝ ↦
      ((1 - α) / 2) * ((Real.exp (-y)) ^ 3 * gumbelDensity y) +
        (-1 - 3 * ((1 - α) / 2)) * ((Real.exp (-y)) ^ 2 * gumbelDensity y) := hi3.add hi2
  have hi321 : Integrable fun y : ℝ ↦
      (((1 - α) / 2) * ((Real.exp (-y)) ^ 3 * gumbelDensity y) +
        (-1 - 3 * ((1 - α) / 2)) * ((Real.exp (-y)) ^ 2 * gumbelDensity y)) +
        (1 + 3 * ((1 - α) / 2)) * ((Real.exp (-y)) ^ 1 * gumbelDensity y) := hi32.add hi1
  rw [MeasureTheory.integral_sub hi321 hi0,
    MeasureTheory.integral_add hi32 hi1,
    MeasureTheory.integral_add hi3 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    h3.2, h2.2, h1.2, h0.2]
  norm_num
  ring

/-- On the `d`-dimensional Gumbel location model, the Fisher–Rao matrix is the identity matrix
`1 : Matrix (Fin d) (Fin d) ℝ`. -/
theorem paramFisherRao_locationDensity_gumbelDensity {d : ℕ} (θ : Fin d → ℝ) :
    paramFisherRao (locationDensity gumbelDensity) θ = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [paramFisherRao_locationDensity (contDiff_gumbelDensity (by norm_num)) gumbelDensity_pos
    integral_gumbelDensity integrable_fisher_gumbelDensity θ,
    locationFisherScalar_gumbelDensity, one_smul]

/-- Flatness of all `\alpha`-connections on the `d`-dimensional Gumbel location model. -/
theorem coordCurvature_locationDensity_gumbelDensity {d : ℕ} (α : ℝ) (θ : Fin d → ℝ)
    (i j k l : Fin d) :
    coordCurvature (paramAlphaChristoffelSecond α (locationDensity gumbelDensity)) θ i j k l =
      0 := by
  refine coordCurvature_locationDensity α (contDiff_gumbelDensity (by norm_num)) gumbelDensity_pos
    integral_gumbelDensity integrable_fisher_gumbelDensity integrable_hess_gumbelDensity
    (integrable_christoffel_gumbelDensity α) ?_ θ i j k l
  rw [locationFisherScalar_gumbelDensity]
  exact zero_lt_one

/-- Unconditional global Levi-Civita property of `locationAlphaMetric α gumbelDensity` for the
`\alpha`-connection on the `d`-dimensional Gumbel location model for all `d` and `\alpha`. -/
theorem isLeviCivitaCoord_locationAlphaMetric_gumbelDensity {d : ℕ} (α : ℝ) :
    IsLeviCivitaCoord (d := d) Set.univ (locationAlphaMetric α gumbelDensity)
      (paramAlphaChristoffelSecond α (locationDensity gumbelDensity)) := by
  refine isLeviCivitaCoord_locationAlphaMetric α (contDiff_gumbelDensity (by norm_num))
    gumbelDensity_pos integral_gumbelDensity integrable_fisher_gumbelDensity
    integrable_hess_gumbelDensity (integrable_christoffel_gumbelDensity α) ?_
  rw [locationFisherScalar_gumbelDensity]
  exact zero_lt_one

end GumbelWitness

end Papers.arxiv_2508_00371
