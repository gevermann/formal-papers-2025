module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel Niyonzima, and John Zweck,
"A generalized reduction scheme for the Stochastic Weighted Particle Method",
arXiv:2509.13259 (v1), https://arxiv.org/abs/2509.13259v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Analytical Velocity Distributions and Tail Functionals

This module formalizes the analytical velocity probability density functions (PDFs) and tail
functionals studied in `arXiv:2509.13259v1` for benchmarking particle grouping and reduction
schemes in the Stochastic Weighted Particle Method (SWPM).

Starting from the three-dimensional drifting Maxwellian velocity distribution parameterized either
by particle mass, Boltzmann's constant, and temperature or by thermal velocity, we prove exact
normalization, drift-velocity recovery, and coordinate thermal variance over $\mathbb{R}^3$. We
then formalize the one-dimensional standard Gaussian PDF $\phi(v)$, its cumulative distribution
function $\Phi(v)$ expressed in terms of `TauCeti.Real.erf`, the O'Hagan–Leonard skewed Gaussian
family $f(v; \alpha) = 2 \phi(v) \Phi(\alpha v)$, the Druyvesteyn-modulated skewed-kurtotic family
$f(v; \alpha, \beta) = 2 \phi(v) \Phi(\alpha v) e^{-\beta v^4 / 4}$, and the three-dimensional
product distribution normalized over a closed simulation ball $\{\mathbf{v} : \|\mathbf{v}\| \le
v_R\}$. Finally, we formalize the radial tail functional
$\mathrm{Tail}(R) = \int_{\|\mathbf{v}\| \ge R} f(\mathbf{v})\,d\mathbf{v}$ and prove the sharp
threshold transition across $v_R$: on the simulation ball of radius $v_R$, $\mathrm{Tail}(R) = 0$
whenever $v_R < R$ (in particular for $v_R = 5, R = 6$), whereas $\mathrm{Tail}(R) > 0$ whenever
$0 \le R < v_R$ (in particular for $v_R = 7, R = 6$).

## Main declarations

* `maxwellianMassPDF`, `thermalVelocity`, `maxwellianThermalPDF`,
  `maxwellianMassPDF_eq_maxwellianThermalPDF`: three-dimensional Maxwellian velocity
  distributions in mass-temperature and thermal-velocity form and their equivalence.
* `integral_maxwellianThermalPDF`, `integral_coord_maxwellianThermalPDF`,
  `integral_variance_maxwellianThermalPDF`: unit normalization, drift velocity
  $\mathbf{v}_0$, and coordinate variance $v_{\mathrm{th}}^2$ of the 3D Maxwellian PDF.
* `stdMaxwellian1D`, `stdMaxwellianCDF`, `stdMaxwellianCDF_eq_erf`: 1D standard Maxwellian
  PDF $\phi(v)$, its CDF $\Phi(v) = \int_{-\infty}^v \phi(t)\,dt$, and
  $\Phi(v) = (1 + \mathrm{erf}(v / \sqrt{2})) / 2$.
* `printedStdMaxwellianCDF`, `erratum_stdMaxwellianCDF_zero`,
  `erratum_printed_skewed_integral`: formalization of the printed expression
  $1 + \mathrm{erf}(v / 2)$ and verification that it differs from $\Phi(0) = 1 / 2$ and integrates
  to $2$ in $2 \phi(v) \Phi(\alpha v)$.
* `skewedMaxwellian1D`, `integral_skewedMaxwellian1D`: the O'Hagan–Leonard 1D skewed
  Maxwellian PDF and its exact unit normalization for all $\alpha \in \mathbb{R}$.
* `skewedKurtotic1D`, `unnormalizedCompletePDF`, `completeNormalizationConst`,
  `completePDF`, `setIntegral_completePDF_closedBall`,
  `existsUnique_normalizationConst_closedBall`: 1D skewed-kurtotic factor and unique
  normalization of the 3D product distribution on the closed ball of radius $v_R > 0$.
* `tailFunctional`, `ballTruncatedPDF`, `tailFunctional_ballTruncatedPDF_eq_zero_of_lt`,
  `tailFunctional_ballTruncatedPDF_pos_of_lt`: radial tail functional on $\mathbb{R}^3$ and sharp
  positivity versus vanishing across the simulation-ball radius $v_R$.

## Source correspondence

* Section 1 (`MainArticle.tex`, lines 72–77):
  `maxwellianMassPDF`, `thermalVelocity`, `maxwellianThermalPDF`,
  `maxwellianMassPDF_eq_maxwellianThermalPDF`, `integral_maxwellianThermalPDF`,
  `integral_coord_maxwellianThermalPDF`, `integral_variance_maxwellianThermalPDF`.
* Section 3.1 (`MainArticle.tex`, lines 878–885): `stdMaxwellian1D`, `stdMaxwellianCDF`,
  `stdMaxwellianCDF_eq_erf`, `skewedMaxwellian1D`, `integral_skewedMaxwellian1D`.
* Section 3.1 (`MainArticle.tex`, lines 887–905):
  `skewedKurtotic1D`, `unnormalizedCompletePDF`, `completeNormalizationConst`, `completePDF`,
  `setIntegral_completePDF_closedBall`, `existsUnique_normalizationConst_closedBall`.
* Sections 3.1 and 3.3 (`MainArticle.tex`, lines 906–911, 954, 1114): `tailFunctional`,
  `ballTruncatedPDF`,
  `integral_ballTruncatedPDF`, `tailFunctional_ballTruncatedPDF_zero`,
  `tailFunctional_ballTruncatedPDF_anti`, `tailFunctional_ballTruncatedPDF_eq_zero_of_lt`,
  `tailFunctional_ballTruncatedPDF_five_six`, `tailFunctional_ballTruncatedPDF_pos_of_lt`,
  `tailFunctional_ballTruncatedPDF_seven_six`.

## Formalization Notes

* In Section 3.1 of `arXiv:2509.13259v1` (`MainArticle.tex`, line 884, equation (3.2)), the
  cumulative distribution function of $\phi(v) = (2\pi)^{-1/2} e^{-v^2 / 2}$ is written as
  $\Phi(v) = \int_{-\infty}^v \phi(t)\,dt = 1 + \mathrm{erf}(v / 2)$. Under the standard Gauss
  error function $\mathrm{erf}(z) = \frac{2}{\sqrt{\pi}} \int_0^z e^{-t^2}\,dt$, substituting
  $u = t / \sqrt{2}$ gives $\Phi(v) = \frac{1}{2}\bigl(1 + \mathrm{erf}(v / \sqrt{2})\bigr)$
  (`stdMaxwellianCDF_eq_erf`). Evaluating `printedStdMaxwellianCDF` at $v = 0$ gives $1$ rather
  than $\Phi(0) = 1 / 2$ (`erratum_stdMaxwellianCDF_zero`), and substituting it into
  $2 \phi(v) \Phi(\alpha v)$ yields total integral $2$ rather than $1$ for every $\alpha \in
  \mathbb{R}$ (`erratum_printed_skewed_integral`), whereas the integral definition $\Phi(v) =
  \int_{-\infty}^v \phi(t)\,dt$ gives exact unit normalization (`integral_skewedMaxwellian1D`).
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped NNReal

namespace Papers.arxiv_2509_13259

/-! ### Three-Dimensional Maxwellian Velocity Distribution -/

section Maxwellian3D

/-- Three-dimensional drifting Maxwellian velocity PDF in mass-temperature form:
$f(\mathbf{v}) = (m / (2\pi k_B T))^{3/2} \exp(-m \|\mathbf{v} - \mathbf{v}_0\|^2 / (2 k_B T))$. -/
def maxwellianMassPDF (m kB T : ℝ) (v0 v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (m / (2 * Real.pi * kB * T)) ^ ((3 : ℝ) / 2) * Real.exp (-m * ‖v - v0‖ ^ 2 / (2 * kB * T))

/-- Defining formula for `maxwellianMassPDF`. -/
theorem maxwellianMassPDF_def (m kB T : ℝ) (v0 v : EuclideanSpace ℝ (Fin 3)) :
    maxwellianMassPDF m kB T v0 v =
      (m / (2 * Real.pi * kB * T)) ^ ((3 : ℝ) / 2) *
        Real.exp (-m * ‖v - v0‖ ^ 2 / (2 * kB * T)) := by rfl

/-- One-dimensional thermal velocity $v_{\mathrm{th}} = \sqrt{k_B T / m}$. -/
def thermalVelocity (m kB T : ℝ) : ℝ := √(kB * T / m)

/-- Defining formula for `thermalVelocity`. -/
theorem thermalVelocity_def (m kB T : ℝ) : thermalVelocity m kB T = √(kB * T / m) := by rfl

/-- For positive particle mass, Boltzmann constant, and temperature, the thermal velocity is
strictly positive. -/
theorem thermalVelocity_pos {m kB T : ℝ} (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) :
    0 < thermalVelocity m kB T := by
  rw [thermalVelocity_def]; positivity

/-- For positive particle mass and nonnegative Boltzmann constant and temperature, the square of
the thermal velocity equals $k_B T / m$. -/
theorem thermalVelocity_sq {m kB T : ℝ} (hm : 0 < m) (hkB : 0 ≤ kB) (hT : 0 ≤ T) :
    thermalVelocity m kB T ^ 2 = kB * T / m := by
  rw [thermalVelocity_def, Real.sq_sqrt (by positivity)]

/-- Three-dimensional drifting Maxwellian velocity PDF parameterized by thermal velocity:
$f(\mathbf{v}) = (2\pi v_{\mathrm{th}}^2)^{-3/2}
  \exp(-\|\mathbf{v} - \mathbf{v}_0\|^2 / (2 v_{\mathrm{th}}^2))$. -/
def maxwellianThermalPDF (vth : ℝ) (v0 v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (2 * Real.pi * vth ^ 2) ^ ((3 : ℝ) / 2)) * Real.exp (-‖v - v0‖ ^ 2 / (2 * vth ^ 2))

/-- Defining formula for `maxwellianThermalPDF`. -/
theorem maxwellianThermalPDF_def (vth : ℝ) (v0 v : EuclideanSpace ℝ (Fin 3)) :
    maxwellianThermalPDF vth v0 v =
      (1 / (2 * Real.pi * vth ^ 2) ^ ((3 : ℝ) / 2)) *
        Real.exp (-‖v - v0‖ ^ 2 / (2 * vth ^ 2)) := by rfl

/-- Equivalence of the mass-temperature and thermal-velocity forms of the three-dimensional
Maxwellian velocity distribution when $m, k_B, T > 0$. -/
theorem maxwellianMassPDF_eq_maxwellianThermalPDF {m kB T : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (v0 v : EuclideanSpace ℝ (Fin 3)) :
    maxwellianMassPDF m kB T v0 v = maxwellianThermalPDF (thermalVelocity m kB T) v0 v := by
  rw [maxwellianMassPDF_def, maxwellianThermalPDF_def, thermalVelocity_sq hm hkB.le hT.le]
  have hbase : 2 * Real.pi * (kB * T / m) = (m / (2 * Real.pi * kB * T))⁻¹ := by field_simp
  have hpref :
      1 / (2 * Real.pi * (kB * T / m)) ^ ((3 : ℝ) / 2) =
        (m / (2 * Real.pi * kB * T)) ^ ((3 : ℝ) / 2) := by
    rw [hbase, Real.inv_rpow (by positivity), one_div, inv_inv]
  have hexp : -‖v - v0‖ ^ 2 / (2 * (kB * T / m)) = -m * ‖v - v0‖ ^ 2 / (2 * kB * T) := by
    field_simp
  rw [hpref, hexp]

/-- Strict positivity of `maxwellianThermalPDF` on $\mathbb{R}^3$ for $v_{\mathrm{th}} > 0$. -/
theorem maxwellianThermalPDF_pos {vth : ℝ} (hvth : 0 < vth) (v0 v : EuclideanSpace ℝ (Fin 3)) :
    0 < maxwellianThermalPDF vth v0 v := by
  rw [maxwellianThermalPDF_def]; positivity

private theorem maxwellianThermalPDF_toLp_eq_prod (vth : ℝ)
    (v0 : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ) :
    maxwellianThermalPDF vth v0 (WithLp.toLp 2 w) =
      ∏ j : Fin 3,
        ProbabilityTheory.gaussianPDFReal (v0 j) (NNReal.mk (vth ^ 2) (sq_nonneg vth)) (w j) := by
  rw [maxwellianThermalPDF_def]
  have hprod_def :
      (∏ j : Fin 3,
          ProbabilityTheory.gaussianPDFReal (v0 j) (NNReal.mk (vth ^ 2) (sq_nonneg vth)) (w j)) =
        (√(2 * Real.pi * vth ^ 2))⁻¹ ^ 3 *
          Real.exp (∑ j : Fin 3, -(w j - v0 j) ^ 2 / (2 * vth ^ 2)) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_mk, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_sum]
  rw [hprod_def]
  have hrad : 0 ≤ 2 * Real.pi * vth ^ 2 := by positivity
  have hpref :
      1 / (2 * Real.pi * vth ^ 2) ^ ((3 : ℝ) / 2) = (√(2 * Real.pi * vth ^ 2))⁻¹ ^ 3 := by
    rw [inv_pow, one_div, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hrad]
    norm_num
  have hnorm :
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3)) - v0‖ ^ 2 =
        ∑ j : Fin 3, (w j - v0 j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hpref, hnorm]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (neg_div _ _).symm

private theorem integral_coord_fun_maxwellianThermalPDF {vth : ℝ} (hvth : 0 < vth)
    (v0 : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (φ : ℝ → ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin 3), φ (v i) * maxwellianThermalPDF vth v0 v =
      ∫ x : ℝ,
        φ x * ProbabilityTheory.gaussianPDFReal (v0 i) (NNReal.mk (vth ^ 2) (sq_nonneg vth)) x := by
  let σ2 : ℝ≥0 := NNReal.mk (vth ^ 2) (sq_nonneg vth)
  have hσ2 : σ2 ≠ 0 := fun h0 ↦ (pow_ne_zero 2 hvth.ne') (congrArg NNReal.toReal h0)
  let factor : Fin 3 → ℝ → ℝ := fun j x ↦
    if j = i then φ x * ProbabilityTheory.gaussianPDFReal (v0 j) σ2 x
    else ProbabilityTheory.gaussianPDFReal (v0 j) σ2 x
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have hprod :
      (fun w : Fin 3 → ℝ ↦
          φ ((WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3)) i) *
            maxwellianThermalPDF vth v0 (WithLp.toLp 2 w)) =
        fun w : Fin 3 → ℝ ↦ ∏ j : Fin 3, factor j (w j) := by
    ext w
    rw [maxwellianThermalPDF_toLp_eq_prod vth v0 w]
    change φ (w i) * ∏ j : Fin 3, ProbabilityTheory.gaussianPDFReal (v0 j) σ2 (w j) =
      ∏ j : Fin 3, factor j (w j)
    fin_cases i <;> simp [factor, Fin.prod_univ_three] <;> ring
  change (∫ w : Fin 3 → ℝ,
      φ ((WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3)) i) *
        maxwellianThermalPDF vth v0 (WithLp.toLp 2 w)) =
    ∫ x : ℝ, φ x * ProbabilityTheory.gaussianPDFReal (v0 i) σ2 x
  rw [hprod, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 ↦ ℝ) factor]
  have hnorm1 : ∀ j : Fin 3, ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (v0 j) σ2 x = 1 :=
    fun j ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one (v0 j) hσ2
  fin_cases i <;> simp [factor, Fin.prod_univ_three, hnorm1]

/-- For every $v_{\mathrm{th}} \in \mathbb{R}$, `maxwellianThermalPDF vth v0` is integrable with
respect to Lebesgue measure on $\mathbb{R}^3$. -/
theorem integrable_maxwellianThermalPDF (vth : ℝ) (v0 : EuclideanSpace ℝ (Fin 3)) :
    Integrable (maxwellianThermalPDF vth v0) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have heq :
      maxwellianThermalPDF vth v0 ∘ WithLp.toLp 2 = fun w : Fin 3 → ℝ ↦
        ∏ j : Fin 3,
          ProbabilityTheory.gaussianPDFReal (v0 j) (NNReal.mk (vth ^ 2) (sq_nonneg vth)) (w j) :=
    funext (maxwellianThermalPDF_toLp_eq_prod vth v0)
  rw [heq]
  exact Integrable.fintype_prod fun j ↦
    ProbabilityTheory.integrable_gaussianPDFReal (v0 j) (NNReal.mk (vth ^ 2) (sq_nonneg vth))

/-- Exact unit normalization of `maxwellianThermalPDF` over $\mathbb{R}^3$ for
$v_{\mathrm{th}} > 0$. -/
theorem integral_maxwellianThermalPDF {vth : ℝ} (hvth : 0 < vth)
    (v0 : EuclideanSpace ℝ (Fin 3)) :
    ∫ v : EuclideanSpace ℝ (Fin 3), maxwellianThermalPDF vth v0 v = 1 := by
  have h := integral_coord_fun_maxwellianThermalPDF hvth v0 0 (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (v0 0)
    (fun h0 ↦ (pow_ne_zero 2 hvth.ne') (congrArg NNReal.toReal h0))

/-- Exact unit normalization of `maxwellianMassPDF` over $\mathbb{R}^3$ for $m, k_B, T > 0$. -/
theorem integral_maxwellianMassPDF {m kB T : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (v0 : EuclideanSpace ℝ (Fin 3)) :
    ∫ v : EuclideanSpace ℝ (Fin 3), maxwellianMassPDF m kB T v0 v = 1 := by
  simp_rw [maxwellianMassPDF_eq_maxwellianThermalPDF hm hkB hT v0]
  exact integral_maxwellianThermalPDF (thermalVelocity_pos hm hkB hT) v0

/-- First-moment (drift-velocity) identity for `maxwellianThermalPDF`: for $v_{\mathrm{th}} > 0$
and each coordinate $i$, $\int_{\mathbb{R}^3} v_i\,f(\mathbf{v})\,d\mathbf{v} = v_{0,i}$. -/
theorem integral_coord_maxwellianThermalPDF {vth : ℝ} (hvth : 0 < vth)
    (v0 : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i * maxwellianThermalPDF vth v0 v = v0 i := by
  let σ2 : ℝ≥0 := NNReal.mk (vth ^ 2) (sq_nonneg vth)
  have hσ2 : σ2 ≠ 0 := fun h0 ↦ (pow_ne_zero 2 hvth.ne') (congrArg NNReal.toReal h0)
  rw [integral_coord_fun_maxwellianThermalPDF hvth v0 i (fun x ↦ x)]
  calc
    ∫ x : ℝ, x * ProbabilityTheory.gaussianPDFReal (v0 i) σ2 x
      = ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (v0 i) σ2 x • x :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])
    _ = ∫ x : ℝ, x ∂ProbabilityTheory.gaussianReal (v0 i) σ2 :=
          (ProbabilityTheory.integral_gaussianReal_eq_integral_smul hσ2).symm
    _ = v0 i := ProbabilityTheory.integral_id_gaussianReal

/-- Thermal variance identity for `maxwellianThermalPDF`: for $v_{\mathrm{th}} > 0$ and each
coordinate $i$, the variance along coordinate $i$ equals the square of the thermal velocity,
$\int_{\mathbb{R}^3} (v_i - v_{0,i})^2 f(\mathbf{v})\,d\mathbf{v} = v_{\mathrm{th}}^2$. -/
theorem integral_variance_maxwellianThermalPDF {vth : ℝ} (hvth : 0 < vth)
    (v0 : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), (v i - v0 i) ^ 2 * maxwellianThermalPDF vth v0 v =
      vth ^ 2 := by
  let σ2 : ℝ≥0 := NNReal.mk (vth ^ 2) (sq_nonneg vth)
  have hσ2 : σ2 ≠ 0 := fun h0 ↦ (pow_ne_zero 2 hvth.ne') (congrArg NNReal.toReal h0)
  rw [integral_coord_fun_maxwellianThermalPDF hvth v0 i (fun x ↦ (x - v0 i) ^ 2)]
  calc
    ∫ x : ℝ, (x - v0 i) ^ 2 * ProbabilityTheory.gaussianPDFReal (v0 i) σ2 x
      = ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (v0 i) σ2 x • (x - v0 i) ^ 2 :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])
    _ = ∫ x : ℝ, (x - v0 i) ^ 2 ∂ProbabilityTheory.gaussianReal (v0 i) σ2 :=
          (ProbabilityTheory.integral_gaussianReal_eq_integral_smul hσ2).symm
    _ = ProbabilityTheory.variance (fun x : ℝ ↦ x) (ProbabilityTheory.gaussianReal (v0 i) σ2) := by
          rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
            ProbabilityTheory.integral_id_gaussianReal]
    _ = vth ^ 2 := ProbabilityTheory.variance_fun_id_gaussianReal

end Maxwellian3D

/-! ### One-Dimensional Standard Maxwellian PDF, CDF, and Error Function Identity -/

section StandardMaxwellian1D

/-- Standard one-dimensional Maxwellian PDF $\phi(v) = \frac{1}{\sqrt{2\pi}} e^{-v^2 / 2}$. -/
def stdMaxwellian1D (v : ℝ) : ℝ := (1 / √(2 * Real.pi)) * Real.exp (-v ^ 2 / 2)

/-- Defining formula for `stdMaxwellian1D`. -/
theorem stdMaxwellian1D_def (v : ℝ) :
    stdMaxwellian1D v = (1 / √(2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := by rfl

/-- Strict positivity of `stdMaxwellian1D` everywhere on $\mathbb{R}$. -/
theorem stdMaxwellian1D_pos (v : ℝ) : 0 < stdMaxwellian1D v := by
  rw [stdMaxwellian1D_def]; positivity

/-- Continuity of `stdMaxwellian1D`. -/
@[fun_prop]
theorem continuous_stdMaxwellian1D : Continuous stdMaxwellian1D := by
  rw [funext stdMaxwellian1D_def]; fun_prop

@[simp]
theorem stdMaxwellian1D_neg (v : ℝ) : stdMaxwellian1D (-v) = stdMaxwellian1D v := by
  simp [stdMaxwellian1D_def]

/-- Integrability of `stdMaxwellian1D` over $\mathbb{R}$. -/
theorem integrable_stdMaxwellian1D : Integrable stdMaxwellian1D := by
  have heq : stdMaxwellian1D = fun v : ℝ ↦ (1 / √(2 * Real.pi)) * Real.exp (-(1 / 2) * v ^ 2) := by
    ext v; rw [stdMaxwellian1D_def]; ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- Exact unit normalization $\int_{-\infty}^{\infty} \phi(v)\,dv = 1$ of `stdMaxwellian1D`. -/
theorem integral_stdMaxwellian1D : ∫ v : ℝ, stdMaxwellian1D v = 1 := by
  have heq : stdMaxwellian1D = fun v : ℝ ↦ (1 / √(2 * Real.pi)) * Real.exp (-(1 / 2) * v ^ 2) := by
    ext v; rw [stdMaxwellian1D_def]; ring_nf
  rw [heq, integral_const_mul, integral_gaussian (1 / 2)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, one_div_mul_cancel (by positivity)]

/-- Cumulative distribution function $\Phi(v) = \int_{-\infty}^v \phi(t)\,dt$ of the standard 1D
Maxwellian PDF. -/
def stdMaxwellianCDF (v : ℝ) : ℝ := ∫ t in Set.Iic v, stdMaxwellian1D t

/-- Defining formula for `stdMaxwellianCDF`. -/
theorem stdMaxwellianCDF_def (v : ℝ) :
    stdMaxwellianCDF v = ∫ t in Set.Iic v, stdMaxwellian1D t := by rfl

@[simp]
theorem stdMaxwellianCDF_zero : stdMaxwellianCDF 0 = 1 / 2 := by
  have hsplit :=
    integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic integrable_stdMaxwellian1D
  rw [compl_Iic, integral_stdMaxwellian1D] at hsplit
  have hsymm : ∫ t in Set.Ioi (0 : ℝ), stdMaxwellian1D t = stdMaxwellianCDF 0 := by
    have hneg := (integral_comp_neg_Ioi (0 : ℝ) stdMaxwellian1D).symm
    rw [neg_zero] at hneg
    rw [stdMaxwellianCDF_def, hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (stdMaxwellian1D_neg t).symm
  rw [← stdMaxwellianCDF_def, hsymm] at hsplit
  linarith

/-- Sharp error-function representation of the standard 1D Maxwellian CDF:
$\Phi(v) = \int_{-\infty}^v \phi(t)\,dt = (1 + \mathrm{erf}(v / \sqrt{2})) / 2$. -/
theorem stdMaxwellianCDF_eq_erf (v : ℝ) :
    stdMaxwellianCDF v = (1 + TauCeti.Real.erf (v / √2)) / 2 := by
  have hdiff :
      stdMaxwellianCDF v - stdMaxwellianCDF 0 = ∫ t in (0 : ℝ)..v, stdMaxwellian1D t := by
    simpa only [stdMaxwellianCDF_def] using
      intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := v)
        integrable_stdMaxwellian1D.integrableOn integrable_stdMaxwellian1D.integrableOn
  have hint : (∫ t in (0 : ℝ)..v, stdMaxwellian1D t) = TauCeti.Real.erf (v / √2) / 2 := by
    have hfun :
        stdMaxwellian1D = fun t : ℝ ↦ (1 / √(2 * Real.pi)) * Real.exp (-(t / √2) ^ 2) := by
      ext t; rw [stdMaxwellian1D_def, div_pow, Real.sq_sqrt zero_le_two, neg_div]
    rw [hfun, intervalIntegral.integral_const_mul]
    have hsub :=
      intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := v)
        (f := fun u : ℝ ↦ Real.exp (-u ^ 2)) (c := √2) (by positivity)
    simp only [zero_div, smul_eq_mul] at hsub
    rw [hsub, TauCeti.Real.erf_def, Real.sqrt_mul zero_le_two]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have hpi : (√Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  rw [stdMaxwellianCDF_zero, hint] at hdiff
  linarith

/-- Continuity of `stdMaxwellianCDF`. -/
@[fun_prop]
theorem continuous_stdMaxwellianCDF : Continuous stdMaxwellianCDF := by
  rw [funext stdMaxwellianCDF_eq_erf]; fun_prop

/-- Reflection identity $\Phi(-v) = 1 - \Phi(v)$ for `stdMaxwellianCDF`. -/
theorem stdMaxwellianCDF_neg (v : ℝ) : stdMaxwellianCDF (-v) = 1 - stdMaxwellianCDF v := by
  rw [stdMaxwellianCDF_eq_erf, stdMaxwellianCDF_eq_erf, neg_div, TauCeti.Real.erf_neg]; ring

/-- Strict positivity $0 < \Phi(v)$ of `stdMaxwellianCDF` for all $v \in \mathbb{R}$. -/
theorem stdMaxwellianCDF_pos (v : ℝ) : 0 < stdMaxwellianCDF v := by
  rw [stdMaxwellianCDF_eq_erf]; linarith [TauCeti.Real.neg_one_lt_erf (v / √2)]

/-- Strict upper bound $\Phi(v) < 1$ of `stdMaxwellianCDF` for all $v \in \mathbb{R}$. -/
theorem stdMaxwellianCDF_lt_one (v : ℝ) : stdMaxwellianCDF v < 1 := by
  rw [stdMaxwellianCDF_eq_erf]; linarith [TauCeti.Real.erf_lt_one (v / √2)]

private theorem integral_of_add_neg_eq_mul_stdMaxwellian1D {h : ℝ → ℝ} {c : ℝ}
    (hh : Integrable h) (hsym : ∀ v : ℝ, h v + h (-v) = c * stdMaxwellian1D v) :
    ∫ v : ℝ, h v = c / 2 := by
  have hsum : (∫ v : ℝ, h v) + ∫ v : ℝ, h (-v) = c := by
    rw [← integral_add hh hh.comp_neg]; simp_rw [hsym]
    rw [integral_const_mul, integral_stdMaxwellian1D, mul_one]
  rw [integral_neg_eq_self] at hsum; linarith

/-- The unscaled error-function expression $1 + \mathrm{erf}(v / 2)$ contrasted against the
standard Gaussian cumulative distribution function `stdMaxwellianCDF`. -/
def printedStdMaxwellianCDF (v : ℝ) : ℝ := 1 + TauCeti.Real.erf (v / 2)

/-- Defining formula for `printedStdMaxwellianCDF`. -/
theorem printedStdMaxwellianCDF_def (v : ℝ) :
    printedStdMaxwellianCDF v = 1 + TauCeti.Real.erf (v / 2) := by rfl

/-- At $v = 0$, the integral CDF $\Phi(0) = 1 / 2$ differs from the printed expression
$1 + \mathrm{erf}(0 / 2) = 1$. -/
theorem erratum_stdMaxwellianCDF_zero : stdMaxwellianCDF 0 ≠ printedStdMaxwellianCDF 0 := by
  rw [stdMaxwellianCDF_zero, printedStdMaxwellianCDF_def, zero_div, TauCeti.Real.erf_zero]
  norm_num

/-- Substituting `printedStdMaxwellianCDF` into $2 \phi(v) \Phi(\alpha v)$ produces total integral
$2$ over $\mathbb{R}$ for every skewness parameter $\alpha \in \mathbb{R}$, rather than $1$. -/
theorem erratum_printed_skewed_integral (α : ℝ) :
    ∫ v : ℝ, 2 * stdMaxwellian1D v * printedStdMaxwellianCDF (α * v) = 2 := by
  have hint : Integrable (fun v : ℝ ↦ 2 * stdMaxwellian1D v * printedStdMaxwellianCDF (α * v)) := by
    have hcont :
        Continuous (fun v : ℝ ↦ 2 * stdMaxwellian1D v * printedStdMaxwellianCDF (α * v)) := by
      simp_rw [printedStdMaxwellianCDF_def]; fun_prop
    refine (integrable_stdMaxwellian1D.const_mul 4).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with v
    have hpos := (stdMaxwellian1D_pos v).le
    have herf := abs_lt.mp (TauCeti.Real.abs_erf_lt_one (α * v / 2))
    rw [Real.norm_eq_abs, printedStdMaxwellianCDF_def, abs_of_nonneg (by nlinarith)]
    nlinarith
  have hval :=
    integral_of_add_neg_eq_mul_stdMaxwellian1D (c := 4) hint fun v ↦ by
      rw [stdMaxwellian1D_neg, printedStdMaxwellianCDF_def, printedStdMaxwellianCDF_def,
        mul_neg, neg_div, TauCeti.Real.erf_neg]; ring
  norm_num at hval; exact hval

end StandardMaxwellian1D

/-! ### O'Hagan–Leonard One-Dimensional Skewed Maxwellian Distribution -/

section SkewedMaxwellian1D

/-- O'Hagan–Leonard 1D skewed Maxwellian PDF $f(v; \alpha) = 2 \phi(v) \Phi(\alpha v)$. -/
def skewedMaxwellian1D (α v : ℝ) : ℝ := 2 * stdMaxwellian1D v * stdMaxwellianCDF (α * v)

/-- Defining formula for `skewedMaxwellian1D`. -/
theorem skewedMaxwellian1D_def (α v : ℝ) :
    skewedMaxwellian1D α v = 2 * stdMaxwellian1D v * stdMaxwellianCDF (α * v) := by rfl

/-- Strict positivity of `skewedMaxwellian1D` for all $\alpha, v \in \mathbb{R}$. -/
theorem skewedMaxwellian1D_pos (α v : ℝ) : 0 < skewedMaxwellian1D α v := by
  rw [skewedMaxwellian1D_def]
  exact mul_pos (mul_pos zero_lt_two (stdMaxwellian1D_pos v)) (stdMaxwellianCDF_pos (α * v))

@[simp]
theorem skewedMaxwellian1D_zero_skew (v : ℝ) : skewedMaxwellian1D 0 v = stdMaxwellian1D v := by
  rw [skewedMaxwellian1D_def, zero_mul, stdMaxwellianCDF_zero]; ring

/-- Reflection sum identity $f(v; \alpha) + f(-v; \alpha) = 2 \phi(v)$ for `skewedMaxwellian1D`. -/
theorem skewedMaxwellian1D_add_neg (α v : ℝ) :
    skewedMaxwellian1D α v + skewedMaxwellian1D α (-v) = 2 * stdMaxwellian1D v := by
  rw [skewedMaxwellian1D_def, skewedMaxwellian1D_def, stdMaxwellian1D_neg, mul_neg,
    stdMaxwellianCDF_neg]; ring

/-- Integrability of `skewedMaxwellian1D α` over $\mathbb{R}$ for every $\alpha \in \mathbb{R}$. -/
theorem integrable_skewedMaxwellian1D (α : ℝ) : Integrable (skewedMaxwellian1D α) := by
  have hcont : Continuous (skewedMaxwellian1D α) := by
    rw [funext (skewedMaxwellian1D_def α)]; fun_prop
  refine (integrable_stdMaxwellian1D.const_mul 2).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_pos (skewedMaxwellian1D_pos α v), skewedMaxwellian1D_def]
  nlinarith [stdMaxwellian1D_pos v, stdMaxwellianCDF_lt_one (α * v)]

/-- Exact unit normalization $\int_{-\infty}^{\infty} f(v; \alpha)\,dv = 1$ of `skewedMaxwellian1D`
for every skewness parameter $\alpha \in \mathbb{R}$. -/
theorem integral_skewedMaxwellian1D (α : ℝ) : ∫ v : ℝ, skewedMaxwellian1D α v = 1 := by
  have hval :=
    integral_of_add_neg_eq_mul_stdMaxwellian1D (c := 2) (integrable_skewedMaxwellian1D α)
      (skewedMaxwellian1D_add_neg α)
  norm_num at hval; exact hval

end SkewedMaxwellian1D

/-! ### Skewed-Kurtotic 1D Factor and 3D Simulation-Ball Normalized Distribution -/

section CompleteDistribution3D

/-- One-dimensional skewed-kurtotic velocity factor
$f(v; \alpha, \beta) = 2 \phi(v) \Phi(\alpha v) e^{-\beta v^4 / 4}$. -/
def skewedKurtotic1D (α β v : ℝ) : ℝ :=
  2 * stdMaxwellian1D v * stdMaxwellianCDF (α * v) * Real.exp (-β * v ^ 4 / 4)

/-- Defining formula for `skewedKurtotic1D`. -/
theorem skewedKurtotic1D_def (α β v : ℝ) :
    skewedKurtotic1D α β v =
      2 * stdMaxwellian1D v * stdMaxwellianCDF (α * v) * Real.exp (-β * v ^ 4 / 4) := by rfl

/-- Strict positivity of `skewedKurtotic1D` for all $\alpha, \beta, v \in \mathbb{R}$. -/
theorem skewedKurtotic1D_pos (α β v : ℝ) : 0 < skewedKurtotic1D α β v := by
  rw [skewedKurtotic1D_def, ← skewedMaxwellian1D_def]
  exact mul_pos (skewedMaxwellian1D_pos α v) (Real.exp_pos _)

/-- Continuity of `skewedKurtotic1D α β` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_skewedKurtotic1D (α β : ℝ) : Continuous (skewedKurtotic1D α β) := by
  rw [funext (skewedKurtotic1D_def α β)]; fun_prop

@[simp]
theorem skewedKurtotic1D_zero_kurt (α v : ℝ) : skewedKurtotic1D α 0 v = skewedMaxwellian1D α v := by
  simp [skewedKurtotic1D_def, skewedMaxwellian1D_def]

/-- On every compact subset $K \subseteq \mathbb{R}$, `skewedKurtotic1D α β` is integrable. -/
theorem integrableOn_skewedKurtotic1D_compact (α β : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    IntegrableOn (skewedKurtotic1D α β) K :=
  (continuous_skewedKurtotic1D α β).continuousOn.integrableOn_compact hK

/-- Unnormalized 3D product density
$\tilde{f}(\mathbf{v}; \boldsymbol{\alpha}, \boldsymbol{\beta}) =
  \prod_{i=1}^3 f(v_i; \alpha_i, \beta_i)$. -/
def unnormalizedCompletePDF (α β v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ i : Fin 3, skewedKurtotic1D (α i) (β i) (v i)

/-- Defining formula for `unnormalizedCompletePDF`. -/
theorem unnormalizedCompletePDF_def (α β v : EuclideanSpace ℝ (Fin 3)) :
    unnormalizedCompletePDF α β v = ∏ i : Fin 3, skewedKurtotic1D (α i) (β i) (v i) := by rfl

/-- Strict positivity of `unnormalizedCompletePDF` everywhere on $\mathbb{R}^3$. -/
theorem unnormalizedCompletePDF_pos (α β v : EuclideanSpace ℝ (Fin 3)) :
    0 < unnormalizedCompletePDF α β v := by
  rw [unnormalizedCompletePDF_def]
  exact Finset.prod_pos fun i _ ↦ skewedKurtotic1D_pos (α i) (β i) (v i)

/-- Continuity of `unnormalizedCompletePDF α β` on $\mathbb{R}^3$. -/
@[fun_prop]
theorem continuous_unnormalizedCompletePDF (α β : EuclideanSpace ℝ (Fin 3)) :
    Continuous (unnormalizedCompletePDF α β) := by
  have heq : unnormalizedCompletePDF α β = fun v : EuclideanSpace ℝ (Fin 3) ↦
      skewedKurtotic1D (α 0) (β 0) (v 0) * skewedKurtotic1D (α 1) (β 1) (v 1) *
        skewedKurtotic1D (α 2) (β 2) (v 2) := by
    ext v; simp [unnormalizedCompletePDF_def, Fin.prod_univ_three]
  rw [heq]; fun_prop

/-- For $v_R > 0$, the integral of `unnormalizedCompletePDF α β` over the closed Euclidean ball
$\{\mathbf{v} \in \mathbb{R}^3 : \|\mathbf{v}\| \le v_R\}$ is strictly positive. -/
theorem ballIntegral_unnormalizedCompletePDF_pos {vR : ℝ} (hvR : 0 < vR)
    (α β : EuclideanSpace ℝ (Fin 3)) :
    0 < ∫ v in Metric.closedBall 0 vR, unnormalizedCompletePDF α β v := by
  have hint :
      IntegrableOn (unnormalizedCompletePDF α β)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR) :=
    (continuous_unnormalizedCompletePDF α β).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 vR)
  have hnonneg :
      0 ≤ᵐ[volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR)]
        unnormalizedCompletePDF α β :=
    Filter.Eventually.of_forall fun v ↦ (unnormalizedCompletePDF_pos α β v).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Function.support (unnormalizedCompletePDF α β) = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ (unnormalizedCompletePDF_pos α β v).ne'
  rw [hsupp, Set.univ_inter]
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hvR)).trans_le
    (measure_mono Metric.ball_subset_closedBall)

/-- Simulation-ball normalization constant
$C(\boldsymbol{\alpha}, \boldsymbol{\beta}, v_R) =
  (\int_{\|\mathbf{v}\| \le v_R}
    \tilde{f}(\mathbf{v}; \boldsymbol{\alpha}, \boldsymbol{\beta})\,d\mathbf{v})^{-1}$. -/
def completeNormalizationConst (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ) : ℝ :=
  (∫ v in Metric.closedBall 0 vR, unnormalizedCompletePDF α β v)⁻¹

/-- Defining formula for `completeNormalizationConst`. -/
theorem completeNormalizationConst_def (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ) :
    completeNormalizationConst α β vR =
      (∫ v in Metric.closedBall 0 vR, unnormalizedCompletePDF α β v)⁻¹ := by rfl

/-- Strict positivity of `completeNormalizationConst` for $v_R > 0$. -/
theorem completeNormalizationConst_pos {vR : ℝ} (hvR : 0 < vR) (α β : EuclideanSpace ℝ (Fin 3)) :
    0 < completeNormalizationConst α β vR := by
  rw [completeNormalizationConst_def]
  exact inv_pos.mpr (ballIntegral_unnormalizedCompletePDF_pos hvR α β)

/-- Normalized 3D skewed-kurtotic velocity distribution on the simulation ball of radius $v_R$:
$f(\mathbf{v}; \boldsymbol{\alpha}, \boldsymbol{\beta}) =
  C(\boldsymbol{\alpha}, \boldsymbol{\beta}, v_R) \prod_{i=1}^3 f(v_i; \alpha_i, \beta_i)$. -/
def completePDF (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  completeNormalizationConst α β vR * unnormalizedCompletePDF α β v

/-- Defining formula for `completePDF`. -/
theorem completePDF_def (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    completePDF α β vR v =
      completeNormalizationConst α β vR * unnormalizedCompletePDF α β v := by rfl

/-- Strict positivity of `completePDF α β vR` on $\mathbb{R}^3$ when $v_R > 0$. -/
theorem completePDF_pos {vR : ℝ} (hvR : 0 < vR) (α β v : EuclideanSpace ℝ (Fin 3)) :
    0 < completePDF α β vR v := by
  rw [completePDF_def]
  exact mul_pos (completeNormalizationConst_pos hvR α β) (unnormalizedCompletePDF_pos α β v)

/-- Continuity of `completePDF α β vR` on $\mathbb{R}^3$. -/
@[fun_prop]
theorem continuous_completePDF (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ) :
    Continuous (completePDF α β vR) := by
  rw [funext (completePDF_def α β vR)]; fun_prop

/-- Exact unit normalization of `completePDF` over `Metric.closedBall 0 vR` for $v_R > 0$. -/
theorem setIntegral_completePDF_closedBall {vR : ℝ} (hvR : 0 < vR)
    (α β : EuclideanSpace ℝ (Fin 3)) :
    ∫ v in Metric.closedBall 0 vR, completePDF α β vR v = 1 := by
  simp_rw [completePDF_def]
  rw [integral_const_mul, completeNormalizationConst_def,
    inv_mul_cancel₀ (ballIntegral_unnormalizedCompletePDF_pos hvR α β).ne']

/-- Characterization of the normalization constant on `Metric.closedBall 0 vR` for $v_R > 0$. -/
theorem normalizationConst_closedBall_eq_iff {vR C : ℝ} (hvR : 0 < vR)
    (α β : EuclideanSpace ℝ (Fin 3)) :
    (∫ v in Metric.closedBall 0 vR, C * unnormalizedCompletePDF α β v = 1) ↔
      C = completeNormalizationConst α β vR := by
  have hpos := ballIntegral_unnormalizedCompletePDF_pos hvR α β
  rw [integral_const_mul, completeNormalizationConst_def]
  exact ⟨eq_inv_of_mul_eq_one_left, fun h ↦ h ▸ inv_mul_cancel₀ hpos.ne'⟩

/-- Existence and uniqueness of the normalization constant $C \in \mathbb{R}$ making
$C\,\tilde{f}(\mathbf{v}; \boldsymbol{\alpha}, \boldsymbol{\beta})$ integrate to $1$ on the closed
simulation ball of radius $v_R > 0$. -/
theorem existsUnique_normalizationConst_closedBall {vR : ℝ} (hvR : 0 < vR)
    (α β : EuclideanSpace ℝ (Fin 3)) :
    ∃! C : ℝ, ∫ v in Metric.closedBall 0 vR, C * unnormalizedCompletePDF α β v = 1 :=
  ⟨completeNormalizationConst α β vR, (normalizationConst_closedBall_eq_iff hvR α β).mpr rfl,
    fun _ hC ↦ (normalizationConst_closedBall_eq_iff hvR α β).mp hC⟩

end CompleteDistribution3D

/-! ### Continuous and Simulation-Ball Truncated Tail Functionals -/

section TailFunctionals

/-- Three-dimensional radial tail functional
$\mathrm{Tail}_f(R) = \int_{\|\mathbf{v}\| \ge R} f(\mathbf{v})\,d\mathbf{v}$. -/
def tailFunctional (f : EuclideanSpace ℝ (Fin 3) → ℝ) (R : ℝ) : ℝ :=
  ∫ v in {v : EuclideanSpace ℝ (Fin 3) | R ≤ ‖v‖}, f v

/-- Defining formula for `tailFunctional`. -/
theorem tailFunctional_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (R : ℝ) :
    tailFunctional f R = ∫ v in {v : EuclideanSpace ℝ (Fin 3) | R ≤ ‖v‖}, f v := by rfl

/-- Simulation-ball truncated 3D velocity PDF supported on `Metric.closedBall 0 vR`. -/
def ballTruncatedPDF (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical exact if v ∈ Metric.closedBall 0 vR then completePDF α β vR v else 0

/-- Defining formula for `ballTruncatedPDF`. -/
theorem ballTruncatedPDF_def (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ballTruncatedPDF α β vR v =
      by classical exact if v ∈ Metric.closedBall 0 vR then completePDF α β vR v else 0 := by rfl

@[simp, grind =]
theorem ballTruncatedPDF_of_mem {α β : EuclideanSpace ℝ (Fin 3)} {vR : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ Metric.closedBall 0 vR) :
    ballTruncatedPDF α β vR v = completePDF α β vR v := by simp [ballTruncatedPDF_def, hv]

@[simp, grind =]
theorem ballTruncatedPDF_of_notMem {α β : EuclideanSpace ℝ (Fin 3)} {vR : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∉ Metric.closedBall 0 vR) :
    ballTruncatedPDF α β vR v = 0 := by simp [ballTruncatedPDF_def, hv]

private theorem ballTruncatedPDF_eq_indicator (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ) :
    ballTruncatedPDF α β vR =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR).indicator (completePDF α β vR) := by
  ext v; by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR <;> simp [hv]

/-- Nonnegativity of `ballTruncatedPDF α β vR` on $\mathbb{R}^3$ when $v_R > 0$. -/
theorem ballTruncatedPDF_nonneg {vR : ℝ} (hvR : 0 < vR) (α β v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ballTruncatedPDF α β vR v := by
  by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR
  · rw [ballTruncatedPDF_of_mem hv]; exact (completePDF_pos hvR α β v).le
  · rw [ballTruncatedPDF_of_notMem hv]

/-- Global integrability of `ballTruncatedPDF α β vR` over $\mathbb{R}^3$. -/
theorem integrable_ballTruncatedPDF (α β : EuclideanSpace ℝ (Fin 3)) (vR : ℝ) :
    Integrable (ballTruncatedPDF α β vR) := by
  rw [ballTruncatedPDF_eq_indicator]
  exact ((continuous_completePDF α β vR).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 vR)).integrable_indicator measurableSet_closedBall

/-- Global unit normalization of `ballTruncatedPDF` over $\mathbb{R}^3$ for $v_R > 0$. -/
theorem integral_ballTruncatedPDF {vR : ℝ} (hvR : 0 < vR) (α β : EuclideanSpace ℝ (Fin 3)) :
    ∫ v : EuclideanSpace ℝ (Fin 3), ballTruncatedPDF α β vR v = 1 := by
  rw [ballTruncatedPDF_eq_indicator, integral_indicator measurableSet_closedBall]
  exact setIntegral_completePDF_closedBall hvR α β

/-- At threshold $R = 0$, the tail functional of `ballTruncatedPDF` equals $1$ for $v_R > 0$. -/
theorem tailFunctional_ballTruncatedPDF_zero {vR : ℝ} (hvR : 0 < vR)
    (α β : EuclideanSpace ℝ (Fin 3)) :
    tailFunctional (ballTruncatedPDF α β vR) 0 = 1 := by
  have huniv : {v : EuclideanSpace ℝ (Fin 3) | (0 : ℝ) ≤ ‖v‖} = Set.univ :=
    Set.eq_univ_of_forall norm_nonneg
  rw [tailFunctional_def, huniv, Measure.restrict_univ]
  exact integral_ballTruncatedPDF hvR α β

/-- Monotone decrease (`Antitone`) of the radial tail functional of `ballTruncatedPDF` for
$v_R > 0$. -/
theorem tailFunctional_ballTruncatedPDF_anti {vR : ℝ} (hvR : 0 < vR)
    (α β : EuclideanSpace ℝ (Fin 3)) :
    Antitone (tailFunctional (ballTruncatedPDF α β vR)) := by
  intro R₁ R₂ hR
  rw [tailFunctional_def, tailFunctional_def]
  exact setIntegral_mono_set (integrable_ballTruncatedPDF α β vR).integrableOn
    (Filter.Eventually.of_forall fun v ↦ ballTruncatedPDF_nonneg hvR α β v)
    (Filter.Eventually.of_forall fun _ hv ↦ hR.trans hv)

/-- Whenever $v_R < R$, the tail functional of `ballTruncatedPDF` vanishes identically. -/
theorem tailFunctional_ballTruncatedPDF_eq_zero_of_lt {vR R : ℝ} (hR : vR < R)
    (α β : EuclideanSpace ℝ (Fin 3)) :
    tailFunctional (ballTruncatedPDF α β vR) R = 0 := by
  rw [tailFunctional_def]
  have hs : MeasurableSet {v : EuclideanSpace ℝ (Fin 3) | R ≤ ‖v‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  have hzero :
      ∀ v ∈ {v : EuclideanSpace ℝ (Fin 3) | R ≤ ‖v‖}, ballTruncatedPDF α β vR v = 0 := fun v hv ↦
    ballTruncatedPDF_of_notMem
      (by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hR.trans_le hv)
  rw [setIntegral_congr_fun hs hzero, integral_zero]

/-- Concrete SWPM benchmark ($v_R = 5$, $R = 6$): truncating to the ball of radius $v_R = 5$ makes
$\mathrm{Tail}(6) = 0$. -/
theorem tailFunctional_ballTruncatedPDF_five_six (α β : EuclideanSpace ℝ (Fin 3)) :
    tailFunctional (ballTruncatedPDF α β 5) 6 = 0 :=
  tailFunctional_ballTruncatedPDF_eq_zero_of_lt (by norm_num) α β

/-- Whenever $0 \le R < v_R$, the radial shell $\{R \le \|\mathbf{v}\| \le v_R\}$ has nonempty
interior and strictly positive density, so the tail functional of `ballTruncatedPDF` is strictly
positive. -/
theorem tailFunctional_ballTruncatedPDF_pos_of_lt {vR R : ℝ} (hR0 : 0 ≤ R) (hR : R < vR)
    (α β : EuclideanSpace ℝ (Fin 3)) :
    0 < tailFunctional (ballTruncatedPDF α β vR) R := by
  have hvR : 0 < vR := hR0.trans_lt hR
  rw [tailFunctional_def]
  have hint : IntegrableOn (ballTruncatedPDF α β vR) {v : EuclideanSpace ℝ (Fin 3) | R ≤ ‖v‖} :=
    (integrable_ballTruncatedPDF α β vR).integrableOn
  have hnonneg :
      0 ≤ᵐ[volume.restrict {v : EuclideanSpace ℝ (Fin 3) | R ≤ ‖v‖}] ballTruncatedPDF α β vR :=
    Filter.Eventually.of_forall fun v ↦ ballTruncatedPDF_nonneg hvR α β v
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hm : 0 < (R + vR) / 2 := by positivity
  have hε : 0 < (vR - R) / 2 := by linarith
  let c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 ((R + vR) / 2)
  have hc_norm : ‖c‖ = (R + vR) / 2 := by rw [PiLp.norm_single, Real.norm_of_nonneg hm.le]
  have hsub :
      Metric.ball c ((vR - R) / 2) ⊆
        Function.support (ballTruncatedPDF α β vR) ∩ {v : EuclideanSpace ℝ (Fin 3) | R ≤ ‖v‖} := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have hlow : R ≤ ‖v‖ := by
      have htri : ‖c‖ - ‖v‖ ≤ ‖c - v‖ := norm_sub_norm_le c v
      rw [norm_sub_rev, hc_norm] at htri; linarith
    have hhigh : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖v‖ - ‖c‖ ≤ ‖v - c‖ := norm_sub_norm_le v c
      rw [hc_norm] at htri; linarith
    refine ⟨?_, hlow⟩
    rw [Function.mem_support, ballTruncatedPDF_of_mem hhigh]
    exact (completePDF_pos hvR α β v).ne'
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hε)).trans_le
    (measure_mono hsub)

/-- Concrete SWPM benchmark ($v_R = 7$, $R = 6$): initializing on the ball of radius $v_R = 7$
yields $\mathrm{Tail}(6) > 0$. -/
theorem tailFunctional_ballTruncatedPDF_seven_six (α β : EuclideanSpace ℝ (Fin 3)) :
    0 < tailFunctional (ballTruncatedPDF α β 7) 6 :=
  tailFunctional_ballTruncatedPDF_pos_of_lt (by norm_num) (by norm_num) α β

end TailFunctionals

end Papers.arxiv_2509_13259
